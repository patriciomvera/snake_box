import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s29120 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 57349) (lf 57349)) (node (lf 59926672416805) (lf 9298023783451228373008) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181295691) (lf 1135019264605536332) (lf 7181295691) (lf 7181295691)) (node (lf 7584211051) (lf 9076897045045469675542) (lf 7584211051) (lf 7584211051))) (node (node (lf 1188989885118226438) (lf 900814494413422636) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12282388627) (lf 9298059827641410191404) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 138001997414448) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986896983) (lf 1062968266563715120) (lf 7986896983) (lf 7986896983))) (node (node (lf 79724123619464) (lf 918841539252813888) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953526453) (lf 8265096203806836424750) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 7305658325498614562824) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 134154915053656) (lf 3350935) (lf 3350935))) (node (node (lf 6510092305) (lf 1135023667417153620) (lf 6510092305) (lf 6510092305)) (node (lf 565315) (lf 8265042165009354391606) (lf 565315) (lf 565315)) (node (lf 7986864231) (lf 9076842996352382992396) (lf 7986864231) (lf 7986864231)) (lf 3391803))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 26941189349415) (lf 1080943082922950672) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793800333) (lf 1008922871206690900) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957436235950) (lf 130852890460196) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 13624254603) (lf 864786796906020910) (lf 13624254603) (lf 13624254603)) (node (lf 93091568007182266614972436) (lf 1135001672419557420) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106603593) (lf 1130512371275055172) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986815033) (lf 118759604551736) (lf 7986815033) (lf 7986815033))) (node (node (lf 5704425477) (lf 1135012670153392192) (lf 5704425477) (lf 5704425477)) (node (lf 2056383) (lf 9297978767246163886132) (lf 2056383) (lf 2056383)) (node (lf 140752589668568) (lf 129751499767816) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195157) (lf 17181884534) (lf 3195157) (lf 3195157))) (node (node (lf 11611185285) (lf 6420241635954756255760) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172896167502018) (lf 9298113876334496874550) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 118756785979406) (lf 1908841) (lf 1908841)) (lf 3227975))) (node (node (node (lf 11074117765) (lf 819744752043212816) (lf 11074117765) (lf 11074117765)) (node (lf 96218744414351) (lf 7822203208151649861676) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644899552838074382) (lf 1130534357749841932) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140753663541484) (lf 108862791794726) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 95117487743109) (lf 1135002771931029550) (lf 95117487743109) (lf 95117487743109)) (node (lf 65424767508519) (lf 819750794927980590) (lf 65424767508519) (lf 65424767508519)) (node (lf 761931) (lf 16846274670) (lf 761931) (lf 761931)) (node (lf 1711436585662906428) (lf 1153056756886061112) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1237127) (lf 1080973874818842696) (lf 1237127) (lf 1237127)) (node (lf 12953559221) (lf 7822338320538517733428) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 82472767504396) (lf 1990891) (lf 1990891)) (lf 3309861)) (node (node (lf 15503581351) (lf 7527055287578597376016) (lf 15503581351) (lf 15503581351)) (node (lf 1035937878814244998) (lf 8265060184905422045248) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9224444023324234301610) (lf 8560117993903508357140) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539285))) (node (node (node (lf 4765048839) (lf 1008895936393117712) (lf 4765048839) (lf 4765048839)) (node (lf 62125695672337) (lf 819749695416352812) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974726248130400632900) (lf 1130531059885998102) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566517) (lf 12348489776) (lf 8389566517) (lf 8389566517))) (node (node (lf 11745239183) (lf 900827140072210486) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651925142) (lf 7822320302841473335342) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 140754334695542) (lf 6510321749) (lf 6510321749)) (node (lf 1720439936224313406) (lf 127556637229126) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 118757323341960) (lf 5772001347) (lf 118757323341960) (lf 118757323341960)) (node (lf 12819292335) (lf 1135006070466068532) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 9002839847275296391180) (lf 6778560549) (lf 6778560549)) (lf 3178801)) (node (node (lf 127554490237064) (lf 7084369458605781860368) (lf 127554490237064) (lf 127554490237064)) (node (lf 119310502125705) (lf 9298167925027583557696) (lf 119310502125705) (lf 119310502125705)) (node (lf 130307900154029) (lf 10066722838) (lf 130307900154029) (lf 130307900154029)) (lf 3162467)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651620) (lf 8265042144118633463824) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 1080976068271849548) (lf 13758980235) (lf 13758980235)) (node (lf 7449960527) (lf 11006246948) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731907717) (lf 94568939372588) (lf 9731907717) (lf 9731907717)) (node (lf 1482805) (lf 8265060173910305767468) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 138004682096688) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 1108016358136594480) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731932296) (lf 954868685058244672) (lf 9731932296) (lf 9731932296)) (node (lf 499763) (lf 1080959575597432878) (lf 499763) (lf 499763)) (node (lf 6376054863) (lf 140746615554056) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 130857453863016) (lf 3514795) (lf 3514795))) (node (node (lf 352291) (lf 138549404860502) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 918834385313693750) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 1153055654421626892) (lf 7986798631) (lf 7986798631)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060967) (lf 8855391997673941401616) (lf 61026184060967) (lf 61026184060967)) (node (lf 990904631520952460) (lf 9298167936022699835476) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856946225) (lf 8707836070477622345764) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3020005387) (lf 95668451000366) (lf 3020005387) (lf 3020005387)) (node (lf 134702591025317) (lf 6715425586424339398702) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401673) (lf 1130534361507938372) (lf 5973401673) (lf 5973401673)) (node (lf 7852466233) (lf 134152767569976) (lf 7852466233) (lf 7852466233))) (node (node (lf 14295408787) (lf 918844288233209928) (lf 14295408787) (lf 14295408787)) (node (lf 1126004373065187498) (lf 7822284277342989189172) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 827459) (lf 17180983304) (lf 827459) (lf 827459)) (node (lf 3375389) (lf 9076897081329353392216) (lf 3375389) (lf 3375389))) (node (node (lf 125906229502117) (lf 7379472327789397770256) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 8855446061760190873654) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175145191) (lf 135249460641806) (lf 16175145191) (lf 16175145191)) (lf 3293515))) (node (node (node (lf 13221798021) (lf 864770297789153296) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664260774) (lf 9297942734051098345516) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704933395) (lf 1130504671069667342) (lf 5704933395) (lf 5704933395)) (node (lf 7986913395) (lf 129753513033766) (lf 7986913395) (lf 7986913395))) (node (node (lf 774698310208405636) (lf 954862087988478004) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93696104730989123407855654) (lf 8855256906177794457646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827037) (lf 1130531064315183192) (lf 1827037) (lf 1827037)) (node (lf 141304224653533) (lf 127556503011396) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12282159239) (lf 954875276826345539) (lf 12282159239) (lf 12282159239)) (node (lf 16980091061) (lf 9298077846437966217268) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 9002749775282748817420) (lf 1990819) (lf 1990819)) (lf 3227943)) (node (node (lf 12416508069) (lf 8264925050528321617936) (lf 12416508069) (lf 12416508069)) (node (lf 57729259987013) (lf 105558888267840) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129722662989) (lf 108861583835156) (lf 62129722662989) (lf 62129722662989)) (lf 3490135))) (node (node (node (lf 13355786375) (lf 1080943082922860560) (lf 13355786375) (lf 13355786375)) (node (lf 11216124826914795126800) (lf 7379562415175108132908) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 102762974726248130400518164) (lf 1130537657895387172) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664576213) (lf 13153894448) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1187857) (lf 100061330038838) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 9298059828740921819182) (lf 1515577) (lf 1515577)) (node (lf 6241820749) (lf 7969624018563054534664) (lf 6241820749) (lf 6241820749)) (node (lf 141303419248833) (lf 135253218738246) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 172045) (lf 131952334995534) (lf 172045) (lf 172045)) (node (lf 4362592313) (lf 7379562420672666271798) (lf 4362592313) (lf 4362592313)) (node (lf 15638241445) (lf 9076680866765797359628) (lf 15638241445) (lf 15638241445)) (lf 3195187)) (node (node (lf 3154485291) (lf 7822239221555506102288) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 1008916274136858696) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091565) (lf 140747555078166) (lf 139104396091565) (lf 139104396091565)) (lf 3342691)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 7822338300747308433424) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601153092) (lf 116554004594766) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449927727) (lf 101166076067876) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187977) (lf 1008900880973979692) (lf 1187977) (lf 1187977)) (node (lf 29140480991253) (lf 1008900880974069804) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426780905495) (lf 1130512370469748792) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577872054) (lf 140753998102576) (lf 16577872054) (lf 16577872054))) (node (node (lf 12013723795) (lf 105558888177728) (lf 12013723795) (lf 12013723795)) (node (lf 417835) (lf 9298239972726016966702) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 8560117987306438590472) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 130857722298476) (lf 3211529) (lf 3211529))) (node (node (lf 1400995) (lf 1080987066810892384) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 954863182198456374) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 1153012773601722382) (lf 15638257863) (lf 15638257863)) (lf 3522881))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 61026049810471) (lf 1134986279256768528) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472097415308) (lf 1135039055815114838) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1657386792662171696) (lf 1153056755543883812) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 42334217707533) (lf 95663283527726) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759972) (lf 7822230230848925761582) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288969) (lf 1130522267014070342) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338862694456) (lf 9002983986652628320312) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 117110136283269) (lf 954873077803057219) (lf 117110136283269) (lf 117110136283269)) (node (lf 532541) (lf 9298023803242437673012) (lf 532541) (lf 532541)) (node (lf 1925349) (lf 9076870015751124008968) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 1153056760107286632) (lf 3490077) (lf 3490077))) (node (node (lf 56628540203047) (lf 774698306516647952) (lf 56628540203047) (lf 56628540203047)) (node (lf 43435608825863) (lf 7822320312737077985344) (lf 43435608825863) (lf 43435608825863)) (node (lf 16175145161) (lf 1153056754067488782) (lf 16175145161) (lf 16175145161)) (lf 3490125))) (node (node (node (lf 1543577607) (lf 79170072240144) (lf 1543577607) (lf 1543577607)) (node (lf 35737416622125) (lf 7822230229749414133804) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 137998641790996) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 17181229094) (lf 16577880275) (lf 16577880275))) (node (node (lf 918828891447050372) (lf 1008913530995081268) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107859607) (lf 864786791201767470) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827027) (lf 1130534363923857512) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345131196) (lf 135253084520516) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12416376969) (lf 1008918479804039244) (lf 12416376969) (lf 12416376969)) (node (lf 4362592303) (lf 1080962874132250676) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 9395634188) (lf 7852597349) (lf 7852597349)) (lf 3375405)) (node (node (lf 15637880999) (lf 7084360451406527102992) (lf 15637880999) (lf 15637880999)) (node (lf 57729259986953) (lf 954868679890862144) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792429613) (lf 9076870022348193775636) (lf 68726792429613) (lf 68726792429613)) (lf 3473755))) (node (node (node (lf 11208417415) (lf 1134986279256612880) (lf 11208417415) (lf 11208417415)) (node (lf 3691421747) (lf 864785692227010604) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771141) (lf 1130512369261789222) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664330421) (lf 1107994367903711280) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1140973577) (lf 1008913531129298998) (lf 1140973577) (lf 1140973577)) (node (lf 4362543157) (lf 8265060175009817395246) (lf 4362543157) (lf 4362543157)) (node (lf 761933) (lf 81372987424776) (lf 761933) (lf 761933)) (node (lf 1157563658807279808) (lf 1153049061244076102) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 12819030159) (lf 138546787237955) (lf 12819030159) (lf 12819030159)) (node (lf 11806208975238779568176) (lf 864791189785149494) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547845) (lf 9076689873965052117004) (lf 16443547845) (lf 16443547845)) (lf 3522869)) (node (node (lf 15772000427) (lf 9297978747454954586128) (lf 15772000427) (lf 15772000427)) (node (lf 1044945627757707400) (lf 9298113886230101524552) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127393965) (lf 108861718052886) (lf 139104127393965) (lf 139104127393965)) (lf 3309929)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 1062944631225090188) (lf 9298077826646756917264) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124504285601103884) (lf 131948912230478) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 131957436268774) (lf 8707755005684329529380) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1138699) (lf 1135001675037114412) (lf 1138699) (lf 1138699)) (node (lf 64325255864341) (lf 8855392013067104190508) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215052822) (lf 1130534360702631992) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986913385) (lf 9076680890955053170744) (lf 7986913385) (lf 7986913385))) (node (node (lf 1220629) (lf 1008911876090257472) (lf 1220629) (lf 1220629)) (node (lf 1548459) (lf 7822239241346715402292) (lf 1548459) (lf 1548459)) (node (lf 1153045214564942040) (lf 9076689871766028861448) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3358987) (lf 135255903092846) (lf 3358987) (lf 3358987))) (node (node (lf 10773348923200854310916) (lf 1135030259721961539) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115941660810297348) (lf 1135007169977630774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 9076626824669780443150) (lf 16040911015) (lf 16040911015)) (lf 3260741))) (node (node (node (lf 9463472261) (lf 878296495001272336) (lf 9463472261) (lf 9463472261)) (node (lf 91277957880799342247591950) (lf 6641611587432091074604) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12322920488879339946054) (lf 1130494775330652172) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 141303419363561) (lf 7969822193439333613606) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 81000834017446539126980612) (lf 1080959579020197934) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857885867424645268) (lf 9297969756748374245422) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272265) (lf 1130538759688732742) (lf 15101272265) (lf 15101272265)) (node (lf 2056435) (lf 9076870042139403075640) (lf 2056435) (lf 2056435))) (node (node (lf 1252030384766599174) (lf 109964249710664) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 8389107765) (lf 8265042163909842763828) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 1153056753664835592) (lf 1925351) (lf 1925351)) (lf 3178789)) (node (node (lf 10847144912192639614982) (lf 6641611572038928285712) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 9298059838636526469184) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13355938164705535279146) (lf 9932505108) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3490127))) (node (node (node (lf 2617368583) (lf 954870333050617872) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446959) (lf 9297969755648862617644) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327403610181) (lf 1130537656821645332) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679253) (lf 1153052357631524902) (lf 7852679253) (lf 7852679253))) (node (node (lf 43433863536651) (lf 864791194952532022) (lf 43433863536651) (lf 43433863536651)) (node (lf 135802505322663) (lf 8855301942174068244526) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056403) (lf 1130537662727225452) (lf 2056403) (lf 2056403)) (node (lf 210014640652382) (lf 9076843027138708570180) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14563844233) (lf 1135019264605519939) (lf 14563844233) (lf 14563844233)) (node (lf 516143) (lf 8855392017465150701620) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 1107962482066325516) (lf 7315693637) (lf 7315693637)) (lf 3359023)) (node (node (lf 15637717129) (lf 810727103535677456) (lf 15637717129) (lf 15637717129)) (node (lf 57730333745161) (lf 1008911876090413120) (lf 57730333745161) (lf 57730333745161)) (node (lf 110016824881924623630434348) (lf 7305658333195195957270) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3408225))) (node (node (node (lf 1188959098322862084) (lf 878300894926897196) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 92487031301390908245950482) (lf 7822320301741961707564) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002018649834406084) (lf 1130538757541249062) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1103514964915290292) (lf 15972810800) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 26939175837705) (lf 900825483422752832) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953526455) (lf 95663283617838) (lf 12953526455) (lf 12953526455)) (node (lf 16980386013) (lf 7305586267904576503816) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 1153056757825585222) (lf 3195139) (lf 3195139))) (node (node (lf 14899724430) (lf 1080980466318344259) (lf 14899724430) (lf 14899724430)) (node (lf 140750441922748) (lf 7527172402059630149686) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449944167) (lf 130851279847436) (lf 7449944167) (lf 7449944167)) (lf 3506487)) (node (node (lf 26941055131661) (lf 7822284257551779889168) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 9298167929425630068808) (lf 1663051) (lf 1663051)) (node (lf 9298240007368015970476) (lf 134150485868566) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3244397))))) (node (node (node (node (node (lf 155659) (lf 3408241) (lf 155659) (lf 155659)) (node (lf 59926672416781) (lf 7527172381168909221904) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302214667) (lf 954875276960628812) (lf 5302214667) (lf 5302214667)) (node (lf 7584211023) (lf 1153056754604359702) (lf 7584211023) (lf 7584211023))) (node (node (lf 1188989885118226436) (lf 900827139401121836) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 16308953267) (lf 918828887218683948) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834291348) (lf 2056240) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974935) (lf 1108004263508508720) (lf 974935) (lf 974935))) (node (node (lf 79724123619464) (lf 105564055650368) (lf 79724123619464) (lf 79724123619464)) (node (lf 1515701) (lf 8855392014166615818286) (lf 1515701) (lf 1515701)) (node (lf 6510338135) (lf 91268592222216) (lf 6510338135) (lf 6510338135)) (node (lf 3416479) (lf 135254426697816) (lf 3416479) (lf 3416479))) (node (node (lf 158336117374992) (lf 123151745466435) (lf 158336117374992) (lf 158336117374992)) (node (lf 581699) (lf 8855337975369133785142) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 9003074034455920082956) (lf 7449927751) (lf 7449927751)) (lf 3473723))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060971) (lf 1134986279256702992) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886822541) (lf 1080980466318360660) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 134151425392676) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11476787339) (lf 864786790463569966) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593222676) (lf 8855446056262632734764) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401685) (lf 16845930564) (lf 5973401685) (lf 5973401685)) (node (lf 7986683961) (lf 127555697705016) (lf 7986683961) (lf 7986683961))) (node (node (lf 5704687637) (lf 1135012667535679552) (lf 5704687637) (lf 5704687637)) (node (lf 1466539) (lf 7379562419573154644020) (lf 1466539) (lf 1466539)) (node (lf 140752589652184) (lf 130851011411976) (lf 140752589652184) (lf 140752589652184)) (node (lf 3277077) (lf 9003056061838852423768) (lf 3277077) (lf 3277077))) (node (node (lf 15369347237) (lf 6641602564839673528336) (lf 15369347237) (lf 15369347237)) (node (lf 7822338331541218279556) (lf 1008906378532274230) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584161865) (lf 129751902421006) (lf 7584161865) (lf 7584161865)) (lf 3260743))) (node (node (node (lf 13221601413) (lf 878301992559493136) (lf 13221601413) (lf 13221601413)) (node (lf 105015105872015) (lf 783720898934194220) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 1130537656284774412) (lf 1728595) (lf 1728595)) (node (lf 140753663541480) (lf 8781541983078813581350) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 112709673787525) (lf 864790095440904244) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424767508503) (lf 7822239238048180518958) (lf 65424767508503) (lf 65424767508503)) (node (lf 778315) (lf 16846323828) (lf 778315) (lf 778315)) (node (lf 1711436585126035516) (lf 108864805060676) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1499287) (lf 1135017065582231619) (lf 1499287) (lf 1499287)) (node (lf 12953559213) (lf 918833285802065972) (lf 12953559213) (lf 12953559213)) (node (lf 1925315) (lf 7305649320498383061004) (lf 1925315) (lf 1925315)) (lf 3326245)) (node (node (lf 12282290311) (lf 783705505234534416) (lf 12282290311) (lf 12282290311)) (node (lf 126457193447558) (lf 8855355995265201438784) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941613) (lf 9002839851673342902292) (lf 1941613) (lf 1941613)) (lf 3359063))) (node (node (node (lf 9597689991) (lf 1008885487811190800) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446929) (lf 7822239236948668891180) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762089264516544363790356) (lf 1130504672546062372) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852433461) (lf 1062950674377408560) (lf 7852433461) (lf 7852433461))) (node (node (lf 11745222795) (lf 918841538581725238) (lf 11745222795) (lf 11745222795)) (node (lf 9076626847213796245654) (lf 900815588757667886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 6789032397843495747592) (lf 6510321741) (lf 6510321741)) (node (lf 141304224686305) (lf 129755660517446) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 118759605059732) (lf 13086933070) (lf 118759605059732) (lf 118759605059732)) (node (lf 1564855) (lf 8855446060660679245876) (lf 1564855) (lf 1564855)) (node (lf 15906709733) (lf 9076626823570268815372) (lf 15906709733) (lf 15906709733)) (lf 3244337)) (node (node (lf 127555698213000) (lf 7379517363785671557136) (lf 127555698213000) (lf 127555698213000)) (node (lf 128106595147913) (lf 9298239982621621616704) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057823949) (lf 972859988790083606) (lf 132507057823949) (lf 132507057823949)) (lf 3195235)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 8855337954478412857360) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1053954476615417994) (lf 1135019264605601868) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449960495) (lf 972867685371478052) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731907717) (lf 107213927071788) (lf 9731907717) (lf 9731907717)) (node (lf 31339638579237) (lf 9298077842039919706156) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254295) (lf 138005084799024) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986667575) (lf 140753461166128) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 954868679756505152) (lf 1543675923) (lf 1543675923)) (node (lf 499755) (lf 1135002771931185198) (lf 499755) (lf 499755)) (node (lf 778327) (lf 7231952413996934955016) (lf 778327) (lf 778327)) (node (lf 3547567) (lf 134155988795496) (lf 3547567) (lf 3547567))) (node (node (lf 417827) (lf 138546787303491) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 8265060179407863906358) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1153056753933271052) (lf 6912794663) (lf 6912794663)) (lf 3375425))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 61027123601455) (lf 9298113855443775946768) (lf 61027123601455) (lf 61027123601455)) (node (lf 1062962225558880396) (lf 9298239993616737894484) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913457) (lf 9003074047650059616292) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5167489035) (lf 95662746656814) (lf 5167489035) (lf 5167489035)) (node (lf 134702591025301) (lf 7084360467899201519662) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332425) (lf 1130537660042870852) (lf 53332287332425) (lf 53332287332425)) (node (lf 7047159865) (lf 135252279214136) (lf 7047159865) (lf 7047159865))) (node (node (lf 12147925125) (lf 109962102161480) (lf 12147925125) (lf 12147925125)) (node (lf 1548349) (lf 864790090273521716) (lf 1548349) (lf 1548349)) (node (lf 827427) (lf 1153040260990173192) (lf 827427) (lf 827427)) (node (lf 3391773) (lf 1153056759033544792) (lf 3391773) (lf 3391773))) (node (node (lf 8412526040113556504708) (lf 7527046280379342618640) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 9298167919530025418806) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 17181032462) (lf 15638257865) (lf 15638257865)) (lf 3375437))) (node (node (node (lf 7231862348606289805445) (lf 878307490117713936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1071952929991475342) (lf 7379508371979579588652) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7718232147) (lf 1130511268139532302) (lf 7718232147) (lf 7718232147)) (node (lf 16577896691) (lf 130853024677926) (lf 16577896691) (lf 16577896691))) (node (node (lf 918813498284261508) (lf 954870335466537012) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104730989123407855638) (lf 9297978763947629002798) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 1130534362850115672) (lf 1810643) (lf 1810643)) (node (lf 141304224653501) (lf 129755526299716) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10134659209) (lf 112155958018115) (lf 10134659209) (lf 10134659209)) (node (lf 16980091053) (lf 954862082686828596) (lf 16980091053) (lf 16980091053)) (node (lf 8929278100447367282850) (lf 91268860657676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260711)) (node (node (lf 11208532105) (lf 8855220860888101011472) (lf 11208532105) (lf 11208532105)) (node (lf 40136939708425) (lf 1008911876090347584) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930637) (lf 127553281785876) (lf 68727060930637) (lf 68727060930637)) (lf 3359067))) (node (node (node (lf 10134610055) (lf 1080971122617221136) (lf 10134610055) (lf 10134610055)) (node (lf 11216124835161333678096) (lf 7527136367765052981292) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311307530437) (lf 137999849750566) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576181) (lf 13288128560) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9346855575561) (lf 107214598225974) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558581) (lf 918829986730311726) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369941) (lf 9076428662987640897544) (lf 8389369941) (lf 8389369941)) (node (lf 141304157569248) (lf 17181491270) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 761877) (lf 131948912164931) (lf 761877) (lf 761877)) (node (lf 4362592305) (lf 7527136373262611120182) (lf 4362592305) (lf 4362592305)) (node (lf 16443613413) (lf 108861046964236) (lf 16443613413) (lf 16443613413)) (lf 3375413)) (node (node (lf 3020251147) (lf 819734302790434832) (lf 3020251147) (lf 3020251147)) (node (lf 128107668906121) (lf 1080973869248528456) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057627309) (lf 101165136543766) (lf 132507057627309) (lf 132507057627309)) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 130304812884109) (lf 918813494592765968) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249052438445024641036) (lf 1080980466318344270) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7449731119) (lf 8707691955289546227748) (lf 7449731119) (lf 7449731119))) (node (node (lf 13490069641) (lf 1008913530458210348) (lf 13490069641) (lf 13490069641)) (node (lf 64324987412501) (lf 1135001672419491884) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215151174) (lf 16845832248) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805928259766) (lf 7305793459875714990136) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14161207443) (lf 107215269314624) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371881738282) (lf 7084369478396991160372) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1585320401457348696) (lf 9076626821371245559816) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260681) (lf 134156257230956) (lf 3260681) (lf 3260681))) (node (node (lf 1466531) (lf 1080987063388209219) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 100061330128950) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 9529851918) (lf 15638257831) (lf 15638257831)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 116561319460899) (lf 2483200005) (lf 2483200005)) (node (lf 61026049777679) (lf 8855446040869469945872) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556295) (lf 9298240000213807661152) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657386792662138928) (lf 11140464678) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3020005381) (lf 1008901984982138926) (lf 3020005381) (lf 3020005381)) (node (lf 9002857885867424759956) (lf 810743596210094126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622493385) (lf 1130531063107223622) (lf 123709622493385) (lf 123709622493385)) (node (lf 1693418338057388088) (lf 9076770962947600744504) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 954862087049461892) (lf 954873085252239432) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389140541) (lf 900818886755680308) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 1153052355618258952) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 9076897093423981297774) (lf 3522845) (lf 3522845))) (node (node (lf 10846928735012479320070) (lf 8264916043329066860560) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687948871) (lf 900825484362317888) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080992019110461640) (lf 90169885884436) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359055))) (node (node (node (lf 2617319431) (lf 954842291477176336) (lf 2617319431) (lf 2617319431)) (node (lf 26941189365777) (lf 810742496698466348) (lf 26941189365777) (lf 26941189365777)) (node (lf 48933972369429) (lf 1130504671472320532) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880243) (lf 9076770953051996094502) (lf 16577880243) (lf 16577880243))) (node (node (lf 918828891648401540) (lf 1080962877555081268) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135802102669479) (lf 7822284274044454305838) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827019) (lf 1130537662458789992) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345000124) (lf 17181474884) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14563860617) (lf 1080976068271767619) (lf 14563860617) (lf 14563860617)) (node (lf 532543) (lf 1135006070466002996) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 972854491231944716) (lf 7047258181) (lf 7047258181)) (lf 3391789)) (node (node (lf 15637733513) (lf 7527082309176361648144) (lf 15637733513) (lf 15637733513)) (node (lf 57730333745221) (lf 8265096213702441074752) (lf 57730333745221) (lf 57730333745221)) (node (lf 59930162339885) (lf 9076897043945958047764) (lf 59930162339885) (lf 59930162339885)) (lf 3490139))) (node (node (node (lf 13355901063) (lf 1135014318145765392) (lf 13355901063) (lf 13355901063)) (node (lf 3557187603) (lf 8265006130714777223212) (lf 3557187603) (lf 3557187603)) (node (lf 119311307415701) (lf 16845684774) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513980628) (lf 14496235568) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 26939175854089) (lf 1135007172595253302) (lf 26939175854089) (lf 26939175854089)) (node (lf 1405158271937331252) (lf 8855355985369596788782) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1024093) (lf 8781316786604770230280) (lf 1024093) (lf 1024093)) (node (lf 141303352131776) (lf 1153051260267364422) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 12751913102) (lf 116554004594755) (lf 12751913102) (lf 12751913102)) (node (lf 141300197728441) (lf 8265006136212335362102) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547813) (lf 118756651761676) (lf 16443547813) (lf 16443547813)) (lf 3359031)) (node (node (lf 11745452171) (lf 7379562399781945344016) (lf 11745452171) (lf 11745452171)) (node (lf 8560262138234951729288) (lf 1008916274136924232) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9298240007368016167116) (lf 118757322850326) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342697)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674252) (lf 954842291477528592) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871749) (lf 138546787303502) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080995317913796782) (lf 118758262374436) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1006739467) (lf 1135014320024813612) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 9298113870836938735660) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038389123694614) (lf 1130537659237564472) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986913369) (lf 108863999754296) (lf 7986913369) (lf 7986913369))) (node (node (lf 3556941843) (lf 1008913531800387648) (lf 3556941843) (lf 3556941843)) (node (lf 2056381) (lf 819754093999734836) (lf 2056381) (lf 2056381)) (node (lf 123709958095064) (lf 1153030365385375752) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195149) (lf 17181818990) (lf 3195149) (lf 3195149))) (node (node (lf 10773348927598900822020) (lf 1135030264486920288) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115943859833552900) (lf 954863182332723254) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 107761669537806) (lf 16577781959) (lf 16577781959)) (lf 3293509))) (node (node (node (lf 11074084997) (lf 783715955024183312) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943850287122169870) (lf 6715398563727063498796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322848423038629232654) (lf 1130504670935449612) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 141303419347177) (lf 9076626837863919976486) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 95117487743115) (lf 1080959575597277230) (lf 95117487743115) (lf 95117487743115)) (node (lf 1499191) (lf 7084369475098456277038) (lf 1499191) (lf 1499191)) (node (lf 123159866671304) (lf 16846094424) (lf 123159866671304) (lf 123159866671304)) (node (lf 2056427) (lf 1153052358839484472) (lf 2056427) (lf 2056427))) (node (node (lf 10256777044238822162438) (lf 1008916274136809539) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499757) (lf 8855337974269622157364) (lf 499757) (lf 499757)) (node (lf 1990887) (lf 78074720927756) (lf 1990887) (lf 1990887)) (lf 3195173)) (node (node (lf 88859811120685952352403462) (lf 6715398548333900709904) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126457260597442) (lf 918839882334961728) (lf 126457260597442) (lf 126457260597442)) (node (lf 16040960235) (lf 1098959680723877908) (lf 16040960235) (lf 16040960235)) (lf 3375445))) (node (node (node (lf 4764852231) (lf 89619862044688) (lf 4764852231) (lf 4764852231)) (node (lf 62125695688721) (lf 7084369473998944649260) (lf 62125695688721) (lf 62125695688721)) (node (lf 48933972254741) (lf 1130538756333289492) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679221) (lf 9076897053841562697766) (lf 7852679221) (lf 7852679221))) (node (node (lf 9961448974183116652550) (lf 864791188510081078) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135801968320663) (lf 9298023799943902789678) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 1130537662861443182) (lf 2056395) (lf 2056395)) (node (lf 210014640652350) (lf 1153051260133146692) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14564139157) (lf 1135019269370642508) (lf 14564139157) (lf 14564139157)) (node (lf 12953575607) (lf 9298113875234985246772) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 101164465455116) (lf 7315693605) (lf 7315693605)) (lf 3408175)) (node (node (lf 15637880969) (lf 8264952072126085890064) (lf 15637880969) (lf 15637880969)) (node (lf 128106595147973) (lf 1080969471202082880) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057873101) (lf 91269531746326) (lf 132507057873101) (lf 132507057873101)) (lf 3440993))) (node (node (node (lf 9740205138888510980100) (lf 819749701120606252) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282405043) (lf 900814489246040108) (lf 12282405043) (lf 12282405043)) (node (lf 8117540287063797563540) (lf 140754334040102) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041811574325428) (lf 16375513136) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 3288473613) (lf 900827140743299136) (lf 3288473613) (lf 3288473613)) (node (lf 12953526455) (lf 1008901980485697582) (lf 12953526455) (lf 12953526455)) (node (lf 14832804045) (lf 82472499068936) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 127557845188696) (lf 3219847) (lf 3219847))) (node (node (lf 532497) (lf 1080980471888609364) (lf 532497) (lf 532497)) (node (lf 140750441922744) (lf 900819986267308086) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986815079) (lf 135249326424076) (lf 7986815079) (lf 7986815079)) (lf 3178809)) (node (node (lf 59926672416811) (lf 864770299064221712) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302231115) (lf 954875276826361932) (lf 5302231115) (lf 5302231115)) (node (lf 9298226494919463764140) (lf 135249997512726) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3309933))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 900799095546380304) (lf 59926403915789) (lf 59926403915789)) (node (lf 99740291179273090748661770) (lf 8265096220299510841420) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 91270471270436) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731907719) (lf 918828892922937388) (lf 9731907719) (lf 9731907719)) (node (lf 16308920467) (lf 7822338316140471222316) (lf 16308920467) (lf 16308920467)) (node (lf 48934106587207) (lf 138003205521456) (lf 48934106587207) (lf 48934106587207)) (node (lf 974903) (lf 1099008059235991600) (lf 974903) (lf 974903))) (node (node (lf 9731948684) (lf 105558351306816) (lf 9731948684) (lf 9731948684)) (node (lf 1581241) (lf 9298113871936450363438) (lf 1581241) (lf 1581241)) (node (lf 6510338127) (lf 8781397851398063046664) (lf 6510338127) (lf 6510338127)) (node (lf 3449251) (lf 17181638744) (lf 3449251) (lf 3449251))) (node (node (lf 303139) (lf 123158389325910) (lf 303139) (lf 303139)) (node (lf 614467) (lf 9298059833138968330294) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 9076870017950147264524) (lf 7449927719) (lf 7449927719)) (lf 3506491))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 34637904994343) (lf 954842291611795472) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960629901) (lf 1135023662652112980) (lf 130306960629901) (lf 130306960629901)) (node (lf 1974385) (lf 135250937036836) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 900815593925050414) (lf 13624270987) (lf 13624270987)) (node (lf 99517816152213) (lf 9298167914032467279916) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348809) (lf 1130531062973005892) (lf 53332287348809) (lf 53332287348809)) (node (lf 7852597337) (lf 129754720993336) (lf 7852597337) (lf 7852597337))) (node (node (lf 10182981059645083369476) (lf 1135014321366990912) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056371) (lf 7527136372163099492404) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 134149546344456) (lf 843877) (lf 843877)) (node (lf 3162391) (lf 9076843038133824847960) (lf 3162391) (lf 3162391))) (node (node (lf 12148056197) (lf 6715389541134645952528) (lf 12148056197) (lf 12148056197)) (node (lf 8412634141899923931268) (lf 1080963973643943990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040712) (lf 130851414065166) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3293511))) (node (node (node (lf 11074183301) (lf 864770297587589136) (lf 11074183301) (lf 11074183301)) (node (lf 131403384938639) (lf 8264925065921484406828) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 1130538755796418572) (lf 5839167571) (lf 5839167571)) (node (lf 140753663525096) (lf 1153030367398641702) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 112711552868493) (lf 900827139937992756) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633258023) (lf 819750795464851502) (lf 65424633258023) (lf 65424633258023)) (node (lf 680011) (lf 16846340214) (lf 680011) (lf 680011)) (node (lf 14020088509751603462204) (lf 9076689904751377694788) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12282159239) (lf 1135017070347386952) (lf 12282159239) (lf 12282159239)) (node (lf 16980123837) (lf 8265060178308352278580) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 90169349013516) (lf 1925283) (lf 1925283)) (lf 3162407)) (node (node (lf 15503646887) (lf 7822203192758487072784) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 9298077853035035983936) (lf 1646665) (lf 1646665)) (node (lf 62129722712141) (lf 107762072190996) (lf 62129722712141) (lf 62129722712141)) (lf 3408215))) (node (node (node (lf 10134560903) (lf 1008913528579162128) (lf 10134560903) (lf 10134560903)) (node (lf 11215908654132681342992) (lf 819749695953223724) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726248130400632852) (lf 16845668388) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 1071957873766367280) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745222791) (lf 100060793167926) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 8265042160611307880494) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402717) (lf 7305541231908302716936) (lf 8389402717) (lf 8389402717)) (node (lf 141304224686273) (lf 130855172161606) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 118759605059720) (lf 123151745400899) (lf 118759605059720) (lf 118759605059720)) (node (lf 1564847) (lf 9298167918430513791028) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 1153022669072302092) (lf 16443580645) (lf 16443580645)) (lf 3260721)) (node (node (lf 127555698196616) (lf 7527091316375616405520) (lf 127555698196616) (lf 127555698196616)) (node (lf 128107668906181) (lf 8265060189303468556360) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057823917) (lf 1071939182068629526) (lf 132507057823917) (lf 132507057823917)) (lf 3228003)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 90673421238057828838834188) (lf 9298059812248247402512) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 8855446073854818779212) (lf 1679437) (lf 1679437)) (node (lf 61030076637231) (lf 1098968476816900132) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1122437) (lf 94563771899948) (lf 1122437) (lf 1122437)) (node (lf 31339638579221) (lf 954857684640317484) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426781003847) (lf 138005219033136) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577872102) (lf 1108019656671526960) (lf 16577872102) (lf 16577872102))) (node (node (lf 10134659219) (lf 954870336271843392) (lf 10134659219) (lf 10134659219)) (node (lf 516147) (lf 8855446057362144362542) (lf 516147) (lf 516147)) (node (lf 778319) (lf 7305739390291907379208) (lf 778319) (lf 778319)) (node (lf 3383707) (lf 135255500439656) (lf 3383707) (lf 3383707))) (node (node (lf 1351843) (lf 138551552344150) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 8855355989767643299894) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 82472901722126) (lf 16040927463) (lf 16040927463)) (lf 3408193))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060943) (lf 1008885487811346448) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097464460) (lf 1080987063388209238) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722695729) (lf 1153051257985663012) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3020038157) (lf 107214061289518) (lf 3020038157) (lf 3020038157)) (node (lf 134702322458773) (lf 7379508373079091216430) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288981) (lf 1130538759554515012) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338862825560) (lf 17181376568) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 14295408773) (lf 109956397858883) (lf 14295408773) (lf 14295408773)) (node (lf 4362575925) (lf 8265006135112823734324) (lf 4362575925) (lf 4362575925)) (node (lf 106994141370981130044981282) (lf 1153051256106614792) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 1153052362060709992) (lf 3440925) (lf 3440925))) (node (node (lf 1368103) (lf 774698305979777040) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 7527172407557188288576) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175145189) (lf 9076770939857856561166) (lf 16175145189) (lf 16175145189)) (lf 3391821))) (node (node (node (lf 1105927) (lf 900827137522073616) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260750) (lf 7527082324569524437036) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916691) (lf 16845488142) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 134151559610406) (lf 16443662547) (lf 16443662547))) (node (node (lf 7527046280383705464964) (lf 1008905283517022260) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104703966975552176150) (lf 7379562416274619760686) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810635) (lf 1130538760896692312) (lf 1810635) (lf 1810635)) (node (lf 139104664527037) (lf 130855037943876) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12416376981) (lf 1008918477656555596) (lf 12416376981) (lf 12416376981)) (node (lf 1564735) (lf 98961818501172) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 828739301008605196) (lf 1876069) (lf 1876069)) (lf 3309863)) (node (node (lf 15637733541) (lf 9297942718657935556624) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745223) (lf 1080969471202017344) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930605) (lf 129752305074196) (lf 68727060930605) (lf 68727060930605)) (lf 3391835))) (node (node (node (lf 11208351879) (lf 1134986279256350736) (lf 11208351879) (lf 11208351879)) (node (lf 11216124835161333661712) (lf 864785691690139692) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 119311307530389) (lf 1130504672680280102) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664461525) (lf 972886377069330480) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1140973581) (lf 1008906383028650038) (lf 1140973581) (lf 1140973581)) (node (lf 3825655861) (lf 7822338317239982850094) (lf 3825655861) (lf 3825655861)) (node (lf 761941) (lf 78074452492296) (lf 761941) (lf 761941)) (node (lf 141304157569216) (lf 9076770970644182138950) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 761869) (lf 131954482479182) (lf 761869) (lf 761869)) (node (lf 4362575921) (lf 864791189248278582) (lf 4362575921) (lf 4362575921)) (node (lf 15906676933) (lf 8707754992490189996044) (lf 15906676933) (lf 15906676933)) (lf 3391797)) (node (node (lf 11745468587) (lf 8264961079325340647440) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874296258756) (lf 1135017065582280776) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104127590573) (lf 107762206408726) (lf 139104127590573) (lf 139104127590573)) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 846771849111306380) (lf 8265060158517142978576) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124496039062568972) (lf 1135023662652096590) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507192090799) (lf 107763145932836) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13490069641) (lf 1080958479508570156) (lf 13490069641) (lf 13490069641)) (node (lf 31339638464533) (lf 954857684774584364) (lf 31339638464533) (lf 31339638464533)) (node (lf 103366625961301253300994070) (lf 1130522266074546232) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577773750) (lf 107764488110136) (lf 16577773750) (lf 16577773750))) (node (node (lf 14161436819) (lf 1008911876090232867) (lf 14161436819) (lf 14161436819)) (node (lf 1564861) (lf 7379517383576880857140) (lf 1564861) (lf 1564861)) (node (lf 141302345490649) (lf 107761266884616) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293449) (lf 135255768875116) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 1080987068958376032) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 1008906378532208694) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577847527) (lf 140747018207246) (lf 16577847527) (lf 16577847527)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 123158389325859) (lf 4630683653) (lf 4630683653)) (node (lf 91276186993368266130636814) (lf 9298167898639304491024) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 61028197556239) (lf 1130504670667014152) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192107241) (lf 140748628820006) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5167489029) (lf 1008901980485607470) (lf 5167489029) (lf 5167489029)) (node (lf 9002839869819446395028) (lf 8264952088618760306734) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272277) (lf 1130534361642156102) (lf 15101272277) (lf 15101272277)) (node (lf 1693417238545760312) (lf 9003056044246666379320) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1237015) (lf 109962102227016) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 7822320306140008218676) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 9076897037348888281096) (lf 1876163) (lf 1876163)) (node (lf 3211553) (lf 1153056760509939822) (lf 3211553) (lf 3211553))) (node (node (lf 10847144912193109418018) (lf 8855211853688846254096) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 47834057990151) (lf 8265042170506912530496) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925227) (lf 828743699055116308) (lf 1925227) (lf 1925227)) (lf 3408207))) (node (node (node (lf 4764803079) (lf 954852740864573456) (lf 4764803079) (lf 4764803079)) (node (lf 62125695688749) (lf 8264952087519248678956) (lf 62125695688749) (lf 62125695688749)) (node (lf 46734814781461) (lf 1130511268542185492) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 1153051258119880742) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 1135006073083625524) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 864786791738638382) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056415) (lf 1130538761970434152) (lf 2056415) (lf 2056415)) (node (lf 9445872513899808129212) (lf 9076770969544670511172) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14564139159) (lf 1080976073842098252) (lf 14564139159) (lf 14564139159)) (node (lf 4228309039) (lf 954862082821095476) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 1062926485121531916) (lf 7047258149) (lf 7047258149)) (lf 3457325)) (node (node (lf 12416491657) (lf 810727102998806544) (lf 12416491657) (lf 12416491657)) (node (lf 48933166948361) (lf 8855392024062220468288) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792233005) (lf 1153056754470141972) (lf 68726792233005) (lf 68726792233005)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 783720904101576748) (lf 13356032135) (lf 13356032135)) (node (lf 3691405331) (lf 8855301941074556616748) (lf 3691405331) (lf 3691405331)) (node (lf 134704738771093) (lf 1130531060959739942) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513980596) (lf 15570108464) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3288473615) (lf 1135007169977540662) (lf 3288473615) (lf 3288473615)) (node (lf 12416639157) (lf 9298077843139431333934) (lf 12416639157) (lf 12416639157)) (node (lf 15101305045) (lf 9002677715489687502856) (lf 15101305045) (lf 15101305045)) (node (lf 1157563658807279808) (lf 9076870049835984470086) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 14899396750) (lf 116561319477332) (lf 14899396750) (lf 14899396750)) (node (lf 106115624304824) (lf 8855301946572114755638) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 127552744914956) (lf 15369543845) (lf 15369543845)) (lf 3408183)) (node (node (lf 1417261) (lf 7527136352371890192400) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258696) (lf 1080973869248593992) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9298240007368016167084) (lf 129752439291926) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3391851)))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 1062952877763625100) (lf 79170609201168) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 112713566560397) (lf 1080987063388209230) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913796782) (lf 127554355527716) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9814001136676590682123) (lf 819750800632234030) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 93091568025198314593337380) (lf 1008900880974135340) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 1130538758749208632) (lf 1777753) (lf 1777753)) (node (lf 7986913337) (lf 8560181064089500958776) (lf 7986913337) (lf 7986913337))) (node (node (lf 5704425491) (lf 1080969474624847936) (lf 5704425491) (lf 5704425491)) (node (lf 1564851) (lf 8264961099116549947444) (lf 1564851) (lf 1564851)) (node (lf 1153045214564942040) (lf 118756383326216) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162383) (lf 135256305746036) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414894044026257412) (lf 1135039058432458864) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747322053) (lf 8265096208204882935862) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781927) (lf 9076680867865308987406) (lf 16577781927) (lf 16577781927)) (lf 3162439))) (node (node (node (lf 13221568645) (lf 810727101253836816) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122137102) (lf 7084333445201925619756) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12322920488879339945998) (lf 1130511268005314572) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1153054011731837160) (lf 107763280150566) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 112709673787531) (lf 1080971124630487086) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772796967) (lf 7379517380278345973806) (lf 31339772796967) (lf 31339772796967)) (node (lf 778333) (lf 16846225512) (lf 778333) (lf 778333)) (node (lf 2072701) (lf 9076897063737167347768) (lf 2072701) (lf 2072701))) (node (node (lf 1237139) (lf 1008916280780783688) (lf 1237139) (lf 1237139)) (node (lf 8389107757) (lf 9298059832039456702516) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 666609713886167052) (lf 1892547) (lf 1892547)) (lf 3227941)) (node (node (lf 12282355879) (lf 7084333429808762830864) (lf 12282355879) (lf 12282355879)) (node (lf 109964519030918) (lf 7822338327135587500096) (lf 109964519030918) (lf 109964519030918)) (node (lf 15906726091) (lf 7231952420594004721684) (lf 15906726091) (lf 15906726091)) (lf 3391829))) (node (node (node (lf 2617434119) (lf 79170609111056) (lf 2617434119) (lf 2617434119)) (node (lf 35737416605713) (lf 7379517379178834346028) (lf 35737416605713) (lf 35737416605713)) (node (lf 51132995510293) (lf 1130511268676403222) (lf 51132995510293) (lf 51132995510293)) (node (lf 64329148440629) (lf 1153055656166457382) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 9731956875) (lf 878307492667850806) (lf 9731956875) (lf 9731956875)) (node (lf 7010591510958326464662) (lf 7527172397661583638574) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967398977738) (lf 1130538762373087342) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 210014640521278) (lf 1153056757691367492) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14564139145) (lf 116553870327875) (lf 14564139145) (lf 14564139145)) (node (lf 12953575599) (lf 1008905279020646452) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 8560117989505461846028) (lf 7852564549) (lf 7852564549)) (lf 3457327)) (node (node (lf 101166211170440) (lf 8855247882485865283600) (lf 101166211170440) (lf 101166211170440)) (node (lf 110514274869385) (lf 1135012667535835200) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873069) (lf 1153012774138593302) (lf 132507057873069) (lf 132507057873069)) (lf 3490145))) (node (node (node (lf 9740205138888510980100) (lf 878301994438541356) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148170899) (lf 8265042159511796252716) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 138001057775664) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 16509747248) (lf 2023543) (lf 2023543))) (node (node (lf 3288473609) (lf 918839888039215168) (lf 3288473609) (lf 3288473609)) (node (lf 1515703) (lf 1135002771931119662) (lf 1515703) (lf 1515703)) (node (lf 16980353237) (lf 90169080578056) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 129756868477016) (lf 3293443) (lf 3293443))) (node (node (lf 794641) (lf 1135023665269669972) (lf 794641) (lf 794641)) (node (lf 140750441906360) (lf 7822320307239519846454) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274567) (lf 8707836057283482812428) (lf 7047274567) (lf 7047274567)) (lf 3309881)) (node (node (lf 59926403964941) (lf 8265006115321614434320) (lf 59926403964941) (lf 59926403964941)) (node (lf 7181279307) (lf 112155958034508) (lf 7181279307) (lf 7181279307)) (node (lf 9298240007367613317292) (lf 1153049058022850582) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3342701))))) (node (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 7822320286348798918672) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772262603) (lf 1008918473160179788) (lf 15772262603) (lf 15772262603)) (node (lf 62129856700463) (lf 891802890870849572) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1122439) (lf 918841537910636588) (lf 1122439) (lf 1122439)) (node (lf 8929043885775664726162) (lf 918828887755554860) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254343) (lf 138004279394352) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 140753326932016) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731948680) (lf 107215269249088) (lf 9731948680) (lf 9731948680)) (node (lf 516157) (lf 1008901980485763118) (lf 516157) (lf 516157)) (node (lf 794719) (lf 9127198728) (lf 794719) (lf 794719)) (node (lf 3482023) (lf 129757942218856) (lf 3482023) (lf 3482023))) (node (node (lf 319523) (lf 131948912230467) (lf 319523) (lf 319523)) (node (lf 680003) (lf 918834384776822838) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 9076897039547911536652) (lf 7986798663) (lf 7986798663)) (lf 3522875))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 26941189316623) (lf 8265096187314162008080) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097464516) (lf 8855446078252865290324) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856946281) (lf 17181212708) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 900827139535339566) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 9298239971626505338924) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288983) (lf 1130533261996294212) (lf 6510288983) (lf 6510288983)) (node (lf 7852597305) (lf 130854232637496) (lf 7852597305) (lf 7852597305))) (node (node (lf 12147925139) (lf 918844280247222339) (lf 12147925139) (lf 12147925139)) (node (lf 2056363) (lf 864790089736650804) (lf 2056363) (lf 2056363)) (node (lf 942181) (lf 135249057988616) (lf 942181) (lf 942181)) (node (lf 3277079) (lf 9076870059731589120088) (lf 3277079) (lf 3277079))) (node (node (lf 99517413499013) (lf 7084324422609508073488) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 1135007169977696310) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404873) (lf 134149948997646) (lf 132506789404873) (lf 132506789404873)) (lf 3342663))) (node (node (node (lf 13221666949) (lf 864780748316999696) (lf 13221666949) (lf 13221666949)) (node (lf 855780147877691534) (lf 8855220876281263800364) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7718215763) (lf 1130494775464869902) (lf 7718215763) (lf 7718215763)) (node (lf 1990771) (lf 118758396592166) (lf 1990771) (lf 1990771))) (node (node (lf 112711552835717) (lf 918841538447507508) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633159703) (lf 8264961095818015064110) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558297154291384394) (lf 2097403) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 141304224719085) (lf 118760409858116) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159251) (lf 112155421147203) (lf 12282159251) (lf 12282159251)) (node (lf 12685058221) (lf 8855355988668131672116) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 7969732107153134878732) (lf 1990851) (lf 1990851)) (lf 3211559)) (node (node (lf 8486322024707295297670) (lf 783705505771405328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 954868679756595264) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792478765) (lf 9076680871163843870740) (lf 68726792478765) (lf 68726792478765)) (lf 3424599))) (node (node (node (lf 11208302727) (lf 1080953530431176720) (lf 11208302727) (lf 11208302727)) (node (lf 11216124835161333678124) (lf 8264961094718503436332) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 102762974708232082422267924) (lf 1130534359360454692) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 64328208916533) (lf 1107986671322202160) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 783705509597364358) (lf 100066497577014) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076653868811560468630) (lf 8855337970971087274030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794717) (lf 76974940848136) (lf 794717) (lf 794717)) (node (lf 141304224555201) (lf 134153707094086) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 118759605043336) (lf 123158389325902) (lf 118759605043336) (lf 118759605043336)) (node (lf 1581121) (lf 9298239976024551850036) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 107761535320076) (lf 15638241477) (lf 15638241477)) (lf 3309873)) (node (node (lf 1400875) (lf 819734302253563920) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 109956934778952) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091597) (lf 1107967979624464406) (lf 139104396091597) (lf 139104396091597)) (lf 3309923)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 918813494055895056) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 9298167931624653324364) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927759) (lf 140748494602276) (lf 7449927759) (lf 7449927759))) (node (node (lf 13490004101) (lf 1008900885470511148) (lf 13490004101) (lf 13490004101)) (node (lf 64325255864371) (lf 94563771990060) (lf 64325255864371) (lf 64325255864371)) (node (lf 47834326425623) (lf 1130511270958104632) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805928259766) (lf 140753863868464) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14161191059) (lf 105564055715904) (lf 14161191059) (lf 14161191059)) (node (lf 516139) (lf 9298167915131978907694) (lf 516139) (lf 516139)) (node (lf 1843423) (lf 101164197019656) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 17181769832) (lf 3178761) (lf 3178761))) (node (node (lf 1368227) (lf 1080987063388209187) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 9298077847537477845046) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 90169483231246) (lf 16577798375) (lf 16577798375)) (lf 3440961))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 25841409253391) (lf 1080943082923016208) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 1135030259721961558) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792662171752) (lf 1153052357497307172) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5167521805) (lf 954858784151855150) (lf 5167521805) (lf 5167521805)) (node (lf 6936804533563976614036) (lf 810743595673223214) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973385289) (lf 16845946950) (lf 5973385289) (lf 5973385289)) (node (lf 1693418338862825528) (lf 8560262128882793775160) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 14295670933) (lf 109964249645128) (lf 14295670933) (lf 14295670933)) (node (lf 4362575917) (lf 8855301945472603127860) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 9003083039456151584776) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 9076897090125446414440) (lf 3473693) (lf 3473693))) (node (node (lf 30239724199943) (lf 7822194185559232315408) (lf 30239724199943) (lf 30239724199943)) (node (lf 56630151028807) (lf 900825483825446976) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638241481) (lf 1153052356020912142) (lf 15638241481) (lf 15638241481)) (lf 3457357))) (node (node (node (lf 1006706695) (lf 918841536031588368) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664227982) (lf 810742496161595436) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089987672217763986) (lf 1130493676355878932) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 16443662515) (lf 135251071254566) (lf 16443662515) (lf 16443662515))) (node (node (lf 918828891648401546) (lf 1008905279020490804) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93696104730989123407757334) (lf 7527136368864564609070) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056413) (lf 1130533264412213352) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345131228) (lf 134153572876356) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14563860629) (lf 1008918473160097859) (lf 14563860629) (lf 14563860629)) (node (lf 4362592311) (lf 1008905279020580916) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 891789696731316236) (lf 7315726437) (lf 7315726437)) (lf 3326247)) (node (node (lf 12416508041) (lf 6715425569931664982032) (lf 12416508041) (lf 12416508041)) (node (lf 48933166964745) (lf 1135012667535769664) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129722466349) (lf 135249863294996) (lf 62129722466349) (lf 62129722466349)) (lf 3440987))) (node (node (node (lf 13355835527) (lf 1134996725959720976) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 7822284272944942678060) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 1130511269750145062) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664461493) (lf 1062958370958917680) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 26939175854093) (lf 1008906378532118582) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362543159) (lf 918829987267182638) (lf 4362543159) (lf 4362543159)) (node (lf 8389369933) (lf 6789068426640514777096) (lf 8389369933) (lf 8389369933)) (node (lf 141304157438144) (lf 9076843028238220197958) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1279072875734794252) (lf 138549404860494) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4362543153) (lf 7822284278442500816950) (lf 4362543153) (lf 4362543153)) (node (lf 15906676901) (lf 9002902897670079692812) (lf 15906676901) (lf 15906676901)) (lf 3424565)) (node (node (lf 11611234443) (lf 8855256889685120040976) (lf 11611234443) (lf 11611234443)) (node (lf 972888033719779464) (lf 8855392028460266979400) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 130307497500845) (lf 9076680872263355498518) (lf 130307497500845) (lf 130307497500845)) (lf 3228009)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674276) (lf 8855355968876922372112) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12249124504285601153036) (lf 123151745466446) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507192058031) (lf 108862657576996) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1646729) (lf 1080971124496269356) (lf 1646729) (lf 1646729)) (node (lf 64325255864357) (lf 8265096202707324796972) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 1130531062167699512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928259766) (lf 8560172056890246201400) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 945853788350218387) (lf 1008911880586788928) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1548467) (lf 819754093462863924) (lf 1548467) (lf 1548467)) (node (lf 141302345474265) (lf 108860778528776) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326217) (lf 17181802604) (lf 3326217) (lf 3326217))) (node (node (lf 10773348927599370608674) (lf 1135030262339436640) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681079912863791333380) (lf 1080963973643878454) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 101164599672846) (lf 16040911047) (lf 16040911047)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 774708755769425936) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943850287122169894) (lf 9298239956233342550032) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028197523471) (lf 16845438984) (lf 61028197523471) (lf 61028197523471)) (node (lf 141303419363565) (lf 101166210285606) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5167751181) (lf 1008913530592428078) (lf 5167751181) (lf 5167751181)) (node (lf 9002857884217955877012) (lf 8855247898978539700270) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564368585) (lf 1130537660177088582) (lf 14564368585) (lf 14564368585)) (node (lf 2072827) (lf 9076843020541638803512) (lf 2072827) (lf 2072827))) (node (node (lf 47832446984199) (lf 109956934729795) (lf 47832446984199) (lf 47832446984199)) (node (lf 499765) (lf 900818887292551220) (lf 499765) (lf 499765)) (node (lf 1876131) (lf 1153055654153191432) (lf 1876131) (lf 1876131)) (node (lf 3277089) (lf 1153056760912593012) (lf 3277089) (lf 3277089))) (node (node (lf 10847144907794593103878) (lf 9297933711458680799248) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 8855337980866691924032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449976939) (lf 891794094777827348) (lf 7449976939) (lf 7449976939)) (lf 3457359))) (node (node (node (lf 1543626759) (lf 954842291477438480) (lf 1543626759) (lf 1543626759)) (node (lf 35737416622097) (lf 8855247897879028072492) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135158293) (lf 16845537300) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 9076870032243798425638) (lf 2007157) (lf 2007157))) (node (node (lf 43433863553039) (lf 1135014320561684532) (lf 43433863553039) (lf 43433863553039)) (node (lf 135801968418983) (lf 8265006131814288850990) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728715) (lf 1130534364192292972) (lf 1728715) (lf 1728715)) (node (lf 9335178535360133824700) (lf 8781695121958818873412) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416360585) (lf 1135019267223158860) (lf 12416360585) (lf 12416360585)) (node (lf 516151) (lf 8265096207105371308084) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 1098955282677366796) (lf 7852630117) (lf 7852630117)) (lf 3506477)) (node (node (lf 15637880997) (lf 7822230214356251344912) (lf 15637880997) (lf 15637880997)) (node (lf 57729259970569) (lf 9298113881832055013440) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016382146554406048989228) (lf 90170020102166) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375457))) (node (node (node (lf 1122313) (lf 810742501865848876) (lf 1122313) (lf 1122313)) (node (lf 7717969971) (lf 900814488709169196) (lf 7717969971) (lf 7717969971)) (node (lf 134704470204565) (lf 1130537658029604902) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513849524) (lf 15838576688) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1140957193) (lf 1135014320695902262) (lf 1140957193) (lf 1140957193)) (node (lf 12416639157) (lf 954858784151945262) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 6124994647185017716744) (lf 15101305037) (lf 15101305037)) (node (lf 3187075) (lf 9076897071433748742214) (lf 3187075) (lf 3187075))) (node (node (lf 14899724438) (lf 1008922877850550356) (lf 14899724438) (lf 14899724438)) (node (lf 1153027620231151800) (lf 9298023804341949300790) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 129751768203276) (lf 1892455) (lf 1892455)) (lf 3424567)) (node (node (lf 26941055131685) (lf 864770298527350800) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044953874296242312) (lf 1135017065582346312) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8855504637150434525356) (lf 130851950936086) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3195245)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 1008885487811280912) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 1135030259721961550) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957436268718) (lf 129753378816036) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 9597722763) (lf 819750794189783086) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 1080958476085805100) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 140754334187576) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986815065) (lf 9076689898154307928120) (lf 7986815065) (lf 7986815065))) (node (node (lf 3556941829) (lf 1080969471201927232) (lf 3556941829) (lf 3556941829)) (node (lf 1564843) (lf 8855256909476329340980) (lf 1564843) (lf 1564843)) (node (lf 140752589668572) (lf 127552476479496) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244303) (lf 17181868148) (lf 3244303) (lf 3244303))) (node (node (lf 12148121765) (lf 1135039060579942512) (lf 12148121765) (lf 12148121765)) (node (lf 117111747289221) (lf 8855392018564662329398) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 9076689875064563744782) (lf 15503777959) (lf 15503777959)) (lf 3211591))) (node (node (node (lf 10000375941) (lf 810737552788455440) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943849737030778894) (lf 7379481350381815316524) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322920488879339913230) (lf 16845471756) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507124990184) (lf 9076680881059448520742) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 112711552835723) (lf 1135002774548742190) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772698647) (lf 7527091332868290822190) (lf 31339772698647) (lf 31339772698647)) (node (lf 761939) (lf 16846258284) (lf 761939) (lf 761939)) (node (lf 1711436585663037500) (lf 1153055657374416952) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12282159251) (lf 1080973869248479299) (lf 12282159251) (lf 12282159251)) (node (lf 1024061) (lf 918833285265195060) (lf 1024061) (lf 1024061)) (node (lf 1892515) (lf 9076464693983683182604) (lf 1892515) (lf 1892515)) (lf 3260709)) (node (node (lf 11745419399) (lf 7379481334988652527632) (lf 11745419399) (lf 11745419399)) (node (lf 1035937878814244998) (lf 918839882871832640) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726059) (lf 7305739396888977145876) (lf 15906726059) (lf 15906726059)) (lf 3424597))) (node (node (node (lf 4764917767) (lf 107212048089104) (lf 4764917767) (lf 4764917767)) (node (lf 62126769446957) (lf 7527091331768779194412) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135043605) (lf 16845553686) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 1153056755678101542) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731956871) (lf 900819985864613942) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925158) (lf 900815588220796974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 1130538762775740532) (lf 1810525) (lf 1810525)) (node (lf 210014103650366) (lf 118760544075846) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 101165137297544) (lf 10939449422) (lf 101165137297544) (lf 101165137297544)) (node (lf 1581247) (lf 1080962874132316212) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 8707691942095406694412) (lf 7852564517) (lf 7852564517)) (lf 3506479)) (node (node (lf 127555698213028) (lf 9297969740255699828752) (lf 127555698213028) (lf 127555698213028)) (node (lf 128107668906183) (lf 8855446067257749012544) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104127639725) (lf 891795194289455126) (lf 139104127639725) (lf 139104127639725)) (lf 3514795))) (node (node (node (lf 1188989884648439812) (lf 864785697394393132) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16308936883) (lf 8855337969871575646252) (lf 16308936883) (lf 16308936883)) (node (lf 9002984002601856041108) (lf 138001863180336) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974963) (lf 2097200) (lf 974963) (lf 974963))) (node (node (lf 79724190736521) (lf 918839882200670272) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526453) (lf 954858784286212142) (lf 12953526453) (lf 12953526453)) (node (lf 16980353229) (lf 8781388844198808289288) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 130856380121176) (lf 3326211) (lf 3326211))) (node (node (lf 794689) (lf 1135023662652096579) (lf 794689) (lf 794689)) (node (lf 1597507) (lf 900819986804178998) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 9076770938758344933388) (lf 7047274535) (lf 7047274535)) (lf 3359035)) (node (node (lf 26941055082509) (lf 8855301925681393827856) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996939) (lf 1008918473160114252) (lf 5167996939) (lf 5167996939)) (node (lf 1957999) (lf 1153052356557783062) (lf 1957999) (lf 1957999)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p29120 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x387c7138693048609042a086530bea1b2c194509f8532049284eccfd00aa38241228d8f01e6020438b87890f4e33f402a83831c36427c1dc85872139427e70d8487213b3894347864b0d52388a84dc0751fa9426632585710a95425e2b8847120213d7e1c48f5ea12b0b1c40447a38056009c6a2467b8cf61e8a849c58709220ee2848c7d50e29423e2cd82e580d20f02171c2e3063a0b92846c03901fe414a02bc05701360012845c67304fe17f2404c187210d1c7e404871ea113061c0db902700fd421e2bf805d037142161c583baa107061c08582bf0372420609d907f8e9619ee3ff8726857301bc1df42b585720c5c15a467789ea12cc28d45fd8cf614cc33b45f98bfa14c42fc507d89f241ee371851ea0f313bc05884190baa082c83bc81f0eab201c3aa50758cc2198c5eb50738dda1482838c1e9047541be2ba81aa903308ec40c881b0eb541b62dd861a897b180c25e506b813e0322834c64b0ce9419e18a90658a1e05e2831c4f90dd941861b18365038d417e1b082dca0bb14bc298861aa0b71eb440d87b4a0af415c7858efb0d523a8a82cc57d0afe390282bd0571e021a9c75050578d561a9475440ed81da34ec07d8d92a0ab027c0735053813e0332828c6b70ddd1a5632586788d231a4429d8694a09f39dc73c86271ce941362f886eaa09713dc81d504986be0dd2823c3430a470d7c1bc45218a461324290504590621e1e18987930f0d410e165904190561dde40887769ee73dcc26e503f8a5e186a076c0f501da354281ec09f019540ee287851aa027404c73a5039832207bc0115019a032020280dc055203540de2c68618a06b0b040dc503386ba0dd2818c58b1e530e0c1db4eb39e521a9c3528eb29e533af43558f28a05f165c30c4eaf870601841dc469b8d3a1a6c757502d8562056c15b502b831e16642a55029830e0b1c03c81b9204f188438741138226113a812d02513be197c4eb50258cc2198c515502380fa1cee39d88150e211d8e4048762a04316940db901f8c421faa80ec8130ec12096807882500f9406e1c183b700fa40663ce882590261c3a3ddc825104e1eea80bc6991989316664d829518b14056230881d0f7f20443df50139cf61a6473e501187120f9c01e83a68ca3152c35c865109b9403e1c181870e8a1e740dc8687077140361f285b2a01712cc37a500986a20dc2407c81d0d621c16382880ea00f0e041cb500590261e720ccc1850331400e07b80fd1aa14006123861c9fff16342d94ffd8d72193426e4ffb8ce21b4a7fcc17706ca187a069c3fb09c6104a067c0cf0012034a7b0c3631ec119b627d839d085119a633686690a95130634186d888330cf42ea86c2882b105426084189fef138425585129feb13bc2e58f4a8dab13fc36a437d8c063c6a1bdc37d062a0dea7f9c04707451bee00286fb0df13f2e0398fca9fe33d1c3eb4fef8ace0e827f6c55503313fae2cd864b05aa1a4a71dc4fb085938e671c869f1c75394e35586a11ca53fa60f682149fcf15d402483a48f371f543cd4fe5902a1cea7f1c64b0d251d0e2c88fde8e031c043a14fe187160ef27efc38b077d3f762cb859f04913f561c58fd49fb706840114fd9863209327abc5ff04991ede7ab87b69faf16ec30c4fd58b3e0efa7e9c18f038d3f46094812d00453f3e0f6824c9f9b13ec23d4fcb8b360f0e1c583c29f93167c1e14fc7831e167c0e34fc5868a0de23d9c8270f651e663cc87238ffe1c8a3fcc8090ff13f0e32586728ee313dc214470b8e161dc27e0c6b70da93efe40a87968f87209c3e14fbd8e561f62383c7070f6d1d4e40d87529f773d243ec4fb98f86209c40b47c98fbe1f227dbc7050f8d3ed63cd87d50e8110be27f842e9f670d0c5054fb18ede20443964faf8f2e20543f64fad84c609644df4fab86a60d645664fa98cc20ce43604fa78b7617d27d2cf910c613e8e41288270ed53e860f682489f3f163c2d945ef83da17bc0d182169f3b14bc3474f9b8a76150430c4f998a5e14c430c4f4f8a1a3d3a7cbc5950d1d3e563018f871f2718cc7c8c825104e2002386c81706ae1c3441286de9f1f04c41cf8482900b1c1c4024f6b86763daa7b4c2ed1ed13e362858f8b8dba3e267a388169f0f143430186d89f0b0d0c1ba4f7b866e3dea7c1c3431f030c141ba4a7f8322064c1944a0b83da086a401c8031416097453f4f7f863209227bec6b7069617c436b4f7b89e619843604f79869e3da2395c81b0e551c0e38183709eef067c1a382149eeb03940bc4f73822605da3b6c81b0ed93dc61c6838f09b93dbe251844508c93db603983be9ed713cc2e686c29e8707b41a383289007097c13189a88e073d243c644bd867a1734318880110061c3438187b310321b0c25e8f429ed309c41654f6785fa05927b2c4f30d813d8e09781669ec3050c0bb4f5f8ae20e9a7aec7390c43204c3a2461f8c3e14e43104f5b90620dc43c8c70b0f213d6630286850db51f86301850d0d0a1b6237bc6f70fc214b27abc80710593d5636f8f5384763d46416875d900e1d727a7c6030dbd3d3611d88010eb3209c3ac410d821a008a7a5c6310d86200c7a4c81b10313d1e41388249e8b0dd418b82de9e87130421e4f4185fe0d041ba4f3f868e085a398c825104e1e2a384c7090e613cf66bb8d510c5235e279dc09702cd3ce612c86070c65) (ReplayFast.packedGroup 6 0x1c543ea877d0e2220543cb900b2176074470890d50a9a16cc15d855d1c4615342948e270d8e0f042a085f3081a0e5422885fd06de0a2417943c18d8e19d41e0828906ce0bca012ce17201615343298e1b0b0638147948e15071201542a68e09203601f401287a30846429c1d2501b8a56149438a87d50e9a06dc10f82291c4218d48364f2980aa00b42ae807d1e52388a2c1d0df031e386c70b805500ee160a329c05520161534295852521aa01f438a870f0faa204c3a68725203638140db90c50c96388c2ae8e150ca6403280dc54d2036388c2ae90c99c2a42ec806501b8a9a192c34982bb05b6375c09c810b1b6611d48738e26a017387c2ac8e150712402c2c890e0a017149470b8055201620962c9858f1c0a389485f90d51049402e02a8e1f0ab238542ab8e230a9a402c70d80810e2e1e243d390b71c4a3ca632585290a4a1c5c38a87890faa1e9c3a683b9218a12247948e04a0170e241f28471201e0e9c6d980430c1b05a46a243c18d8e402c33942439c3a090c30683c11c4a406c70881d11c0a061c029858908b7116c38a87d50e9a06dc329821f0b223824114906d1c4143060c38053206b162481a501b85a2386c1e080838d463892040c0810002020a1e0c2d11c3616441c583c11c0a014c22d8711102a1e5c80d8e110556439285ec3db0b650f0686f82d11c3642f400080510106375c38882db102a1e5c1e050bd85a2386c22d8711102a1e5c80dc5910ac61aa47138e230c76439c2d9845107b6385434ac381005a0e62329c6350d29183670e860d0485160e04087170f121e9c2c181c70ca642ec2d94583a16e38942c9838305b6375c24483b90b06388431a85bb037a1872807c3892181183670b8055219238440e88e05217a437415d860d21aa1a4485f460d8b16061c02a90bd036e087c1c1807d20361c44387881510261f8c8078e250b1e43142a086470a5a183471086350c3942f602a90bd0e89432602a90c91c36435403e87150e1e1f54409874d21d238142c590dd201e0aec85a50e980aa432470d90d500fa1c543ea87670efa1c5c3c487a70e2220543cb83830ac6063c2c990e905760bbc0e3821f1c12099413581f50c4a403470a8397081a17dc2a085bb1c42160c1dc86870d263892874c59321aa0e0c2b190bb201a38541cc839708a210348748e250d3a388c71386c7214217ca874c5932176382486a83830ac6403470a839908a2389c8738e230cc620ca873c64b0d8e19ca85dc63b1c4d3ca634982db1bad090e70e90c704851a5671082291c110aae1c082aa88b716441c590bb00f90aae01683991e52116c34a8e23055636ca86fc1d11c210f062c8838b07821a4c1ed864b1c2a437c71150e59c2a43861ed83bea1bf00b47944695805a0e6479484511c46159434a50bb878200b485d50c78b220f0a85dc3db1c29196e0c38589058e06e2168c59107160f7c1df42439c3e387470b838300aa42ec86a807d0e2e1c543c487d50f4e1d3412182bb21ba381432d8e1105a60b4471290931bad196e70e805521aa01f438a87d50e9a090c15d90dd1c0a196c2c18e21218e389a32dc0551c3a435403e87170f121e9c1c190e11bae424c38a87d50e9a090c15d90dd1c0a1df438888150f2e1f8c7128e1d0b260aec1c181bd1c12389c86f865b21c7388c86cc64b0d19196e32d883386de0bca32dc6630532196c1cc8db30a5a385486c88330ace430602390c0a1c3015486a807d0e2a1f543a682430576437470287170f121e9c1c190d71c4a161c34183b8a1bf16d42db8e210c72187286ec1870b1606e2121c05521aa01f438b87890f4e0e0c03b82431bae436e84990b484871c543ea87670e2220543cb870f1026090c0aa8e1084870e0c3488e250b0e403c34e8e051c461594704836f0b26063c70481c7043e09ac13286250b9e16cc12183971c29436622884730732385286bc2db0d214356012802d005236cc70a84730712159c860c3e5074d42ee70b8e1f1c36432470890bb03a2381285dce1b1c2e01541c1858b217e430470490c91c220b542c7858b030e015404087152176434e3ea874d036e434611490cf9c42433631c8e26a197089c0db50c980aa0e0c35186a90102389c7128e230e2e1c542c7864b0f121f543d3874d218a381434982db1bae12241dc85831c42431e31c81bd0c3d43160c3858b0372430e15d8692a183375c80cc48920320ee285dc58b030e0e0c3888715102a1f543f1874d036e087c85d50bf9c2e386c02a8e25203242da85ec8130e1e020285dc6930a82191c30e852d0b6e388285cc21f086e42a471050b78706161c24383b8a16b1a4471250b3800e005c2b88471074d41fe0c382bf027241fc0dc50b18faa1d32857c4d3084d42ae0c383c90702169431286271c4242ac3a3874f102a1e243f187970f4e0e5c84985c51c4a14b42ca90ad8c8e1a32855c187037242540db82bb1c4a087c2ca8f970a82186a854c5950d2e150431150a7878a0204852c0fd1c11428e11481b6a1431504339509d870209ac132862903ea387c71386c70bea17e42a0840d0ce611441ca4f298702157422c83988ca707040de83ef07ea159c2d882439c1233f410f83c518ca0f6c1f28e171c360e0c02a909d1c42160c1b780fd01021c5c38a87890faa1e9c3b383b91e5209ac1328487086e18a40fa8e251b1e)) (q (ReplayFast.packedGroup 6 0x363c387807181e601e202bce17004a0f2c70a83cf1c36000c70e81031b664354026805703a23824702858b00e2389404d8dd700d6363c07990b900ef1d14409870f00f101c6001804d004a385c1e78e1b0796385470e83c50ace16cc02b8e0903a238142c590b31c460e0c71381870c7218ec7108e1f045216dc2ab81b70e8e20543f190ad0a59015e70880251c2e0f3c70d8003009a382403b807100da375c1ef80571c49000e70b80251c3a000c0418e1b079e076c67e426990261c72041ce1d03b6020a115c2030ab2103c29440839c12387467e805521aa020c2bb85930b1a38147108187045206dc3a288130e1e02e607e807881370154085809a810733f470480fd1c1233f470e8025078a0f2c70a856703a238142c581870b66435402a808281370b1c248908121b9020e03c90d30e29000e70b809b1c22386c70e80831c22000c7028e1b004a0f1c70a8e1d0ace0f14704858b00c2061c2d9822b1b1e089c0db874510261d8405c422b804a0f1470e8e1b078e38542b385b30c4a38440018e05079e33f401e8e090b160184048836f045603ec6a290cf013e162c0308187045206dc3a288130ec2099c0fa80c884573844704836f0c4a43440e3c1872015026e04d8e168207159c0e3409b800601dc67e8153000638140308e111bae01dc67e858b01363894248908302b236ca05cc0f50c4a0dbc135409b800638140308e111c12375c241874510261dec15f807719fa05646d9809b1c2a425c71182991065026e001807719fa056470e858f000638140308e111bae120c3a388150e4236cc01a810b013641b4853409b9bae042c7088451024a0a64871407780ee0772001ce1d0136386c00180550a49026e0128e1d079e149202bcd8f1c1238742c9818f1c220e0c01283c500ee0f2c86a80f31c2a01e41c48567201a1c4440a86f90e361c8415583a71fde403c021840d1b663514081810b0136015c05c88530406048c70f883d0bb6426415a40039c12387470882d721ae389400185652035000e70e802503a633f41e580031c29071e239900e80070e2470e8025078a164c0e98cfd21aa16cc312818f1c220efc1d38fef008610346a280f900f21c4438a88150faa1fdc38d87690ece0dbc13581c70d3a1894713863b0c72387c71085b70406175c2ec8269017209b4293852b067e08ac1118f6500060bc440b82790e27209c3bf8312877f0efc708452583a633f21efc2c3092200941e28e1d0796435470a83890ace0efc1d3900f008636cc6a2810b01f204ec03c87270ffe1c4a1dfc47120350b5e7048e1d03a6375c70e8e11004a33f41e590d51c2a159c07e80790e22205439082ab201e057a155c45108e611c46d98e230216427a012ce1d004a0efc813806f1b1e01a467e80731bae01d4702804d002e38241ef8e1b01e6406404082c70e221c5471288150faa1e5c3a690b90a4a16141558e211c2a433416b43df87be16441dd502780e601a403a8cfd009a01bc6c78e051c22375c15f90191c110b5e2c882d6a033061c07982270102409c0d943bf804a38741df81db1c3a406401250b9830e432a852c0fd0101406670b8cfd077e013480c806b02aa05140a68d8f1c3636cc078802900f61c5c3c487a7216e42d280cce172172381467e83bf009a375c85d90a519fa385c2c583832032386a85dd0d500fe375c1c187170f121e9c8498e2505fa1a4285cc1d1077d42c61698690877f021c1df50a79c4616fe14c845f02490efe70b804d077e01c403581451c0a384467e8d8f214e386c2df8e250b16061c07880810e2e1c543c487d50f4e1d3481890b9036d429e2c590d52112089c704509d86be05ca836c5650c9619e4339869304f60d2415743bf9c2e05940268e111bae33f486a807f0e2a1f543a684831c0a0e0c38b87890f4e424c1df8e2489070afc86e43bf83861a42012ce1d004a33f41df802519fa38740ed8482a06b0aec34844839c2e120c6eb81531c3638440e98e050b7e38942c785bf1c4a1aa471181431fc5120e708805f0706074c70281870b160afc0dc874f0e961e243ff87a70e4e0ee42448e1b02b236cc1f1c10b02710efe1c5859107c60efa23fc47f0996120a2dfc0610b7d40761a182148c1b18346d947a187120e9a38fc71f0f41406e34e8e228107163c041500b836e09ac794d01d0e8931967cb8e20904b163c86c47a38a661a323bec35b05ba0c5c1ba46cd90261c92012d0a50049194e15f81b885e70e2402182f28b7f42dc1ca8583830e40d2294c5b70bad116e07480e68843087c073441d87060b1c84990dd072b42c43d242f388460e9216cc421083a137216bc5672179090e2c5838305760b5486e8dd70e9e12243c487a70771009670e82430a561494805802505b20b5c712802505a2386c0e886a31c21071e10f82bb038d0b5e292900b004a14ac16b82d99c0a014c22d42d7a016020485d8711102a1e5c0c7854d201600942c8838b18ca16cc1ed8e15005a1574711864b0a9616fc179868f05ae0b6419442f38a9a14a436686750ce60d1c22885f9081a0e52012c5251c2e01544128e17004a42fc02a900b21aa01f41798e0520363822179d00b0a9a4324704805521aa01f40e88e11031e1c543ea87670e2220543cb900b0a9a157471182f3038e087c85d836f213a0f067eb8e2085e7382402a90d500fa) (ReplayFast.packedGroup 6 0x61c0da476986ca3dd2399c7930e651b4e3ef86d28ecf1f7c3ee474f8fbe1ee23a5c7df0f611b363c486cc8e2f1e2438b44058faa1012002c7d500091cde3ea87a48e4f201c3d7472190221dba2dcc81b0b711b4640d86d08d9f206c367471d90361eb236ac8270da90276413809c8e33209c3b947158ffe1cda2dcc7f50b7114b63f4852c8dff1f9c29646fd8fca14b2263c7cf098d1b5e3e884c68dab1f2c26346d38fa6131a368c7cd098d10163d4840486271e0c18946cf8f020c4a04ec7190139001637e80048d9b1bfc00246a58b2e4212340c06121b90ae61c582b88cf7063c8304653831a41ba089c38f0225192e03090308bb31adc36a45c187123fca236c35d1f0911761c48fee88170e3420541ab831a06aa1d1c38907450ea61c483a8889f1aec2e043c18d6e1b4a1dec6b70da10ede35b86ce850f064c14343a5871e113a1d0c6b70dad0b5e19f8f6484f30e241d2424387120e8209dc59b004901d603a8fc682730e247f3409b89fe3df2001c0031c2e04e4030813b1c09019609e8022800709e404d80650716000c70d83e10779087631286188007026c00186ab0d3e1a947088e251fd6388a04dc27905ae019c6eb809b00be385c2cf8fdf00060f0470882791bae026c02f8e1707c20eda04dc3c104f20b5c03381390486167c04d421984320c6410e43df8232058a1e0c279039e0b5e6eb8e0500ba04e4001857f030e09e416b83c507ba38542a983df1c1211cc8438e210e9e165c3c483c087bf375c702805d0272117470d82bb058e38942cd83de8557131c18982ab0fa50b5e02e813908ba386c13c80691fbe000c2cd82d688bb017409c827907330f84172c0691fc1090e17282790272000c12182f31c4a15ec22e8e21073238142398e0888bb0f8403483bf8b2e3f7a1ccc3e100d23f52179c3e10716423a16ac56d05e50aae3ef8784848709e400185510aa6388c84b8e148273385c13c80030272386c1e686ab0d3e384471281cf1c0a090c3484139855604e2161c7890e9d0aae0ac8278827709e41df81cf1c2104e60018e171b660b0c09c869f1c4a1a4400183cd0afa0e0c15d82d51bae122409d867b077104e622e8e050586385c0018e1b05560f2470a800304f2425c71186991c4a36cc2368dd702161a4415d880902721d2a155c2c31c3611747028db31c2e0aac1cc8dd6883b16543464399800615f420e8e091c4a0e64711855108e638842ca85d90f121d3c39045d9800615f41e0c7f307810e6620e8e250216000c2be8279212e192c70a8553006a0e6415d8c6508e7061c2ec43998006154c20e8e250afa0e0c40486cd0e8e42ac40a8e1f0f2e15ac713839908a2439a155cdb3026a000c15584728bb308a43159020872f407c2d242ab84f2382470d8187000615f41c190971c2a154c01a839707721e7c3d288150faa1f8c3cb87f107321694228862d1c4e387c155856b0d8e191c3394397830e0e5c86e82bb0d0e42d21cbc2791c36425c70a80350006154c2be87470e9e0e5c40a87890d021f8c3cb87f30556389a22ec2c3039e09e222ac0a501cd0b0e16182e4876f1aac70d42c39c22000c70b827905860f2470a90970e290b0e13c82c302a6375a1cbc03507061d1c3a788150f121e5c3d3839707320ee41db845d08aa14241fd84c70bb2125a161ce111b66385c13c86531c0a019c1614653800615f41c18279083a194c3538e250e8e1d3c71188150f12425c3cb87f31c2a154c01a90ab0732387c228871d1c4d04e63ff872702710f061e085a48d9b04e4306c6cd0fd50b0e13c8097012238440018e170b4238240ef836f0c1a0b0c09a8d8f01ea42744f942c384f2025c04887670d223894161849116fd1d9e0de90548ec3206c3de42e585ca386a3a2cffd022613722dac187046606da155c0030702154c1cb852d0b4a10342da86250b8a387c2b582aa8e4b0e041cc41b9830e06e2329c1870afe194a390d035101109e613c8e088e3b15ac87343df80061a947f18e2285cb1c7400142d78d3e389213cc2790716000c2d082e503c109e60018cfd04f2168470b872103c20154001857d07b21c946d9802900fe0b5c38b90b70f1238943f983de8e4b0154001857d07060f640a682d71bae12241dc4721800609e438ec6ab1c211c6e0c390a28e2b1a9c71146f9898e17663e388110f9d175e2bf90b88aaf028426e452b80de0f0a293c5530af218ac2d2427984f2386a292c0f900f911ce711846d0d323892236c2d50d210f7e2ce82d307823f8c2d285511c450f0600186250c5a18ac1e08e1e877f000c35386a11c46389432583bb8b3a1a3213cc0030b42079413c81551bad09e600185a103c209e41d3c38b05cb01d47e442ab8d8e17ca13cc279078a33f402880030b4207940f08e1707060b5c84990b11c4909e667e80030b4207940f082ab057609e4028800307060f4486d82d780060f443ce88130e1e4292168c62d0b490aae13c815b1b66042c014805100060f4403f870f10261c9409c4279a136385a09dc10b0275026e1e28fde810701cc168404d88da1372012c38b1ed9000e70e80030b220e2c026802480af0e2c172404d878a0eea001c003009a021c67e404d8006013470b80251c3a0f3c1e58e1b1c2a43540818db300ae15dc2c9858d0b1e38147108e25030e3824114809b036e375c3a2806b1026))) (q (q (ReplayFast.packedGroup 6 0x38243a88f470eb2460e37082c5046d1dee27e83490ef546060de82fd03c5176e2ed85e30a9545fe0c8818f048d45f628384e70da145ee156824e83e707cc126517987120e34213517789c6446a8bac66b0cde152a8b7c1e901ae45ba8b9c53b0a5e19e2863c3f7218e0fba8b8c363028605ca8b7c25322db0d643098f54a2d70d8c0a48172a2d30d7c379516782fa211a8b2cec91a3e0f2c77051218c6e09222dec5bd081538e62778e392241458e197825122c5093e2b981aa837f06fc0ee424b849e0c7c125441989c6427c20c516383d2082a8b0c5e7084d457e3018f34a2bb06f4171515b8cfa0b7a8acc2f105de2c528abc569035542fe36e900b05e242fa8aac683222d454e3e28f4920314546341844507f613a47f986dca29f1a145b4514d8c2608ea8a5c6610cc62fc289bc4f9226d45263098f530dc1451e1ae8248a28b13947d4478583d2094c3c25143868a1b9c1bc514186820c041bb513f896a3d8a89ec30520654446888881ca27709243d282dea2731bac1bd473386763e3c33287331046448289bc6e71f8144d627786c2a2671a1413890450db944c6341912f901e0b5a896c6b120161b727abc0d51ead08263898751041144ae7c4901aa2530a440b744c3882e130c2895127837a0922892c6e506f5448e0f48255041544862ea84ef0d89447e7a38f4ea23b13bc20c511b87f6105a88cc0910606059a88bc4450946125a88ac3532227180c2868fa4a2231efc232510f800a1bfa886c35306e117762f285dd0a95442e1a990d38a16434a884c3530db91f7e1ad87dea20f0bfc1bd5105860a1e7a881c7c9092d44060cf827d055d43fe2838faea1fb1a1435847bb888a128c34184650f761b7287dc09102bd43561a590d487bf04d41ef407380e6059287cc4f70a3543c606090f0a1ef067c15750f58b2616ca879c6050dbd43c605d8022a1df134c21650ed872210a2875c56d0f411f0638186c08e171c2c3e050e983860b72873c6650e4143967b28410a1c7031408450e187f6104286fc12f08f943760d682c88e430ce439050d589f2435286dc6850dba402c3575021832a4082226c44d022d435e39987c0a1ab1b8c85150d38d061b72868c8171f511c8614f8721219f207436050cd833e4324865c6c7042d43260cf82b0a18b0d0c7f550bf8cc61ac285ec2c90eee20ac7d750bb8122041a85bc091021110f61fd843ca16b1ef421650b389de172c858c33f0d8542b609782b2a157021c0f250a78cbe198459a50a584420b22851c5e91f81427e41087670a2542663429093a01a3eba847c0c5043542262758fa89f4b3e9436f50878a1e3d827f6c68b04e23fb27c2c3651f09420e2cd9084a1031edc21c507f8a1a41e61fd9028854309c4150506f8c261b7a836c5390b65418641490319e923ea2814c6df0f6e10f2813c2b720470c8c10b5021814e086280fc0a702dd406e275865f0d81406632f82d6a01f1a1479a500d8d62402e382882a9fff1d2c4174ffb888a1b847f9c6d3105d3fbe3df84609fdb41143704feb86ba0de27f3c4a91dd93f8e28683ad0d16128422284929fab1a2c36e4fc99e8e3eba7e3c50d1f5f0d5c34286dc9f1f0cd427480b71f17048c0b74f8581c241927bec30506f53de628683570d0a3e2c7d44f7581c209327b6c09102011f263e4882e9ecb1d2c4104e538816137271cc81f0e4e105a713c21503e217ca712c47d08f2388e02387ac9bb306f41234d0180e63f8267cc35b05f60dda67bcdd919f2018402f8cf699f33764680805d19f13766028805300aa3762710c561005d01c60278070821b01ac0864e1f8b1606da70ec02f01f2408a70dc09f0211385e2cb852a810303dc0404e1589be40ea1dfc06f077d384621e86d78e0e1b5a704c7130ea2082a41ec57510791cee2af829b00f21cec0cd4e058c9e0a1a6ebc03f026536ce3e284929b1f010c1d14d458aaa00ba67ec57500920ea2632c02d00fd14c62a085310cf1214e2aa85790c561fa4017483d80921e82092c12503351ec602387b090671c9c36b471b8b0a1c6a40ac2971029209e03987429037158480348158abe066a409c407089d204613d82e08863164415c4125886204920cec289033920261ad8f40900f401c7d785a4805f00bc0ff81988fff017415f81b88fef0d1c50547f5818a10aa3f9c35d1e811fa67f287ed0b491f9e268851a8fcb01842c5871a8f9716343e547e386860dd439fc31f04351c8e82286da88631c8c39f442b8856133421844218b1601843108421036d11be2f5863e809b11bc02647df85f60dd2189c75506251f7608b80228fab1a0c5e4447788ee0ea23e9c5390be51f462cb83c28f9f13dc21347cd8ace09e23e5c6390b651f1e4ea82f113ed1ef6269851a8f73143c0ba47b188ee3d7a2ebc0590bad1ebe2bf81b68f3b154c2d24395872a1a02325c79d0c951eb62b682788f533e647ff47a59f3610723cfc6e906f51e763d382c3036d1d167b887448f2f014481447938afe41fa3c4c053211111ce2bf847285a3153c1684785867a41e23c1ce531c7108ae314822a8f030e0c849448380c2120a34dc6990d351dfe0c28fec8ef71adc7fd44c18a1613023b9c4fb1f1d065e0c28196833b06140ce419b830a066a1cdc38107351dbe1758f788377061c0dd41b3830e06ca1dcc383077106de0c381b6836b) (ReplayFast.packedGroup 6 0x2f7a943c123250d4ade0d080c704311c8e3918b0d256b180c57d47238c0a1c8a959c03901953e061af8f80a56309c47bd8817255f1a1411843b78bce0eda956c5b10c89093e0ef824f03c54aae0918663053d4aa62c8854aa54f16c41ce84b707ed08f632b823ca54b0c5c17052a3888a118a950c2ef16390c4e14a828d0626081a3aac3350ea94a7e1af91bca53b0a441034dd9a53a37626b7c3ad1add4a7619191c2a5370a048e1529985f20dea94bc3550c0a142c7f647558e521cbc389875506213d160de835f1e89093e01d824e86230c441458206a52b050c3be529386ae1a2c8218fd48d9b046c08f86cca523181475d423d832a0a7211cc23d061e08e2947cf7b251b3e2486950e789e6048c873528b8a5e19d2944c5650ce94a1e7d8829e8e4313cc3905285a21e1bca921c685248549b65b9926d17bd4a0e0568a72a5030d748de527f86a63d3a6c0c3031b0149f60088007019949ee3488ec0a4f3007400780c8a437069490d5277869219c427e83a0a4eb1a147ca5273868240ca938c5d5181949be25f8496a4db0d5c8898bcaa4d715a42b282b4a3ab4754539826117bd3f361ce8fcca4d32f2c8e88bc0a4cf15ac2fa50778322063c124420da0ee0832932c56f0be9498e34586e0a0bf090482f521d8a7217d20a4c149028e008a6c0c27b243935766ae8d630d4e36026aec69d0d3235727e4c8170a1a3f228f1c6b923c5498600380e681d7341c6c980eb1aa1497e3e48492929b25344a88022a4bb205c80d521f855e15cc15950e986c643a28e7c27b239d47a68f4921f15ad496e286914880cf077c0f280671fa5443e27f910ea43f095c1298a72a21f179c1d042c586b21d6416241b18256487a0d7c1b1035e443a92cc8291eb108c61aa8f470e3208c438952578b263f4a92ac04320d545361ac80d722993d4e30283591ea643ca929c3590477181411d525186be05e2927c4fb084d48d691a8206a49b41bc60e524b8a1a2f2a8ecd1d902ed169e2d3863ea05314348145235832a48d2924c323054e085a7acc3551eb1491e29e85430c310dde1af8376a48b1a1476052438d062e8a88fc357223d49061e48d16a47f09ec16e523d82ee01ac0bc51dfa3be085291dc8171e8e3f5291cd05502e5489e1ac9226857b16a42a5422f857a08ba91bc8291fa948d608c82aea467018c82a5231874a1372917c35921a51c8e3098c1c8c670b5c3538632845f0d54160822f0e45408e81186e0a45b0d645e592278c2614349138f510dc148ae9138f5120dd408e3098bca835306a4811522986be3d02874c14921d1472628590f29e870d947a145e58bca4722913c61301ae08f2912c3330d8108c611886daa447067c10c52218bd60862903d207055d43361a490cca43f069415a521d837a46e290dc12b055d48662f385d8a42f17ac10b506f8a1a41ba90ac04308f5484e0aa8176a42304bc13e920ca1df1324877520f8bd640f2162c2c5046d01960a08064a41b04f4226520b87a23a8a904c5c30cae408a903c26f0e2508c61888231059148167a486c2a40709f47a151f181ca47c2900c1a702560ad28e8d11d1eca47428ffc1a7207947f60bc809f23b947ee33982b2a39716c48e551d789f6475a8fcc39d0855474627785d523a147de20491dca3eb095c1318b0ca3e70c8c18c82b0a3e3038c01151ef911e224c2a54995932226542a551ed8b9a2a228f5c27d004547a612b825d1489479e020906aa3cb0d441a78ac6a3c709fc19451e187120e2c1f64f9d8a663e728efc1ef01cd47760bb817900d6039a8edc0430751476609a82caa3af0e7421351d584c6097455151d3834e08628e8c0b12235204e0f88812a39f0d8c1945027868e067c81351358b9644d28e6c12f08fd472e04b841aa3930d1c0d4861783da085a30ac6150c2e152a86dc35721b51cee019873aa33b15fc8ce479380ba1e4a879c35921e5464e12b9192a2df14348b750c9868e432285cc059217110161c284049fab0d5c7ea481b806e206a70fc0611c3d1e0602f87809d670d7c8324eb19d661a64350869f1d610c362b7830c88ef15c423b5137868a44da329c0490ca5471e28784b50a3947161a4812f0ce20aca8e1c1bd20bd3f562858fd4a383070430b8fa0858b3d1c36d82c50e2546fe12c9008a37b1b947e251bb8a1e1ba428f4dd986c237628dcc14306c60b728dbc323062e067c10b5023868e408c15851b58666406a8d9c5f10bb1107e24686d08837067c0f2430d808208440d542cf8836107c26e42cd859e0c34166467b8cf605da3d7c0530f5d11de0238476a363001c7ef4397872e06da8d7c30503b93ed62b08fb4a35b03142f951ab82ba077a325c0610c953ed601b8fb4a35300dc2b08198a34f0b7434851a58b2242127dad0071f6a0662325c58b0c95468e2a99006a343146c37541258abe0a6c09247978b121e5a8cfc4b9210946762a785a4a16313cc858519ba06a1a028ccc62b128122b621b88aca32f0c0c0ee5195842a17e203bc05300ee1c6a8c8d1912326269c12a89fea327094412c89b4a32326844e5825f137941b62b1906d0bed463e7ae871aa2f701148bd518d8e2201e28c5c06108e53f5e2cb8fd6a05716ec81542d385a61a3a8c4c2bb0d01461e29c85fa8ff71fec3cd9006a30b014c38d4e09812a16c41f847e98fd21dfa105c1e90416)) (q (ReplayFast.packedGroup 6 0x4d8634c8c9aa6bb1a9c9ae935f8d4233329aed0970d42337a9add35b192232d429386a70d56328465b909719614d6e660857d0c56149c2d285511946324c3558cbb212e330a325c2290c954d662a9855119553d762c590b91eba46a29a4c3452691066610081989a8f08046a34a17a6b228dc2ea8a16a6b3173c2e68a18872f15fc1cb53558a1e0d7c0bb4f299a523c141e78eea8a4b14947754eaf80c208a438d8f2904cd149678283ab26a9009e01385248ff7014c03e422b8b163aba018c40f00621fec11553579d360f1c74a53559da60f1c7755353852e3b3a9a8c11908fd4d3e0018f1f052e3ab29a6c0c504314d2e1a283bca6931b9c1e0534789e6144c7dd82d6a2730c0489c50ad84f60bdc856480f901e48929a2c3430fbd4d0e12f8370a4330d143729218a6830bac1b8533f85e23d6a99ec51126771bcc8d95111894e1aca822c1e9208a43ca332d0890cca444299cc68309314a5617d92949e8b0be47a2526d85fa49b2964c507259106c618181b0a41b04a4906506f86b241ba8e3c4f5238d4cde01580028f77142c3dd4fed86ae3fb2899c357226542fe1a990bea66b0d5c55d41a98aca06a23d8c2b10f620aba999c33d0d81069e18a82e08097069c025520586664812998c011000e0342924c56724914cbe2b883a89b53349c0788da881df03ac07980ef19cd476e00880070191167e2cf854a9d3b2c1424f8b0a9a1b108c8ed4d0b9a160f246864e979d2e0f2c74e532d86920e82995c5d51aed4ca618e831505614c860c69320a3ff0d1c10b91ff04354c9e6e581691ae94c961eb8ec6a64717a493b524980861e82900c347034e480492482aea643064410b531f840207fc6bb45c18272090c2e0857105694c762d48fd2a14315ac85085faa5734ae44fa531b8aa6462a98cc5670f414c5e7ea8b6ea4930d1c924523189fe109a13ec27d064a09fc91852e3860604bc971530d831a4c3241dd3171076094441b531784ba095c43a531589622eca989c0c300454c4629b85450bf5461e2979186a61f0254083530d831e0772985c0d102114c2676f8efb07a23472983c56d0485476e2b691daa60b0c7418a82b6809704ac02547dd82ae05443ee530382fa2782980c14b02ed4bfe1918319056d4bf68db92f98606432297ac4a7095a2f42973cfdf0a760e9296ac06b00da48fa95cc9c104a226aa94dc25315a947ae53f91eb065101a60348106a52314ec2978672a32f018c0368e0b833e465a6a9cd53040a382a90fc4b1095a2ec28fdd21f23f538e62ea833d1c713d6e1a98f5b21a54a0e2a385350cf149be9378fa8a4c743cc7c491348e431984390526184e24b92915c5730ce947568ea92d516c9475633092f4a293194c0d5856f084d400e7558deb09223a6a7c5c3cb127933d68018ce701f6341a412c17b122d1d7e0bd891a8eab19940918cf48e9f002493045d982a205da291c1df03ba025c2d944bd82f62cb220bc297052a36ea11dc303034a02340ee420b82f6148c5ef84bd041646cc5e0834b015e13c411d8b7306ae2f2c286860307f62f6493188290e3a1b4420b84450b862f4c27e8fc0849f0cdc127423ba2e23d8406a84c90a023f045e585c30c06446c82d843c8417148c8ea84bd04162f6411d922a849f13b47c5423b84760c5c96f423b9ec213241e0814305fa36040de915d104a093a105c52314e60cec94191d517be12f456b835903d208ec5b9820b0bb22f641a487551659082e302924b041517662e185cf0bb22f0211dcbdf15ae18141ac814322e23d8406a8bd90a0208ec30f8bcb0ebe37948a4874f092210fa260cf470981148e25e83450a45493627e8478897b3df4319817b1efa2f2c25e929709e60bf41818b73165a41843f0522b96e61a2c3488e90a1a34b9c8684fa186e249343c544bd9efa12f4319c17b17c112f60bd8633097a4be47be8bcb259239fc07a80fd1f42180c5ec8b730fc21a2c4168707087e0eb45da80970d2234e27d0c1431f4206f43d282e28c6705ec7be922b15ae4ae497c8b730c3e4a443028f59105220b47a488050c6548ae0bd8f7d02863d84280836325f22b5c5e592b906b243cc9158829035a3d2491f82d70cc22cb2936c13f253512f67be92f9097a05ec93652fb9eb63f52936d1d514e6173493644bd9efa475497c917101aa05ec53984bd179541e6286860320f14be67be929782f62f7a7a8cf5104711d560f4929686271d54189816ea49b3d1c92652f786ae498a97ac65f16ad4bce1198e34853f0cb414f52f1826a1dba977cb4f05d62e52976c32d065e2952975cab505d62b1a974c3330d85157e2af8198a5cf0ce496146518b3619428fbc4d323ed4b960f483350d9d49c67d385bb207d47b68f68c0f154a173c61951eda4e2172c8f65271a4e22a8a8d9c34b23654b4e0d092d2a5c712dc79d52e186960ca296fc1bd05fa46e296ec15302ed0af62d682bca5b712740b052d98d0e128c35852d78032004c0734f659eca446a96ac66318514b4e0638214a5434b4c9508b2ca5a70bc41768b72853b09c414e4fa1837a0d847d052d186ca14fc2a2861920ed4b3e35c828506514b3629f85450c314b2e00c800b01954b26285850d182d4b1e2ff86d8a4c7142c93152c5972a4b0e13892aea5830ce489a52bf834202340f252bd831a063c0ef52bb8c3e3a2a95cd1f504b6) (ReplayFast.packedGroup 6 0x32fa16fc0530b1a0b7c1e283d11906175c38d83fd998232bc1df8c4c85bf0b0435c86b7117a0b042c688e118da0ff43f8909105be014c160858d11c231b43f89091004e1fac38d85d70f5e087c6548c4b187a027c2dc909518ba01ac32c8ca1084203a40a6807d0052315232cc6bb190916e665486bb26e232b21fed35900a61c6c2bf81b905761ebc10f864b0b4a18942dc86990cb200b41c087af04b60884029871b0afe06e40c387fb0e2242447df91a307fa1a5232cc6b9195a3e5c65445b98c3e336a1fec6590dfe0ff42dc925898db15fc02981b9057630e464586990d22323261cc6b90d6e22f2470cc8300a61c6c660858d26de1ebc10f857f00a606e416086b90d6e16544708c6d004e331461c864b0d320aa4637830d2456310a637c6b90d6e48ac66c42a98aea1aec35b82a9033e336462184230bf530e62c682c10afe014c0dc936f0b2a238466287eb200a30e2636c57f0d721adc3879091200a1fc4115861f0c4a16943438551117a337a470d36f0b2a165c35c86b719721a6465b88bd855248aa325c62d23390b7e01682de8b1b0b040eb8cbc85bf03f43fd42c1858200040f142c1858216a416f4395a2b22da41768b2285bf11d466342c1831a15a46358c6d0b1a1aec35c936f0a9632bc651802d07964dd4325832506420b7c16083950b621e2634288e0872b11d463d42c185821a0c1ca464b864e0c846468c790b161e242d8924704923374114864b0c0622f23c4c5b30f123384114863919b90e561ca822a98db000461b4c6b8d761ae41c592a898cb1a9c6614c358aea1ae435b8c648d3f1adc34c869f193611c4948458d8b1a323c9b78c6b192e16a42d5c475193d163600081e3000230d46378c91079631b41938321031a15a463e8c710b5216ac2c68249193208a43258ae78c062b9a638cc7d18da1aec19386b90642152c6388249193208a432588a70c0616c445e4c71a48e18e464f4c6f8d761ae40c6838b18d6325c2b492a898d700042d081e298cb11c43394c6187ae319262dc6831589314634188ea88eb0c6c19086b7036b0dd43764001839607540da84750001311e62d8cba88eb0c9419091a687c311d43394001a6d600040ea8c5107c231846358c470d423242623c3c9188d31ae65c83c91959318684b8c61193a1a9c66f4c618d424d8262dc3d31945314600083c505c9311e65686a1191d06d600083c51a0206d210ed363043906d69b5800103aa06d23c1ccaf0792328a1f0ccaf079a08769af8c94836b054c0da83cd197506d664886ab196100060ea81cb03b20c841928c510c42000464b8c75190e08746308783196606d417983e119aa0b7c9ae80248f0700040ec8c510c42075464b81cb18ea321c10e8c6100c2387c340871b043e0aec3c190a919a106d60ec81cb03aa0004643935b071631443108c9718ea1aec19384db09aa0c84267818d233609246688585045206d462382c10ca23352623ccd1194a332464384cf09b215bc2b98ccf19a611e422c86290c7e2c0a10ec6bb00ba1ffc15f871b0aee06cc9b38cd08003314431081d503961aec6358001043a15fc62f805d0ffe42540db871b1932327410f9370800300042bf821c8003072c0ea8c5118d61884000821d036e06e410f87830c4240d40dc478398a2188438d900503aa1e0c64e8c992336324461cc68b04551e0e628862109aa0c842c1814b18b602448fe8169188908760e58c7280031e0c7e58783039607546288c6b0c421aec0008061043a30e41149371196930e6640831b06420dd41b78fc2843b0c9c35c8321043e09240da8595218500060e581d519021e0c0008c5118d640bc3f787630fda3efc35d8327064231c402d8c4726ca087c124859526de31bc8d1840d06de0874135826701f607d48468c38a6cb320418d832106ea0dbc26a8321012e02444f980fb23fa30e27e1c09715991e0e0e581d50f0632049b280610d4232e2640cc9100c231b23c1c1cb03aa32041cc8fc30f05466e19081d507320e2c0ec86bb0d720c6c26a84cf031a165c30c854b0ade19141ba90518a3641427e1c3991f861a7c64e4fc387320b043558ccc9903072c6288621190206d46394c81839607546288c6b0d76087c6408c7904523374642c5970c4532060ea83990d3f1a8434f8c9498d718846358c7d0d4232343558c8505e6466c6404c5183aa076435b879526ee321c63e86a7191615cc3508c8d0d56321484b8c7f1f86154c228872508ea00d4628537783b2072c0ea87eb205e32f29bac6b90d194dce297868ca6e31654311536f8d761ae40c683890aea152a9b5c1d919794d9e10f8622a6bb31d416083270642165c1248cd10452025c55e535b871631d464b86bb064e136c35c84d50642133c192818d0aea0f74328854b19aa0b7c2cb82c1049233441148abca05f1aec26d84d5099e06349ad838b205e15d4328935ca05f1aec9b38c6d191e15fc293879d19321894817536787161aec26d86b909aa133c0c693670ca2152c2cb936b26db1a84656536b8a4e1a8466e536999ae149c65353678ade15cc9b3857f0d4e31da9b3c2d10d4e33629add35b26ce4da464986b926d61a8420e8caca6d71e7435086250f4a33129b4c57d0afe31c29b3c6bb0d7206341c485750a9616549ae53658d4231e29aed35d26c71aac34f8c9ca6bb4d7464a8c9d212e)))) (q (q (q (ReplayFast.packedGroup 6 0x219408c85350a8e0e243af830111a2048c4bb847f0cf619d263fc1b7127a046479d4c7d8126059a33dc389071e13f423d437786ee1adc1c68389071e13f4026847886ef0084007897702660d241bb8021001e04cc4bb8c7d029e056c35b88f10a7a0e342a3838f130a1a4c343867b18fe254427f84dc8cf714f400b83891d3237bc15f867b1c7d31fe4c288f10d0e151c29e869318fe0c740bb4c7f8d6e0e341c78c7f1af6103c78a86c909b931fe206800f003a43240684c7d91e214f42a389850d26128c3438f0298f746dc864437786ee23c429e8547130a1a4c25186871e550dde478853d0a8e056c4c286930d0e3b041778377123531e61c4838f0cbe25dc097848109923d82465c65f119531d64cd85d51125232e33088ca98e31a0c4c24c6d812a0fca499cff10a251c961c583890e4921361c6838922c10fb6636884d0b620fb2426d03b036e13d449984f9128a197c19f84df18da148437486c1109a205c4978f851e8e41bc4534c6589f21adc1c6838f18c931b61c5838918da31be04b83ee98db30e41f64c3b9e8e49fa1f6cc3b07da41cc630c4f9207530ee1f681b70a421b8c8f088fb128a213481d8f8509ea24bc453893317d741bc7c491b4909b06dc426817b11f51a7e34f89550baa225a34fc5cb0b9a221a1f6c1b70a8614d41c5854707120fb429086e70dd225144a0903b09ea13dc4998673125217cc32f85cb1e251a5613890e68b171a5473645258d6e1bb2133ce6f1c0e08146a741b7836e0e2c133858b078e0f4c7704267836e1a7c1c5800f003a30ec1e381d9000639ac0488267235238840fa80c91ad5099e1e2869f036e312461d83c703b2000c1c58e6b0712074c720853d0a6a1cf43b185b30a4a2fac312863b1dca3b8c114820104cd30ee1c583891d860e2c1c48525071230ec31d8ecb0c723b34312869f1cd231240ec81d3000638f41008eae989306dc624858b07120e2c34f81db26ae0dbc7344c49836e0f1c1c58c4906de39aa624c1b707a60f1c34f838b1dc2076c74d458b87160e2476183cd1d9106de1c481b71d8d116e0ed837a836f0e246308c49078a14f429a85b318c206dc77e838918920e2c31d8524836f318434f83891892074c723858b00c2076c75081d9000639cc1e28017003a08046378c6d0e721cf46d086210ec606dc10f836f1872189422d826c98df08048d44c6d84023d72632c50f09b925b64808393121910de21b896c8fff16143ff4c6187163b7a62ec1ff1af9312676383c91df526061d689068d3f1a7c62448d79302198c46b4c57875a259a62ac5430a7a14d42a3899512a2172c4cd4c4b87120e3c926407f875a01fa624cd1d07160e2476383cb1dbd31161b28178987b13dc8bc4c3b878a30e629e85350b652fae1c583891d860f4c770849d0a4a0f1429a87ca8d3f1a7c1c5838917d530d61eb924097d734541e38d168d3f0f5434f48e1868e43da45ec18903161b3a3fdcf4720dd1fc627990e521611fae1b281768f0341bc4b347378a1a259a392c09307dd1c5e1c583891c111aae28b85151ee11a7e1c58389079e3b0a34bc45f07351a5674184911bc5169629785390bed15562aa85a48cb3143c28e46518ce242b2325d0870d2106662ad81988c333ef428945b989ea146a2d5c37b06ea0d14375459f8b7640fc2f9459b806e1c922ccc4f92691163665a8cdd090e332a239c4d5099e4142219c053072d0c3635d903685eb1aec19383210c32187c2cc824685bf10cc36a42d38d72167416942d18c2618145f541bb986e0f2c651407798ae31cc6608c83005203f403b40f3986e0f3c65d4081986e0f446574027830e1924163852d058606ea000c001195e063401380810ae607240e68cbd18ca324a040c6bb0d720e2c2cf407f8c262b52000c001186e009c0e68cbd004e01fc9b7859d01021a9c35586a1199a30d466f4081804e01fc9b7859d03921a7c64e407f87a215f402a802703920bd403f8c7d191e326c04081a5033e03cc16f879c81e700b43f687f11f7e42448d1807d081a03a407c80f31876414c624407f85ea009c03f82d10d42108466f42d180aa1ae435b857318c21c447df867308a216e2040c6b90d6e48aa03fc2f5195631fc1e8857d00aa11cc3d387370e2e1fc403f808105a200a461e8ca718aa0ab41864473804e0f442398c5d26da1ae42ce82db0d2d11ce35c8781077632b217ac02703920bd43538c8e85eb009c0e483d100aa00b417a87f1212201f435380fd18f9108635c83ba85eb15f43ce86a705bf18942d542a98d720aa2013c02718e50b061868108804f00040138c368553166c3464027858230e42c682df0c421fac21083d10552320c325874d2122014c013857f0d761adc9ac85a50c4a0bd434c8c430cb2336217ac58d05be18843f5842107a215fc2d2862500a60b041548c8308e6192c3a69091004e194434a86910b2a0bd49b4830d18811a5635d86b71e2a311432cc21124c9194635d861926ea3372154cc830b1a0b7c3a690910c421fac21083d100a6009c32586510b1a0b0417a82a90d22405a328ccbf061a30fa2dcc55307ae1a52210c58d0582063461c8421071215d42dc45d78d323c522dcc6bb09b613542678caf1986194480b4421858230e416f86210fd616349ac842107ae328a210c57f0b4a18940298c83195e11cc3258cc11fae) (ReplayFast.packedGroup 6 0x9ae478878104d623c4426847f248e1c44007801d019623ec86286371f6523ee00e800f019621cc42785430a6a20e42fd80b72655213692392810e2111fe923853d0a8e11fc34685350e220d741358f410cea18e4478800f003a032c0769013048a4a543af80fb1af511fe388835d11e209ac29a800f0a8e0e2400e837b2282032c33a8cf502ae057423f884d1e3d23c629e85430c46237607090ba91af25b447d48d1801e007406843e187c20aba465ced31dd60f2c69448b79d463a541e48e9a91270e2c1c48e751cd20f24735480786a60d5c46e441f883e10e23f7cfeb0c451c462a1853d0c4509ae1c4817d02fe09ac215917911261e0493c863586863e02135d2470c4a150c29e838b071218dc31a8ed31dd639fc78787110afa1e743f7876326ce09aa2a9c553006e201a449c4c90a8614f4311886581c23112426c8cb11ad20d62a185350bea13dc78b869f8d3e267c44d85cf12b51e060be817f10951d7e3428c508e6f000410b471187160e247698eeb07923c3a361c001064e0c6c10b467b8a8614d41c6838924f210a421584ff0be9100e199913487e7244c4c088fa86ef0e2c1c4837722ca0f241c7c3d11a290dde1c583891d8630d4770411d875a10e203dc51320621f62016c4e509c6256a010c021023a246a010c02d13360d4c01082d7102e3d1c449402d80f6234445b8353004200b44c284ed0f75008603d88d106ce00b429e85470cae0e3c4cd834900421a34379898507821a0c2648dd51ec20dda010c38f133601ec468800f0042007400b884d129a13c4198802d0a8614f429a854706a6261486988290e5605bc05380b723de17a4911438f871e0dbc03d88d106ce0fcc33d84030ebe20d4432467b8cae00b449e867b06060ad40ec838b071236f46df83cb19dd19ee097867a87e70dbc03d88d1005a0e2c1c483f3127a06dc361871102b61e02388c02d0d860c0c1c583890e211b0e0db838b071205740ac8dbd1b820f246df43f387160e24201809707e5100e25b867a871f100c32b807b11a20e241c7865f12ee13ec097848088071af40078021003a005c4a6840318ea170c32b807b11a2197c4bb812f204d100e0078021003a005c4a684ef0666195c03d88d10d86208c3c88c7911e20d3c177837080f701ec4cd866106ce1d7c432807b13360b5c40e870518e21cda03dc3670ebe2194016853d0716151c1c482f100f614044c2868d0d064424414882b0ec21c144b389770e6e195c2018c4b02b2056c25b8d131d323e2c74f473785e21ac4357849d0b421cda4b3c4ed0cc63dba03dc6b7051200b4010800f1ec23dc403d84fd12ee4a0c099866318e2374a1dec34b0bd20ef24a8c34b2145213627f884c916f25dc0978c549127434c4c24835836e1c9449e478198ae3a5c688473787160e246248c6d12791c4662b8dc08d270884389467b8cbe25da24bc1ff02dd100e1c4838f0cae1984331899b132a25da08ec11d13360dfe1a28f80823b48a446884f3023a22dc7d488171e8e1e0208ec11d1ef908262f48616823b48a408e922911e20d7429e85470d1e1a141828375068a1cda08ec35d0a6a003c17c81bd06ea11b418c81ab0492077c31c85aa805b25444688303005901ee29e85470d1d00b610481191126246c01682ef11e2050c87d402d8232224c87d867b112605ac074849d106a14f41c5837f0a8e0e2409a8153028623c434989850d0e3a7c6898e9907960154016807b127a1c4425b897712ce047422285090df6125c20186f892a3082408c867b12361274091897705e20e341c4838f12a231c435b84fd09ba12042808657201a442262bcd0b07a20f5c7494c5587120e3c338899589fa12024a8c99b051214d42a38389071e19d43308c71101e137c275848112ed224e43282090ebd10be379820a8413082444988090412266c46886610a6a151c33a811911260bec217800f0fbe0d0c93c81ab02d2352414a8d60912714f42a388f124520c1434786850e6d10be29e8547060a02440af814311e21a3c34292290e6d082694f820910ca082c21786ea8e6f266c29a854711a219d433082ed1d7910be1a287df023219ec2a385350a7a150c4ca842f11e21cdc4bb81232452234239bc389071e12dc93b84fd090224f44c288d10cae168c28582ed21b510be104886504160d1408c8389071e1b24363848112ee048c468830105660c742d54209841225442a385350a7a150c4ca867b093a046421789770246234418087f3116e186c302889301261cdc4c2815f21e6111434181352205224e2a385350a7a150c4ca8389127a16cc1c985a31dad10be2a385350a7a150c4ca867b096e24f42d989850d1a168c3418f0c841331544cd85470a6a14f42a189950cf604641c5842f11260cec10488d1024625dc25b893d0b6626142d1868d0d06315c7774209885e224c1a285470a6a14f42a1899506021fcc88388b706b209540f48c7f0b861b1c15a82b3032a09bc1044c7f871a0e24918442f871a0e242f880c5085d315608c86bd18aa32044bb812311a20c041a086bd0a8e31fa640c5350a8e0e241c784fb090244e433a4c558d7a151c29a853d0a86265433d85f318aa32044bb84b70b6624f42d18f0699031af42a3811908a2048c4688301068231fe7a0831d23f51f0619987c08e070ce438190888cf706dc49e8c7f0e4a)) (q (ReplayFast.packedGroup 6 0x76c35b83270642092407983050dd916362c686130c062c222c6caf90c0a3062168c2d115ce2b7a079c00f0d761ae42d485ad01e6152c49a892b114a184c2c6467b8002319c1008cd68c8318ec8d0463d8c7240da2c7c6b90b1e1a321f0c0010d720c6c35b83250aca0f849444627a296429c59e4547801e086c10b809f1fb514f61918319055d14d600780bd262511fe007856f205511d677e8d73081e3b1a1f9c36302860bdc40843ed875a3ba21c5c25f1eb5008634190be801f0e2c01083ed093a12d400783f312ea258c286908718ca23ac23f898c87e70e2c010853d0a8e1a3434183ed1e423314355438b82fe003e1c584750e4a003c1c58913120e14d4010849d096e1384486438b801e14f41c5854712261a3434183f31dd1150e07091708a6b12e41f644e18d060b7e285844509c2144c3eb8f470f861b6416f849288eb003c3c0802107da421c63284b512261d7c4038925121a3e3480c44378cbe13ac3dd43eb86ca3dd21c6c93321e50e2619f816e86ef20bc3b384a70a2509ae28390f2839b36549798e8a801f0d7c7c1800e83973ccc72d82291d19071e1a1913c836f24cc87f40cd86be16aa058c2f90b5501561ac90448063129c9a3402f9f52129c84f401d8cc24d1a007c00f003a1c5c23a802d9efa0dfc375401d805a19ec007838b071216c404b83f0801f003c00e894104d614f42a3892f0c061a3449c86831e310076007801d18720dda00ec02d001e024433d400f805e06dc23a802d071a0e24007924f0975005e95287de801f00bc0188091005e11d4010802d2432003c1c68389003a0324214842b099213ec2e1801710e6216428390b11f763fda00bc1b7002e007401880ed01ce0d7496e403187160e241bb863b119500be0169219128a14f429a854706be3d0449c88c50d1a19d434186611e3900b61c4802d019a3b2c1c58ee3016200c429e8547005e076c17c8d210d1e0f2c3c48f14805f0e2401680cd1d96071c00180370ac20e2c77180b1001e007401781d31a4239dc1e580551c3a03446bb402f805a03341c48ecb038e000c2b0826b1e220e2c7718e4900c2072c73b82290e361d1c7f2802f1aee42346d1824b1159072e0ee81c784d600b40668f1107163b8c1c48ecb016200c429a800f0356075c0e681d91cee0d047248d2104520f2c81988a6819b150c29a85fb253e17da058c5430a6a02c442f85f6816300b4018826b07160e247718f111d963c1c1e4885f233239da016c02d0162170c13580cd0c5a413a066c02d006209ac2e184370c4e0fac1bb80b106ce14d41c5800f071200744aa88971126214c10180030356072c93b905912f60e4c7668ec31c7a359c0308229019a03a40e346278dca18f221bc02d10be1a7a016c5c3006211d4010826b086e1904372802d109606dc24e86271136141c28987d70fb23d1c7a48faf1f5221f440488788c4f11d401084370b8609ac32086e50062212c0db849d005a189c4ad85070a261f5c3ec8f471e923ebc7d488e31012231a313c535006210dc2e1826b0c82175437284750042212c0db849d005a141c28987d71e8e43fc47b800f003a20240d580d1000602dc1008d50886f00c461c40b18062217c1358f0907123b240588e7487d7220c49485cf128102c634f85c30a6a003c31489551282225c1c9820112f6000c93b81aa8063150c29a838b001e0e2400e83c511ae17dc1f583f1086e000c0e58095019a213c31380b11d9235d40188e748c4f09ac6bc8e790406221a058c54f001e0074066838b0c4e255444b886b016235ac6a8918b1a95213e135838b07123b8c7888ecb1e0e392498d8e76886f0fac46b826b109e10dc78488d1112e180c44548d1840239d221bc84f11ae09ac21b88531cf1221e13583891d9a003c00e8887081e02540668d7890a708043168896886f213c1c5838907d60fc446b8627112e08141008d511cd6423421b8d92909f0fac2a1853511ae17dc783826b1e220f14007801d1cee03444298d7687d70fac1c4838b18dd20e610281ff1ced0fae46883eb11ae003c00e80cd0a8614d42fb826b19ea213c41c886b016e3cf246bc5b110bd00c62ac803091a30fac468810890bf09ac2a185350c8618fc37285fa909b0d6430980d72051212e49488830baa251241ac00100060804641447587da20d428a85170dd23dc4190921308e91cde1938736906b411c3f784f90a6a09ac27b85430bf6190441a47ef8a1e147a388cf89223909ae1358021248e0e341c4871109ee30f421485eb11e249e2388c7110fde491c13580210dd2150c29e800f003a213442f884b01a1217e923826b00421ba42a1853510be411c2fd484d8e222134427801d001e032c923826b00421ba41f6837b02ba33d2426d24704d6008438886e90a8614f4425826b0042213427a87ef0e22150c29a800f003a03442fd885f248e09ac01086e90a6a151c1bd864503b619cc67a88731072216405b85d50cbe360a42fd24704d60084374810906f6076c322484da48e09ac01091bb0e21212e86286228fdf491c13580210e221ba42a1853d068a1fba388c26b0042003c00e8711120223c4065884b015e0fb429e8547071212d425c89130d1a235c3418d688e2323c438848439d5a0dbc73f471184d600840bd8c6507da127443984b5210e217c42c88430a1611fe32f82ef2131) (ReplayFast.packedGroup 6 0x5f410540958f0603cc2e1853f0a6e003400d8375012a226495e873d112a172c32088848e7b0d0443b8899257a063c0c8819306f61e7c31c888f1ef6092440b850710ea3d1c1ac90ff0dba456c43d409586ea1e0c07983410f2a17342a492bd25121cf429f8537001a063400d877f0b66081404a80c88e7b152495e92890f3e00340c6801b0cfe0324102873d02fa1d7a3cad2bd0f2a1e7c4cb817d012221ba3cac5c30a7e14dc006801b133a173c4ab86418b6602541f480c908550816320820504063832320cd490402355a30ac641092f198430a40f381e61e0a22dc0e1048d03ce53f834108b60cac182800d00360dec04880c910de42c4410870909e620dc41f85450a6e15240c692bd01e64a243ca873d092d1e567098e6303fe357a24bce851c560a5424b4783831e06348d7445b8f0639dc006801b01d2032467a85450a6e1e54079845a8f2b0c1495e478394fe0d043c1800d003603a406485450a6e1ebc2fa87950c6e3df23cac18f01f6352c0c882491af208a40be88b28f07003400d80e901921e543c187af81f635da3cac5450a6e17d4988878989ee46ea3c1c5370a9219d4006801b01d203246aa8e85015a19923c0c19103260d0c194477f91a619844ce475f919a19844cb473d90de198441f47378be20d2c990472586be1c5e1a28a7e8d77143c00a801b0f7205dc1b280e68d73230c48e92c111f91aae27b90b48d3f04d4949469984ba098c44a467f81224c3233dccf11b920f2c6e2466986ca22fa332c8770cc22262320c8d50cc625f231ec31505b9185632f88c881f3050c34682e681df02340d081dc81d703ac0778ced01f234ea300c68513d917ee50b89ab136a172c4db424d849a41dc19345dd8022001c06545db86be450a270c011000e13822cdc3ad1fcd163e27586d087fb143c1fe457b86ca41922bcc509087f0eb421f4577812604222aac36501c205ca2a5c32d267d149e12890088a4b198c3dd44e18a1e019406f817488ff127c270447383da091c505847f042911462878768801f143c832800f02ed03c61a483c080f3013c0788078807f027c01f800e884f01bc7f043fd89ee147a1f0c13f028a14d2086c0431a1a0ea42b883a0801f003c08643bb801e47aa0a4c00f029101960078064864f003c8f84325801e1772190c00f0c290c360078fd085eb003c2ed42d3801e45d215ec00f21e10aa60079038836b003c3344081801e152a011c00f004501de375820a800301dc00084d506424b7203bc1b50b4201dc040429b888a0a662758664843b00f41d141b98ff6205a000c001036a01dc35c83bb0439000603b8001036a16840ef41b5997a06e40da41cf801e4c3415e41b58d6e331c03b831b0642073c2d681b4839f003c00086bb0d724c342a5859303b906e665e8077198e000418d8321064a0dd40dc82b107c211ca0dcccbd198e0c8403b831b06ea14940dc800f0c761ae435d82bd00020c9c18d8217058621da0dcc6b90d6e0a2494481cf02b206e20e7c32106360dd423941b9800206e46318c690532313a0dccc59052e0a6c62941038ac603ce31d85f4810300040f240779906331c03b8081039e03cc00091aa81e71354267830520a102060798077198e00040dc82d30206000c65e808105521fb47f2877f005630da154ccbf195e18b42be855482070b4c15486bb0d6e15b416a85f50bf618dc65e800f0206189400086b90102220453b85db03c215dc0e08555147e1fb43098fe51a8a3102169c00105860b5400181ff187d06e603b81b8858720d465f41b9a13606e2154c001064e0c6c10a82d50e6d03ce03b8cbd01e6331c00086bb0d6e000c65180370ac20aa466085790c560b0c16985270aa61fb42068fbf1fca17ec2cd819b0ad611448a58cc285a7328c3c183d705ca30da161c0010006328c01b81f50efe3f943f68527188e0f5c0ae8c368553328c00080030d761adc31b82c3186e0f5c16981f50bf249c4933840d043e330c40d87950c421ebc15442d387ae18dc0008003006e1aec35b8fb50efe103439c859f0be6188410f856b0f5e330c154c69905510b0e16986bb06421adc30f82c30a6e45fc7d385f3077e07d420687831f690b4e000832709b60c6c26786b708524652161c2c305ea003c01c832509b2027c3ee42c380c60bd20dcc00103c103ce6518cbf037203cc2bd857f055333141698c72837301dc65e40f38ab2133c26d842700020c9c18d82170c5a03cc1e483d7000620d461b80370efe1ce439e86210ff206e42078c3f211a313485c81cf18e506e641a8529039e0ff485c8c7281e70004001862d0ab200dc10087e880ef074466386bb064e0c8403b80f30b220efc31c900081e706e400083270636135419084cf0d6e1904124821719063304000800318e632fc10082290c52291c43a80f283730c9c19082a90492320c192832101060b9c0818c73058606e466242c38106317a0dcc185037233020ddc02b0f2d06e62c4805d058e06e41618229113e2274635867f0a9a16b429686011591040e000800281e716b46354077998e03cc0078caf00021aec19386b906360c840ed830d0c7218ec2d485ad0492085c2a58c3700ee24ac44088a50c2619ec64440778376040c03b430d83b632bc186858f0376040c03b8c368b1f0c9c190824905a23302079ccc70d7618f4663858f195e))) (q (q (ReplayFast.packedGroup 6 0x2282332c665069a3e0a332c3530cca421c408c35306ae2362332c91722ce199433f835505fa23620c9c50f20f906460c8818d203a025207cc53f031e15240c9836301f1201e2e684e51e951fee0f492528fdf139484f90888fdb09c436747e9a36a1e1e40b8f47221506060e581808f070bc43e0476586ca1e5a0d1c1a30c2d1cde27f83a08b77190c2dd86448077078c01d81de824b042c092472589da048c232471585f61a4235cc11902dd1a5e04981648d2720e46a846518a164ce22f9c12312cd178601a86968a8b0d2432844798bc2204a189c33b062508be119822e835f061c0d7436d8a163fb2188c12b24010a461848310845b0d6492d41a98ac606a20e6c303243500ae1a585f1211d00563c3801500371c540154015802a1e1c0e6801b06860d1c018845b0c2a032c0c081cb0d76421c487813511b2084e17687248197211c0e5817f10c1006e99085eb0322063410a800d0036032c109845b00610896374904684274c840c8818d042a003400d85eb045a032a0e6c0150f0e07347c092d1006107360c78191062a0d0c1098031914205fc0e588b2802b1e1c0c7818d0c6a1fa400a8031039a2474015861d12420cac1a384f30c2a0db410c80a7018a23f435c85cb102e208472a8e2d0e120884112816f05221c4a1b6c02b124224742a285370b8617cc85888171e8e0ff41358916839b096423c802b039500c63c380150fd218d429b818f0a92073438a803106d60db40bf89970cfe0c0c17e86150cea1d7c4768f7b1cba09c4349881680631e1c38a8635039a245c4908737068e1854481890f0cc214140184737a642170c3c1471586961cda136c0c5244107363c390d5039614443128787002a03a413687650e2a060a00ac7e9043e151429f818f002a006c073862303991fa631a87e90dda00ae0c8819300561e5a3f4c6350fd20d2c1a386150dde072c490890303723dea3f4c63526421cdc2e186ef039624843c1d0b1102e3d1c3c147dd81fe07820e6c1cd1b5e089c72c47978d6e4b823c3c09510fe0dac1b6879710ea20ec33f82fd060621dc0c7887b04e2151429f854911121a3c311868520de184c72b883104421e1a3cbc09510fe116c0bd88368e4b09c4949461d8a8a14dc0c8818d042a46b4990461b897240ea23cc17f132100ae015831b22d213e40ddc50f0a3614fc29b818f031a024425c8478805706ec18d869908b6151429f861b1d1615241b1868f1d22063c71a818d1c1e0244684802b0f2e37a40b8861c83771a6418d87250cfe024417e845b03751e5625c8520837706ec083461d831e07343f441bb8a8a14fc30e854902e21a3c0dd87950fd209643ee47e99172180c45441bb831e06347178e591a6637fc0dd8f348f031e0404a47dd8c2625a218dc6990e4a211c198831b02fe2184843885b10821ebe1778f5a8f0741bc481473d85d609c414f47378bd24c8234cc73d0e6e060641280e90302459a104c34b04110c6e006801b0f061a6418d4795923a1814450477f89da149609185248e7b13e439e86e30fdd1cde39b877e8f0706440c6877f06360d2c10a477f832206341a2821501291cf639b80e90d6e06440c986bb0e7a0ca40b880ec8e7b03a4287801b062a4b448ee47258d6e1c9239bc0e9001a006c06486998e6e032a334c5a324e9185630a88c28ccb228422d91668c2b072c2fa44cf814e42da24bc1e90c0e20647b54213a59a0922105c50f02ed072e84381cb05d20bbc33f857e83970d4c0e590d311ce3f1c4af41cb90523d240e5820b04260ac627a8716842705ec29b85490ce61a6416b8497031a064485885c31e7e143c006801b04260c540bb82b1207613dc06890b68563053c90982b484270b5c24b818d03260ac4816904a83970cc41a988310f220dc428788291e9205ec2a4853f0d1a0d9c2a28537031e064c0c68665042605dc18a83650c2a13d427b86730d32188c15886690e7a133c0e5473d931219a44b7897d0c26128c79342b1801a064c0c6801b21620b5c24b85c3056e0ac49908157261518562878177062a185438bc4b52075185629b854903260634339903b093a4034267d02d0c29084e4148f490426133c81d81532619133e27a867f0d31084e0c881710326152429f868d099e0ca44148f490a8a05440aa903b09ea1a647c2862320e620a47a484f50d3213dc4158705001a006c08480d1042618fc1a385a10c2a1aba34cc86f20322152267c4cf193a055481d466590561ddc4148f490f72419c83281350cca4c842e190b111e619a4166876f044e23541818d988ccb1ee42bd800d003620ec083810502a6412c068464189d6197c251880e8beb05fc466457f82f621022a9c88f04a222ca26dcf492289116e0c7819106ca116a26cc1e90c0a0b1223cc5b303c10c6e18d8699106e097c433431b908e2474130887e845b02443c141cd8bfe073411682291b2102561af809485870cd4081c1e92265025604a864105863d0404a86b70a6e152433a864106360de42fa86eb0c4a040c30a800106ea136c26784d9262219b4211848102b611e2081c001078a1adc2a2818f031a31a463b8c8b03fe08046218cd92622040c206842319a632ac2bf85528beb025418d83790c8214dc04a86b70a8a1ba42fa82c28c833d0429b8549012a1adc33a86651985082e34288f2812b1c5c182809481e7) (ReplayFast.packedGroup 6 0x19fc2fa896088cf198c2334535895e14d23afc2270822249c28790f9093a1d7c49b47f18dc61dea23dc1cb00460e7c23d47dda40a20a23cac0431ebd19fe2868383070a19fa332d0851fc214bc00382788beb12a42fa44118a1e104433285b88823143c33284110f2a25e43c0897f09de05ec42b8f85115e257434cc387070a1a623c0c4f90f011e563328c610f2a14d43af898a8f2b1e542878411044e12bc49f819312863d848da88df102e3d1c7e3892c8f2b089c49884a912e51e06371851c8d7714dc6d94665893a10441c08387070a1d7c4c3853f09d214d44c590d512c2223428680b70cc915fe28689608a7f127425a875f12e510460bd862506ce15fc2788f850a7e0d44208850f1ec223944b0861d870e0e142858ff31fa910461c38385082114fe1c3838511560d4c208c50d0a91089e30e8411044e2582208c53f0c4a10441b3861d0dda1484347c49d0ebd187627c861a8a7f14fc208850f0d1e19dc4b8895d0a6a128c4b0453f8d1e089e29f850f10ca10441c1838506a6143430e88c120de184c415882d10621ddc38387910882035483287b906c604d447a868505de0b2c1668309044e0dc230ec53f0a1e19dc432850d08220d4c1c383850d76187486946bb91622fac4b9468f89f214fc28788652076064c45d849d130e0d642fa457f90a21434347453f897215fc29f86ba8ebf0d4c2fa46bb98c221c22fac387070617d232cc6830c2b497c86945f58d06434c285925e8aff15fc29fc17b082112fe3688658882312fc2ed84110a7e21c42bfc50f0cee215c3aa84a310b914fe29f850d0a16258229fc4bf0bb63acc06a850f10ca15fc24e90f90a421ba42fa833f0a7d17d61c285f48aff143c25f867710ca4d5409a85db0afd17d646089710c260d64814453f8cee14fc1c383850daa17d440b86148aff14fc1c383850afe1d54457895d0d3341bc2868ff28aff0e1c1c183850afd14fe27984ed12fd125629b87c5092912fe20888490a1e19dc4858f8511460e1c1c284ed097e248c0c9891f1222142c7f991c8897f143c33b890b09da0e041c3865f203220743df846109462442208c699097e14fc9aa850f026a19dc4bf84ed0822143c1c38383070a43e424e857f9316142c37c865088231a6425f86f5082114fe19f850f0d761d7c29090f90dd215fc285850d130e14fc4a3475f893a1d562798381070e406432f90148d77143c33b9355026a13cc35d89490a7e25e437ac6e90f291aee33b838321f212744b986510a1614dc3e244bf8d32248c482850d07020e1c1c284f30daa1eac25f86bb11fd12fe279850f09ee146c33b849d097e242a36bc50d07060e1430184388a7f0e041c2853e8d33176c34c89048d7702bc20946998bb60e0c1c2850d0326247c30184390e0e20b47c38683122110461c08383070a1a6449188ff120a104448f4699870e0e0c1c286990d7625644a9850d0c0610e427986d68d770e041c183851d66035427880af08261eac3d9850d0875104627785cb0c061434208905b08711a661c0838512e2251c29f896a89370e1c1c1868309351a4e30190288d1f0e0c1c28851109221a433fd27f0c064202332c8330825196e1c383830d16126a32cc82921a518762798ff28c2b15fc89a89788beb252419f857f870e0e1427586d524b9154e08c81668a933fcc7a745478812072a29fc5cb0fe114d61c083870cbe13ac80a91b4898f04640b044698da211a225fc381070e0e1432f8fef098d11a63e2853488cf119c25f84688a6f0e141c386d08a6b1a0c24944e189f20e8226ad31f0d250526287814902ed116e197934287c3139483090fe876f0d6c8e1915d037a0c8c33e92c704910c9e0a1917102be037406f81ca83671554168403f844e01640d9400d801a00fa192c00d09c10c8600683e0801f0034007431b801a151a186c00d0a690526006814880cb003403242f5801a0c9a169c00d06490af600683208397003418641bb801a0bd20dac00d05a5064600682bc831f00340da4081801a0202011c00d0045063602e865a8303475c26b8fcc826705a46a6412589fe0eda04ac033024901ee27284b10a0a01ea018c3591ea9006e1d68ef6802b1bd4743400d802a003434c801b012a21fc423833b0cfe0bf418188d9118600c448b845b114207a428391328063006c04a86990376211a006c0150062003418280150062003404a80cb86864122006c81922ce236448b80cb031e06340ee850f124214dc2a482b1121219cc32f800d0c2a007e994930105690036006801f05120bb409181331b85032e8b38917108e248429b800d003e152418188c30cea198406581db056224240998755024603f46dd40f9896a16e2065c18f031a07840a886ba8063063c0c68031012a06441af87810686411c26a86c30c3a494431d87dc80630054490833f08b6228433f830305d20bf446192b111b100560c08367019603e40e5817f132e116c33f830309e600c43af82e90f82094400a40f981f2032c22d801b063606ee27c819303750c6e0bf833111da22cc2a986850cfe0ba418185f5201209c4118878a819705ec1b3853f0a92032c18d817f10c2421c37184f90afe196435d82ef0d1e055492241818cca0254408881b1032204c34c81809037199404a80e9102520668b39087122d204604a881090270d4c423835908b6)) (q (ReplayFast.packedGroup 6 0x143c759908701aa20ec30a8785070220fe25a90f8870320fc40b881d1e8e1d64382884115fe1f14571865f095e0e02420cf590ff6299241fd0191ed62a5241dc63510711e1625c90f88d871b0c37cc23110721ba41c2835f208e471c8a080cf0f6a206c2fe8d888d8720e41c286c3161230243c28635153d1b0e118883906be192c75980d5210e143c1c2922923fa03e440d85fd05ae205c7a386f9015e1b0c3e28d868df31be45774839870a05ec41c47738a1e0d94843817902ee2dc4071806517923f1c4148f4905ae3dec80c865716562f4425a8772907308c4843864b16e21a1473e4837953e30248e88c18906b47445df48338cc20ce4287908716e21a141768271255e202c40b86b11f52127427790f9177d104e1c98412904b0bbc8df4231900e0d9c118835d0cb6305c7a08b5d25923dec40b8f471f8e2e8c1dbc14305f60eda40dc6610cbe2d5240cc5ad0eaa4602403c807102705ec1c248118f163d1c37ed06f182d183e1a8860e8d1f1bf42944231870a201c32d8b070d1e0d7c19f84f3160e0d0c3ef83751e822e8c1748b5d0d0a09c47d48231102d201e1c2817d17b1101620286fe800b001437f47f987c22b123fbc68514c91f163428c5a8f6b02bc0568a868b9b172c2e68a868f07067c79f46fd8ff21bf21c3d06f183105b61c387a0804f05b401346cd82da1b320d7c16d035d1bf60b686fc8dff05b437f452d82da14b237bc16d0ded00160b680048df705b437d47798d0a2e4a3afc0d5026a1ee237ccf5917111b5e2d186b28d8718142e5825b1fea18c418583071e9917961fc842c818f0d942f5834703da17943fb91e30d86031c15e920304991b4e0ec86448d330e44230460f869e2b122c3c60f0db2161c21c468f953a45bc60b467f867a201a32dc17d0709185654f8b0922de306229bc25d253511a63308782870b11a429b89fb070a2764196865b145e143c84389eb06a60bac3428615105620c43bb87910ede46fc09a87eb138d0e161c286b70a6e27ec23483310a1e421c4f5835305de1a1432d8a2f0c2a20ac41887770f22116c8df89b1138e3d0c1b2826f23b1196e2348193070b28c423484f3210e27ac1c289d91ef2287230ec3650af605dc221c13d05e90e16518853713f611a4287908713d60bbc34283850c3a284c22184f5144a406440b8f471f8e2872221c4690a6e27ec84389eb05de1a141c284f3143a14347e383fb105220bc3698f490886489480c865721be28921c2c49d096a0e14897461da1f211a229bc4690bb628c429b922913b114de2348f7b102e1c649aa9087026a27ac1ab85368c2b3d3c50e4469945a185423489c7145a0d747a089d906fe28c41f089eb0fbe050c17d8317238511a651684690c2b05fc4fd45f58c2641fa234c4691459126e80d8f8921fd11a6283835f1e82276419b8469145e126c31a89b0893718140f4825500aa00c413880d522e227aa234c35f1e8227648de8a311ef6205c7a3906f14390e1e00583a4870b197c51242ab8b463ce20b6c16d02fa139c1c3838522fa0aac41490ff10ba23a42a185f4855705b427384a708d105b60b6861505560bf40b6849b11dd0aae0b6849b11de1874431809102da0aac48c814302ca1a3c4c1461d82da0aac0bd8918893705b41558919070e0e141778685221220a441588310da23edc3c884f1129e05ec43180910c3a22d42aa8983026a126a30ec16d055624640bd886306a60cc41b8825121c6224229bc6851ed10aae155853702da260c23486f9093a12a409a893b0126059417d88108a6f05b429b8982855705b4431816d130605b4155853789e62664278894f2432264c34189650dae1edc7c342ab82da0e1c1c2875f0daa1b4c29b8729102e20bc3bc87b50f8a260c1af89650dae264c4098891067602b40b781190c3a4504467929911de0d5c34592f704e2196c33f85ff0c260aac09a849d116a079c0b1824905d2437230ec16d0dca187434c899911de22d47bd82fb24e6233a409c16d06861f7c408c61d11dd1d7e0b68614888303542204755811a49b404380228d7707a401846158a1a25922bfc505083114d69068411094301940b9441181be104224ad171044e104606e802287070d9417a8172844f037c8b5416d882205b41c184ed044e12843af8494844f142c29b87c50822089c9aa81350cb6421c46f43838a6a10440b68383070a13b42bf85370f6a258421d843901aa17fc30988b106ba3f647f54535882205b411386e70a6a05b427686148a6b14d449b4615894611a229ac535131510460b68411044e0e1c1c188f912221284285908711b60d5c34586148cff0e1c1c186ba82db1044113838707062044285868302da23e43aa84a909e6124c4918fb71056064c48f8f8712090e062d186ac82db2044341867f26aa04d437c8e1509e64d541c0864b02da05ac25a814f12fe252469f8dc7084644da408c67f129625cc27b87168cff13c433f87548ebf04d49aa47558822089c47c8911095211a233fc67f0a1e4d5409a86f90b7225ca37cc387070a142c37c849a88d30e1c1c183850a1611a233fc49d09e24d5409a8495096a25ca24ac50b092917d6458869912c114fe27c851e8a6b12bc3aa4411882213dc33f875f06a617d44c38193207614fc29a898a892b0e1c1c1849488231d7c20883530bea252a33fc75f06a6) (ReplayFast.packedGroup 6 0x213642688509193021401148c788b60dc412c8a44918b0bbc56344738aaa0d94070813d028211ca461c73d1f62093a11ec34b047906fe0f681be8e7b048c39e48c185e2116a45fc6fb231921be093812b00451cf6331873c837f06fc437453d833e0c0c29e48bb816e29ca45cc2ed21a122d62858683222e3ee480d48b387f6184c45748b18a161a0c8a9911687db1a0c1f648af89d21a0c7fd4465888a1192328c71121a511061d686130ca2124c09a84c508821ee2456c1e904a245b20dcc1b9223922ae05385768ebf48ec88e430985de3d644188791105a1d7441587770d0a46fc185830924a61d7c16548a98ec217ca453c6911e31104e27483fb0825229608c901e823b14241fd811c914714348379041113d228691a816e913f1a14176889504e2429244ec2f90f3d11f627a847c913715e41dd424b8496421244cd30708ba191225fc445097d225e961878a912b0cdc89945ed869617b42b283a091273b2477d83d51a3d165e1a5859680d33f7c15c80688b2f17b40d1424b884e165c84d824a9123187c3028e8a8fdb0ce43f643b58b42106a1d9c3b3076a0012447c603111b1a0c36c488b959e41bc5dd488996da0eb45b4485f90be464211ec217047a0e82443c29125c922163eb87d91e8e3d247ea89a5223a27c2441c6831ab1107e1fd8603083e3e1a440c4e310d121fe321863f0bd21bba239cfcf03220d2c7cd847287df0e441f74757834a079233fc56d0ae24d2a303c60704aa19fa261c33b016e173c261474b816e0fec3308e388987130c3ab91228987138c3b3874b098521f6375904690f705bc1c8935090f312c428946d98a0e24cc36c486b86b2498237fc79b0dfd218e045810883870b84171832305020a0c0e281c305a621aa334d05d0f9517d61ac85f48b7f0d5c3344035806a16fa013c05d004d217e43180e910bd1fee1a391008df309543fd414986c605222f0c34b0df10e0635e83808abb15742f0449784aa125a16fc49f05bd009e2c48026849b0d94126487781aa00c243ac34b0bd20e820dac349036a0f02439c5cb25d121c60f781f10815149e197852690df06447bb486b8322086a434c3590c2624cc36f4867944218144e1486390c62b641308a3c90c7096c1298a7490c318145e6485f84c6464c12e8a4690bb025c2d886a68e770d5c39d485b9d623c8a39dc35913751b26028873a8553141421e421585520852040c5ad01011a9e18281e28d431a843538f1c8bbf1b242ef8e5290b317ac8264857899242ba29ec53d1eed21560cf85cc90a7078c0ee85690f952146154831a909f00f4997484d80da018c0f147d38a5e1f4a315d04f109a3c1c3158f10909b18a43168f088c47389c10c45bb8c8616ec311484b87b20f4c68a48498a0a211e1fd843a8ecb07b43b24841807a1eb241fc69d1e4120e618191ca814b0294205483795760bb45554835a0ea2cc432f8b28906747cc10a444f889e0202232c65f08c90e3e8b28c35071e3b0a403c35306b24cd23ced0ff16d91dce87f8b98837f0c0c0cf8087037d1be62f48a0a8c1b18343ce46c3863e48f415446b5a1fe1a14176900c8d2741bc4fb452d8e0214b2334c685208643fa32dc657221d18563098f5120dd110e11183bb068a0e1437386150cb644f4221464f868a1f7a30ac6350775173629e90cb0569151e15e82488777088c40384f90a1e41ec1c2817b070a201c28783bb0a8e1e1437c908717b62dc45e486691765151e0bd854717910eee4038223070a05ec84390d50696143c35b8bdb16e22f242a3809b0be21e1432b8bb30b461a142868f9521b61b0c176836503da282c22892b7165602fc1dd454797b6421c5b88bbf07f60d5c349884d01aa15ec56a4537895e198c35a444388862a720c0d1f923ae06048ed854688f3026c104857303da0d943cb91c10c9e0af423c80808887305c8b78b0684631d4c196835103d24a749724223870a173411182310a6e2a841308c31060a05f422145378c6a08c2221c79f185d08c630a82238b9a0e1411882230a6e44141c285cd0462088c29b877306ba0c1489e83170632110c0de913a88871dcc1ae83051e8203f4419808d1d66110c9aa48338d2220d41308ba5102620cc5af48358d2229943fb8a5310670bb46894773a20a20e229bc53702f629c43b9883517911ed63428b708df31ed437c45378a6e20da111c6350445204e3428ba48447204c2798223046207b42e68385210e15ec3b98b71179203ec5df8fc710521c747a4911b1ef6170c8ff8b2a84470e142e68231210e13cc19f80fb02f62b545b883550d0a20cc59583470606067c11182d7241242c2111c81710423d1c38486db02de088c08c9206907705f454e8253160d20e641c8b0904c2290a41cc25b04a62a7a0dbc507036d20de521825714e11ed612e826117b51be65388263153d1b0e3618ad504c62c22361c25704b62f6a2e6c5cd106e1b0c37483810df20e141af93550f12471c8a080cf0f6a30945b081230f3e053469e48378b9a0e0437c8aa11862143c8438ba718360d5c93a91130b46173c5fb878518151be631a86c3870218561c2817b17b917361c0865b185d0e0641c823107021e2437c438184621734287883f070220e41ae8f41103617f473d45cd870a20ec06785f9106e1ed42e68d54870308c441c86c30f1208c43618839070a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa462f38187861a102200ac015030e0dfc5ef418786fe061a147c55302dd0a2e5a78b5d0b362ce2139c86b1051061e46e8186845f02447b34187802a2f2c30f8ad714e6095430186f31d1500c630292b4802b154400a8c0d00aa00c206cc50d0c263d1c3ac91830e2500c600a8aa3161a07a4239832f11bd00562a880151512015400a8331148a0d440188a6715221cc47a74031802a2914239835106622a447a788310f224434174836322e2050c06a8a9d0c2a06b491f854b14a900561b38015006201560708555028204f41868f6c80630c4c198861f071600c446283490c0a0da44008367002a13fc12f86f31f82170c318403186a60cc407492eb01220da43a880310a1a4bba018c60503d2097c19890f3006220b43ae8237030e016402a822f1639015612f81e90c0a00c419882eb172a036402a827305160a3c148828d016622fc31b438b84be44343c58f470a8a0da67a3825f09b249fc5ca4313866245c4113814301ba0da417b831286d33d84280917101aa0e2c1b486d7085a43cc58346d7905a20c43ae879111821be455a442d85e210b21c5c25f221a1e2c3ac838b0df22c1a31bcd2f19fe45ec679460b8be61c2c46a45d389521b5a216d1c915691026215842d073e1024011455186ce103400a4545a4fe2bea239c25904a22a8a0e7c41b03e219ac0e742cda5ee1edc08e42a3859a00cc00a85e908e60a8a11ec76d047a1b3a239c4fd10ea0a2495084f1065a0d2c2f483eb8cae02441f580a7018202ec032924325924424414882b0e561c1423942a385124a8415144998ed61cf2151d1e5065a490c9649109105220ac418872b0eda1ddc3c882a306e22e7444f8b0088e705bc358811925b508f60f3823c87d7086c4318323063e07bc29a42cd802a0b3401942a38246198c127902105450e5e341900d245d0b3614481c386963d840e184c910e9070e1b1814305fa06fc0e1917321b100ce46e8032858b038408342078eea1ddc367882b03ce1b842ff83ea83172e545c0859b174500ce00a8033148a062c1034231948a081e56384f1016e081c55a8ac705de1a141978625160e1a442858fd5105220ac39587771f6e1c14048830302de344c08c8afb02be059c09a849d059a126435886b300a60eb42a88396840f2c1c05b84f1065e142c2a58fd5226620a40fd871d22362bea0c5c18b156a151458084e906a63d842808b0710e62bea0c5ca45016e2c1c46781bf160100ce00a823108e600cc52a8a6709e20d44177830315220fec286861314ce1a1454e8691097e3b0475c8a970c6e49da019c23108e621dc1778251016e07a419884f10a4e1e2c3c692af058a1cac3a9818b04ee1844305816f22c6081c2e980330dee1ce40cd481184a20cc47ad88110a4d21de58e8349016e07a4128833109e20d4444882e9172a41bc414872b0ea621dc36748918a4e1e2c7a3906f172921de13788a088e708c42398a6705d609c41968351255e1e2c80488a3152111ce118847286db184c1b64473865a0bc4293878b1e8e41bc962423186a213c4118847314aa151454b8f610a022a74548887387f612fa239c1e904a211cc1a4827b0122073417b88da88e711cc3098b4e8fbb0374189c09110de057a118c2311ec245c42808a9d01aa2a443098313037e2a5a189c3fb09e21114708423189e20d4412881e9016e0c4c118878d0a4d08c612883310e5608c40b741bf81220bf41934015837e30345e08495002a232c57882590de2224200acbc1181a2a242fc91ed04be005224ac1bf178230343ee88cb15e20cc424a8b8b17fe1cc493f449591962bc4302833104b23d841b1917108e6140406a8bff03ce43cc30a8797106206b41408791092a402417480ee8fbb3034544832f04be1f742a18c070f5e2e2a3eec3531512097c1978af103d218142398b8b058a1e2c4638bff24fe143441680310eba08bc11b44739ec245c42808876837f11cc0df8bdf17c20cfc89a88171e8e492c9318ad70a862f647ea8b72837f11cc37881bf10e630cc2778543119630b45d491ed0fba3f52439c8cb0bf247b445784ef10e6205c7a3927f1d0e097c54848af954a097c88a8c1e837f06fc475459f86de3aea0dfc4730de206fc27785cb10e6205c7a3927f15f6096446b859f1d0d06fe4718b0e824f0c0c0df81270ff511ce47388ef08e6239c5ef8ad706b2181430f88af16e61bcc47248af81222f2c28683fb05fa0c9c5ec88af17a523be5ef8a730b9e23bc56b88bb09e2150c5ec8bcb16e6180c88d8fff25ed23be5ef8a730b9e181445d833b22461d447a387590df203548b88b7325ee2f62412c4451fe64bda398c731104923b61a992fa91cf239c23988e711da1bcc2aa8543185a1a44921813517520bbc7609293060609c45b148ed91ce1bcc2aa85430d224b2409a924322123a44415825f06de1ddc5338ec10ede0c0c52a48e791ce23ae586861f183a184c28683530de641bc745882b06de1ddc75d82fd06062ea444f8b6291d3035483c48e786a61bcc471861f15f6180c83f80d522e22b1c472c691201d238e30f88d691bf0d4c46f8ba905de3e8246fcf6122e2307428080d522d9236e0a18495024e057a46cc1910201235e30282591d15235619b92aa91a70cdc1278663250d23465ec88cf849e435c2f948cd86063cea465c55501c204f40a081911ed9) (ReplayFast.packedGroup 6 0x14d6837882f0ece184c1af851116be139c25385510d0616ac59d82df0e2a2d6425b8f2684d72d44527826b10523d247b5837f16a504de42c813726990df628384e70ee9073e31e817f03722cbc288861f164e1bcc1be41b98caa18f40bf81b9031618d45928507164e138c1fd906f0c26175459541b98c7a1dfc0e7929f0372293c30984948373139c1ac850703721dd459f865116a506e65a68b6103722d0a0e7c77f0caa1e3494f863d09ce1ed48378829105e1cac7a48767039e296419f90b10d82406c2a885c30cae29442a98a4a839f18f432a929f0f1a1ed483788290e56139c1ac851103d20cec367826f06be0c1485d90b701ba029c061853500ca073a3dac359149e2d345a981e9067648bc4148f490d9e42c480d826f0b862d2c27d920d030d1e3604280df020d1dfe31e817f09ce141c593877516551756414882d22fa21a438385d48eeb129c434476b861a218a32ac17d070a140c27384a7126648ba143c655050d1d462978fd28e6b096c1298a568e6301b48b546538ef604bc1a3830310a918f60bf863d2452194a385c4a726291b5e37d8f350d33184c430465385221a4434c86d70df6144438584e70522194c253906f105e1d9c5df85510bea2ecc06a930e8e170e2c3778f208df71a0c3da46d7a5ea139c329469985222db45e4868f89ce19be25381b68cd70c3408446538a0e21a40db8b6c8c8309ac7ea8b7488f7095423d463da452139c1dd922f105e1d9c25385070a2518de1fd917d0bab121421c455389f6475c1ce91f909ae229424045518a0a21e22a2c61f06f9114e177845289b3129c446449594a62934253868309c61b6223dc5070c0a173c7d244578d06204a229c6870c81102632b839687ff129c1dd43eb807241aa1c5c3490ce24a143bd436d8dde49ea16ecfd513d10a8e2db868e841b13cc19a80b7041a447440b88210e261c2489442a18cc21ac4405880d0f863d24937429f89f611ea106c5d5016e083488e4133826636d214ecd1d0517212c44942079a3e4c241e68d1683e7475475f40338182474a00ac0150066062e06290b681b30c7c19182fd05b900ce06c929f002a03640c58032839f05bc08c816302be024c25d418b8bd21e0c0488303039e31ea019c015119600ca0c1c32d0d0a0a747d191088067005406c85e90306201c950803309fa062c5e58ad7165a2dcc83781c3866e09c40e1418b81b2005401984fd10ea060c95085e90696062c5a284f106620faa0c5c0d9002a13f443a86570bd20d2c19682a317162bc496183eb04e21dac0b5829e8067062c0538183254200cc0f98b45156a2c745a78b5709e20cc4837850d07f620a4415872b0da21c140b7845308ae43f20f9c2a31716230c60241c3847a20a20c5c1832542201c048801501b217a41a58219043606540d08323063e07bc2bb81010a6a019406f81770d224b247f084bb248613240b0818b10ea046432b86dd10521db4150828a830700540e180d8828b051409f8190826f075408440d981b218d400a40d9802a4cec24a403396e62f4c9508409165900561038015069200cc88786570bce49dc90c813714e62a5c1a984ed01b22a7209bc207002a0d24019910f0cd619bc32b85e724ee48640c18bd309da0a440f98807026d060e00a8033040e0d24887866f0cd607cc1488353002a081c1a48033221e195c2f3927703060db20f9c0e106ca155415e810703e60224032436d960204845834183865e081c00a80330bce49dc1288183173a1ebc6104183840e00cc00a85e706a60d24887865709da03645d182ef102104de06c8bd8824313b406cc50b0946111486984bf10520fe43b08699246100ce06c8a89040e0054090803314e5036600a80d9040e0486372910681b30364103829116e61a141ab924b178213c419d88bb01d21b74414872b02de060c39a81370d9e04845ec413783d2237456b4121922a09bc13a812117a60c0c8e241218d0a0d5c36e882b1f6e13c48aa84bf024204dc1ff86fa86d30c0c76040d9840e00cc148836905de036446e8af081b30d4c19781e904a2149c3c580d917fd0a468b88143044e0bdc3ee4231866a07a41b64207802a4a7c1038a55002a29cc118829106a62a5c33184ed02461eec54e423194e600cc5444207802a4a7c1c58207002a0a4459680331689081e00a929f09b24a841188b7304e20cd41ab924b0d0a151456b8555026a081c16545458d0a492c1ab854484631364950838b002a08c4148c5e7012242ec85b80dd01be030c0e5829100ca48340b0815f062e0c74909910f08e2215a118c369006609c418982310aaa1a7c603454590d620a481144d9837e0e2a148c4fd052111ce99880d103964852216c3170c7904a6140812908990e2e00a929f0715102613888d287170e2c204842d11ba2ad2216cb2d163a0d3c19792a103d20944293878b01b22d3a204c38b254210245e98b7304e2182c5ec440987164a84216847304e2102458085550d3e3082239c8dd158d10b61c592a106262242204c4cf11850e2e1c58b2d0a8645c455a8b4f25920354456438b8716150c56b8b01160e0d4c3bf438b802a45c40a18f610716179c877885701fe194c17e822f03ca0f9425d438b88122f4c1c58bc0881300cc128854b180d0e2e45d88d08463005456b823115e10da65b9803317150c4e19a88970a4d)) (q (ReplayFast.packedGroup 6 0x11ec1068c23253e309220ccb55012215540708543026a04f45cd810104e2375c0b382e90b7d0a3e60885070afe21a42898c2515fe1f5c94f85431e8e308c3f08b9a846305fc21f810509ce127c11884a711ba04dc1478a8d15ee0d640f484c3041a304c94f8c14851f140c434851314821f5c3ec84191e8e1ecc582841f253e2c0a118c3ff165229bc05b8bc7095a12742528bb101260a3c56985f5046203548b88b6e851f0cdc2aa8543026a2dbc1388fd5252620a4174872b051d12b628188690a262b4c3eb85431e8e4c5a24fc4a717f6237431e8aec89370bac476443f820a139c283843f093612b424f44aba23e205a24fc8dd093e144c3ec872b1f1e2a3c4348a42893f2bbc4348bfc89370ffc09b8543163612b40db443f8a0e0a6c21f447f95ea4a7c5794463971e4a7c5c6429b893e0a6a21fc8dd026d08be8b880d5177e2b542fa8bc8820b139c0be8105045e10062538384870f05f424f8384845f05fc0be8105045e0e1c4fc9219145610044e2863d143509ce4f4827305b910061c283ff13ae0f84330913113d20ba40a181bd0ef90e1e117817d020a0ffc1c3840105bf0e14222835f087e0bec0a187df062e0b8433e846302460a6416f8a2288c70b7c4ea443f888a10fc0918299144621844f8443f939e21844ea440182fe05f41ff89d11402048c21f8298870f05fc0be83ff09fe48642f389d1080226f43498387087f11141dd440186ca0e144fb88612606050c3e1422f82fa04141178a29070a223c50d42e78c061b62117c40d020a08bc0be838507fe05f428185130fb23d2423f84450ec21c94333865d0fde212c395824f016621b451b812308c61f5c3d98f4722fa3f54173917101aa288c16f8603087e100480386890dfd11fe4ef89dd1ed6268a173c7d71e8e1f644058810845f041411783450fbe04140be822f070a13fc11f8137088a1cec1c390d2847f0d1489e422f82fe05f41dd847f13ed0416082823f00aa04dc1ff851106fe216411782e7093630941f08b9a8937126c1f08b9120c241ba24dca9b182a08c45d042e78a0e126c24f82e689370d641c89089102e3d1c83787790db90e465d382c315410b9e091844505320b9c5498b9904e61dca1c3c12310521cac3b0917d049e118c1fc80a721d90b9e83788a910510a6e28988a90fb108fe02a813707fe14441bf823f160a2bdc14d8b03045e0f84561429b95fe2904140c6031ed6130440b423f86fe015409b833707fe1444140822f0536127c11f429b9616126c562423f8246111411f829915f90a0609b81230a0e0a6c17d81430502127434b84aa850304dc1408137088a0a6423f8afc8537141c14d849f1d3a2b142c6870d21110a6e09182e715fa0a6c57c42e7847e0a063f78b0a847f048c222886105322b2a117cf6105f6050c26484d3012208bc85b84bb018616c48a481e4820b0154082813702fe0a041ff823f14de2f1c5eb906f10523d2441a9332847f05fc091823f179e0b9c5e4423fa0de20a4395823e85cf127c14d4281826e2b6c569908910421c2411fc4cf049d041602a817f020907f613882ed0c15041609b83370a0e04142f381fd1ec2089c0a184d121de215c053830d07220a0408b811925ea05bc394872d1e8e1efc11f835920de1f5436e423f95a64a8c56a41fd820a179c09b84ff03fa08fc52d8a6d14e22184537423f847e41bc414872b10d62dc4318824f088a029c2f2917c847f2db45e4886b246d07f655d8ad315a2218456a41058a0e04dc082917102860d8c06a81fd06b21a6436f8829105a20bc3ae8767070e07a497286f9047e09bc5ed8bcd17aa06b43da82e6870f1e6428941fd95a62b4423f8ad4820b04dc0fe8507070e20a4416872b0eba18c412780a7020a03543208a6d0f3221a2320c86b0df22dd2318ca6f10d62dba1c3c5070c8243cc1c341fd866e2aec51e8ad315a22b6440382710c061f84414882d0e561b3c402824f03fa07e431843ff89ce0a2409b88dd07fd1f760bf8a688a6b140c29a43ff851204dc6c088730776140c1ff85358a6a21da3e1c1770f861f7243bc17f260521ce14487f3026d218e0be89ae90c31a1416f48598a2221563758f7c909705f44db481182fa26b44d287e113691c463888fae901b03541ab907890173d24405817d1ed627ba3ccca6f093e29c224ac0e301ca125201ac55d0f3200d2405c17d13e10e2e90c838a90033f7429547dd82e605dc83590ee8f8743bc02188568f6f3cc477884911bf91d5e04587568f6b19f416f478d9be6124476f477f873e12023bac5b107e9195604488c8801b00340b2463d8a0e21a2303c2e902bd175604480228957127c2558ae2892b21bc0b341cf87f209f209bc13702fe073c24a8aab0baa2adc94f8ab909ca2acc34184a7155e06dc16f8aa9037e2ac22eac17f026e073c24a8ab30d06129c557860309ce1b6229ac9331fa91256914829104d72aec273866f15a9073e09b817f039e05f44dc41cfa45205f44de41b98a764a2a09bc1cf037218f409b863504d6184c29a849506b211ec303837f169114d62838b5f168e129c440426b86b22d44527847b167d04de0e7865506be144413590470686031409b837484d718f432a81b9039e09ac283861f20de20b43ae853509ce21a42ea84a714a517561af85110df2035484e813d02820c342d581510201) (ReplayFast.packedGroup 6 0x45c411782a901aa0eb4423407f802e232c00b863500fe02160bf84e70a0e2b345d7870b10d101fe00b88cb002e0a4c0c5807f02fe18942738085268a0e7c06a8391076630041f08b86876712c403d863d08fd0e4628384e70722139c25885130fae1f647a38f491ef61dca1cfc34306be0dd484e8141027a054446c439180f615443eb87b310920eb42fa8b0a810b141c273870b0a261f5c3ec8f471e923dec154886915b501fe00b818b1196005c149817f09ce4a7c283807f243e144c3eb87d91e8e1d844458085178e12b45e8408582460e4203fc17f253e141c19b801709ce13f438588750a26195c3eb87d90fb63d1c3d9872b0e0a222c154807f01aa45c47b680a7018202ec0b78065023205cc18e920d03220e7c0428606873f1bec35842a995a248bc5e4407f909201fc154439d95a62f1c2fa8bbc87230e4c2334387860621bc3fd438389c612c40db4021894600820c3c4fb030d0c4e178831286ef13ac232405d89c60172094c32d02510cee2859154851712741454287826e2ad208ac115050d0cd635b85de864f0d2c2e6430f8a1a161a173c4e702fe0b0c00b88cb159e141c5e190f3105e1d9c5dd805d094e2efa161c17f05862f8c5e7801711961444378854485874cf400b4293919604da118c231261d0a3e26a800282070cd4582810317410a3660a8fa9169509ae90c86e50cfe090a11fc23f1aa6080c6a3423f9c523174740400d801a059a118c093001a31f2115c33d223a406c5a04129869e4d0208fc4b702c1041609f8128813b02dc4d2405d8a0a144a00bc09d00ba0d7c00b84431f8a088a04ec05d002e0eea017c27105d64a4a00bc22b00ba0ffc00b84e7020a02740be850300ba129c01781b7136e269408dc6e50461041600b805d02fa041204ec17d1345005e02e80170456140c273833b02fa046c1af811f237a08fc05b84a70d0600bc28986d910da1f5c3ec88851e8e1ecc395871d22e2434c0b78a2301aa027211fc503005e286208fc1372502129c147411b82fa0cec00b805d07fe04b411f80b709ce140c02e817f108a129c34185130db214d43eb87d922e23d1c3d9872b0e3a0354869816f13ee0276187811f02360fec304884901a645dc8be809d0ab2112c1d9423f82fe27d2096c17d02fe274200bc17d002d04160bf89a6802f0ffc082805d0456139c11f92190a0609ac017921906be13ec28184a7036e144c4f887d702863d847a3812909a248bc4e68383002e4a54096839f0b3a4364240426b89f6140c09b866f13be129c4e7934702863d8432b812907061344096877e847f09ac02e84e70a060ffc11f89d1005e2802135c26b0455060625b818084d7179c02e84e7094e14d40a183630f8508fe273850306a60ddc869422b847e0d7c28880b102fa139c347805d13ce08ac4f7423f89ce01740bf817d13ee27fc115c4a7111d083617686870ba507ae6fd8f0309123ba20c4cea50402398202ec10507fe09ac0f5805d045605fc11f813703122e2453287f906b2083211fc54317122c6c532874b172508ae0f584e50a0623740178136841b07a410641eb84d6041402e81eb02fe23741158189831208ba115cba717122dc45328ac5253e0d6423d8ba483d70174135810502fe23740df813709ce140c0f58683094e08ac146886917324a7c11f84c3172d0a365608acb05ce4a7c564422b866e201c52d8abb21a602dc0f488290d9e1cac0b78293051a0e5a0f5cb6b08c61a0c25382e7170d06268b8822702860bec06e81290baa0c9a02ec26b0d1e139c283835702fe237409b827107220b0c176868521fe22541c38829105620b441781350e561ddc3838767213a0b2406a805d0312290c2fa8a8e8313062419b80b703d607a40b786cd15f21e9c2a8822b10910b0e54382c315dd0e4653882c315a90e1e17682710b7d0b76281863684d7041402a8137037e09ac1c387f907c20b745c94387820a06fc1358055070e04da14dc29b245d0e1e283837d89ca00ba135c10500aa04dc135837d070e141c1c84387820a0154135837d026e1a4427383871732129c31e438789ce0d6428182710d163f54414882b105e4b943bb87671526227c2a884a71d0612dc540437d826e2b2c57e84e705da1a1487f882b105e1c143b3855115d2024c1ce84b707ee16848888b0a84d7015409b826b070e4a7c283837d02fe2dc41618a7086fb04141c385070bce4a7c02a813702fe0d6437d86dd105220bc3b3840106fa2db2200c72b09ce0cdc4358a6d094e0bb42a8839708021f721c3c0550a22187c0bf837f0d221bcc36b426b80aa0e1c94f817f04d5100632b8552876f0c5c906438780aa05fc1c3837f15a90e1e02a817f0a220dfc348861f0de62b4456c868322bd0b7e196849a85bb41bc14dc4db10510a3e1ff89a313aa274c2bf89de84e7219c3098603139508fe4348a6084630d1467c401785f6005a082c10504620ffc11f886302fa28444eb8385051e2714139917101aa17d450d428f847e08c40be828f02fe27e41c282dd0a0e0eda147c23102fa141c273882f0ece1004289423f8462139c11f817d070a04dc281829a847f08c40be810509ce0a3c1c383ff05be04142738231047e0a3e1c3817f02fa0ffc4d389d113ea141c30c8f8e8463041427383ff087e05fc1188bd118062d5454a828f093a106457f835903d2))) (q (q (ReplayFast.packedGroup 6 0xe7a115cf8504561bb41fe428d80f6093484386911f0a0c9425a84f50c363f841ca424d9f0a421c19782b1051a064c14c824d0fd20944558428d865e2c7c1468ab684570d4c197822b05332ae4590828d84a21eba115d28d0455062e3c38f7a823b123c2468485054101ee155807b023a005c1a9818b051a30bc8438f85174e08bc585428d802e062c17886250dda0d4c7bd84f3102e11a47a3825924fe305c8438f85238e112a0c5c01705e20cb431283530d06152c8698259105220ac7a4870503160a3455288cb161d0a3628580210dda3e148e38b048317198435f862d0d5d047600b82ab00f61894376811d14aa232c4718286823b0aac03d8353023a421c7c2841e823b189437683530a1604741fe91c7053104761a990d310523d243f490b307fa471c5a0407b8556062c377807b002e04746178a9d1ef6205c7a388cb0dfa2c1a08ec01706a6142c2a590d3004220ac3bb928f18522a944658b0f113e06fc5d5407b802e0d4c5ae8b6316ca29548698829105a3d2438390b10b86232c03d8287169e2d14309811d255a2ce20c5c2ab072e062c1988b610a1e3e1407c8ab3169a2d54895906e8317143c07c818b14b21fa4528418b8662143c07c8f85210e0d4c86988291e921cac285818b053213cc3f4828d15622c645a08613059a42dc0488b35014e030405d84b902de0194263439785560e5c17883ed154213cc843850f1f0a299407c90d108950fb61a9850b0a96434c010882b0eee421c2878f8501f2290444f8a62872f421c465850f0d220e5c210903b0b72137c178844b07da306c8688b9288972bfc58586951589108624e84b505e2108460d8af9172613cc86844218a1a0fb457f87c5217d0fb628682f1065a0d4c8378829105620c47a487770f223dec1b8889f174d0e5e84382f106a6142c2a590d3004220a44158f490eee0e5c26f84f51f522e8444f8b04872f142c34183250c3640ec7f0849d096a44b4313866107da3052155c391072e005c155801509f2112c25a845b06a60c9484388cb0c363f843488395083f108458d439586a61a0c869882b10621c143c8841f0b360e545568331237d116e00b801509f2112c25a8b5f0d062d445af8325210e186c7f086910b362cea225c017002a13e41a98325210e232c30d8fe10d220e7c21fcb1b16be10861178ab2873f187c1a9868321a620ac7db8705073e107c3018ef5075a2c541178aac883f2ccc58b840185de174a1cfcb5116b22cec7f18b1e8557005c00a84f9210e232c30d839f080210641f0841909f2163415583ee88330cb45d28b091846069c24c440185e20d4c341850b0a96434c010882b0eee1c142008b03113e2e7a200c5d304b22b821ffc50f0b710fbe1a98b93045e2be2155c5a305e20d4c1968f4f105220b440282ab0c5e2b142e1827104790f861a98b7f045e2b8a1d9c69110262fd41cecf271dea0f3c0488d30872f0e5c5298017002a13e41a986830a16434c4158fb7073e294422284a30926293c1d6861b14950e5e1c88017002a0e7c8438f85072e0e721cfc017002a13e438b439d86a62a7c532822f14850e5e285854b00422a6412c8a408723005c0c98014871b179c09288570f2a43ba1c3c38710b63ac475a86a31e5d0e1e32b869b1d623c943548eb687070bb4593437d9e9e20c43c8845a853b005c539926917c10a2e14e828b264a224a0f9c0170bfa07ca173c2e70667005c8f44309802e4bb2173c01713fa26cc12889c885bb005c4ed82f113f90b0e00b91f485531a4414dc6ef1a7203f4748429996a62d248a88b5a8527143c30e426d802e04dc6148bab0946142c849424d86661fa47ad82ef163108be12c8308838f48ec36041b79faa2aea0d3c2ed258505fe07e8d3482fb005c2174137802e490a096c44509460a6208fc753110d01760f4822c803b2f2c00bc17f002e04dc0e38137003a0d9400b81ed02fa0e1427384a700ba04b408f81b710ed017600e817d070a140c1be805c828b17ac95b4137802e18d40be801d070a017409b829b1379017600b805d028a04da02ec01700ba05160e3801703da05f400e838509ce28040a285e108f20824965804109b217fc1264145803a05f44fb89ff0c06051202ec0170c6a05f400e8a01002e00740be89bd00ba17a41a58385245e1a0c253882910561d8438285f313f213f443a8657072e1ad435682e9260616848b881050e9e213202ec01d02fa005c02e933d13e9017600e817d070a140c273805d13ed05160be801d070a139c26c411f868e473c0a182f707e6108491f40d38b260b8a062c317034d01be7f08d0100de05ca049c4c5087102162f887f480ff0d64947407b818a17ac13686d302110176309886920de20a4416870705b9006600c8386803b005c465807b002e0a4c00b801d01260424062810701aa005c05d80c1014e05fc00e8093010a019403f87290e5e1cac7a387b30e4e1f64445805d0f390216053817f0126005c0a2807f0e521cbc3958f470f661c9c3ec888b0552017602e884901a612741d583ee80ff0cdc273824f02de0e7408c811e803b005c465807b010a005c465801d00f718d400b401d80fe12c428384e7002e05fc149801d058601ec568838d1799007600b84b10526141c00e84b10a0e139c173817f070608bc5ba838d157508be28384e70962144c3eb87b31e8e) (ReplayFast.packedGroup 6 0x136c30a832e839b05ec08fc11f09ca128426081cd072e1a140be8691015a08b42318121869213040e6839708d202b434283571af6033c1c585e7221e121432b8120845b1af4377829b04560fac6c5411f898205f4174811f01b30d840de814325be376406c828301c6449c40c82bc823f1304116842102fa0044166835909820e5c19980ad03d2047c3ad914d003908b60e6917107e636041cb80d50cfa0b3419981e9045a00721f4c5670ada1912025c0c10095072627988b883870fa401e87a08347107c0d18b670386176c59741c386ce00a40e141a38346277428281c88347068c282c41f0a1e4d545af813501f222c45ac4017802e1c8a018c0170061005600b80148a07005c45d4077802e01da27fc0170c0113ee00b91d489cf005c8f644e5802e4a82271c01713d9136e00b89c889b3005c52244d5802e2c3a267c017131d131e00b8a32898b005c61944c3802e303a260c01713f912f600b8bfe8963005c50a44ad802e2b1a253c0171715129600b8b808943005c5b9449f802e2eaa24dc017144d123e00b8c04890b005c5e94481802e2c0223fc017185111ee00b8c1688e7005c5f94469802e2f62233c0171859119600b8c2e88c7005c5f0445b802e2f02227c0171769112e00b8bde8883005c52a443f802e2d12217c01713b5108600b8b2c883f005c5b1441d802e2d9220cc01713650fb600b8a6687c3005c55243b3802e2a421cfc01715110e5e00b8a72872b005c551437d802e307a1aac01717290cbe00b8a1e8623005c51a430d802e2bc217ac017160d0bc600b8b0c85a7005c57d42cd802e2b5a155c01718190a8600b8c2684ff005c5d44269802e2d3a126c01717f1086e00b8be8841f005c5f24209802e28220f8c017167107be00b8ae483ab005c53e41c982f62cba0e1c17b13b9068e0148b2e8127180c1d684a9012506562598cfc831f027c07f92b283072f7400b8be11f0a2b6c0c7849d03062ee42858683245e20ac4168bcf1f6e1c1c22040938a121b84415882d1f6e1c1c0498492831f2f740c18bb9179e0eb425486831dbe420c7814183802e2f8430d801717c213dc5e28bdd002e2f8428780f917ae421c5bb8f8515b60d5428588b3179d03be18a873e80fb005c0bd8ad68023005c31a81cd051a01f414c81a30022170c2f4816b066e13cc33086c5102e3d1c7e381a715f5004600b8635039a07bc07781a3039201f414c92a10d0a060c008809f10a208641a586ef04121a440ea8ec08307005c31a80ef03de07340d181c900fa0a64950828d01d2008c043806d04120d2c10d903d013613fc32b818f042e06541dd92c90306070a0c7c0a7039a18d4074820f03e207841dd85a9031e093210dc01704120d2c95080e904361b0c26482690775082614c8685051a1bbc0b5829b0cc23e74834827f1d1d072607492d6834701f407781ef0c6a07b41b280e305ea4704348813700ca05dc268820903924b3c16981a283930c5c1a5811702ae0a6a0d1c1ed259e185c0d182bd03920922104c01706ca03bc0f780e300ca05dc269863500fa04dc34880e90776470417a81ed039a4a8473380fb049a358c906903d062e0a142f585ef057a113a03ec0ef03de01f493682f480fb050c17e863500fa46e417182830d1a10742d4887e80fb005c07481ef25ae18d41dd836302860bf407781cd051a06b43989239054208241788ad706b201f42f4834b10a10a8600b86830a9648b456b420981f6356a077c1ef01d2082417e80ef037a1d3a14cc01702f62dca146c0170979082604681ef0c6a082213fc0fd1a6d082600b81a101d2490c348829b04121d3a0f7d17103de0234348826d826e36a20f7c1ef0c6a45c40e6801701d20eec9508691026e08ac2f4834b0436029c12684fd04d305ec0e1c01716e62cb41ab81c31fa9093600b817b17a6233c59641cd802e18d4074842f039a04048b88691248607bc3c185e904571bbc74880f51b6107be18f81ef094104060e6810103da07bc96b9197004507361a38303257e0c440e685a904fe0b4a0b5c0170c65053600b929682031e0c9078f768133005c0148bd9002e02645b98015165a0d5c03e4099802e0054596854315ae0d6403ec017251e2f8203dcf8515d5013e8e48f4f1faa2b02014c01700f600a4027801516ba30bc1788f7b102e208c38c87910a4e2c1c2a18555174604dc978404f8052421c7c2807b009e064c03e82f109f2186c3078099093a12d420c88c107c21e3c2d187050a6e1acc3428b9a8133421c7c2807d05e2186c30783250c3e16347f083b306fa0fba03ec60f087d013e7c29087009e0ac4178860f065e112c12885270f16069c5d387031735013e7c290870c1e143c58d8ab316c20bbc12884f30f8203e440d4029802e040c00a807b065e07d407486ef04560bc4126821f0a8615540708865012204dc348813d028236c408084d1099234e4760830d009e05540a68f2b1baa12a4251802900fa1c3c13480db013205ac23991d504da071c5ce424d802e0bc400a824d037e0bf40f9424d802e479409b86911d2209449478b0e8457005c00a8b6506a6434c3f4865110622d5c5a28791037e01549508527050d040e03d822b0206097c2a54103a10e0ac42a5835304a23e142858021251e2c0c0c981028457421c3488f85064a01ec1268625051a08ac27c861b1fc2)) (q (ReplayFast.packedGroup 6 0xc60708030876b353c0b48db681630d7c05840e181c24c3c05e4207840e4c241ec83cf1dc10ec626587e6832b065409c43798b963d94859412d824604b2081c10318450d860818bf486a343ac1d18f5f0e6d0b160148834855713343de428185562f0c1628c090502040a155c2ab2452068a162c20d02f62f0a155c2ab06ce0a2401482ab02f60832155c2ab17860b148438b8c858b302413882ed05561a7c9aa428185620aaa081c281210e0b145cf868705de0cc47c28b0306a6143c1b3810306a2434c7ad8bef10560944254870501220c0c54c83b50d650d4625c839c858b0a041a9836702060b1409a834d86c2434a162c50f064a082c0ba831d062a037443782c48617128c2228658858b13b402f865706060aca02fc35321a620ac7db833b0946142c22286830926017c38288290ec21eec89684610d5a0bbc1f1857d07921832140c01505421fa42624255802a1312106c3850a16131c1068a370bb627fc1a98255145213e428784ed0662008425182811eb61a0c86984bf034644b441583f90cae3edc13e9117026a05dc1b292f910bd0956263825507fd0a0626382ef210e27ba12ac4b5098d08be149857b011a1252106c255041a27fc2638281145246d440b8f47210e08bc4f74281a38e131a12ac20d0d7a1bb2117cfc7144108361af820d1e82068a106c4c7210e27bc1c281b3867e13cc33081c681e313e407840318c4a005437586250062187c78d40bd8c4a02f446e861e817b02f49148091041902f604881b3017a0262106c1b3041a0b14018420d8366189400a86f11e3502f60d9862500560d7c03780bd0212041c07080310c3e3b9469183cb07a23b3478480430f9902f631281b3041a005408480c3017a019484e841106be1bac25d83b706f1083631281b3041a005442a420d8366026431281b3002a1bc4181802b01223ca468081648367421c0d9800504b23e1412a8605041a0fbc7c991c8841b49fc7c88f388367421c04980051f0a189434c861f0d221bec78c402b841a0a0400281b306a209640158135012600a41178b7f21a61a0c285833110563d6c7db82e9222e024489f8b7c845f0a040d982d1000908368438280836700ac1408093000a0d640d98363028e41945d780d507620a041b190650822089c3b541b38502001404986051f0a18945b4861f17661a2c453402b88020834140850f02ea03540bb8363069a0014117907924fe14344188f530f220c2c1b8802b05de2de2015c281000a143c0bb834d06c61004117820d02ea0c7c31281b31ff2024c1fe802b0dd908be1178b7a8057035493f850d0c2a20c44568f530f220c2c1b88de500560afc52e4401841a0a04287817501aa05dc1a6831f0c4a06cc0498005175e143483c86bb175a1004534420d8502143c0ba80d502ee0d3418f8093000a189412c820d175e41e45d6840187fa00ac37643b1a0f22eb21cec52120c6146a140c39d03de0a0446581d48503005412684730502086a1d7c21b09563daa1cec015049a18941ce821b20de20a47a48f6b10fa07521cec44f04b2005431286f10c0a087c95d42d186a208ba12ad0870d2218940498f850b460b44843861f000a168c73c8259229e3c62106c25904aa29a2049cf850c4a187c00283590c0a421c1af8f411d6603542ed8691012618d410683af0db63a24415882d04aa1ddc383839d0af21434532889f14a508361ac86830d0a1fdc1068497174d0ebe1ac83af20de20b43ae86f914f62a049478a4a875f2fb45f3928f16650e765478a93251e293a106c6830ef1024e75980dd01be4d5409e80650caa12e4863807b80860422027c50f0ced00167c286250c3e024c843850f000a1e140278ac115be2be47ea868b105220ac7a487052032174c57e82ef0bb62b42027c6030d221f1478c4005800a3e1403d8aef0c063e148438abf01264bdc414882b1e923edc7f18add0c3613e480c8af4800b024c8438f8509d20014560850d07f62b14222804f100e1522027d087158a4d542ed813511622b2a002cf85000a2be47c28005012608345688357210e1a2c027882910563d24382840315fa13e430d840115bd08369aa85db026a2be44588afc800b0d5c002820d11d23aca002c3fb0a1a180c1ab809309d249fc4148f49080620940498f85161613e430d800515c5083630180931f0a2b541fd850d09d22092049cf85075e0ec41068af71f0a0ebc1d8820d210e2b0c1ab809315fd083619290871f0a12d47f08691041a2b045628c5b0b350836312861f073a2be43428091083e174c10682e91ec62aba1cec6850c060e721d8c3af1f0a143c07c8ae0875f421c7c2850f0c4a1e1433b861b09722bb456184f90a420d5c3768eb301aa41e457b40b5959a114c55e400586620e4c1fd84f118761eac20990e1016a02ac2e285c91e9e180c2868829105a1b4445e8707088e112421c83af0762001220fd00b1fa90e2e32f84eb101d0d863e4833a81271a0c04942dd89e63f540e388290cae1cac35c82b4857b14bc90e42839c8a37742488e5e84f717ec89b84b10832173c263422d84b6094c1ca417f82fe3a320e6c343242d047e08f81cd05de0a6427141cd823e07340bd82dc839b047c0e6822c838b09ec1f98f6122e246e46c0850101aa071426d832f115a43648648418845b09ec174836f22e246e46c080d5035a) (ReplayFast.packedGroup 6 0x2b4542407d80fa12947c28abd020a41bc5bd4105820a2da40948b85094a20a47a491b505622df2094c07d094a00ac0c98b82820b1294882807d00562e0a03ec4a500fa2da42879355026a2dfc2ed8b85067e041487c84b5116a2df2082c07d16d218d403e8b69094a278c2ed8b85020a2e0c5bc85cb015e17e40678d76820b01f45b484a50bb62e141af86e9044a1e248a091c714ba2de458a873316f901f60bd89e280ef01dc7bd88171e8e01f4256881d0f7e0bd40df85f3090101f67e382d280ef136c33082891ef6205c40e8f470f7e01f431a84d905ea02b42f9848105ea18d426c86bd09b601dc1698fc7095a0d8c0a182fb252a1f7c8b88731074e0c5c8e8905505c20c3406681b91ade07ba079c1370153349c07e8e7c80bf110c059862501e5008601684c1023e0cc4054805f025210640e4836b00420714217402189820e1486988291ec21404264917106624a3c010831109360d2c08281cb09b61d3c12c820d0bd208f4428826f21d1072e0a1917101c603940e5875502bd04a601684c1066204a400b825f0393047c2608f5b070904a60fa805f015200b42608331023e0e147ad80d905cd017e054802d023e13fc094805f0c4a1bcc93d412989fe047c35e836c81530bf4271802d098213fc0549109105220ac41883031e921ddc3c8842f1ef604a43b783110166096412f81350c4a136c20c86f306ca46cc0b9832f101a12c2016c305245210bc01681f709e63ea440b8f4701523ebc27181c901b2136a0fbc305005a449418841e7860a16aa0e4d06f065d05be23081a282d719c497f412589e60de2090c17b090902ce059805f01d2005c0929219023e05ac23c81af06060a6434286911cce048412e816e835f04dc0bd921902d611e40e481af035a05bc1b280e9023e128400e842104e2143405683570dba44cc469882d03ce121438382470492033406a85ff1136113a0e4c309066e10820d7c0e9023e05ec250801d084209c42868357217905be0bd839682d7486402ec2990d0a05ec02e405581d20152092c0b300be049400b414d82f6116a092c17b06fe116c008850301d2033c14c86850d2235ea059c05f016605aa066c097254d02ce00b8305093e0d7c31a8f7d08ca3d041f086870a16107444a8fd50d220d5c17681e91056399c26a87770249017e02f80b30dde017c05980cd08c6127c18182ef08ca1a1c93d406d8606382c20d806d2639033602f80b308c600a418840b380be0c4424f801701660f84914841d08ca0bb4138929306ae142c8698135105620b484e85550eee1d741be80d509aa184c44f9070816748a420e80b311961352059c33705da09c4342835706fa143430986e1105220ac3678777059206b4110830501223df442e88531cc9017e00b929f002a138c00b84c1069e047c02f84ff066202a4884882b10621ddc3c883710166106417383650d22049421783490606053478a92770406126c6b180cd0cb6033a0a6c0150c761b1c2f38ebd019e111c6ae412584e2225416481e703f606b48908f148167005426084e309fe0cc408f834f01524424414876d0bd202cc21782710e7a08f427e849a816717a400a84c109c613fc08f834f25fa0054991849b0152195c89684af1072082202fc015002e02cc4a883bd09be13f424d865700bd02ce00a84c10662047c27184190166126c3bd842f09fe0fbc0548365112a0eec3488f5b005e07dc0fc81351c62362c8f381728167005c0598657002a0336276805f8982017c1c240b3802a106426084e3024a033c22388c3085e005408f83031ac902a6286832e80ab02bc223839e802f005c106805502f9005e18d827f002e068c13880b30151005e181801681970d9c01440b3802e0ba418d827f08ce4a4c09a855481530bc400b80a90606068a054c2550636072413f4055860a005e00b820d019a053200bc01704aa0054233831b04fe3f544148f4901520bc423690b100aa139a054c0170152032c1ca40a9863609fc2338fd5105a1d744148f490e56005c12a850b06ae133c0f4833d0ebe13cc85882d70d9e21ac2e885c70cae09bc13b827503460d041598119025e05bc15080a9040602cc22281af0b1e08d411b84350c22101200bc8dd002a1bc4225861f002e167c745431b866602c418d433385fa0ccc1ad85aa86670a44014844a86370534106429f8646417a08ac34b03da381408a809b066a0c6a096c3b7089504762108469025a130400e845b07f6142423184f306ca047c7bd829d102e07b43d986d5023a10e47ab843a825b04b423184f308d2108419c811f0cc20a7c0e384a0853f11a47b09171020a134407180e5053e1274898412d88d21084231812d0909017600e82cd01ae00441cb833300b9124678a8f190c5239f2045c1e521ea077203dc08b00f5114e299937285f300ec7a2835d05f20dd43cf8452837306e486c44618cc2198c615445386321e948934231897208c42bb443f8882447421f403ba5320be40de80151e8a20241ae837508da0c64893859508a6077c01d87a30355114e31c86ea889313e400a4447815a02dc258441f8b0a16d2209c25b04c62b4a040c5a90101100e74a8e9b0796343a200c1f10cc209321fec68509490fbe26084db09c61064189842e83e71bbc0f943e3866e07a405687130e52093a1dbc03102fa1302070c62502f9)))) (q (q (q (ReplayFast.packedGroup 6 0xe1200dc8dd0c4a02cc35e8223004201bc00d802b06ca036431a8f4119ea03b43488137011e038c03281770f86132426985e3085219b41ee901109f617f47808ef70912380206cc62501661af40c0406f80de179c06c811f0a1e060637781370d223c8208fc06f084a047c81d811f01b201bc211801b005618941b28769218e1764070411f81b2006c015862506ca12e490980e081b3006c3c4802b012e1a4409b88dd01520082037c06f003600ac312821f074e1a440c0850f10ae02cc09b83dd07b61af478a80d9023e1bbc69c8e5f1e62153c21940d98c4a02cc35e80d8830301bc00d802b0ed21f442d383c2828f1a0c05440e181661af4070411f91ba00841b28635015205443e140d9826e1a4446e801b00560384939863503020362070c8dd010103662fe84fb1e39020608f80e080df006c037802b0b6218fc34888dd012e02d40f184b9048a09b4010406f803600ac2d8864511ba025c1828303016a12e401081af0ddd006e1b2801b00de13dc04040c784ce031c6a182011ad9031e0ff82031c3102062879213207501be1e2824b00de189405986bd11ba008404081370551020603786250166237400d82ff0d7a008409b8715044603541d68e7101fa3462037c3c504961a4431280b30d7a006c46e806f0042051c111406f85fe1af40ae81370446166c06a401b81b2189446e806f018e006c01080b3023e1af4939863504461a4409b80d5075a39c407e80fb1a320fac6b8401b86ca237403780c70a1e13dc8dd903b0c9612d41dd81770a3e054c371808102f217f43e38683204a006a040c3c509ee143c28f80010dc640ec1b2817702a6237403791bb077612d4325829301b208ec0d881a50482195c3a281e5080e02048f1832b02f21a0c73e836f1402278427981c682f302a40a4c17b0df5031e1e2824a80df0f14125806f01b20f140638149116e0394071802302f209140e0863f21d606ec142920c82f30d940ef883d0aea061c9064149807a22da063c06f03a618940a480b30d7a036407180e5078a23741b2808d03b216b40118187241a1e840bc83eb018e07b40e681f2830f0c8c142854682f310ac31d8eac829313dc287806f06ca4b7481d406f81b203941e28625029205e4201874300dd05e605986bd02f211b407041498a1e13dc0a4851e82f32374010925519e9052606c80e5078a189446e806f0e86100c0a48021016633d435e86ef08da49520a4c6e311ba088c34886831d5501be1e2836500de343c9058e9a828f04dc34886ef1df20eb40bd801c81b30d9483280d881c304dc1b640d991ba0364312802101661af409b8691045503661e2824b0c4a23741b28eb3004248647a080b3044604dc34880d5075a367c07a8e7081ab0d540d98268816b0fd4103802a81470fa43d0407d85fa0362036c3f1071e00aa01dc3490d6e00ec17b8363239e45c40a180a325aa0a7c073403b8d7a02cc91480e1004100b61c9802b80da00ac22782b1005601b40168bb9067e2ecc5d884ed089e00cc843807c805b00ac036844f09f240ec015806d005a2edc5d98bb109da113c843807d00762ee419f8032807700ac0368193089d00b624e802b00da2ecc285844f0a1e2ec4276802d13e6421c03e83571faa07f425f8829105620b459183f91e923edc3ae901906762ee409a84f902ee1ee4181827d06ca0354566860504b61be411c8a69057e1024864402d805601b4227850f005a03e45d8402d805601b422780e9038a064c5dc84f3067e2ecc016807d0067197c0e3402d81d201b4015844f0a1e3e140e28363044e05e40bb8fab20fa2ecc06e8135028e0524015806d1772434c458928f10522ec45918f492162170c019818714d219445d6402b9efa00b401586e70c6a00ec00a83fd004202b434880b5034f033c6bd40b5805a01f401586e708e63f54414803b068a02d40f8886b227a07ba05ac02b0dce0d7c18080b4805700b401586e90c4a02cc279833f00fa11cc0e39229080100ae016807d0056069c126850f26aa04d47ea882b1f6e0cec07c8bf0834f00ac016807d034e143c9aa813506ae22c40e4863501f229e2015c22300562fd20e4d0d3116220a47a48f6b01f22fba0d3c02d00fa005c1d7803b8c6a0752016d0870392083c31a81d50c9e0934239911d102e3d1c375922f034e07bc01d802c8393421c23982fb06b602d412686eb034e00b417c922903de01fc0f841a7843618d40ea82fb22de03640f740b5a43216aa036c0b5210e01f40bd81a700da1a14177835306620d9c1dd869121a63d6c4188791039208344018fad03da0d2c2bd8293140a035496990791405072605a850f0f02435437189a91d82149c9098365137d069e05a908700fa143c1b3806d20fa072401484b5025e446205ac1a706ce02d403e8291005102d600a806d80da02d40d3c17b041102d6036850f066205ec50680b501f2281a05ad01b102e3d1c0fb406d86a602d47c2806d034e13cc94788b915c5069e1968f8515d20ac40d3849917e102d606583670dde1a1417782bb0d220da2036c06d167a0ac459a87e9166d01b67c282b103921a1417782bb06ce1a4405a90b701220c0c85d800d1cce01b424e825115020e2c53c41f79f8e28120e5c263015e0a0205acae915c202d457141c980560d820e2cbb7005627ca094ccf11b8a0f5c6e54105815e) (ReplayFast.packedGroup 6 0x217c0bd806705d21bb407d84f9003e096c5558abb036e0cdc46782711052104c395871d047a12d42e186c70be22b3c278887b0829019e006908700fe002c348817b0d06007c12d88371d55007e56c8b7503463f54285882b0eee064a007c00d0a1e003c29f80e0801f03a4005800d00fe217c8e390870a1e067c1818013001e106c95f80672156025c00f86c3004614ec00092911eee0e9427c8556801f002c03f830301d2217c0cf800d210e03f434881a9001e14ec2a085230b66060403a81d30972053a007c0e9001601fc42f830303520034287853f001601fc18180e910be067c00691c7210e19cc07181b1039a0ad499480bf001d038e07180e581f603a442f819f022a096c5ba80e517c5045655d8adb01cb0cfc16e40e381d2217c0cf826304ae2c44564833103960b72070c07f001a421c34886ed238e03942fe81491e6d01fe0069087001603a491485db26aa088c09a863501c2094c12d873500fe2a9a070c0e104c2292451d81b3147103860d1821315910036005800d0c6a0384161801704b60b32070c011001b002c07482e724520d7c00691bd01c2094c03bc077050d038600580e905ce20ec91484d9088201fc1f0400d802e08b413084d880170384005801704c2098c0968635245208ac2208305227a0c5c1a292df07c20fb413886870cc20bb4390912f0232127479d81fe801704dc25c81b506ca00340f6811f052603a431a83bb011a038407e8293001615ec0718451210e143c348814f09f21d9408a851c829f1bb468d8d39090e34aa09bc365001a18d414981a1011a143c0bb908701c20e7425a9213029e4afc045926b0b2e05fc376884281cb05bc131883481c303a407d821101ca04dc0aa86250286069c31a80e0826f084407d836502e601f4074862501661af400d81370d2235ec067818f0c6a0a6a072c21101f60d9407480e50c6a4a0411181a702e6058c17d929502ca0e9c02c8214834f050c0b1c01b026e1a440d340e5842218940bd80e5028602cc00d86bd00220a72072c0e90c4a0d940b980e501c6058c08e86bd00fa02ca0b1c86f0606058a108c0fb01fa421c149800d044a1a440a48d7b0072349a0bfc5fd0d221bec41a817e80df0dbc37d400d8a1e0d940bb908701f603f40748211001a43e40378226801b114428782110f0a3f841b281770526421c07d80fd04560034046823702aa08e404581e51f3a15941174239834a01046728ce301da0dbc1c18888846f412c108400d8456114428782110f0a3f8407d80fd001908d66bf81ef1ad100361b291431e820a4c2bd9087011a0c14348800d096a17f4117c0a91a1e1a74692400d801a33a4672848719d508ae074822a842303a4108822b8776110c7be422782aa054c3cf869107761a0c675421181d2033c287836502ee08440a98cf484230a4c07480cf01f633d46b9808f03fd0536683802b1cd1017e010838100bd030607682688177001c3d0408585ca109c083404b81760ac405d908702f6012c4f28a11236a205c7a38fc7141d012e05d8005064a0d1c0cf8303002608c42e0804b010902ee0028227029a129c11584bd0176084424740bb82f60084908822f018202ec2088655020d08be097853c845705ec0658020829b0d9c0a68021013205341488020829b0d9c0a64227800a130c014820e800b00140bd89aa800b0e7c002828107220ac45458a850fd22a1a002c227073e20c43c8800505de421c52f4005866246fc0024227a4fe2a0a0f4c1e92299049e09380ca843700c405942178136083210acd6b1ae612246a042119f9246d2107c17b004108261e283b880570f54015420787ae00aa101c3d3005507fe254802a83f70f4401541f9879e00aa0fbc3cd005507ce1e5802a83e30f2401541ef878e00aa0eac3d90055043e251810e839b0d1c419411f9fba047a019c4eb006507262e1827a838b0d4c18541b5860608ba08bc6390cd102261f281168097022402540ff86a60d3202cc0ff07d5006602c841e800b00140184013802600620c0c1810369070e83e80148307060c50041c18fe2061a0ddc5670385024e049803081e303c40c341af83024cb20c9c357113d064628584be82e30b948d2816a825320f403641238b1612242438de6822f12d422e41119bbe162c2458e70821f10dc1bb865f09d60c1c3df90ce807703a401d922902f60a72086c2110bed02f603683bf0c8500a604880288137168c015408583220852014c1930052041a026c403005500a604d8085002a435422486b7005212cc213806d0bda16cc29c804d00d6143c06e81710212102c7b98190809b112404d806d0bda005401484b321aa16cc29c80850d6e037c28780dd02ee0424205831d0322013422640298136021400a90d508920d2c35b85db0a1e037406f81090a3e06440868111063a05c408b83a104220cd408782b7097200a405e81290346048c5ea411788920d2c36382170ae6045c7fe819f0cf1045e26b840b022e0ab42984111802a1e5c088820a821b0c7c4388f72813706bc0c9844906960e841e0809b002a145408480bb021a11ac19a41af88920d2c0c9847121c604340844193802a112481d416b85160fdc0154131826205aa081c10317a904a601581290e8619ea0c3c0150075060622484f90075047e1d3852b048d03b61d6802a80ef01dc26a40d98d06)) (q (ReplayFast.packedGroup 6 0xa9415383b108f901861a0806125c633f2030c1390f6101460918110807f15bc0864037803216ca015c62900e1006601585690ace158c2b285ad0b5e000c01f801903a6426c03881630352013414b87a9004e18a40d181af26523d0437640278302348a00cc569000600ac2b385630aca16b42d7852f004e3a947658f131c9200dc40a87390c42014402b82b91b463e6400c40518056158c0138ea50aca3c4c2b480030ace3b2c01b88150e72188472485ad1dc6018470f80e50e36024a013c5ad1f3202542b480030056159c2b285af0a5e153402880570572209c094802700f200646cb8da50ffe363203cce371c9a420c05c40198032348c75390c121063c62013c7471fca066c3a6909100f23aa471b8ea71b2e37ac2db8233004e420c7554079852e349403c8da680a315a4001802b0ace158c2b2811f0e8e3f940288e68823f00ac07240eb834e340a072ce611c6639ac03086810b060aec7ce8e7c812b002c04a40b98d3a393a04ac54d0aca158c2b3802b0ad2000c10080950e72188429785af03ba015c2d680b9041a18a47cc8ecd1dca392c75381ef09063bfc0a98df6817300ac2b4809103b90256028819726a63a52049c21f20ba3c4201fc5670b5e00fc0e9909b00a501c60bc8e6880a70394769403f805616b42d7803e80a300dc8d48189102a39ec1008f12807f15a400185670aca15347698e51269e00dc0cd87390c42159478f85631e2e15a400181850a5e15343d48f1b0b0a16dc00c86f71b56192415c8f211dd646247ce402b829a07440ed85690ace158c2d685af000604a402881a903321ce431081a10b5e16b42b381db03a205342b480030056056c028856502c604a42b181a903321ce431080530e821e6c0f98dc9007e1572029cd151c7a3b0c8c28e1f03223b32028c02b02b615a4001814d03b6159c2b2808300a234547678dc51bda002c364405180560eac0ad85690006158c2b285af0a5e0144789811f012a3732028c1d10056020c03880510ad2076c2b38129000605340cc8741212202e2028c05300a2376a038c02b02b615a40ed80030aca3494678809519f500ae2b481db0ace04a4001814d03a2158c2b285af0a661534038818d0056348468e819908b21d043cd839b007f024c075800b004100ae03881b30056391c77e81990e7218848c28eff077e368401f90b9057616247cb8f0280e306cc7658d151c7a066439c87410c4242448c28ecd077e01c46cd41b383663b1c68a81f91d8506ce0d9802b03e63b7a0d9cd1703de34720d4c1b31d95069e71e81f31c8106060c08ecc8343345468b8d03025a387c0c8c21f20b905360ed85690ace15942d780031cd239ec0a68e7302f2020c6f0809502b636e204ac45f01290636692802b1e0103ae04981d103b615a42d685af000603ac0fa91a90e7218840c691a50f5204b20c6cd0703e64694735412d825a345c68187e51a4504b60f98181230a3902075c40d0ac61594297812d081e03ac89b84e1019e0c5418c8f991aa2092442f40eb881e10342fd80eb019e06a20bccd0703e639aa075c2b91fbe49f4075412da34a06ca049c1a103a2076c2b185ad0b5e14bc049812d03b601a40d9412d8a5e14cc3468029081a159c20785cf0b8a04b400f8d7b26621d0a096c5650ad2159c096862902f2000c2c4852f0a9a06148d487390c42063437b86491bf200940b141798a5e42147cc81a6825b000c0c291a90e7238cc2a685890dee192473d4093834207442b485670ac615942d685af0a5e14cc2a680930dda1a3409685cf0b8a05e40018e8f1d2238d40c291a90c921624296417981d2172c0c185ad0dda16bc314825902f21a0c0c841798b421ea40bc412d83b6469409641b39dc607cc69041a999ce07cc6b54093812606820d3cd0503e6390a0d0c2fd034216b42d781db0ace3e7422b801e834316bc2978068800b001453541938c86385c036419191ba2c2a0c0c1f31dc905fe0f98df082f33cb479a817388a63e7a039d119060601cc43741639dce34940f98ece829f081c69041378d8e3892096cd2d1de607cc76d412b8ab61584765412980064cdc01b8d14823f3b8c0128df4822b164403440fd9b1e0874084409b813607fc3594015802a008207ac17d0041039669481f31dd5015600580e90c6a033c02a8d5081c7025c67a403b80760082070c1eb0f1a122c2438df0811b3e741c3407f9f321e82033c6830885003e182800f0d4d007e7688ee903e6349a009c1e3001f079484d8128801b1a94036400b81d2002c00690870026003c0a986910f724d540a480fb246635ea007c00f001a4414009809705ca03ec07a8013012e003428790f9210e007c15881bb0d2205240338235031e36740f78dac803f03ec07a8013012e003428790f9210e007c348814900ce01d603a81f703de3b6203acf2503e23b52033cd71031e367a00fc013012e0234006850f21f216e41d14013801a003c88290870d2205e2007c0e900fe0eec0bd800b00fe03a442f801f00260c0c0cf800f001a421c403850f00ea096c0708be3064e13e4329812b00ce2f52070c6bd01c901d6005800d00fe007c18180e910be067c0079087100e01d407d811480eb002c006807f01d2217c0098303033e143c19384f90ca604ac56980678d8613b40c881cf2199007e007800d210e01fc005880701d2) (ReplayFast.packedGroup 6 0xb5442081930322037c05583730c4617e206fc84103224c1c06080df026604da0c8c63b0321064e711884102cd06460a480b4831b01ec3d6418b8c7600a401b418981da07fc76f418788ba090c10e83a30a5e46c405a41818c7602720abc18102ad057e0af8e72812b01dc21584290c76134c04a41498cca05c20a3d3190376011c0b340c982920362002c2190009028606480cf0142051a0c0c1811d9207bc770418182ae07dc1018ec282fb0e9c0f1417b8b7a13720bccea11d2a07bc74d415f9cd607bc7344069805201a20abcec71dbe07c477d4011a20a00420a6c6f5002102260448010828f1f3c00841438462004209ac195002104ce1d8801082630aac008404f809e0042092c39d0021048e105801081f303e40084121a096004208fc293002104763c28010823743e4008411985620042088c6ab0021043630d801081ff192c00840f5a6aa0042079d143002103c6759801081d3467c00840e5a1aa004206fd07300210376843801081b71ee400840d78f3e004206ad03b0021034e3b88010819b145400840c5896a0042060c4f5002102f625c801081731b8c00840b78a1e0042059c6e9002102ae3738010813b1484008409b8a3e004204cc51b0021025628c80108103145c008407989f2004203bc4f7002100a62d280290fa501967688d27040e3c3202fc1fb1a4d015603d806c8077036403c403185820782010c6450c86041c0848e17032602d400bcd0d096e0b5200ace1b261d004600b8021002200c400a8098806342ec06f80dd01222374181886f02be019411d92570ead005600b8021216e029c85d80df0122004410d88dd002a0d7c7a08f83060a01dc01d811902be04f43358030803701ec98c4017802e004404d4017812a020402a9219002248a400d8077002e002c07480110102017c04a8625016648a431a8d5100b2364c06b80d4802f020491480110c6a002c074801702d211041f68db905da055c730408181d2027418181870022020204ec17b084203a404a8625002202cc25086bd09e6047445c8076812b05f404a81e681371a44079409586be05f2022c1dd03c601148ab40938d22051a002c23f08ea001202dc2fd0032016a030c053086202f202dc17301a616ca025c03d06a100ce0258033041a0084374802f01b21a4402d8225019e02746c5405b870a142c0108711044a01f2025c033041a22740104033805e00cc19f9135102e3d1c0109355070a3f540a189e680670cfc89a881f100a1c9c40b87b31e8e172c27883fb0c0614340928f87061e41bc21e90e10daa18bc21c80ab03e2123402d80db0e3e0822017c021005e27d42ed8a1909e60cfc84389e5070a012c4e9830100c200cc0e38a110cae12d48e6404b8042421c4f2802f13ea0d5c1c285db251e2862017c0210a1e0d9c02589d3077600bc50c908713ca0bac13880b7252602544e0402f86ce0eec02589d306a60084287908713ca0bac138868b1faa00bc16f8829105604d43f6877702ee0b241b282211381012e1c28021210e2794025868505de442c41587050126284425a81c1025e0834466809a81270084025910b10561c1484389e505de143c07f92d9026a195c0bb80f106ca1b8c04989c0809728640108331210e27941b382ef009607d411187e91eb6284495c84b5036902de01082d10626083486a89aa805b27d401689f88163086403e409385a2083203ec38500bb01744d3835f00fa3d044d1405d80ba26dc01087e9056226ba02ec09300ba2692049c09313460d2435b802105760d3c17786870a1e1a44885882b0eee3edc0588365052605dc09a82cb067609bc4d78329034a04c2058c36700420cc47ad885f0dc60da2049c093136e01f44d3802100ba26940fe89af096a143c3c0820d05a200bc4d08095826a1faa049c07d0316269a03ec02100fa0cdc04989b709e6071c84389a48127176c010407d8042195c3308599136d01768438020803b286405b89b6802f02b4010401186c6004417d85ab00ba0084008917105f6002c31a8143002e0d8c40491bd00aa1f7c94a8223018a06b439883a70cfa114c0dc807d0e9e01dc82a80cd0356000c00e8119244e0ecc1be80ad007500761da8133082e0302008c093003a0174010817d012a0b348b78011072d025602e802100fa05f2049c20f00bb06fc00b403b89e60e243948f47007500c6279803b10523d24018403b86b24b2483786dd0d0611ea018cfa9087d005e02e803b002e00c407a405d816200ee02e8291245200ea02ec05d0d7a024c17d85fd09f60b5c4108709012a00840058e7a812b017427981430122057c0b28119097622ac1c44093813200ea02ec05d01d200ec04980950c6a0f8204ac0e9023600ea049c0ad01d200ec4048363237a119423f88cf08390176010839111ba11fc26a835909da017440484650a4a107202ec291013100ee01d8021024200840bd828d0c4a00441cb80ad049e1ca43ac805d01660a6435e835704e204741f182cc80bb05ec0088397001601f400e81e9059900ee010817b00160c0c01d836307e636040a1923f0cfa0b3400e81ad244d00ee049803b00360174010409380220082046c0190f9501e60e485f91e2901860108061097212d42e0406180c201e40498477008e0ea42b388090119024e15a884f02cd01e61ff802080c3008467e819500c2))) (q (q (ReplayFast.packedGroup 6 0x4840028003006602d401e82790ae2415a019c005006a01240194035806a000c016804319ea00e2021c003030100e602b828f016100d60ec81d3000a077401a81de800b000c0b8815703660764001802d02ae015c1dd81ff012a001431d8f04806b00f4019c0030262027401681470f9a18ec71d402d800600b4019806702ad00ce01a803902324c6401980770302215c04c4033806a00e408c9319005a015c06780e50446076c0bc815f03120dbc0058032806b00b40d980b50086046498c402d805a015c8ed8fe0805b00b435291a508dd00b602b817480370c0c0f2401181ee349a006d0250a1600340e28a2b13d20cc40e3400d93f2060c25191308007006c001800d0196011a006c01b000602f40628011001a0eec016808300d900b61dd868300b90036008801b017a02cc016800d0c850046008800307761a0c05e91a50112006c07f80bd003d00b600d8003017a031413580471131006e07f802d00360084001815d01ae0eec06286831d5600d484b81bb00a500d605e815d01ae0eec34180c50732054c6fd81591b9e042c755840d1da2066c01a863b1e3a10ac2fe80db020200e4050402d8006057406b80ff0059014e3508f0c805b0314064815d077602f406286831d563b4473e800b06de00b200dc0210006057406b83bb02a603141cc80530bfa03fc00d900280a703140ae802102a6056405b87eb02ee0c7418a91fb055e14ec0ec85ba804301e405c807a80070244001401b907e3c7a001c0bd018a008400180b9071a070a001c0bd010a042401080c3017a0314029801b0f42114c001805e80a702f4010800301fe007a010c0bd018a03f4010811500a601840b1405380ca02f406280fd0042045402980b901660b12032c0bd018a03f4010811500a6195c05e80c501fa00840838109013e18ec0d892fd01a1018605e80c501fa0084083808500c202e402940618aca02f406286730a82014c0528081019a3ff2001c0bd010a0314001806102c63b9c692801b03f63c2a030c0c5017a021408381090186018434e82c500ca20f400d807f01450196181804c80c302ec030404784461a0c02e804701fe02a202ec0bd01aa0192023c223000602f40628077016e037404d8691003e017c41e93190c76010c023821900fa017407682051436197c5114003818a032c2fe8303018a032c94890d9017a42142fe840d0c4a035c06f81090f2a01c4036804d00a6007c046863b00060ab487d832100dd037e05e80cb0002035c062929121b242141dd8683003e20f43ca8f5f0ae219cc0a2864d016e0b3c054828f00b9032e05e80c500ee02e41c6809a818f37b40bf8cfa8147343c74d81fb1d45020e12184530d06017a012c0430f4214cc0898d8f004a000416c80cd0086028c0414025804a14bc01f4065a34a420c032407b816e026a001c04700da000c0388129004e061409582010b020a8c29486470c921ff40b187010aca067433a403f80f61e82015c02b007d0086083806d00420efc004863e817702cc05140618166018201fc0cb018a00fc081407f817a057408480c50f2a056c0aa9305024500ae05e8091005618ac08383bf00da02f4015862b0c4a01ec03f402b817a024431287a9006e164400d802a808f037c05d81a9018e4c6402180471aee05a46e640c7818e34840fc80c51df9031e05d8ee280fb0864063807c81d3033400d810900f611ac16c87cc81bf02ec6908f0703f63b8a019ca23006627da05dd1a50176053c78340bb8176469478340bb9a423b2c0ea8efd017611c478990830bad02ee7f080bb2109035606280e91fc202ee29780ba81930f9c10e40c180ea3bb202fcf0d00be3ba2041c52f006e3bac69481fb1e1d015e02b8121030e030406a406981660272033c0d5018201dc6c740578266024408a81b280ab164401b403f97b6233c0d1402b804e00ac0d440299f061bb2004c0091a0200a400480df02a6015c3d6806d011a41b401b8593004e07d429c87d301d61b1c0b18071045201543a387491fca1d8c0cc803f03ae33d4026836f04c901560758027025a461468a402980ae002406f80c502a64c1c0148443032e03149838153010604ec0c8402980ae0024014818b004a015202bc63b0012037c0628153260e01b409d8065084e041c033400981be0024059863b017201a407d8443026a0684062815d02b205ec84d805705e6077c8c382e3033e0324812800b0d0639f2064c0c91e3905ee2b5908b0bfa238485041358012037c034813482eb17747f041358c760334036842702e903ee042800900d218ec0c9406981be0314983400980d2037c0668081000206340bd80fb0012158c7cf808d20da00dc2c981f50fa633dc36386cb026a007c01380eb02c61a7402681d700e2463c0ccc1290abe000a09ac1350f5a0b547f4874e81f705ec0c7884100d206340cc80df02b24c9c0d281f11cd603ec6b541a59ace39a407dc0fb042d068607a80dd01921a440cdcee91e1a07c4768419980c641b401b81d90fa6063c3658fe923bd065e03685631f3e0656341801e82f7037c0668174801301b498387ad08d600240bd418d831601a40c68193812201b2034c0692106110c33282e5234a06463418064826f109c06d40df826e037c01b87d300f2035206fc0df02e2055a09bc0df0c7605240ab4133810a055a06fc1390ada) (ReplayFast.packedGroup 5 0x1fac00280030016217c00483bb023a0374172869100a1002e0018009016e036c03181770fd6001400380e7017e03bc2f886ec801302dc3f580db02ee0374003800500160eec0018009031e0014341869101de217c73e400b816e001400180bd0249001e00380b70fd5001e048809d073202740ae8159018a021c04b8005077602dc06e81770d221a0c18e83151baa3b047018ef90216001c3db81f10f263b7414187512021001e7608dd503b2074c74882af1c62397c1b78295057e2c4a002c00d000e001405e80c5000603d4078835f028204f40a980ff1efa0204000800f0c3e1d3c21383a30015003e05b91f709ba044c97385330a7600dc3a787a100d900361828005017a000400380c500060dec048800f020e03a42188173022e002e0138015003d001e1ae80f30016001400382fb230244f40de81530859001e003800b86ba001405e8003006e1ea42c98f7f2279001e0018005018a1fcc003801b001a002c73d8f130c5a3c2a00dc005018a006a006c005018a003400dc7f30bf9003634888dd04461fcc00686831e39003600280bd0006006c862800c80370d740018029000a02f4001800d857a00dc005c005018a2374812800b0d22404a003c5fd0d22115c0b78f1c800b037400686910122001c06c8003000a09cc30f80b701ea0d7c8fe814b1b0a05a46e84005800e0034182837b0122000c1ae8375063203c407f811f01b22004047803d00360012003c121000d006e01b808d0b26451a003c01b016e001a00dc00d031e03c2003c00d01220c141bd8443003a00243f1800701ba006a003c00d01220c141bd84430156001c19f80f9020a043c1ef88b4803b025c006401b8d22002c441400d801a1a9c00683a701690036182816700360274001800d006e164c914863500890036182800c80371a4417d87df02ce05941a182db1012011200ac6830b19003605e8143016e0d7c08d83750686033c07180ab016600ea003c01d015a00740578a8a8007000c06e8007001a025c0494011802235ea003c003029a001c1dd400d801a001e00180bd0122005498785b1000e01cc70b863f074e00c2006c003001a01dc086400d805e00b42778033000616c405e809702d633f4010814d000e0eac06e81e500360ba40064033809e000a016c0070756000c010814d0306142c0e2804f1455001e00180bd012e1dd2002c07501823b141018eee800700140018069005a02740038033036602d431d811119ea04e401c403380ae0eec17e81510d220382003d1a505ca426c001802d02d605240888fe11a0215b42f5800702c243ac09781ab03c1001606b8005234a0b940be40058006)) (q (ReplayFast.packedGroup 3 0x17a004c0bd000600640008155000e0314004883d0115002600180bd00aa05cc00283bb000e0652000c00500160eec34180bd0006002401b853b00aa00640b987a90002001c062801f011249240b68011041a124479080cd059d002e00480bd000600dc2c98055003205cc3d4805b000e0314002803f00e2031c00f80eb004e115c37d82c7002a097c093868314c9002600380bd018a0014001800900da002c08480a7002e004c181802a8017002400380bd000a0eec06e86830d22017a004c0bd026d001e0a9809101b6018c05b8177062a1fac00380050006002408e800b00b2003406286ed00961154069400d816e) (q (ReplayFast.packedGroup 1 0x40aa80090212041c012809f00d6004c0b9801900aa022c00f8071009a01041b78023027e1bea004c001000e02f400283bb00121a0c06e86911a02) (ReplayFast.packedGroup 0 0x8005000602dc0924001800a000c06280bd000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29120 : (runProg 6 (evenMask 217) (s29120,get4 s29120 0) p29120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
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
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h40 h60 h63 h64 h76 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s29120 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,Z4857,Z1108,Z1108⟩,⟨(R u45 Z1885 45),(R Z5794 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u63 Z2789 63),Z7395,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z4330,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u93 Z1292 93),Z5471,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2187,(R Z6460 u88 88),Z2187,Z2187⟩,⟨(R u60 Z3002 60),(R Z7668 u88 88),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4520,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u76 Z1451 76),Z5567,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2382,Z6809,Z2382,Z2382⟩,⟨Z3328,(R (R Z7800 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u16 Z797 16),Z4668,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5667,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2586 49),Z7025,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1149,(R Z4879 u103 103),Z1149,Z1149⟩,⟨Z1968,(R Z5838 u107 107),Z1968,Z1968⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7542 u40 40) u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4378,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1331,(R Z5497 u107 107),Z1331,Z1331⟩,⟨Z2244,Z6536,Z2244,Z2244⟩,⟨(R u60 Z3061 60),(R (R Z7705 u40 40) u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u14 Z477 14),Z4546,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1492 93),Z5596,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6858 u40 40) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3413,(R (R (R Z7817 u40 40) u64 64) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u84 Z921 84),Z4799,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1759,Z5691,Z1759,Z1759⟩,⟨Z2628,(R (R Z7145 u40 40) u104 104),Z2628,Z2628⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4002,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1186,Z5424,Z1186,Z1186⟩,⟨Z2003,Z6088,Z2003,Z2003⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7597 u40 40) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z285,Z4415,Z285,Z285⟩,⟨Z1369,(R Z5524 u103 103),Z1369,Z1369⟩,⟨(R u45 Z2299 45),(R (R Z6616 u40 40) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7732 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4576,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u93 Z1527 93),Z5618,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),(R (R Z6924 u40 40) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3495⟩,⟨⟨(R u84 Z969 84),Z4817,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1815 u107 107),Z5720,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2731,Z7242,Z2731,Z2731⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4030,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1217,(R Z5446 u103 103),Z1217,Z1217⟩,⟨Z2157,Z6272,Z2157,Z2157⟩,⟨(R u60 Z2959 60),(R (R (R Z7635 u40 40) u88 88) u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u79 Z334 79),Z4476,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1409,Z5544,Z1409,Z1409⟩,⟨(R u45 Z2330 45),(R Z6712 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7770 u40 40) u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (R Z4627 u103 103) u107 107),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1590 93),(R Z5641 u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),Z6989,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3545⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z4838,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1853,Z5745,Z1853,Z1853⟩,⟨Z2770,(R (R (R Z7335 u40 40) u88 88) u104 104),Z2770,Z2770⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1117,Z4863,Z1117,Z1117⟩,⟨(R u109 Z1906 109),(R Z5803 u107 107),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2801 63),(R (R (R Z7504 u40 40) u88 88) u104 104),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4338 u103 103),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1307,Z5476,Z1307,Z1307⟩,⟨Z2198,(R Z6480 u88 88),Z2198,Z2198⟩,⟨(R u63 Z3016 63),(R Z7683 u88 88),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4526,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1469 29),(R Z5573 u107 107),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2393 45),(R (R Z6828 u64 64) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3337,(R (R Z7804 u40 40) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4686 u107 107),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5674 u107 107),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),(R Z7035 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1155,Z4885,Z1155,Z1155⟩,⟨(R Z1972 u104 104),Z5845,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2844,Z7547,Z2844,Z2844⟩⟩,⟨⟨(R u14 Z255 14),(R Z4390 u103 103),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1348,Z5509,Z1348,Z1348⟩,⟨(R u60 Z2250 60),Z6556,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3068 60),(R (R Z7709 u40 40) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u76 Z489 76),Z4556,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5601,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2493 49),(R (R (R Z6862 u40 40) u64 64) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3451,Z7830,Z3451,Z3451⟩⟩,⟨⟨Z927,Z4803,Z927,Z927⟩,⟨Z1763,Z5698,Z1763,Z1763⟩,⟨(R u84 Z2661 84),(R (R Z7150 u40 40) u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4007,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1196 u88 88),Z5429,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2090 45),Z6128,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u49 Z2895 49),(R (R Z7607 u40 40) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4442,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1382,Z5528,Z1382,Z1382⟩,⟨(R u109 Z2313 109),Z6632,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3198,(R (R Z7742 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z555 79),Z4595,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1533 93),Z5623,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),Z6956,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3501⟩,⟨⟨(R u84 Z1017 84),Z4821,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1821,(R (R Z5726 u103 103) u107 107),Z1821,Z1821⟩,⟨Z2746,(R (R Z7257 u40 40) u104 104),Z2746,Z2746⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4035,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1224 u20 20),Z5454,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2162,Z6392,Z2162,Z2162⟩,⟨Z2978,(R (R (R Z7644 u40 40) u88 88) u104 104),Z2978,Z2978⟩⟩,⟨⟨Z353,(R Z4491 u107 107),Z353,Z353⟩,⟨Z1413,Z5549,Z1413,Z1413⟩,⟨(R u45 Z2334 45),Z6724,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3310,(R (R Z7774 u40 40) u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4634 u103 103),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u16 Z1612 16),Z5653,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2552 113),Z6999,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3555⟩,⟨⟨(R u29 Z1044 29),Z4842,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,(R Z5763 u103 103),Z1860,Z1860⟩,⟨Z2775,(R (R Z7342 u64 64) u88 88),Z2775,Z2775⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,Z4869,Z1140,Z1140⟩,⟨(R Z1945 u40 40),(R (R Z5817 u103 103) u107 107),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2805 63),(R (R Z7514 u40 40) u104 104),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4351,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1315,(R Z5483 u103 103),Z1315,Z1315⟩,⟨Z2209,Z6500,Z2209,Z2209⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R Z7687 u64 64) u88 88),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4531 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1477 29),Z5582,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,Z6833,Z2435,Z2435⟩,⟨Z3352,(R (R Z7808 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4694,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R Z5680 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2604 113),(R Z7106 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1161,(R Z4892 u107 107),Z1161,Z1161⟩,⟨(R Z1976 u104 104),(R Z5858 u107 107),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7566 u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z263,(R Z4399 u107 107),Z263,Z263⟩,⟨Z1355,Z5514,Z1355,Z1355⟩,⟨(R u60 Z2259 60),Z6576,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7715,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z505,Z4563,Z505,Z505⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5606,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2507 113),Z6879,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3456,(R Z7842 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z954,(R Z4807 u107 107),Z954,Z954⟩,⟨Z1772,Z5710,Z1772,Z1772⟩,⟨(R u84 Z2673 84),(R Z7172 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4019 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1203,Z5436,Z1203,Z1203⟩,⟨Z2136,(R Z6188 u88 88),Z2136,Z2136⟩,⟨(R u113 Z2933 113),(R (R (R Z7611 u40 40) u64 64) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4452,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1394,(R Z5534 u103 103),Z1394,Z1394⟩,⟨(R u109 Z2318 109),Z6660,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3206,(R (R Z7746 u40 40) u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u76 Z599 76),Z4604,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1555 29),(R Z5628 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),(R (R (R Z6974 u40 40) u88 88) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3527⟩,⟨⟨(R u84 Z1024 84),Z4827,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1828,(R Z5732 u107 107),Z1828,Z1828⟩,⟨Z2752,Z7288,Z2752,Z2752⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),(R Z5458 u107 107),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2176,Z6416,Z2176,Z2176⟩,⟨Z2991,(R Z7658 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z358 16),Z4496,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u60 Z1426 60),Z5554,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6756 u40 40) u104 104),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3314 u127 127),(R Z7786 u64 64),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u79 Z767 79),(R Z4643 u103 103),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R Z1628 u64 64),(R Z5657 u107 107),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2556 113),Z7007,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3570⟩,⟨⟨(R u93 Z1077 93),Z4847,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1867 u104 104),Z5772,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2780,(R (R Z7362 u40 40) u104 104),Z2780,Z2780⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1144 u88 88),Z4874,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1950 u40 40),(R (R Z5824 u103 103) u107 107),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7534,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z194,Z4362,Z194,Z194⟩,⟨Z1323,Z5490,Z1323,Z1323⟩,⟨Z2214,Z6520,Z2214,Z2214⟩,⟨(R u60 Z3054 60),Z7695,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z459,Z4535,Z459,Z459⟩,⟨(R u93 Z1486 93),Z5591,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2482 u104 104),Z6854,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3361,(R (R Z7813 u40 40) u104 104),Z3361,Z3361⟩⟩,⟨⟨(R Z906 u20 20),Z4703,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1736,(R Z5685 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2614 113),Z7126,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3992,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1171,Z5418,Z1171,Z1171⟩,⟨(R Z1998 u40 40),Z6052,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2871,Z7581,Z2871,Z2871⟩⟩,⟨⟨Z270,Z4406,Z270,Z270⟩,⟨Z1359,Z5519,Z1359,Z1359⟩,⟨(R u76 Z2286 76),Z6596,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7728,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z4568 u107 107),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u29 Z1507 29),Z5612,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),(R Z6883 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3488⟩,⟨⟨(R Z960 u20 20),Z4813,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1789,Z5715,Z1789,Z1789⟩,⟨(R Z2705 u61 61),(R (R (R Z7230 u40 40) u88 88) u104 104),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4024,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1210,Z5441,Z1210,Z1210⟩,⟨Z2150,Z6224,Z2150,Z2150⟩,⟨(R u60 Z2949 60),(R Z7629 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z316,Z4470,Z316,Z316⟩,⟨Z1404,Z5538,Z1404,Z1404⟩,⟨(R u109 Z2323 109),Z6680,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7757,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z606 76),Z4615,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5634,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2528 49),(R Z6980 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3536⟩,⟨⟨(R u84 Z1031 84),(R Z4832 u107 107),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1838,(R Z5738 u107 107),Z1838,Z1838⟩,⟨Z2758,Z7323,Z2758,Z2758⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4320,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1278,Z5466,Z1278,Z1278⟩,⟨Z2183,Z6444,Z2183,Z2183⟩,⟨(R Z2996 u124 124),(R (R (R Z7663 u40 40) u88 88) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z365,Z4515,Z365,Z365⟩,⟨(R u84 Z1444 84),(R (R Z5560 u103 103) u107 107),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2358 109),Z6770,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3319,(R Z7796 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4659,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5663,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R (R Z7012 u40 40) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3578⟩,⟨⟨Z1098,Z4852,Z1098,Z1098⟩,⟨Z1871,Z5781,Z1871,Z1871⟩,⟨Z2784,(R (R Z7374 u40 40) u104 104),Z2784,Z2784⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3827,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1111,Z4859,Z1111,Z1111⟩,⟨(R u45 Z1886 45),(R Z5796 u107 107),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u63 Z2795 63),(R Z7397 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z4332,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u93 Z1293 93),(R Z5473 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2188,(R (R (R Z6464 u40 40) u88 88) u104 104),Z2188,Z2188⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7671 u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4522 u103 103),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5568,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 Z2383 45),(R (R Z6810 u40 40) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3331,(R (R Z7801 u40 40) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u16 (R (R Z802 u12 12) u15 15) 16),(R Z4675 u107 107),(R u16 (R (R Z802 u12 12) u15 15) 16),(R u16 (R (R Z802 u12 12) u15 15) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5668,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),Z7028,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1152,(R Z4881 u103 103),Z1152,Z1152⟩,⟨Z1969,(R Z5839 u107 107),Z1969,Z1969⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7543 u40 40) u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4379,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1333,Z5499,Z1333,Z1333⟩,⟨(R u60 Z2245 60),(R (R Z6540 u40 40) u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3062 60),(R (R Z7706 u40 40) u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u14 Z478 14),Z4547,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1493 93),Z5598,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6859 u40 40) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3417,Z7820,Z3417,Z3417⟩⟩,⟨⟨(R u84 Z922 84),Z4800,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1760,(R Z5693 u107 107),Z1760,Z1760⟩,⟨(R u60 Z2645 60),(R (R Z7147 u40 40) u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4004,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1191,(R Z5425 u107 107),Z1191,Z1191⟩,⟨Z2083,Z6092,Z2083,Z2083⟩,⟨(R (R Z2891 u88 88) u104 104),Z7601,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z286,Z4426,Z286,Z286⟩,⟨Z1370,Z5525,Z1370,Z1370⟩,⟨(R u45 Z2303 45),(R (R Z6620 u40 40) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7733 u40 40) u104 104),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4583,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u93 Z1528 93),(R Z5619 u107 107),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2516 113),Z6950,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3496⟩,⟨⟨(R u84 Z970 84),(R Z4818 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5721,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2734,Z7245,Z2734,Z2734⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4031,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1221,Z5447,Z1221,Z1221⟩,⟨Z2158,Z6360,Z2158,Z2158⟩,⟨(R u60 Z2962 60),(R Z7638 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u79 Z340 79),Z4480,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1410,(R Z5545 u107 107),Z1410,Z1410⟩,⟨(R u45 Z2331 45),Z6720,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3304,(R (R Z7771 u40 40) u104 104),Z3304,Z3304⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z4628 u103 103) u107 107),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5643,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2549 113),Z6990,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3547⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z4839,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1854,Z5748,Z1854,Z1854⟩,⟨Z2772,(R Z7336 u88 88),Z2772,Z2772⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1119,Z4864,Z1119,Z1119⟩,⟨(R Z1920 u103 103),(R Z5805 u107 107),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2802 63),(R Z7505 u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4340 u103 103),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1309,Z5479,Z1309,Z1309⟩,⟨Z2199,(R Z6484 u88 88),Z2199,Z2199⟩,⟨(R u63 Z3018 63),(R (R Z7684 u64 64) u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4527,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1470 29),(R Z5575 u107 107),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6829,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3339,(R (R Z7805 u40 40) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4687 u107 107),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5675,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),(R Z7036 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1157,Z4887,Z1157,Z1157⟩,⟨(R Z1973 u104 104),Z5848,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2847,Z7558,Z2847,Z2847⟩⟩,⟨⟨(R u14 Z256 14),(R Z4391 u103 103),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1349,Z5510,Z1349,Z1349⟩,⟨Z2253,Z6560,Z2253,Z2253⟩,⟨(R u60 Z3072 60),(R (R Z7710 u40 40) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4558 u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1500,(R Z5602 u107 107),Z1500,Z1500⟩,⟨(R u49 Z2494 49),(R Z6868 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3452,(R Z7832 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z934,Z4804,Z934,Z934⟩,⟨Z1765,Z5700,Z1765,Z1765⟩,⟨(R u84 Z2664 84),(R (R (R Z7151 u40 40) u64 64) u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3671⟩⟩,⟨⟨⟨Z87,Z4008,Z87,Z87⟩,⟨(R Z1197 u88 88),Z5433,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2095 45),Z6132,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2921 113),(R (R Z7608 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4444,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1383,Z5530,Z1383,Z1383⟩,⟨(R u109 Z2314 109),Z6640,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3199,(R (R Z7743 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u76 Z593 76),(R Z4599 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1535 93),(R Z5625 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2521 113),(R (R Z6963 u40 40) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3503⟩,⟨⟨(R u84 Z1018 84),Z4822,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1822,(R Z5727 u103 103),Z1822,Z1822⟩,⟨Z2748,(R (R Z7266 u40 40) u104 104),Z2748,Z2748⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4036,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1226 u20 20),Z5455,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2164,(R Z6404 u88 88),Z2164,Z2164⟩,⟨Z2979,(R (R (R Z7652 u40 40) u88 88) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z354,(R Z4492 u107 107),Z354,Z354⟩,⟨Z1414,(R Z5551 u103 103),Z1414,Z1414⟩,⟨(R u45 Z2335 45),Z6729,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R (R Z7775 u40 40) u64 64) u104 104),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),(R Z4635 u103 103),(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u16 Z1614 16),Z5654,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u113 Z2553 113),(R (R Z7001 u40 40) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3563⟩,⟨⟨(R u29 Z1050 29),(R Z4843 u107 107),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1864,(R Z5764 u103 103),Z1864,Z1864⟩,⟨Z2776,(R (R Z7345 u40 40) u104 104),Z2776,Z2776⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,(R Z4870 u107 107),Z1141,Z1141⟩,⟨(R Z1946 u40 40),(R Z5819 u103 103),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2807 63),Z7517,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u76 Z185 76),Z4352,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1317,(R Z5486 u103 103),Z1317,Z1317⟩,⟨Z2210,(R (R Z6504 u40 40) u104 104),Z2210,Z2210⟩,⟨(R (R Z3049 u107 107) u124 124),Z7688,(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4532 u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5587,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6837,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3355,(R (R Z7809 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4695,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,(R (R Z5681 u103 103) u107 107),Z1723,Z1723⟩,⟨(R u113 Z2605 113),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3946,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1167,Z4894,Z1167,Z1167⟩,⟨Z1989,Z5864,Z1989,Z1989⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R (R Z7570 u40 40) u88 88) u104 104),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u14 Z264 14),Z4402,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1356,(R Z5515 u107 107),Z1356,Z1356⟩,⟨Z2279,Z6580,Z2279,Z2279⟩,⟨(R (R u60 Z3077 60) u64 64),Z7716,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4564,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1504 29),(R Z5609 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2508 113),(R Z6880 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3458,Z7849,Z3458,Z3458⟩⟩,⟨⟨(R Z957 u20 20),Z4808,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1782,(R Z5711 u107 107),Z1782,Z1782⟩,⟨(R Z2675 u124 124),(R (R Z7207 u40 40) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4021,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1204,(R Z5437 u107 107),Z1204,Z1204⟩,⟨Z2140,Z6192,Z2140,Z2140⟩,⟨(R u113 Z2934 113),Z7616,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4454,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1395,Z5535,Z1395,Z1395⟩,⟨(R u109 Z2319 109),Z6664,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3207,(R (R (R Z7747 u40 40) u64 64) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u76 Z600 76),Z4607,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5630 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2525 49),(R Z6975 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3528⟩,⟨⟨(R u84 Z1025 84),Z4829,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1832,Z5733,Z1832,Z1832⟩,⟨Z2753,Z7290,Z2753,Z2753⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1260 29),Z5459,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2177,(R (R Z6420 u40 40) u104 104),Z2177,Z2177⟩,⟨(R Z2993 u124 124),(R (R (R Z7660 u40 40) u88 88) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z359,Z4506,Z359,Z359⟩,⟨(R (R Z1434 u12 12) u20 20),Z5555,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6760,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7790 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4651 u107 107),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1645,Z5658,Z1645,Z1645⟩,⟨(R u113 Z2557 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3572⟩,⟨⟨(R u93 Z1082 93),Z4849,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1868,(R Z5774 u107 107),Z1868,Z1868⟩,⟨Z2781,(R (R Z7370 u40 40) u104 104),Z2781,Z2781⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1145 u88 88),(R Z4876 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1956,(R (R Z5826 u103 103) u107 107),Z1956,Z1956⟩,⟨(R Z2835 u127 127),(R (R Z7539 u40 40) u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u1 Z195 1),Z4364,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,Z5492,Z1327,Z1327⟩,⟨Z2215,Z6524,Z2215,Z2215⟩,⟨(R u60 Z3055 60),(R (R Z7697 u40 40) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u14 Z465 14),Z4536,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1488 93),(R Z5592 u107 107),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6855 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3373,(R (R (R Z7814 u40 40) u64 64) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z907 u20 20),Z4704,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1737,(R Z5687 u107 107),Z1737,Z1737⟩,⟨(R u113 Z2615 113),(R (R Z7129 u40 40) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3994,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1172,Z5419,Z1172,Z1172⟩,⟨(R Z1999 u40 40),Z6060,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2877,Z7586,Z2877,Z2877⟩⟩,⟨⟨Z276,Z4407,Z276,Z276⟩,⟨Z1360,Z5521,Z1360,Z1360⟩,⟨(R (R Z2289 u107 107) u124 124),(R (R Z6604 u40 40) u104 104),(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7729 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z536 u12 12),Z4571,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5613,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2512 113),(R (R Z6893 u40 40) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3489⟩,⟨⟨Z962,Z4814,Z962,Z962⟩,⟨(R (R Z1812 u103 103) u107 107),(R Z5717 u103 103),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u113 Z2708 113),(R Z7235 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4026 u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1211,Z5443,Z1211,Z1211⟩,⟨Z2151,Z6228,Z2151,Z2151⟩,⟨(R u60 Z2950 60),Z7630,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z321 u15 15),Z4471,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1406,Z5540,Z1406,Z1406⟩,⟨(R u109 Z2325 109),Z6692,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7762 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z607 76),Z4616,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1580 93),Z5636,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),(R (R Z6984 u40 40) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3538⟩,⟨⟨(R u84 Z1035 84),Z4833,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1847,(R Z5739 u107 107),Z1847,Z1847⟩,⟨Z2763,(R (R Z7324 u40 40) u104 104),Z2763,Z2763⟩,Z3760⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4322,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1281 93),(R Z5467 u107 107),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2184,(R Z6448 u64 64),Z2184,Z2184⟩,⟨(R Z2998 u124 124),(R (R (R Z7664 u40 40) u88 88) u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z367 16),Z4516,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u76 Z1445 76),(R Z5561 u103 103),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2360 109),(R (R Z6771 u40 40) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3320,(R (R Z7797 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4660,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5664 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R (R Z7014 u40 40) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3581⟩,⟨⟨Z1099,(R Z4853 u107 107),Z1099,Z1099⟩,⟨(R u45 Z1873 45),(R Z5789 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2785,(R (R Z7375 u40 40) u104 104),Z2785,Z2785⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R Z4860 u103 103),Z1114,Z1114⟩,⟨Z1894,Z5797,Z1894,Z1894⟩,⟨(R u63 Z2796 63),(R (R Z7493 u40 40) u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u76 Z172 76),Z4334,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1299 93),Z5474,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2191,(R Z6468 u88 88),Z2191,Z2191⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7679 u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4523 u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5570,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u45 Z2384 45),Z6814,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3333,(R (R (R Z7802 u40 40) u64 64) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4676 u107 107),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5670,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),Z7032,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3595⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z1153,(R Z4883 u107 107),Z1153,Z1153⟩,⟨Z1970,(R Z5841 u107 107),Z1970,Z1970⟩,⟨Z2840,(R (R Z7544 u40 40) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z233 65),Z4382,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,Z5501,Z1341,Z1341⟩,⟨Z2247,Z6548,Z2247,Z2247⟩,⟨(R u60 Z3066 60),(R (R Z7707 u40 40) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z483 u12 12),Z4548,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1495 93),Z5599,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),(R (R Z6860 u40 40) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3422,Z7821,Z3422,Z3422⟩⟩,⟨⟨(R u84 Z923 84),Z4801,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1761,(R Z5694 u107 107),Z1761,Z1761⟩,⟨(R Z2651 u20 20),(R (R Z7148 u40 40) u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4005,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,Z5426,Z1193,Z1193⟩,⟨(R u45 Z2084 45),Z6096,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7604 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z289,Z4432,Z289,Z289⟩,⟨Z1375,(R Z5526 u107 107),Z1375,Z1375⟩,⟨(R u45 Z2306 45),(R (R Z6624 u40 40) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3183 u61 61),Z7739,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u76 Z546 76),Z4584,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1530 93),Z5620,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2517 113),(R (R Z6951 u40 40) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3498⟩,⟨⟨(R u84 Z971 84),Z4819,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1818,Z5723,Z1818,Z1818⟩,⟨Z2737,(R (R Z7249 u40 40) u104 104),Z2737,Z2737⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1222 u20 20),(R Z5448 u107 107),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2159,(R (R Z6372 u40 40) u104 104),Z2159,Z2159⟩,⟨Z2965,(R Z7639 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z343 79),(R Z4483 u103 103),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1411,Z5546,Z1411,Z1411⟩,⟨(R u45 Z2332 45),Z6722,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3305,(R (R Z7772 u40 40) u104 104),Z3305,Z3305⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4631 u103 103),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5645,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2550 113),(R Z6991 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3548⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z4840,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1858,Z5756,Z1858,Z1858⟩,⟨Z2773,(R Z7339 u88 88),Z2773,Z2773⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1120,Z4866,Z1120,Z1120⟩,⟨Z1924,Z5807,Z1924,Z1924⟩,⟨Z2803,(R Z7509 u88 88),Z2803,Z2803⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4347 u107 107),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1310,(R Z5481 u103 103),Z1310,Z1310⟩,⟨Z2203,(R Z6488 u88 88),Z2203,Z2203⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),(R Z7685 u88 88),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4528,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1473 29),Z5577,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6830,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3341,(R (R Z7806 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4688 u107 107),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5676,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7060 u40 40) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1158,(R Z4889 u107 107),Z1158,Z1158⟩,⟨(R Z1974 u104 104),(R Z5853 u107 107),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2853,(R Z7560 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u14 Z261 14),(R Z4392 u103 103),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1353,Z5511,Z1353,Z1353⟩,⟨(R u60 Z2254 60),Z6564,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R Z7711 u40 40) u64 64) u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4559 u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1501 29),Z5603,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2505 49),(R Z6877 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3454,(R Z7839 u64 64),Z3454,Z3454⟩⟩,⟨⟨Z936,(R Z4805 u103 103),Z936,Z936⟩,⟨Z1770,Z5708,Z1770,Z1770⟩,⟨(R u84 Z2667 84),Z7156,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3672⟩⟩,⟨⟨⟨Z88,Z4012,Z88,Z88⟩,⟨(R Z1198 u88 88),Z5434,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z6140 u40 40) u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),(R (R Z7609 u40 40) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z296,Z4450,Z296,Z296⟩,⟨Z1384,Z5532,Z1384,Z1384⟩,⟨(R u109 Z2315 109),Z6648,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3202,(R (R Z7744 u40 40) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u76 Z594 76),Z4602,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1553,(R (R Z5626 u103 103) u107 107),Z1553,Z1553⟩,⟨Z2522,(R Z6971 u88 88),Z2522,Z2522⟩,Z3505⟩,⟨⟨(R u84 Z1019 84),Z4824,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1826,(R Z5728 u103 103),Z1826,Z1826⟩,⟨Z2749,(R (R Z7267 u40 40) u104 104),Z2749,Z2749⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4041,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1227 u20 20),(R Z5456 u103 103),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2166,Z6408,Z2166,Z2166⟩,⟨Z2989,(R Z7653 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z355 16),Z4494,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u60 Z1417 60),Z5552,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6740 u40 40) u104 104),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7780,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),(R Z4636 u103 103),(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R u16 Z1620 16),(R Z5655 u103 103),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2554 113),Z7004,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3564⟩,⟨⟨(R u93 Z1070 93),Z4844,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1865 u104 104),(R Z5766 u103 103),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2778,(R (R Z7354 u40 40) u104 104),Z2778,Z2778⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1142 u88 88),Z4871,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1947 u40 40),(R Z5821 u103 103),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2817,(R (R Z7523 u40 40) u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u84 Z186 84),Z4354,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1321,(R Z5488 u107 107),Z1321,Z1321⟩,⟨Z2211,Z6508,Z2211,Z2211⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R Z7689 u40 40) u104 104),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4533,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1484 93),Z5588,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2467,(R (R Z6840 u40 40) u104 104),Z2467,Z2467⟩,⟨Z3357,(R (R Z7810 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z883,Z4696,Z883,Z883⟩,⟨Z1734,(R Z5682 u103 103),Z1734,Z1734⟩,⟨(R u113 Z2612 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3954,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1169,Z4896,Z1169,Z1169⟩,⟨Z1993,Z5988,Z1993,Z1993⟩,⟨Z2867,(R (R Z7577 u64 64) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u14 Z265 14),Z4403,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1357,Z5516,Z1357,Z1357⟩,⟨(R u76 Z2281 76),Z6588,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7720,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z512,(R Z4566 u107 107),Z512,Z512⟩,⟨(R u29 Z1505 29),Z5610,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),Z6881,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3470,(R Z7851 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R Z958 u20 20),Z4809,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1783,Z5712,Z1783,Z1783⟩,⟨Z2681,(R Z7227 u88 88),Z2681,Z2681⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4022,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1205,Z5438,Z1205,Z1205⟩,⟨Z2145,Z6196,Z2145,Z2145⟩,⟨(R u113 Z2939 113),(R Z7626 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z300,Z4462,Z300,Z300⟩,⟨Z1396,(R Z5536 u107 107),Z1396,Z1396⟩,⟨(R u109 Z2320 109),Z6668,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3208,Z7752,Z3208,Z3208⟩⟩,⟨⟨(R u76 Z601 76),Z4608,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1564 29),(R Z5632 u107 107),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),(R Z6977 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3531⟩,⟨⟨(R u84 Z1029 84),(R Z4830 u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1833,Z5734,Z1833,Z1833⟩,⟨Z2754,(R Z7292 u64 64),Z2754,Z2754⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4314,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1266 29),Z5460,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2178,Z6428,Z2178,Z2178⟩,⟨(R Z2994 u124 124),(R (R (R Z7661 u40 40) u88 88) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z361 16),Z4507,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u84 Z1441 84),Z5557,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2356 109),Z6761,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3316 u124 124),Z7792,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R Z4652 u107 107),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5659,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R (R Z7010 u40 40) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3574⟩,⟨⟨Z1095,Z4850,Z1095,Z1095⟩,⟨(R Z1869 u104 104),(R Z5775 u107 107),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2782,(R (R Z7372 u40 40) u104 104),Z2782,Z2782⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1147 u88 88),(R (R Z4877 u103 103) u107 107),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1957,(R Z5828 u103 103),Z1957,Z1957⟩,⟨(R Z2836 u103 103),(R (R Z7540 u40 40) u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z218 u13 13),Z4374,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1329,(R Z5494 u107 107),Z1329,Z1329⟩,⟨Z2242,Z6528,Z2242,Z2242⟩,⟨(R u60 Z3056 60),Z7699,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u14 Z466 14),Z4538,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1489 93),Z5593,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2484 u80 80),(R (R Z6856 u40 40) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3382,(R (R Z7815 u40 40) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z908,Z4714,Z908,Z908⟩,⟨Z1749,Z5688,Z1749,Z1749⟩,⟨(R u113 Z2616 113),Z7135,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3997,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1173,Z5420,Z1173,Z1173⟩,⟨(R Z2001 u40 40),Z6064,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2887 u104 104),(R (R Z7589 u40 40) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z277,Z4408,Z277,Z277⟩,⟨Z1362,Z5522,Z1362,Z1362⟩,⟨(R u45 Z2297 45),(R (R Z6608 u40 40) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3158,Z7730,Z3158,Z3158⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4572,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u29 Z1509 29),Z5615,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2513 113),(R Z6905 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3491⟩,⟨⟨(R u84 Z967 84),Z4815,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1813 u103 103) u107 107),Z5718,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u113 Z2713 113),Z7238,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4027 u107 107),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1215,Z5444,Z1215,Z1215⟩,⟨Z2154,Z6256,Z2154,Z2154⟩,⟨Z2956,(R Z7631 u64 64),Z2956,Z2956⟩⟩,⟨⟨(R u79 Z328 79),Z4472,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1407,Z5542,Z1407,Z1407⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6696,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7768 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4623 u103 103),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1581 93),(R Z5638 u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),Z6986,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3540⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z4834,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1848,(R Z5741 u107 107),Z1848,Z1848⟩,⟨Z2764,(R Z7331 u64 64),Z2764,Z2764⟩,Z3762⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4324,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1286 93),Z5468,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2185,(R Z6452 u88 88),Z2185,Z2185⟩,⟨Z2999,(R (R (R Z7665 u40 40) u88 88) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z370 16),Z4518,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R Z5564 u103 103),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 Z2361 109),(R (R Z6798 u40 40) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3325,(R (R Z7798 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4666,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5665,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),Z7017,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3586⟩,⟨⟨Z1105,Z4854,Z1105,Z1105⟩,⟨(R u45 Z1879 45),(R (R Z5790 u103 103) u107 107),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2786,(R Z7387 u64 64),Z2786,Z2786⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1116,Z4861,Z1116,Z1116⟩,⟨(R u109 Z1905 109),(R Z5802 u107 107),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2797,(R Z7503 u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z4336,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1304,(R Z5475 u107 107),Z1304,Z1304⟩,⟨Z2197,(R Z6472 u88 88),Z2197,Z2197⟩,⟨(R u60 Z3009 60),(R (R Z7681 u64 64) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4524 u103 103),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1468 29),(R Z5572 u107 107),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z6821 u40 40) u88 88) u104 104),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3335,(R (R Z7803 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4679 u107 107),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5672 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),Z7034,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1154,Z4884,Z1154,Z1154⟩,⟨(R Z1971 u104 104),Z5843,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2841,(R (R (R Z7545 u40 40) u64 64) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z247,Z4384,Z247,Z247⟩,⟨Z1342,Z5504,Z1342,Z1342⟩,⟨(R u60 Z2248 60),Z6552,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3067 60),(R (R Z7708 u40 40) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u76 Z488 76),Z4555,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1497 93),(R Z5600 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2492 49),(R (R Z6861 u40 40) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3427,Z7828,Z3427,Z3427⟩⟩,⟨⟨Z926,Z4802,Z926,Z926⟩,⟨Z1762,(R Z5696 u107 107),Z1762,Z1762⟩,⟨Z2660,(R (R Z7149 u40 40) u104 104),Z2660,Z2660⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4006,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1195 u88 88),Z5427,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2089 45),Z6120,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2893,(R (R Z7605 u40 40) u104 104),Z2893,Z2893⟩⟩,⟨⟨Z292,Z4436,Z292,Z292⟩,⟨Z1380,Z5527,Z1380,Z1380⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R (R Z6628 u40 40) u64 64) u104 104),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3195,(R (R Z7741 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z550 79),(R Z4591 u103 103),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1531 93),Z5621,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),Z6952,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3500⟩,⟨⟨Z988,(R Z4820 u107 107),Z988,Z988⟩,⟨Z1820,(R Z5725 u103 103),Z1820,Z1820⟩,⟨Z2743,Z7255,Z2743,Z2743⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4034,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1223 u20 20),Z5449,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2160,Z6388,Z2160,Z2160⟩,⟨Z2966,(R Z7641 u88 88),Z2966,Z2966⟩⟩,⟨⟨(R Z349 u103 103),(R Z4490 u107 107),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1412,Z5547,Z1412,Z1412⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6723 u40 40) u104 104),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3306,(R (R Z7773 u40 40) u104 104),Z3306,Z3306⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4632 u103 103),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1606,Z5648,Z1606,Z1606⟩,⟨(R u113 Z2551 113),(R (R Z6993 u40 40) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3550⟩,⟨⟨Z1042,(R Z4841 u103 103),Z1042,Z1042⟩,⟨Z1859,(R (R Z5762 u103 103) u107 107),Z1859,Z1859⟩,⟨Z2774,(R Z7341 u88 88),Z2774,Z2774⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,(R Z4868 u103 103),Z1127,Z1127⟩,⟨Z1943,Z5809,Z1943,Z1943⟩,⟨(R u63 Z2804 63),(R (R Z7511 u64 64) u88 88),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u76 Z182 76),Z4350,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1311,(R (R Z5482 u103 103) u107 107),Z1311,Z1311⟩,⟨Z2204,Z6496,Z2204,Z2204⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7686 u64 64) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4530 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1474 29),Z5579,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z6831 u40 40) u104 104),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3351,(R (R (R Z7807 u40 40) u64 64) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4693,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5678,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7087 u40 40) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1160,(R Z4890 u107 107),Z1160,Z1160⟩,⟨Z1975,(R Z5855 u107 107),Z1975,Z1975⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7563 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u14 Z262 14),Z4395,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1354,(R Z5513 u103 103),Z1354,Z1354⟩,⟨(R u60 Z2256 60),(R (R Z6572 u40 40) u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7712,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4560 u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1502 29),Z5604,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),Z6878,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3455,Z7840,Z3455,Z3455⟩⟩,⟨⟨Z953,Z4806,Z953,Z953⟩,⟨Z1771,(R Z5709 u103 103),Z1771,Z1771⟩,⟨(R u84 Z2670 84),(R Z7169 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4016,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1199 u88 88),(R Z5435 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2133 u107 107),Z6180,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R u113 Z2928 113),(R (R Z7610 u40 40) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4451,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1385,Z5533,Z1385,Z1385⟩,⟨(R u109 Z2316 109),Z6656,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3205,(R (R Z7745 u40 40) u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u76 Z595 76),Z4603,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1554 29),(R Z5627 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),(R Z6973 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3506⟩,⟨⟨(R u84 Z1023 84),Z4826,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1827,(R Z5730 u103 103),Z1827,Z1827⟩,⟨Z2750,(R (R Z7270 u40 40) u104 104),Z2750,Z2750⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,Z5457,Z1254,Z1254⟩,⟨Z2175,Z6412,Z2175,Z2175⟩,⟨Z2990,(R Z7655 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z356,Z4495,Z356,Z356⟩,⟨(R u60 Z1420 60),(R Z5553 u107 107),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2337 45),Z6753,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7785,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4642 u103 103),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u16 Z1623 16),Z5656,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2555 113),Z7006,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3566⟩,⟨⟨(R u93 Z1076 93),Z4845,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1866 u104 104),Z5770,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2779,Z7360,Z2779,Z2779⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1143 u88 88),Z4872,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1948 u40 40),(R (R Z5823 u103 103) u107 107),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2820,(R (R Z7531 u40 40) u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4356,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1322,Z5489,Z1322,Z1322⟩,⟨Z2212,Z6512,Z2212,Z2212⟩,⟨(R (R Z3051 u107 107) u127 127),Z7691,(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨(R Z455 u77 77),Z4534,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1485 93),(R Z5590 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2473,(R (R Z6848 u40 40) u104 104),Z2473,Z2473⟩,⟨Z3359,(R (R (R Z7811 u40 40) u64 64) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z905 u20 20),Z4702,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1735,(R Z5683 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2613 113),(R (R Z7120 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3990,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1170,Z4899,Z1170,Z1170⟩,⟨Z1996,(R (R Z6000 u40 40) u104 104),Z1996,Z1996⟩,⟨Z2868,(R (R Z7580 u40 40) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u14 Z267 14),Z4404,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1358,Z5517,Z1358,Z1358⟩,⟨(R u76 Z2283 76),Z6592,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7721,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z532,(R Z4567 u107 107),Z532,Z532⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5611 u107 107),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2510 113),(R Z6882 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3472,(R Z7852 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R Z959 u20 20),Z4811,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1788,Z5713,Z1788,Z1788⟩,⟨(R u49 Z2682 49),(R Z7229 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4023,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1209,Z5439,Z1209,Z1209⟩,⟨Z2146,(R (R Z6204 u40 40) u104 104),Z2146,Z2146⟩,⟨Z2946,Z7628,Z2946,Z2946⟩⟩,⟨⟨Z310,Z4464,Z310,Z310⟩,⟨Z1401,Z5537,Z1401,Z1401⟩,⟨(R u109 Z2322 109),Z6676,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3209,Z7755,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z605 76),Z4614,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5633,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2527 49),(R Z6979 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3533⟩,⟨⟨(R u84 Z1030 84),Z4831,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1834,Z5736,Z1834,Z1834⟩,⟨Z2757,(R (R Z7312 u40 40) u104 104),Z2757,Z2757⟩,Z3758⟩⟩,⟨⟨⟨Z141,Z4318,Z141,Z141⟩,⟨(R u29 Z1267 29),(R Z5465 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2182,Z6440,Z2182,Z2182⟩,⟨(R Z2995 u124 124),(R (R (R Z7662 u40 40) u88 88) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z364 16),Z4508,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u76 Z1442 76),(R Z5559 u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2357 109),Z6766,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3318,Z7794,Z3318,Z3318⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4656,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R Z1655 u80 80),Z5661,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2575,(R (R Z7011 u40 40) u104 104),Z2575,Z2575⟩,Z3575⟩,⟨⟨Z1096,(R Z4851 u103 103),Z1096,Z1096⟩,⟨(R Z1870 u104 104),(R Z5777 u107 107),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2783,(R (R Z7373 u40 40) u104 104),Z2783,Z2783⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,(R Z4878 u103 103),Z1148,Z1148⟩,⟨Z1967,(R Z5830 u103 103),Z1967,Z1967⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7541 u40 40) u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4375,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,(R Z5495 u107 107),Z1330,Z1330⟩,⟨Z2243,(R Z6532 u64 64),Z2243,Z2243⟩,⟨(R u60 Z3060 60),Z7703,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u14 Z476 14),Z4539,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1490 93),Z5594,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6857 u40 40) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3385,(R (R (R Z7816 u40 40) u64 64) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u84 Z920 84),Z4716,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1756,Z5689,Z1756,Z1756⟩,⟨(R u113 Z2617 113),Z7143,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3998,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1174,Z5421,Z1174,Z1174⟩,⟨(R Z2002 u40 40),(R (R Z6072 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7595,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z283,Z4414,Z283,Z283⟩,⟨Z1368,Z5523,Z1368,Z1368⟩,⟨(R u45 Z2298 45),(R (R Z6612 u40 40) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7731 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z541 76),Z4575,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5617 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2514 113),Z6915,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3493⟩,⟨⟨(R u84 Z968 84),Z4816,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1814 u103 103),(R Z5719 u107 107),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2714 113),Z7239,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4028 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1216,Z5445,Z1216,Z1216⟩,⟨Z2156,(R (R Z6264 u40 40) u104 104),Z2156,Z2156⟩,⟨(R u60 Z2958 60),(R Z7632 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u79 Z331 79),Z4475,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1408,(R Z5543 u103 103),Z1408,Z1408⟩,⟨Z2329,Z6704,Z2329,Z2329⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7769 u40 40) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z4626 u103 103) u107 107),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5639 u107 107),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2531 49),Z6987,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3542⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4836,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1852,Z5743,Z1852,Z1852⟩,⟨Z2769,(R Z7334 u88 88),Z2769,Z2769⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4326,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1287 93),Z5469,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2186,(R Z6456 u88 88),Z2186,Z2186⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z380,Z4519,Z380,Z380⟩,⟨(R u84 Z1450 84),(R Z5566 u107 107),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2363 109),Z6802,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3327,(R (R Z7799 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4667,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1659,(R Z5666 u107 107),Z1659,Z1659⟩,⟨(R u49 Z2579 49),Z7020,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3589⟩,⟨⟨Z1107,Z4855,Z1107,Z1107⟩,⟨(R u45 Z1880 45),(R Z5791 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2787,(R Z7394 u64 64),Z2787,Z2787⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29120 ok29120)
