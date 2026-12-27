import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s33268 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375401) (lf 9076770969544670511172) (lf 57349)) (node (lf 97318390243469) (lf 1135017065582231619) (lf 97318390243469) (lf 97318390243469)) (node (lf 12101532535098123517960) (lf 7527136368864564609070) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16443580645) (lf 138003206504536) (lf 16443580645) (lf 16443580645))) (node (node (lf 73733) (lf 3162467) (lf 73733) (lf 73733)) (node (lf 1080969475564880044) (lf 864786790262095902) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12322920488879339945998) (lf 8265096208204882935862) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129722466349) (lf 936856483759947784) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013723795) (lf 109964249595934) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 783720896249823272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 9298239994716249522262) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175177905) (lf 8781623034677966864398) (lf 16175177905) (lf 16175177905))) (node (node (lf 88255274414891845003001860) (lf 819750800632234030) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028272) (lf 1008923970718318632) (lf 175926223028272) (lf 175926223028272)) (node (lf 1810645) (lf 1130531059885998102) (lf 1810645) (lf 1810645)) (node (lf 2072827) (lf 8560081975002093977638) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335443) (lf 3440955) (lf 9076843038133824847960) (lf 1335443)) (node (lf 34637904994319) (lf 123158389325902) (lf 34637904994319) (lf 34637904994319)) (node (lf 128106595131529) (lf 1080959575597367342) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 1130537662727225452) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624254603) (lf 3244399) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 1008905279020367902) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 8855355995265201438784) (lf 16309215443) (lf 16309215443)) (node (lf 139104127590573) (lf 936831195260567564) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838659603) (lf 131954482479134) (lf 5838659603) (lf 5838659603)) (node (lf 11584834534455200006170) (lf 95662746484776) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510288983) (lf 138002669043720) (lf 6510288983) (lf 6510288983)) (node (lf 2007157) (lf 828759098526138390) (lf 2007157) (lf 2007157))) (node (node (lf 88859811120685952352403462) (lf 1135014320159031342) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 8264952087519248678956) (lf 1630403) (lf 1630403)) (node (lf 15034212566) (lf 1130500274633703462) (lf 15034212566) (lf 15034212566)) (node (lf 210014640521278) (lf 1044936280431722544) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 11074084997) (lf 11074084997)) (node (lf 131403384971431) (lf 1135030262339436640) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772246155) (lf 7822320306140008218676) (lf 15772246155) (lf 15772246155)) (node (lf 7584161893) (lf 8559928836122088685576) (lf 7584161893) (lf 7584161893))) (node (node (lf 13758472325) (lf 3219847) (lf 13758472325) (lf 13758472325)) (node (lf 6936804533563976614036) (lf 963875879145439262) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307530437) (lf 1135017065582280776) (lf 119311307530437) (lf 119311307530437)) (node (lf 7449927759) (lf 1062963870664851468) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972877333) (lf 112163272884264) (lf 5972877333) (lf 5972877333)) (node (lf 8389107765) (lf 963870381587218472) (lf 8389107765) (lf 8389107765)) (node (lf 123159866687688) (lf 138002669076492) (lf 123159866687688) (lf 123159866687688)) (node (lf 134705544077493) (lf 8560262110191096102934) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 57727649128485) (lf 954870335600754742) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747289221) (lf 9298059827641410191404) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 1130522265537675312) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 9003074054247129382960) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617434119) (lf 3408215) (lf 2617434119) (lf 2617434119)) (node (lf 35737416605737) (lf 131948911853598) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306155323589) (lf 7896071254737473241142) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960523) (lf 936839991085285384) (lf 7449960523) (lf 7449960523))) (node (node (lf 11678113930) (lf 10939072542) (lf 11678113930) (lf 11678113930)) (node (lf 135802102669491) (lf 1135019264605519902) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254343) (lf 9298167931624653324364) (lf 65426915254343) (lf 65426915254343)) (node (lf 1657386792662171696) (lf 828759097989267470) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10551960982613777399822) (lf 864785697394393132) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 532543) (lf 1080973869248479272) (lf 532543) (lf 532543)) (node (lf 2056403) (lf 1130537656418992142) (lf 2056403) (lf 2056403)) (node (lf 135805995245751) (lf 1044936279626416164) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8633859947400709554314) (lf 1008913531800387648) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 963880284776317062) (lf 8855446056262632734764) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925283) (lf 138002669535300) (lf 1925283) (lf 1925283)) (node (lf 3522841) (lf 1044953873154637912) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 1062963874557165638) (lf 1106053)) (node (lf 103915460010125) (lf 954875276826345507) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514274869385) (lf 8855301942174068244526) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 138005085552756) (lf 15906676933) (lf 15906676933))) (node (node (lf 4899282953) (lf 3309923) (lf 4899282953) (lf 4899282953)) (node (lf 131954281685164) (lf 954858784151683102) (lf 131954281685164) (lf 131954281685164)) (node (lf 132506252353737) (lf 8855446061760190873654) (lf 132506252353737) (lf 132506252353737)) (node (lf 110016382146554406048989228) (lf 7969885227341442498568) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5704425491) (lf 10939383838) (lf 5704425491) (lf 5704425491)) (node (lf 105565532897460) (lf 918828887084204072) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116066455) (lf 138005084799003) (lf 135804116066455) (lf 135804116066455)) (node (lf 132506789224625) (lf 936831195797438484) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 125905692565637) (lf 918841538044854318) (lf 125905692565637) (lf 125905692565637)) (node (lf 1581247) (lf 1135030259721961512) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 1130494776941264932) (lf 1826911) (lf 1826911)) (node (lf 1711436585663037532) (lf 972878685722574886) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 872488965) (lf 3408193) (lf 9076897092324469669996) (lf 872488965)) (node (lf 91276186993368266130636814) (lf 138549404860494) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107668906121) (lf 8265105211006091182126) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 1130538762775740532) (lf 16040927463) (lf 16040927463))) (node (node (lf 909820592747806859) (lf 3375473) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11363716799950764670996) (lf 900819985864507422) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1744981) (lf 1080969471202017344) (lf 1744981) (lf 1744981)) (node (lf 9298240007368016167084) (lf 828759097855049740) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5838921751) (lf 94568939094056) (lf 5838921751) (lf 5838921751)) (node (lf 2056381) (lf 1135002771930857512) (lf 2056381) (lf 2056381)) (node (lf 6510288981) (lf 1130533257969762312) (lf 6510288981) (lf 6510288981)) (node (lf 68727329415253) (lf 114361558548502) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 819750800901554310) (lf 954862087988478004) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 55531042086981) (lf 8264961094718503436332) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348696) (lf 138002669289510) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980517057) (lf 1107986675215024176) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 13221601413) (lf 13221601413)) (node (lf 131404458745999) (lf 1135039060579942512) (lf 131404458745999) (lf 131404458745999)) (node (lf 42336231399437) (lf 8265060178308352278580) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584161833) (lf 9002677715489687502856) (lf 7584161833) (lf 7584161833))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 918844280247222302) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307415701) (lf 9298167929425630068808) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192058031) (lf 936830095883141134) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 153937533648916) (lf 123151745089571) (lf 153937533648916) (lf 153937533648916)) (node (lf 1581245) (lf 918839882200645672) (lf 1581245) (lf 1581245)) (node (lf 761931) (lf 1130534357749841932) (lf 761931) (lf 761931)) (node (lf 1103514964915290292) (lf 6494001601647080685604) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10920940888539839889416) (lf 1080963977066709046) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 8412670170696942895236) (lf 8855355984270085161004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 1130537658700693552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3416479) (lf 114362364133444) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446957) (lf 819749693805658142) (lf 62126769446957) (lf 62126769446957)) (node (lf 121509793800333) (lf 8855337975369133785142) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 7231916385199915925512) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288457225) (lf 95660598911006) (lf 3288457225) (lf 3288457225)) (node (lf 101717107859607) (lf 131948912164894) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427317907527) (lf 1135023662652096590) (lf 65427317907527) (lf 65427317907527)) (node (lf 16175194349) (lf 8781442890692871716878) (lf 16175194349) (lf 16175194349))) (node (node (lf 319523) (lf 94563235029036) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 1008918473160097832) (lf 4228243487) (lf 4228243487)) (node (lf 6510321749) (lf 1130500273425743892) (lf 6510321749) (lf 6510321749)) (node (lf 135805928128694) (lf 936857585150640164) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 26941055082509) (lf 1135012667535679552) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 810743595673223214) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 1130533261996294212) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 1099005864776204392) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3277107) (lf 9076861042636729712710) (lf 1597573)) (node (lf 8707655931444491223180) (lf 1008918473160097859) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906183) (lf 8265042160611307880494) (lf 128107668906183) (lf 128107668906183)) (node (lf 15369543845) (lf 1130534362850115672) (lf 15369543845) (lf 15369543845))) (node (node (lf 109960357789828) (lf 3228009) (lf 109960357789828) (lf 109960357789828)) (node (lf 12282405043) (lf 1135002771930857502) (lf 12282405043) (lf 12282405043)) (node (lf 131956429430984) (lf 7822320312737077985344) (lf 131956429430984) (lf 131956429430984)) (node (lf 139104127639725) (lf 1062963870396416008) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136283283) (lf 116561319460894) (lf 117110136283283) (lf 117110136283283)) (node (lf 12886417588) (lf 1008900880973791272) (lf 12886417588) (lf 12886417588)) (node (lf 9076770979996205891734) (lf 1130485978969063432) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913395) (lf 7969786154746709934100) (lf 7986913395) (lf 7986913395))) (node (node (lf 1026919682161262724) (lf 954870335063883822) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953526449) (lf 783720898397323308) (lf 12953526449) (lf 12953526449)) (node (lf 6510338079) (lf 1130512369127571492) (lf 6510338079) (lf 6510338079)) (node (lf 14020088509751603462204) (lf 936857585284857894) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 1409392645) (lf 1409392645)) (node (lf 131403519221931) (lf 1008922877850550356) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560262138234951729288) (lf 9298167915131978907694) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 5534662808028219293704) (lf 16577847527) (lf 16577847527))) (node (node (lf 3020005381) (lf 3506545) (lf 3020005381) (lf 3020005381)) (node (lf 134702322573477) (lf 963870381587218462) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972254741) (lf 9298122889031309770816) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298240007367613317292) (lf 114361558466572) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118209782145159) (lf 98966985670696) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 98961281417256) (lf 1466539) (lf 1466539)) (node (lf 794713) (lf 1130481581190922252) (lf 794713) (lf 794713)) (node (lf 7852433461) (lf 7305793441184017317910) (lf 7852433461) (lf 7852433461))) (node (node (lf 8486322024707295297670) (lf 1008913530995081268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 7822284272944942678060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321433) (lf 1130534359494672422) (lf 15101321433) (lf 15101321433)) (node (lf 16913400000) (lf 1044949474571255856) (lf 16913400000) (lf 16913400000)))) (node (node (node (lf 1105927) (lf 3359055) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651726) (lf 100059182333982) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12249124504285601153092) (lf 1135006070466002996) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132506789388489) (lf 6125057697579801018376) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5301723143) (lf 3359103) (lf 5301723143) (lf 5301723143)) (node (lf 65424633159703) (lf 1008916274136809502) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 1080976068271784012) (lf 134704470204565) (lf 134704470204565)) (node (lf 131957436268718) (lf 936831195394785294) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1220749) (lf 131954482479144) (lf 1220749) (lf 1220749)) (node (lf 16980091061) (lf 1008911876090232872) (lf 16980091061) (lf 16980091061)) (node (lf 1827037) (lf 1130494775464869902) (lf 1827037) (lf 1827037)) (node (lf 974963) (lf 828759099465662500) (lf 974963) (lf 974963))) (node (node (lf 3154485291) (lf 918839882200670272) (lf 3154485291) (lf 3154485291)) (node (lf 98531217785703672605851654) (lf 1008900880974069804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876163) (lf 16846028984) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 1044943977549987910) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 7583703081) (lf 94563234840606) (lf 7583703081) (lf 7583703081)) (node (lf 8707800064226900869260) (lf 8265060179407863906358) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 8560081958509419560968) (lf 1941613) (lf 1941613))) (node (node (lf 149536802717708) (lf 98960543219742) (lf 149536802717708) (lf 149536802717708)) (node (lf 135801968418983) (lf 1080980466318344222) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 1080987063388209230) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074417) (lf 1044936278150021134) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1368227) (lf 1008900880973791267) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 117653516173352) (lf 12953575599) (lf 12953575599)) (node (lf 8389369941) (lf 138002669142036) (lf 8389369941) (lf 8389369941)) (node (lf 7986913385) (lf 1071971071530221604) (lf 7986913385) (lf 7986913385))) (node (node (lf 59926403915789) (lf 954873077803057219) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745223) (lf 9297969756748374245422) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 138002669551686) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 936857587298123844) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 1108004269548552280) (lf 1597575)) (node (lf 1433647) (lf 116553870327875) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 8855355985369596788782) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 1130534363923857512) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 3244397) (lf 1006739467) (lf 1006739467)) (node (lf 16308953267) (lf 918833285130780702) (lf 16308953267) (lf 16308953267)) (node (lf 7718215763) (lf 9298059838636526469184) (lf 7718215763) (lf 7718215763)) (node (lf 139104396091597) (lf 9076861008551869251592) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117110136283269) (lf 123151745310750) (lf 117110136283269) (lf 117110136283269)) (node (lf 516147) (lf 819750793317302312) (lf 516147) (lf 516147)) (node (lf 53332287348821) (lf 138001058430984) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880275) (lf 9076861015148939018260) (lf 16577880275) (lf 16577880275))) (node (node (lf 88858040197222780681601030) (lf 1080959579020197934) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 581699) (lf 7379508371979579588652) (lf 581699) (lf 581699)) (node (lf 778319) (lf 1130533259848810532) (lf 778319) (lf 778319)) (node (lf 16980484285) (lf 8560262118987189125158) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 4630683653) (lf 4630683653)) (node (lf 105015240155279) (lf 1135024766928781398) (lf 105015240155279) (lf 105015240155279)) (node (lf 5302231115) (lf 864790089736650804) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 828740405888663560) (lf 16577781927) (lf 16577781927))) (node (node (lf 11610988683) (lf 3424633) (lf 11610988683) (lf 11610988683)) (node (lf 101716973625493) (lf 900825483422728222) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762089264516544363790356) (lf 954873077803106376) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584211023) (lf 8560172032700990390284) (lf 7584211023) (lf 7584211023))) (node (node (lf 963870385950048390) (lf 109955994943523) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575925) (lf 1135006070465789992) (lf 4362575925) (lf 4362575925)) (node (lf 123709622509769) (lf 1130494775330652172) (lf 123709622509769) (lf 123709622509769)) (node (lf 134706483601589) (lf 8560181045397803286550) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 26940786663433) (lf 918834384642424867) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907840344261) (lf 9298023798844391161900) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101272273) (lf 138001058758704) (lf 15101272273) (lf 15101272273)) (node (lf 3162371) (lf 8560262124484747264048) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 4764803079) (lf 4764803079)) (node (lf 3288719405) (lf 5234819102) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323595) (lf 9298167918430513791028) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108541542600) (lf 7969732104954111623176) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 43433863667727) (lf 3473791) (lf 43433863667727) (lf 43433863667727)) (node (lf 11437512780695877238806) (lf 954875276826345502) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9002984002601856041108) (lf 8265105227498765598796) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946281) (lf 936838891976294414) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 120958896734348) (lf 878297596391964716) (lf 120958896734348) (lf 120958896734348)) (node (lf 1564735) (lf 109956397858856) (lf 1564735) (lf 1564735)) (node (lf 1827027) (lf 138002669092878) (lf 1827027) (lf 1827027)) (node (lf 974903) (lf 9002803831672416895012) (lf 974903) (lf 974903))) (node (node (lf 15772000427) (lf 105558351306816) (lf 15772000427) (lf 15772000427)) (node (lf 118210990497927) (lf 8265096202707324796972) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 138004682702958) (lf 1892547) (lf 1892547)) (node (lf 3277079) (lf 129756332228716) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 13356032135) (lf 13356032135)) (node (lf 132503030849709) (lf 1080958476085461022) (lf 132503030849709) (lf 132503030849709)) (node (lf 61028197556295) (lf 963870381587415094) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792478765) (lf 1044936277747367944) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1543675923) (lf 105564055535646) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 1135024762163740702) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 8855446078252865290324) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175177961) (lf 8560181040999756775438) (lf 16175177961) (lf 16175177961))) (node (node (lf 29140078370853) (lf 1135001675037114412) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702576) (lf 963886874261880872) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16980386013) (lf 1130534358286712852) (lf 16980386013) (lf 16980386013)) (node (lf 206716105818216) (lf 9076861023945032040484) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 90673421238059478307602444) (lf 1008916274136809539) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166948361) (lf 8264961095818015064110) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564549) (lf 1130533262130511942) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 972891881875374148) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3457321) (lf 9076861041537218084932) (lf 90119)) (node (lf 130304007577765) (lf 1135017070347386952) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614661) (lf 864786791201767470) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 138004280246376) (lf 15638241477) (lf 15638241477))) (node (node (lf 335881) (lf 3195235) (lf 335881) (lf 335881)) (node (lf 131953275027628) (lf 900815587817930782) (lf 131953275027628) (lf 131953275027628)) (node (lf 123709085556937) (lf 8265105215404137693238) (lf 123709085556937) (lf 123709085556937)) (node (lf 68726792429645) (lf 7969876220142187741192) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14161207443) (lf 112161125400606) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 810742494416699432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 137998641618964) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507057660081) (lf 9076861011850404134926) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88255274414894044026257412) (lf 864786796906020910) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223011888) (lf 1080981565829988392) (lf 175926223011888) (lf 175926223011888)) (node (lf 16980353229) (lf 1130533258909286422) (lf 16980353229) (lf 16980353229)) (node (lf 2056435) (lf 9076590809066900946982) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597587) (lf 3506491) (lf 9076861052532334362712) (lf 1597587)) (node (lf 61026184060943) (lf 131952334995534) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668971721) (lf 1135002771931119662) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798663) (lf 1108015258624950299) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (node (lf 11363464594523139899412) (lf 1080962874132037662) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14430134419) (lf 9298077853035035983936) (lf 14430134419) (lf 14430134419)) (node (lf 130307497500845) (lf 6493992581253686394892) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080563207) (lf 138549404860446) (lf 2080563207) (lf 2080563207)) (node (lf 1564861) (lf 963865983540641832) (lf 1564861) (lf 1564861)) (node (lf 5973401673) (lf 972852292208517128) (lf 5973401673) (lf 5973401673)) (node (lf 8389566579) (lf 936845489583030294) (lf 8389566579) (lf 8389566579))) (node (node (lf 100617059360903) (lf 864790088998453300) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 7527091331768779194412) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 138001058676774) (lf 1843297) (lf 1843297)) (node (lf 210014103650366) (lf 1062950678941237296) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971407) (lf 1135030259721961539) (lf 131403384971407) (lf 131403384971407)) (node (lf 1053954476615417994) (lf 8265042163909842763828) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047258185) (lf 6493920521460625080328) (lf 7047258185) (lf 7047258185))) (node (node (lf 112711552835717) (lf 3375485) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759972) (lf 1008911876090232862) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 8265096218100487585864) (lf 134704470319301) (lf 134704470319301)) (node (lf 7449731119) (lf 8560262104693537964044) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972877321) (lf 5234819107) (lf 5972877321) (lf 5972877321)) (node (lf 8389107757) (lf 1008906378532012072) (lf 8389107757) (lf 8389107757)) (node (lf 123159866671304) (lf 972854491231772684) (lf 123159866671304) (lf 123159866671304)) (node (lf 1135041812513980628) (lf 9076770944255903072278) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 57727112224777) (lf 963870381587218467) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 918828887218683948) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876645) (lf 1130531061630828592) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 9076861030542101807152) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 4764917767) (lf 4764917767)) (node (lf 3288703017) (lf 138546786926622) (lf 3288703017) (lf 3288703017)) (node (lf 114912724033677) (lf 8855301946572114755638) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 7969741112153366380552) (lf 16040960235) (lf 16040960235))) (node (node (lf 11678113926) (lf 13086556190) (lf 11678113926) (lf 11678113926)) (node (lf 105015777091751) (lf 116553870327838) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 9298239989218691383372) (lf 48934106488855) (lf 48934106488855)) (node (lf 1657386792662138928) (lf 936845489046159374) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1843393) (lf 864785690951942188) (lf 1843393) (lf 1843393)) (node (lf 4228309039) (lf 1135017065582231592) (lf 4228309039) (lf 4228309039)) (node (lf 2056395) (lf 1130538755930636302) (lf 2056395) (lf 2056395)) (node (lf 135805189939383) (lf 1062950678135930916) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1417261) (lf 1080969474624847936) (lf 1417261) (lf 1417261)) (node (lf 1035937878814244998) (lf 9298167914032467279916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990851) (lf 972885277557686299) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 1071975470918910040) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 1107999870830952518) (lf 1138821)) (node (lf 130303739076749) (lf 954875284275494988) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013063) (lf 7527172397661583638574) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676901) (lf 138005219770486) (lf 15906676901) (lf 15906676901))) (node (node (lf 9195012228) (lf 3342691) (lf 9195012228) (lf 9195012228)) (node (lf 1466419) (lf 963865983540641822) (lf 1466419) (lf 1466419)) (node (lf 123159329734856) (lf 9298167919530025418806) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507057873101) (lf 8560181037701221892104) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5704687637) (lf 5235040286) (lf 5704687637) (lf 5704687637)) (node (lf 105565532897460) (lf 94563234840616) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798002144061571270) (lf 1130480481410842632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16174948529) (lf 936838892378947604) (lf 16174948529) (lf 16174948529))) (node (node (lf 810742502000967812) (lf 95668451000366) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953559225) (lf 1135039055815114792) (lf 12953559225) (lf 12953559225)) (node (lf 6510338135) (lf 1130500274499485732) (lf 6510338135) (lf 6510338135)) (node (lf 1711436585663037500) (lf 1044936279760633894) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1409359877) (lf 1409359877)) (node (lf 91277957943850287122169870) (lf 138546787237955) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262142083443769540) (lf 8855401021365870575662) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 828739306377019400) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3408241) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 918834384642424862) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135158341) (lf 1135012667535769664) (lf 64327135158341) (lf 64327135158341)) (node (lf 8855504637150434525356) (lf 936845488911941644) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 47832447049751) (lf 107213926793256) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 864790088797028392) (lf 1564851) (lf 1564851)) (node (lf 729173) (lf 1130534357481406472) (lf 729173) (lf 729173)) (node (lf 8389566565) (lf 972878684648833046) (lf 8389566565) (lf 8389566565))) (node (node (lf 1035927981531652258) (lf 963869287243235380) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 46734412128261) (lf 7379562415175108132908) (lf 46734412128261) (lf 46734412128261)) (node (lf 193520556818524) (lf 1130522264866586662) (lf 193520556818524) (lf 193520556818524)) (node (lf 16980385985) (lf 936857585955946544) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 11074183301) (lf 11074183301)) (node (lf 7010555477762724118670) (lf 94560953106462) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59929625468997) (lf 963869282075787316) (lf 59929625468997) (lf 59929625468997)) (node (lf 7047028777) (lf 6493929528659879837704) (lf 7047028777) (lf 7047028777))) (node (node (lf 2080497675) (lf 3473789) (lf 2080497675) (lf 2080497675)) (node (lf 9002857885867424645268) (lf 109956397858846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771093) (lf 954875276826361932) (lf 134704738771093) (lf 134704738771093)) (node (lf 131957436268774) (lf 6124994650483552600078) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 153937533648904) (lf 123156241842216) (lf 153937533648904) (lf 153937533648904)) (node (lf 16980123837) (lf 105558351282216) (lf 16980123837) (lf 16980123837)) (node (lf 778323) (lf 1130537656284774412) (lf 778323) (lf 778323)) (node (lf 9298262528114529304756) (lf 828753601907441700) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10920940892388331929608) (lf 1080971125167358006) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8412670172895966150788) (lf 9298077842039919706156) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 1130538758212337712) (lf 1892581) (lf 1892581)) (node (lf 3449251) (lf 972885284000301124) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 11208302727) (lf 11208302727)) (node (lf 7583703085) (lf 864785690750451742) (lf 7583703085) (lf 7583703085)) (node (lf 130305886822541) (lf 9298059833138968330294) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 7305703361494888349704) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288440841) (lf 95668450738206) (lf 3288440841) (lf 3288440841)) (node (lf 135802102669479) (lf 138546787237918) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 1008923970718318670) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107217) (lf 9076590795872761413646) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 352291) (lf 107213927071788) (lf 352291) (lf 352291)) (node (lf 516143) (lf 1080976068271767592) (lf 516143) (lf 516143)) (node (lf 6510321741) (lf 138001058529300) (lf 6510321741) (lf 6510321741)) (node (lf 1112522164304265398) (lf 972891879727890468) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 59926672416805) (lf 918844288233209928) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933166964805) (lf 7896017207143898185774) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315726437) (lf 1130534361507938372) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 1108013064030961768) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3375413) (lf 1044953874765250648) (lf 1138823)) (node (lf 8707709976289488486540) (lf 1080976068271767619) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119310502125705) (lf 8855337970971087274030) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892455) (lf 1130537661385048152) (lf 1892455) (lf 1892455))) (node (node (lf 13422895238) (lf 3309929) (lf 13422895238) (lf 13422895238)) (node (lf 12148170899) (lf 819754091852234782) (lf 12148170899) (lf 12148170899)) (node (lf 1080987069898653896) (lf 7896107289032050409536) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 130307900154029) (lf 1071971069651173384) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12147925125) (lf 117653515821086) (lf 12147925125) (lf 12147925125)) (node (lf 516157) (lf 1080958476085461032) (lf 516157) (lf 516157)) (node (lf 9076798002144061472918) (lf 1130493675550572552) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577896691) (lf 114361558532116) (lf 16577896691) (lf 16577896691))) (node (node (lf 8412526040113556504708) (lf 963865983540641827) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581241) (lf 7895990184446622285868) (lf 1581241) (lf 1581241)) (node (lf 6376054863) (lf 138002669273124) (lf 6376054863) (lf 6376054863)) (node (lf 16980549869) (lf 7969885243834116915238) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 105015240155303) (lf 1135023665269669972) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560262142083443769480) (lf 8264961099116549947444) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 6051171642093026263048) (lf 16040911047) (lf 16040911047))) (node (node (lf 5167489029) (lf 3252619) (lf 5167489029) (lf 5167489029)) (node (lf 134702322573461) (lf 1008906378532012062) (lf 134702322573461) (lf 134702322573461)) (node (lf 51132995510293) (lf 8855446067257749012544) (lf 51132995510293) (lf 51132995510293)) (node (lf 1957999) (lf 1062950676525318156) (lf 1957999) (lf 1957999))) (node (node (lf 100065692762246) (lf 107214463729704) (lf 100065692762246) (lf 100065692762246)) (node (lf 2056371) (lf 963869282075574312) (lf 2056371) (lf 2056371)) (node (lf 729161) (lf 1130484879725854732) (lf 729161) (lf 729161)) (node (lf 68727329169461) (lf 7969876227838769135638) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 26940786663461) (lf 1135006073083625524) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681115941660810297348) (lf 7896071249239915102252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321425) (lf 1130537658029604902) (lf 15101321425) (lf 15101321425)) (node (lf 16913268928) (lf 1062963873080770608) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 1006706695) (lf 3408207) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715618958) (lf 105557411561502) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249124496039062568972) (lf 8265096207105371308084) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1080992019110461640) (lf 6493992579054663139336) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3154370575) (lf 3383707) (lf 3154370575) (lf 3154370575)) (node (lf 11437260579116744491030) (lf 1080973869248479262) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002018649834406084) (lf 1135019264605536332) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 131957436235950) (lf 6125057700878335901710) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1548437) (lf 138549404860456) (lf 1548437) (lf 1548437)) (node (lf 1548461) (lf 1080969471201902632) (lf 1548461) (lf 1548461)) (node (lf 1810643) (lf 1130500273023090702) (lf 1810643) (lf 1810643)) (node (lf 7986896983) (lf 936845490522554404) (lf 7986896983) (lf 7986896983))) (node (node (lf 3020251147) (lf 918841539252813888) (lf 3020251147) (lf 3020251147)) (node (lf 98531217821732469624815622) (lf 1080958476085739564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 138003206307928) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 1107994372333289542) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (node (lf 7583834161) (lf 954857684640038942) (lf 7583834161) (lf 7583834161)) (node (lf 8707854109071898132620) (lf 8855355989767643299894) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930667) (lf 9002803816279254106120) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 149536802717704) (lf 107214463729694) (lf 149536802717704) (lf 149536802717704)) (node (lf 135801968418967) (lf 1135023662652096542) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 1135030259721961550) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175194321) (lf 1071957875914293262) (lf 16175194321) (lf 16175194321))) (node (node (lf 1400995) (lf 1008913530458210348) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 123151745400872) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 1130522263658627092) (lf 8389369933) (lf 8389369933)) (node (lf 7986913369) (lf 1098992669294493732) (lf 7986913369) (lf 7986913369))) (node (node (lf 90671650296583557193433100) (lf 954873085252239432) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166964745) (lf 819750794927980590) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 972886377069330459) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 7969885260326791331908) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 1062977069367787624) (lf 1204363)) (node (lf 34637904994343) (lf 117653516173347) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912455598217) (lf 954858784151945262) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 1130537662458789992) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033287691) (lf 3309933) (lf 5033287691) (lf 5033287691)) (node (lf 16308920467) (lf 98961281417246) (lf 16308920467) (lf 16308920467)) (node (lf 14430150867) (lf 918839882334961728) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091565) (lf 828740406157099020) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 954862087049461892) (lf 123158389325854) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516139) (lf 864786790262095912) (lf 516139) (lf 516139)) (node (lf 5973401685) (lf 1130511267736879112) (lf 5973401685) (lf 5973401685)) (node (lf 16577880243) (lf 828752501456273430) (lf 16577880243) (lf 16577880243))) (node (node (lf 88859811120685952419553314) (lf 1080971124630487086) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 614467) (lf 7527082324569524437036) (lf 614467) (lf 614467)) (node (lf 6375989279) (lf 1130534359360454692) (lf 6375989279) (lf 6375989279)) (node (lf 9335178535360133824700) (lf 9076861025044543668262) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 4630814725) (lf 4630814725)) (node (lf 131404458762415) (lf 1080987066810892384) (lf 131404458762415) (lf 131404458762415)) (node (lf 99740291179273090748661770) (lf 7896071253637961613364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 7305550239107557474312) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758472331) (lf 3449251) (lf 13758472331) (lf 13758472331)) (node (lf 134702591025317) (lf 918839882200645662) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 963880277192065096) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584210991) (lf 936857583540027404) (lf 7584210991) (lf 7584210991))) (node (node (lf 117659959222406) (lf 109964249595944) (lf 117659959222406) (lf 117659959222406)) (node (lf 4362575917) (lf 900819985864507432) (lf 4362575917) (lf 4362575917)) (node (lf 123709622493385) (lf 1130500272888872972) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104664461525) (lf 972891878788366358) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 57727649128487) (lf 918834390481076278) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713432342661) (lf 900814488709169196) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101272273) (lf 1130511270421233712) (lf 15101272273) (lf 15101272273)) (node (lf 3187075) (lf 8707836077074692112432) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543626759) (lf 3424597) (lf 1543626759) (lf 1543626759)) (node (lf 3288719401) (lf 116553870016542) (lf 3288719401) (lf 3288719401)) (node (lf 130305886871749) (lf 9298239976024551850036) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957033582792) (lf 8560027915313891016712) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 95667109314694) (lf 3506559) (lf 95667109314694) (lf 95667109314694)) (node (lf 11437512784544503480342) (lf 963882476215304222) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002017000365523092) (lf 8855401037858544992332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856946225) (lf 6494001589552452780046) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10551816850382935736334) (lf 810742501865848876) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 954873077803057192) (lf 4362592311) (lf 4362592311)) (node (lf 1827019) (lf 1130531059349127182) (lf 1827019) (lf 1827019)) (node (lf 7986667575) (lf 891813892295540772) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745452171) (lf 107215269249088) (lf 11745452171) (lf 11745452171)) (node (lf 127007083520135) (lf 8265105209906579554348) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892515) (lf 138005085356148) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 130855843856494) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 132504104607919) (lf 1135001672419213342) (lf 132504104607919) (lf 132504104607919)) (node (lf 61028197523471) (lf 1008906378532208694) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722662989) (lf 1098979473275912200) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10134659219) (lf 105557613084702) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1080987063388209182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 9298167936022699835476) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057856721) (lf 972891878251495438) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 29140078338053) (lf 1135001672419401772) (lf 29140078338053) (lf 29140078338053)) (node (lf 1441187619047702576) (lf 1008922871206674472) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843421) (lf 1130537656821645332) (lf 1843421) (lf 1843421)) (node (lf 206716105818200) (lf 828759099599880230) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 97318390292621) (lf 1008916280780783688) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259970569) (lf 8855256906177794457646) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 1130534361642156102) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 1044949475913433156) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548871) (lf 3375405) (lf 972891882009591878) (lf 548871)) (node (lf 103915728511117) (lf 112155421147203) (lf 103915728511117) (lf 103915728511117)) (node (lf 119310502125765) (lf 7896071250339426730030) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241445) (lf 138004548681836) (lf 15638241445) (lf 15638241445))) (node (node (lf 598025) (lf 3228003) (lf 598025) (lf 598025)) (node (lf 1080969475564880044) (lf 918829986595848222) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132505178579145) (lf 8855401025763917086774) (lf 132505178579145) (lf 132505178579145)) (node (lf 68726792429613) (lf 8560172030501967134728) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 945853788350218387) (lf 112155286855710) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653868811560468630) (lf 864785690750451752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 137999849668635) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175145169) (lf 6493929535256949604372) (lf 16175145169) (lf 16175145169))) (node (node (lf 99517413499013) (lf 900827139535339566) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575609) (lf 1135024762163740712) (lf 12953575609) (lf 12953575609)) (node (lf 1810637) (lf 1130534358420930582) (lf 1810637) (lf 1810637)) (node (lf 2056427) (lf 891813892429758502) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 9076861061328427384936) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 131948912164931) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013001) (lf 8265096203806836424750) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798631) (lf 1130537662861443182) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624270987) (lf 3309935) (lf 13624270987) (lf 13624270987)) (node (lf 11363716799950764785700) (lf 1135006070465789982) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 16309182611) (lf 954868679756595264) (lf 16309182611) (lf 16309182611)) (node (lf 139104127393965) (lf 828752500785184780) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3691241495) (lf 138546787147806) (lf 3691241495) (lf 3691241495)) (node (lf 1548467) (lf 1008901980485435432) (lf 1548467) (lf 1548467)) (node (lf 729175) (lf 1130522262853320712) (lf 729175) (lf 729175)) (node (lf 7852679253) (lf 7969786155846221561878) (lf 7852679253) (lf 7852679253))) (node (node (lf 127005875364007) (lf 900818886352863267) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 819749695416352812) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348696) (lf 1130511269750145062) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1720439936224313406) (lf 1071957878195994672) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 10000375941) (lf 10000375941)) (node (lf 105015105872015) (lf 1135030264486920288) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679437) (lf 8855337974269622157364) (lf 1679437) (lf 1679437)) (node (lf 7047258153) (lf 828743704423596040) (lf 7047258153) (lf 7047258153))) (node (node (lf 13758734477) (lf 3391869) (lf 13758734477) (lf 13758734477)) (node (lf 9002857885867424759956) (lf 1080969471201902622) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 8855392028460266979400) (lf 117112149942421) (lf 117112149942421)) (node (lf 110620845065368920025317422) (lf 9076861010750892507148) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5972860937) (lf 10939383848) (lf 5972860937) (lf 5972860937)) (node (lf 12953559221) (lf 1080963973643681832) (lf 12953559221) (lf 12953559221)) (node (lf 778333) (lf 1130531059214909452) (lf 778333) (lf 778333)) (node (lf 1135041812513980596) (lf 9076843001849941131286) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 57727649128457) (lf 1008906383028650038) (lf 57727649128457) (lf 57727649128457)) (node (lf 7822338331541218279556) (lf 7822338316140471222316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 827459) (lf 1130533260654116912) (lf 827459) (lf 827459)) (node (lf 3326211) (lf 9003083061446384140336) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 4765048839) (lf 4765048839)) (node (lf 62125695672361) (lf 783720896249823262) (lf 62125695672361) (lf 62125695672361)) (node (lf 130306155323533) (lf 900819986267308086) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 8560036922513145774088) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739465) (lf 94568939094046) (lf 1006739465) (lf 1006739465)) (node (lf 105015777091735) (lf 117653516173342) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426915254295) (lf 963886874261880910) (lf 65426915254295) (lf 65426915254295)) (node (lf 1657386792527921200) (lf 7969786151448175050766) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1835200) (lf 900827139401121836) (lf 1835200) (lf 1835200)) (node (lf 4228309023) (lf 112155421147176) (lf 4228309023) (lf 4228309023)) (node (lf 1126021967398977738) (lf 1130485979774369812) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 135805928259798) (lf 1098979475154960420) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 59926672416811) (lf 1080969471201927232) (lf 59926672416811) (lf 59926672416811)) (node (lf 8486466154191170060422) (lf 7084360467899201519662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 1130522266879852612) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 1098997068683182168) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 8560262136579375169606) (lf 1204357)) (node (lf 6936768500368374268044) (lf 963882476215304259) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035271) (lf 900815588220796974) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 1130531064315183192) (lf 16443547845) (lf 16443547845))) (node (node (lf 109960357789828) (lf 3178857) (lf 109960357789828) (lf 109960357789828)) (node (lf 3691421747) (lf 1008901980485435422) (lf 3691421747) (lf 3691421747)) (node (lf 131955422757064) (lf 7527172407557188288576) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057873069) (lf 972891877848842248) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12147925139) (lf 13086867486) (lf 12147925139) (lf 12147925139)) (node (lf 12416630964) (lf 954857684640038952) (lf 12416630964) (lf 12416630964)) (node (lf 8191327264458147414166) (lf 1130481580922486792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8892402629997261095088) (lf 828759098391920660) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1026919682631049378) (lf 95662746656814) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1581245) (lf 6715398563727063498796) (lf 1581245) (lf 1581245)) (node (lf 6510338127) (lf 138001058660388) (lf 6510338127) (lf 6510338127)) (node (lf 1711436585662906428) (lf 1098979475289178150) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 2483101701) (lf 2483101701)) (node (lf 97318524510375) (lf 138551552344142) (lf 97318524510375) (lf 97318524510375)) (node (lf 7969930299079227113608) (lf 9298122879135705120814) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 936825697433911304) (lf 15638257863) (lf 15638257863))) (node (node (lf 3020005387) (lf 3457393) (lf 3020005387) (lf 3020005387)) (node (lf 134702591025331) (lf 100060793061406) (lf 134702591025331) (lf 134702591025331)) (node (lf 46734814781461) (lf 7896161332227578953792) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298240007368015970476) (lf 7969786150348663422988) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 84023517546408279781031942) (lf 95668450738216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564843) (lf 900818886352863272) (lf 1564843) (lf 1564843)) (node (lf 6510288969) (lf 1130537656016338952) (lf 6510288969) (lf 6510288969)) (node (lf 8389566549) (lf 1044936278686892054) (lf 8389566549) (lf 8389566549))) (node (node (lf 1035923583015338118) (lf 1008905283517022260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115943860034904130) (lf 7527136367765052981292) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 193520556818520) (lf 1130531060959739942) (lf 193520556818520) (lf 193520556818520)) (node (lf 16175079617) (lf 7969885249331675054128) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715651750) (lf 95660598951966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132458639373) (lf 1008905279020580916) (lf 51132458639373) (lf 51132458639373)) (node (lf 108807456308923179341512744) (lf 828744803935240200) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5301723147) (lf 3506557) (lf 5301723147) (lf 5301723147)) (node (lf 1499191) (lf 954873077803057182) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 963882476215320652) (lf 134705007206597) (lf 134705007206597)) (node (lf 1080995317913796782) (lf 6493929531958414721038) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 153937533632520) (lf 123158389325864) (lf 153937533632520) (lf 153937533632520)) (node (lf 12685058221) (lf 954868679756480552) (lf 12685058221) (lf 12685058221)) (node (lf 778267) (lf 1130538755796418572) (lf 778267) (lf 778267)) (node (lf 1135041811574325428) (lf 936839992964333604) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10920940892388331913224) (lf 1135007169977540662) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1630279) (lf 954857684640317484) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 138001864130628) (lf 1925349) (lf 1925349)) (node (lf 3482023) (lf 114362498351174) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 13355786375) (lf 13355786375)) (node (lf 4362477609) (lf 900814488306286622) (lf 4362477609) (lf 4362477609)) (node (lf 8707854109071898132676) (lf 918834384776822838) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 936845488643506184) (lf 15772246187) (lf 15772246187))) (node (node (lf 1225005487863463944) (lf 107214061027358) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 135802102669463) (lf 963886874261880862) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 1080981565829988430) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175194345) (lf 114361558482958) (lf 16175194345) (lf 16175194345))) (node (node (lf 417827) (lf 954857689941966892) (lf 417827) (lf 417827)) (node (lf 516127) (lf 1135019264605519912) (lf 516127) (lf 516127)) (node (lf 8389402717) (lf 1130511268542185492) (lf 8389402717) (lf 8389402717)) (node (lf 135805122822326) (lf 1044949473765949476) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 59926672416781) (lf 109956397858883) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259987013) (lf 8264952088618760306734) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 1130537660042870852) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 1108015263054217324) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 1062968273274765400) (lf 1204359)) (node (lf 8707709974640019669132) (lf 1080976073842098252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 9298059828740921819182) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 1130538760896692312) (lf 7449944167) (lf 7449944167))) (node (node (lf 13422895236) (lf 3342697) (lf 13422895236) (lf 13422895236)) (node (lf 16308936883) (lf 864790088797028382) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 8265042170506912530496) (lf 1728595) (lf 1728595)) (node (lf 132507057823949) (lf 1098992667415445512) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14295408773) (lf 117653516083230) (lf 14295408773) (lf 14295408773)) (node (lf 499755) (lf 1135001672419213352) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 1130494775062216712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662547) (lf 972878684514615316) (lf 16443662547) (lf 16443662547))) (node (node (lf 1368103) (lf 1008901984982138926) (lf 1368103) (lf 1368103)) (node (lf 1581233) (lf 8264925065921484406828) (lf 1581233) (lf 1581233)) (node (lf 778327) (lf 1130522264732368932) (lf 778327) (lf 778327)) (node (lf 16980549853) (lf 1044949473900167206) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 4630618117) (lf 4630618117)) (node (lf 97318524477583) (lf 1135023667417153620) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262142083443753096) (lf 7379562419573154644020) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 6124958618387998687240) (lf 16040911015) (lf 16040911015))) (node (node (lf 5167751181) (lf 3375481) (lf 5167751181) (lf 5167751181)) (node (lf 103916265447573) (lf 1080963973643681822) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 918844280381472840) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211051) (lf 7305793435686459179020) (lf 7584211051) (lf 7584211051))) (node (node (lf 117657878806662) (lf 107214597963816) (lf 117657878806662) (lf 117657878806662)) (node (lf 2056363) (lf 1008905279020367912) (lf 2056363) (lf 2056363)) (node (lf 123709622509781) (lf 1130485979237498892) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664576213) (lf 9076680872263355498518) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 22542605918217) (lf 1135006070465912884) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 8265006130714777223212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843423) (lf 1130538757541249062) (lf 1843423) (lf 1843423)) (node (lf 138554573062336) (lf 1071971072335527984) (lf 138554573062336) (lf 138554573062336)))) (node (node (node (lf 1543577607) (lf 3457359) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959233624260750) (lf 109955994943518) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124504285601153036) (lf 8265105214304626065460) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 131957033582820) (lf 828752500516749320) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 5301854223) (lf 3408255) (lf 5301854223) (lf 5301854223)) (node (lf 11437512784544503578662) (lf 1135017065582231582) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8117540287063797563540) (lf 8855392030659290234956) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 131407344877742) (lf 6493992582353198022670) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1810581) (lf 138551552344104) (lf 1810581) (lf 1810581)) (node (lf 16980091053) (lf 1135012667535654952) (lf 16980091053) (lf 16980091053)) (node (lf 1810635) (lf 1130511268139532302) (lf 1810635) (lf 1810635)) (node (lf 974951) (lf 7969786163542802956324) (lf 974951) (lf 974951))) (node (node (lf 11745468587) (lf 105558351282211) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821735768159698950) (lf 1135001672419491884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925351) (lf 138004280049768) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 118761215950936) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (node (lf 91882494649641645491191848) (lf 963864884028997662) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8707854107422429315212) (lf 9298077847537477845046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722712141) (lf 114361558433800) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 149536802701320) (lf 100066497314846) (lf 149536802701320) (lf 149536802701320)) (node (lf 105015642742935) (lf 1008923970718318622) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653084887) (lf 8265105231896812109908) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175194289) (lf 1098979473678565390) (lf 16175194289) (lf 16175194289))) (node (node (lf 1466531) (lf 1080958479508570156) (lf 1466531) (lf 1466531)) (node (lf 105565935550638) (lf 131948912164904) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101305045) (lf 1130531059751780372) (lf 15101305045) (lf 15101305045)) (node (lf 7986815065) (lf 1107999868549251108) (lf 7986815065) (lf 7986815065))) (node (node (lf 90673421184014633310388236) (lf 963880277192015939) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259986953) (lf 7822239238048180518958) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 1130522267014070342) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 8560181070686570725444) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 1071984268622545000) (lf 1335435)) (node (lf 26941189316623) (lf 117653516173379) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906181) (lf 963865983540903982) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986864231) (lf 1130538761970434152) (lf 7986864231) (lf 7986864231))) (node (node (lf 9597722763) (lf 3162479) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 954862082686615582) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309199059) (lf 7822338327135587500096) (lf 16309199059) (lf 16309199059)) (node (lf 132507057627309) (lf 936826797213990924) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237015) (lf 131952334995486) (lf 1237015) (lf 1237015)) (node (lf 516123) (lf 900815587817930792) (lf 516123) (lf 516123)) (node (lf 5973401685) (lf 891787497707888648) (lf 5973401685) (lf 5973401685)) (node (lf 16309182643) (lf 936838892513165334) (lf 16309182643) (lf 16309182643))) (node (node (lf 88859811084653856798556166) (lf 1135002774548742190) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 810742496161595436) (lf 680003) (lf 680003)) (node (lf 778271) (lf 1130537657895387172) (lf 778271) (lf 778271)) (node (lf 210014640652382) (lf 114361558761520) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 9463472261) (lf 9463472261)) (node (lf 131403519221903) (lf 1080987063388209219) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772262603) (lf 8855301945472603127860) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 936826796945555464) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835723) (lf 3539321) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025301) (lf 105558351282206) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974708232082422267924) (lf 1008916274136858696) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856700463) (lf 972891878117277708) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 963870385950048390) (lf 112155286634531) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389140541) (lf 100060793061416) (lf 8389140541) (lf 8389140541)) (node (lf 1008925627905638600) (lf 138001058463756) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139104664461493) (lf 1044949472826425366) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 57727112241161) (lf 100066497511478) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 7822320301741961707564) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843417) (lf 1130512369932877872) (lf 1843417) (lf 1843417)) (node (lf 3195139) (lf 8781623053369664536624) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3490133) (lf 2617368583) (lf 2617368583)) (node (lf 4362477615) (lf 117653515862046) (lf 4362477615) (lf 4362477615)) (node (lf 112713566560397) (lf 7379562420672666271798) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957033566408) (lf 6494001586253917896712) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 9597698182) (lf 3539327) (lf 9597698182) (lf 9597698182)) (node (lf 101717107957927) (lf 1008918473160097822) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834291348) (lf 9298122895628379537484) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856913457) (lf 828753600431046670) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10551960965571011592206) (lf 878300894926897196) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592303) (lf 963880277192015912) (lf 4362592303) (lf 4362592303)) (node (lf 2056415) (lf 1130533258372415502) (lf 2056415) (lf 2056415)) (node (lf 7986896983) (lf 114361558663204) (lf 7986896983) (lf 7986896983))) (node (node (lf 15772016811) (lf 954868679756505152) (lf 15772016811) (lf 15772016811)) (node (lf 127008023044231) (lf 8855401020266358947884) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990891) (lf 138005219573878) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 134154378739828) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 132504104607917) (lf 810743593928343582) (lf 132504104607917) (lf 132504104607917)) (node (lf 12322920488879339946054) (lf 1080963973643878454) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68727060930637) (lf 1107986672530669576) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013707411) (lf 107215269134366) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 1135030259721961502) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 8855446079352376918102) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057856689) (lf 1071971070053826574) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 55528894341157) (lf 1135014320024813612) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926223028284) (lf 1080980466318344232) (lf 175926223028284) (lf 175926223028284)) (node (lf 14832804045) (lf 138001058545686) (lf 14832804045) (lf 14832804045)) (node (lf 206716105719896) (lf 936845490656772134) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 95119232770189) (lf 1080973869248479299) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745161) (lf 9297978763947629002798) (lf 57730333745161) (lf 57730333745161)) (node (lf 6778560549) (lf 1130537660177088582) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 1062963874422947908) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 1044949476047650886) (lf 77978150488493595035746308)) (node (lf 130304007577741) (lf 112163272900684) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147973) (lf 8265006131814288850990) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 138004682899566) (lf 16443613413) (lf 16443613413))) (node (node (lf 4899282953) (lf 3260771) (lf 4899282953) (lf 4899282953)) (node (lf 131954281685166) (lf 95662746484766) (lf 131954281685166) (lf 131954281685166)) (node (lf 132506252353741) (lf 9298122883533751631926) (lf 132506252353741) (lf 132506252353741)) (node (lf 68726792233005) (lf 936857583271591944) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220629) (lf 112163272884254) (lf 1220629) (lf 1220629)) (node (lf 106115288719541) (lf 900814488306286632) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068439) (lf 16845832219) (lf 135804653068439) (lf 135804653068439)) (node (lf 16175145137) (lf 828744804740546580) (lf 16175145137) (lf 16175145137))) (node (node (lf 125906229502117) (lf 918829992434565166) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575601) (lf 1080987063388209192) (lf 12953575601) (lf 12953575601)) (node (lf 2072797) (lf 1130537656955863062) (lf 2072797) (lf 2072797)) (node (lf 2072701) (lf 114361558679590) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3375425) (lf 9076870070726705397868) (lf 1089541)) (node (lf 61026049777679) (lf 131954482479182) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 9298113871936450363438) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 1130538762373087342) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624500363) (lf 3342703) (lf 13624500363) (lf 13624500363)) (node (lf 11363716799950764785684) (lf 864791188308672542) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8929188018558074372242) (lf 963875879145553984) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007368016167116) (lf 936838891842076684) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5838725143) (lf 138551552344094) (lf 5838725143) (lf 5838725143)) (node (lf 1548459) (lf 1080959575597105192) (lf 1548459) (lf 1548459)) (node (lf 6510288981) (lf 1130531058946473992) (lf 6510288981) (lf 6510288981)) (node (lf 7852679221) (lf 891813891356016662) (lf 7852679221) (lf 7852679221))) (node (node (lf 127005338427527) (lf 98961281417251) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613893) (lf 7896026213243641315372) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 1130512369261789222) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980517089) (lf 1098979475960266800) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 1135039055815114819) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551710789) (lf 9298059832039456702516) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584161865) (lf 936830095480487944) (lf 7584161865) (lf 7584161865))) (node (node (lf 918828891447050372) (lf 3416479) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002839869819446395028) (lf 1135012667535654942) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771141) (lf 9298113886230101524552) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192090799) (lf 828743704826249230) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 153933104447496) (lf 116561319460904) (lf 153933104447496) (lf 153933104447496)) (node (lf 12953559213) (lf 900825483422728232) (lf 12953559213) (lf 12953559213)) (node (lf 761939) (lf 1130533258238197772) (lf 761939) (lf 761939)) (node (lf 1135041812513849524) (lf 9076861016248450646038) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10920940892388331929636) (lf 1008913531129298998) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8412634141899923931268) (lf 8265060173910305767468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827427) (lf 1130534360165761072) (lf 827427) (lf 827427)) (node (lf 3350935) (lf 9076870037741356564528) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 9597689991) (lf 9597689991)) (node (lf 4362477613) (lf 810742494416699422) (lf 4362477613) (lf 4362477613)) (node (lf 130306960629957) (lf 8265042165009354391606) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 828759097586614280) (lf 15906726059) (lf 15906726059))) (node (node (lf 3288457229) (lf 107213926793246) (lf 3288457229) (lf 3288457229)) (node (lf 135802505339063) (lf 123151745400862) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426781003847) (lf 1080980466318344270) (lf 65426781003847) (lf 65426781003847)) (node (lf 132507192107241) (lf 8560081961807954444302) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 303139) (lf 918841537910636588) (lf 303139) (lf 303139)) (node (lf 516151) (lf 954875276826345512) (lf 516151) (lf 516151)) (node (lf 1810525) (lf 1130494775867523092) (lf 1810525) (lf 1810525)) (node (lf 135805928259766) (lf 936856485638996004) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 24741897609229) (lf 1135012670153392192) (lf 24741897609229) (lf 24741897609229)) (node (lf 1035945575395639430) (lf 7379508373079091216430) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8929278100447367282850) (lf 1130531062973005892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 1108004267937939544) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3195187) (lf 9076843028238220197958) (lf 1335429)) (node (lf 8707709976289488486564) (lf 1008918477656555596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614601) (lf 7822320302841473335342) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 1130533263338471512) (lf 16443547813) (lf 16443547813))) (node (node (lf 109960357789828) (lf 3211625) (lf 109960357789828) (lf 109960357789828)) (node (lf 92487031301390908245950482) (lf 1080959575597105182) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131956429430988) (lf 900825483825446976) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104127639757) (lf 1044949471886901256) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14295408787) (lf 116553870237726) (lf 14295408787) (lf 14295408787)) (node (lf 12886417590) (lf 963864884028997672) (lf 12886417590) (lf 12886417590)) (node (lf 9076798002144061571222) (lf 1130484879457419272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1990771) (lf 936845489448812564) (lf 1990771) (lf 1990771))) (node (node (lf 1026915284114751620) (lf 107214061289518) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953526449) (lf 7084333445201925619756) (lf 12953526449) (lf 12953526449)) (node (lf 794719) (lf 1130511269615927332) (lf 794719) (lf 794719)) (node (lf 1711436585126035516) (lf 1107986674543935526) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 4630585349) (lf 4630585349)) (node (lf 97318524510351) (lf 1008922871206674499) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560226109437932765320) (lf 8855446057362144362542) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 7969624018563054534664) (lf 15638257831) (lf 15638257831))) (node (node (lf 5167489035) (lf 3482023) (lf 5167489035) (lf 5167489035)) (node (lf 99517816152213) (lf 954863182198259742) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327403610181) (lf 8855401031261475225664) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298226494919463764140) (lf 8707655913298387664908) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782145171) (lf 107214061027368) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056383) (lf 918833285130780712) (lf 2056383) (lf 2056383)) (node (lf 6510288969) (lf 1130538755527983112) (lf 6510288969) (lf 6510288969)) (node (lf 8389566517) (lf 1107986673470193686) (lf 8389566517) (lf 8389566517))) (node (node (lf 1035927981061849222) (lf 1008905279020490804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926090784102505085681668) (lf 864785691690139692) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 193520556802136) (lf 1130533259983028262) (lf 193520556802136) (lf 193520556802136)) (node (lf 16913400032) (lf 972891880533196848) (lf 16913400032) (lf 16913400032)))) (node (node (node (lf 13221798021) (lf 3490125) (lf 13221798021) (lf 13221798021)) (node (lf 8781442908838841073806) (lf 98959536488478) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551661581) (lf 1080962874132250676) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404873) (lf 936831194992132104) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2080497671) (lf 3539325) (lf 2080497671) (lf 2080497671)) (node (lf 65424633258007) (lf 963880277192015902) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510330671253) (lf 1008918473160114252) (lf 121510330671253) (lf 121510330671253)) (node (lf 1080995317913796782) (lf 828744804337893390) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 253979) (lf 131948912074792) (lf 253979) (lf 253979)) (node (lf 1548469) (lf 963875879145439272) (lf 1548469) (lf 1548469)) (node (lf 12765570287955020955674) (lf 1130493675953225742) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2023543) (lf 7969741127546529169444) (lf 2023543) (lf 2023543))) (node (node (lf 1400875) (lf 918839882200645667) (lf 1400875) (lf 1400875)) (node (lf 47834058006599) (lf 963864884029276204) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 138001998348358) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 972886383511928902) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3539291) (lf 10134610055) (lf 10134610055)) (node (lf 62126769446953) (lf 918828887084204062) (lf 62126769446953) (lf 62126769446953)) (node (lf 8117504253868195217548) (lf 7896125297933001785398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 7969786148149640167432) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 149534520999944) (lf 98966985670686) (lf 149534520999944) (lf 149534520999944)) (node (lf 100617327796375) (lf 1008922871206674462) (lf 100617327796375) (lf 100617327796375)) (node (lf 103366625961301253300994070) (lf 1135024762163740750) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192074449) (lf 972878684111962126) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1351843) (lf 954870334929666092) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 116553870327848) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 1130512368053829652) (lf 6241820749) (lf 6241820749)) (node (lf 1112522164304265398) (lf 1062963872275464228) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 33538124849165) (lf 109964249645128) (lf 33538124849165) (lf 33538124849165)) (node (lf 40136939708425) (lf 8855247898978539700270) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 1130538759554515012) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 1108019661100728436) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 1098997070293794904) (lf 1335431)) (node (lf 8707709976289488437388) (lf 1135019269370642508) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311039013061) (lf 918829986730311726) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986815079) (lf 1130533264412213352) (lf 7986815079) (lf 7986815079))) (node (node (lf 1138699) (lf 3178861) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 900818886352863262) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 8855337980866691924032) (lf 5839167571) (lf 5839167571)) (node (lf 132507057823917) (lf 8560262102494514708488) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295670933) (lf 123156241842206) (lf 14295670933) (lf 14295670933)) (node (lf 499739) (lf 810743593928343592) (lf 499739) (lf 499739)) (node (lf 1777753) (lf 1130500272620437512) (lf 1777753) (lf 1777753)) (node (lf 16443662515) (lf 972891878654148628) (lf 16443662515) (lf 16443662515))) (node (node (lf 30239724216359) (lf 1008913530592428078) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 7084360466799689891884) (lf 565315) (lf 565315)) (node (lf 6376054815) (lf 1130531060825522212) (lf 6376054815) (lf 6376054815)) (node (lf 16980484317) (lf 1071971071664439334) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221927) (lf 1008923977362178134) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663051) (lf 7527136372163099492404) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 6493893499862860808200) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797121270128132100) (lf 3408249) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702859493557) (lf 1135007169977434142) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974726248130400632900) (lf 8265060189303468556360) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211047) (lf 7969876222341210996748) (lf 7584211047) (lf 7584211047))) (node (node (lf 117659959222418) (lf 105564055535656) (lf 117659959222418) (lf 117659959222418)) (node (lf 1126004373065187498) (lf 1080962874132037672) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 119311441764553) (lf 1130493675819008012) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664576181) (lf 936857584211116054) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 57727112241189) (lf 864791194952532022) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 8855301941074556616748) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305041) (lf 101166881308699) (lf 15101305041) (lf 15101305041)) (node (lf 16107962560) (lf 1098992670099800112) (lf 16107962560) (lf 16107962560)))) (node (node (node (lf 2617319431) (lf 3539279) (lf 2617319431) (lf 2617319431)) (node (lf 1450033) (lf 112155286634526) (lf 1450033) (lf 1450033)) (node (lf 12249124504285601103884) (lf 8855446060660679245876) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1080992019110461640) (lf 936838891573641224) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5301985295) (lf 3441023) (lf 5301985295) (lf 5301985295)) (node (lf 11437512784544503578646) (lf 112155421147166) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002018649834406036) (lf 9298113888429124780108) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1974385) (lf 828752500919402510) (lf 1974385) (lf 1974385))) (node (node (lf 1548429) (lf 783720904101576748) (lf 1548429) (lf 1548429)) (node (lf 2072765) (lf 918844280247222312) (lf 2072765) (lf 2072765)) (node (lf 2056413) (lf 1130512367651176462) (lf 2056413) (lf 2056413)) (node (lf 974935) (lf 8560081973902582349860) (lf 974935) (lf 974935))) (node (node (lf 11611234443) (lf 105564055650368) (lf 11611234443) (lf 11611234443)) (node (lf 127008023060679) (lf 7896161321232462676012) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 138004548485228) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 127557308973160) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 13355901063) (lf 13355901063)) (node (lf 106114751783085) (lf 1008900880973791262) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898083468) (lf 954863182198456374) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792478797) (lf 972878683709308936) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1204243) (lf 107214597963806) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 1080981565829988382) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610110881943) (lf 9298122900026426048596) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507191877809) (lf 936857583674245134) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1351717) (lf 1080971124496269356) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 138546787237928) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 1130533258775068692) (lf 15101305037) (lf 15101305037)) (node (lf 7852597337) (lf 8560262117887677497380) (lf 7852597337) (lf 7852597337))) (node (node (lf 90673421238059478307651596) (lf 963880284506996808) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333745221) (lf 7896026214343152943150) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693605) (lf 1130531063107223622) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 9076689904751377694788) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597579) (lf 3391803) (lf 1108015264664830060) (lf 1597579)) (node (lf 61026184060967) (lf 123151745400899) (lf 61026184060967) (lf 61026184060967)) (node (lf 119310502109321) (lf 1008901980485697582) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927751) (lf 1130534364192292972) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476770955) (lf 3211631) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 963869282075574302) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 7896125303430559924288) (lf 14295916691) (lf 14295916691)) (node (lf 139104127590605) (lf 7969633027961332547596) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2080563219) (lf 131948912074782) (lf 2080563219) (lf 2080563219)) (node (lf 417835) (lf 918829986595848232) (lf 417835) (lf 417835)) (node (lf 6510288983) (lf 1130512367248523272) (lf 6510288983) (lf 6510288983)) (node (lf 9224480056519836713138) (lf 828753600967917590) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88859811120682653817520134) (lf 1135002771931029550) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 7896017206044386557996) (lf 1614019) (lf 1614019)) (node (lf 15101321431) (lf 1130538757407031332) (lf 15101321431) (lf 15101321431)) (node (lf 210014640652350) (lf 972878686393663536) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 10000343173) (lf 10000343173)) (node (lf 96218744414351) (lf 1080987068958376032) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980235) (lf 7527172400960118521908) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 7969633025762309292040) (lf 1908841) (lf 1908841))) (node (node (lf 11610988677) (lf 3187075) (lf 11610988677) (lf 11610988677)) (node (lf 134702322458773) (lf 954868679756480542) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400518164) (lf 1080973869248528456) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7449960527) (lf 1044949472155336716) (lf 7449960527) (lf 7449960527))) (node (node (lf 1543675913) (lf 112161125400616) (lf 1543675913) (lf 1543675913)) (node (lf 4094074925) (lf 954863182198259752) (lf 4094074925) (lf 4094074925)) (node (lf 123159866687700) (lf 1130512367516958732) (lf 123159866687700) (lf 123159866687700)) (node (lf 139104664330421) (lf 1107999867609726998) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 26940786647049) (lf 107214598160438) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377247941) (lf 8265042159511796252716) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843409) (lf 138002669371440) (lf 1843409) (lf 1843409)) (node (lf 3219847) (lf 9076770958549554233392) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 4764852231) (lf 4764852231)) (node (lf 7583703087) (lf 123151745089566) (lf 7583703087) (lf 7583703087)) (node (lf 130305886871693) (lf 864791189248278582) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 828753600028393480) (lf 7449976939) (lf 7449976939))) (node (node (lf 95667109314694) (lf 116561319460899) (lf 95667109314694) (lf 95667109314694)) (node (lf 101717107957911) (lf 1080976068271767582) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 8855446073854818779212) (lf 1761367) (lf 1761367)) (node (lf 62129722695729) (lf 936839991487938574) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551960982613777399830) (lf 878301994438541356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 1008916274136809512) (lf 4362592287) (lf 4362592287)) (node (lf 1728715) (lf 1130534357884059662) (lf 1728715) (lf 1728715)) (node (lf 7986667575) (lf 972878685588357156) (lf 7986667575) (lf 7986667575))) (node (node (lf 15771984011) (lf 963875879145463872) (lf 15771984011) (lf 15771984011)) (node (lf 1035945575462789314) (lf 9298122878036193493036) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925315) (lf 1130512371275055172) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 135253890367606) (lf 3490073) (lf 3490073)))) (node (node (node (lf 73735) (lf 3539297) (lf 73735) (lf 73735)) (node (lf 105564995961004) (lf 819750793317302302) (lf 105564995961004) (lf 105564995961004)) (node (lf 12322848423038629232654) (lf 1135007169977630774) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727060930605) (lf 7305793433487435923464) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161191059) (lf 109955995164702) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1135039055815114782) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 9298167937122211463254) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175177937) (lf 1098992667818098702) (lf 16175177937) (lf 16175177937))) (node (node (lf 88255274378863047984037892) (lf 810743601377476654) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702576) (lf 1135023662652096552) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16980353237) (lf 1130522263792844822) (lf 16980353237) (lf 16980353237)) (node (lf 206715971502168) (lf 7969786164642314584102) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 130303739125901) (lf 1080973874818842696) (lf 130303739125901) (lf 130303739125901)) (node (lf 12101460469257547055112) (lf 7379562416274619760686) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906709733) (lf 1130538759688732742) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 8560262135479863541828) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p33268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13dc2798564a3770bb47ba51b9843e06728dbc6a90ab317743a14513872e17e425783b28a2314442ac8512a18b01e486251b58936143a8d9c7130c1a179a8d8c4b1076546be30684c7228941361cf904ca35b04fc8d5c0eb23533c2c8d3c1511d4d466e168919aa34b1ddc7ae82bd1ee5468e01680291d4d0c0e31184eb07a50c06180832b0605468601e916ea33f180432c519d80b60264003519b82d246521f2c4fb07c9466600680090265465e0048134a32b186c030819ea3270e841ef47d991461f628c8c42901290b2e03983e2858f0b2c19282c6a14701e4851518f89f20f7a09dc03d0116004c06341378276005409b474d82de011c0c5474781aa035c52646b18e9a173c3a346ad8d621734356518d890615dc23b518b8ae602d4893868703ee46264658809915e20228c3c88d117e46163fc883f033a035c8ad51838c22064a262c4c50ac94606389860d0e8945fe05a8ec0a2fb0dcc17d517b81f604d28bcceef1de21ddc77a5177a2ee3f5a824cfd71fb61b647ec46bd81ae1af477e422ba09208aa7c8c6190c363e428bbcfd50eee3f728bac71320fd45ce07d811aa2e3045c162516f813a031a3b6c7810f651da63b485d70ed906c631c81b088af0dc422b516d9f6e45ae7d887771f5d45a616b88d7103722ec40d51678ece1d9417c850ca2cb0bb42865163893a1c7a8b0c09d01b9445688a8fa083af05cc0eb8024a2bf0864367515d802e179a8adc62722b30e641e84fef9fde1ddc7f35157873201941e9515585220cda8a9c7731fc145460b886350bcd2036459880ca29f19340ce914d8da62232880c0152201452e3b88e0aa29307541255147896e232442dc8bb10b545161cf841f00860f228a1c5e70f061c642b2475b873205a43fc883f033e1d6c1e951418c521952462c8c50f931f2443a85a8917323243bd87cb8f9622e289fc33d0f1544f62b68788a2770e5c1d85139917e20fa0bfc16702fd44de034808ca26b0d043c547158f061c542b2513383aa028e05180daa24b44942d451318afa0edc237512f829e0d94092815ea25b053c1b480d902c143d61ae90f4a2571cec39a85e6a2531d5c3ce512786861a1c3c7512586fe21ec43e882e88af075413b825088a7114c2a48456a24713c484d87e6a24305bc020860f0576064204ac0950012024a3dfc0070f7e1ef288fc66908850f9e03b83e6a23b16ac88dc7a3223340dc439511790ee1f7645d87dca1fb16ec27d90fc87cf0e84284863707cd44567cf87751f51444e30183c2a22317c40bf510f82e2443a86dc3a121b5443e17481aea21b132c29f44cd89f20f92261c4c3099a1592885c1710c5e06b2884c2f90ed5441e051823f01b544163008654a20704d4880c01b01b943fe2bd8164a1fb102c2a050fb85320cda87cc29105f943c687880daa1ef013408d50f5867a0dfa879cfd51fae1dd47ef50f1803604d2877c5bd02c943b607d8138a1d70e54874c5bf02c9439e24d8564913b22fc44e4d5f9abe1592872c611009e0f1a871c87110754386099801b01b51fc646087f08ed71c4c3b550df853e0c2a86ec62d21a9436e27d840b07c9436607e83368fef012c15f811a8f8f1f1c3fb50d7846608b419b509d814a03723f1d09d0fc50f861d083e0a1ab0e841f150d38c6618ec12650c58742431285ed0bd0fc543463598250a19f11fc866c7cd0fd1432e06e904b803604ca42ad04b10a9432633186caa18f0e4c79050c58c760f8a861c639035d43060b881b08203040409950bf81f604ca85ec8d310e542ee08a810f004942e60ea8250a16f15f426a50b58c6e42ce1d083e6a163427c2d550af874218ec1f350ad82e218ec0d850ab8aee120c23747d191661f42428c8d310a122664598898a1531c4c3a150a78aee11ba852c8c1106d428e31d81aea1432264459883890bf234c42f47cd8f9a2152403c8c7100d427e8218874a13b234c461486590fa219284dc7cb10c5426641d88710fe9425e2c18474a12b0d1c8365093906e230444750918e5e0d043c6508f8106394a846c6630d51234646886e0a117205c45d88c8a11318c4365508783aa093232ec5cb0ecd196e32d85cb0cb94216324907ca107175c2ee86caa103172c2e686caa0ff18c43b3507d8d7241dc37188d191a2234c454507b86da2aa2456c7cd115941e681b88c2a0ef166435c879ca0eb0c14839c33104a941c60b98175066d41be2cc83610d7241ae835837ca0db0754109506ba05a1e8a818c6b9206141a621f8564a0cf1e041aa86a50f35419600580dca0c701bc06e5061a09e0df282fc7cd0faa03c282ed04f06f5416e19e833b178120564638814a0b30e8c1d285648a37146c24b84baa0af01dc1f150558522414e0ea834d066d4146397837b0f16413e8218828a09b18341e448818fde1b4e45f87f88da31b442ea86d281c7035481d40e181c2004c071483186f61f3e3e788308f771eec44085c8a09341243d1504b915e2362824c8d9101722bc405504781f60092822c49b09ad410e46388c4a083053c139835f06fe058481fc827207b234c3f1503b8b36053c35c836d0f46058481cc8db0fd721f43f5503791a6234281ac34d041d40ce2e4888d117e2202818c3610b321e8c817c37f205b23444698826870716342d5438187060c4c1c045af887a11b22d6c5af0a8a16b2815c35b0701) (ReplayFast.packedGroup 6 0x13348e48f1c899b461c04b4121873e012426640979ed23d748e58f530106020402c807f0b8e17142e085c3071e0c3c18882cd114e3a9c07292131db23d348f487ff104a21141e9809723da3c7204bc2cd00b247a43fd88c10f7a0a446c991e1027e04847ba8f0b000e0b9c15a8097066e08bc06f48a7871e0c441878291059a01646c981511e1604fc78e82e905ca3d340fd916123d209fc1448ed90ffe086436b86f1104a3dc4453847b0d89479626484cb242e3d9a3dcc4fd0f71468e15e84cb0e911c3e15a82ab066d13d632f868889831bc47b843e58e0e0a1a03fc08300fe1c3c7b484c11eea47947a684f51d4e468c07580e51ea63b648f78f1d07ca3dac8ff87fb118220dc0a28f5d1e160e3c90683111ece0af490451ff8c4a05a40ce91ff033d47be0a18f6b0822481a27ac70f1ed213d48e4c3e51ed605148e443e58c5a0e841f251e58e1e3da431691e523dd0f9620883e4a42703ac0728f531f223b628f7cf1d0e1e3da48c3c62d0742050c8f78f6a9f2308d4885470f8e1e00ac8e491a28e1f13047ba80591f221c3c2ff862f2426461a387c0811ede13047ba80590e1e3e467a691e11e3a05a43118f911d4e039476c91ed108621c43fe921ba3d206748ffc2cd043243828f6c39907a6137c88151e187320b4418191e9230b46fc4214f9189823dd48e58f530c4601648b08ed9230a22fc41a91e11ed63e444218f5d10e20e3c3fe830f059a47a28f0cf750c4601641cc8f5d071e0c3c16691e90ffe209442283d309be16f48f051cb81d203ac76c91611d4d1c3e2608f750c4601641e6807d0c5e461c885870f043247b490d8f711086197c43888a50d8a1b5c32a865b072a180c3db85bd0859461e7a980eb1d4e18bc7ae910f09eb472c78e44c18c5613d42ff921309823d4a266c46b078d130626691ff1e9a13048c38f6a88d311a422e8564a403180c90051a989fe159227ac4f5099b3da42668f6b1eba050c78e85090f730bb409b44f5a3fe3d343dc8f6b230e3d4c02b8f5d071e13d4187518780ae03a40758ed91d4e46a47ae47b9a3fe3d347b784c11ea618ac7ae87b9230d13062608f5ca35313d4313839900ae05a441d8219033a1ffc412884507a6138c8658f1c89eb189c1cc82cd05da47a478e87ff09c6209442283d2898303ac75380e91db20274313805702d218ac6c991df09823d9c27a91a9033a487610c80dea35303ac75383990ff61ffc4608825106e21141d983d309be05443b591a88b6312d47b944f585da46b478e44c1873e180c20e8049078e0f24234845d0982159427a85b10a8113361d0862b082213328ffc1710c5647fa90dc70f23da3dc430f9158a433483432a8f670dfa17d47b752178bf23dca90ac0591f210bde17882f7066d484e37e8654a423230444185c8a3f317fc8fc520f82e206ba906c62d080e482e3018658a413144c7b952078e0e196a8f5c4d1057a1d228cec7731ee520ee04e80de8f730b348ef862702d201641cc82ed1e3a04fc78581511d4e47ac3018f67089e0ec441d883510e222fc3fe87b9107e06841e982190242001c8ce809701be3b62902c1431ed5480e1ca8164a403101c32951ff9eba47f617581aea3f70e5c01783b2a3bb0e7c8ee51f98df219522acc5590d4d47de27e90eca3eb1c4c3c98742a3e7077419b51f1805e144a8f7c41107c5478629f8541095210748f051ed8e1e08d47b8847b1db1477602691dca3d71c1c32a51e982d2189c0cf51e78c5e443a8f2d10f1eb9478e25484c923c30ecc7b351df804e00bc0158f0b1ece13241cf860323bb10741e45195908646fc0ce4f918732188c27083d28e1f08dc8854205840a01443878e5700da01a403580671ed23c747a68f911db246548edc3e9012946568ca81bb1eba3d4c1c78095083e3dac18891a502823c2a8eac2cd061d46568ca8f6b083e02528c2c169230946560b4839909c60f4c42188710ffa224c0ce864d044e1b5c8ea470fa32a1c3a8ead1bd1ee11c3e1028f5d0e1e4754785813f1e3a01bc76c80e921df3d4c1c790eea3b30e3c8ebc2ed061d47566c991c502aa054c3cd91d3872647362de87b28e1f01f431f800900323dac21987771ee618341e484d10ff108163878e57040a465603b8073239a3c7233ac5bd0a7d08163878f5d1cae364c33a81c5037a3d4c7a6838f00e23b64072830f1d4e068c17182dd04fe07ee10281fb066d19d67b486190c7e1c3c2178f5d1ece395c1fd802f072e014433a807500de3d3476c80e91ea60e3c8ca8f6b23a23dd43ad88bf106a16f41d984a90a85474627e91cf8b7a15028cac7751eea0bb418591a50ff3051478546759ed218643878f6f1ece395c1fd802f072e014478e91cf1e9a05a433a888d117e1fe441f919502520f4a8e7cf1d00e2473676c80e51d4e472e09f91c982a23c2a8e3d0a5108146a67b984b51e151c3e7b3870f007200d48d451c5801200548e1c4cb057a046a8e0cf53230f0e3c187470f9ece01b47b480671db201ac7a680691e3a3e447b780510e1e06ec7ae91871ea546fe43887fca30f18fc1c7806d012a43bc215470f82d20fb48c3867582d20fb41cb864d0dae1b647b891bd0ff61ffc4608825110620dc42283b107a60c0c33a84df1eea1724318870f0ec946f60b4819f233606741668f75043218c483f85dd0d9913de2ee86d489e7)) (q (ReplayFast.packedGroup 6 0x3d7426784df048a3dac72b807f1ed20e6430c805907a6210446088370eee3dcc0a28f0b00fe1dd47ba911d1ece17bc017852b0765133e7ae82451ed6395c03f87750eee3dd47b98713099e3d3430d805702863c74176876b20fe18dc7b88f69232a3b6403790ed0ff146a61cc91a8899f18e4175876a898b133c26250ef872e0eca0cfc169033d09167ae824521dd46560b486fd044e46520d8c07502e20be40d851ab8c0e47d2122ce57235609128dcc07f02863c7428491b8a35705148d551b98eea3dd282bc17120ad46a627183d2a34705a48dc43e3a18a0c02122ce57048a0f8c785813f1e3a01dc8e550a382e20bac851486d89da153c431c863117621b21f1c2451ed63d741f184f9233b3dd403f87711ee60af48c7c39306210f8e7b58f5d048a395c03f918f0bae172c31b91a307c63dd28c7c0e90f923b6282bc2e921451f2603990b28ceb17bc30a86dd0c9909161228f6a85031f2442c42459cae3da402c807f07ea18641cc81c5048a3d347ae867509be0f4c42188710ffa0a048f446759eba01fc31f90571e3a473c217918f1eea1dc47b984c70ce9463e1c991d6a30f1dc47ba511d8e2618348f542459cae3d748c38244a15f18e48fe4245848a3c7282bce5700fe18fc09f8f0b239e10bc26486749edb01fc36b86df0dba3dbc8648f70910719942b2424585d201d46c980e901d63b6475390e10202441c1228157066d19ae8e88f7487cb01e485743e38ee23dca15ac6070cc6485a04bc6df0c9901fe7b680970c5a0e8403f83e9056a0f8c72b42b58cd63db403f83e907ca06e415a43e59eda025c31683a100fe0fa482b83e50cd60b448e28f748a0b14148d443e58cd6015c7b680970c5a01fc1f4919f241a196c32c8f731ece17a42ff839707f23dbc7b5888307ca3d4a441c66b02d23db404b862d074201fc1f486f11ee2463c310865f1eea067c38886258ffe1724412888a87cb025c88e80731db201fc7b6920d1ece0fe47b583e90c5a19641cb85e90cb6467c7b9866b00ae05a48ce821d1eea066431287110ff6230444183e4a0af415c78e51c5a40a46767b680970c5a0e848ce807e8cd73db404b862d074201fc1f4866b1e9946b636285c9113e230444143e380da0f8a8cec3e9231d447604b807f07d243747b6466b80f20f8a1eac58f2239025e8ce80511ed20e647b6866b1cae01a403580671e3a3d3476c81690c4e025c314862b1ee23dd4113847b09d60b441ea409780fe3db43358e571ed2025c7b383eb23223daa1f2c5c90dda1be41f2466b9ed201fc1f78f6707e63dac8ce8f6d0cd63c2c8e28f53027e46b478e43d5834246141ea519d9ed201fc1f4919d1ed60fcc1f58e570d9e3d9a8ced19d238b3db403f88b387d2481a450c8b3114146767b691912339469e0f685f5089e13d28cece5723963d4a8a2c16924352076785813f1e3919ae301866a8d9f010c046466b89924772260c5bd0a85024e469881d064101fe7b6807f012601cc76c806d1cae01dc2608f1c8b630e3c14444c1a40a104407482b5a40e3d4a155c62d2401024e03f80511eda3da41cc8f5d012601a403580671e3a3d3476c8627055646447b584e307a6210c43887fd02d20e3c18782cd0342086411384c1050d0aae0358f4d00ce3b647a9821d00a201a478e862702d20e648c88f6b09c60f4c4208843118221c441b87fd03420b34168830d1eea18ac04b8f6702823c2c15e8f730a2600d48d34281859a0e4c1874231a3ca45147b340939eda01fc72b8f5d055646b47a980931ed60514785838f0622475c15e919d1ee9024e7b68e5723be01fc7ae80931e9a3da431382ab235a3d4c0378ed902d201446c9838f06220c3c14882cd05ca0a0415a83370b6206843ff8825108a1bf47b886f104620a1a2d8cf531eda08641138f710c521bc433586ce8503189c0b483991e160a040d087fb0ffe23044128837108a1bf47b886290de219542f486031ece16c41d942818432089c7b886290de21954140860123770d3416451ad80de03a476c43e59ee2197c7b742ab81263d3472b8f5d1ed201446c98f1d00f604fc785808323c23dd48d68f53071e0c4418782ab07c946b678e9187a35a395a1f2c2e707ca08bc1a783368b63180c30085b11ecd024e72b80751e3a48140388ed900ea3c747ae8f6900a2002400a91df027e3c2c8e29187061e0e3c04951878732364c1758f75060621044608837230e046c0aa8153060e16f43db87b30df21e6a8c3d1e523c51bf630f847b22b1024e0748f5280ff3db403f8e572426024a26ec03f0119024e03f8e571eda3da41cc8f5d2322024c0458f6b08420034013803f007a3d9c7858ea7096247b48f391bb1e9a0194313918707a63d4c42088c1106e13741d783b31ee6111422785e91ede1bf432a85d5242f1e4c35351ed80fe395c7b6808b007e3c2c8c88f6b02823c728c3c62700ca05a4005800d007a3a9c0738ed901b604cc8f68219059a461c4215213874218b420a83e2a41305c485144dd804e010c2898f6689b313642a984dca3ff0d1c10651c9828247228ddc4df09c246ec09c51ef873e0f228e4cf0b237f00fc0455187a37e0682453c62b0ca9171e2af855b0a151716198824a8b8700f404545c1864e092a266c03d0119025e210920a80ff3db404b862d00fe17a42668ea701d648647a944cd812e) (ReplayFast.packedGroup 6 0x3a9e8c288589b2718241e148d38dda196a463d0831cad230611b88bf8c6a06b245dc63922cd04e630d8138915f0e5c8a648a38c3e465244ac3432315222e03790e0911301bc878488780de432a122c39f04892216038808e90fb019c045487b8db6469a438c39f23650c0e1cc830290df1dc48a9486b82ce4442419c5952251056e0a7815a82c3053c0b0418382ce060a0c0c16703010eb61cb83ac875f0e5c1d743b5872e0ed20afc14f02bd05760a7815c834305a40d0419982d206621e9c39907a506760b4819c833705a40cd420587ee08123f6c8330fd91f8641987e08faf20cc3eb485d90fa21ea427c87d10b9209643e884e8fbf21f43ef47c5904a1f1221dc87108751f0e43887c2908721c4421484d915e2132423c8af108d200e45788028fab22bc3ea48179176205a40fc8c7103d203e463880e9097231c425482191a6208240cc8d310311f0645187c0851f230414745c991161722434c8890b91212644385c8904722142e4454f90de153a410c8690a9d207e435854e8877212421d432190460c82408c8210641203e40f8320851f203c14747c190220a3a003c7c1000d1f0e3e180068f8b1f1400348938f26181c8db46fd8c66464a02fc05f0df9218e03485c290b301948f4483787e64852165c3a105951ffe0b791828f7b1e0c8b147b980ca456a3cdc3a3223d1e562cd912c8ed70e7c889475b80ea443a38fc07721b519be03891068cd71e0c38f41e182e607820d6c171035906ae0b881aa88870e8c221419382de064a0c8c16f032106360b7818c831f05bc0c741a982e206a21e2c39f07890f2e1cf83ca89671e14337429d82ea0a72253c3a5094d062e0b7818a878f1e043cd43c3873e0f1a1d9c39f07850be603a82f8876301d48f3438b80e23e4215bc07921590ad61cf90e4855b160c833424588c60f1a04bc331065a0bf203fc0250bb206b2030c07f1ed2025c122806100d2017c7b68ed8845f126c285407f848a018403f8f6b0826216203fc06100fe1dd43bb8f5d1eea3dcc284863705da1daa10bc06b02e208d40d6421184220c9c10b4061848a0184035822f1ed60ad41568096856b09141178f6b00c201ac78e80631ed20ab631d841321a908be122806100d6472478e40619e3a09147a68061012e01b411791c91ed508c61fb90ec845f09140308097082602541224205807243b209cc1bb10c5028e31990d4812f091403f8f69040a025c1f483f107da3dac7b391af1ee61dc43354097840a3da4122807f1eba025c7b587750eee3dd47b983c905da1c4c88e8f4c812f3d7403f8205012e3d4c8ec8f750ee23dcc122839106220adc18782df05ca04e47a6816923623c2c2598f67238a01a47b483991b26022c8ee80a3007a1bd476c8ea71ee21bf404c884111821ef204bc2051eba46c478591c500fe3da430c8399048a08bc7ba87711ee646bc7b3803902723d340dd88630eb63dc445f8835111a0ec404b864d088a3dbc36b82b4835f198c3534139840a3d748d88f0b048a01fc3b88f73235e3d9c01c91c500d23da41cc8d9302e2472c1748841061e0c340d481af11820e141c582ad0bae17642e585d5106e0cdc1d983b103b604e425484450e86110c3ca84f2845f3d743dc8204814709140338d93066e08bc05142059e3a081478581411ed63d742de839302c908167b4824500fe08c47a988931ed61ffc1f68f67235e3dcc3b88204912701fc8d291b91eb91ffe1188f1d1ed246747a68f5d238208167ba8f53048a3d748e2803f00fe364c1c7808b061e0c4414882e723ba1c0410244c180d6022a118cf6900fe08c41f483f107da13047b542319e3a3da403f919d1e9a06ec8f08f750ffe17a42f685ef04623dcc7b38f6b09a21c4c8d287488fff3da403f81bb23c23dd430c839910c63dc43188895104a1ffc8f4812907a6210c4388893237946767ae824507924672090c60902411ef601c88370f7a0ecc0848006a3bb0a1c8298288a3af01a4045505586e641528e8c0430115472e12283c91eea01ac03f8f690c320e641e9830309be3c741748138a38b091403f85ed0bde3dcc8d78f6689833d9c26484c0879301ac1e451bd80fe18640dd88630c9a3dc436b8631237a22548e1c8250ffd025e0dd8096a38301fc3b891e11ee606ec15e8f5323730e4418851b1848a00fc03f806901f6470c7b987711eea0bb48fb5187887e11ca8a7c2dd066d453601a80b5076108c6122807f0bd217bc118511d80fe41fc7b891c102d218641cc81bb043e06743ff8825108a0f4c26f8768a207019c04650c3811642be00580de9caf18c43b2489580fe186444a8e5690c705a410f86dd229d20fe8a6864c8967010c20f91368273091409c800d01150f4601c83990ff61ffc4608825106e21141e844ad80720e64447888d118222fc41b883f07a30ec41d983d307a212cc25685930872153c43184f083f707ec09d42f982e20be4861506580d2440a7b6d0650115395e7b6864c903b05c417586390355091672b808304890f7e0b881af035a0b7486b43c982e242ba122ce5700fe09141fd8f67073e0ff47b583f51ed20fa440e84c9009a0f242e5860d1ee60f7c27c9186903b395c03f824507fa3dac1fa8f6907d2207442cc4fb239d207640e8e568ff321d4267c8c710b109163fc84cf048a3dac8dc8e56a1db0e5c2f791b08ff3))) (q (q (ReplayFast.packedGroup 6 0x12b602791ee87170e2c81280311d3212b41f483f507fa0fec80f90112046400c02484630ffa0f142e584c90e3e20f2256d01f095a40440188e9920ce3d1c0a88f19028a43f4811506780623a6409f91f6a04f089c23b47fd88060912256c0311d3212b4801901f23fa105c2dd8463091512b63fe81511e320e2c81285ef00623a6402c90270c2a478c711813f095a193436e88439f8643ac80f47fd87164094813861500623a643fe820523ed1ff602c8835227214941e9438b80623a641c58fc3240203ac80f8ec5013a1ff421190230286418c7a347fd80623a641c58fc3203e03ac76291a3200600bc900840d2022419c813861f00b2478c8ce8f9b043e06743fd87fd214a210c1e984df242e11141d784a90a3a408c29ec5bb0a79485e0188e9902a2122c78c85bb23d548162fe913b02fe11140f1916ea33b00c474c81511e3204fc8ce8f46a347180c20c82449ecf01347b3424580920912310c621234548061c58fc323cf00c474c80e91e0522ce30288af85720642451c5fd2275103631691e68717481c80f83e911463de40188e9924023b14014920523c6409c20c840d200640442fe861f01ca3c0c1c58f9b24361fbc41a88af02fd228e0188e9924023b14014920523c6409c30288b32432400c90e86130c5a18bc8088f9b1146407c78192170846408c90d8835028a144c78c90291fda012c15e8190a43b181480f87090ca9486e369819d0432038290cd01f0832485e384865aa42b10f4259521385220bfa900d201203d48160188e9900ae014c7cd838b1e05480638480311d3247a48fed023028a47de0a88f18a0cf00c474c906707de012480151f580de45828f6c603200520f641e8f46a3d7051481151e98846196a8f3c40d0595479609f8f46a3c700c40418e98a3c300c474c813f1fda0ae478c51df8c7606b2833c0311d320fa41f79066907b04fc78c4031907a00c28eed13b212619328ecc7050cb5475601981e902fd47262dc8490a37b183c0c851a58b964352422c34d20d908c6302818e842f1fc4447864c8063408c0188fc3042e211480891a523923de41188027008600fc01e90031e323b141f584b103d246f28e5c4b121dd47268e08216a34b00c47e191a51ef2470602091d6a34b07040d990251f3646761d88fec908b085c034902300623f0c11880270086010401f803d20063de478c8ec5096207a442281e9233a4374812519d83820fdc8de484580623f0c1f48415237a07048124231a3ae085e118901100da085c8d242318462408c4228094a0cf407c8018603048921167a384e31e06016c0188fc307d24674812861907a621148e191c11f3606ec83351c187d23d1c2718f0300b64674812861907a62104852806b203e106c8018205237e3c62118c21723163b1210bcf47204647047818231042d471e020808c842f019c10b51c5808208428dec5fd02fe42648774231a3823c0c0338f4720460fa480f840f237a109c8df90112006409478c806309c600d430c8f6b0461470601880e71f8546e631786052363483c0d6819120aa063a3e3c6110321085e046803f02823c62018d1db203e00c48118037884a0252018c0371f3601ac8de90030f8e3c648dc8ec50062085c78188c1204e46c4808805f10824294258823121de40942f4862f084e1c2432b51bd8086106c04751b9806e3e6c8dbc06b0b8546ce308818ea363407c2078094806f00dc812919d012946a6100818e80bb01b49094037907a408c3e38f19006e06dc7bc804123ae05047a340379fda085c78187c71e32476c41e80371ef2408c8908777205100de30d805d006e17c48d4886b1fda078c8d7888d0da6067410c838f04fd46be32686d70b6146a630d87ef0fe21b4c447819d0c9a086436b828707223fb28d3c0410315456e03690dc8f8f02548ad87c7204546962e18ec4a2b700fc8ad91d71e8d456e01f915b202201b4046840f203d456e01f84c11f36189c7f6809507d2454c42291c3071e085c781805b23aa068410c8227050e1bd4813421780ce022c8ad8f9b012a085c0208f79036e40948cec427203d456e03382352185085e10b883d812a1f1e212901e842f019c811919d1e32085c812838b1f361f1c8018039096221f400580411ef217f404a806707d21054877915b20211f1e0218421011d085e81180671fda085c8e89002842f467478c918b1d8a00c410b83f7096217bc102887d1e9a20f402086d70f8e3de40bf839103c60a228cec067237d085e309861b042e3e6a8add15b1069465600d811aa31700f443e51838b7e12428b3c4630925458e020808a88ef186c0de819c88e311c42aa8476a2b7189c03286d3243a067245fc247117d454e03191a8a21318e4884514d89c63c6a896c5a9103e21d2894c0fb21ed447e215911d80861302889c639035944460ee85e6a21f088c36244d189a20f2a883c5a302c943c68409140a1db18a42ff86e70ca943962ff8654a1c30e5414350db872a0a22865c633216504460888104a15b17e487750758bde04e2833c21d033940c619183049f23010c7bac60307853dce021806d01193dc6035808e9edf3d847a581bb1ea13dae8e383d2918301ac4604f6984d240c27b3c4d120993d7621f80a89ea70dcc83a4f4d9db217bc01c888f214a43ba78ec61922b13c2e02e821d0c36067276cc5ef0c99) (ReplayFast.packedGroup 6 0x47560e091d4a55701641e952a98cc64542953c39f074210c2952c609082e11841e152a3811610ba950c6f90d554a7e3ac819ea53b137c29f529b889e0fec89d489b9136438c89d52998ada0c562c88314a52f0d7c1be5295836624a210bc1c1042e21aa949c12702b94a4631d807924314a3e15d818c8d2b1a2c34a85e6a51b182430384d2a51741843c752898f0a19a42b2528782e605c41255285890a0eec21a5283893614dc26a5281857e094a93fc1db04a149f61cf83a308d949ee39b873d0bcd49e62c78f79223216a293bc26324eb020c07a422b83a2035c12c836b0d8608aa7bcc3671ef149ce06a816124e342f42d640f18b5a03c43ebc7d710fd021e131808701e949be0ac8f6708e149b632783d7085549ae06081588ab7157c2ad850e862b05840fcd0bd0b5107d60fc831503e947867fd8e8f07de401a129c60f0325093e129832d049d449e2b588c5224d1a6634c846c812f025c12650038f42400c8f05269a05a1e82663c72f0e62331a781cfa71e063d42933c6b3032a0dc412652658c7206aa931c56d212149860e882591129497e2518104a4bb01c40d4485b90b6232292dc36d0b3a1e8a92ccfa30f263e9a92bc33f02f20aa292ac60b031d494e2b9878ea4a31c64253524f8ef6400c3d050d181924342926c60b03190a9618f82a4a4971aec3cf52498ad2149c2d25247831a183c30583c69ef3163c7bc52458c923ee23c8c6870ae61e42921c573224d490618c82a688ab10e422a523f86c248f635c859911a1216e42d84baa477068c8be52398f8621a291bc6970d1a179a8f5c59523d548d61b087a0a3ef16648fb523386821ccc3c6523190ca13c2917c3cd0a1548b62cd836d23ed48ae35d87a2a453156c23952278c923e8282ed05d0f1948962ce8f9a9e8f15c43bd8f470f19488e1bd904f0f1d48862af8472a43f19243be50478682411c3c6521b8c1a0f0a7c0c1b51f0148163e788bca3ef1ae43d151eb8eae1e828f3c20d0c1606428f2c64904e21b928f1c49b0a194786398877aa35f1c841625183887212028b3c0710049457e35d88d0a28b01dc85f48d191a21e8a882d0cd090143861b687a121bf40e40b050ad8c6e464a845c59908724092833c6c30f45411e84582a6a053410c84850258f4621542405023865a083a80fc5710e5a1e32808c77b20071f2c46b4fed86e209427e1c75f0f413e6e1b38f798eb21e827a3c7cb1191219643288da9e3320944664f038c1e0632762c8c90f961dfa74cc04d1b2522ce30387450bba1a9a421c04b03151fde08e874f05fd1bc6302818c8ddf01dc1f046578faa1fa2206c041031d0f460379046871703f414e428389961fda06fc06f026900c602280c680570e2c01582830146195c0188e9907a23de401688431f36015c8f1901f081a100c20590252006408c0a28f1901be086411e84771f861fec07590a50fe23b14022920481bf0e2c01588431f360a0c80f840d204a186c378807300623a6406f809d1d8a03ac8708fc28507407c8088f0300623a641e88f79005a478c7a387ef02fe078c44686ef11660e2c01588431f36189c32b8423204a1bc4141864c9e8f3d1c80846efa046404480f86ef204a3c0c1c5802b10863e6c313865700623a641e88f79005a478c7a387ef111a21ac32681e304d63fb48d78fc28ddf0e2c459865700623a641e88f79005a18a4377841920063d1c41a8513220a40a27a3c38b0056210c7cd862700623a6402b91e324353c0e1e88f790be240941c585e90c521bb432a48b391664094469838a91670e2c01588431f36189c80f91830de30f447bc85f10cae00c474c802d071600ac4218f9b00ae478c36b86f70c9a3f0c447888d0fe21b4c0bf825908ed0a0e1358fc3047a0a0a32bc02b071600c474c83e9014640441fa86572049028e03980a28caf0e2c314921f20cd0f461c580311d323c0c1e883e9014640441fa9025203e18a430284fb8dde195a1e8cf0307160f4480880a309f6102c80f44fb89f63c64900902911661bc481244fb9e060f44808838b0c6642cc0188e99028a408c27d91e487a30f448128605071618a490f86549c4712d485648b3809622cc7f643d19fda0e2c01588431f36189c78180311d32015c8f1918f23c20ae415d8f471e3240a40a285ed21be45140188e99071600ac4218f9b0c4e3c0c02b8e2307a2400c027818f01c2458411e8844a1bf17b40188e990c4e015c8f1838b1c46172c2e68611200612d41e88f4d033a1b5c8af4f03805601bc7a38fed23c2463a45fc611082e0912421c071117d00ae0188e991e060394762815100551bc63bb9022805700ac7f64285808e063a015cf1900623a6401591ea80a7437c0c0402b8de240948f38fc300623a6401588431f363c0c029838b01ca3b1480f838f0b761bdc8b39003091e17bc1fd8445018a44ec142883504321b4c23b5167882e459a256c61109591bc60188e991e0647dc0188e99028a408c1c586f123d2407a90fc6ef203d487602588b28e2f1c5c14e52198c22013c8d85217835a415490752018096183c15f8190a3fb01241e251f781d23f0a8eac5f123a947b6308804f07954676050879aa0cf00c474c83e907de47b432b48439e060e2c31a80311d32039476290671e8e1d6c7f6483d81f60ae408d438b80623a641c58ec501d6210a38fc2bb0321)) (q (ReplayFast.packedGroup 6 0x2a340928f211e3e06ec79484271e594ffe9ff825b16861d1c52f81251d9d4ffe9fc8ee0a7fb096c5a1874714be4fee3ac90e0a7f31d1c069937115654fde1a691bf0b86022c0c282c127eb0cc410653f391321a229f8c1870c020b0a9f7c62b0ecd4fb6213865aa7d7191c37153e7a7ce2fe29f4c4a70ac9065e0cb93e799122acc9f2c369279d4f8e1b591eaa7c3173c32a53b9869a01a4045818527714f7e1a6818502260b02861c06721854f76770833700de44ca9e6c1d50496421c06486b3279a4af2889c06b22254f6e128824b0c6a4f66035920ea7af0a2c82953d5a6161b1c36493030f064d8a9e9c75921c2035467953d19d5a39bc0728ee4a79f1aec9a093cda072496a9e5c3770f654f268cc91d6a6171a5c98547f78fee052a9e3c12505ad4f16042853302994cb62c0932ca7873a5c3838e6ea783167489753bf90c614329ded06716e50ade93282b7035201d428853bb86b60df29dcc03f05814ede14980fb05814ed619e878ca76715343d053b1832a0c029d7c82707014c369868336844b08943cf53ad8b321e823b7c6310edd4eae05580b502b2161467053a98d3a08429d3c7210ef14e9681e932ea0cf166483353a386be4cba9d0c3d90a214e7e81c815ea73b4bac3fb815ea737154c2af8474a73305d49b250d1a4b6434495e5229889e3f222a8c55124514e5e3c281d9066d4d062ce9340a6e74dcc617505f818a4d7218fd05f0fd1089618f822505a94e561b48160a7270a4c8294f478e5a14ac7a34f19a4863c649945391822649aa92ecee124ba3dea9c7c72324214e361db9282a6eb4dd42f387430b024162986c34d03fa4c329c5c2150e0208329c4c34d0d2e061c10a538780ea06b29c2c743058942868508688a70704340898024a70315f4998537f86be4ae4978537d876e11c28b8c34f22e14dee81f8160a6f319c43c553298ae61a1c9945377869a0cc4157820ca6eb0d3416182c5030e055482c85e6a6e7034c57d5371832e3dea9b7c3b926694db6198832722214dae198832705854da6641812715654d9e16182c50096063a3efc7df105d28ee51d8a3f0bcd4d961498024a6c70d348299071052a179a9b0c57d076e4c6c26952f580d64bd29afc72d0a561dea9aec58502b14d6e96382c8a6b31f740a55357a66a002402190b308654d56136826716214d4e126934704a14d4621e843f03c14d3e0248434a22341c48888336a69b0354979534b98f603545595349808e08c29a3c071241d20c61338830a68b0a5419b5343873e0e842154a0f8ae6283a9a0c0d302c14cfe99f8c1f01aa2a3299fc0d301ae2b9a3a3c74716e54cf681f8378a67701241e5533984da097459248819102060238cc7190bcd4cde05580f4a66b10d4215806d21654cce03581a8a6630edc236532f81aa166c0b053198afa4c62996c11702b143d612e90f4a657035c0795329816a115224ec49d09a54c9e0ec9214a64b054423a53238f9e0df2990d03d06be058298fc353018a084a418c33d24862254467831b10614c7608e814aa353011c8d4412b8256165c0af531b8abe11b298cc34d022e03140ac52538cfa494a98bc26d07014c560ea9034a62705442395311842208540ea8286a61f05dc0fa530d82a20b02985c34d04f2061c0ea820ea61302d493b53038d8e1b242f3526f8b0a49ba97fc58126050b6e1f682daa59b1c0496652bb8c364aea939c58d24e548ae1b5922aa57f016495f422b8b3208aa949c597252543862ce90e0a04f015c81351cb8072472a3e0c16d0f810a3e0b6828e88770e6c21d52eb8b3a4bfa7e1c3671f854a3e03692ea914700ec45152338c1e4a3a8f8c571246544261fc91f09c4700e4711479186861e4227ec4fd2211414630281909e1706ec785430380c60c0a7f7c33d20a13f967f787710eea3f9238bc2b30e2d134630684d0a367013c8d94f9188423e423ffc04f0ffd4c1e3c08357078e1a7c34785650942179a152c36d207a40dc1525305a45a44641c142a58b3a4bfc0af874f023a143a0f9c2a503e54c0e963860b03224c0608a8158a5ff0db43d04fc38b2a3f0a97ec59506c21d5c9348380a5f70cec1338378a5f33ebc0a18f22a5ef163c2d452f580ce093a891d12302bd4bce0b0865701e54bc62cb812702bd41ee1b3907aa5df16a488c87a08a9f10e42b7854ea5db151c2a283610eae48c43d05167849a094404e91669ed70cf480f446788b6119c2b242db8c3200bc2f7852b0a4a3dac87742d985b60c6416c415d8b36433c0ae471781fa1c5a23bc05708ed4bae20784cc89a3013426852e99c6a06cc71952e79daa3b6c0da8e36a5cb13e43b452e38c661b2a2acc6070ab14b863c992df8b721eba41fc00921a9067641f819ca5bb17bc1fb8138a5b317f401d92d882ff00ec2fe817ea5b701c48b0515d8032457296cd13b213205fa969c63125a54b5e22292d58bde44ea969c6630dd21b32968c403259d42c6858878ea59f118415a52c7808e4b1a966c79325970e443d852c9809e4b0a2d8c7010b614b1e305820b031d4b1625a8c1aa587080c92a471f8c1e1c7a960c88102fd4afe1f79158a57b16740b052bb8bd606f432652b9a07e0df28efc07923bd48962ce9225207244ba95bca8b01ae2b9295ac62f0ca94ace10686aca503012c94052b18c521b2a957c06502714ab637486312191) (q (ReplayFast.packedGroup 6 0xa440ad8a77273a1f6c45a94190e8e2f6429587f70ef550860d1923b00de093a9e9c2910ba24d9a167c2cf19164f4c57e42cf859e1eba7a3cfa71f463ea48768f46a7fb3e8c7a881f11d511d1e1a7932d022e0a12169ca7717520494a0f941928590b3e0ad942105a650e437682cf052a41fc3a3826328610b3e1a7912306e2056ca1082cf27fa4e44a1a543982b65084891837128720cc4a1d42cf8686490c78c88c318f60b3c573543b849a1d1c9a982630c5e18e4a185439869e0b1408994358586056ca1093670e8e08c42e785cb04c61d9ca18cfa7250f3ea47a3c7711f410b4e1a782d302b650841a1912306e250c435986c90d8e4d2c7a3932d0e821ce4981915d22c24a1a9a5cab32696437e92d836d0b3a437a7a3d2251e8d50c61a7815b2842448c1b8943506620acc158943128714b6e12892db049950e6128824d00e21d1c9a982630c5e3aa47a88fa10b8650de0e18e66a86b056c1a7942122460dc43a382631b720cdc0e7889527fa4e44a19815125023aa47a881f11f461bfc7ce543385824c2c0c75431815602d40ac858527f950be30586a8a85b399c9e48f20a8571d7c3d251f38f0a47caa14c24105f9509e3598cf306da496c81c932ea73f126c29b857d076e134a167d037273e0d940a7903d206e4af416780c90126073c1285425a83a01d412554239fca3fa2167c3670b3a4bac167815ea68b1e0c9a2542194ee2f4406a93fb1751507ea0f8b1104d62e1aa0fc26304e22f82a0ec251049618d490750e78afa439aa0dc72d17b150660418b10a247448c0b253ab9cda3b8c0728eaa99eb14ac67a51238726448a7c0c15b17c60d3c05593ab265a041c7c08cfaa82f1c8c3dd53918b0a0d3c9c85415a37e170c0ac465d8e2619743a154138936136c26b85370241504643284eca81f128c2b2540d86760dfaa02c7dd02914cfe38a8742850b4c2c14282c0a2470594891933f01c20e54770539d8b3a0db49ce5189a4864624a02540b9186407a7a3c7591e8e2bba9ced03d206e4e72985c2c10c1e0b1228ec5970a3a4c2a190c7eb06415026161860b26cd501e1a1901ea80b02d434381f4a8071f9c3ee8146a7ff020c5c453fd98e2489456e53f9951a038c60f53f791b61fac97853f186c20dfa9f3c06f02654f86041814c844b0d8c81b8819044a024a891c15b22454f7631b8766a7ab15842ab84d4a247448c12c825b1621448e592826317293e06295814c9eaf1f5407a4f498b2e448a0cbc1971eae3e047384197832e06f40e18f48a77314ac3ee814ca1171b0c84550258b3240929cbc06700d6092a9b9c3310562083a0adc15b02c94dc60728e66a6731d643bd4e5d837a3e825a1d33916a2096c603415b8726056a0cbce53036e39720adc15b0f02065c82a8747032e0dc413b815b069a1ea49b993710f02414c14a81d50b0e2d0c31a920f00324e5c10786a125514e5e14a834d030e0ac495483c6a07717642ef86ca968709dc5a18457019243843ac903aa6e30754317937126a54dce0ea908726e24c345a15371869a45048768187041d065e0ad8197164a0dac3d48b87279e297a0cbc395032d497631a86cca44f3dec1138fa4832f056c3c0834d07121ea49ea819705220cdc92e866f272e3b849139372a4bb0a4471593b92801065e9ea93e726e2065c7bd933324b94e5e3179396a7af18ac9f08766a7ab096c1388c2ea76f07140dc8f8aa73f1acc92d5359a6b21f9a0adc15b0f654dc69128a8c82b70e240ad87b2a617125c89149c786da16749cf925a9117109c04a415b8726056a169c9c7244a246a0adc15b04ee4dc40b8888b05a6069482a87af26164edc9ee42d382b609dc9b8888b069a065490493d727aa172c31c8635034e18bc22b80c9110e03748b0800b20da4cb43d786ff0d3a1d1c1e5842f0a86144487082d327bf1d5c64153d582e20754907935300324f543d753d784ee222c0b881d51236297c55980831cce09c457d93d526a61d6431c8e7c85a70d9495e87e710360db4092808305a634649eb53dda0aa1e0c3c285e696872d0c57d53cd82a2083281dcab3191231ec9a5903aa77b3ca473a813f1e254ede4a680831a314dd61f68e86a6e3056c13b9087261a1ebc48b891b27a94c361b693cc9c570a4417d4b4384e2489a3a3ca5f244a2d0a283c0850a66052a0adc7b307260d34901850711164974148815b164a020c68c930d066e19bc7338e3901ce38aa0adc88b24ba0a440ad807100ea0bfc9b8825b26e9056e1a6888b24ba0a440d6863905fe056c12d8db9066e19bc9ba415b823a1d1c52f836902b61fac46d93bca4bb06540d4807524ba2c945fc8a8d01060494726525da7fa500492e53978caa0d349f85375a67e3b8292ec74724b942a63a182c2911701ac9fb4507869a480c445829105fa0bec9dc90a9164a020c7338d19261a141c715806f01ce38e2854c88b05220bec9dc82fd069a480c9b8825b1b724c3473393dd01ca3aa2283c34d05224e5c9ef9071261a0cdc99690a90ec21d8c097850703ae17449ba50a9869a04d48bd93b7058a061c85453718e9e1d1c8708a5e9117480c9ff888b27fa2c945fc8a8d04e230bc3ac90e101d239d472f8705037639e2445d40528064fe49b88a5f024a3b844458f20a80b50045925403968650060418e66a7ff480c04a93f700d2019c9ff8b2517f2) (ReplayFast.packedGroup 6 0x1b48e354b9a17a057aa5bc59103f2057a9bdc35f26f552d60209102a96752cca5a81b70386397aa5ace55037a3d2aa59cf611f1606d473c54b1a96252cc0db81c31cc552ce72c81bd1e9d52c67bb8e97036a3e62a57c60d0e8552b61988327059139767bd8e5d1ccd52ae03780711c5552a61338a4aa94f15b42b58ae0a92b0cec19e8978971f52545c75365869e41c49b28336a94b03a47464b8f971e096c12c8b04971f2e3c1318b1aa947175c2e58742a15305bc0ba90a8a0bb0cf482e549fa93e528612e826d1499527e540825b14a542a62f285d3215141867b5833d20c13eee82192429d5b3eec75681f11ea952762d590bd02c1526e529826314d5241e48388e72486249aa4cc56d0ad615a466b538582b200942a98104a6173bbc0748e768e270b14389930b27093c467928e6f027e3c42a4bc85d0b595256133825d04da2c02a49cf9f1cce051478643ff8a5e02141ff40f184b203c2817c361205e47aa3a4c5e30ba21d22278c4f1212149368d9924d0e9a11c2a3ac49b0549502e3909474a6d3502c9b453c786ca4f1a820c33d208133ee307874498a7314c67d8c5898a71cbc629541980360034a0c4f6d8b021352778c0671ed93b76005800901b91c6682c87190ac93b5e76e8ed7036e3bc2a3bc59901ae51da82fc35320bd52469cb808aa4eb1f5493a53018b020d4c05f9300820301d4080548f82b24804106542b836e3a3a9a0c3672855460e1b59340a19b43348c1541f86e6507a629c72d18a5523681e92f0a91746fc01f9403802a046a0e9d40302bd02b60e980ad03ed52261bb8164a90f012c106419b82d218940cd5485809245ba112d037044a15347cd51438c6e450aa41c10b0a3552069e08759278f1f9c40d93c6a8ff15cc848547d868251ee397878aa8f31a7498f53c7851a4f1aa3bc6c3230513de2eb84f6a8eb041c15353f786da4fdc8f5519580164652a39c0bf02b14236846866328c151c61aa8336a8df182c35340db803a005c06d546d814a110a67dc73119f51c7638e84a3053950a61b69428a8d70dcc843506b86c241aa252c4a50cd551a62ed85e10d95434681e903721a1411e39985710216411aa33c33928b950ae2ca942a844b0a3411254658fa603d27d2c3931f49518e35c8c1ea8c3172c3665169825245a2a2fc0ab271508963ac8224a88f511c413545d86c20df2a2dc827206e47aaa2cc1270291515e81e9037257a496c0649454a8a340f4a28529381aa4a4aa2ac6b304a9514e31685e69023205c4085451904e4bea8b4c3670ebe45a47e151a782f2469aa27c2ef049551360ea906d2897083ca24c04720a1511e81e92bca88b070c7d0541fa07a40dc9ce833121a14f7e3f19090a6fb12149be53719f02157c89851a79cce469c7a8534b89364d2a868c36d21a14d2e3a7850e85af0a3446a88d7102a206c3e582a705ae05043bd412b86ca04aa943c5cb0e8945d64619090a2470d9c8fb47c7809e1f1a85bc6010e893d1e006801501153aa6109820f1b6f011c8de4bd9838206fc73c43218eb24f7a169ceb11cea0394776428b86c247da0f3cea926e23b820adc6630c6a1b2a0aac1650726079c148815502b642dc1a8941f050a0e540aa815b0522161c157912306e20a2a157c35128120f1a145c15506a2161c0ac815b0e421e4c94093fd17b107be77d8ebd01ca3a320f3c39502aa448c1b88351216e056ca0f8db70b0e0b4c8ba8fa7078e19c4a04828b06620a549a581591d520abc05a8f5103de079c190869f250e41fc7a35287849a4d4c95a8639250d0c8656e8c7106ca0c849e0534b82a24b1c163517582b6055485b839505a6161ca0f912306e20d443c99445050a0cc496d86b322ea4d2c3ac8fa8a88b056494093fc850b054414254438026002406354418b3a0db40af543f86a21cfc2bf83c6a87b00f47b852bd86da4af285bc7a902a904661e08119216d50eea198041058150e61f488a2a86314cc2958cc2a85b175c32a542986fa509e81f93c089e3151c278415582aa1ecaa10c3d70865506e0ed80bb1eb950660638158a7ff02ac9ff4155872a05543d9435b86b640ac3ac92698b3249a25dac3610b320df48168f9a912b22545da415587260552a05c129024a2bd29ffc10702b14f4e35980c9049d4d3629b849b1f030edc85b4b518c0e1aa244ac26316a10b3e03a824e82ab1ecc0aa912306e20b3c57e815b17c60a44a139421273a1f6c5c493ff04c63e0473385c31d51055616788950f5e0d3c14882c502a20554086811322e2448c1b8815b27a64d34a0c86f30686502c131941b237e475c91d541ba75636e41218336a8330a44161816f28420094a0491b303b649fc0529431066d4d360ad941b17b122563d79123069e0dc4167889528320a440ad86f30dda4d343908bd905220d3c985860f0e82044c0a883430522448ca0582632852068c123808b275550a671591d7032d5066148871328524d12a05cb7b2832502a44ad12306e250d4167815b285a2252a1ac17302e20932a16c2910bc617449a6c7470e852256167829102b61d1c8918371059e1c845ec82912842056ca1a800b27220374a16825104c6073c44a8add199e0db42ce8083269950d61a79433021a05540a8802503b649fc0529345066e1d0c303860d286311d4a1682631b7150b65b98f1916d150669ce8a5e97b3))))) (q (q (q (ReplayFast.packedGroup 6 0x450c6978d211a4a0cbc19990fd1a220c141688b192ab6192c3858b44963334ac68a8335065e093468b81bb163156468e483f707f60fa4ac794bb1a41563e307860b0b9617bc1cb82cb234a014403b807900da344468a8d251a5234b4686861b254a34ac32f82272386560469751c382d21c4416885c9238606828e4d58d2392349c1f494baab1b05bc3029452a3930fe41f48335065e380c70695811c3a43f46c0958d241236b416892a51c3247246e1824d03722c6610f8b18a3931c2c8e452a58f0a18cc95286f78dee1b2aac6d581065e0ccc8628304ab17352c8b08d60ab131e1436b86d90d96371aac3cdd52b0b376c3bb8dd2a7a31e143c183a127a1540637986caa85f1e143c0942f0d4e082c2228d0b006a4b528acc4ad099254022c9d0932aed153e1fa861900b244e48ac92ab0b26137cac18d071bba153c18187e10291560e3c19582aac3186476c86d72ac1560e31c8764907b012c41e557faafe36acab88db32b021dc46da55818f0613e2abfc3a10f0a158c2ae855702de1dd46da91430c1e1ddc6d9557d8f064f72abdc3ed1c4513e631b84f90ec955e66f687771bc955de2f783fb23f555d66fe8f0b8eee37d245fcdfd0ee237fa3dfc3fb1bc1028e6df8f0b0c42381c6f880a31ab103de0278335065222fa057c61b00ae05a46dd95711b9255d42f7802f072e223c85292d523f6388c2548d6900960ae408d80f70f7e02bc0a88d3aaae31e0c3c09570aaeb1e042f687770c9a370436b87af0b7236faab9c7830f0237fc3b88dfd2ae30aec67d556f87261db2952c785066a0cbc31980a304961b5245fc8bf254a084a3fec6112ade35143fe8e02aadf03ac6e1556d828a35d2753c7830eca1d9c26f82cd1d4d55ae88080deaad31e04aa987af0b7e3802753cea722ad514e3c287830742514aab3c44522df011c100916eaab31c0caac55658f0a158c2ae85571bde377c1d09142aac71e043b895471bb6131ca515561aaa6374a94dc78125be551a014c0290bd64a6aaafc44f227555762638742aab31e143c09558a5c71e14971555b8f0a1e0436b86d91a525566101942eaaaf38348529108aaab0fd41fd8ddeaaa71e042de87aeaaa355446928df507de3792aa8d5511a360fcc6ef555187d60fe468f53ef8f064fbaaa6d54d1c01553e6d18dd92a921882265c4cb0e8555361fb8de0aa9737c41f68de0aa93373c0328da2aa8f1dd46e955458b961d92aa1c7850f0605bc1cf86110bcd55063c28da31b9a186c33a8ed91bb21b5c971553f9c3e19d46f4553d8b7e1ebaa9dc7751bb954e66fb8de707de349aa9bc5ef0bda37b2a9ac06b238d54ce3069044a89f0ae43a6419d8c360672991c331289d4bde1b0856d2645149e293856925ed54c635d83d4a93b034ca4e552f868619fca8a549d8b2215b4a4e552d805e17d48774db7857636daa95c43d08e554a610091b2a2af189c8ab489b889e00d444d887a830700ec0c1552782f23d42a92c55f0aaa134a28dc59f23c50a062b4858b0502146aa91c12506ca52da946c57b02b141162ba85352089220e94686a70f0a220a8b4c28d22d1511ea23838084d309a4a065323867a4bdc991887e917322e49da55218a4e1cb42b984970b1649244398875099e410c25b878d0f120c5c2238820aa3f2174a8ec5310b595336a66945caa371a3c90a55198d3e1cec1e3551786da47aa882c33906f9036606c91048a3f162c28f85a890b747c4399885aa86b01c488552e186d64bba833c6ff25c10b6e02c82da894b0dac833429b85361292983c587260d459ea1a916683e70cfc0f955158ada42c2801c36120054e661a7938327320b227cac1c103663e52a89ce59298554461b588ecaa1f0d841b58b1aa237163c88d85a8a9ab0e840b894d4aa1b0d0c3c6550b86460bfa03fc17100fd542673681b51ef9541e43990371ef1537e30194deaa0b3de455855038c1a0f2aa80c4c7058953fe1af92f0a9fb01d48bd539581a64e52a7dd3ab01d2039c71654b9a97216aa9e8c63b0bcd3a7ea528fae9c7f0db41ea4e2fa7a238bc71f80eb1d3d4cee235933aa9f30be428554f7838606d47ca41df83be12caa52d4a51df553d67ff94e19d06538474b4e2f81ce03a471754f38abe155426b54f186560c8c16154ef8036003406354ed836606fc73054e582de5392a75c587078d4cfe306933ea9d306f46d053b786c20f529a9d3b71b714cb6198829126a5127e1a7932c8223127c088413d893e04f239cc2950e71539e1fd8ff8a76f34640e28dd49cbb4edc72e54df809247ba7ffd4df1ffe0fbc80654e582e6083aa71d4df1d0653861f68e88a9bf0fd41fd8ff2a937526ca54c26d295153762b6856914694fc619e93f0a9b7182c35754d9823a14429c2c34f27064e649c254d79db2424c96a54d58c761a52a69c36d06293b060f581e91d81534630086050585533e19e833b14f553368169234a9970d8482e54c9a13e1e32427c84f105d4dce1a69372a98f15ac93c49299252099c49b54c586a249ec1e352ef8b1e4bbaa61cf551efe06d473753b7a76e530c0dd8e5ea9874edc73c4e63869e4e6416282c302de4e0a72cd4c31cc606cc72c54c3837e06e47a742938b0a11b2088c29302215306305840c8f7b1d0416147398e721ef2914d2291fb152fe802901307ea3a32a5ec60907654cee304933aa977) (ReplayFast.packedGroup 6 0x385c0d48d8106062104852913b089e05446a241a9aae2386c44585cb0572210c3ad91cf1b5a20d4188830d0da609f41668dc30372216202cd29f0eba14f489b95710912188c01580050aae158426d80591c3635d4711883522724a749554059805e0164ab88623000a17bc5ae888f111a429489c91fb22760c0c9558f1d0ade10e427484e703523424abd8d0310421f6c0a44d099a1235ec410810b10e6169c384c155166906a600281bd038a34c47118d871b6637243ad82e900ea18d4aac85cb035238943848e209a6307140de80051aca359c6b4875b05d201d431a95590b9606a46bc8d770e1346a411a805f005234c229ec75d253e00ac3848ea72ae2188c0028d7f115e474c2f791d909521dc46968b5d111a44e429e4b5d8dae001432681c516b914f631192ab09be14f28ecd1d30dae35fc4579571000a155c2b091e91116136c8ec8b18a3d317bc00285cb0c161d6c3b88d2d1c4236cc8fd90932575474e0158d7f115e55c43118399000a155c2b08e1b1a4e17e438891cf106a474c8ec84db1116172c305875b1c2e36b40b487bb0cbe1bcc70c51d981062d6a8e9c4a9096a20f46ba51cf8bf2001471191fb1aea12a441e4d7f8aba1d3c2b083cd0a2a473a5aec7710e163722384c75d253e1d3c01583cd000a15742b08e0d0a1636ec69287091afe13ac5ae81c51a0f1c2c6e047099bca4a7c36b802b1c1a1d746dd8d25000a341c0de8dab0eb6172c3844d078aba0f343a785610a16188c76c8b5d111a1d7c369885916760ba46d5475d80561d74aa38e0c8ebb1d740158dd48ebb44dc94f802b0eba25262f780050e161bcc6dc93531bb24abc21295351b451d762f786d70c460e640028ed9111e223485291390606341c6be88af1a3200bc95592bf2aee4b5427484e70ade10e441088730b4e1d7437f86f30b72375c6ec89490cbe484289bc02b1d4f1a246f347b58f020e4c2df87b4906f1dc41d788369b7744843b88e129b6b1e1411b925c9adb34a4aac8d16915f010421291369117012c4574837aae2384a384c7710ffa384a1d7c78125bd00ae8ec842311161814002802b0ffa0ebc6f28e130e1235cc90e8dd28e13188c02c8e23106a44e43ab83d2875f00ac4458837108242941d79109028a373490e8d6c875f222c01591d908461d3c30287fd106e210485280051bda376c1d7921d096235ea1d7c02f2a5a0ebc968844523a500ae38491d90846222c30280051b7636d48f48dcb00564b1c0758d4c9b770f343c1855d0ac236ec6f7862b11763a9c6d24db58c0a1c246da91e98c565122753c1b91d4d36d633891d9084615842ab86050ffa134c4458dcb1c2a38a425794490c5236d436d91e8a8931c1432a4db58c9e18bc5be81b91b69505ea0b8834a5a33884707877300551c26384929f8f0254f23fec7830f0248043fe51e9800a37ac7088e1f1c4e00bc2fa88371082429428991cb23b738949008d78a39335dc9008e209a1b087c58e488b911618143828d0d1a5a196c32a84230c5634948e3c7731a5d343630287830f0248048f487fda7aa1d0a002c3e9000a476c3fe8d0d056a55448e390672391474e3c287810df61a9a8e4cd2107de37828e3d1db07d2343415a80050ffa55448338df089f718a427d4d0d8ffa476c00283e91a1a12b4aa890672347158c2ab846f258e11b2833c7810b761c143d74d0d9a1a1ff402590510666487490091709a1b1ff41f483290aae1e0419985610cb63434a2490672346471c26b91d30589471e8ed80050576131c6e78d2107e63802833c7fd07d2196c68692c70ac6155c382846c9a1b158c2ab8d0d236611bc37d84749a1b0cd42b183290aae1a74239870904251ff668691db000a0fa4a9c91b30f8e1ff415a4d0d800a476c68883e91a1a0ad2688d5551a3e0fb468d4d0d800a476c1f48d111a3e0fb46868d1a9a2300141f483fb07ea377c686d1b30f8e1ff698c84ac87bb34841fa8df081ef378470083eb1be100161f480f72976001207bc3dd2b1a0fa407b8de7056a1ff46868d108ffb56343fe4d118ac6155c964952908e5343607b958d07ba379c2ae83a102de155c3c285630c22450c70e8d0d1c1a34443b98e1a9a234804ab64d0d81ee56341ee8de70c220fa412292d123660cd419482130e3f1e0438f40f787ba0ff43c084f92366550c68687712ac655c470480f71c2534362ae83a102de155c3c285630c22450c8d987811c2a382c07bc0f70e3f16e438587ae89f31e0c6f2868909f237ba344c7711b9a55c46f646438ee23892312c65f0db21a22027cde52a6e419c6f44005ab1a349c3218d21009e0f7468d95430aba0e840b785570f0a158c30891431a5e4f4468a83e90c2656346938625112e1b4c3258005253d013e0b783dd1a3618449e88d1502d2550c3198d2b0aba0e842ab87850ac6450c697861307d2013c69092d10c4a34a444c865f10461c44696871f1a312c663b88d2c8c4b550c3198d2b056a11148d981e30c225634693833506524b4412282131a52556c27a43dd87421e1419a85630f0615741978557066605bc1cb91c90bde0fecac893d12286179c30986331632014403b807300da0f74688830504aa343468a8d2f1a560b44113816917ee2fcc0d086bf0eba189258cd1c907f605bcac893d107d20fdc8e38d150f061e141d085e70c6634ac2ae85570ac6)) (q (ReplayFast.packedGroup 6 0x6a4890921d1ab238246b884db08f64b122fcc1690bea0e64032883522721eec3a99156846300a470285931c0e197c23c85f50c0a468c00280110462078c2fc91a91a82113c0328a0710721ae49f945f9802208c40148e050b26381c32f861f08f217d41cc8005066a0ca42ab87810ac2084c6e8921d1b6e35c426d8e09096a388c51a88df282d164e3768785256113f63c28335065e1b2c3688635049508de11b86350da913a63c2878128dd11e60148de085b71e143c0860b04061aba0d4c04110f900ae0148de10352181423c802b0052468c002816f05b612c6ab88dd085b7041c3c287830aae1e042b084db1c12189c25a82db16fe251c33e85e70c9e2df20d4c4790056041c01491a3000a155c3c085610352183c26d8e030c32382425a8b7f16ce19f47a641a98052380c30c84790bea00a48d18399000a1e143c1878102de06a48d484b11a821b6422780651c0e2db44a0893d106a19cc2f387bb0c621d4470541a98c3211e40158029000a1e0c3c08dbf0dbe06a2258c5f50c32193444790a500ca350223cc02b0052468c00287850f061e04702860b0d4e1b5c37c8e030c3206a67a684a9096a1d0c70440598eae2dc2027c3950f6100ae0158029009e380c90e8dd0809f00ac90080290ac2155c02c84d30a2e12a48d18005009e38140d48dbf08f2350425884e888f3113c5ab853b0eda0e446e841a98952145c0278e050c32480470485f9000a1b7c326888f214a01940d4404f800a182c027888b1a42164cab040598056480401491a3079a00143c08e0900b213f46a08479085e188a23cd2011c121e0439484791c091ca630280638f0a1e0403144fda40200a470485f923460f340028785066a1e0c197878102de4b1c70284e91b7e13f43028627085a1ca44aa85e70c5e18a46d4824d1c0e087c59447298a2e1e143c195690c9e179c39689468c4f1e04311cb5b0a9f1cb45b144fd879a0e643c08e03085e186436f8b5b12722d8c5ab864d0e5219dc81944e98052468c1e680050f0246a41008605085e2d8c5ab8687160d016602c802a8963080409d4479889e0b6e5b6872d16cd01660258059005237420d4c1511a81019601a955e809f480470485f900961e143c0860b25861a9c6df86f91c06013c3748e06809f0014957804f1b51018e37c86a6805735c4014c0290a2e137403280290a2e55e401485170ac2155c269806500c600ac1e6800505b613a42588b5b086201040d487770c3235ec1028835227211e2258c4af096234b40d48d7a89d300a427484af1bb513a601485170ac2155c269806300560f340028b5b0862470428b83cd0aba15842868b7909c635f2032c0630052145c01583cd000a15742ab85611bce01942698e1b095e2d6c21891c10a1a36042718b7880cb00ac01485170f061e04307920127aa1d2c15d8dd480c700ac2748de70052145c1e68063086200142ab87810ac213742698e1b198e12bc3b98c411baa387415c80651ae913a603180290a2e0f343c1855d0ac21ddc3ba84dd1a5a38a40de88bb1b650c0e69481c51b89018e014851709ba00a428b802b0aae158426980631baa06a46ba91c102823602031c0290a2e15842ab84d30082001430c953700c637b41818479a2a6475c6c34303800a210485291cb1af606a46ed40638eee00a2027c06b22c500a618180291ba500e623c8820805300a42128039009e0c0c01580050b7217b430c83cd0f021ebc36b870b0dfe1bcc9a9864d111e223485286d31b9a36e468c8dd72af6553c017952d227612ac2a740298f0200141cc80290072013c30c85b900c60c0c01587af12923732031c5ed12722d8c5af856d0b1e16944398875206e410c3d0879d06261e3c36c865f0c9a4e3c447404f80560c0c6ea4039860600ac6ea80390bde17ac02740398606018c44790a509d2376c1818dcd2402183c00287830f021d0c25490ef2aee00e4311406380c613a670984dd8c1e1ff2031c619060600146ed84dd2402183c30c8303005200143c187811bba37346b580390e8612a48778835227213a427e95831afa137c03183d289d318641e68005065e0cccaa48da307a606f426f8d190ed222bc17d44dd8c9a1b5c1d74303860616e4ab740659bce1d746d680650c4e388c41a86d3227213a48ab87b90c62137c70c84dd0ed11d763c1863905d61d9a311c0371a1d13a63c187650ece137c17591571b590c0e014802b079a00143c1855d0ac238346f28e150c3255c4709830309d235cc44585cb0eca45943b344e9879a1e0c2b0855d117636ac0328e23106a1b4c89c87b922ae137c46387691c22137616686c303410c0eab88e131bca383400284e9060613746b986231a490c0e3c1855d0ac20c0c45d8daa8c4700142ab87810ac2480415c884309a6384c29e81bd038a36ac6e08279103914f65b18b5b0e662cb226ecde5000a155c2b0804122420f242698e131b560c0c6b984dd0572500a181c6d7060513a636b8de51c1a00142ab8561086244841e484d31c2636ac0d48d73060712d47a681bb1a0d06a6020805985723d1c08d402980560f343ae853d005238346dd8430805314f43ae802b2ae210940148b191a4d00a694f875d226e55c4311802b000a016444585e90c1606a45ae888f111a429489c91fb060612a441e8d830052054469a41a99116182c2f4802f000a) (q (ReplayFast.packedGroup 6 0x11dc6d28065005e34e4ab392d4875b17ac6d983ad043211da1d6cded1ac20194039883b1a950c0e10c86150db2197cabe90a50bd60c0c38892110e16253a181cdef1ac60194039883b1a9902be0028d17027236840de80ae8573009c00282b91a2e04e495d8da0857355c41d08027000a1e142b1855d0aae05bc1d684470eee0ae48a195810eba36ac95d830309f1111e6968e2925761d746d943ad8eea1c2c41b42b98e3e385213ac189004e1b642f58029000a377c6de8d1f1b9e09d4852888f2576369c3ae957284eb00140328d3f040236dc3a68dfd0572388c6b741a984020a143a641898052018c01a84251bea373c01491210eee37f201ac0410d66001419a832f2a6a440c6d38d5704aa089c60680d51505000604c803500c6026401a8615004e1b642f580050002346c0e2864d111a1b4c0c48da5027237320c4c21f08ed04e62ae85610c76482403c905705d64354859840b0a1d000604c8035004e17ac002889b035209d46858db71a5a0004852888f0cea06243b8875d1a5d00060028e231a1e222c18185130ee20004697813921463452181cd250816563a13ac0050bd6226c12b8671038a19d444790a504ea36dc07483031ac201ccac54303800a00bc96a84450eee388c0a88d730b76102c2454275800a0cd419482132466352c7118d330572210a0d4c1a9000a095c31f93530cea2244406888d113a223c8528099006a185401386d90cbe17ac19a832f0aae1e042b083ad2a5a3d342238d0f0d8a480413a83030816134a13acb7f16b62df43438489279609d20d4c00504ae18fc9a98675111a227444790a5013200d430a80270db2197c19a832f0352111c36283030816349410284af1a1e480469644478432087c8ef8d148353001404c80270db219d444790a5005e4b5401a80e90896111c222888d072e185432f85eb005211e40d485bf091d11e612b8335065e2d64181c6b30d8643141268b1c83531e0424483030b3211fc0d487cd171221e42d54303913a250c3628b730f76086410f858f0b5612648ef88751a0a207a0d4c59908fe214c3e6904310f247c42d58708806b009c2f58029000a377c44d8d3f006a19d444790a51b9e00146db8dfd1c4605446b740358052009c00285eb1bbe226c69f81bb038a369c8db8d1e804f00a40138ddf1bf255646de83031bee11e468f80350376373c6d383c9224222fa01ad2c71a7e00d41818df72ab236f42588dfb000a19d444790a5035112c623c8d1f258e34fcaac8dbd0f021bac27480e71aae52d424187ae88f34b1c69f955901d636f2181d5591b7a4b1c69f86fb27da03ac68f4027ab1a009c70b92c72ab235146e180eb05b7018c69340278f0a009c11bc6332a0108c686292a4804f009caac871f1c1e1ddc26e8e20804f05bc013823127a2182c862840f060508c60c48da1037a018c6b641898376071468a8063881e52ea013c2370312018c6e282312126009a031c0631c3e4b1ca608d4901d634aa031c0050cea223c8528027000a018c0c7818b0c1e38847118d770572375a031c3290aae012c0238158804f001492a8063004e4b5a11bc02902de37a430586892ac906261d080050f0a158c2ae855702de0624118953f0cea182c9e891432a82389cab8864284630e8400287850ac615742ab816f1b8e371430a860b1db2450c36b8dcb25361dd441b4189800a223c85281891b8a4b1c69d803503534b5422286ff09d1062644686d3111e42941d080050f0a158c2ae855702de062470f92c70c1635249e89143006a36c4713919b1b0a43f470882050a26476a0c4c88f214a17bc00286dd03122d84205840f0352182c274942f088a00bc89d41a99c1e08143bb91c88313223c85285ef074200143c283350ac61e0c194855d0aae1e040b781890c6e450c91b860f030e084c710928f1a521ddc8fd8e0f0952102c29e4189911a1b4c0d483a1066a1e0c194855d065e15840b791df0c76482403c93d1246e062486290b30426459c205812f0a1d06a619a83290dfe084c6d7928f043e11dc6944099805237c4ac68e030962017a031c7850f02536a02fce0900571dc43bb8e0b2b023802014c029234600ac23c80631c0608c4704823701320b6c6a080470e9a063c6e882b91ae255ec41a913900be36fc0e281bb0352348202fc00522de356402f8e070dea420216dc029234600ac23c80631c0608c470482370132381430c8399000a0b6c42182b91ba10b6e2f7806521c6113c70485570f0215846b884db096a2f145048cd70cf21c8c434423785b608da04cc1e308f200a40318e030bde001470280991c0e197c36c85931a82113c85080648b2700a40318e030056011c1008dbf038a06ec69084c11b51026601491a3005611e40318e030462382404c8d41040208de6df81c5037634846e881a99b520f248a54099805238140f1847900c6380c2f7802b000a1e1419a8329015600d42278065042620e411b87d11b5206f469081a91ab2026405b42318bde00143c2860f0b2636fc16d91a91c0a35042278065107222642fc81e30c4a381c11b8da9037a08c22fcd2331ba1164e0e282319a4244846e840638052468c30280630c0a11e40158029000a1e1419a8783065e155c2b0816f1c0a164c703861f0cbe08c42f3862b0c5e382c6d485f91a824d241008dbf049a087c0dc8d211ba2) (ReplayFast.packedGroup 6 0x1fe3d985d100220c0c14f807f12e6064c00c8011129a022c0bc808304c6395434cc38f1ca501fe181829f101a1744008819104fa0a7c48d834900460064008801f129a022c04186990b021ccc0a8820d03aa44cc4cb807f04b6034c9734733873e0e943fd84da8d330a7c52286990ba2008c00885e314621d2c08d87331c91203651f8a2101c6246a3fdc5d10bc61ea43a247b990220a8a34cc6990b021ee23e6d04f252d1a660b28107074a0e7c181810b1462136c0aa85d10bc61d14083891b073e0c0c0858a310d32177c2ec85d10bc61ea451d864713f64a0c3e64699820e008c00c80110d320234181810b14621d4c2148537146e1fec4f08393123604d40938f2c8ffb48143bf47fb86061c7e1b0871e8d331a644a647cda7ee28da34cc1070bb2174400885e3073e0e9400f808306060a7c0858a310ea6160426d874506ae05643e686590caa108c34c80c70d361c1c3d4944d168639b23e6c29f0106463c73c47b99462042c1814753873e0e947b6472986ae0562391c33d26fd0b161a282c48e3f0ce4384d45b28b91bde3c0858720b10b1614883070589189e1b5911a88170d8497743ad8c4e102c1d6469987460e7c34c46d58a4a3d0a321c33b26fd0eb62ec83ad0c851a267cb847b1dbd19ce13b90948c870e7c1d086270b7e10aa313c2e313de0e841d2890101aa43843a786270c6b167c28546278eae27da312c92101a6266a311c623142a1a1c4bb46238cfa19fc4b3460f838206cc7cc427584ea3eb22fcc59f0a1913ee1b89148876b11141da417f83d605fa274c1f109d1137623d8a2685c7137417144e9889e259a171c39f074213ec2c982e30e0a13a22dbd497119913a61cf83a109f613a42c944b98ff212e22c9cfff07e60ff41fc8ff489f70b8c27d87050b6e0e841cf85930a7b0fac1f88e8485c70b8c29e45b787420e7ca7044fb873e0e841f485d90ba213eca7186531d2d13ee2e885d907d20e8427d83eb07ee194c74544fb87d20e7c74182e309f612422c9ce7f0a9f0fdc74544fb8a9e0b8c1cf83a12aa213ea2a7c39f0742554429e84fb87460e9427d453d9d1a0e841cf8ff907de4012296c59106ca52e2289d1af2a1913ee2db85b30ac913a61f485d90ba2194a171c2e307420e7c27444f987f64dd2274ce8107d63a1a171c3f905c513761f48478896309cc1c044998a5a16b223cc01900220232225c16b02da203a223c3692939106606a92bc88170e8400c8011073e1224045842c875b174432a430382aa26c2171c3a1073e0fcc7f842db890a4d0a15cc03d269d09d67df84eb1e49091675e806103d23eba11bc2e3229d08c62e585d50d5508162f8864c83530d0c33f856d0f1d067626a921b09ad06260e08f9c82d3198ca3086a6827300ec87740998c6e21c2031d2910003018c04c8e010002550c3e38dd1057638243bb87731c1618ac7014099827200043e38099057648046b581690002106c04a4169828a346209cc09900c600043e382bb1ba5026600091b300c60264308888b0aae158426b905f23d90266031800101321064ac3409980020ca430891b3066a4b3c12282130f020196385953c80c700043e38329066600dc031841722b1018e01b8dd0809f551ca9d8e14806f16f4ab740358b461eba017c421012900a63c0804e804f1e043d7400580da458a000c02901320004002802705b637da013c6052b1a347c21384fb006a37ea002c0010132009c0148005005e377c6fb83970bea18140ce921d2ae235bc6fe8e23106a512430986290c5618bc6fd8dff1b4e197c38881690f7500be000958d1baa00bc04c870b0f6900beac680011baa026400080372b1a370c0178e191bce001419a832f2ae204e470d8dad049a015c10f8621163a1fec2059556806f56346e1807d26a606e409c8dac805f00dc04c4001813200a4000802f1bbe37ac01bc6f325c500be0008099005e00a401b8dcf0f0a018a01bc785006e018e03182371a5500deab880291a3e37f401b8f0a805f000431f80990052001403e802f1bf601940ce9571031237f42ab85611bea10c426984af0de633120cec0291b9d062637983ae80cb00a436b8dcf005255c41d79574805f000404c80270bd60014017957100ca38940c486d70f6906263c081891b6206f495d8777111e3844852840b0a9e54b20c4d20905d61dc471340af837a02ba032c7850c661b54365806504321b5c09c8189038a53a20c4c0052afe02be02b819c805f000404c802f081608c46ec402f800202640178dd900cb1e1431986f6805f0e8400080990f0a1e0c0b7802f0c26179c3079584805f18fc03e9353004e17ac002802f214a223c32686df2b1218dc88a402f8f0a00bc11b8e10805f44240d44001813200040178db90132000401782750312009c68c80af214a01920d4cdcd1ba6376c10292011ad5019601385eb000a0ca41998dcd00ca06a469e40af8db200140b7888f2576368c9e8860f1bb61ddc862840b1ba500be13a8189004e1b642f580050572223c44690a50da602bcab88139005e346c69680651c46342c1818d0e805f55c485280270bd6001401790271b4a36cc0328e231a72359c181c201289d00be01386b3214a00bcab886150bd600141d6844702d206f402b8477033e0b3418144479b4a35440328073107634e2017c5eb000a0cd4197821904aa)))) (q (q (ReplayFast.packedGroup 6 0xebe17183af09d2187c1d6807f011e1ea41d1839f052619c416d88110b12145c30c8a15145918662d6887310ea40f48218419124e15b41a1878e89d30eb403f8a270a62248426ec36d24e511e62b694d2875f1b5c49782e3811e0b8c1d780ab08f2259426e83ad2a3a01fa26ec8790faa49dc49d447988f20b8c2ec85d10ca6210223cc08f05c60ebc00c84cc875f0e8c1cf846f113a11c2171c08f07460e7c14982e308f21be442042e3875a01fc04787a907460e7c4b28a030b1e15b41a182930ce242c2048c56d0b55023e17183a1003200441cf809109ba40247fe808f1d220fbc1d744dd89ba177c2e892a089bb177c2e884dd0d5e1ea435544dd81220b8c1d0839f20123ff480d83ed075f27ac4b28011003e031c8bf409185c6137404887a913220eba048c4dd05c6006400880910c31137617185d90ba219621d7c96513d61a044ff42e38ba20044171818f00c10b8e1d782e311be13a426e901d0c4625dc35c896a8c47004400f81f1018e3afa26ec4e905c6237c26e8623072a3ed2311c1eb0dbe25da26ec4e907420e7c1d7842f05c61b644bb81f103d60e547558fab2342137477144e98bbe174417186ab07263f62223c1f103d23eca1d7c5d105c6176432a42e3875a01fc1f488df0bbe17441d08011073e007c3d486af018e0ebc216842f0a2e063c03082e30e0e111c7498e6d1c5a3a0474885f51135111e0df83931f390ebe008801901150b8e2c7894085b70eb403f85df0ba21e041d782e30d5e0b6c2988e0e85b70b6c27482e391be0eb403f82db088e0ebc171832f0aae0e7c1d1846d08de187c3c089ef140615b4338896506861e3c4619037094a261413d8335142e094230fc3a100320e7c2e1842c888f155c3c085df0ba21aa493e862285b70ebc1718781075a01fc16d8703091e0e8c1cf87810bbe174416d86a90aae11d40558445075a28841d7807f074a4a9c03e883902a220dc26a84470ad216ac4398879206e1f5407a80ef04ae189430f86db133520e650b8335065e237c00884c104a91c0e4b2883914050b6e50b8335065e237c16d827b04a10b6e51083af05c61e0437f870b0e06240451882db13ee25644c4822b134125664b38959146f10e451ac36b0d86035c81249898d0e08ac4c44a3192ca27bc115898494431c1451044af800212ba510c781140d12be6ca8d8f095e3672503c3ad0f5d20e62c7952f13fd0ebe50b83ae8c3f000446f83a1073e37146fc8e1f1b3237a470b86dd0382187c01d85fd07da477230cc9eb12ca1a1c50143af940e0eb41d7848f075a01fc3c083af1072177c2e886af11be281c28b8001066a0cbc1cf86d70e06419c3858251120227dc2c685a510e6214430c861f08f6353c6aa8d53144207ac51846198002237c1cf8deb1b3638646e383ed0c3207ac2f78a31a8ee2562480c8df066a0cbc1288e1f1aba371423d8223131d1c0e1d08a311bf10ebe1d08a071202355c3818df9075e28c638583a1000236446ab88df1bf60cd419782511b7a07ac11189589203281c48083af074a237c1d1855d0aae357c30f839f1aaa1114510c6d70002353c833870b1ab6354c1f685ee92030e8c1d08a070a2e155c3c083ad00fe00641cf870308ea2404516896b0b1e15b42d28875208606a4513848513de419c266891a92030e8c1cf85570e0611d450383af073e237c23d8deb0032121448083ef099a34aa480c0d512011c0e1d088df140e0cd419787810bbe17441cf86a90df61c0c242825108f2246c4f780d71309281e28b85570f020eb403f88df07420e8c1cf8a0708da19c47038df1142e356423d8a2d12d6163c50a4a178032007c06e4a158ada0d0c504c8c50f1d281e3c085df0ba21abc70284e98022007c0638001073e01846f084e91a8127ee000806103d636fa4fbca2d140e1a1c4b546238bbe1e042e886af0c46381249ec3351279274e23d8d5893630184a769508932f06fc0d981c11cc925267a58f5103723952479cf7b036e3e8246fc8df11c701fc1d6c5bd0759237e46f894911c615ac4d889d291c7237c359899691bf163c4a4903b0d661ba43d4883907aa16ac1b6836710e621d481b904313ee238c46f892711ee424482a88f293ef163c4cd49e1810638f246fc83911bd26c6359858f06c21e8ca8f88da9337496ca8887a291bf237c2d54997a76e38fc47e44cb89960b024c8c479108125ce7ab887881230244420495186ce0f524a6c26302f23a8a4a4d03b07460e7c4a486e905252526379903a8bdf17bc01d81c123b922762ef85d1113a1aaa4a3c58d0b4d188e3118a4912fa1a0450b4941925625048938954888f111c488492f8bb217441d0801900220e7c497494384d61b8249ec001041d24be32a92a292373444a9c48e3907222fc46f88370b55237e4398875206e410c92d8906917f000419a832904ee083a223c991088e28d2457c27709f522762c186a891230cf48924859a07e4a5a429c0d5145921061d0839f108247841f683f587ea3a02420c3a1073e3fc427c9006907b148409394b686070fa4181418983123f5a41dd02910e920e62b6856b142d20de2c68591121920462c29058901f0e7c1d2857d09b5203685e951c8ff717642e880190022022c32a94b3125e238c9f289508e9700048d8407f901a01fc399c7a902c90c0e2a182e2832705343ee882b06f9) (ReplayFast.packedGroup 6 0x7ac0f48d4681471fbc36980a31b5205c49e8860d0dbd028e02b80a28273048469080eb1a8100ee000833506520834090893c805703dc701821704ae00043c2878100c2378401d85fd038205a470386150dba11b401586750bde223c22290a50fe21abc09c81810c0e12a46638e088057095c0008061038205a4703846d1bc2552c1fd8d2100da00ac8ea85f48057000403085fd00761e143c187810fea438c0158e090c0e1d0c35784a9076911b600080610382378401d8257066a0ca40f1820d10d61fc444786752a960fec2ef8d2082d3378400080610f0a1e0437484fd1a420fec0b481e30d5a42345a884450432382445188350da611dc236416987f61ba4000806100761e143c092d910d611143f781690d4e1b4c10c860708ee1b7e704846d8ee211b227ec4fd00020cd42b183290aae1e0423792b289fb133403384fc842f095c07b8001066a0ca410782171b1e379c6f481eb03822c1c6f380372a99085e70282ed042e185c30d846d9c161d746d442ed81ee380a10bc5570ac611b4000833504ae0ca410782172a960fec0308d21038201b4176844f0beb13346a042ed84ae27ec5844217800201840bfc6df0bea00ec0f5821681ef00440008785066a1e0c19482ed02e218bc2f3865b23f2467c30186ed0e0a1c1c10780f71b7e378400885570ac611b43c1878502e2179c2f4875d1c0a382470587111c0e00040308167072e197c30e87bb112e1fbc43d817f1a8206fc8d08d208f6b07b469b40f78cb61c143838dbf00220bb4317865b0e0e0cd4376832f04a2442c0358705218a1e0c3c281710bce180c8cf875d006e0cd4197825101ee529431187b5037e471c69647b580020182311ca55163a0eb45ac42ed85da234c311862d006e196c8fc919f0e0e36fc906915b095f0cd4197824d00020ca41078de11c0e12bc70083f91a4112be3fd84af03d61ed46868dae895f15842ab84d300023624257821f181d1fee2b0855709a62c1c5de87b5095d0bb601b82ec8f6b06cc0df8d148e9300046d08d8b036a345a311c7050f690bb617686db0c451bde37b86c30d7230aa37bcc1d0d7633b236dc5610aba142c000833506520cbc32d86ed0df21c14383824d041e36fc6d486db0dee1d2410f8b1d16420f3c59147498002366c0f58e1e8def00040d980608db7000436d81b31b2a366c6cf84e1043e2e4a36dcb0b160e0f3c587462380020cd4194832f1b22369c32d86ed0df21c1c1268dfb041e37e46de821f03d606cc58045e387261ec2176c55d0ac24fbc2f182ed006e14322f1c7830c561d922efc06d0999132e000878306521e041998601099642da2ecc49b0a6a134a2e8c15909aa135c024860d08ba0f0a2d2d0f5207e460a297c331064e0b02130c26104de2f22293c0110c164aa2232c00d232d0eb625290390f290e960b385fd007648e2147c28f012500e62ca84970ad21694439903710be1e843ce84ed063a00e2008c8e30a62004216dc5a30f6500462d682db10e640f400842dba5ee16b41d6878110e640dc1b08f7910fe1f3c81e8381074a4bec13682db126a415449543ad90fe1f3c1c0826d12a90e961b0887f0f9e0e041be826d067224ca008c01111fa10644ed43a386c2163c2b6889087430db4978852124e10e7e12f807f86d6457a008c3ad00fe14c400885ac80470dbc0114303860e43e2171c58f2455089e1b59530803f0dc413b908680333bac7c182271f8d0046439903d206e004446f8019003e037422b82db85b624348c1898e85b7106425288ec811f163c2d54023860e484a008c303075a1ea41d283490606161c00883c705b61d241d1839f08ea008c18382910509008e18186f7075a1ea416d82e28023023c18185870f520b6c1a48023002211940ac811b0f260e541c483930a4d0b8e03f83a10a2e16b443990370db60b8a293c8df0bb2174400c8011031e5024996829121821fea181c3ad00fe281c16d94dd011e0c0c2938875208614bc242890729ba14c4a69862310a60d0c921901f141514be4b28a03280e27ca293c5ab0a4e164448843a5891e023a16dc52f0bbe0b6c2c090590022007c063849f075a023c2e885e3073e0e9424585a10a6e1d14269475386da4bc22efc52f011e0eb43d4848e874317642f18767074114be04783ad0a5e12442ef82db0b0241641d683a3073e0e942d085372506134c0a88793212d177e2978581075a01fc2ef85d107460e7c354847502a2203c3a987210a2e20e494185ad10e621d481e9043108215b441b878d11ce25ac18992729083249c5169293147120e604783ad092114be04783ad00fe1ea424288410a2e20e429748418f5216042e885e3073e0e9426984d5022e1d1241cc5ad10ea410c41b892709ba28b241bc58107460e7c1d2856d068654343c787210ce24c9426d452f91ce25944b5836d0a5e49ca408c56d2a191c0e041826325e50e861d08023003204cc28885a08db701fc29885ad10e640dc36d85691ef226fc98288f68db73de44e046ab872a18961c98fa08c4703544b5461f9ede23cc0e081b31f1518667bc911924910ebe069929885c73de44e5408f85c624bc04783af05c60eb403f83a3073e1ea44be856d0b1e1614149846f0ce2187c28b85a924f221d44af9043212244f44ae87210e5a0a44183917112dd0ebe04783a3073e0ebc274c58508dd)) (q (ReplayFast.packedGroup 6 0x19d636d8c63156a0d7c33a86db18c64c5c5a246db956a058c6448c7d0da7203420c46cf883242f41c146af8b1617ba356c59127291a5619e92228ceb209c9d28c7c8c470d5c2c3811524d5149e0ea824b20da149c106462184ce4fc230ac6b308ad036606c87948a3b049c28e419f805a06d402b92c1033d17d603983e08bdf15a42d4446f87760304237415d81aa10e40ae422f8b3e08ba1e8c04926760f2c30683c6814319940508442802300441e845ed8022398a2f3c0112731177e00894c48b7300449c2455780224d9227ec0112705133600893628997004488844af80224db223cc01122cd11de00892a888eb004491b446d80224c1a1eec01126050ed600886948747004493d4391802242ea0ebc01103ad0dee008915082d3004489540f18022179a012c0110049013e86a85d5088500ce0208190805713248944029899243da001c0031ba2013c0018029005600cc1c8816906f603c2102c56d0b1e4bbc2d48313299103c66e683fb012a3462019c003005600a40b4804f01e2000c015802902d21e045b1804f0a2e0cbc199856d00661d3c17e9279167500ce001802b005205a42c7804f0a2e1e045b1856d0b5221cc81b8033066a0cbc970879d28aa2c72019c003005600a40b4804f0a2e1e045b1803304ae08145af83a3072a2d1a102c5bd009d00ce001802b005205a4000878116c6013c28b8335065200cc1068b0701ee0d0c338806501e316f45af40658ada163c504403382a200ac0148003000203240b4804f0a2e0cd43c18329065e1e0419982c1165a04e43a295530c0e083c58380f7015600cc2dc86f316be09340788b1c8067000c0158029000205a4199832905822cb409c87810f061d143038335041e06045834029805200ac31f8003012a4d4c01982050c4500ce01590c50f0200cc04a806507b900ce015804f0ac6155c1da806b2aa600cc2dc86ff099a0234021847509150ed6001802b218a18fc9a983dd12360dee01d804f0b72145c001800106521e04199955306f61bfc161846d02722ce45818b3501ee163c2319127165d0816001802b009e431428b863f00020cd4194832f06660e44aa9809526a60ed41ee891b0b721bcc1bd825105860324102813908db13242a142058f0208121dac011000600ac02783910c7e000404a935302e2145c3c2878306521e041998b630b7a2d7c2b6858f24f216a459d8875034a410c2f39091165a1ef42a1403380d6431431f86cf00650e462de83950ed90bb62b8885a840b2ce45278479166905fe02183c4815f40dc252404f815e00ac001817f0f0615742b088bb009d05fe86280af8056000c04a80af1ba60ff468c40af805200ac0018001012a1e041948333009e56140bf80af03871ec40b187ae82ff3d9c1609180815f1b5c02780011ba636346dc8d191b4637342f880af0c36015c96e817f043237649698dd68053000c014870b1ba105a60008d8d036e368a015c02b02d21c1c01441698056000c04a816920ce37420b4c0030f021e0c0e190b702d2180c2ff865b0dda1c146dc8205218a12ba102c001066a0ca410787830aba1584aa88205117636fc2b0855709a600049688d8d0f0207ac5cc8cc71bb508162578dbe82d300443c2878302d1070e00880010f0a1e0c194833305865344265816982d2514c2f3862f0c561b6c6e741698bb6196209cc0011b1a376c1508d6a80bf17fc02f40f7800205a46c58d3b03e2371205bcae1068629ba051c62f27b1017e37c86a880573754001c02b0005014e00081c103763622015c3930b7e1db2001c00100060bb401585f10bd602dc6c592cd1b3100ae05180030056017c17681bd027236a41668001038603dc447888d0fe244e41c9820500a6367a102c0012afa1da426f91571b22014e016805281ef186c3c080f70c99070e01582ed014606f43ac8138837b00040de81c31b1104e605182ed00be000c015813900021e041da8dc71b3636c41c8861b00ae067c36987b1111a1b5c10243b581460bb402f8003000211b402b83b500c111b60158da8876b18540cf86d3111a1e0410280f78dae4b2c6df40a3812a348202fc0f71c06028c04a805f06f61efc690405f80be0f72051c09501450dee3c187810c1a557209ccdbf0f020e4437a87b0816f00042f885ed1b39028e69083fd1c0100de03691d08057000c07b802b006e1bd46da40379b8600dc6e087750eba372a015c0031b7e00ac36b8781259500ae07b8e0301ee000c6df90c5072200ac00080611be2381c09c81c31a4250f405b89d3014504e65ac86c308f62c7411a8d58816f01ac4428235215d028e00083350ac60ca42ab8781198232fc64787012716416c1b0847317760dec65a8fbb105100ae01590c50067552c701402ba18a44741ee8e02800703dc3c2878104ae00ac01d80a3008604e430481211b261aa422286e91ee235040008e0700c208747018da923aa1fcc3e887ef0da607a40198621000602da10ec1c1036636b209cc02b0146095c01d8335065e04e403580671b52092c6ac821d0302085e5c880d514c904e601586cf0147095c015803b01ee0004051813900c2380c1ee81c1160d04e60008139024201840f48d408273095c0c040a384ae03dc0158139014606064fd8e0481470f3412b80011c06018469081c1005a028c4354169800205a43da8d9882d3) (q (ReplayFast.packedGroup 6 0x51e2010c35902e605d441b838700420e244674021868e095ca72867102e605bc10680c5058200844ce897f130e0d042b9878f119a21740b1808f1329008601084770ba605c42f2816301b61d1410d821f122e20d40698d608437086c1108d50843f174c2f086a704b624fc0b88222804317842e986a702e2005c01081630266036c150821f137627141b58222843f17842e986a702e20d8c10f8903122e088e2b58222843f04940b880d3138e087c76542a1933a261c4c082a1132a23ac2b9852c8583095c0b9816f068e08340a8839305810e1e1ac8257070e0d4ca724387906e0d6444d869b04ba0e1c4cc48cf8f0251c234dc6710d361a74467825d130d233e1b0825d133a0cf42b9928a913720dc4c1825b126d088e1ea821f04461bfc76f483780320d642f085d302e205cc00b816f003a095c1a994e5041a031435386e901ba093a1acc25702720d623fac89b252d1fc695e822324b51fbe36e86d90d291e5e2ed85d30ca91b360b8816f036725240d981bf1cbd114641b813886eb0dd406b80d511d50dd64c580d3121100663c0837506aa41c41c48018870f09cc12f898286eb1e5c00c83870271006600c816486b324a4136826312c100663d388cf0f2e00641b983590cea489448e435986b209cc1c08827207a40dc46987ef244a2422150c8eb024a260200cc8cf0f2e0d6422882730702209c81b80190e9e4bac92588ea8033233c1bb879706b211441ba817100320a841804451923a26642ce87f1057b097427d42a184e60e044139037207a04748fb94411211006646783770bc2176c36680db00320d5c2bc85d302e2005c0b78451050e0af40ac85c30caa1e4c2df94e511ce0a840cb89450d7a1fd2228c8cf06ee0c4200cc8cf06ee0a1c2f085db0d9a233c1ab879702e205d40b788e301b600643a782e7058623b4475897f25d60ce422848ed84ba489c770401981b6233c2f085db0d9a05c42de88e704ba0064476891d0fe2511a476c6bb1f8a1dcc7de48e791d62664071898a91c7233c1bb83750f2d233e3d587a70f2e0d6447c9225119e0dcc4db48df86e60c12158c17102e60ac2469d32f05162472467c98313c64f3c47c48bb8d5a034c18f48a381a613ea160c17502de0d34160489d82ea05bc8dd489b904e40f481b887e912f06dc68a47cd867a1f348484891a13e147a446c591225d2216298927890ff4af49e9925a90f7164404847fb8ef648141c047298a5625b2354c34f2519181e298856d128d15762cc906a88a340b4a2e42d18b0e1ca2150c7fb13c609ac4b0421d9f4e3d441508f0c83d33ea479082d11ef504e61c4813883031214998413988a2000c3548181043a15743c08561027221ec41a856d0e5e23bc298858f27ee16a44d588730a6e0a9209cc607043a174c2f284510f021d140b8816f1b3a36cc6e481e903660e4c6a58151027224c2354c45103021e0452089230a620db49398a288303181c2e984510f0217843d686a90b7e0602303c16f043a174c2f284510f021d143038d9d1b9205c494a8db2843b1144194878102ea05bc1c982c1022e42a2029c17102de014c6e18d8b036e3682029c17102de014c10e8d9690f721ec4d98731146521ee397872d135121ae0dd8e5a90b73d3c0dd8f7690a73d8c7d181e91d6521064a488399cce06d47bd483782e605d41a38336906b26b43978a40901f209c2cf94748ff7099c13989748feb25d4511822b13311fbe0b88173002e0074a3480dd04aa0dcc3f788f48fe74cbc51447f181a626623f7c9c901c626f20a3c07d028d1f467c0815122611eee1b087bb23e11ef6a28932e8f77233c3e791048f2f1e041ab90708cc7167436f460792b61cbc4bc45ed92621cbc4a944fba6f60e02266c0d3288d12ae19182fa88ef0dbc228c34920e10ac61b9825484170dcc0ea825106a60cdc14b82990a4e02e405f8024830b4eaca7d8e3d01d63a7207bc185018a075407b9055030a0dc4829820b206a011c1a29071030e4d149c9847907ba4dcc15885a30f76123c05c85ed272e4ef403a888709f5082e0c2837103aa1eec96d820b058e181c3c986630dd20314353438384a211dc12542b182c605520c2c0f720aa0dc40ea83450f76211410686710f7a507406481850562145c2de84cd0f521a740aa838329a6159c0ac438387062b84a638ab6870715b493c856d155a2aac2c78065070610e418b8875225a212c821849f08a21e242558aae899b03dc82a81d506e21ef4a0e84cd268e17544228345041a182c3dd87968f7f1a943d744cd908a1f4400f4185830a182c1b891b9003e198c31484cc856303dc1b8834503aa083482982b1108a1eec8bb86ff0f7d1ef642287bd0fa3198c37483450f7621140ea820d0c161e5e82f86a70f2e05623dfc5bf20be123a3dec45700e2007a3ddc1d501ee0d141b8815126ee0cda3dac53d1cfd1aae3da86ab286e3d423dacbd91ec2071472a47418a6652fa07bc345066600041608335279a03dc2df8dd081ef0d141998001058205441a2833300020b0408983450666000416187830f0203dc24f874281ef0dc41a2833300020b0c19a94d10e82181c07b9491066a4d4c5868b111496163c92490d110e51e760008335127a083437484788f2b4ae40af476d8aea0edc855853b0abe13523aec571103d1b7e1af825d267a4e5236dc1dd2a35) (ReplayFast.packedGroup 6 0x17962ce85e48edb045c82245e582c61792277c3990a4a219427745e58eda240c1af833d0f2a053c48385e50ae60e6c1ce875d20860d7c08e812710c2209c81e932f206e16f450c833d107220bc50e490790522182481c14f073a0e6c48190430eba17944ee8573022e27444d18341105e4fdc4ef482f876e176439081510f1619c48c6476d829e0e741cd882f06da1db440f89038fca10644ec476d8af616f42b9857113a227743b6938d118652344ef482f905e053c1ce839b104223e64138860905f15c4417886111f2209a417c5730af60d7c2de882f0fd6057c978811d10c2209c81b8839271a4cbc50e482f905e2182480c35f0f291db64ee876d13a2120c1db8f81018a13642af89630e424e041a1937891f340f420c8a189073283441c92348edb27743b689d090c30cf494b44ef829e0e741cd85970a4a207c43084ee91e709cc15848ef872e0e743968571228e3daa432c5df10ca545a25bc72d0ae212da277c39d0732049c27744bf868a455225ec4bd0a8e12fa472c8e501ae034c57448e598420354547485b82a2521c08d460f8c1e216a466c62f003121c6390877e8fe316b43eb92768f2f50fc39f935a8e9309bc1c0472983aa0c9414b820f05ba011c00b471985d20bac2ad46e3a07a40dc3f846a788ea152451a468f83aa0d3413c820d0002414c9bb928d02c9179e2b9808e8bcb0e6c1ce881e8bbf151c2a2875709d9176e34780188ba714a48f882ed119a152c42e92488b7315e41e344479d82111a2abc649010609c48f286e3029603cc0e681cb0efe1df432f86b700b617ec8e144fd84d622b440187d50c92020c93b91e503e307c40e6447586d61b0c1ea446d8ad6023a228c4e509c23c9a1eec15518850ed673b81b51ebd0e8e02590508723075412a4385865641ca048c58f01210ac633e82b084173c9c79784e11e55003e007820a8133003c04c4011801e0042115c00f0bcd05d600785de82e7003c2dc4171801e1c620b7c00f09f904e6007847481e3003c23640ed801e0f72029c00f0769009600783a28043003c1c8401d801e21c200cc00f01e1005e012800f803205bc010817101da003c00b808b032e1e5c47787a708a20064029816f004205c4076800f002e022c0cb83110bb6174c32c91f90f2e17940ba88e5069e00740a882c902721d0a00ec00f002e006404588e5070a176c228816f004205c4076819723f205cc0298311206a1d24353801d0aae127c1b9822b0e5123be228805302c92396228805323991a9e2288053061d11460078017003203b404586a6870b00640b8816f1cb2239209cc16f01da05cc81a800f003a127c47580c680a7006407685db02720d1c1c294e523f2014a1c2c0ed070a1142475c1810abe3e02472c01901da05c40b794c283734ba40dc81bf1da523860a081451c951fce2cf90b2803300644a988e10fe624dc1af833d00420dfc413903d265e25123f9c95301da04e40b987f30156058c062894b11d6008404788bb10e624b41b890d08fe703b40b9816f23fe04e2331d12f207e40aa158c5730d2903b63f988e5067a03b412b817102e6005c00e836101ba0dfc41382b11212515c1b988f31379133634291ac85631fcc19e825706c20dfc4139037207a03b4266827b001e005c2cc932f0f46238435982b101160c3c33148e581da133413d89d7126e05c4007801702de007406e88f9011603540418e331c6a06dc3838e40913b1bd412a47f381da133413d801913ce0d8412b827912f25034413903d0fe6248a2f6c5912a5d13361ca80190f610dd606a859b09f503b61ca80190f620dd413e8257099a0d4c49b898302e605bc47c80d323061fa43ea808328be03b2266c01904ae17b44ce84cd124517b600c837504fa0d8412b800f002e239404589010ae6532c34a87210ce223bc0a8889d0bda0c443314901920616944c348eb8ada283a472c0c50d3a23ba331c17102de1c1ca594375872a00641ba896111ca25e21bac01904ae08ae115898311d616741ba84fa845708ac4f38923292a198a115c9010456169448449018456275a472c9570b4a239247ec5910dbd23de397905c91eb166c06a904091e750a448448ef82e605bc1a9821491db126c29a850e9073167c9a546a782e205bc4a486a71071239e90494f891c7160c1e348d3a63e19c4a8a42f585ea0bbc19b45598f26156244dc29724bd20de308888a85bb09e4836420986ae53aa0fec20903fa0bda082c2e905ba041241ac2110f8e11c20c4c18900c11d161d68b1e8da73c5409f8e768d9b0dcc19882990705111e2238eaa8d4f095c36641818afa0602237c58508dd1a6e19c937e8a7b0fcc29e466b86564c8a311c03f23ad08be29a822e86070dbc18145d98aea17622fec5832a31060e2fe818285430cb415040a188be0282019c60500651786194893c8a5b1a4c99344af8002344a23bc0011b2d0e1e1a9948e850b0d3c142436586ca52021acd54324310a8619a84ae82d3168c0b2821f0ad21ea40b48b7d01c62dba0b4c6d3043e0a841a585672a32188c00c85452a3a21cc81e9037225e1ab459e8b21257a510492d92eb01920474359874f28361b6c7a981a3034a00940b4829b01e10b0614c866a854315ac3698b6484470d5c15686a5018a417c900931084430d7c97d421f8ada298c1b68b77043714c493940db83aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xebe1d68cea83a307443d7428f95f234040718cee83cb2be461693e51a0107461ca80e503a2086436b81e5075e0db41478137102220ec2b68343218e04944e1853124e6446c97780650ea21d5433c84cc851f0db40a7837104321b5c166880f10aa15b41a1853110f649cca5b911b25de01944398875023e1d443aa867921a2410c36281cf21220a3c44f485586da14c49398cee901f2f7c407887b060e1ef6a0f8872875f163c57c8a750dc614c42b683430b5249e4276887515622bb48218307075d079636b81e50f7a204441d922501ca0d0c2b6836d138614c418a911b25de49cc032861d0ea219e43429211113e443a41dd225190d20469128ba68f7b163c3de83070522507c3a388730a6249242d4856d19ed1ef64078263170a2ccc10f87bc901f2f7c5cf880b8ada1ef641d887a875f0a448b887211021079653a826314b907460e88a8b185a14c4912836d0ada21eca5b92ef17ee21d408e874f2086008c8488bea83a307940e881370ed20e4c7908fa90452460c092903d0fda321a114c759156107461b583af03a207941c987bd2306034c3f490e11dc2202c3a78889276208a23dec1e51b720dbc1b583af0b1e2be4371853124c20d0c25f8f9f15b601949a8853f0a8219c40c046e395f22a7c298856d09dd0ebe5ef8531075e29d20f2c0e50f7a053c1b686e3132630b45c9887b0a6215b41a1887310ea52dc88d92ef00ca410c08f861d0ea219e40f286852122212404992250f811b8e12c86e317be1fb6439887a8f7b29d412c8a8a8607008ca7e83028243048426c472982721ca23d9d3c7225d17be188830089df231484844eda03e427c924439d867a3e6c81693ba873707541b99055261a4d142f081a50271071e0bc81c70ee2495c9ff81f2872f0cb49ce4317860e03da072c4ef02ca13bc18b891901ca290c1b6885481cb0c5c2778919062e13bc07287870f6614cc4fc852b145e1ebc1cb839302aa26bc1cd84ed090a0edc7e4439ba2ea053c1ce839b11611796055810705a116362e8856489a30d7c3de44b989ca3fda25bc62b08ff0e6432a43ff8176030400b43998c0217fc10443178a62039626885e50bde203c2b6858f073a0e6c2c6912d0ada0c5c2d4887520861e343908879108e133c4398851072e0e6407283ff11fe11fc25b890e88ff160424d87ec81cb0e5c1cc8107097205441ff890f11fe14dc6f18d4310ae242c072847e901f24542b6858c8bdf17942f7889111f616b443988510f52247c407890a91f71ea41b6858f0b1a49cc51285ad27ca21cc43c898d207a40dc95e87a301921acc22b896911df13f40b44891924a0db448245ef89de059225cc397073a15a425c85ee90cf126c2c088670e7e50fc08b849f0242136a2f2c4ef123213bc1b685e5143d21563d48a3d10aa287a25ec3390e6212f41be486d85a2161ca09820890cf161c24d873f022e1fb629b84d68b1b0e741cd814f0b2244b223fc3990736163423f4795a616524a276c4ef0ada15cc50844d189da13422efc56d11224242276c3990f2a177c84d88770b5913462ca84ef073a0e643ab84ed10ce1fb43a9891887a30d5c2c383d105a2013426883cb0c120822417c339105d215e42b8df3083e347242bc4050812348a3cac795063a215a3cac39d07320e6c2ca875710d913be2de84ee896f0e5c1ce84b689df13bc3ca88fb11de2762277c90d09dd23be1b685e489df1eb427789fd0b7e14cc477490d923613bc47f80e313d923be042890c909f04c418044bd909e12f23cac795123a13bc47789ec8f2b16f4277891d13fa247427783610f2a27d42cf87a714020cf4830837d13e2209c24d82a511fd24762de891b8a66021427785bf121923b62cf88ec922f1cfc156490d872e0e64486491180061592486ce8d200a3dcc7fc4909a3260f842e580090785241e1e185d8920b24942f28a2a920718dc16548f1801246922f2c0d50bc922c62ce882090cb02140c947df8ce21c84104450787021f7c283482f8216064a412c82511611e56292886489df1e54277882f124a242c47787a7123d23be1b0885490cb0d8442bc39d073216543ab941123d520be41785170a761e5447784ef121d21568fb8855101d20be41787950e130d8419e8708905f13bc48a879506c220bc3ca84ef20c2243a417c79506c20cf442b857306fa20a4821849b0f2a0cf42778905105e3e0242bc79506c20cf4277837d1052410c3c68721208a424408b88f090731c843c7867126c11e560b18794901f16641cc839b0d7211f23cac4ef11f517961cc839b0b36433c0b044ef8bca1e9c3d5836d073613bc06a879513ca4cbc81e8827262e253a3cac6b9204913be2f287a7144a4f944c687ab13b209cc277880f0b3a0db42de85b527ee0e0450e882709f60a9481e90370192157c251815f25d6506c237811d0e9e4e8400b44ef8bca1e9c2778794901f17943d384ef09061e5650280e3142513be2f287a70b3a0e641cd879509de11fc42b87ed25791e5606a84ef944a17942de84ef0f562762277c2730f2a15bc50c84ef0702203c50e47958b3a053c1ce839b10424eba2f2c5e5145617943ca89e90f5a038c52347958bca0db41bb8795207a1fac41388db220a496c4da86b314561ae41d68a47133e48941c09297139a095c19d837312f61a3c0ea92da8f2b17941b6932f1455) (ReplayFast.packedGroup 6 0xe7c5454559970629749f28b228aaf14c467a4025812205943d38024838f069446f40b1816a02c2012c02501221f642ac8af706be155c81e882725f6088c5ee405989060edc29d842c804b1564048816504e61f641b083570af221a41c08827105220b481e9037118a234c4038815100620ec14588b10d661bdca23944125d61b6c064811d0e9e506c7a981950346069402c8025038e312a434c22301211fb61ab82ad018a1a942df926e8fb31f644348ced15ee03543f6944690d321a466680e315b521a63ec836104e60e044139037051622c450d88689143035427d488983463d4a090d43f0e7e127c08b85bd024121a62ce8381288e209c41680cf019640f481b87d5115a51043d192eb0c82047c35b86b50ea2215c3e18081016603d23ecccaf193e2b0465380d50b36106435c90cc804b0d5c148816f004a05d49ad82d0897b14ac08584bc8dcb0974451417d83aa3aa20bdc0bf002d04b60bd817d0b91001e00387d9025907de05a868103ed1a46041814a8cf71a8434880188c83190433d86e490b31d6463047ef8eb232123f6c889169e09c465747c58f8a2c3c1358b828f8b09c41318bdc8e231c44615826b17251c4612f825917b91afe3ac8b408d2b1a54591827118551a5612f825b17051a161dd847089eb216427a461997ae2e9c2c786188cef41e48f845c98f86215a283c56d0b56427c921435d8eb22e9a18ac7ed256d02c606a831e812302c40488cb1062a09b45c24315816202446588af901620c54a23409182c60242079c59d06be23cc2b9833d0d2a41741bf86830cee209c81e9037083248d492d861d0e22208a058c8690fde0d743c7833d01220d844508267281a209c414882d207a40dc821880311a61acc80f88f70aae02c42ce841902be4af440892eb19ca0474064874f28363d4c5b881950346020c0e580210ee2192c89f8cbb0ce214ec47540b1867a099ca0688292086407c413882b0fba20b43ea8807206e244c5728aed0b320d6c35f86c1246a2ac43a888fb0ce21a142e480b1159e4df429d815111d502c6133808501e6141c9e280f501a2033407c80b10f8923ee19e901f15da44fc7f78721153e0d3c08b849f052202ac98782c891ef0ddc36b87b091432284413903d107521a63f7878f1142209c81e886891434fc4133826d161d21a641d8831199a106456d483b907629d2411c6c51142208a3f7c78f06ba1fbc43448d3a06e1e8c92d859915c922463c190fa8fdf0d8419e80db11120dfc4168803104e40dc81e88d306e6417c0ea855711624cbc4488b7128ae496c0418195046a068ca0d8021039633942b887ee91a70d8406d833d11120dfc41388c5a06e40f41b08557102222c61458ae4913f012c0c848698f1e0d74434827903aa227c1368a5d112223e244fc27906c2075419e837f104e227c2b98695112219c457285e106b623dc5589055153d227e56d942921a20dcc637489981060732448d03d10220dcc868486986c221a4444c27304da2e0a434c33d06fe209c414903d2086155c9298ccd265e2b6a2abcced265e2bda1aec78f06ba02bc2ab48599132208a079c08501e5155e2d28ae481cb03942ab43a581ca0e920cdc0e50335001e07280068f8b03943e2482381ca208a42bc0e510d1215607292108b9303942e4484981ca21223e1c0e50f850d761ae833d1516307442c932e86bb0d7c1ae8a8a907710645e7483987263bca408d3c1083231e23c7c09102c61e3a3f6c0d301aa307232bd2bd0cae03ba18fc31f25791e3e0488ac10ab220443f68ca70f1e2b041b68ca7265e1fa43ea87e52086205406d8bb30686121c80f8cad0a762d3c13183b7010603d4055913126e2127ca92810718761c8492b478f86da4cbc3f487d50fca410c06a80db17660d0c2ce8c93010a4bcc07781ed01561e3c3c58571195a127c3978c3a902315643f68ac106da327c2b98ca701aa3c6499790e117661f941a9827920861d648488c3b073631823f6cac1180a0eb46534559995e2b040718ca686f340542ac9016815f0cf41ae825d06f202bc41346e38d3a03149be40db84f2036a303c0c5275117ce055849e8bcf098ca9344cd876e1504a7940918122059223ac1d504f243421d7c8390f190c5e072834306da15b42d583d510e621d481e903720861064975950d0f1e1c4430e85f30cf246b218ac0d519dd0a3e40181ca83cb034c1b481d18a620c52048c1d1012233fc57a81e519fa038c67541e582aa315457a827d03ca30a40ea837101b633642b98229a1a245d20f2c3af15e902460e8831703ca09dc0ea8371051e08a48688873012108a60ea82770b1e2bdc048887310ea40dc821847506260d043d08a9f01ee0c1c1144475a4a6234c56d41e583ca15b423a809110e640f48c18419183911d6545822715ed0c5e0e8827d08ea07541b880db099a0c5c86888730bce181c66643178b1e2b6c2f38873206e0c5c7cd8ab0862f09f418b86e2899b09f406d837103aa2be466e90d110e611b223ac4cd08ea204441d903d0fd920ee8c193c117ed20462b6887b10e621d481e90372086460ca2092eb212204743a7802317d511d6266856d151611d457244cd95f230b41d68cee83a307440aa8bdb099a33f41ca839304d6203e62a8bdb1702020c8d344cd899a09ec0aa8c5517b62e0413180830726469a266caf51852)) (q (ReplayFast.packedGroup 6 0x23ac975890e83634e1c0d8895283571214a4c808f0a6221dc3ee86f30e0a0fa4041814b0356106c21293331f3e3bbc7e58fe31f123f8402d907483571c1438592650356254ea51890d810639e44ae8e7c8def254c09886f7121925763b88e7a83f306ec41d9107127a1ea424281f8927b441c1ca81bb0b4625bc24741bb81c206ea10fc3d70c5614420ddd107072a0e4c10f883b12c224f421481ba8fb3041c9f0421fa20e25743d48395107614c40fc869d018a11c40c2841f0fb107e6298821f03f2258a4aed10712ce0e541c9895d04e23e724b9ceed01ce3ac24b3d107072a168c4b3896f818a417c3d782ad8d4a0ab4900821092cf25bc29881f912cd25be2b5816914ad25b60748efe92d710cc2168603228106ee0c4916300d63e747eb81bb1f0d25a643191c523ad259625084669077038441d4963843e259a41dc0951075252e93c8bf29237477c15b81fd0a2120ee88385a312ca12443d4848b0d3a246c062894b0422126c2be896320be4c6408392010f8e134c28b883b0b59258e98c896292cf2c843678a4c92cb246c883839312c1258e2c7821f0b5621d4821896324c62ca40f28a6292c72c5c0f28a4e92c33bb47ce80e91ce91f5e2d687d701dd257e3b183008ecf12843b3408d893625644ab808c92bb2394776495b9b263d9c1e34959808600fc26a495780d201b48f148eb8d5a23ac93189558d4e2baa4a9c1311281253e548926314f9252e2d180c50a8614c471741d98662076417f89498ec20062160c4a10581251e0d8850c928b0f6403d494182f624fe0a8889b825e226a49ec5311fa90b063b082c092771444250907e8c1f183c7aa8f7f036e3ee2493c0d3124d084ea258212926f3a3475e80eb1f5d24d63c186930bc124ce215893308650ed61da8f889267010ca81493180c23f5c0db8f86925f09dc0ea834723ce19ca496d2bd151d24ae4898a8e92534e6c285492781aa308a435c08310d5169e06b8ae283f3163c2d3887310a207e452c947714ad243e4878a8883f316440fc86ac90d7065c4cb886b1ca124960a28f0f01d23b22491c18502a24ef2490cf171d1a04fc79d491f9cda39840dd8e8e923b29341138a6092370e54883488b841a222c48cc2130c16083238ec5610e3a0cda48ac01702f602a2489c6a715d1243e54885d314f9243609781d705e914a608585291076169a485c3fd07ee3a0246fc90b11be2af2485c0d501ae2a02482c42b008610ca47fc55326351566098812f0ab123ee31b862b086523de24d850b00ee46d212ec27304ba09b459348f39ef231da475ca9b0d4e29f246fc0d31805234e2568210906b030c41a45598ab202f400b48c5886610b430183ca91770d7c882470b8e161c1472e48b180de42fa451c0d301aa306a434c67b20d92046334946c901f04c409780168e2f308c06a8a908e230a742eb920e8def012c0ac4187830e4dac9c446db85220c12349c6a30d2600622acc559002d1b3606d80e08d2b1d8c3b0915c89f310fc0104423a0a21f1c218441d883a108c23844bb8e5a12ea1fad1e109f20fd47f845d38216174a30cc7c7237a134a2eac9730b59013e02785648b434a24296455983ae3d722abc7931d5111d601f82d088b3036c111439f8d4e2b8a0bdc0b902f50d761b98474862b0a5c46742e3888617742ea87668587075413c820c848b15a42b58ad8843b01cc00b41ffaa3a446417141e981da093a086c091021a1ea4012417d802a002408d410d804a0e4c04881e9021a0b44055816302fa055467e8b8115ea1b6c2d0941f010609c4a32417d804a0e4c0f48091069607fc104821d0f8a05f434a421d812207fc1048025072607a408682d1069608740be86f710220244012834b03d20e4c0ff8209021a0b4410e817d0dee163c055951d10e621e481e87d501ea44bc0418b4082fb03dc0be421d81561564a8e927510f107fe0128393071202440f4810d05a20d2c3c0821d0f8a1a5405c86a1017e07fc18a8337052e1b3423c801701be01c49568300843b043404882d1004a1e4ca8e8393258e0b1c33881e901560b0c10e87bd021a07a4048802507261e4c16892c7058e0874122951c862b07fc434421d843a2a7a161c39f117608745f541e9872a0092086c025062a0dc40a881630122161c1a58781072a0e4c08687930e22443490087c505860d7439d8735101e480409b87170ed20cdc26581db0042069c0f493fd174d0d762ab8f9e8587055424f86f70aae18641ae410d804a0e4c1ca831502c6024410482c30f8a043422c880f901e1bdc408c5310c331ef42d6445982c616841ca839304120b0c29881630b421bdc2d6824590e640f4408410d8122009418a839507260824161815102c6055424f810d022614fc2ab925504890b0e1b881510696075407b820d25fe0b0a1aec6190b5a21cc81b95051d5a11641ae92ea90d35474439903721a254122d0cc5515ea0d94641445984d61fbc97542c383aa216c07e88ce848b009407b80910412161c1a5878105860a5414884a70b42159422c82450c31116622c848e8e2309dc0ea83868def2bdc53a8a5d2a3a13f443c4315804a058c048831501c221a437b86d10db60e547748711055a44342988f0090d3038418a802502c6123c37b86d11df920ee88b93e08fb33af47d780e71df51b6e67e8c2927ca2bd21cfc58f15ee) (q (ReplayFast.packedGroup 6 0x22fc05c81b0807315ac086852107aa163c2d48873206e208443a9043016e0dac3ab8a91129e2a1c1028039060e0a4439091711511207e02d810c89cf1484a2c447d87263cba18ec4390d7241dc8fb847d09ce0c7440f48219f864f8c53f43d586da20f2091c5250eae4b8205bc3d523d62b943618a8a80b7168c0b2808f00b6048c2c780b715be29bc298952f15c216b40fa8a56816f0db4091805b016e2084438951d11de21e2438c08f01c62f0a410c12300b60db405b858f011e4c142d58bc310f213f45b240b78436334202dc58f02461ea402d951d10e640f405b856d294e44bc4898c74816f048c3d4858f2a3a21cc81e808f0dae016c10c80b710e244bc48a40b790ea410c4398123011e1ea402d827b104202dc489c27b1225245663a89b9062e2e8a05bcae1016e14c4a8682c58e420b12438c8851555208643a904310e62f2c5379263283e0c1c5cd47f7892a2082134c36104d1048e236812310f21f5443a884b0ad61fdc43880b526121a0422a8a5890e31fdc02d808f10f21f5440188ad10ee1f743e581230432213a3fbc08f0fee21e43ea8123042d213e298883b81ca292a091c5a302ca1fdc09141f590ee1f2c43c88ad23ca19243388870824721cc81b808f00b6496c97589150c3a21cc81e92bd0196510408f81230b2244bc43a884f0d6a212c403856b03ea20ea48ac393072a507a3fbc46d0b46059402d891510ee1f2c3ee88790faa21d482187a9011e15ac298858f0fee49e448647f78b1e0dc4283c935060e0a4428387472612020c5398a7b0fee4d7a49ac58f0ad624d4893930914c524d653d909114cd141e5318507149524562d1891502c924b61b99154922b1ea448a491b85221d1a48ac05b10e640f420c827b207a1644897808f0726507c63f85071749244e1c9941e921f069c127490d94d2141c55b487190e20822475c0010361222e8918a50909f21cc81e912f0ce920ee9828ba4903b503c00b45b78e623d6210bca61261229e202dc05b042e2a141b6853124e6305a10bc05b220e085c353808f0b46123c66893e51075085e883805b103a15b43538216835316dc0d442c58b1e49e4276926315562b6454c8117058920ee0708adf15ae29bc13580d7072a3b8a40ec1e500b61a9c56b42178f52334a02dc05b103a14c42b5858f0b5621cc81e8217224e308c20c8a90842f023c10b481d80b614c404785ad10e640dc252856b03ca29c49308aea8cdb4314a6c4453a4f22ab21d2c66d0885089e4a3850a842f085c95e8a6480b7023c2b591070b461ea4368848f0a6216b44398875207a40dc403884b044e0e9402d839510390e96472892c80b71e5c35c86b50d6e510495e92eb01962e4402d811f03eb1d4405a826b0d0207d41d28452903b496c7da8a8f04d62992113c2272306244a336c66d066d1e5e35c8a868bc30d4c2f04729809a256a0ebc1d7122907de13581f68d5f0d443cb45c9872617222aac55f0aa906e60dc92e6856f1ca415b45198a321aba3c7c7870f1d12fe1b784be8f3b0cec7b4410185de0402355c08f021903de13b80f68ba30cbc3ce45c9872a1aaa01cc519007115562aa85d08503148414043ab824a317a1d4c3ab075217223d2c36b0d861e9423e874f245d1f0ea8385ac88831aec65441df8882077a3dfc16f05a111d601e8474836307540d847678a6e46d2394d1df103a0ba4288471383f20182385c04307951c164ab89590115189e35d86268def05ec0a8925e8ca70e6432945e1a0be0314445452783aa069449a823689e73a6c0758e3888470eec217441b82721782207c7670a2107e67ca81f887173b5477381b71db507e67be81b71f6107661b788908377033c06587c28363068c0d88336811f441c047827703aa168c0ec81bb263d0766883808f04ee07541a3837103f222441c980f707163b740ec824725b624ba0ecd107011e07e413b81d5068e0dc4448838b03b20e4c00f86e90de619cc0a89161272e04c49de438b86e209dc1a38457115e149c0d1894083b3168c883808f03f207541a3837111220e4c3d7848f0f02161c00781d90f2619ec0d2829d003e204431484f322ed076688385a303aa0dc43d78781001e233c14b848f04ee0e4c33981d902a2458417993972779003e13b88af0346003a14ec1a512bd07e6883808f04ee0dc40ea839301ee07e40fec45725b63b7449741f9811e441c13b839301ee07541a385a303f207f476e9101053a173c84186e90322083a0fec5a3220e023c0fc8393115e04041c586e90de619cc0a881fc871722bc13b81f9020203dc1b88347091e420c1c5852703fb46dc9de41f986e2075446781f90d921eba0fcc37103aa0d1c8f983370d961ba445f41d9872605ec0d1884e83771a743df41b18532069439441ab8e622bca0c3c0d714b1023e0fc910707260e540dd883b068e24f438280e1011e126c29b8581030e106ca0a928309a601ac900861e830f4c042c08537072a1bfc2f0870507260d1c38586ab23be0adc37b84231236127a047d107127a1ea441d81bb090a526437f81f907120e4c1ca808f10e621d481e9037208606ac0c38425081e25a4288874f222638ac47541878f520e5437f85e10e0a0e241c983470e161aac0d881870d62480414887130045061ea4c808f10e640f443a9043206e24343a7863903fa0bdc0ec818711d7) (ReplayFast.packedGroup 6 0x1444198841f050a11c2120cfed049e069c150413f8b460a7c09183710f5e1cdc39e87930e42009c1a2907f228212441ec85110a2e109420b85ad128a172443b824106f61f2c19b843d0a8e0acc84b80ab027e1f5c06a933914a104fe2a7813f1d8e03a4786454f9d9e03a4122452f8b461ebc39e829f02460dc49c8818f023a509429781070a6216b4a0288768a8f4ce459e453da9ea151c2c9853d0a9d154e2a992208c67099c58945f3886210cc2318e2e8bab0774128451f9e7613ac80245198d92243a0b9d41d0662076c14281728a2701ac8b1941d237e14ba267c8c7049d07961f281e5049d103e80084eb1e650e7e207850c83cb092c84190810c660a8208cc49b0231048e01a9107024605b205bc0b7156d048e9fb803902464c640f284cf0245079601c81232632137c09b839f0f5207942b6851f10e640dc41041e5956e079453d44cf860e246a1cfc5a30f5e048c01c89172722045c1a2873f0bfa242a0f2c12904b20912091c1e50f52125c09141e58a261464439903727c5016e3d48090806b04341cf910702da00d40b684cf00b61ea42c89395207a21cc0f2856d09320eb466081172699133e0b687a9035306a40f24035806a219c0f2856927ca133a273c6c30d750e7e883816d09ce0e7c0b642f58cde0bd2276c7d928650e7e02d87a912aa023c3bd83430ada163c29885a910e621d481b90432a1a13b4390839f273e12945658259010a17cc2ea477b8d4e29c2273c4e700691aee35d8ae88c4f0e547ce44e790ce144c2b484e68a2707fc57844e78a62163c2d48873206e12943138ae883530eb40d4409d813a005a267c3ad19cd125e2b6856915e50ab60838f80835315b42b48ce882db05b453e81a9055a1ea45f8856d0d9e2fa2156c16d14fa2fbc0718be8835305b45f2853102da29f41af927317d105b6883816d03520ab443d8873092e0dbc14883072739125e15685310ada1b3c4a542ad8a621ea41b69273184506a60b680390f522a440d48a650d564c6482f8a89020e1dea0d4c56d0a620d141a1858f24f216a42768a7f10ea2a2414883072086045c289416d807205b40d486ab2632417c298858b121a041c2d4887510ee133c3ee84e71522125c54441a9835214c491282ad06de0a44183939d10e616b2486c56d0ad2309a156cbfd171a17b45fd41a995222a3c0d48a6482db05b482f80c5072a0ab20b6d391068a05b439f85fd022e242e1c9885f831e0b1a0b6c5310b5a217c3c08873207a2234485856917ea0c1c0b684be921721cc42f8531207a223448683071215243681e888d121a242e4858bfa921b0dbc148939c9217038c4a5485f8a622a3c2d681f5149921662eb9286835314c40d444db8ca24dba266c55f0afa133426d44418d8611023dcc75710b11dee396828089eb197c27a44f18e5e1dec45a88b710be410c2784363851a0d8c3dc48ef917e3a32470c325206122fe48585f490e301341e1486980ee04d240fca77103e2a8239dcf1111c23c140a18e428d431a8439d82088a3b0db43ab851c90af1d5442b44ab864a12aa3ffc7ff08e108c611890e487330e648a0484f85ae1e821c1c5250705212635d9462907b0774844481f82f2297a1e0c47108e60f0421f80168b8b171418244bb86ae161c92343838eae40449f1429586620a541c143978f2650220b6c331072d05ae0b5816d0125125e24b84ba8fef09c484247c1a7be460a3dac59d029e1fdc152446d8aea135a095c46d02550e6e1a6839a8ebf3b7488142db85b6464a357d42728cd07660ea834b062a07640d281a302f619ec33943c786aa1a8430083c68beb3fec80983f91d1d177e188892d061d0b6e2fa82da862b07541b983148a8f53d42c987b485b718cc162d0c5049d085e21a862d085902de290858f06ce1d7c05b854725dd00e610b881f00720b1429093f70b5a00e443990370eae41dc56b42c5a7ee2b7a122c395218d085e162821700b600e40868521048a1ea416d85df08164fdc97681291555177e9fb871f153109169fb824485b74fdc55d42c58072085c2b68547058a2b8205bcfc3025202da162c05b00723374290812706da1d5c7a44217858a0b6c10b881e85b700e402d810d07aa1ea455d42c585b600e402d810d0a42147c1ea887310ea40dc8218abb15c247ac3ab8313058a0812277c53109dd15ae0ed80168a0f05bc0ac446d8fd6236c9a044538016002405f87be81ef0e4c07b440b8522045c357849e863b076c49642db86ee0b6a13ec7c11091085e2908757081500e601c91068363436408d4039836200e402d810d0ad60f542368873206e4f8c8f58313063611b443b87cb0fba21e445688030faa21d4403821703ee213a01cc1b100b600e4086846d10e640dc7e188770f961f7443c88ad10061f5442888750ad60f54290858f04fa2ad418e845284fb1e04086834906de09f40ea8277001e233c0ec829710661acc00f8071034a05ec434427d87aa4f8c2908a8f01ca24720d8c7a9007102de3af9230807315ac02d810d07aa163c29085a910e640dc7e18039121a0dbc43b87cb0fba21e43ea88752086141a01cc03500b609f4086856b0b1e14842d48873206e3f0c1ea803906e2075405b8ab7026e54842ef8833155e2a4c359849f2602044423c40b783aa0dc413e8873206e0d240ec88330d66007c0d281390ce6)))) (q (q (ReplayFast.packedGroup 6 0x1f5440188ad10ee1f743e58039021a008c15783a1052a0aa43ab907714b10aa62d688770fba1fc42f293e0852b086441d41238a620aa42c7812315e2042c92488770fba4f845304123852a023c15485ad10ea20544399037059e0cfc2d68879024613f452d41238b5a21d440a8873206e163c085812309010b3e5388a7323ee042c398831324810a5688382a9021a0ed401a803900460abc14a82ce876b043420e8af0852b043401185a3052a12ec3d74295852a107452d42cf883a29ca154c58f06da49cc1d086ab0552339c085924910ee1f749f08b7485530db4939814f0b5a21cc43a8879207a40dc40a92bd2882496c97580cf0196047c35b86b5059e0cfc0b582a909fa2dba154c33f02161d44398812d05510b3e2c78bcd059e2c2a1cdd34d28164e7a091c73102450da60bc8e54855f0d4c0ea905f018a09dc1068919113d0a562d185310a7e168c90182ae83ff031422c86a50ce505b6223816d25b6068c0d2800b058624643a541d183aa0dcc44880ed02db09e40ea83731122111c0d288eb0272083a0b4c2790735048e92091f6810f302435c8c02806b048c01a8087152206a40b64123806a1a9c0918169153606a62b6858f09dd05a60b48035220e1ea44aa4035810e00d41b6816d1016086c611403586d200d4355810d0d5a40f443980e1010e06a443d86ad207a21cc1d6849901a60ed45ea8c51089614dc298825919560e5477241a9810e06a448686cf183605b42e98c22835306a4043c08702d305a449581d10d5605a4368829503fe29941359107072a3e920e8c1690a4216b44399037082e20ca0b4c4db06da05a410d8c2082d30db426d80e307421aac0b481d10ada308a0e8c1d1124e17b45c8416989ba547429881f502d113762c885ab10f2136c1d086ab01c62e4427e8b2089b7203435643698d5a1fac46d836923d507f60ea827703f9135e38b80d701a62baa269c053090a11ca267cad5099b106466044cb8e9a210c0ac44bf8b4e2a2224bc1271d991246034813489032b8c1678a5888c72bac3d98c7e88970ce457588fd1845111e13c9086887720442b24425864a542a20ec58b249215a439887f92905105e2738295151d0f062bf84d70e52134a1dacc1500af0eb4660402d805a015a1cbc57d0781025e1b9809681b3166c06c42bf84f20afa1bdc517117d0d162989430862f05b45f64123853e048a01ac29f00690c1e2ce8316860716643d242cf8ad214a215fc3290ba10ace2238060855f05e41328f54852b139c3cb41f382f2098c0f94285a65e2f0a140c6610d8a10ec452427da62e2d82121d13108e21e4ca9242418c6e1f22102cf231f5e138c7d541e59e7e4064271900a834f1ae437041998b96136a0c0c2a1096505ce1ff8158827f4baca20887f0e9e19b207bc06f059d008e2d1816500460a7c07b81228047008c01c40b785424852043c5a30e6501961b981a30db5009e0d286da8047441c29880b7004e0a7c091802300ca09ec183856d0b221ef42d44065816e008c013829f024615b4a91827b06e201943678ba480cb15b42c885a910e640dc975875110ea410ca9183432a1a01943958679027d008e0438291060e1d1c05b856d0b1e16a443b87dd010e05cc539872d040a1d3c011811d0d22292a0b9c8770fba21d48218087060e0a449c880b7068a0d0c80f84ed14b5021e05b856d0b1e16a443c87d510ea410c4399037004e05cc08b849f0b463de453483432a1a01943908671010e1da408684cd0eae06042a084d908c64062043c49f0156045c9a68aa9010e29420b9c0b70ada163c2d4887310ea40dc8218f79155e501c534413fa06e40f40a7836d21a2510492d92eb039e047c30e844b04fa024a05bc531004e02dc09f829f024616b4183827b0f7904fe3d48531244a137463f40b7804e1ea405b830705221d1c01387a9016e0c1c148858f272214c41a284970b5221dc3ee84ed14c502de05b8ab7110a3de424b88db022e21749a6849915a902de05b8af8804f009c01c405780ae06d44408198825716bc3654027804e168c0b2834507261ebc9c881170e7e17f442f40278b4605941ca829f024604ac2d18027097e076c1488371068a47cc9c887af0b060c1c09f9433052a0904267830282570e541c985a30f5e04fc0868769026e14c429f829f02460dc41a29391048205cc0f282750256144c0d3847f0be61244a52412b853e048c127824b00f61acc8789081066250ec0c79367020e183c390828114b604ac59f413f872a04fc120c29f0246168c01393912202090c298824084870dc41a28307295615ac4964241a72221f414f812306e2090433793470b9618bc0c785c90b5a21cc81b90d104862962120d39110fa168c3d7858301920a7c0918371068a0e4c120824d06620e5c1579433050a1c8415f82b329660ed420e865a856716b44398877207a40dc3e58547257a090e4458a6084830324359824321e239742d6887310a2163c12084810a9243444a88a50852b0e5ca198175034e05ba120c5ad10e640dc81e88f30ad221fc4a88aac827f168c3d7829f02460dc41a2813f11c61a7c14a8393281104fe2d187af004e0a7c0918371068a1cf439b813f05220c1ca0d828509961efc098829c827f0e4c2d187af0e6e1cf43c9829f02460dc49c8818f0a5e05cc120907f027e248c04a806d27b6) (ReplayFast.packedGroup 6 0x1e5c2a0841901aa0eb43f290df0a522054359925703fa168a43bc2792171007e95a801e90eb173caa2421b94c22df410d8b8a907b092c41e824e86430c849fe45c586e61712439c90710df1764026904490cb3d7c78d81431ca9217e7e48fcd07de39d242ec35328e5214e22f872f0931027e04f80168d3f1d6436745db8d3e176a36cc6710db24e9c10448499106085210bc655042e196a3a4cf291cea050c7ea46a38d460ee48c6428f991e32fc3a48649051d210e03094f728563982147c28f105920ee5298b1b075a2d2a2f7c6db0bdd20ce1648291061d11462288fd2904313842718f44903f3e340db8fe88b7315e41e344fd8c1a16e2130c2611942058c27e426195be098466d94ff207a207a130cadf04c2126c27e85350b3e0a9440fc827262e2daa130ccd50a56207c639836120c2338c56f859d104209843cb482186c214ac085833928ce1cc480184bd10ca064c4158755010602043e594d70efd098627e8adf0b3a1b9460c878106ee41545b582891792020c130833b0b7a1fd43de8e6e903f489456f48118eae5332406c49b0946046a281c0491ee90b8e28182e30ac9202ea5e88d289e316543ab852509e11fe6396857111711fc62ce836d26b2057a3ecc0e309b91f5e7268f2b028a3c1a095d0c902551f0e093812915691efe1c98e668f7b11d426047899d8a1e223d9c56b0a6228dc2c8454ba07a152c0b042bb85760c423d2c1270b150c9619293f48843108402191ee804f0dcc3b180268f2f10745514023804621223c2c02318a50f7601183dc8ef7008c9b4474b804625c23a3c02317291cfe0118a8c8e7b008c618472b8046338238bc023199d1b9e0118c328dc3008c63846cf8046319a362c02319151aee0118cc28d5f008c57746ad80463202355c02318491a9e0118af48cf3008c568467780462b72337c023156519b60118aa08beb008c56145f380462bea2f6c023192917960118ba08ba7008c62445d1804631622dbc023175116b60118be28b57008c53b45a980462f422d3c023178d168e0118be08b27008c59a459180462c922c7c0231621162e0118a5e8afb008c5c4456d80462dea2b5c02316d115a60118b868a9f008c5af4547804633ca2a0c02319e114fe0118c7a8a63008c5b9452f804630a2294c023185d14860118c1e8a27008c60344fd8046337a277c02319f113b60118c8889cf008c57344dd8046313226dc02315f912660118cc88903008c65e4463804632da22fc023188511660118c108883008c5df441d8046315c0b18c3d083a09b459b441d8b3a30f44508c4e882f105c20e8441036e3cb42718fd088974cd41ec842a88833e142718f1e883b3f840db8f88882f3d7c8a68f5a83a31a5c0e843d581da0a861508250876b1e0c3c280188743038471b40878046021c5fc439b80464fe21bdc02304da09c412d826317c232cc22b8c2e8643095c42981eb03da3a920b9c173158d06ae0d58a9d0e5a2a920d5c72f03550c4ea11872110de3f947f543078d022aea167c20908be03c2165c02318862b443578c66858b008c9aa42af91de0deca7385f48553008c40f429585960b12145c0231129086e33b92ea84271b9c10941f5804630c4670908b19e506a60118a8d15ba28dc573417395762af478c8a6a82ab1d5c1b6924e8247008c53b8add1e322b9a047c02302a9021e0118c7b146e31c201cc023064100d622080868047168c2988165006a00e409180db0046023c0b98a670f522a942b6808f0046163c2d488770fba21e43ea8349007216140d48159020e4f8452741a9815649dc5274173806a00e409180db0dae023c011821902e615b43678b9d134e0c1a0b9c53106da048c04780230b4649cc0b287a918a1048e2d194890246023c0118039006a163c0b9856d011e008c1ea86cf0d56313c2f68b9c82e72a8c54a952f055e299a091c08f004605cc29881230b5905ce62d8aa501c63142091c023011e048c55181f5149d048e439903d0832313c0fa8b3081cb2bc41458ae2811f06a488380e5006a023c13d87a90072036c2c2802314f60d242658a630726179a072d107011e0394298836d0f52163c93984630eb231fa072c08f01ca00e4883834927ee04341b6803504f61ea406d8585004605cc2658873093214c49398bd516ee330413181790625039601a8039011e441c1a4836d04f61ea406d85850046132c358821b17aa33a45bb826302f216da047c1a90a62039404787c30ce9023e091910701ca0aa4047829500720d2401a836d02e649cc3ed887316ea4f8424c8107269a32fa154c0350072441c0728023021a0abc9fb829595fe29e41548a6081cb0a542d68879115a21d440a8873206e048c16780e5011e00e47bc8aad14d21ae48fb833f04d64fac18c839b20f503962d688770f961f7443c88ad10061f54439903d006a0864071888d01ca2cf2189c5371ea90b3e08683a122d216b443990370eae41dc55642958246168c16787af006a00e488383490b5a21cc0b9808f10ee1f2c3ee8879115a200c3ea8875102a40dc14a833f04d60aa452c86b923ee4fac18c839b14a905ce81b903d0b0a4af4a20925b25d6032408e86b30e9e506c4448021113605ca167c0350072441c2d688770f961f7443c88ad10061f54011810d055e0e8414a82cf09fa298a167c035220e16b4439903710f2)) (q (ReplayFast.packedGroup 6 0x57c56585990376015c53692fb104e40dc3d1882d0faa52240408ad310622b24243826708f6295404a808324ee39d47368e8701561c1c2d890c508e209a68d9884282bf52243a781bb02be015c82d808106c2053c2ce85a504fa20c431084d1104e20a4606903d206e09a4a1492bd28821e8c2cf850b0192032c08e86b30c3a3d4c14088ed218a32e428a84950eb909f602b8bbb083240f44139317160d09be81e88f88377057c02b905b06c22f04133837f104e40f466093a315a9015e137815f15aa06ec623800300ae305482a83c080af057c137805715a909be137827d067a06ec0408c45152e036c2ce86df17cd09f619e81bb04de26945968c3f04da2a5c2ce86df01e509be384844c8377057c1b09105104e40f426787bb037609bc54180af159509be3dd81bb01022b4c1b091051052410c06d947f159106ee1b09105104e40f419c9489083a0d848828827206e0ddc2ce869b25d60b2c480415f8102057c0dd8ad28397435c7a941bb997e02049d1903d104e09f20afc7a729110206040815f15aa0cf4289415f81020ddc2b3826f0dae167407193e50a5e330419e84cd2082020c835850b01922404a6686b3023a1d3c0af8f528103522404087ed03764f9407186d70ace0ddc144826f17763034041833b0fea057e0ca828e8103159c1378361262e020c413882d207a40dc4018081159216749f28569288e057c975925b1816142c064811d0e9e1acc7a981950c92072a040c56729124c5c41688ad0faa020c04a857b04de1b5c1b08081056203d41ab80ab0cb60b4432491e50e52113c742456796b2038c52a41bba9121fb40dd8a6c899b0cf483794291595113614f83dd06c20cf41be882720c215ec1a7800306ee00942cf844d159a045c29a849b0b19113681e837706ba107695e80d5197109a620c8753197507ce0f9816304d107ce0f983c1a44a142a0f9c26903e60d74461882707821074a3393e5192e1e9ca3f8c98883b167406990e10e9e1d5c012859f0a6a23dc3728c351756250424f43c184d20d7441383c117fe4c5c58e43c184d207cc1ae882700060f0420e8c3520aa2eaa20ec003262e2cb482a8b06878309a40f9835d104e519c5d5826906ba000c413946703aa2d1c1a985df012a020c2df8e7486bb16741b6903d206e51043d09517059704743a788ed004909a60f9859d08820f7414f82690bda1edc45d833905961b7c413835d08b109a61ee859d04d212642b99091118640f481b92bd272a496c064861508b109a622287a905ea124c2f982710a9d07ce2228269105210741ee9467016a17b41ca81f30afe0d2c1ee829f03c6153c923826302f225347a894430b86020c34c41f3816a0f7414f83c110a623244658817101207cc2a7441d84d21f94a20811d11aa16741b695170f421d3c47680910f560092134c269083a1fa43ea93090a9d10760b18269207a209c11087eb11b616741b695170f4204343a788ed045e04741e6815d191d09a61349043248613321e0c49907ba1a1ca3e426984d2205422283c1083212021e0c3570f0216040908753021a167c24d85350aca0f042aa8721020e1e9c20e925716c109a68219243089a236445682690d02250a134c44d11ba1f3c13485670b0e058c64c45878d721eac64745678dae11142f6849304d617ca226d441023a0db491692eb23d61d3c24088ed197511268f5802483771e7456540818dae0ddc3d882730dae0ddc3db8381104e40f4a20809504e60e0441688ad0c821f544139037207a0ddc0938025023e112404180811272167495e923524b61ad43a881bb10ad11262cf83570b0e03d405582d10e5216fc2de8e81089a11243da452f982a304c54188f518190ac656a82b1159114862ca88108a2741bc565450b8a1631740b186ce8a170d842858c6b15522184413903d265e3192285c6cf0f4e31a413983610702209c81b91f718c90ec662e922515710b56174807505aa483a18bc4430cd2175216cc3c32a660f1216ac31705aa0ec41748075032a508431d86390e82047409981030a1616242cf86790d9e44bc3f3881b0d3e0b6218bc09520ae0ec488f42d585d204da141c08b012a01b4215401da09a183400e84c3087a0f0a112c73f0f0e1ebc276873f011e0c5c29080e10b360db495e87e5207a410c41391050a261ea439e93f706821cbc84891f10a5e1e2c2b386ab093619c42c8808306da023c18b92bd207a209c882851306920e5432b870301561d1c108815926020e4c30c810f05063bd200fc277068e513487685ff003d024e3ac8367051a40dc40c822501261e7c16a873f072a073c93345f38726189a2f3c2a901aa168e29884dd02f216a22b4c59d0cc515062ce89008a531d64356444b89da1cfc06b84e686f70dec0b242c5886a112c2e140a7814e0cda145c2c505150dee1bd82f50f52136a277c0b50ced13b606980d50a410dee0b282f50f52489436242f585ea13b491285f285eb05943d785f3011e1e5c43c878127ee0434277857f072a1504294856901060bd43a790e10192003c2d184bb0bcd0bd61ca834b0f020bd4180829d03b21ef423f84bb0b910bd608e8131138e50543598e67012e0bd41bd44ef89de1f842b44541875a150243dc0e91d8d21e61c987b68fc3023c3cb810b011e1e5c39887b70a564f843f088bd267213b41b785f3011e) (q (ReplayFast.packedGroup 6 0x23c8c78f50882b0b94387428586c21054413903d050a29ba20ad31716110b261ae88268417082c1648fcf09d63f9a164c4e308a10a0e77893da82cf0abc026842e81cb0a0c15740b782ce02dc56c852315e6039452d851d157e09b4041883114e60d4c164827903aa345c2ef8e668593147455f852315e62a240578ae282cf0b2420a807d0a462bcc05b8ad90ae6296c28e8abf04da1abc9f894cb035620b41a7857b0faa50540358067049e059a164c51d157e148c579833d0591105603e80b715b2148c57980e514b6147455f826d10624c5c539882d04f21f540b3ca8926562b8a05bc0e514b6147455f826d0d5e121c98b8827206e02dc04a81670e021bd4571835b0b321294557923515121d3c20a80c10d09105604591d710fa22220b3c6af01ca147455f8a5b04da4bf457685bd016e02540b393171052410c243852315e61054338916b227d105635780e50a3a2afc52d826d25fa2bb42de80b7012a059c243852315e60cf438682c98d66157457141678b3e121c37c8167082a463447f93be816f0394357851d157e296c13692fd15da167c04185bd262e20b440184870aee148c29780b71cce0c3c188834f27220a4422f85330c7e1be4328864f039a1d0c00c8177087a4c4c16445339cde0abc73883b90eee1d0c73940b794b6147455f826d01ca1abc04192fd15da16f4297859f262e209c81b84870aee1c0437a8707055e4a14a108ae307720d6c2528aaf1512117c05b80188a5f133c24a93c28a4703943d386ae81cb147455f8a5b262e209c81b80e48a3b058c3574513892a1df2160c2c10bb5131e13d84c70439142e24191308a0f294c55e87f7158913f61aa867b2621135675d8ebd09c63a820cec575033900762cf801d23c5103e2078ff288031004219825f163510062198b5287d30fa432643d387d20f4a02bc40100ad0fe61fc805687f70fec02b43f787ee015a267c53300ad1336291805687e70fcc02b43f187e2015a1f7c3ef00ad0fb61f6805687d70fac02b43fd87fa015a24ac64b00ad120632380568843125424043cf879e3f5a1c4d0d3071106662428198883b47f440543a18afe1072090c121011d05d61d0817482cf180c210412d82ce04b2079c5a501e505c61da8170893b180c438401d8aea167c476849b208a18dc26a90d50012007224cc27b043a14e429a83b28643078c3ff832081270d9c3ac90372766024a040c0810a8a15343c68093118512564108f4109d64082249c1d5068e0dc419b44819e724034272900e874b0e942b244638b7e09ea0c3c463030e2932231c0d301aa2c82042c08500ad0446097811088bf0b043b087150ab610fc40744599e5a3f840a18e78889f154c2a884730a1e10f44a4444d8c7601e43f942cb9f3a0b2c73a44418ffa519a219c26d086510e621c8b0904ce2d2221cc26304da2eb221ac0570622025442f443384e2096c60443058abe14142808304885f1f5c36981410286391220ec7350939085e10b82ae87bb24841ee8141028a393a1fac63b0c5e08721eecf171e12050c72342af855e10d402b43cf9f3a1b747ed43c194a614745a643b19b2613f41e143a18af2023a1c6c3ad0b510e261f287c904950dfe1e7805686f309ac138858e844b089439e436986be064a1b2c96500a50d16047830a859703ac75842b18dd20942147c6ed049d09f637c84708113022402b427b88661d0402b427580ee432a129c52504e9087621783f500ad07ce29e8056814b029410e41558b2e05520ecc34f0a0d06ee1c4838d066d036619085aa81030d9c427405780ae058c02b80d905ea06ec1ca808083770e4c02b41198b0a094c940926a81b3015c06c808f07ba0d242c2854f023209ec06d8441099605e41318095211d046608c80570a9e116412d867901a60254041838f074104662a78095010619e422c80d301c238e2040c54f012a09c4a00405780ae323c0dd87eb11b62ae41b6808123d60432040c057191e03640408bab157206ec3f588db245a325c06d83ad17fd020602b85ed0b3e323c06c8081192e1e9c00181d9192214d48738ab9087e0ec406a90e10e9e08bc2ad88f7101e4354437811910b1076602b85ed0102325c3d38c99191e501c461903d0377015c20c8ab881b3015c0f98c8d0376323c21c805717fe1b0c06c8ab8837707cc0ec80570376325c6468c8f04fa2eac3d38c99157215cc20c87e52086015c64c909100060ec482a8c3484fb015c0f98c8f03b206ec64b8c8d157210643f2884b26521e9c64c41f382c6076602b85ed03b211641b883950cf2118c1ee81f30ae609f4220822983aa08a213ec08f0d0e02d42b9878710a61e44465884d08aa12020f9c0570bda06ec0f982f483b306ec17a81d908c507ce3d4849883b3015c2f6867907ba1ea424c85730f8106ee0dd808f0376117c23181f300ae17b433c867d0d021264220836527ca142c22c839506de076498641f3837619e423186d7092607cc35d87310a860d141bc41bb82c6020602b808082bf0c748ca40819572038c64740578102015c0af92eb21c2237406a87cf04422eea0afc08100ae0d845368acb24d24bea040c15f0376015c536827d051e1d7c4188ac914aa020c52a948901022b4c243805714da06ec1bb8757089a2a5c188924d06d10a3e1bb81bb14aa02540418e3906221d5c226427d86c2) (ReplayFast.packedGroup 6 0x29c1d2418d86220b2a0c5d1b30de206340c588f11cd239ac1f68e7087e70c8c81143ef87de3fe474083f31fe10fbe28c83f907de401228cce8707d63a32142c2851759144e94b87cd104e1514990411186220c3c088801703be00643b0873886ab172c1aa801321a9139615784e508e113be2958ca489cf20cc18843fb9f9239d41fd8fd689cb429c332805e898716f41574495a0ee2af2245c3e707ca0bf2244ca5314c248fc52c4487a15a1bf43778f52877f167c90488e70bf10c1e53583071589029e053856487371d5c3f743978eae1afa1b3d2291d610d562e683bf08850d2e24a877e85af133c28942a78246021208cc3931e050366399816505ea0464047839501b21f6433640d985ea0a9c04784bb01b209940718530854f0bd4151c5330b550a361cb86e682331ccc0b282f507360e540ea8209011e0d52049c66f011e19b4040837b0726136c3c091690d4e0a34049881302321c8439880b710da041c0a882a7054616ac0bb832509250466047866d0cde024c45a808106f6136c3ac836705ae12243bc879f0dba4962040c7590e5e0d0404040d9872616ac135834b09b619fc06c872f1f810366243848b053e0d2408c80d88697122c14f834b0b06121c92380d8891716ac135867709de1a047578487872a121a244c66f06ce024c3ac88b505ae1b643cf44878b560a7c2c5874d04c90a9e1b3808f0cda0a3419f826b0126204c1538721041219c491e84e6889310f402f41b183aa0dcc82a81b088731e4c47f428b86461702132c26508910586245812388720e54091828b02c210e2236c44b01c206a61c98ee08247122424281a90872023c091444982f21142058c0b10a8d048e3d481f50106048c2a384db01631cac05885ac8247048c2ce836d25e6179c06a8717231216a21b5c53f0dc24ca42db428b8de610720b0c489090a0a2c0b041a98de6121424484390f52095c0d481fd811e0ab40fe836d03ea098c2d685a90b4e4cbc3f1947e83eb163c2be856b1e3214c20d4c08f083a05863d48225089606a41b581f50b3a05843f29043089242442a48573146a1c5a224c4dd146e174a21cc48902c905b61b9835303aa05b220ec37103aa4b6c37f8672872f489433641fd86860d7c1b881fc86bf162c13185aa86871cfc12d858a855b164c13185e4851712240474249898652ba0e9c37303aa4e5a097c12f04c60ad40e98bb129360a2c1248baf0ae2020c06a84190fca1f9c32b90430fba02ac848852b172e4f8408386a883a7526c14582b5025e098c041824903a610e42b98baf01aa10643f28657208602ac24f9091172d074e5d7836d08321fac46d844908321f9c3ee80d50b3a0db40418535093643843a788ed023a1a440e982ad099d04bea4d82b50492148c145803b160a0d0c9fb80250b3e0d7c5a6835d0a6a230c9218439090e2d2c06a90e10e9e23b447b812f07fe127c1cb8b2b0ce251ea1afd49b056a09241b68b050686407c461903d265e2d2a15ac24929360a2c133826d06be2184830882706ba2c32124c52305160ad4133826d04910ad6291828b083a148c1458263056910763d38b54856b1e9c5dc42498f4e2c52108c5bf055d00ee8748165061e00ea0f2c46d1df505060f2851f09ca138479b403b883a0ad401d85390b3e0c3c10887a70282430c4b985c300d2255c0368511073e197410f9176828308442cf803b0a720ad412b82490b8646fc0a083272519092603380690a3201b41cf4141842200ec29c82b504ae022c021926d27b2050476e824e82830c3c28e82490281147615a82570505084601d8539056a095c291825d03aa084428e808b0b86458c482820d014643c4191824c8a3b019c2a184608423075490483d907ae170c8b1820d04220c8c864908688c30c3c776441d804a1da41c3c7571fbd0d160a8842e80770e1c1a2803b010a025473a4387812a00ec15ac53d04ae0c3c16581510b7a0c3c09ec887085d00ee2df848b02ca025412b851d0a4609740ea854d0b761474291857700760314291825d03aa095c1c3403b8a3a196c18783130a46150c8bc8903018a025401d813d056a1074230454d8bc20314165451d812a121c18780851ce90eae28e827304da29820a0c53d1dda039c75888631e520eac136814101aa049459e4141875609b40a0858a87570eac0a085f4875714f477680e71d62218c79480d50755050629e8eed01ce3ac40a88f1310c63ca40a085bd1fa914f612b830f12c111b677b84e31da1118609e82b51d060fb4744413d827a1184236413d87e20fac09e446d9cfe0fdc745446181d60fe41f98eb4883b03ac1fd8eb6856b3b0c0758e96827b3a140758eb880770ad4230848704ae00ec108841d0c123a6437586fb1b261a3400580091dba110c71785b3098621cc09e802507c2153429e846d1c62138c71d454d85860c8c43b446184ae148c246846104210ad612b91b3056a1f1c9678487108a09722a1c54d04e609b42a1454d8a9a035428ec51d158915365a582711951150e5ba80d514c114f60c3826d11bd11b61f983fd1df104f6822813d08d914ce07185a886ab0d542ab44018e361d92052c5750936478c052856484bb097420045238a4609b41388263176d148e291826b04e62c12291c63316a514761388a5288a3114403044eb80da170a228c5bf08a112962cf90e688a3))))) (q (q (q (ReplayFast.packedGroup 6 0x3a02cc059001d0296007859f0a6a0292048c08f062207541b9835311220544049809106020bec19981b1016251ac12a887d0622003c2de90eb0e9102c6007808f06a603bc98887c719f602c2077c00f116606bc30480b18bb2395a056c48d07f5024e22380ed0d2e0b72048c00f22e6188c047831106e6024432d8003012616ec26483fa8127003c8b980fb0c4605440ea809322f621a406f801304f607cc12a879b0b661312048c00f22e603ec311815106e6075429d809301be024412a4093801e0d4c2bd859f101a18644244091801e21a42df896a811f058c0074081a30a0f4a033c1b31081015619e854080730abc8d9819680671f1c1d182ae801f023c0b28067001e023c0b28395006604cc06a809302ca024401c80ad001e023c08583950dae106487087e50fd2437c3a787550ea2410c40186b300aa17943a5858f0e5e51fc89a84f50bee17ac1c981c9032a025a02ac13301aa024c86f86b308321f94821836d02ca166c048805525e6003c04782ad03d651f202ac08f0102003c0b2805503fa49340304055811e02040078165072a0152049c081001e023c0b28395023e16b42e8857d04c605e4058924d08a100e604780390cda003c2d5833f015a05941ca80928073042c36b837b02ca0ddc01c878f011e0a34099836d265e1f9c3e587e52086212c06a80ef001e0e54397811921c216dc1b590df226a47c435986710a521c341c9863f06421dfc0a8934d099d04ce047813302ca1e1c00783950b46147c02a41338102151a056c0ad02ca0e54236411f8102136a056c34301c213b40b2839501020e4c11280ad04b23b82056c00f071902060118164801f02040858165072a02b4007844b0046023c11280910266096c71b811f012a417c371948a826714742c5411f821605940408023072a02b40078393023e1eca007c36f068e05b40ea800f0d92224420d40ad82ca02041b78347011e042c1ca86cd01c23b74056816d03aa24bc364889110fa458409c80ed00e6513410786110439047e0b28395044a0384225825b1dc1021e8c5820c8073059426f877b026e00e43b4847c8103021c08586d706f60594047828d06821e1c1ca905f0c0e036ca3c810702ee08940e7811f06c6053c040411f896a19ba043c16502161b5c1bd808f051a0e5408f866f0dc2021c2b983710451047e047828d0233042c36b837b02ca4894040410b82ca008c3d740e9855e17fc10b409182c603a40478083004602443d2859309e215f2074c0e902c6008c0478119023e1e14358839512da3eda074c0e90232058c01185170192023c041858b0b2615f42b6810b208e47c417683190a96230a08fc163023d04660748537010903a6074811902c6023c76e80e1125e05448fa81328233008c0b18083011e0214074807d06923b74880811f03ea161408c811b026647d40ac41198936046208fc08f00cd04661db87d1085a03ae039909c81d303ac0b18395072604640748151113604cc09883ff015903ae0b18395023e03aa099c07d072610ba075c07d015a0464443812302a24be449b80eb02863a82091c07d07b9047e0b180230f5e047c4438163011e0e5403e8123061a04b61a282ca82471214042411f872a01f41c9811f1c5e05443ca411f87260e540748151023d03a603e81e701d213ca08fc07d028a21eca49411980fa061474f815112490366a778132815b058424740678046019c2c5818b0f5d019e1ca8067015a008c138825b05ea0fe411240ad80460e4ca00809502461eba033c03303160bd41bc86490106189432d84270f7d01561a484510726132c78185810f0900ce011866d09b60aa41af872f0231008e3c087ab0f52023c011839502b6086406c879300aa1a94249839305ea123c7ee806705960c9401983cf1fae4ab43b88fde80cf47d40a8918b277901563d5808f09760e543d482f500aa19b42d582650b1501563d587a905ea0de4011805500ce11d404540558f56056c10c80d90f260e541c98fa7011e12ec228867106e2008c06487a905ea1e04733819b048e08fc7d281bb0202091402a8083023e438435a90d10d6e163c2c98751100a0cfc056812c833711442fd8f7b1082164c86f93fb0d6a1c9c35b819a82b70384011c7ab0f520bd4047802304320e5406c815b09760a8c135845105520a8c13583950b4603540d4415b88ae056c45740238f561ea436882f50046112c41c434b8c121c2a16bc2d70f41077e32886f90dda077c0b8433587fa39b2160c89305810b262dd821c813311cc2a984710ab610f404c85f8854f14ac1b08731097a20bc22083a700fa18fc15741ed8592519a0c5c16301df1ea4091818b01de1f9445b84190a8e10641a5853083170e5404787a90b3a048c26e836d01aa021497990df075a1acc112841d055903be0b087a9024603bc2a3808501aa106426786570fce02ac3ee814d020e1462077d04301de0cc41b6818a81df0db41ca816128f20a9c821812301dd062e0918085072a048c19a80ef8682023c2ce80950316147c06a932f0fd21f9c3ea87cb01de0d2c2c781ed28f50d2e267872f0695147e2d482630a61062e979818b0bce114219ac3350f521674249844b044a4bcc12d851d875a14c228cc34926b90b5e46b87cb05ad12d61d6853e80af12d402b43f981b605821d2c81f1ec9089e8ef8226814f) (ReplayFast.packedGroup 6 0x5fc1e285cb107e09ea0d7c09507dd023609480fd01190676266837f200905f60be819c83030064076818082fb05f40d78ffa81a703540698c16835f0fac803417d833a0fc41fb8ff0809f03f40be800b009d06a603a906880732e3c01c419f843e50820cecff9200a0fb4809400f83da003a04cc099001d066e2dc800e832b139400741918a36003a0c5c5f9001d05f60ce800e82ef1134007401d803a003a0b6c35d001d059e3f6800e82cb1db400741638d46003a0b0c8ed001d0576354800e82b708bc0074143a08a003a09cd28d001d04ce8c6800e825742ac00741298b3e003a08fc535001d046e29d800e820b14e400740fd8aea003a07dc7a7001d02e63d6800e814b120c00740a18b6a003a04fc57b001d024e2bc800e80eb15dc007404b8f920f9412740338c5a0a52015c00f0aee18a409540298c6a003a008c0fb082a011404f400d801e167c8c690c512510006007857b03aa0d4c0478011001a00a4a0a8001251a417c42e817b00560dcc14b83370ac204140078d6b1a3205142de8dd28057003c9078309026e172c1a285bb07ea0f0c29d83ca80030034008808f0622042c0009209015900061a981d5000200a400882f70216023c188800d22f600941f2820a8003023c1a98333065e05440004029801e00ac0be808f0022068c1848079002a003405680290a760282015c00f002201ac03a808f03460c2405c400d801e004404783530af60034946905f10ba13040158033034601d418483450a7216ec16c84348067003c015817b1282128c90783bf0b9618bc2dd84988057482403c8940801b003c008800d001201e403a817d101a14d42fc400d801a0044047835302f600cc13c8233001e00ac0008711053204040d288ed0236012c27e87b080670d4c0ea80a5022a216a000c1d5119e000419b402b83aa18e4907837305ee0bc44678001800200ca006c011011e0d4c0068015094603f408780fb0056483c0d8831500021bdc019c2c30f6100ae007859f0c7218ec28a40118022023c185810b01260d4c0ea802b04f200cc8cc80a5023e00eca49411f802204dc8cc827901b6024c45890bf01f6451440682bf023d00ce1a9842f017e00cc0a8938a8057023c01587b0824f003c2cf857b0bf203ac2b2411f801e15ec03d824f026e46742cf85648127042c007808f012600441a9857b0612505403680ac8127003c00893c906a615ec2cf8093007e203428680ef80da505206fd09d049d024e007859f00224f24015808f06a60754946809304f208042e1820700da255c2fc85110e3a08ec9eb85110e9e003c18485bf01be1e5c498821a81bf0c248244093801e0d4c946857b2316417c2cf801127920754127824b233a0cac19786f70aca01b449d402b802207fc01580df001e167c23a80952792022c29c806d073e255c10f83d10125037e0078475011e0c2c045806d0b7a02b2015c10b005502862dd8434805700ac008808f061607fc05080ad804a04dc3b4820a8143003c3d3857b01420f1c9eb81328143003c2cf87810af603bc1e8822f0a360b8c009904a8057003c008808f061607fc1a987a70f02078c2bd83cd005602b41e882ab080a0ef420187c72966037c2cf83d90936159484e8119023a42fc94680a1233a41241308b7502ba298208cc34505a5037e1858025026e1da41cb80df08b2186c7c740ad801e00ac008808f0616078c05686130b9618b431b83d7004a04dc2de80df885e227c22c88650eae17c47978e7d1f1e04a40cf40ad801e1e9c23f811f001d00ae0078011011e0c2c0ff87a70056037c32980ac81bf003c015830b0f4e18b4056402b801e0d4c1e89301076100460078011062a0dcc0ea88cf03fe1e9c1a9857b023200ac946885d02f6475c03b806f0cd6095410383990412049c2df84c68057003c1b981d50022233c08c82f3062a07fc3d3857b0c4600ac23f83c7073218b412a80df0b7a04ce11783d10b7e085a015c1190c4600440ff808f06220c540ea837306a6224409393010d42064400786230f4e054427e81330b7600ac29d83fa8267003c2df800f055e09ec1d8942110d1049e00783d1023f16fc2614119801e023c18880110f4e0c0425b811908ea16fc2de81668233003c00887a7011e0c4418084b706a61e040ea837311220b340f1811903621a840c8811f09fa029410a86130c620a7412b867104aa009443e94b30912049c78f8f2d1c9a3c6c2f8819e823f054408cc00f00221e9c0478311060212dc0ff831503aa0dcc1a98891251a05ec08c809510fa074c0368255040e08242da85bf0b7a395c4ab89328233003c05cc353251a16f41a24011801e0dcc047835303aa004494680b90622070c223827903a2084c125820f2316037483187c7068a01cc164410b8b7a003a077c43103e502fe2df800e8163084400740938b7e0392048c4af112e349a008c1d506e60d4c448808f002202fc04987b08023023c188837306a600440d8917306660bea008c08f062202441a980db018a0044052823d01de043c08583010c4621a402c865b0162003a085c1d506e60d4c4488e5681df003c06d857b0b3e20349448559053a1b2a052c1d523ce41b2008c00f06220dcc0ea825510fa029407d91730022037c21f84a50a16000a052c00f06e60c0417d8333052e06c4052824100b2196c058c5bd08c6)) (q (ReplayFast.packedGroup 6 0x29415783b908d61c3407691df0071066e0588005003e017405e819b051206f408283e510d506f605880a500ba001400f80bd03360abc22e83b9057201d40da83e500f2477c0e59161283506d6144812f032d066e0528409082600f407240bd89d602f20b5c38f10d502f602e80050b91017605880a500ba18b420380bd02ca17fc1498393072a03ac4b0416580ea059205ec0b1080e18b400f8005014a01d405e8165803216bc3458654817b1044203805d014a18042ff8651052602f41448067018705440ab84e6817b10fc02e83e500f2482405e80450a460a240b240bd927e005a00fc0050162029403a80bd018618b434982930b5e158c00c8651033605ac03c91df242e007c3d8416b80ba05ac1c9839500cd05ae0cd86510f61030e27580bd016202940b54091812206f423b81b51b5902f603a80b1014a030c05e8037080a0ee4203845d039600141f294b10a4a04320e5c12928420f641da881c838b01d400c86932a5500160e580b1038a001441b905f2365072e05881c5014a072c1ed810b22c60aba0e5c0b1014a07140df80190c1604cc08582c4837f01d40df41c5814a01d431684070c0a00640dfc43d0b5e4b1c2744005800a042c05880a500ea0abc03183b907761f1c8d98e5d23524b0c2a991870aa2168400c83db03b106561018201026505e600c852d031d02c6085819502f2025405841958c5a196430280bf240e017486289b082f3483405f8179032a18443e384ad2352127a0cac037218a210a0bcc037218a02fc044891e829f053c7d8416b82160aba0aac3b50772000a0a5c14b1caa11440e28f608297052c73c81c11ccd052e0df9444815f052c1b0910510561f7441688031052410c4139037017203ec14f819515c205ac0aa9091021a151491a874f02c2047400780af150a0004142949b14ae05e434880830eea07320cad03d0832003a0a5c0b901f60a7c36b89cf19462aec397816b02aa05b408687db100222d446191350296003c1d680d5180243840008775050a2d2409781791131052e1b6859d249e1dfc3a787510c2e17ac0b0811d0d22271c0a5865f010a215444783e882ab149438f8ca315761cbc0aa416b82d603ec05c8c9d19ae003c19c80b701aa144a0b5c0fb053e02fc25487310a561ac4085901682d310b41f740d381a6082a0b2c73b05aa524a0a7c3351f5d051e03a83b52166006400a843d27d104fe05f8fae81e702fc7ce409b8b9e50b200ec25d20aa148a007c0fb0172003c012801d00ab4fdc55e401da7ee148419e8aea801f042c04d805501e6133c0428361003a0cf4007401d80060df40c9882b020e1f7498e801c81e703cc04d4055813603cc05c809b021603ec05f805519d22bac04282a7244a16743728c5118fe308c0b4809516ee04bc297405581360cf408580b906c2418405b92250b3a015463b94cd023a04fc3a7851106220f8a09fc34f05220cf4001836120c20df405b88270b3a01542d2903d206e41aca66811d18364af4359874f027e03240e5409b8172026c05c80a102162af42ce836d029e4bac46d87eb288204748f1816507b2051a0b2c0b905ae2d2a0a7c0a102161d3c8da88f7023a051c26780850fe1051e05c80fb1956489462f849b021602fc0f68c9b1f0213e43e8409b89de329455e922518be02e405f810b157a03ec655872d0ae2028436b809b118647c4a038c39175e05a407088df1df5026e55e859d06da493c3aa875113aa40f481b87b5257a460c92d86610136208c1408683169619143c440f38142042c07d80b9017e03cc1b0814719d214ac1538c51069e2bac912859d18fe1b941488c2306e605a45bb812f17aa020c98b833b03261fc441394cd020e0474152939d0e9e057403280270db615842e183df0e75051e079800f8936028408580fb01722bac912859d054a003c63f86e5104e3144611838102d204ba079c33d06c20df4413903720c2027c050810b028e04740b2814f054a4bac0b5855f0936128c250874f0a220f641eb8b6f04da03cc66583ff09a505961b09061028e047419e837d1052410c41390370142042c07d80b9017e02dc8da874f246a15141d78164828f0cf41b0837d10561f7408580fb017202fc02a80b7093605941db8f810dc6041c0a881470329089687281328303127409c41438942060207cc87704a249fc19380c7027102ce0a1918102b5001e1c092fd06b620b441587d50fba03d40a5814d016603e4003408d823e0232027c2af009e09ea10fcabd244a317a10dc47b1dd908560f381870a56183a109c10507c9051673a81451fa9084626b88df0e461fe405b420f867a1572073c185041e102426a80e703c9083e0c2840904090836029818084172b5c06b8a84840f0fbc281827a83fb0d8483041f582522584165916123ea0f641cf41f38ed218c43b2871b05f507b60828129093605b4461924328fe2ebc61c849f02d22504070822707b204c44ab807a82cb2af456b8aeb06c20cf42b9906106fa02dc414904321224ed454d872102c907ae809900709c63cf2092c7c3190a049457b41e7914612fa0c1d4392132060a0e8c28907220a1a0e7c3b9026507261b9883c83870c4436d830e8377013c7ba827a8367103c0d984e109c63cd20d9c4b91e61013e0bf89090006126c09480fd0aca0d541e188710012013a0bfc76b0766) (q (ReplayFast.packedGroup 6 0xe403191b30f8e021c002834d0bae0164015807112c10166293830e807308741098216803f009c00c80050136052c188830f05d6007c01c87b103461ce43c185dd0bae1cdc0ba82c106a20a6c1f2831d0846005a01cc01f000a026c0a587830bba175c0d680130f6207841a88236803f007c0024027803200141438289046608b4000834d26890066002809b0f0617742eb8019050e0a24013819525921f1c0ba87b0804f0754a5983530bbd00660858019000a026c72e8311003f17742eb87b10d4a05d200cc0050b9e085c04d8268802301d4094845e800b001400f810b011e006402f80a500b205a413d860312d6195495a8027007223ec18780912366544c00880e1037214ac0f34091861e51ac043c0e1018a061202fc0bf003e042c002827b0cb60066002810b017e007c0b4827b0032017431586f900be019e0ad802929be154a02fc10b0032001400f800f021a0dfc02f84cd1d11017e00c808480bb02fc13d920b02d1006600f810b000a02fc13d864f02d2180c05e845d041a0eec02c808f01f61bb438394af02f200641888067286a258202dc30f0159006600c80530dda12cc0bc8151295900e6013830f06220a1c14481d506e60a4446787b0805708741ac814a804f007c04180a51ce9007e085801f0056016c7a38491007200140138e570281016e02d8024804f02540028039005600fc48284c10856009c05c805d236609fc389405d805603ec00f8095007e02e40028039120a13040cc8027218614b400c863d0e9e009421583b70a4a084477d403f807200bc02e402b803e009c01c800502163d1c248810d011e0a1c2198204803f00e4002802b005e00fc04a805d003e17fc0e788ff10c6062a00fc01f114e218c2e384e880bb193c3288164807f4644015c02b020a0252015c095011e00e40138005120a00fc015828704fe475c34e8553031500ae01f8005007224148eb818b0aa600ac34e82230f6100ae0028039120a130401390c308560edc8d9802a807f001401c842b076e2414013918b02a2130482f91b304fe00ae5c782150715009e01c800500ea00ac04a802700ba04a408283951de200f4260808b23ae255c288818b0abe158401f842b00be11cca948151018a0a2400780fb04920e9416381ab01aa3b5a02fd2c90e024ab48d5828903a253c4000403f807200bc04384e8807b00fc1dd803d120a11bc23a905f089211c202ec10b005600e402e802f00be021c13e812b08e1021e38380c50511017e1ca802a80bb00ac7a38491004e025401c800508562414260805d04ee46cc20b810c80bb009c01c80250a4a3f52013c02b012a00e4002810b071e009c14487070dea10ac482830f077246cc260887d0116475c1b98f5304aa077434a802500c20014007804183d606dc29286891f25009e015838f1de2010404a80390002417c062862302c60714013830e808300ac7a3849102160e3c00280410476230472b81c2808300e41c7802504f2078c04a84450a5a01040178195061e0c440308373053e060c0e883c90365010601c838f012a10ac48283b9098200640e8863d06e61da2015c02b0082010c0028039012a1304045887d083e0ee4127806901da017412783b901da0014288883d06e641fa02ec24f004a05040e4876e805701040218005005600e41b8805d012a1304045887d083e0ee405c88af00d2063c41e851100c2070421087c480bb0dc40208043000a0254260808b10fa107c05c8069107a1444129810c808300e404a80050056042c215402b807200bc0154039814a0252015c03900560174020824f014618bc1b982a08083462c23884e90abe10f400c862b012a10a4327802900be04348328023008100ae2ff84712316170c035824f012a194401540418a46094a01cc03903aa01042ff9315106a0fcca4840418072017429688cd00810176076802a80830754843824f0646021a01cc0410c0a06fc00c86290c5e21f4127401f914e1442008c24f06e6093419881db20c6071a002c0b101fe0ee4008801f00ba00140528075007200640e2843d08e6199c01b84050b920a240a580a507720ed40489209046e1d6c0a983dc812300dc0da4039816203fc01b8011003e0174002863b296605ac05880ff0022007c02e8037000a18eca59809107ae18dc081814701420edc23387930072129a0a3c1b506a64c42081c01f0f6103fe0588011003e0174002813301fe18ec1ed810b0206187c1ca812ba1b61a943d84103814a0abc1c981330f621e643c991bf09cd03fe05880110266007c02e80050bb61a4c07f90db0bc6187a07fc3e52412029409581050e321ec41ca818880bb18b42038224803f004405880a5003e101c13e401f802202c400f83b9017a0f5c31d805c817b01d400c843d09a5017605880b9003e00dc00294b306220edc1dc801101f61d0c1dd80a500ea01742a89187028e0f6c115405d816202e400f8037000a52cc187831105220edc1dc801101f61d0c1dd845b00a618dc1ed805d003621a40e181c7065a0384054405da96608ac1884039861e040c07f88e109cd007e0588011000a04cca6a8133014a1c04389401189d602c40cd80bd00ba007c00280a5007209fc08582af076e0ee422e820d0c6e18ec1ed80fb296602443a1830f06220dcc0e18011069e139a01cc10b033602f402e801f0162) (ReplayFast.packedGroup 6 0xc3c188834f000e0dcc04f80bf00360764347831d025e36fa00dc007000600341878311069e006c082837322c200840ed831d0496158417482eb007100868b0800d000e000c1878311069e006c1eb809f06e60a448f980bf02de110c08580a11282031c02382b90042139a00dc37300360162010c6510e2a0f5200dc09f2ad6119409a917b05d2092c00d815903aa031a00ad17b28310046012830f0ed200ec3ab8fa8801b00340128003000e02fc008810b00b605a413d83730e0e1bb40148021118a00540d1807b28d6521404840219dba01240734015800e000c006810b00b60dcc05f801104f61c1c376802902d2231401080f9085e440404080148043001c010810f03b611e40484029aad6119407b917b01f100460858ef1001a027c003805b06e6004438386ed04a24bd419394148023003402d8f4709223bc40018007017e241421584c10116004c00886c70d921bd422185c50033028404f887502e100467a384911de2000c00392f500223d4c1c2827906e621d417d813b0e16005624f8310801b02fc082801504f600342154015820a04a404f80070e0e193c32886f90dda0ed401985650a1a00a407b82f901bd003605f810501f604a4001800f000e01f47788f91008a010c499870b0696130404591d70b96062c288839f0ac21d3c1b9800d0e1a0e1443b825703f6021c083801506ea0e0405b93b9105500560b980d521c1003600380bf0dea074c097916c8007001c05f8003002a003404a8ef10032041401f802f007a10ac26083b903d100be04a803700da0f5c2e18053026500360038003002a04a404f80bf005e0414006942104f60abc0aa83b906ca00cc2b2846901d60612006c015017e00bc0828129000e000c04f864f0ca21be437683b5006615940068169077600c2019c55f028500c600a8129017e06a4234850d20c6017c008402f8216001c06d8003002a02fc01786f90dda00cc02e81690c56019a017c0bf025e053a006c1050252001c0758407049e482438c800c80330054001809f000e02547a38ef1003200dc03683ff282a04cc19183270561006604a81050f0604a425081a9017e143401e880f2791005600380db000602fc01280150dda00647a3802f25ea0ffc13e4019806202fc09780831cd9005605f800701b6000c0128031000a173c02080150032042c16d827a808349349c8818e806304bc9fb809a802b009400380db00063d1c7788491002a04bc007809b01aa125a00ac00701b6000c00285cf0bae10340978095017e042c9ab84c103f21142001c0a10216000a008c0bf061e00c2001c007009a506c04f80bf0e021bd40018471002207641888031006e0b4a008c007017e1c0400184710dea0134020807700f20e1400a83b7093e0c4491d8010802b013438080bf08e200dc3838015004a0f6426781ee802b001c03c803701b646cc12b80fb000e036c00a85252961010600380db017e1c0400184712366154c37a870704f601a4286802500c201340038009017e09ec2608471012a0edc034825701f6036c0078041002b003c1e08375299e40ba001c0bf0dea1c1c04f804d01f6001c06d80c101ca46cc22e800304f602541db933f017e030c018400380a202fc38380c101ca117400386f5009a027c03b8079070a0054488800300220dcc1828486802b014405f87070182039400a845d000e036c8d9809f076e0f641dc83db02aa0834234871524a2030c1894051817e1c1c06080e508ba001c06d91b3013e055c0a8804d283603ec00b85c304f601441db83b9039642cc85a94a309ce0c4a028c09f1222128c1f0404d813e02fc778870102161c1c13d80eb00e64584239404581fa126c3824011812a02fc1878748800f003c2cc80b9000e03ec044804d000a011426b80d701aa237c0fe833d073a02dc2908a7f021604349a681150021011602680e10216001c00284f7011202e487f800f008a028a026c0b9000e022407080bf013a061c0128051020a031434e905f039e04cc026805f08c1001e003800f00d602e441d950f001e28dc07d8a4d165209bc997406b8e8a295a028cb8f04fe3b8a003c0b901c2003c05f80fb000e1acc37a805109ae083c46f40519dc6437ca4f4007814601f408580fb0172022487f80e1001e166402284d701ae035446f80d1019a034c2b9949f11d20cf400394cb0ee65332022c0bf1dda3bf418783110d861b04166834f282a0144035806d00d23b7c77b81e50089028e07080bf13c2003c2cc810b01f602e426b88df067a53342908025010602fc73a8e8d056e1dd43b98e8f1d2a1c1c15d89b0811302fc04a80a30112133c0858e8c814703840c380bf012a021471e409da7ee527c04dd2fd14a5024605f849f0319021e09c815d062212aa040c049013901c6246804e80c7047c04284cf0902023432d8e9680af0e04416882b108e1f743e5852b010a12040a680570efd017e03a918708e6203c22787630ab501661b990b3216a0e2419881c6808b02040d0403987ca05dc2874031801e3f3410d8fda8057003c65440278a0a42d200fc04502be06c4018400d8c5e0ed41b9825124fe0f5419884a10ec20bfc4078251064e0cc437c809f014e0304006401980320014013810b04f64a1400f4027832e0064303812e803f01d40bb83e508be482200cc0050136173c00c8027003e)))) (q (q (ReplayFast.packedGroup 6 0x1600280d5011e038c20c93fb207a01844138019003a00b41c0401d811e006400280d501c60db42cd80530e06008200cc00501aa437c00c8035010e012a00cc005083240f441380e30702218445d805b003209b400280e3004d00663c0801c802b0edc2fe80450075004e40381f6800b00bc002802300264fdc08640138f02004c00c8015175e09cc25892250b3a13ec4138ba5019240f481b816d288248d492d8bcd023a1d3c35980570a563d4c08281a500162c2c019924480331e0402581ff0002219c22980190b3a489410f8c7718da09cc25880570ade13ec413810500e2032481e903700ce10dca2092350946075c08e874f2741006691280608027167400c801f005601a415e8012803f48942ce80e127ca300c5f982730962209c81e903702da510491a8c1b023a1d3c02b852b00820414033855b0946075c0bd8475017e07ba00cc01527ca2e42002c08f005e00640028085099e007c19d8267044220b41b487d50063041c99b82d0803f0064002802b000f12040858006803304343218054800b006400f8031094200145a54031803200ac135810500ce1f4c40088a900622d2c32491e5010607c2018d2771695007e00c802b04d6041464d80b50d0202fc2ce836d00fe0c7c4688c030196033c35b86b5003e019c3e993091695007e10f8c9b06ae27543c0849b09de32941e88ff91d7a00c400f83a902123c5a018c36d0b3a1c943a8924e803304141338221104e20b481e90370faa00c42ce8067288248d42af84a3094204743a7851107ae0f6401e83d1017e00640558151024603d200cc1e3007e1e4c00c403f85a2078c104928100220aca01ec105014a01942ed83ff007d00c6110816d104d00be047804e801b02140a64007899e0034003401986ae082408580bf006200f400c802e810f1e04027400b8016012c008404581420112031c0a11221000e0018062803b000c00e40818006049203dc003060d01e6001850680ef000c1cd40758142029a01ac003006901ce05082ce80e302843da406d81421d9a035c0a1060501a600188e480cf02841524065814203c2030c0030ce9017e0018a8e80bb000c562405b80061e5a02cc0a10ac9014e0018bb680a3000c130404f80061ec200dc0a1003501360018a8101c21b4455e80bf0d79012e82a80008093000c1eb862d011a01c2023c0030cd21b2a021c0a10936047c3b393dd0a1901060828131274100fe03a8098807b000c074403b8006085a01cc105033d00de00183aa8067000c23f4031800608c2017c42b02f900b61bb82b48053046c7c0400f801e2ba2013c003171500860018b52802b003c5e94013801e3082008c00305110036001865a8017000c14340098012045c1858026801302fc1ee4007817e404a001c0b9001a003c001800b012a02fc1ab834f000e042c02790dd035e06740bf849d01660092003c003001602540048006801b000c0058095000e0034004c10b001202fc02781bb02d243140398707051d00360058095000602fc085804f21ba06bc10381808017000c04f8007001a002c13c8011061e0c441a78291002600840828014802700340088311069e001c1878373052247cc001801280430044187831105220d3c003800b04f20034001809f0042005685990b5038e00544344021801a0044188834f0032001c0058279000602fc1eb87070e021bd415791b30042054415c84e72a0618340884021800e002c13c91b3001a0044188834f0032000c14f830f059a027c10c80bf0272127c0ec81130796057c0ed85e90ac602a411a8d211b5200b40304019813e03ba008c007001609e40068003013e003c05f801100320f643808021282a04ec01b834f06ce02bc1428a9909a230da010c00d002200640828021004f02fc3a44021801600440068019017e1424383810521e5006e84e85648033001c1b983e5003255ac13a8385091500661f2800706e617bc8be86370801004600680bf002204149728387004900460069209001602fc00c801b002244049f387488037027c0038ef100da5054193889c8033002c006809f000e0c8c11c80ef002302fc0088137023100460068007001609e400180bf07b20b4c06c83448017003404f80bf0032006c0058011020a0f5c0108323004d008604f800b002200341eb81052412006c00c80bf0042009ea0a81f48043001c193828b02a60a0c09e400b800e027c006801b0032000c05f8373004204a40178501004e0ca40ab856501d60c5c005808b0309009e014802f05de001c0068019003600842808027013e0f5c082812906e603ec00180bf282a029c3c183b50ca20abc1de94af062500be0138007001a006400d8021020a027c05f8425282a04b2013c029001a001c00c801b00420f5c04f810502520dcc00183e709fe0bc40178031014e009c0a98317085e002c2604031813e02fc1949415068a0612017c1050252027c00380bf1dba037484e8127048e077c1da870d0c120392014c007001a006400d8021020a0dcc01483e709fe45f41988333024e092a014c007001a006400d802102520dcc001809f05fa17bc04b83330a0210ec335402187ca42d4865809680370064006800700ee0f6c03c83d9009600441b981f30bdd00660068003000e0c3c1888373069e0a448f9801b0027004c03b83db07b2019422180188037) (ReplayFast.packedGroup 4 0x76006812110ce102c08d8025026e1da403b80810da9005e00294a9003d00360278005002e01740068abb016e15bc00e8a6b00f602d41358abd034e209422a401d800a005c006801d15021e040258aa70eb201e200ec00500222aea00bc005001a007400b805100be28dc0074017800a0074a5080b700ae14ac3c092fd0052043400b8105005d00760028781003a042c02594a9016e14ac017401d800a02dc00b8029003a00140134029800a12c441587cb04e614ac3ac835b243e296200bc00506c201842588827206e00aa008ca37157900360028781002200a405b802d0a560e0441587dd25fa043408580bf001a005c08381510292053408e807d007207bc09384a10bb6154a00bc02d05a2226c05d80c1002e01043a787630ff61c84039400d805a0e0441587dd105a1f540428031001900be005813e80530044014802d800a52a40ff94a0805300140088381104e40dc1b0802900c200ae8fb8aac80530014008838110561f2c05b852b0eb20d6c3be800f0c922962013c35b001d004600280b70a560044002804d00b90046002805d03fe29ac135810b002204fa011c0a502360edc014843909b100863b487b90216406200fc26b14d5006e3c0809300de006a00ec005006d0056052810500290036267800c80330edc052811b0485)) (q (ReplayFast.packedGroup 3 0x48f455e4007801e001c006804f003a126c433811b017e002c185800900364f240a282d302a23c4a004c00d001e001c08d81910086002420483a0801700340078273000e013c3c0801d06ae005400f800b01e5007e24d80fd003e058417282df00e9007e17382e100e90076012800f04e64bf2007c00d01fa013c1ab801d00b60ce400784cf010a0d842908193021a041c08f849b0aaa018a007c005001a046c027801d00b60ce41ab878101fa0d84a338521104e043481b88510936005402c8437004e007c0ad800f003601240358bb5008e017c030837300ea04041c2401f800a007a013c00500da007e3a793ad001d) (q (ReplayFast.packedGroup 2 0x2c00080111501002e0028abb00ba29ac00b807b067e2af491e81a70636004c4554009804a1494003804f001a002420580bf004100260028025000e165402e804f0f022a548b48aa70012012c540825f07061f7c03f4009800a1d5c02e8abb14d6005c03d833f0012235424a4009800a017440381f70636) (ReplayFast.packedGroup 1 0x11e0014006800700ba013c0008009000612040b38025002e1d5c83e8abc8013008c0a88018800300140038abb009e00340048867152a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33268 : (runProg 6 (evenMask 217) (s33268,get4 s33268 0) p33268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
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
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h60 h63 h64 h72 h76 h78 h79 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33268 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3508,Z7752,(R u1 Z3 1)⟩,⟨Z1133,Z4583,Z1133,Z1133⟩,⟨(R Z1844 u40 40),Z5533,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2550 113),(R Z6604 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u12 (R u8 Z152 8) 12),Z3765,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R Z1249 u84 84),(R Z5224 u79 79),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z2001 u40 40),Z5688,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2750,(R Z6840 u40 40),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z446 65),(R Z4216 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,(R Z5313 u84 84),Z1410,Z1410⟩,⟨Z2230,Z5858,Z2230,Z2230⟩,⟨(R u128 Z2881 128),Z7154,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z907,Z4374,Z907,Z907⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5403 u84 84),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6272,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7572,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,Z7821,(R u65 Z31 65)⟩,⟨Z1156,(R Z4632 u103 103),Z1156,Z1156⟩,⟨Z1860,(R Z5562 u103 103),Z1860,Z1860⟩,⟨(R u49 Z2588 49),Z6680,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3821,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,(R Z5242 u79 79),Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z5721,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2778,(R Z6924 u40 40),Z2778,Z2778⟩⟩,⟨⟨(R u12 Z516 12),(R Z4240 u79 79),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5332 u84 84) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u12 Z2249 12),(R Z6000 u40 40),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2946,(R Z7332 u28 28),Z2946,Z2946⟩⟩,⟨⟨Z962,Z4416,Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5438,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),Z6404,(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7637 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1187,Z4702,Z1187,Z1187⟩,⟨(R u109 Z1917 109),Z5610,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u60 Z2639 60),Z6742,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u78 Z291 78),Z3868,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1354,(R Z5262 u79 79),Z1354,Z1354⟩,⟨Z2164,(R Z5766 u103 103),Z2164,Z2164⟩,⟨(R u63 Z2804 63),(R Z7011 u40 40),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4280 u84 84),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1507 29),(R Z5357 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6072 u40 40),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2992,Z7377,Z2992,Z2992⟩⟩,⟨⟨Z1002,Z4488,Z1002,Z1002⟩,⟨Z1756,Z5471,Z1756,Z1756⟩,⟨(R u49 Z2490 49),Z6468,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3323,Z7679,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3718,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1212,(R (R Z5204 u79 79) u84 84),Z1212,Z1212⟩,⟨Z1962,Z5657,Z1962,Z1962⟩,⟨(R u49 Z2693 49),(R Z6810 u40 40),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4190 u79 79) u84 84),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1390,(R Z5283 u79 79),Z1390,Z1390⟩,⟨Z2197,Z5809,Z2197,Z2197⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7107 u28 28),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4326,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5378 u84 84),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2323 109),Z6160,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3041,(R Z7516 u28 28),Z3041,Z3041⟩⟩,⟨⟨Z1091,Z4536,Z1091,Z1091⟩,⟨(R Z1813 u103 103),Z5499,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2517 113),(R Z6540 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3439,(R Z7712 u28 28),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,(R Z7771 u40 40),(R u65 Z19 65)⟩,⟨Z1138,Z4593,Z1138,Z1138⟩,⟨Z1848,Z5538,Z1848,Z1848⟩,⟨(R u113 Z2554 113),(R Z6620 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3773,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5228 u79 79),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2073,Z5698,Z2073,Z2073⟩,⟨Z2757,Z6849,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z4222 u79 79) u103 103),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5318 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2235,Z5942,Z2235,Z2235⟩,⟨Z2885,(R Z7180 u40 40),Z2885,Z2885⟩⟩,⟨⟨Z928,Z4388,Z928,Z928⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5410 u84 84),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨Z2382,Z6352,Z2382,Z2382⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7581 u28 28),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,Z7846,(R u1 Z36 1)⟩,⟨Z1169,(R Z4642 u103 103),Z1169,Z1169⟩,⟨Z1864,Z5572,Z1864,Z1864⟩,⟨(R u113 Z2602 113),Z6704,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3826,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1333 u28 28),(R Z5248 u79 79),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2136,(R Z5728 u103 103),Z2136,Z2136⟩,⟨Z2782,(R Z6971 u28 28),Z2782,Z2782⟩⟩,⟨⟨(R u12 Z522 12),(R Z4254 u84 84),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1488 93),(R Z5338 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u12 Z2255 12),Z6012,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2952,(R (R Z7345 u28 28) u40 40),Z2952,Z2952⟩⟩,⟨⟨(R Z983 u84 84),Z4442,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1729,Z5449,Z1729,Z1729⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6420 u40 40),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 Z3305 128),(R Z7641 u28 28),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1194,Z4716,Z1194,Z1194⟩,⟨Z1931,Z5620,Z1931,Z1931⟩,⟨(R u60 Z2646 60),Z6761,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨Z1358,(R Z5268 u79 79),Z1358,Z1358⟩,⟨Z2177,Z5781,Z2177,Z2177⟩,⟨Z2820,(R Z7045 u40 40),Z2820,Z2820⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4293 u84 84),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5364 u84 84),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2299 45),Z6088,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2996 u124 124),Z7489,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z1013 u28 28),Z4498,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1762,Z5477,Z1762,Z1762⟩,⟨(R u49 Z2505 49),Z6484,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3331,(R (R Z7689 u28 28) u40 40),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1216,(R Z5210 u79 79),Z1216,Z1216⟩,⟨Z1968,Z5668,Z1968,Z1968⟩,⟨(R u113 Z2719 113),Z6819,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4197 u79 79),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1394,(R (R Z5288 u79 79) u103 103),Z1394,Z1394⟩,⟨Z2206,(R Z5821 u103 103),Z2206,Z2206⟩,⟨(R u128 Z2868 128),Z7114,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4339 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5385 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2330 45),Z6188,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7531 u40 40),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z1107,Z4547,Z1107,Z1107⟩,⟨Z1818,(R Z5513 u103 103),Z1818,Z1818⟩,⟨Z2522,Z6552,Z2522,Z2522⟩,⟨Z3464,(R Z7720 u28 28),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3559,Z7789,(R u65 Z23 65)⟩,⟨Z1144,Z4603,Z1144,Z1144⟩,⟨Z1852,Z5546,Z1852,Z1852⟩,⟨(R u113 Z2558 113),Z6640,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3795,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1281 93),(R Z5233 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5710,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2769,(R Z6858 u40 40),Z2769,Z2769⟩⟩,⟨⟨Z495,(R Z4228 u79 79),Z495,Z495⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5322 u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2239,Z5968,Z2239,Z2239⟩,⟨(R u49 Z2895 49),Z7231,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z933 u84 84),Z4396,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u128 Z1650 128),(R Z5423 u103 103),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u45 Z2386 45),Z6368,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3183 u61 61),(R Z7597 u40 40),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1178,Z4656,Z1178,Z1178⟩,⟨Z1868,Z5579,Z1868,Z1868⟩,⟨(R u113 Z2612 113),Z6732,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3831,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1342,(R Z5252 u79 79),Z1342,Z1342⟩,⟨Z2151,Z5741,Z2151,Z2151⟩,⟨Z2786,(R (R Z6984 u28 28) u40 40),Z2786,Z2786⟩⟩,⟨⟨Z558,(R Z4262 u84 84),Z558,Z558⟩,⟨(R u93 Z1493 93),(R (R Z5344 u84 84) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6032,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z2962 60),Z7353,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z988,Z4452,Z988,Z988⟩,⟨Z1735,Z5457,Z1735,Z1735⟩,⟨(R u80 Z2468 80),Z6436,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u128 (R (R Z3312 u124 124) u127 127) 128),(R Z7661 u40 40),(R u128 (R (R Z3312 u124 124) u127 127) 128),(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z88,Z88⟩,⟨Z1198,(R (R Z5196 u79 79) u84 84),Z1198,Z1198⟩,⟨(R Z1945 u40 40),(R Z5630 u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2666,Z6793,Z2666,Z2666⟩⟩,⟨⟨(R u8 Z307 8),Z3880,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1380,(R Z5272 u79 79),Z1380,Z1380⟩,⟨Z2182,(R Z5792 u103 103),Z2182,Z2182⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7060 u40 40),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4300 u84 84),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1533 93),(R Z5368 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2313 109),Z6120,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7501 u28 28),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u29 Z1044 29),Z4519,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1788,(R Z5483 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2509 113),(R (R Z6504 u28 28) u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3375,(R Z7699 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1220 8),(R (R Z5214 u79 79) u103 103),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1973,Z5675,Z1973,Z1973⟩,⟨Z2734,Z6823,Z2734,Z2734⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z4203 u79 79),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1401,(R Z5294 u79 79),Z1401,Z1401⟩,⟨Z2212,(R Z5828 u103 103),Z2212,Z2212⟩,⟨Z2873,(R Z7122 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4349,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),(R (R Z5391 u84 84) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2335 45),(R Z6204 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u60 Z3054 60),(R Z7542 u40 40),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z1114,Z4563,Z1114,Z1114⟩,⟨Z1826,Z5519,Z1826,Z1826⟩,⟨(R u49 Z2526 49),(R Z6572 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3489,(R Z7733 u40 40),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R Z7801 u40 40),(R u65 Z27 65)⟩,⟨Z1148,(R Z4623 u103 103),Z1148,Z1148⟩,⟨Z1856,Z5555,Z1856,Z1856⟩,⟨(R u49 Z2578 49),Z6660,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3813,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),(R Z5238 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2089 45),Z5715,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2774,Z6876,Z2774,Z2774⟩⟩,⟨⟨Z505,(R Z4235 u79 79),Z505,Z505⟩,⟨(R u29 Z1473 29),(R Z5328 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2243,(R Z5988 u28 28),Z2243,Z2243⟩,⟨(R u113 Z2933 113),Z7285,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z957,Z4406,Z957,Z957⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5433,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6384,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R u128 Z3199 128),Z7612,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,Z4688,Z1182,Z1182⟩,⟨(R u45 Z1873 45),(R Z5600 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2616 113),(R Z6737 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3860,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1347,(R Z5258 u79 79),Z1347,Z1347⟩,⟨Z2158,(R Z5761 u103 103),Z2158,Z2158⟩,⟨(R u63 Z2795 63),Z6995,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4273 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1501 29),(R Z5350 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2273,Z6052,Z2273,Z2273⟩,⟨Z2982,Z7364,Z2982,Z2982⟩⟩,⟨⟨Z995,Z4477,Z995,Z995⟩,⟨Z1750,Z5462,Z1750,Z1750⟩,⟨(R u128 Z2478 128),(R Z6452 u28 28),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3317,Z7667,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u8 Z1204 8),(R (R (R Z5200 u79 79) u84 84) u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1953,Z5645,Z1953,Z1953⟩,⟨(R (R Z2678 u84 84) u124 124),Z6799,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z320,Z3884,Z320,Z320⟩,⟨(R Z1384 u28 28),(R Z5278 u79 79),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2186,Z5802,Z2186,Z2186⟩,⟨Z2841,(R Z7087 u40 40),Z2841,Z2841⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4316,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1553,(R (R Z5374 u84 84) u103 103),Z1553,Z1553⟩,⟨(R u109 Z2318 109),(R Z6140 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7509,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4523 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1800,Z5489,Z1800,Z1800⟩,⟨(R u113 Z2513 113),(R Z6520 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3427,(R (R Z7707 u28 28) u40 40),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1231,(R Z5218 u79 79),Z1231,Z1231⟩,⟨Z1989,(R Z5681 u103 103),Z1989,Z1989⟩,⟨Z2743,(R Z6833 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R u1 Z408 1),(R Z4210 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1406,(R Z5301 u79 79),Z1406,Z1406⟩,⟨Z2223,Z5843,Z2223,Z2223⟩,⟨(R u128 Z2877 128),Z7139,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z894,Z4362,Z894,Z894⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5397 u84 84),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u109 Z2358 109),Z6220,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),Z7559,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨Z1121,Z4571,Z1121,Z1121⟩,⟨Z1833,Z5527,Z1833,Z1833⟩,⟨(R u49 Z2530 49),Z6584,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3498,(R Z7741 u40 40),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3512,Z7761,(R u1 Z8 1)⟩,⟨Z1134,Z4584,Z1134,Z1134⟩,⟨Z1845,(R Z5534 u103 103),Z1845,Z1845⟩,⟨(R u113 Z2551 113),(R Z6608 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u12 (R u8 Z158 8) 12),Z3767,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5225 u79 79),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2067,Z5693,Z2067,Z2067⟩,⟨Z2751,Z6841,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z447 65),(R Z4218 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,(R Z5314 u84 84),Z1411,Z1411⟩,⟨Z2231,Z5886,Z2231,Z2231⟩,⟨Z2882,Z7165,Z2882,Z2882⟩⟩,⟨⟨Z908,Z4378,Z908,Z908⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5404 u84 84),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2363 109),Z6276,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7576,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,Z7825,(R u65 Z32 65)⟩,⟨Z1158,(R Z4634 u103 103),Z1158,Z1158⟩,⟨Z1861,(R Z5564 u103 103),Z1861,Z1861⟩,⟨(R u49 Z2589 49),Z6681,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1328 u28 28),(R Z5243 u79 79),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2122 109),Z5723,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2779,Z6947,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z517 12),(R Z4246 u79 79),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1484 93),(R Z5334 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2250 60),Z6001,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z2947 60),(R Z7335 u40 40),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z979,Z4427,Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5445,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2435,(R Z6408 u28 28),Z2435,Z2435⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7638 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1190,Z4703,Z1190,Z1190⟩,⟨(R Z1920 u103 103),Z5612,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u60 Z2642 60),Z6752,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z292,Z3873,Z292,Z292⟩,⟨Z1355,(R Z5263 u79 79),Z1355,Z1355⟩,⟨Z2170,Z5769,Z2170,Z2170⟩,⟨(R u63 Z2807 63),Z7016,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4281 u84 84) u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1509 29),(R Z5358 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6073,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z2993 u124 124),Z7381,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z1005,Z4489,Z1005,Z1005⟩,⟨Z1759,(R Z5473 u103 103),Z1759,Z1759⟩,⟨(R u49 Z2491 49),Z6472,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3325,Z7680,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u8 Z1213 8),(R (R Z5206 u79 79) u84 84),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1963,Z5659,Z1963,Z1963⟩,⟨(R u113 Z2708 113),Z6811,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4192 u79 79) u84 84),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1391,(R (R Z5285 u79 79) u103 103),Z1391,Z1391⟩,⟨Z2198,Z5812,Z2198,Z2198⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7110 u40 40),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4327,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u29 Z1564 29),(R Z5380 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2325 109),Z6164,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3045,(R Z7517 u28 28),Z3045,Z3045⟩⟩,⟨⟨Z1095,Z4538,Z1095,Z1095⟩,⟨(R Z1814 u103 103),Z5501,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2518 113),Z6541,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3460,(R Z7714 u28 28),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R Z7774 u40 40),(R u65 Z20 65)⟩,⟨Z1140,Z4596,Z1140,Z1140⟩,⟨Z1849,Z5542,Z1849,Z1849⟩,⟨(R u113 Z2555 113),(R Z6624 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3774,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1254,(R Z5229 u79 79),Z1254,Z1254⟩,⟨(R (R Z2078 u72 72) u103 103),Z5700,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2763,Z6850,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4223 u79 79) u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5319 u84 84) u103 103),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2236,Z5956,Z2236,Z2236⟩,⟨(R u128 Z2886 128),(R Z7207 u40 40),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4390 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u128 Z1645 128),(R Z5413 u84 84),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u45 Z2383 45),Z6356,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7582 u28 28),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1172,(R Z4643 u103 103),Z1172,Z1172⟩,⟨Z1865,Z5573,Z1865,Z1865⟩,⟨(R u113 Z2603 113),(R Z6720 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z3827,Z247,Z247⟩,⟨Z1336,(R Z5249 u79 79),Z1336,Z1336⟩,⟨Z2144,(R Z5730 u103 103),Z2144,Z2144⟩,⟨Z2783,(R Z6974 u40 40),Z2783,Z2783⟩⟩,⟨⟨Z531,(R Z4256 u84 84),Z531,Z531⟩,⟨(R u93 Z1489 93),(R Z5341 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6016,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u60 Z2957 60),(R Z7346 u28 28),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z984 u84 84),Z4446,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1730,Z5454,Z1730,Z1730⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6424,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u128 Z3306 128),(R Z7652 u40 40),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1195,(R (R Z5193 u79 79) u84 84),Z1195,Z1195⟩,⟨Z1941,(R Z5626 u103 103),Z1941,Z1941⟩,⟨(R u60 Z2648 60),Z6767,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u8 Z302 8),Z3877,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1359,(R (R Z5269 u79 79) u103 103),Z1359,Z1359⟩,⟨Z2178,(R Z5789 u103 103),Z2178,Z2178⟩,⟨(R (R Z2834 u103 103) u127 127),Z7055,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4294 u84 84),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1530 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2302 45),Z6092,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2997,(R Z7490 u28 28),Z2997,Z2997⟩⟩,⟨⟨(R Z1014 u28 28),Z4500,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1763,Z5479,Z1763,Z1763⟩,⟨(R u113 Z2506 113),Z6488,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3333,(R Z7690 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u8 Z1217 8),(R Z5211 u79 79),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1969,Z5670,Z1969,Z1969⟩,⟨(R u113 Z2720 113),Z6820,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4198 u79 79),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1395,(R (R Z5290 u79 79) u103 103),Z1395,Z1395⟩,⟨Z2209,(R Z5823 u103 103),Z2209,Z2209⟩,⟨Z2869,Z7116,Z2869,Z2869⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4340 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5386 u84 84),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2331 45),(R Z6192 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3049 u124 124),(R Z7539 u40 40),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z1108,Z4556,Z1108,Z1108⟩,⟨Z1820,Z5515,Z1820,Z1820⟩,⟨(R u49 Z2523 49),Z6556,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3465,(R Z7721 u28 28),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3563,(R Z7797 u40 40),(R u65 Z24 65)⟩,⟨Z1145,Z4607,Z1145,Z1145⟩,⟨Z1853,Z5547,Z1853,Z1853⟩,⟨Z2575,Z6644,Z2575,Z2575⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3799,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1286 93),(R Z5235 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2082 u72 72),Z5711,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2770,(R Z6859 u40 40),Z2770,Z2770⟩⟩,⟨⟨(R u78 Z502 78),(R Z4229 u79 79),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1468 29),(R Z5323 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2240,Z5976,Z2240,Z2240⟩,⟨(R u113 Z2921 113),(R (R Z7240 u28 28) u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z934,Z4397,Z934,Z934⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5425,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2393 45),(R Z6372 u40 40),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 Z3195 128),Z7598,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1179,Z4666,Z1179,Z1179⟩,⟨Z1869,Z5593,Z1869,Z1869⟩,⟨(R u113 Z2613 113),Z6734,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3854,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1343,(R Z5253 u79 79),Z1343,Z1343⟩,⟨Z2154,Z5743,Z2154,Z2154⟩,⟨Z2787,(R Z6987 u28 28),Z2787,Z2787⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4264 u84 84),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1495 93),(R Z5346 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6036,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z2965,Z7355,Z2965,Z2965⟩⟩,⟨⟨Z990,Z4462,Z990,Z990⟩,⟨Z1736,Z5458,Z1736,Z1736⟩,⟨(R u80 Z2470 80),Z6440,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),(R Z7662 u40 40),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1199,(R (R Z5197 u79 79) u84 84),Z1199,Z1199⟩,⟨(R Z1947 u40 40),Z5633,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2675 u124 124),Z6794,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u8 Z308 8),Z3881,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1381 u28 28),(R Z5273 u79 79),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2183,(R Z5794 u103 103),Z2183,Z2183⟩,⟨(R (R Z2838 u103 103) u127 127),Z7082,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4306 u84 84),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5369 u84 84),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2314 109),Z6124,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3002 60),(R Z7504 u40 40),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u29 Z1050 29),Z4520,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1789,(R Z5484 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2510 113),(R Z6508 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3392,(R Z7703 u28 28),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1221 8),(R Z5215 u79 79),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1974,Z5676,Z1974,Z1974⟩,⟨Z2736,Z6826,Z2736,Z2736⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z4204 u79 79),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1402,(R Z5296 u79 79),Z1402,Z1402⟩,⟨Z2219,(R Z5830 u103 103),Z2219,Z2219⟩,⟨(R u128 Z2874 128),(R Z7124 u28 28),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4352,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),(R (R Z5392 u84 84) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2337 45),Z6208,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u60 Z3055 60),(R Z7543 u40 40),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z1116,Z4564,Z1116,Z1116⟩,⟨Z1827,(R Z5524 u103 103),Z1827,Z1827⟩,⟨(R u49 Z2527 49),Z6573,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3491,Z7734,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7803 u40 40),(R u65 Z28 65)⟩,⟨Z1153,(R Z4625 u103 103),Z1153,Z1153⟩,⟨Z1857,(R Z5559 u103 103),Z1857,Z1857⟩,⟨(R u49 Z2579 49),Z6664,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3816,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1299 93),(R (R Z5239 u79 79) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2110 109),(R Z5717 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2775,(R Z6890 u28 28),Z2775,Z2775⟩⟩,⟨⟨(R Z509 u76 76),(R Z4236 u79 79),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1474 29),(R Z5329 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2245 60),Z5992,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u113 Z2934 113),(R Z7309 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z958,Z4408,Z958,Z958⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5434,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2397 45),Z6388,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3209,Z7625,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1183,Z4694,Z1183,Z1183⟩,⟨Z1894,Z5602,Z1894,Z1894⟩,⟨(R u113 Z2617 113),Z6739,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3861,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1348,(R Z5259 u79 79),Z1348,Z1348⟩,⟨Z2159,(R Z5762 u103 103),Z2159,Z2159⟩,⟨(R u63 Z2796 63),(R Z7001 u40 40),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4276 u84 84),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1502 29),(R Z5353 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2279,Z6056,Z2279,Z2279⟩,⟨Z2989,(R Z7370 u40 40),Z2989,Z2989⟩⟩,⟨⟨Z996,Z4478,Z996,Z996⟩,⟨Z1751,(R Z5465 u103 103),Z1751,Z1751⟩,⟨(R u80 Z2479 80),Z6456,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3318,Z7668,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3710,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u8 Z1207 8),(R (R Z5201 u79 79) u84 84),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1956,Z5648,Z1956,Z1956⟩,⟨(R (R Z2679 u84 84) u124 124),Z6800,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3885,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R Z1385 u28 28),(R Z5279 u79 79),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2187,Z5803,Z2187,Z2187⟩,⟨Z2844,Z7095,Z2844,Z2844⟩⟩,⟨⟨(R Z745 u16 16),Z4318,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5375 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2319 109),Z6148,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3009 60),(R Z7513 u28 28),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4524 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1801,Z5494,Z1801,Z1801⟩,⟨(R u113 Z2514 113),(R Z6524 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3432,(R (R Z7708 u28 28) u40 40),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,⟨Z1236,(R Z5220 u79 79),Z1236,Z1236⟩,⟨Z1996,(R Z5682 u103 103),Z1996,Z1996⟩,⟨Z2746,(R Z6836 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z434 65),(R Z4211 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R Z5303 u79 79),Z1407,Z1407⟩,⟨Z2224,Z5845,Z2224,Z2224⟩,⟨Z2878,(R Z7145 u40 40),Z2878,Z2878⟩⟩,⟨⟨Z900,Z4363,Z900,Z900⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5398 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6224,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7567 u28 28),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨Z1124,Z4572,Z1124,Z1124⟩,⟨Z1834,Z5528,Z1834,Z1834⟩,⟨(R u49 Z2531 49),Z6588,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3500,(R Z7742 u40 40),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3527,(R Z7769 u40 40),(R u1 Z11 1)⟩,⟨Z1135,(R Z4591 u103 103),Z1135,Z1135⟩,⟨Z1846,Z5536,Z1846,Z1846⟩,⟨(R u113 Z2552 113),(R Z6612 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3769,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R Z1251 u72 72),(R Z5226 u79 79),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2068,Z5694,Z2068,Z2068⟩,⟨Z2752,Z6842,Z2752,Z2752⟩⟩,⟨⟨(R Z455 u77 77),(R Z4219 u79 79),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1412,(R Z5316 u84 84),Z1412,Z1412⟩,⟨Z2232,Z5902,Z2232,Z2232⟩,⟨(R u128 Z2883 128),Z7176,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z926,Z4384,Z926,Z926⟩,⟨(R u128 Z1639 128),(R Z5406 u84 84),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6280,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7579 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7835,(R u65 Z34 65)⟩,⟨Z1161,(R Z4635 u103 103),Z1161,Z1161⟩,⟨Z1862,Z5567,Z1862,Z1862⟩,⟨(R u49 Z2590 49),Z6692,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3824,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1329 u28 28),(R Z5245 u79 79),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2128 109),(R Z5725 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2780,(R Z6948 u28 28),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z518 12),(R Z4247 u79 79),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1485 93),(R Z5335 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6004,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z2949 60),Z7336,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z980,Z4429,Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5446 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6412,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7639 u28 28),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1191,Z4704,Z1191,Z1191⟩,⟨Z1924,Z5613,Z1924,Z1924⟩,⟨(R u60 Z2643 60),(R Z6753 u28 28),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u78 Z293 78),Z3874,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1356,(R Z5264 u79 79),Z1356,Z1356⟩,⟨Z2171,Z5770,Z2171,Z2171⟩,⟨Z2810,Z7029,Z2810,Z2810⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4282 u84 84) u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1527 93),(R Z5359 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2297 45),Z6080,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2994 u124 124),Z7386,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z1008,Z4494,Z1008,Z1008⟩,⟨Z1760,Z5474,Z1760,Z1760⟩,⟨(R u49 Z2493 49),Z6476,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3327,Z7682,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1214,(R Z5208 u79 79),Z1214,Z1214⟩,⟨Z1966,(R Z5664 u103 103),Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z6812,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4194 u79 79),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1392,(R (R Z5286 u79 79) u103 103),Z1392,Z1392⟩,⟨Z2199,(R Z5817 u103 103),Z2199,Z2199⟩,⟨(R (R Z2866 u40 40) u64 64),Z7111,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4332,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1565 29),(R (R Z5382 u84 84) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6172,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7519 u28 28),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z1099,Z4539,Z1099,Z1099⟩,⟨Z1815,Z5510,Z1815,Z1815⟩,⟨(R u113 Z2519 113),Z6544,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3462,(R Z7715 u28 28),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,Z7776,(R u65 Z21 65)⟩,⟨Z1142,Z4599,Z1142,Z1142⟩,⟨Z1850,(R Z5543 u103 103),Z1850,Z1850⟩,⟨(R u113 Z2556 113),Z6632,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3793,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1255 29),(R Z5230 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5708,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2764,(R Z6856 u40 40),Z2764,Z2764⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4224 u79 79) u103 103),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5320 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2237,Z5960,Z2237,Z2237⟩,⟨Z2889,(R Z7227 u28 28),Z2889,Z2889⟩⟩,⟨⟨(R Z931 u84 84),(R Z4391 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5419,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2384 45),(R Z6360 u28 28),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7585 u28 28),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1175,(R Z4644 u103 103),Z1175,Z1175⟩,⟨Z1866,Z5575,Z1866,Z1866⟩,⟨(R u113 Z2604 113),(R Z6723 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3829,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1337,(R (R Z5250 u79 79) u103 103),Z1337,Z1337⟩,⟨Z2145,Z5732,Z2145,Z2145⟩,⟨Z2784,Z6975,Z2784,Z2784⟩⟩,⟨⟨Z538,(R Z4258 u84 84),Z538,Z538⟩,⟨(R u93 Z1490 93),(R Z5342 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2259 60),Z6020,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z2958 60),(R Z7347 u28 28),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z985 u84 84),Z4450,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1733,Z5455,Z1733,Z1733⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6428,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u128 Z3310 128),Z7653,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1196,(R (R Z5194 u79 79) u84 84),Z1196,Z1196⟩,⟨Z1942,(R Z5627 u103 103),Z1942,Z1942⟩,⟨Z2651,(R Z6768 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u8 Z304 8),Z3878,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1360,(R Z5270 u79 79),Z1360,Z1360⟩,⟨Z2179,(R Z5790 u103 103),Z2179,Z2179⟩,⟨(R Z2835 u127 127),Z7056,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4296 u84 84),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1531 93),(R Z5366 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2305 45),Z6096,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z2998 u124 124),(R Z7493 u40 40),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z1015 u28 28),Z4507,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1765,(R Z5481 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2507 113),(R Z6496 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3335,(R (R Z7697 u28 28) u40 40),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1218 8),(R Z5212 u79 79),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1971,(R Z5672 u103 103),Z1971,Z1971⟩,⟨(R u113 Z2726 113),(R Z6821 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4200 u79 79),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1396,(R Z5292 u79 79),Z1396,Z1396⟩,⟨Z2210,(R Z5824 u103 103),Z2210,Z2210⟩,⟨(R u128 Z2871 128),(R (R Z7120 u28 28) u40 40),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4342,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5388 u84 84),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2332 45),Z6196,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7540 u40 40),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z1111,(R Z4559 u103 103),Z1111,Z1111⟩,⟨Z1821,Z5516,Z1821,Z1821⟩,⟨(R u49 Z2524 49),Z6560,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,(R Z7725 u28 28),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R Z7798 u40 40),(R u65 Z25 65)⟩,⟨Z1146,Z4608,Z1146,Z1146⟩,⟨Z1854,Z5549,Z1854,Z1854⟩,⟨(R u49 Z2576 49),Z6648,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3800,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1287 93),(R Z5236 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z5712,Z2083,Z2083⟩,⟨Z2772,(R Z6860 u40 40),Z2772,Z2772⟩⟩,⟨⟨(R u78 Z503 78),(R Z4231 u79 79),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1470 29),(R Z5325 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,Z5980,Z2241,Z2241⟩,⟨(R u113 Z2927 113),(R Z7241 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z936,Z4402,Z936,Z936⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5426,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6376,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R u128 Z3196 128),(R Z7606 u40 40),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1180,Z4668,Z1180,Z1180⟩,⟨Z1870,Z5598,Z1870,Z1870⟩,⟨(R u113 Z2614 113),Z6735,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3858,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1345,(R Z5254 u79 79),Z1345,Z1345⟩,⟨Z2156,(R Z5753 u103 103),Z2156,Z2156⟩,⟨(R u63 Z2789 63),Z6992,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4268 u84 84),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1497 93),(R Z5347 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2269,Z6040,Z2269,Z2269⟩,⟨Z2978,Z7360,Z2978,Z2978⟩⟩,⟨⟨Z992,Z4463,Z992,Z992⟩,⟨Z1737,Z5459,Z1737,Z1737⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6444,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 (R Z3314 u127 127) 128),(R Z7663 u40 40),(R u128 (R Z3314 u127 127) 128),(R u128 (R Z3314 u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3684,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1200,(R (R Z5198 u79 79) u84 84),Z1200,Z1200⟩,⟨(R Z1948 u40 40),Z5638,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6795 u28 28),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u8 Z309 8),Z3882,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1382 u28 28),(R Z5275 u79 79),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2184,Z5798,Z2184,Z2184⟩,⟨(R (R Z2839 u103 103) u127 127),Z7083,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4308 u84 84),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u93 Z1535 93),(R Z5371 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2315 109),Z6132,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7505,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4521 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1791,(R Z5486 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2511 113),(R Z6512 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3395,(R (R Z7705 u28 28) u40 40),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1223,(R Z5216 u79 79),Z1223,Z1223⟩,⟨Z1975,Z5678,Z1975,Z1975⟩,⟨Z2737,(R (R Z6831 u28 28) u40 40),Z2737,Z2737⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z4206 u79 79),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1403,(R Z5298 u79 79),Z1403,Z1403⟩,⟨Z2221,Z5838,Z2221,Z2221⟩,⟨(R u128 Z2875 128),(R Z7125 u28 28),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4354,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5393 u84 84) u103 103),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u109 Z2356 109),Z6212,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u60 Z3060 60),(R Z7544 u40 40),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z1118,Z4567,Z1118,Z1118⟩,⟨Z1828,Z5525,Z1828,Z1828⟩,⟨(R u49 Z2528 49),Z6576,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3495,Z7735,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,(R Z7804 u40 40),(R u65 Z29 65)⟩,⟨Z1154,(R Z4627 u103 103),Z1154,Z1154⟩,⟨Z1858,(R Z5560 u103 103),Z1858,Z1858⟩,⟨(R u49 Z2586 49),Z6668,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3818,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,(R Z5240 u79 79),Z1304,Z1304⟩,⟨(R u109 Z2115 109),Z5718,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2776,(R Z6893 u40 40),Z2776,Z2776⟩⟩,⟨⟨Z512,(R Z4238 u79 79),Z512,Z512⟩,⟨(R u29 Z1475 29),(R Z5330 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u12 Z2246 12),Z5993,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u113 Z2939 113),(R Z7312 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z959,Z4414,Z959,Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5435 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6392,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7635 u28 28) u40 40),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1184,Z4695,Z1184,Z1184⟩,⟨(R u109 Z1905 109),Z5604,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2626,(R Z6740 u40 40),Z2626,Z2626⟩⟩,⟨⟨Z283,Z3864,Z283,Z283⟩,⟨Z1349,(R (R Z5260 u79 79) u103 103),Z1349,Z1349⟩,⟨Z2160,(R Z5763 u103 103),Z2160,Z2160⟩,⟨Z2797,(R Z7009 u40 40),Z2797,Z2797⟩⟩,⟨⟨(R Z564 u79 79),(R Z4277 u84 84),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1504 29),(R (R Z5355 u84 84) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2290 u76 76),(R Z6060 u28 28),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2990,(R Z7371 u40 40),Z2990,Z2990⟩⟩,⟨⟨Z999,(R Z4482 u103 103),Z999,Z999⟩,⟨Z1752,Z5466,Z1752,Z1752⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6460,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3319,Z7669,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3713,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u8 Z1209 8),(R (R Z5202 u79 79) u84 84),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1957,Z5653,Z1957,Z1957⟩,⟨(R (R Z2680 u84 84) u124 124),Z6806,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3886,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1388,(R Z5280 u79 79),Z1388,Z1388⟩,⟨Z2188,Z5805,Z2188,Z2188⟩,⟨Z2847,(R Z7096 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R Z746 u16 16),Z4320,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5376 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2320 109),Z6152,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u63 Z3011 63),(R (R Z7514 u28 28) u40 40),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u93 Z1083 93),Z4527,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1811,Z5495,Z1811,Z1811⟩,⟨(R u113 Z2515 113),(R Z6528 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3434,(R (R Z7709 u28 28) u40 40),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨Z1242,(R Z5222 u79 79),Z1242,Z1242⟩,⟨(R Z1998 u40 40),(R Z5683 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2748,(R Z6837 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z440 65),(R Z4212 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,(R Z5305 u79 79),Z1408,Z1408⟩,⟨Z2225,Z5853,Z2225,Z2225⟩,⟨Z2879,(R Z7148 u40 40),Z2879,Z2879⟩⟩,⟨⟨Z901,Z4364,Z901,Z901⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5399 u84 84),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2360 109),(R Z6252 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z7570 u40 40),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨Z1127,Z4575,Z1127,Z1127⟩,⟨Z1838,Z5530,Z1838,Z1838⟩,⟨(R u49 Z2532 49),Z6592,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3505,(R Z7743 u40 40),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R Z7770 u40 40),(R u1 Z18 1)⟩,⟨Z1137,(R Z4592 u103 103),Z1137,Z1137⟩,⟨Z1847,Z5537,Z1847,Z1847⟩,⟨(R u113 Z2553 113),(R Z6616 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3771,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5227 u79 79) u103 103),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2070,Z5696,Z2070,Z2070⟩,⟨Z2754,(R Z6848 u40 40),Z2754,Z2754⟩⟩,⟨⟨Z459,(R Z4220 u79 79),Z459,Z459⟩,⟨Z1440,(R Z5317 u84 84),Z1440,Z1440⟩,⟨Z2234,(R Z5910 u28 28),Z2234,Z2234⟩,⟨(R u128 Z2884 128),(R Z7177 u28 28),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z927,Z4386,Z927,Z927⟩,⟨(R u80 Z1640 80),(R Z5408 u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6284,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3158,(R (R Z7580 u28 28) u40 40),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z7844,Z35⟩,⟨Z1167,(R Z4636 u103 103),Z1167,Z1167⟩,⟨Z1863,Z5570,Z1863,Z1863⟩,⟨(R u49 Z2591 49),Z6696,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3825,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1330 u28 28),(R Z5247 u79 79),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2133,(R Z5726 u103 103),Z2133,Z2133⟩,⟨Z2781,(R Z6951 u40 40),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z519 12),(R Z4248 u79 79),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1486 93),(R Z5336 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2254 60),Z6008,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z2950 60),(R Z7344 u28 28),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z981,(R Z4437 u103 103),Z981,Z981⟩,⟨Z1712,Z5448,Z1712,Z1712⟩,⟨(R (R Z2457 u16 16) u40 40),Z6416,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u128 Z3304 128),(R Z7640 u28 28),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,Z4715,Z1193,Z1193⟩,⟨Z1930,Z5615,Z1930,Z1930⟩,⟨(R u60 Z2645 60),(R Z6756 u40 40),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z296 u72 72),Z3875,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1357,(R Z5266 u79 79),Z1357,Z1357⟩,⟨Z2176,Z5772,Z2176,Z2176⟩,⟨Z2817,(R Z7042 u28 28),Z2817,Z2817⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4288 u84 84),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1528 93),(R Z5363 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2298 45),Z6084,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2995 u124 124),Z7390,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z1011 u28 28),Z4496,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1761,Z5476,Z1761,Z1761⟩,⟨(R u49 Z2494 49),Z6480,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3328,Z7683,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u8 Z1215 8),(R Z5209 u79 79),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1967,Z5667,Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z6818 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4196 u79 79),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1393,(R (R Z5287 u79 79) u103 103),Z1393,Z1393⟩,⟨Z2203,(R Z5819 u103 103),Z2203,Z2203⟩,⟨Z2867,Z7112,Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4336,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5383 u84 84),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2329,Z6184,Z2329,Z2329⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7523 u40 40),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z1101,Z4546,Z1101,Z1101⟩,⟨(R Z1817 u103 103),Z5511,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2521 113),Z6548,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3463,(R Z7716 u28 28),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3555,Z7785,(R u65 Z22 65)⟩,⟨Z1143,Z4602,Z1143,Z1143⟩,⟨Z1851,Z5544,Z1851,Z1851⟩,⟨(R u113 Z2557 113),Z6636,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3794,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1278,(R Z5231 u79 79),Z1278,Z1278⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5709 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2768,(R Z6857 u40 40),Z2768,Z2768⟩⟩,⟨⟨(R u78 Z492 78),(R Z4227 u79 79),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5321 u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2238,Z5964,Z2238,Z2238⟩,⟨Z2893,(R Z7230 u40 40),Z2893,Z2893⟩⟩,⟨⟨(R Z932 u84 84),(R Z4392 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u80 Z1649 80),Z5420,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6364,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7586 u28 28),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1177,Z4655,Z1177,Z1177⟩,⟨Z1867,Z5577,Z1867,Z1867⟩,⟨(R u113 Z2605 113),Z6724,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3830,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1341,(R Z5251 u79 79),Z1341,Z1341⟩,⟨Z2150,Z5739,Z2150,Z2150⟩,⟨Z2785,Z6977,Z2785,Z2785⟩⟩,⟨⟨Z554,(R Z4260 u84 84),Z554,Z554⟩,⟨(R u93 Z1492 93),(R Z5343 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u12 Z2260 12),Z6024,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u60 Z2959 60),(R Z7351 u28 28),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z986 u84 84),Z4451,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1734,(R Z5456 u103 103),Z1734,Z1734⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6432,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨(R u128 (R (R Z3311 u124 124) u127 127) 128),(R Z7660 u40 40),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1197,(R (R Z5195 u79 79) u84 84),Z1197,Z1197⟩,⟨Z1943,(R Z5628 u103 103),Z1943,Z1943⟩,⟨Z2660,(R Z6771 u40 40),Z2660,Z2660⟩⟩,⟨⟨(R u8 Z305 8),Z3879,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1376,(R Z5271 u79 79),Z1376,Z1376⟩,⟨Z2180,(R Z5791 u103 103),Z2180,Z2180⟩,⟨(R Z2836 u103 103),(R Z7057 u28 28),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4299 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5367 u84 84),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6116,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z2999,Z7494,Z2999,Z2999⟩⟩,⟨⟨Z1042,Z4517,Z1042,Z1042⟩,⟨Z1770,(R Z5482 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2508 113),(R Z6500 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3339,(R Z7698 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3741,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1219,(R Z5213 u79 79),Z1219,Z1219⟩,⟨Z1972,Z5674,Z1972,Z1972⟩,⟨Z2731,Z6822,Z2731,Z2731⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z4202 u79 79),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1400,(R Z5293 u79 79),Z1400,Z1400⟩,⟨Z2211,(R Z5826 u103 103),Z2211,Z2211⟩,⟨Z2872,(R Z7121 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4344,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5390 u84 84) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2334 45),Z6200,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3051 u127 127),(R Z7541 u40 40),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z1112,(R Z4560 u103 103),Z1112,Z1112⟩,⟨Z1822,Z5517,Z1822,Z1822⟩,⟨(R u49 Z2525 49),Z6564,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3488,(R Z7730 u28 28),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,(R Z7800 u40 40),(R u65 Z26 65)⟩,⟨Z1147,Z4616,Z1147,Z1147⟩,⟨Z1855,(R Z5551 u103 103),Z1855,Z1855⟩,⟨(R u49 Z2577 49),Z6656,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z194,Z3810,Z194,Z194⟩,⟨(R u93 Z1292 93),(R Z5237 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),Z5713,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2773,Z6863,Z2773,Z2773⟩⟩,⟨⟨(R u78 Z504 78),(R Z4234 u79 79),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u29 Z1471 29),(R Z5327 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2242,Z5984,Z2242,Z2242⟩,⟨(R u113 Z2928 113),(R Z7265 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z941,Z4404,Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5432,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2395 45),Z6380,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3198 128),(R Z7608 u40 40),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1181,Z4676,Z1181,Z1181⟩,⟨Z1871,Z5599,Z1871,Z1871⟩,⟨(R u113 Z2615 113),Z6736,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3859,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1346,(R Z5256 u79 79),Z1346,Z1346⟩,⟨Z2157,Z5756,Z2157,Z2157⟩,⟨(R u63 Z2792 63),Z6994,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4270 u84 84),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5348 u84 84),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2270,Z6048,Z2270,Z2270⟩,⟨Z2979,(R Z7362 u40 40),Z2979,Z2979⟩⟩,⟨⟨Z993,Z4470,Z993,Z993⟩,⟨Z1749,Z5460,Z1749,Z1749⟩,⟨(R u80 Z2476 80),(R Z6449 u28 28),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u128 (R (R Z3315 u124 124) u127 127) 128),(R Z7664 u40 40),(R u128 (R (R Z3315 u124 124) u127 127) 128),(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3688,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1201,(R (R Z5199 u79 79) u84 84),Z1201,Z1201⟩,⟨(R Z1950 u40 40),Z5643,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2677 u84 84),(R Z6798 u40 40),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u8 Z310 8),Z3883,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1383 u28 28),(R (R Z5277 u79 79) u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2185,Z5800,Z2185,Z2185⟩,⟨Z2840,(R Z7084 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4314,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5373 u84 84),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2316 109),Z6136,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7506,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4522 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1799,Z5488,Z1799,Z1799⟩,⟨(R u113 Z2512 113),(R Z6516 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3399,(R (R Z7706 u28 28) u40 40),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1229,(R Z5217 u79 79),Z1229,Z1229⟩,⟨Z1976,(R Z5680 u103 103),Z1976,Z1976⟩,⟨Z2742,(R Z6832 u28 28),Z2742,Z2742⟩⟩,⟨⟨Z406,(R Z4208 u79 79),Z406,Z406⟩,⟨Z1404,(R Z5299 u79 79),Z1404,Z1404⟩,⟨Z2222,Z5841,Z2222,Z2222⟩,⟨Z2876,(R Z7137 u40 40),Z2876,Z2876⟩⟩,⟨⟨Z883,Z4356,Z883,Z883⟩,⟨Z1606,(R (R Z5395 u84 84) u103 103),Z1606,Z1606⟩,⟨(R u109 Z2357 109),Z6216,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u60 Z3066 60),Z7546,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z1119,Z4568,Z1119,Z1119⟩,⟨Z1832,Z5526,Z1832,Z1832⟩,⟨(R u49 Z2529 49),Z6580,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3496,Z7739,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3591,(R Z7810 u40 40),(R u65 Z30 65)⟩,⟨Z1155,(R Z4631 u103 103),Z1155,Z1155⟩,⟨Z1859,(R Z5561 u103 103),Z1859,Z1859⟩,⟨(R u49 Z2587 49),Z6676,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3820,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,(R Z5241 u79 79),Z1307,Z1307⟩,⟨(R u109 Z2116 109),Z5719,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2777,Z6894,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z513 12),(R Z4239 u79 79),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1477 29),(R Z5331 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2248 60),Z5996,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2942,(R Z7321 u28 28),Z2942,Z2942⟩⟩,⟨⟨Z960,Z4415,Z960,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5437,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2409 109),Z6396,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7636 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1186,Z4696,Z1186,Z1186⟩,⟨(R u109 Z1906 109),Z5608,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,Z6741,Z2628,Z2628⟩⟩,⟨⟨(R u78 Z290 78),Z3866,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1353,(R Z5261 u79 79),Z1353,Z1353⟩,⟨Z2162,(R Z5764 u103 103),Z2162,Z2162⟩,⟨(R u63 Z2801 63),(R Z7010 u40 40),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4278 u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1505 29),(R Z5356 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6068,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2991,(R Z7375 u40 40),Z2991,Z2991⟩⟩,⟨⟨Z1001,(R Z4484 u103 103),Z1001,Z1001⟩,⟨Z1755,Z5468,Z1755,Z1755⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6464 u40 40),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3320,Z7671,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1211 8),(R (R Z5203 u79 79) u84 84),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1960,(R Z5655 u103 103),Z1960,Z1960⟩,⟨(R u49 Z2682 49),(R Z6807 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3946,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1389,(R Z5281 u79 79),Z1389,Z1389⟩,⟨Z2189,Z5807,Z2189,Z2189⟩,⟨Z2853,(R Z7099 u40 40),Z2853,Z2853⟩⟩,⟨⟨(R Z747 u16 16),Z4324,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5377 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2322 109),Z6156,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u63 Z3018 63),(R Z7515 u28 28),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u93 Z1088 93),Z4531,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1812 u103 103),Z5497,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2516 113),Z6536,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3437,(R (R Z7710 u28 28) u40 40),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3764,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5223 u79 79),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z1999 u40 40),(R Z5685 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2749,Z6839,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z441 65),(R Z4215 u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,(R Z5308 u79 79),Z1409,Z1409⟩,⟨Z2229,Z5855,Z2229,Z2229⟩,⟨(R u128 Z2880 128),(R Z7149 u40 40),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z906,Z4370,Z906,Z906⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5401 u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2361 109),Z6268,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z7571,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨Z1131,Z4576,Z1131,Z1131⟩,⟨(R Z1840 u40 40),Z5532,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2549 113),Z6596,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3506,Z7748,Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33268 ok33268)
