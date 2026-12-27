import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s38708 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 8781713111068560949270) (lf 57349)) (node (lf 15503646887) (lf 7822131139562495524888) (lf 15503646887) (lf 15503646887)) (node (lf 14295867525) (lf 8855337974269622157364) (lf 14295867525) (lf 14295867525)) (node (lf 15638241481) (lf 1062958374113345606) (lf 15638241481) (lf 15638241481))) (node (node (lf 7453250302387237781643) (lf 86871082819614) (lf 9002839860469435924516) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 100066161770526) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1513262256589733960) (lf 9298240000213807661152) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 7584210993) (lf 140747420631048) (lf 7584210993) (lf 7584210993))) (node (node (lf 99516071190675) (lf 810743601377476654) (lf 1153056756886061112) (lf 99516071190675)) (node (lf 65425170161703) (lf 123158724870216) (lf 65425170161703) (lf 65425170161703)) (node (lf 123159866671256) (lf 972862741193359374) (lf 123159866671256) (lf 123159866671256)) (node (lf 7852466233) (lf 1108016358136594440) (lf 7852466233) (lf 7852466233))) (node (node (lf 972878684850667668) (lf 1179734) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056371) (lf 783720898934194220) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 1130512369127571492) (lf 843877) (lf 843877)) (node (lf 3162391) (lf 1071938082557001748) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3490139) (lf 1107976775717404704) (lf 1335443)) (node (lf 3154485291) (lf 783709903281045528) (lf 3154485291) (lf 3154485291)) (node (lf 15436669062) (lf 7822320307239519846454) (lf 15436669062) (lf 15436669062)) (node (lf 62129722466349) (lf 1130537661385048152) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918813498284261508) (lf 10940039198) (lf 140748628820006) (lf 918813498284261508)) (node (lf 62126769446957) (lf 11543363628) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632852) (lf 108862053597192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 108856349032456) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836387863) (lf 1008905283517022260) (lf 8781695132953935151192) (lf 47830836387863)) (node (lf 135801968320663) (lf 131955623329876) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 137998641790996) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 1153052355886694412) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 105014031999119) (lf 819750799357165614) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091061) (lf 8855337969871575646252) (lf 16980091061) (lf 16980091061)) (node (lf 1089999768121016482) (lf 137999849750566) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3211559) (lf 8781713109969049321492) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006706695) (lf 3195245) (lf 1044943972181000224) (lf 1006706695)) (node (lf 59926672416781) (lf 8264961083723387158552) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302231115) (lf 918839882871832640) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590605) (lf 1130534364192292972) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96216999387271) (lf 14228414548) (lf 1107986671322202160) (lf 96216999387271)) (node (lf 64324987412517) (lf 138550143057966) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106488855) (lf 17181925384) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706483601589) (lf 101158828245000) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 711652314142883974) (lf 131952334995534) (lf 1153055660864077932) (lf 711652314142883974)) (node (lf 3825639449) (lf 7527055295275178770462) (lf 3825639449) (lf 3825639449)) (node (lf 15101305045) (lf 137998776008726) (lf 15101305045) (lf 15101305045)) (node (lf 141304224555201) (lf 1153056754067488782) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 417827) (lf 109960827093064) (lf 417827) (lf 417827)) (node (lf 12819292335) (lf 8855256906177794457646) (lf 12819292335) (lf 12819292335)) (node (lf 1876133) (lf 101165472088112) (lf 1876133) (lf 1876133)) (node (lf 3195187) (lf 1062931982679539734) (lf 3195187) (lf 3195187)))) (node (node (node (lf 891803995751956615) (lf 3375485) (lf 1108016358136594464) (lf 891803995751956615)) (node (lf 8707709974640019669132) (lf 954846689524039704) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 1135017065582280776) (lf 6375989319) (lf 6375989319)) (node (lf 7449927759) (lf 140754334679156) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 1008895937332641822) (lf 1108015258624950320) (lf 1204243)) (node (lf 134702322458773) (lf 12214517814) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348761) (lf 1130533258238197772) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986667575) (lf 1071965570347876360) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619751945) (lf 918817896531591192) (lf 18143619751945) (lf 18143619751945)) (node (lf 499755) (lf 7822284265248361283614) (lf 499755) (lf 499755)) (node (lf 778271) (lf 127553751547936) (lf 778271) (lf 778271)) (node (lf 3547567) (lf 1062930883167911956) (lf 3547567) (lf 3547567))) (node (node (lf 99517413499013) (lf 100065759117336) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304824) (lf 8855392014166615818286) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577847527) (lf 17181138992) (lf 16577847527) (lf 16577847527)) (node (lf 3522875) (lf 7969822184643240591382) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155659) (lf 3375445) (lf 1153052356557783062) (lf 155659)) (node (lf 8486322024707295297670) (lf 6420241640352802766872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125358554284164) (lf 8265060178308352278580) (lf 125358554284164) (lf 125358554284164)) (node (lf 7449976939) (lf 1098987171132375110) (lf 7449976939) (lf 7449976939))) (node (node (lf 1207006482449645572) (lf 95667175841838) (lf 8707836070477622345764) (lf 1207006482449645572)) (node (lf 105015105872015) (lf 10603839518) (lf 105015105872015) (lf 105015105872015)) (node (lf 1513271053890715720) (lf 137998238859272) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 7584161841) (lf 891795194289242120) (lf 7584161841) (lf 7584161841))) (node (node (lf 117108257235077) (lf 900815593925050414) (lf 9076770970644182138950) (lf 117108257235077)) (node (lf 93696104703966975552176150) (lf 116561923440716) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761939) (lf 1071941932995690510) (lf 761939) (lf 761939)) (node (lf 1693418338862694456) (lf 9076473701182937939980) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 253979) (lf 783713206245113886) (lf 253979) (lf 253979)) (node (lf 9224227824150015983770) (lf 7527082324569524437036) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843843) (lf 1130531060825522212) (lf 843843) (lf 843843)) (node (lf 3440927) (lf 8707691946493453205524) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 127550328537120) (lf 1409359877)) (node (lf 15772000427) (lf 9297942723055982067736) (lf 15772000427) (lf 15772000427)) (node (lf 4899528713) (lf 9298059833138968330294) (lf 4899528713) (lf 4899528713)) (node (lf 139104396091627) (lf 140754334449752) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 11677491246) (lf 1153030367398641702) (lf 1171471)) (node (lf 1369155863667154988) (lf 131952938975276) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 16443416787) (lf 127553751547912) (lf 16443416787) (lf 16443416787)) (node (lf 16577880243) (lf 130849265942536) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832446984211) (lf 100066497577014) (lf 9076870059731589120088) (lf 47832446984211)) (node (lf 9076626847213796245654) (lf 16912449622) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826971) (lf 1062934734143586324) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345131228) (lf 1071934784021987342) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999903581552459926) (lf 1080959577745129518) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 8855392013067104190508) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 1044926383417786406) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 9076870022348193775636) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543626759) (lf 3342703) (lf 1044953867785797664) (lf 1543626759)) (node (lf 90673421238057828838834188) (lf 7822284261949826400280) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128656552321162) (lf 105558888267840) (lf 128656552321162) (lf 128656552321162)) (node (lf 9298240007368016167084) (lf 1108015261108060268) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 6420178585566483398790) (lf 15033720928) (lf 1071965570347876400) (lf 6420178585566483398790)) (node (lf 93091568025198314593337380) (lf 112162266251316) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151174) (lf 85221546655756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134705544077493) (lf 129749620228104) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 819742003734659206) (lf 1135023665269669972) (lf 1153056760509939822) (lf 819742003734659206)) (node (lf 12416639157) (lf 8264925058224903012382) (lf 12416639157) (lf 12416639157)) (node (lf 16980353237) (lf 1062934734277804054) (lf 16980353237) (lf 16980353237)) (node (lf 141304157438144) (lf 7969669061156398088212) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1466531) (lf 1080976070419546188) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 864786791738638382) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 138003205521456) (lf 7047274567) (lf 7047274567)) (node (lf 3424565) (lf 738672805482364950) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205143286557491204) (lf 3473789) (lf 140753998102560) (lf 9740205143286557491204)) (node (lf 26941189349391) (lf 1134990677303214104) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028197523471) (lf 9298113888429124780108) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058031) (lf 675621309442588680) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 783720904101576748) (lf 140753461166128) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 109964048269376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332377) (lf 1130537656284774412) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577872054) (lf 1044953867785797640) (lf 16577872054) (lf 16577872054))) (node (node (lf 48929945329673) (lf 1080947483117223960) (lf 48929945329673) (lf 48929945329673)) (node (lf 11584834534455200006170) (lf 900806792664645662) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321753) (lf 138004682096672) (lf 6510321753) (lf 6510321753)) (node (lf 3260681) (lf 140747420729364) (lf 3260681) (lf 3260681))) (node (node (lf 1368103) (lf 10201186328) (lf 1368103) (lf 1368103)) (node (lf 140750441922744) (lf 7379517383576880857140) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577781927) (lf 1130531062167699512) (lf 16577781927) (lf 16577781927)) (node (lf 3440961) (lf 7969885235038023893014) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 972867685371379744) (lf 1138821)) (node (lf 15637880997) (lf 7527046284777389129752) (lf 15637880997) (lf 15637880997)) (node (lf 47834057990151) (lf 8855392017465150701620) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 140750776483867) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743115) (lf 10939990040) (lf 9076843009546522525732) (lf 95117487743115)) (node (lf 855780147877691534) (lf 131951999451166) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309199059) (lf 10402136072) (lf 16309199059) (lf 16309199059)) (node (lf 141303419363561) (lf 1071939182068416520) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 954846693886673028) (lf 1080959575597277230) (lf 9076843028238220197958) (lf 954846693886673028)) (node (lf 105015777091735) (lf 138552156323916) (lf 105015777091735) (lf 105015777091735)) (node (lf 778267) (lf 1130538755930636302) (lf 778267) (lf 778267)) (node (lf 2056435) (lf 738667307924226060) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 954849992085504030) (lf 1269907) (lf 1269907)) (node (lf 8389140541) (lf 9297969755648862617644) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 1130534359360454692) (lf 1990885) (lf 1990885)) (node (lf 3244321) (lf 8707754996888236507156) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9592469058911473827845) (lf 3195235) (lf 135247849455648) (lf 9592469058911473827845)) (node (lf 1417261) (lf 810731501045317656) (lf 1417261) (lf 1417261)) (node (lf 5973286921) (lf 1008906378532208694) (lf 5973286921) (lf 5973286921)) (node (lf 139104127639725) (lf 1130534363923857512) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961448981879698046982) (lf 12886237248) (lf 9076861025044543668262) (lf 9961448981879698046982)) (node (lf 12282405043) (lf 105564793733166) (lf 12282405043) (lf 12282405043)) (node (lf 14564368533) (lf 130852286480392) (lf 14564368533) (lf 14564368533)) (node (lf 8389566565) (lf 90163174998024) (lf 8389566565) (lf 8389566565))) (node (node (lf 87421443301523) (lf 1135007169977540662) (lf 9076861061328427384936) (lf 87421443301523)) (node (lf 35737953558581) (lf 6420241643651337650206) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 140754333892628) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 1153012773601722382) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 53330676293663) (lf 1135006071808557108) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228309023) (lf 7822230230848925761582) (lf 4228309023) (lf 4228309023)) (node (lf 16443580645) (lf 1071947981182058534) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 1153056754470141972) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764917767) (lf 3252619) (lf 140751984590880) (lf 4764917767)) (node (lf 103915460010125) (lf 9298023787849274884120) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480331) (lf 8265096213702441074752) (lf 15906480331) (lf 15906480331)) (node (lf 9298240007367613317292) (lf 1130537662861443182) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 783713206245908614) (lf 16912769148) (lf 1071975465952673840) (lf 783713206245908614)) (node (lf 101716973740181) (lf 123157382692916) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215052822) (lf 85221546786828) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1103514964915290292) (lf 891813885987192840) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759301653) (lf 10201727000) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639129) (lf 810734799580200990) (lf 12416639129) (lf 12416639129)) (node (lf 6510338127) (lf 1130538756467507222) (lf 6510338127) (lf 6510338127)) (node (lf 3162371) (lf 9076473705580984451092) (lf 3162371) (lf 3162371))) (node (node (lf 10773348927599370608674) (lf 1135023663994601556) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 35737953509409) (lf 900815588757667886) (lf 35737953509409) (lf 35737953509409)) (node (lf 7449927719) (lf 138004547862576) (lf 7449927719) (lf 7449927719)) (node (lf 3506487) (lf 891795194289455126) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1006739467) (lf 3383707) (lf 972867685371478052) (lf 1006739467)) (node (lf 61026184060943) (lf 1008889885857857560) (lf 61026184060943) (lf 61026184060943)) (node (lf 7583948877) (lf 131948912230478) (lf 7583948877) (lf 7583948877)) (node (lf 131957436268718) (lf 828743699054886920) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 14161436819) (lf 900814494413422636) (lf 7969885253729721565240) (lf 14161436819)) (node (lf 31339772796951) (lf 12885606464) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510288921) (lf 698140415144149006) (lf 6510288921) (lf 6510288921)) (node (lf 7986913385) (lf 1062977062656868360) (lf 7986913385) (lf 7986913385))) (node (node (lf 48932092911641) (lf 11678122030) (lf 48932092911641) (lf 48932092911641)) (node (lf 1548443) (lf 1080950779504345118) (lf 1548443) (lf 1548443)) (node (lf 12986944728738600517664) (lf 17181138976) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3490059) (lf 1153011674492731412) (lf 3490059) (lf 3490059))) (node (node (lf 10847144912193109418018) (lf 131951596797976) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 680003) (lf 8264961099116549947444) (lf 680003) (lf 680003)) (node (lf 7047258185) (lf 1107986671322202139) (lf 7047258185) (lf 7047258185)) (node (lf 3547567) (lf 8560262110191096102934) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 140748494503968) (lf 1204359)) (node (lf 127555698213028) (lf 9297933715856727310360) (lf 127555698213028) (lf 127555698213028)) (node (lf 15436677319) (lf 8265006136212335362102) (lf 15436677319) (lf 15436677319)) (node (lf 1941613) (lf 1130531064315183192) (lf 1941613) (lf 1941613))) (node (node (lf 112709673787525) (lf 89620398850072) (lf 1153052357497307172) (lf 112709673787525)) (node (lf 1071961176664227982) (lf 100067101294636) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 137999849668616) (lf 1744981) (lf 1744981)) (node (lf 140753663541484) (lf 90162369658888) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 954862087250813060) (lf 918833290969448500) (lf 9076870049835984470086) (lf 954862087250813060)) (node (lf 135802102669463) (lf 16107044942) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827037) (lf 85222083526676) (lf 1827037) (lf 1827037)) (node (lf 1711436585663037500) (lf 972854491231944716) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 86441664234464075638292494) (lf 94567664304172) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12953559221) (lf 8855256905078282829868) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 1130538757407031332) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 9076770943156391444500) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074183301) (lf 3211625) (lf 1098979471933243424) (lf 11074183301)) (node (lf 59926403964965) (lf 7379517368183718068248) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638012103) (lf 7527172407557188288576) (lf 15638012103) (lf 15638012103)) (node (lf 132507057823917) (lf 1130538761970434152) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961593105864873598982) (lf 13691543628) (lf 1153056755678101542) (lf 9961593105864873598982)) (node (lf 16308953267) (lf 116559910174766) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406036) (lf 135247849283592) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852433461) (lf 140748494503944) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615582834823) (lf 1080976071694614604) (lf 9076897090125446414440) (lf 100615582834823)) (node (lf 4362543159) (lf 8264916051025648255006) (lf 4362543159) (lf 4362543159)) (node (lf 8389402717) (lf 1130493676490096662) (lf 8389402717) (lf 8389402717)) (node (lf 210014103650366) (lf 8781623034677966864398) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10625756967207516225560) (lf 900825488254632000) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 516127) (lf 7379517380278345973806) (lf 516127) (lf 516127)) (node (lf 1941733) (lf 1107976778201088038) (lf 1941733) (lf 1941733)) (node (lf 3211569) (lf 828744798566613014) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 140753058463776) (lf 13355835527)) (node (lf 846771849111306380) (lf 918817892102406168) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14832738445) (lf 1135012667535835200) (lf 14832738445) (lf 14832738445)) (node (lf 7584211023) (lf 140753461534830) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731948684) (lf 918823944785068062) (lf 1071984262045827120) (lf 9731948684)) (node (lf 103916265447573) (lf 109963377180726) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603593) (lf 972862741059141644) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986896951) (lf 140749836845064) (lf 7986896951) (lf 7986896951))) (node (node (lf 48930482233367) (lf 810731505474502680) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953526425) (lf 8855256897381701435422) (lf 12953526425) (lf 12953526425)) (node (lf 778327) (lf 10402267168) (lf 778327) (lf 778327)) (node (lf 3416479) (lf 81367081943060) (lf 3416479) (lf 3416479))) (node (node (lf 11611185285) (lf 86871619387416) (lf 11611185285) (lf 11611185285)) (node (lf 11806208975238511067168) (lf 954858784151945262) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16040927463) (lf 138005084799024) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 1071939182068629526) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11476770955) (lf 3506559) (lf 1098968476816900132) (lf 11476770955)) (node (lf 61026049777679) (lf 9298167903037351002136) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510190665) (lf 8855446078252865290324) (lf 6510190665) (lf 6510190665)) (node (lf 7584211053) (lf 1062930883167813640) (lf 7584211053) (lf 7584211053))) (node (node (lf 46732801155093) (lf 94568939438124) (lf 8781713129760258621496) (lf 46732801155093)) (node (lf 30239992635415) (lf 112163608428616) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622493337) (lf 85221681004558) (lf 123709622493337) (lf 123709622493337)) (node (lf 7986815033) (lf 1071986461069115400) (lf 7986815033) (lf 7986815033))) (node (node (lf 119309428007063) (lf 13422952520) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564827) (lf 1080950779504410654) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942040) (lf 90170355744804) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162383) (lf 891794094777827348) (lf 3162383) (lf 3162383))) (node (node (lf 12282355879) (lf 6715326495137909162008) (lf 12282355879) (lf 12282355879)) (node (lf 15369674953) (lf 8265006135112823734324) (lf 15369674953) (lf 15369674953)) (node (lf 16175145191) (lf 140754334187576) (lf 16175145191) (lf 16175145191)) (node (lf 3260743) (lf 8707908120375079010326) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 9076861016248450646038) (lf 90117)) (node (lf 15503515783) (lf 711652309779857432) (lf 15503515783) (lf 15503515783)) (node (lf 125358554317000) (lf 9298059832039456702516) (lf 125358554317000) (lf 125358554317000)) (node (lf 16175145161) (lf 1130533262130511942) (lf 16175145161) (lf 16175145161))) (node (node (lf 1155085) (lf 94568939913260) (lf 9076626836764408348708) (lf 1155085)) (node (lf 96218744414351) (lf 105563719991326) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271052682756168) (lf 85221546491912) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 7584194665) (lf 82465519747080) (lf 7584194665) (lf 7584194665))) (node (node (lf 117108257235091) (lf 819750800632234030) (lf 8560262136579375169606) (lf 117108257235091)) (node (lf 65424633159703) (lf 131954818023496) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311240331416) (lf 1044920335231418382) (lf 119311240331416) (lf 119311240331416)) (node (lf 7047159865) (lf 140753461166088) (lf 7047159865) (lf 7047159865))) (node (node (lf 118759605084310) (lf 15033565280) (lf 118759605084310) (lf 118759605084310)) (node (lf 1400987) (lf 8264925065921484406828) (lf 1400987) (lf 1400987)) (node (lf 876645) (lf 972867689868099620) (lf 876645) (lf 876645)) (node (lf 3211543) (lf 1098959680723877908) (lf 3211543) (lf 3211543)))) (node (node (node (lf 729663413244969092) (lf 3539291) (lf 140748628738080) (lf 729663413244969092)) (node (lf 3154468875) (lf 7822203197156533583896) (lf 3154468875) (lf 3154468875)) (node (lf 1646665) (lf 900819986804178998) (lf 1646665) (lf 1646665)) (node (lf 68726792233005) (lf 1108004263508508699) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891648401546) (lf 10603749406) (lf 7969885243834116915238) (lf 918828891648401546)) (node (lf 1369129474381430828) (lf 116559775957036) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12544308436063486623764) (lf 138001997414408) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16443662547) (lf 118753161641992) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447000599) (lf 1080962877555081268) (lf 9076843038133824847960) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 138552693194836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 891797948303196180) (lf 1827027) (lf 1827027)) (node (lf 141304224719037) (lf 9076473702282449567758) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122606218043535) (lf 900815592649981998) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980091053) (lf 94563771990060) (lf 16980091053) (lf 16980091053)) (node (lf 1876069) (lf 891803996086911014) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 9003074038853966594068) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1062958370958917664) (lf 1543577607)) (node (lf 59926403915789) (lf 9297978751853001097240) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214667) (lf 8265060184905422045248) (lf 5302214667) (lf 5302214667)) (node (lf 139104127590573) (lf 1099008061853302892) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938927759) (lf 14227767363) (lf 972886377069330480) (lf 96217938927759)) (node (lf 31339638464533) (lf 100067638165556) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 698136016963354636) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461525) (lf 108856349163528) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 819742003801809042) (lf 138549404860494) (lf 1153056760375722092) (lf 819742003801809042)) (node (lf 4362543129) (lf 783713201815928862) (lf 4362543129) (lf 4362543129)) (node (lf 15101305037) (lf 891797948437413910) (lf 15101305037) (lf 15101305037)) (node (lf 141303419248833) (lf 675621310113693716) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1351843) (lf 112159850348620) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 7527136368864564609070) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 108862053597232) (lf 1892455) (lf 1892455)) (node (lf 3277107) (lf 1071939182068498454) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1188963496369373188) (lf 3391869) (lf 140753461166112) (lf 1188963496369373188)) (node (lf 1062952877763625100) (lf 83568655712280) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731143) (lf 9298113886230101524552) (lf 7449731143) (lf 7449731143)) (node (lf 7449731119) (lf 140753998102555) (lf 7449731119) (lf 7449731119))) (node (node (lf 1543675923) (lf 1080953531370700830) (lf 140753326932016) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 123157516910646) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401673) (lf 1071941932861472780) (lf 5973401673) (lf 5973401673)) (node (lf 7986667575) (lf 1098987168514752520) (lf 7986667575) (lf 7986667575))) (node (node (lf 31338296188949) (lf 83572548026392) (lf 31338296188949) (lf 31338296188949)) (node (lf 516147) (lf 8855301933377975222302) (lf 516147) (lf 516147)) (node (lf 15101321375) (lf 138004279394336) (lf 15101321375) (lf 15101321375)) (node (lf 3178761) (lf 1071938082556870676) (lf 3178761) (lf 3178761))) (node (node (lf 125906229502117) (lf 105563317338136) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 1008901980485763118) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 17181925424) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 8781478923887937257494) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3391829) (lf 9076897045045469675542) (lf 286731)) (node (lf 12416508069) (lf 6641602569237720039448) (lf 12416508069) (lf 12416508069)) (node (lf 125358554316932) (lf 1008905279020580916) (lf 125358554316932) (lf 125358554316932)) (node (lf 16040960235) (lf 1130537660177088582) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887797121270128132100) (lf 98965710725172) (lf 9076770951952484466724) (lf 9887797121270128132100)) (node (lf 131404458746023) (lf 116558836432926) (lf 131404458746023) (lf 131404458746023)) (node (lf 5839167571) (lf 85222083428360) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992432) (lf 972859988789870600) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 117110136316053) (lf 95668451000366) (lf 1153040265150922822) (lf 117110136316053)) (node (lf 93696104730989123407757334) (lf 13690912844) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761931) (lf 1130534357884059662) (lf 761931) (lf 761931)) (node (lf 1693418338057388088) (lf 76969035431948) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 221203) (lf 864777999537930270) (lf 221203) (lf 221203)) (node (lf 1548349) (lf 810742496698466348) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 1062939682415673380) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 9002839851673342902292) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 129749620228128) (lf 2483101701)) (node (lf 11745452171) (lf 6715425574329711493144) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964745) (lf 918834385313693750) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057873101) (lf 1062977065811017832) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 25840603750411) (lf 12080930868) (lf 8707836071577133973542) (lf 25840603750411)) (node (lf 1466419) (lf 138550008840236) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 138004279394312) (lf 14295916693) (lf 14295916693)) (node (lf 9224480056519836713138) (lf 134148203479048) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832447049751) (lf 1008906383028650038) (lf 1153052360986968152) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 131956428636256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 1071941933398343700) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345131196) (lf 1107963581577822222) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 999903581552459918) (lf 1135002773273673774) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592287) (lf 1008900880974135340) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 1130531060959739942) (lf 7315693605) (lf 7315693605)) (node (lf 3375405) (lf 1153052356423565332) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617368583) (lf 3375473) (lf 1062968266563715104) (lf 2617368583)) (node (lf 95119232770189) (lf 864774697110732824) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1008911876090347584) (lf 1679437) (lf 1679437)) (node (lf 8855504637150434525356) (lf 1130538762238869612) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 711647915559436422) (lf 15033172035) (lf 1107994367903711280) (lf 711647915559436422)) (node (lf 93091568025198314593337364) (lf 12080234548) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103366625961301253300994070) (lf 738675560435449868) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135041812513980628) (lf 130849266073608) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1253401) (lf 131948912230467) (lf 1153056760912593012) (lf 1253401)) (node (lf 101717107974297) (lf 8855220868584682405918) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980353229) (lf 1071941933532561430) (lf 16980353229) (lf 16980353229)) (node (lf 1157563658807279808) (lf 8707538824106122330132) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1351717) (lf 1135019265948090444) (lf 1351717) (lf 1351717)) (node (lf 35738356228145) (lf 8855301942174068244526) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047274535) (lf 127553751547952) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 9076536757075279380502) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188989885655097350) (lf 3506557) (lf 747687701318516772) (lf 1188989885655097350)) (node (lf 34637904994343) (lf 954846689658306584) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644899552838074382) (lf 116554004594766) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 131957436268774) (lf 81366008102920) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14161191059) (lf 810742501865848876) (lf 1108019656671526960) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 112163071557696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973385289) (lf 1107970729880502284) (lf 5973385289) (lf 5973385289)) (node (lf 135805928259766) (lf 1062968266563715080) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 48932092846101) (lf 1134990678645768216) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564861) (lf 8855337962174994251806) (lf 1564861) (lf 1564861)) (node (lf 53332555800609) (lf 135247849324571) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293449) (lf 738671705970737172) (lf 3293449) (lf 3293449))) (node (node (lf 30239724199943) (lf 116558433779736) (lf 30239724199943) (lf 30239724199943)) (node (lf 140750441906360) (lf 7527091336166825705524) (lf 140750441906360) (lf 140750441906360)) (node (lf 15503777959) (lf 1062950677531951160) (lf 15503777959) (lf 15503777959)) (node (lf 3473729) (lf 8560181045397803286550) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1062939679260966944) (lf 1204357)) (node (lf 12349391012) (lf 774702704563159064) (lf 12349391012) (lf 12349391012)) (node (lf 98530627489893313900199942) (lf 9298167918430513791028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943787) (lf 140750777180230) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787531) (lf 783709901133471768) (lf 1153049058962374692) (lf 112709673787531)) (node (lf 1071961176664260774) (lf 138549069316126) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916691) (lf 90170355646472) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347177) (lf 1098960780235292680) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 954862087250813074) (lf 1135002774548742190) (lf 1153049061244076102) (lf 954862087250813074)) (node (lf 135802505339063) (lf 14227767374) (lf 135802505339063) (lf 135802505339063)) (node (lf 680011) (lf 140747891392526) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 7305649320498383061004) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 1134993977180651550) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 7084369473998944649260) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 1098968479434702884) (lf 1876131) (lf 1876131)) (node (lf 3293473) (lf 9002902902068126203924) (lf 3293473) (lf 3293473)))) (node (node (node (lf 10000375941) (lf 3260771) (lf 17180262432) (lf 10000375941)) (node (lf 26941055131685) (lf 7822230218754297856024) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047028745) (lf 1008906378532274230) (lf 7047028745) (lf 7047028745)) (node (lf 130307900154029) (lf 1099005862830047336) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961593097067773902854) (lf 12885450816) (lf 1153052357631524902) (lf 9961593097067773902854)) (node (lf 12148170899) (lf 109962840309806) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771093) (lf 138004682096648) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566549) (lf 891802890870751240) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615582834835) (lf 1080969474624847936) (lf 1153051262549065832) (lf 100615582834835)) (node (lf 31339772813337) (lf 7084324430306089467934) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810525) (lf 85222217744406) (lf 1810525) (lf 1810525)) (node (lf 210014640652382) (lf 140747018207246) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 53330676293657) (lf 864791193677463606) (lf 53330676293657) (lf 53330676293657)) (node (lf 516151) (lf 8264952088618760306734) (lf 516151) (lf 516151)) (node (lf 1908965) (lf 1130534359494672422) (lf 1908965) (lf 1908965)) (node (lf 3457327) (lf 738672804677025814) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3375481) (lf 1062977062656868384) (lf 4765048839)) (node (lf 130304812884133) (lf 900803493592891416) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980237) (lf 8855392024062220468288) (lf 13758980237) (lf 13758980237)) (node (lf 1957999) (lf 1108016358136594459) (lf 1957999) (lf 1957999))) (node (node (lf 783713206178758790) (lf 16912449603) (lf 1108004263508508720) (lf 783713206178758790)) (node (lf 134702591025331) (lf 131953475846196) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038389123694614) (lf 828747552983023628) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135041811574325428) (lf 972878680487821320) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 48929945346069) (lf 711652313672171544) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526453) (lf 8264952079822667284510) (lf 12953526453) (lf 12953526453)) (node (lf 794719) (lf 90170355646496) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 1153003977911222292) (lf 3195139) (lf 3195139))) (node (node (lf 10773348923200854310916) (lf 131951059927126) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11806208975238779568176) (lf 8265042160611307880494) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798663) (lf 130852286480432) (lf 7986798663) (lf 7986798663)) (node (lf 3522871) (lf 972859988790083606) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2885804043) (lf 3408255) (lf 1044925280483147812) (lf 2885804043)) (node (lf 25841409253391) (lf 1080947480969527320) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510207049) (lf 138546787303502) (lf 6510207049) (lf 6510207049)) (node (lf 131957436235950) (lf 891794094777597960) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7748434236364146507923) (lf 918828892922937388) (lf 1153030368606601272) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 123158187999296) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973286937) (lf 738675560569667598) (lf 5973286937) (lf 5973286937)) (node (lf 7986913369) (lf 1071984262045827080) (lf 7986913369) (lf 7986913369))) (node (node (lf 48932092846089) (lf 12080775220) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056381) (lf 1134993975838097438) (lf 2056381) (lf 2056381)) (node (lf 141302345490649) (lf 17181925408) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522827) (lf 747678905225494548) (lf 3522827) (lf 3522827))) (node (node (lf 10847144907794593103878) (lf 138548666662936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295867593) (lf 8855256909476329340980) (lf 14295867593) (lf 14295867593)) (node (lf 7584161865) (lf 1107986673805738040) (lf 7584161865) (lf 7584161865)) (node (lf 3162439) (lf 8781623039076013375510) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 91262686642208) (lf 1335431)) (node (lf 15570763942) (lf 7084333434206809341976) (lf 15570763942) (lf 15570763942)) (node (lf 13423403142) (lf 8855301946572114755638) (lf 13423403142) (lf 13423403142)) (node (lf 68726792478765) (lf 1062968269717995608) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112711552868493) (lf 954846689523949592) (lf 1153055656032239652) (lf 112711552868493)) (node (lf 35737416622125) (lf 105564659515436) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327403610133) (lf 10402267144) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753663541480) (lf 91262015504392) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1237015) (lf 98966985883700) (lf 1153052359779008582) (lf 1237015)) (node (lf 100617327796375) (lf 16912449614) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810643) (lf 738675560972320788) (lf 1810643) (lf 1810643)) (node (lf 1711436585662906428) (lf 8707754992490189996044) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 86441664369572614550798358) (lf 1008900884195442732) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953559213) (lf 864785692227010604) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 140748495478820) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 8707908119275567382548) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1220741) (lf 3228009) (lf 1107986671322202144) (lf 1220741)) (node (lf 33538393350181) (lf 7527091320773662916632) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668906183) (lf 900825483825446976) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104396091597) (lf 140753058881640) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 87420906365067) (lf 13690830915) (lf 972878680487821360) (lf 87420906365067)) (node (lf 16308920467) (lf 11677646894) (lf 16308920467) (lf 16308920467)) (node (lf 48934106587207) (lf 135250333057032) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329169461) (lf 91262686642184) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985488019) (lf 1135019267223158860) (lf 9076870070726705397868) (lf 100615985488019)) (node (lf 3825655833) (lf 8855211861385427648542) (lf 3825655833) (lf 3825655833)) (node (lf 6241820749) (lf 747682760361295894) (lf 6241820749) (lf 6241820749)) (node (lf 1720439936224313406) (lf 9076770939857856561166) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 303139) (lf 918839886764146752) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 819750794927980590) (lf 12953575607) (lf 12953575607)) (node (lf 15906676901) (lf 1130538757541249062) (lf 15906676901) (lf 15906676901)) (node (lf 3244337) (lf 891795194289324054) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208417415) (lf 3539321) (lf 1071986461069115424) (lf 11208417415)) (node (lf 1062952877763674276) (lf 918817892639277080) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15906480269) (lf 8855446067257749012544) (lf 15906480269) (lf 15906480269)) (node (lf 7584210991) (lf 140754334629998) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731948684) (lf 89620801503262) (lf 1108013059601662000) (lf 9731948684)) (node (lf 101716973625493) (lf 112162400469046) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401685) (lf 1044920335097200652) (lf 5973401685) (lf 5973401685)) (node (lf 974951) (lf 972886377069330440) (lf 974951) (lf 974951))) (node (node (lf 31337759301641) (lf 819738704729260056) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845495992472) (lf 9297978755151535980574) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6376054815) (lf 16844718112) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 828743699054985236) (lf 3449251) (lf 3449251))) (node (node (lf 15369347237) (lf 94568200896536) (lf 15369347237) (lf 15369347237)) (node (lf 11806208974138999439392) (lf 95663283617838) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16577798375) (lf 135247849455643) (lf 16577798375) (lf 16577798375)) (node (lf 3440955) (lf 1107967979624464406) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13624254603) (lf 3539327) (lf 1107975676205858852) (lf 13624254603)) (node (lf 91276186993368266130636814) (lf 94568603549726) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7583932489) (lf 9298167936022699835476) (lf 7583932489) (lf 7583932489)) (node (lf 62129856946225) (lf 1071938082556772360) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46732801122309) (lf 1008900885470511148) (lf 9076861034940148318264) (lf 46732801122309)) (node (lf 65424633258023) (lf 13422411848) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311307448473) (lf 137998239137806) (lf 119311307448473) (lf 119311307448473)) (node (lf 7986683961) (lf 1099008059235991560) (lf 7986683961) (lf 7986683961))) (node (node (lf 119309428007061) (lf 13691387980) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056383) (lf 6715398563727063498796) (lf 2056383) (lf 2056383)) (node (lf 140752589668572) (lf 137999715532836) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244303) (lf 972858889278455828) (lf 3244303) (lf 3244303))) (node (node (lf 11745419399) (lf 7084261376612771282968) (lf 11745419399) (lf 11745419399)) (node (lf 14295834757) (lf 9298023803242437673012) (lf 14295834757) (lf 14295834757)) (node (lf 15638257865) (lf 972886381565771846) (lf 15638257865) (lf 15638257865)) (node (lf 3293511) (lf 8781695096670051434518) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90119) (lf 3244369) (lf 1153051257046138902) (lf 90119)) (node (lf 100617059360903) (lf 8264852997332330070040) (lf 100617059360903) (lf 100617059360903)) (node (lf 116561924391044) (lf 7822338320538517733428) (lf 116561924391044) (lf 116561924391044)) (node (lf 1080992019110461640) (lf 1071965573368102982) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42334217674757) (lf 94567664214060) (lf 7969885242734605287460) (lf 42334217674757)) (node (lf 131403384971431) (lf 109961766567966) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513271053890732108) (lf 137998104625160) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 62129722695729) (lf 747680004065902600) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117110136283283) (lf 819750794189783086) (lf 8707836089169320017990) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 138551887888456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159866572952) (lf 1130531059349127182) (lf 123159866572952) (lf 123159866572952)) (node (lf 1693418338862825560) (lf 140753863868424) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 118759605084308) (lf 16107307120) (lf 118759605084308) (lf 118759605084308)) (node (lf 2056363) (lf 8855220876281263800364) (lf 2056363) (lf 2056363)) (node (lf 942181) (lf 1130522264732368932) (lf 942181) (lf 942181)) (node (lf 3277079) (lf 140747420860436) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3318163) (lf 108856349163552) (lf 1089541)) (node (lf 11745468587) (lf 783709903817916440) (lf 11745468587) (lf 11745468587)) (node (lf 5973286983) (lf 8265042165009354391606) (lf 5973286983) (lf 5973286983)) (node (lf 110016824881924623630630956) (lf 1108004265991782488) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 918828891447050372) (lf 11544059948) (lf 8707755006783841157158) (lf 918828891447050372)) (node (lf 1369155862660497452) (lf 11543429164) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14564368595) (lf 118757658394632) (lf 14564368595) (lf 14564368595)) (node (lf 16443662515) (lf 127550328406024) (lf 16443662515) (lf 16443662515))) (node (node (lf 30238650327059) (lf 1135006073083625524) (lf 8781713147352444665944) (lf 30238650327059)) (node (lf 9076653869361651925158) (lf 15033172054) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 1044920335634071572) (lf 1827019) (lf 1827019)) (node (lf 141304224653533) (lf 1153003977508569102) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 855771350710796430) (lf 95667175931950) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 1080958476085739564) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 1130512369261789222) (lf 7315726437) (lf 7315726437)) (node (lf 3260711) (lf 9076861015148939018260) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617319431) (lf 3162479) (lf 1107994367903711264) (lf 2617319431)) (node (lf 90673421238059478307651620) (lf 7527136356769936703512) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15772262603) (lf 8855355995265201438784) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 1130537662727225452) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938911371) (lf 1335382) (lf 1044943972181000240) (lf 96217938911371)) (node (lf 64325255864357) (lf 105565196386356) (lf 64325255864357) (lf 64325255864357)) (node (lf 47834326425623) (lf 698139315498287116) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461493) (lf 118753161773064) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 819738705199775878) (lf 138546787237955) (lf 9076897093423981297774) (lf 819738705199775878)) (node (lf 11511056563710617616408) (lf 7822203200455068467230) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 16980386013) (lf 1044920335768289302) (lf 16980386013) (lf 16980386013)) (node (lf 141304157569248) (lf 675621311187435540) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1368227) (lf 954875280852942924) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 864786791201767470) (lf 12819226783) (lf 12819226783)) (node (lf 7449944167) (lf 138001997414448) (lf 7449944167) (lf 7449944167)) (node (lf 3375413) (lf 1107967979624333334) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205143286557491204) (lf 3416479) (lf 1108019656671526944) (lf 9740205143286557491204)) (node (lf 1433647) (lf 1008889885857792024) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 1008916274136924232) (lf 5302181903) (lf 5302181903)) (node (lf 110620845065368920025317422) (lf 140754334695542) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3422740499) (lf 1080950779504255006) (lf 1099009158747635760) (lf 3422740499)) (node (lf 9002857885867424759972) (lf 131953610063926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401625) (lf 1130534357749841932) (lf 5973401625) (lf 5973401625)) (node (lf 16577872102) (lf 1107994367903711240) (lf 16577872102) (lf 16577872102))) (node (node (lf 48930482233365) (lf 954846693550620696) (lf 48930482233365) (lf 48930482233365)) (node (lf 516123) (lf 9298023791147809767454) (lf 516123) (lf 516123)) (node (lf 15034212510) (lf 129752774836256) (lf 15034212510) (lf 15034212510)) (node (lf 3211529) (lf 1098959680723746836) (lf 3211529) (lf 3211529))) (node (node (lf 125905692565637) (lf 109961363914776) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620231151800) (lf 1080959575597432878) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 891813891691561016) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 9076626829067826954262) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 1153056754604359702) (lf 77978150488493595035746308)) (node (lf 15637733541) (lf 7084324427007554584600) (lf 15637733541) (lf 15637733541)) (node (lf 1630279) (lf 1080962874132250676) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1107994370387132486) (lf 15906726091) (lf 15906726091))) (node (node (lf 1207006484530044938) (lf 100065222352950) (lf 8707908128071660404772) (lf 1207006484530044938)) (node (lf 131403384938639) (lf 10603905054) (lf 131403384938639) (lf 131403384938639)) (node (lf 7718232147) (lf 85222217662472) (lf 7718232147) (lf 7718232147)) (node (lf 132507192107241) (lf 1044917583901540360) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136283269) (lf 1008901984982138926) (lf 8707908146763358076998) (lf 117110136283269)) (node (lf 101717107957927) (lf 123158993305676) (lf 101717107957927) (lf 101717107957927)) (node (lf 761883) (lf 1098963530759962638) (lf 761883) (lf 761883)) (node (lf 1693417238545760312) (lf 1107962482066194444) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 221195) (lf 900806796556959774) (lf 221195) (lf 221195)) (node (lf 4362575925) (lf 8264952087519248678956) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 1130533259848810532) (lf 1892581) (lf 1892581)) (node (lf 3178785) (lf 9076626827968315326484) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 130849266073632) (lf 2483134469)) (node (lf 15772016811) (lf 7084360455804573614104) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 954863182198456374) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057873069) (lf 1130533264412213352) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 25840603750407) (lf 12215148598) (lf 1153040263003439142) (lf 25840603750407)) (node (lf 3691421747) (lf 98967723868206) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237781) (lf 129752774836232) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007157) (lf 135247849324552) (lf 2007157) (lf 2007157))) (node (node (lf 84022336846697872777953286) (lf 1080963977066709046) (lf 1153056759033544792) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 138553498501216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 1130534358286712852) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345000124) (lf 140747018076174) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 35736342749209) (lf 98965710815284) (lf 35736342749209) (lf 35736342749209)) (node (lf 532543) (lf 1080958476085805100) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 1062940781927301158) (lf 7852564517) (lf 7852564517)) (node (lf 3391789) (lf 9076897043945958047764) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764852231) (lf 3457393) (lf 1071975465952673824) (lf 4764852231)) (node (lf 130303739125925) (lf 8265006119719660945432) (lf 130303739125925) (lf 130303739125925)) (node (lf 7315496973) (lf 1080969471202017344) (lf 7315496973) (lf 7315496973)) (node (lf 9298240007368015970476) (lf 140754334613612) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 783705509597364358) (lf 16107462768) (lf 140750776483888) (lf 783705509597364358)) (node (lf 93091568007182266614972436) (lf 116560312827956) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511432038939215151126) (lf 1130493675819008012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980596) (lf 135247849455624) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 18143619768341) (lf 1135030262339436640) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526455) (lf 9297942726354516951070) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 1130534358420930582) (lf 1826911) (lf 1826911)) (node (lf 141303352131776) (lf 8781325800401094754324) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 29140078338053) (lf 116557896908878) (lf 29140078338053) (lf 29140078338053)) (node (lf 35738356228129) (lf 900815588220796974) (lf 35738356228129) (lf 35738356228129)) (node (lf 7986864231) (lf 138004279394352) (lf 7986864231) (lf 7986864231)) (node (lf 3408183) (lf 1153011674626949142) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1188989885655097348) (lf 3539325) (lf 828752495148138532) (lf 1188989885655097348)) (node (lf 26941189316623) (lf 8265096191712208519192) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231113) (lf 1135023662652096590) (lf 5302231113) (lf 5302231113)) (node (lf 1080995317913796782) (lf 738671705165299720) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013723795) (lf 819749701120606252) (lf 140753863868464) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 12885540928) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385241) (lf 1130538755796418572) (lf 5973385241) (lf 5973385241)) (node (lf 16577773750) (lf 1071975465952673800) (lf 16577773750) (lf 16577773750))) (node (node (lf 31338296188937) (lf 10604380190) (lf 31338296188937) (lf 31338296188937)) (node (lf 1548467) (lf 86867190595614) (lf 1548467) (lf 1548467)) (node (lf 6510321697) (lf 135250333057056) (lf 6510321697) (lf 6510321697)) (node (lf 3326217) (lf 8707601874500905631764) (lf 3326217) (lf 3326217))) (node (node (lf 56628540203047) (lf 10201251864) (lf 56628540203047) (lf 56628540203047)) (node (lf 581699) (lf 819754093462863924) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 1098979474550980664) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506497) (lf 9076689879462610255894) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1098968476816801824) (lf 1335429)) (node (lf 127555698213028) (lf 8264916047727113371672) (lf 127555698213028) (lf 127555698213028)) (node (lf 98531217785703672605851654) (lf 7527136373262611120182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772246187) (lf 140754334302278) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552835723) (lf 810737553325326360) (lf 9076861023945032040484) (lf 112711552835723)) (node (lf 1071952929991475342) (lf 95669054717996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309182611) (lf 137999715434504) (lf 16309182611) (lf 16309182611)) (node (lf 1153054011731837160) (lf 1107967979624251400) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7822230218758660702340) (lf 1135002771931029550) (lf 9076861042636729712710) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 704590) (lf 101717107859607) (lf 101717107859607)) (node (lf 614427) (lf 698140415546802196) (lf 614427) (lf 614427)) (node (lf 2072701) (lf 7969732107153134878732) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 819749699845537836) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 819749695953223724) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 1130537657895387172) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 8707836061681529323540) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3342691) (lf 972878680487821344) (lf 11074117765)) (node (lf 59926672416811) (lf 8264952076524132401176) (lf 59926672416811) (lf 59926672416811)) (node (lf 57730333745161) (lf 1080963973643943990) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091621) (lf 1130537662458789992) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9961593105863866925062) (lf 13423108168) (lf 9076897053841562697766) (lf 9961593105863866925062)) (node (lf 16308936883) (lf 112161863598126) (lf 16308936883) (lf 16308936883)) (node (lf 14832803989) (lf 134150821412872) (lf 14832803989) (lf 14832803989)) (node (lf 8389566517) (lf 972867685371379720) (lf 8389566517) (lf 8389566517))) (node (node (lf 87421443301511) (lf 109962102161480) (lf 9076870068527682142312) (lf 87421443301511)) (node (lf 3825655861) (lf 7822194193255813709854) (lf 3825655861) (lf 3825655861)) (node (lf 6510321749) (lf 137998775877654) (lf 6510321749) (lf 6510321749)) (node (lf 210014640652350) (lf 1153022669206519822) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1297071879269629976) (lf 900819990696493110) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 4228243487) (lf 8855247898978539700270) (lf 4228243487) (lf 4228243487)) (node (lf 15638241445) (lf 1098969578946330662) (lf 15638241445) (lf 15638241445)) (node (lf 3506479) (lf 747680004065984534) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10134610055) (lf 3408249) (lf 1071984262045827104) (lf 10134610055)) (node (lf 130303739076749) (lf 900803494129762328) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 1008911876090413120) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211051) (lf 1108016360619688046) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731948684) (lf 810737553727979550) (lf 140751984590896) (lf 9731948684)) (node (lf 134702322573477) (lf 138550545711156) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777753) (lf 891797947766325260) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 1062950674377408520) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768329) (lf 774702708455473176) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288703129) (lf 7379517371482252951582) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338079) (lf 91269867290656) (lf 6510338079) (lf 6510338079)) (node (lf 3219847) (lf 738671705165398036) (lf 3219847) (lf 3219847))) (node (node (lf 10773348927598900822020) (lf 1080987065535823968) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11806208975238779568160) (lf 8855337970971087274030) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986798631) (lf 138004682096688) (lf 7986798631) (lf 7986798631)) (node (lf 3277113) (lf 1044917583901753366) (lf 3277113) (lf 3277113)))) (node (node (node (lf 80396297311661228071944203) (lf 3441023) (lf 1062939679261065252) (lf 80396297311661228071944203)) (node (lf 61026049810471) (lf 1134990677303279640) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583948873) (lf 1008922871206690900) (lf 7583948873) (lf 7583948873)) (node (lf 131407344877742) (lf 972858889278226440) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1220629) (lf 94568939372588) (lf 8781623057767711047736) (lf 1220629)) (node (lf 65424767508519) (lf 131954281152576) (lf 65424767508519) (lf 65424767508519)) (node (lf 103971162662587912732344344) (lf 1130493675953225742) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986913337) (lf 1099005860212703240) (lf 7986913337) (lf 7986913337))) (node (node (lf 101715094462613) (lf 12214992950) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564851) (lf 954849988193189918) (lf 1564851) (lf 1564851)) (node (lf 141302345474265) (lf 747687708499165220) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195149) (lf 8707610881700160389140) (lf 3195149) (lf 3195149))) (node (node (lf 10847144912192639614982) (lf 6346391613663047041048) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15369609417) (lf 9297978767246163886132) (lf 15369609417) (lf 15369609417)) (node (lf 13282160193960349040712) (lf 1130538758749208632) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3211591) (lf 9076770944255903072278) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 972868784883023904) (lf 1204363)) (node (lf 15570763940) (lf 7379481339386699038744) (lf 15570763940) (lf 15570763940)) (node (lf 126457260597382) (lf 9298023804341949300790) (lf 126457260597382) (lf 126457260597382)) (node (lf 68727060930637) (lf 1130533263338471512) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552835717) (lf 83568655622168) (lf 972868784883105830) (lf 112711552835717)) (node (lf 62125695688749) (lf 109962706092076) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308438262711230546) (lf 16844718088) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140753663525096) (lf 3221487624) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 17044108140563) (lf 954862087988478004) (lf 1153056757825585222) (lf 17044108140563)) (node (lf 105015642742935) (lf 14227783764) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810635) (lf 1130494775867523092) (lf 1810635) (lf 1810635)) (node (lf 1711436585126035516) (lf 8707836057283482812428) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 86441664369572614550798350) (lf 1080958478233501740) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980123837) (lf 8265006130714777223212) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 140754334023716) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 8781695095570539806740) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1351813) (lf 3309929) (lf 140749836845088) (lf 1351813)) (node (lf 26941055082509) (lf 819738700300075032) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 900825484362317888) (lf 15638143177) (lf 15638143177)) (node (lf 139104396091565) (lf 140754334580840) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96216999387275) (lf 1335374) (lf 1071957873766367280) (lf 96216999387275)) (node (lf 1482805) (lf 123156980039726) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 138005219033096) (lf 52232775721031) (lf 52232775721031)) (node (lf 139104664576213) (lf 891803990382395400) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100615985488007) (lf 116553870327875) (lf 1153052362329145452) (lf 100615985488007)) (node (lf 35737953542169) (lf 6715398556030482104350) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369941) (lf 1130494776001740822) (lf 8389369941) (lf 8389369941)) (node (lf 141304224686305) (lf 9076861011850404134926) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 319523) (lf 105562780581952) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 819750795464851502) (lf 12953575599) (lf 12953575599)) (node (lf 2007269) (lf 140748629696550) (lf 2007269) (lf 2007269)) (node (lf 3309873) (lf 972859988789952534) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 1108015258624950304) (lf 13355901063)) (node (lf 1062944631225090188) (lf 8855355973274968883224) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472097464460) (lf 1008916274136858696) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856700463) (lf 1108019659154571380) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1187982) (lf 86866653634590) (lf 140753058463792) (lf 1187982)) (node (lf 134702591025317) (lf 12214452278) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106603545) (lf 1130531059214909452) (lf 48934106603545) (lf 48934106603545)) (node (lf 974935) (lf 1044943972181000200) (lf 974935) (lf 974935))) (node (node (lf 48929945346057) (lf 864774701003046936) (lf 48929945346057) (lf 48929945346057)) (node (lf 516157) (lf 7527136360068471586846) (lf 516157) (lf 516157)) (node (lf 778319) (lf 108862053597216) (lf 778319) (lf 778319)) (node (lf 3457285) (lf 891794094777696276) (lf 3457285) (lf 3457285))) (node (node (lf 12148056197) (lf 95667712540696) (lf 12148056197) (lf 12148056197)) (node (lf 141300197744825) (lf 1008901980485697582) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257863) (lf 135250333057072) (lf 15638257863) (lf 15638257863)) (node (lf 3473723) (lf 140747555078166) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11476787339) (lf 1335440) (lf 140748494602276) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 95668115193886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7584096333) (lf 9298239993616737894484) (lf 7584096333) (lf 7584096333)) (node (lf 7584211049) (lf 1098959680723648520) (lf 7584211049) (lf 7584211049))) (node (node (lf 10182836929063844724740) (lf 1080958479508570156) (lf 9076870042139403075640) (lf 10182836929063844724740)) (node (lf 65424633258007) (lf 116561655005256) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709622395033) (lf 828747553117241358) (lf 123709622395033) (lf 123709622395033)) (node (lf 7852597337) (lf 1108015258624950280) (lf 7852597337) (lf 7852597337))) (node (node (lf 101165338640532) (lf 1179726) (lf 101165338640532) (lf 101165338640532)) (node (lf 1466539) (lf 7379481350381815316524) (lf 1466539) (lf 1466539)) (node (lf 140752589668568) (lf 828752501791981604) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195157) (lf 1044916484390125588) (lf 3195157) (lf 3195157))) (node (node (lf 15503581351) (lf 7526983234382605828120) (lf 15503581351) (lf 15503581351)) (node (lf 15369576581) (lf 900818886755680308) (lf 15369576581) (lf 15369576581)) (node (lf 132506789388489) (lf 1044943975603830854) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342663) (lf 9076843001849941131286) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155655) (lf 3342673) (lf 9076870023447705403414) (lf 155655)) (node (lf 127005875364007) (lf 9297870665461944008728) (lf 127005875364007) (lf 127005875364007)) (node (lf 125358017413252) (lf 918833285802065972) (lf 125358017413252) (lf 125358017413252)) (node (lf 1925227) (lf 1130534361642156102) (lf 1925227) (lf 1925227))) (node (node (lf 1206988890263601156) (lf 95668451541038) (lf 8707755005684329529380) (lf 1206988890263601156)) (node (lf 131403384971407) (lf 112160789856286) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513271053890732104) (lf 85221680726024) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 7584194609) (lf 82466593488904) (lf 7584194609) (lf 7584194609))) (node (node (lf 99516071190661) (lf 864786796906020910) (lf 8781623065464292442182) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 13690847308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 1062934733740933134) (lf 778333) (lf 778333)) (node (lf 1693418338862825528) (lf 140753998102536) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1269787) (lf 16912613500) (lf 1269787) (lf 1269787)) (node (lf 2056347) (lf 7084360466799689891884) (lf 2056347) (lf 2056347)) (node (lf 876647) (lf 1044925283906158628) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 7969822183543728963604) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3375457) (lf 118753161773088) (lf 872488965)) (node (lf 11611234443) (lf 8264925054926368129048) (lf 11611234443) (lf 11611234443)) (node (lf 7047028807) (lf 8855337975369133785142) (lf 7047028807) (lf 7047028807)) (node (lf 110016382146554406048989228) (lf 1130538760896692312) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828891648401540) (lf 11678277678) (lf 8781541983078813581350) (lf 918828891648401540)) (node (lf 1369155863667154990) (lf 123156845821996) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 119311307530389) (lf 138003205521416) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880275) (lf 129749620097032) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836371475) (lf 100066497511478) (lf 9076861052532334362712) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 16107044950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 1130531059751780372) (lf 2056415) (lf 2056415)) (node (lf 141304224653501) (lf 78068547059726) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 999886538786652302) (lf 95667175997486) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592311) (lf 8265096202707324796972) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 1130522264866586662) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 1153051256911921172) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 140750776483872) (lf 4764803079)) (node (lf 90673421238059478307651596) (lf 864774696573861912) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 954868679756595264) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007368016167116) (lf 1108015258624950299) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938911367) (lf 704579) (lf 1062958370958917680) (lf 96217938911367)) (node (lf 64324987297813) (lf 109963242962996) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 698140415009931276) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 127550328537096) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 819742003801809030) (lf 116554004594755) (lf 1153055660998295662) (lf 819742003801809030)) (node (lf 106115288719541) (lf 783713202352799774) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832804045) (lf 1130531059885998102) (lf 14832804045) (lf 14832804045)) (node (lf 141304157569216) (lf 7305586274501646270484) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1400995) (lf 1008918476381487180) (lf 1400995) (lf 1400995)) (node (lf 864796144030826654) (lf 7822284274044454305838) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7986815079) (lf 118757658394672) (lf 7986815079) (lf 7986815079)) (node (lf 3391797) (lf 140747554947094) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1188989884648439812) (lf 3441021) (lf 140753863868448) (lf 1188989884648439812)) (node (lf 26941189349415) (lf 1080947480969461784) (lf 26941189349415) (lf 26941189349415)) (node (lf 7449731087) (lf 9298239987019668127816) (lf 7449731087) (lf 7449731087)) (node (lf 132507192090799) (lf 747675606019325960) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10134659219) (lf 1134996726899245086) (lf 1108016358136594480) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 138550679928886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288981) (lf 1098963530625744908) (lf 6510288981) (lf 6510288981)) (node (lf 135805928259766) (lf 140750776483848) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 31337759285257) (lf 83572548091928) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 900806792127774750) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 130852286480416) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 1107966880112705556) (lf 3227913) (lf 3227913))) (node (node (lf 8412526040113556504708) (lf 112160387203096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140750441922748) (lf 7084369478396991160372) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781959) (lf 1130522266074546232) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 1153022669743390742) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 90163174998048) (lf 1106053)) (node (lf 15637880999) (lf 7379472332187444281368) (lf 15637880999) (lf 15637880999)) (node (lf 47834058006599) (lf 8265096207105371308084) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726059) (lf 1130538759688732742) (lf 15906726059) (lf 15906726059))) (node (node (lf 1207006484530044932) (lf 9664380995) (lf 8781695104366632828964) (lf 1207006484530044932)) (node (lf 131404458745999) (lf 123155906297886) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839151123) (lf 137998775795720) (lf 5839151123) (lf 5839151123)) (node (lf 141303419363565) (lf 1062931982679457800) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 810731505810817156) (lf 1080959579020197934) (lf 9003056051943247773766) (lf 810731505810817156)) (node (lf 101717107957911) (lf 131955086458956) (lf 101717107957911) (lf 101717107957911)) (node (lf 778323) (lf 1107970730014720014) (lf 778323) (lf 778323)) (node (lf 2072827) (lf 140746883858444) (lf 2072827) (lf 2072827))) (node (node (lf 1302683) (lf 86871082909726) (lf 1302683) (lf 1302683)) (node (lf 4362575917) (lf 8855247897879028072492) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 1071946881670430756) (lf 1925349) (lf 1925349)) (node (lf 3211553) (lf 8560181044298291658772) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 134148203610144) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 7379508360984463310872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047159881) (lf 100061330128950) (lf 7047159881) (lf 7047159881)) (node (lf 139104127639757) (lf 1071984265065775208) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43433863667727) (lf 12885426211) (lf 8707908129171172032550) (lf 43433863667727)) (node (lf 92487031301390908245950482) (lf 100067235512366) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443449557) (lf 138004547862536) (lf 16443449557) (lf 16443449557)) (node (lf 68727329415221) (lf 17180131336) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 84023517546404981246148614) (lf 1135007172595253302) (lf 8781713156148537688168) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 138554572243056) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 1130538756333289492) (lf 1663131) (lf 1663131)) (node (lf 9445872513899808129212) (lf 738668407435853838) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 53328528793625) (lf 954862086713409588) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228309039) (lf 7379508373079091216430) (lf 4228309039) (lf 4228309039)) (node (lf 15906709733) (lf 1130533259983028262) (lf 15906709733) (lf 15906709733)) (node (lf 3457325) (lf 1153055654958497812) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 1108004263508508704) (lf 2617434119)) (node (lf 130303739125901) (lf 8855301930079440338968) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124504285601153036) (lf 954868679890862144) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298226494919463764140) (lf 1099009161364930670) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 783713206245908618) (lf 16107044931) (lf 1062968266563715120) (lf 783713206245908618)) (node (lf 101716973740197) (lf 12080300084) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511405016791359471638) (lf 747682759690207244) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1135041812513849524) (lf 17180262408) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 13745439023113) (lf 1135039058432458864) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719513) (lf 7527082316872943042590) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338135) (lf 1107970730551590934) (lf 6510338135) (lf 6510338135)) (node (lf 1157563658807279808) (lf 9002686729286012026900) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10773132750418740527108) (lf 131951059927118) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738221944865) (lf 7822320302841473335342) (lf 35738221944865) (lf 35738221944865)) (node (lf 7449927751) (lf 129752774836272) (lf 7449927751) (lf 7449927751)) (node (lf 3424567) (lf 7305658333195195957270) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138699) (lf 3359103) (lf 891802890870849572) (lf 1138699)) (node (lf 61026184060967) (lf 9298113859841822457880) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510207053) (lf 123151745466446) (lf 6510207053) (lf 6510207053)) (node (lf 1080995317913796782) (lf 81367081844744) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161207443) (lf 864785697394393132) (lf 140753998102576) (lf 14161207443)) (node (lf 1499191) (lf 116561118134336) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 140747891376140) (lf 6510288969) (lf 6510288969)) (node (lf 135805928259766) (lf 1108004263508508680) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 48930482233353) (lf 11543904300) (lf 48930482233353) (lf 48930482233353)) (node (lf 1548459) (lf 1008893184392675358) (lf 1548459) (lf 1548459)) (node (lf 6510288929) (lf 138005219033120) (lf 6510288929) (lf 6510288929)) (node (lf 3457291) (lf 9002749779680795328532) (lf 3457291) (lf 3457291))) (node (node (lf 10846928735012479320070) (lf 123155503644696) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 614467) (lf 7822239241346715402292) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 1130537659237564472) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 1153030366324899862) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3178841) (lf 1107975676205760544) (lf 1138823)) (node (lf 15570616484) (lf 8855211858086892765208) (lf 15570616484) (lf 15570616484)) (node (lf 98531217821732469624815622) (lf 864791189785149494) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234301610) (lf 1044953871208480856) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95117487743109) (lf 864774695634100248) (lf 9076870031144286797860) (lf 95117487743109)) (node (lf 1071961176664260750) (lf 98967589650476) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133055135768722) (lf 91269867290632) (lf 133055135768722) (lf 133055135768722)) (node (lf 132507124990184) (lf 140747554865160) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 954862087049461892) (lf 819754099167117364) (lf 1153051260267364422) (lf 954862087049461892)) (node (lf 135802102669479) (lf 15033172046) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955020955674) (lf 1130485979774369812) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1711436585663037532) (lf 891789696731316236) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 18144022421519) (lf 918828891647868972) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389107757) (lf 8264961094718503436332) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 1107975678689460260) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 9002983966861419020308) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1155205) (lf 3178857) (lf 1062950674377408544) (lf 1155205)) (node (lf 24741897609229) (lf 7084369463003828371480) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270279) (lf 1135007169977696310) (lf 14564270279) (lf 14564270279)) (node (lf 132507057823949) (lf 1108013062084804712) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961593105864873598986) (lf 13422362691) (lf 1153055656166457382) (lf 9961593105864873598986)) (node (lf 12282388627) (lf 11677581358) (lf 12282388627) (lf 12282388627)) (node (lf 16443416725) (lf 138005084798984) (lf 16443416725) (lf 16443416725)) (node (lf 7852564533) (lf 1044925280483049480) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615985504407) (lf 1080973869248479299) (lf 1153052362060709992) (lf 100615985504407)) (node (lf 35737953558553) (lf 774706003098042398) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321741) (lf 738675561106538518) (lf 6510321741) (lf 6510321741)) (node (lf 210014640521278) (lf 7969885230639977381902) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1297089471455674392) (lf 100065222443062) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 516143) (lf 9297969756748374245422) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 1130537658029604902) (lf 16443613413) (lf 16443613413)) (node (lf 3178801) (lf 82466593570838) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 1108013059601661984) (lf 11208351879)) (node (lf 130304812884109) (lf 9298059816646293913624) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906611405) (lf 1080969471202082880) (lf 15906611405) (lf 15906611405)) (node (lf 7584211047) (lf 1130538762373087342) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731948684) (lf 819744752982736926) (lf 1062977062656868400) (lf 9731948684)) (node (lf 103916265447589) (lf 105565330604086) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348821) (lf 1130512367516958732) (lf 53332287348821) (lf 53332287348821)) (node (lf 974963) (lf 1098979471933243400) (lf 974963) (lf 974963))) (node (node (lf 31338296188951) (lf 783709907710230552) (lf 31338296188951) (lf 31338296188951)) (node (lf 12416622745) (lf 8264961087021922041886) (lf 12416622745) (lf 12416622745)) (node (lf 6376054863) (lf 137999849668640) (lf 6376054863) (lf 6376054863)) (node (lf 3260675) (lf 747678904554356756) (lf 3260675) (lf 3260675))) (node (node (lf 12148121765) (lf 1135039057157390448) (lf 12148121765) (lf 12148121765)) (node (lf 11806208975238779502624) (lf 9298059828740921819182) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6912794663) (lf 134150821412912) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 1062931982679670806) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597722763) (lf 3473791) (lf 1071946878650023972) (lf 9597722763)) (node (lf 34637770711055) (lf 8855446045267516456984) (lf 34637770711055) (lf 34637770711055)) (node (lf 7584096335) (lf 1080980466318360660) (lf 7584096335) (lf 7584096335)) (node (lf 1974385) (lf 1044916484389896200) (lf 1974385) (lf 1974385))) (node (node (lf 46732801122323) (lf 954857689941966892) (lf 1153049060304551992) (lf 46732801122323)) (node (lf 65424767508503) (lf 138551351017536) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709622493385) (lf 747682759824424974) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986815065) (lf 1108013059601661960) (lf 7986815065) (lf 7986815065))) (node (node (lf 119307280507029) (lf 12886081600) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564843) (lf 9298113863140357341214) (lf 1564843) (lf 1564843)) (node (lf 123709958095064) (lf 1130494776941264932) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244301) (lf 828743699055116308) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120685952352403462) (lf 6420178589958019465240) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758963845) (lf 864790090273521716) (lf 13758963845) (lf 13758963845)) (node (lf 132506789404873) (lf 140749837656120) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227975) (lf 1153040261929697302) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335435) (lf 3473755) (lf 1071947978161569824) (lf 1335435)) (node (lf 1400875) (lf 7527055291976643887128) (lf 1400875) (lf 1400875)) (node (lf 126457260597382) (lf 900819986267308086) (lf 126457260597382) (lf 126457260597382)) (node (lf 68727060930605) (lf 1130534362850115672) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774698310208405636) (lf 1134996726496591896) (lf 1107976775717486630) (lf 774698310208405636)) (node (lf 62126769446959) (lf 112161729380396) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544200349672429731860) (lf 101165472088072) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 7986913395) (lf 101158828113928) (lf 7986913395) (lf 7986913395))) (node (node (lf 30238650343447) (lf 98966985949236) (lf 8707908156658962727000) (lf 30238650343447)) (node (lf 135802505322647) (lf 123159530176596) (lf 135802505322647) (lf 135802505322647)) (node (lf 2056413) (lf 85222083657748) (lf 2056413) (lf 2056413)) (node (lf 14020088509751603462204) (lf 9076861010750892507148) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 86441664369572064459407374) (lf 1135001673762045996) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 900814488709169196) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 91269867372582) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 9076843000750429503508) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3342697) (lf 972886377069330464) (lf 1105927)) (node (lf 59926672416805) (lf 7822239225953552613400) (lf 59926672416805) (lf 59926672416805)) (node (lf 127557845983430) (lf 918839882334961728) (lf 127557845983430) (lf 127557845983430)) (node (lf 132507057627309) (lf 1071986464089030764) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 87420906365063) (lf 639043) (lf 1098979471933243440) (lf 87420906365063)) (node (lf 31339638579237) (lf 131953073193006) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254343) (lf 17181138952) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576181) (lf 972868784883023880) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6715326495144419672198) (lf 5772001347) (lf 9076897092324469669996) (lf 6715326495144419672198)) (node (lf 4362543157) (lf 7084333437505344225310) (lf 4362543157) (lf 4362543157)) (node (lf 8389369933) (lf 85222217875478) (lf 8389369933) (lf 8389369933)) (node (lf 141304224686273) (lf 9076870019049658892302) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 352291) (lf 954868683783176256) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 8264961095818015064110) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 140754334040102) (lf 16443547813) (lf 16443547813)) (node (lf 3326257) (lf 1044917583901622294) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 140753326932000) (lf 13356032135)) (node (lf 1062952877763674252) (lf 9298077831044803428376) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5302214727) (lf 1080973869248528456) (lf 5302214727) (lf 5302214727)) (node (lf 7449960527) (lf 1130538762775740532) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187980) (lf 86867190505502) (lf 1071986461069115440) (lf 1187980)) (node (lf 134702591025301) (lf 116560447045686) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288983) (lf 1062934733606715404) (lf 6510288983) (lf 6510288983)) (node (lf 974903) (lf 1062958370958917640) (lf 974903) (lf 974903))) (node (node (lf 48932092846103) (lf 900803498022076440) (lf 48932092846103) (lf 48932092846103)) (node (lf 499763) (lf 864777995108745246) (lf 499763) (lf 499763)) (node (lf 6375989279) (lf 118757658394656) (lf 6375989279) (lf 6375989279)) (node (lf 3482023) (lf 972858889278324756) (lf 3482023) (lf 3482023))) (node (node (lf 15369412773) (lf 98966247473176) (lf 15369412773) (lf 15369412773)) (node (lf 141300197728441) (lf 1080959575597367342) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257831) (lf 138005219033136) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 7305739397988488773654) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13624270987) (lf 1179715) (lf 8560118002699601379364) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 98966650126366) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7584096329) (lf 1135039055815114838) (lf 7584096329) (lf 7584096329)) (node (lf 62129856913457) (lf 1107966880112607240) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83418980840614172431630340) (lf 1135001675037114412) (lf 9076897063737167347768) (lf 83418980840614172431630340)) (node (lf 34638307581975) (lf 13422477384) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866671304) (lf 891797947900542990) (lf 123159866671304) (lf 123159866671304)) (node (lf 7852597305) (lf 140753326931976) (lf 7852597305) (lf 7852597305))) (node (node (lf 118757524684948) (lf 14228258900) (lf 118757524684948) (lf 118757524684948)) (node (lf 1466523) (lf 7822203208151649861676) (lf 1466523) (lf 1466523)) (node (lf 140752589652184) (lf 891802896575283236) (lf 140752589652184) (lf 140752589652184)) (node (lf 3277077) (lf 1062930883168043028) (lf 3277077) (lf 3277077))) (node (node (lf 12282290311) (lf 711652309242986520) (lf 12282290311) (lf 12282290311)) (node (lf 15369674957) (lf 7822320306140008218676) (lf 15369674957) (lf 15369674957)) (node (lf 16175145189) (lf 1130531063107223622) (lf 16175145189) (lf 16175145189)) (node (lf 3457357) (lf 1153049058022850582) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p38708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46e42cd866c8ddf178437792cf8b3619d2966d24d106d4b2e13781f2a5931924963c59b0d954b1602f91eca5871a842de85a0a5830c0c95b52bf8ba6131c20b432b904a1daa194c32906ea0caa95bc1bd256d4af63d1877b90a21dea95dc00f02814ae60de81f324d601a295bc5cb009e07d25fdc12f0f4a1e16423878485db016420e42e985da0db41744b8797222fec1cb8b8697230e441c6838f17213d6e0a38f5b02d240d20a3c16702e63d7a0a1c1470032050a833d06720320b1c7b452b58756155491652b3a5663d7c81a81511f794ace9598f5b02be3d0a959c16b02a63ee2369c5410d9f13dc2bb46518da61644367464d8ca2163c32652b18a8a1cf42bd47af909e1eba957c7470af94ab6110827ea55717040f344ab895614c2954c60b0cd94a9e03b809ea54b1a8436652a38d4216f436652a18a8a1d1a104c3c3078a082294fc3c106454a762cf8022a537039c0a0529389ce27aa41fc7e3107d1eb694987ac83a706ec016824303a504560738114a533039c03b8022a52f1c3c3a446ed8d421b42374c6e90b2e1bb294ac6450e894a4e4328872a32b063c8ca8530a52307142f482088aff15042a1840a8afb15fc28c857c8fc321ec1b487f10fc14a3e183928d90ea1f3e42c87cea5170ef433652898ac615da248c4910d554a1e03b80ca85a30b440875285838e089c0115283882a1fcc0355263808e498a940d15706b2043a93fc5d90cd549f617a81f4a4f70ef41f052798036168293bc5d7082b0fb420a527587da014c20b527385620e22938c1c50bca1682937c1bd02aa0c0c031926d83ea49ae8bc8762a4d303bc24b525580a627462149254936327444d886b3135d274635a86b913a1499e03387978f2e217c3b247bb90a21eea92fc5f503e645e441b47b790ba1eda92ad25524be019a932d24d1005498e1f6841524c3019c3f9c7f324bf21743b1486f90de21c4404525d80320074065525b8866109c6515259844a0a4292bc49d10ce203642c880c8d4f168438886a70a6149561f681bd0f3e1fcc0fa86e1082d45a62db868f0e42191c22d91690c91494e21e860490c70ea41e9475990c61d644148570a4a3219c42bc7090eb71d6c42b524f8f2a493642e87f2a497001404552498376074a923cae9150a06b44f25245852219ba921c1fb0cdd49069208c8d029a322a920c16102aa345291fc3950e3148f62ec86048d471c44351523b8eee1e628b4c747073619c48df91692366089436682dd04b11a8e3518530a4731b1c39640a781ce0442051c0a30022029a8bfc3c322fd48b69168570a46f06241d8811f033548d60c483b5015e0672906c3a9241948ce36186bd0b4148c636e8732a45f0e5c311871ca45b0f5c915c82b105a1fb20d4c18f035148a6266872f90261e221f5c54b0e5d0466387872d0e5e1a842db85a08227044c009811887d30fac1b583e8a44f00ec20247558eca1d4e00687550ea548963088448a44701748ee52218e72487e8ad8826a43b16cc201521b8b52074a90cc32123f9485e2f392158d420c64375521385720e22908c54708b9483e1588324a41b0e441eb520b803a0502904c0e702891f5642387d4a40f070c01e8022a40b10e48fd5203844a09623bec85f0ef9211642e88449a17342c6848530a403170401e8406a3ff217c3cb51fd8d421baa8fdc5dd083947e60748388a3ef00e417081148103064c0404819908e20628fac5e30bd60a4a8f2c01d02911e1e8f28786a3e7194c14b51f185060e228f7c60b0cd547b62f5841ca3d7071410451e981da04fa8f3c0e7027d47964388826a3c7040c0848022a3c3166c36651df844a0a5a8eec5e70841476e2f58420a3b307142f582088eef21443bb51d7873a0f9a3bfc8470efd210e4288842a3ab1a84365480f8e1e1cba400c871101d1d7e3af8800a3a721943d651d1a2ca20a28e7c80f10e2218240ac82d1029204e3ad8812a39b205441687d0a3971c3417a8704a3931ad41ca871aa38f182c32447c590de21c43e251c5844a0a4a8e1c5db0c0947062c686e6a37f165c2cd866aa37b16342c7866aa37715748b551b98bc21b9a426c75f109946de8ad8860a36b157432c8732a3670e6c1f051b1873646be1ac83e0a2ab0d548aa51ad86be0c1a8d5c33f07a546a60e381c90711469e8d183d4a34b089412f51a387b61ce28a8c65922a146861b78292a33f1c3c1d186450e6146761d39184a337461c1ea5199a30e0f4a8cbc1d7073e09628cac0ef03511f1e43287c6a327122c2664261813a078413051918802008a8c7c2b1231546361c88b04a31708941cf8388a3130cfc35a83d30e32461e8b287e6a30b0ab4183518386a2060a8c0c10b030945fe0c78137035145f62d88604a2f716f4204517990ba1e7a068c0af01a119ce1ed83d88ce319c42ca867281a3197479440cf819e005c06847ef90f60f4c3b0c7610fdd45de32d86df0e6945d609c8182a2e71ce48b8c27f10ee1ece42787b2a2df196c8b6c5610e7145ae32c8738a2d30ef43a347b190e21ec28b3c0e7004506ae0c781aaa2cb219443151638fca45864388786a2bf157c0c4865907721ce40ce915d90f21e2e416878aa2b721c4437515986da0c928abc35322ab0e641f05153873e096a8a8c3ad0aba1ce48a7c3d707b721bc43887e487b30f6c1ae83d8a29b06242aa83ab0335) (ReplayFast.packedGroup 6 0x47aa131c0e704c64a6a256c4950d5203ca253c4ad094d4ec6071815102594cfe028933ea75f0d3c1f04079849e183c03c53ad87760f8a986c04d262e09c498653ab8d1219f483b53a985620b8a9d3c2b9092102e611685a0816f02e400280b6a7234e4420a53a5a4ca10529d1c2710cc94e8625b840aa73f0c8437452e584e22692840c5950c8d01e603c822ea0ff41fc9729080a73b49dc9328480a737151439453998b72102a9cbc30f02894e561de83e4a4bf178c210404b8096497a4b3c4f109be259a093c1270ea54e4e30592c2a7234994241538f820a03ca5b4c6a1269d2d565aa8b69023e308a5aac12302422d529c6c123082d4e2e2588408a703120c2fa844b27014e2683884c320f54e1e1b5832ca70b16cc20353838a4a15ea9c0c5a3080d4dfe348860497772f6c0958bbaa6fb176c972537b935a0cfc4de5379856e03ca9bbc5250aed45461509150a6eb158c0d3526f896e45ea83fd26f21061bdc83f537388ca25f29b8c44701014dbe6bf8d810a61489603d845324494cf626f84f114a94cb62e48414a61f012c99e53058b9607ca96cc5c90d12105495fd265090d423e3448681211d4af696992e2a57316bc3025169a2d249da95ac5b9080d49be37d926ea11b1a24343908ca4df1c0c848525fa6d6175c1369168a4ab46f491e5253a37e4d3a91cc74307d148c62b181aaa43717648f7519d816a4af40f951698ffa1ea40f949d181561d4a438c5d513a12196021926e90bf174c92a485d808a4ae242cc1b1256921462e5925e909f169499648478b9e4b6241ac053261d20ce3059168905b010499e482b808a4b72412c0532609208e1f692be85a303a416848218376486a0a3c16d028d207e3879238903b1564918481b8b66494a0cec189033907460dd81d0839f06ec0e741d5837607523f8c3312339067e0c4819e833706240cd4199831206620fbc1bd03ed07be0de81ee882f0fb420b41f3837a07ca0f8c1bd03e1104e1f6841280eb1fc403a47d38fe21f4a3ecc82d0fb11d76416875c8fc720b441547bf8fc61efa3b6c7e30ed91fee41287fa8f2720943c94757909e1d5a018c84f00611ffe42787fe8f9321643e447c390ca1f0a3b8c8650ee11f6e43887da8f9721c43e5476f908e1dba402c85110091e464288790855f217c157477590be1dd23a8c85d0ea1162e41a858a8fbf20cc2c545179046145a3eec81f0a2d1f6e40d85168fb3208428b47c3903a145a1b4c7df06d11f063ed83688ee71f741b447718fb20da2157c7c1055d1dbe3e182ae80eb1dcc03a475d8ee201d23abc76f00e900c63ae8030801b1d5c00647518ea20032964c7210b6e4b229b6c59b0c914dae2eb805326d3119420a53678bc6106298bc04d262d4b8e02992e2a5fb10ac97e4209838a0822955c1c325551246388849083a716ac0e9527780a649da1f5c70f07d548d62af9234a6cb0ef48d940f3832203ca355c7110d5508be0e3822ea29b06c48a641e78386079a30bc7130c2d1cb6387872c8e571c3c39547298e1e1ca20d3c18f034d06960c781a48e631c3c39853638bce107a8ecc05f23b1467e2a5919ea6c30df41bb8324a6bf0a34338535d83f2050a9adc1310045098e05d802284bb09741b7826284af095c1c45359803a027a9abc5e308394d563058646a60316e4980518f8782463a9a9c231010d1ea63f187a8a6a30bbc0a2534f8bc21b9292fc1bd04de19fc92f534d803a0332966d2cd0be94d2e2f38418a5db20a4405c86510154a8e2de92ed0e42126495182bd01fd4cfe1f6933ea69317a418b91fca68f01748ed46a38d4649a4298534580be476a25ac0eb0a6112ae25a84aa83eb06f40fa52d9837a4c5c13c92d8a68716dc97653418076008a99fc4c1082d4b2e0de92caa67b172c96e533b80b2108299cc6a125f316f497c533785de1ba299ac5e90dc94cce01d80a6a6630fcc280483f8eda20fc2fa532f907e1db2996c6850be94cae93580628ed71dac15288250f794ca63d4858b0fc620d2973c05d25cd129e2538530883f017420f53278a8e12e2420c85f10811de642e877897f7011c0a780e317f51e7e3cf82a4a64b034c13282a4a64705e49855321803a034a5fdc303098e2fec97147b7837a1eda98fc4af0a05212633287a90fc6212296fc5b309624b7a3ebc8710fae0da297bc5dd25ed4c76309866ea5bb06f496e530f89824c3a98dc5af2633182c346864aa62f173c2348414a61f0fb42eb930f05e64b8a98ac2ef23f94c4e1cd8258a623176c8fe530fa5a6105a986c0b50ef61fda3dbc1f3054e1e7e3db879e8f0321743c05301806e4c02985c319028501b60de806ca6131664011530784ca0332982c3ed06064afc97192d3a5a61fea981c5af006e10e4980c45b080d116622c92ff88a614c297bc5b325ed4bf602392d6a5f71a34954483190be20c42c552f9896e0b7c368527d803a0292036c5d524f901ae035800100d94bde21c8604a5eb05d490452f38d1a176433752f18d1a47ba977c68d0cdd4b1e9638646a5db1a8439086caa5d708b41c452e9837a175418181f4a5cf177421d841ca5cb1a8437252df80764b7a971c1bd0bae07d2970c5d90ce94b7e21e8408a4db06f40ad82f324da01aa96ec26d03e54b6e13280d2a5b31fec96981f2a5af0fb42e984bf082d4b562588110a5a720943d352d18bc2)) (q (ReplayFast.packedGroup 6 0x4dc42054a778066045a533ca6708de29da9c8d3912849505e01b8404a71710dc9c55391a1c23cf4a0b91270d124e42a0bcefd085a172479e80412836505a9dccefd1e7a010433b941d28424454a0a9095041643ec9dc93919dfa0104a0a90950b9210b4a15844b08ca4e42a15cefd284e12c47d284650052498aa0bcefd00ce01ac0158173282e4252a14c5a927a9509e2e0803d08155096a109114a8470eec8aa54218012017ca0fc5e508415076004913122871a448a1541b8ec649349b454198f760a92a0ac5c9085a00ac9fac5a9107d4f162329262a27719c400445838b36163c3684009a276002489885831e3e4f149fa909521c24f1e2d485c50cfe4f1c9ea540f804e4ffe0208066a7eb44ec0049131281e505489393f5065620f49e285831e3e44ec00491310b8a3bf42fa85a30b4e00f489f93ff095e445421b8408a82b4fd43b1917922763bf4a0a90b1008a01cc87054158012505489853f5a78a3bf4a0c803f008a011c858806b222a4fd48f6c43723d950669e28efd0b063c7ca08c02700cd501601e8408a7bb4f7403453fd804e171433e883f907e019a9e2cefd001210cc8984583801244c477e84330b051dfe3bf81d48b0700248988583212a16a489d85c527fa4f14195883d28214ff69fe91151dfa010c0229003268e42c29e2d3c52747019c77e4583a78a3bf4a028f3d0082019ca028f3d2276002489885c50ec60cac422883d21c219fc2fa858308ce4e8a9f3d3e71df950169fe911500b2501400491311dfa4384a0d80452831506e89d800922623bf47d2905d02c201ac3b1917900e6506685885eb083a10dc89394158e06505aa02c03503864f149fe91152276002489885c51dfa501479e807700b2008c07390030086019c195883d282a19f42fa85a7283244faa0acefd006a4ff488a81c3280a3cf402c80770046039c8018043278a019c3b19179001250548985417841643eaa0ac059019a108413285eb282d501601a93c521c23bf4020913b001244c42e2867f04e2019c3b3832b0f7620f415285f50462169c95582e1227d4f160049131227619f49e29415278a4ff488a8efd005642540148fa52276119c79e807700b20334903826501ce400ca028efd00523e94015909527fa44542e0913b08ce3cf403b8059240e03a49e280cd250e0f1400491310cfa00942e28e4b1c9217d42d3913f096e0b8432881e70746092c1c454059dfa00040049131106e20f48bc832b260a01ac858815d0bd6449c21b841ca78b44ec004913127fa445477e802b212a19f40148fa5004a1714a0c913f0b4e4f142fa8467107a3cf4195807700b201ac82e920702aa50129e2c0092262009477e802b212a00a47d29419227e169c9fe91152276171433e85f51076201424184870896480421b93c5224d50662e084b705c2102c04d81e6a7fb00dc9fe5417a60a42c2a0ac697139d504e37e9126a82317d4a07c67f21c14ede25b93b6a7fb3bf4023913b001244c42e2867d08c64b349fe84150b46169c01487f7227e3e9440284b70906112c20553fd9dfa44ec00491310b8a4ff2966c5c50cfa118c9664009801244549ef913b00124454870940f276a42c2a07d13b001244542e78efd041a425401593fca81b00ec937540b841e43ea1e5c3cb1df90026004940980b24812a02c0e720054b2e10690948b0b16cc9f040738ba24b2a004d0e122763bf479e800921f616148bc8073041e42c29f1c8050ecd161600490fb016e3bf4020876300ce16140314657847a022a2c2cefd27be44549f28fa507974b7c2189126816f3bf401582112129002677e90e1227600240148fa525be449c0b980b70ec60afe218806a816f3bf48bc924d00e602dc85891150493017c90240099dfa44ec02094070ec6493405b8009222902de9ef931680e71744415400b858a5012004d0e12276391c1388efd28120104a0387650ec61d9c3dd940b0ef202dc05a800b001201cc124940d22f2195c96e93e3216109268ff82a5054e0e3c1e883cb0ac21cdc439887923a61dc43c58249057e066c0ea82f10b0a0abaa06cefd00824384a03913b04e2502c3b388050f76108c3408487054e159c1e491430c061d32a05c4672275502677e90e1227609c4020802700e2501c3b1877908ce02d2a03cefd00c605cc0b3912725be3e929f6c5d1004e4fb2a02c5ad03a9500e9f98068a803173c9ffc02727fb118c93153fb888a185a9fcc2b1064d4fde2ee82ec8eff1dfc07f53f5a24e4fce0b7905ca7e305b482e53ef8ba201149f6c27927d7019c9f4d26b03e54f9e0b0905ca7cb3bf40a7816920064b9c89353e380be47ea9f0c439080d4f6e2e78047004e118c9ed8414a7bf10a477e53dd82aa41729edc7f300c94f6634484270be94f5e1dd9156a59b4b3420a53d5805a08f492453d3a6fe450a9e8c2c303a94f3e02782f303e94f3615883c1064d4f2e1cf91a4a7930ef48ab53b7a76e449a9e3d1ff107217d29e2c56f20b94b6623292d8a787148c2bb53c188de258a9dfc4c1084a105a9bfc5d926fd4ef634485f4a777065c4b6479b87360f841bb825e8eff1dfc3cd53b98e06449a9dbc6fd227d4d463e68306a60f45e498392e3003a4d429dac5d700a609bc2319168a60f175c0299179260e07ca9d9c63f0d2d4e062e48427082a1fdc9268805106e4e02354c28d0bca) (q (ReplayFast.packedGroup 6 0x4452093c32b00d503f607e9369222903f69de909522623bf420680fd004a00a40138fa51e3e170409381b9044610240bd843e84474ef484a9131024e1dec0dcc4b1276d049e9de9095226202cc0048e4b1c9243ec37f913f05c212dc089821b00ae01dc2e081c3004603a4080810303ce509c128824b01360e2414780cc81fb3bf4898842d0b920fb49de9095016600249d187650ec61d9c8bc924d0f021eec20b827701fa046c99f912703724c148588057051a082c1a290e121f60bbc37f913f0b7e049c0be905d00720b841e881e704620a8a093c0b3024e06549d8812d1f4a038411141279126034c4fb806f024d0d1602b86a8844712cc8fb41b984ca4ef484a8efd226210b49d18763249a172407e933f224e45e420b82770ed21f543c080b3001241740dc90b100ae1aa410582ef21c243ec37f83d1227e0d1415e8223032a034c067828580ee037a111d3b1025a3e9407080390966045a0dcd1310b923bf421693a30ec6493420b80fd098a45e413b84150aae0cac41e87670f221d943ba83ed016602a472381bd25c60ebc17c812b02521d4411190e127e601d622180750eba145c1b4856d079e06e207ed05d016644c42e48efd085a4ef484a93a30ec6493420b900322f20a1485892e305de4c141329321032a01543b287750efa1d9c3c8832b107a09dc9f890e127e63c7c9a98efd22f24c1413390030b9210b492692e305de02cc02a90fb25ea3e941d781bd082a0fb40548e4701c21d44221875d0fa20c1c15680fca64301549908148a7e73bf4898842d0b924ef484a81b5036e0a7c14d85f5011e169c26f844b227e449c2579426a7e30cbc10d4285816601549de90951dfa44c421693a30ec645e42e4924d082e09dc3b487d50ece1e443b2877500121aa4146820b21c243ec142801d0276034a142d3bd212a44c437f913f0b7e0bbc059805520ba0f441a282bd050a3c7c9a9c077240d0a161e881b5032a034c008806f26a6079a13bd3bd212a3bf49f893f3200609dc105828484ef42c410d92e305de4bd413b53f39dfa056c09190fb25c6082c85853f18166015c02a90b12006048c97152cb8b5200ac3b2876323fe45e441081d5260a0e4c11092caa7cf00ac9339428a77b3bf49b49115008e44c4870868928294e762f1933aa6d302cc02c925f00114c76a018efca597172c022930503ea0ab41d7827f0f661dca937c5cb0b524ef279ec0b30012108c3fb93df22291fde02c93568ef70b6c08943cb806a037a142d3f121f509de9f38fa481674c7414290b11dfa3cf40208e4724de0f2c89392df226202cc84a802b26d209ce2d4802b0b9601043b2876323fe45e441081d5105a4c140fa82ad072609cc13b87d70f56091a059c28521624c7401d83cb224e4b7c89885cb09623bf479e80410b82509c9c5840908964454211936b08ca1fdc3fe9263273a1dec3b68003016601ac0d7905c87974c749f9913107964b2a9f9cefd086a4b2e9658efd27e601aa965c28521623bf479e876322f24b2c898882d21c14b2e3b1924d263a0a148588f3d001216cc1e5936b25964452937d31d00765014898940b24de44fca09940522624c7401d940b24de44fc2d382852162172c77e8f3d096210242e09095283a1e84a03541d9dfa009c8ff800b03aa43ec15e817b0225502e14290b11dfa501489885cb1e7a108ca07876322f2501e41590e0a80b3cf477e8027263a0a1485892df224e501488a85d708564f12a02c0090bb24f3e21c8418a63b0a148588efd1e7a01047d28029263a43ec0b3806313a2400c9e785d70b96445489893e580ba48129e7cf3d1dfa010414290b11f4a00a498e90fb02ce4f924e8c7630f0245e43b281bd279e0bcc071858903de27449d853e580c61d8c8bc92dd21c14e4616181cea63b3e9498e9131272243829dcc5c12809473618391cd09994e4614290b11dfa00a479e937180824c3c3d3832b26d310cc033531d9dfa00a414290b11e7a010498e93e5222a175c87092dd0f4e0cac2148066a63b3bf40148f3d0082018c14290b11dfa084484a80291e7a01043b1917921c24b7418e85d7227e44542d88009259710e49e949558f4e108c1958066850b4e44898828528150c762d682c700c60c6e3cb81d4850b4e4489893b91dfa3cf400485e525964254142900302b64c72142cefd27e24e448988efd21c24b2c84a802b1e7a0104a03876523fe002c89f8285277200242f2831b057a0b0c7d280e7063a3c7c12e823d01b22552965d391041a44c2142d39122624ee479e80090bca052c1429003041e43ec965931d9dfa16cc020802b06360b0ca0382c51f4a1d8c89f92df096e00ec92691270812108c21c911509821194209527da4fa045a142c14b272244c49dc8efd1e7a438400485e50082016c10790fb050a47ac1068265212a00ac03187650ece47fc3dd800b227e0c6c15e82c31f4a039c82e83d1054608f478f831d806612dc08b431b9dfa00ac02080630eca47fc005913f0b621d8c92681d50b02181477e804106350a169c8913102964ee479e80090bca0a149658efd008200ac03187650ec647fc92681d50b02168c302831b8872108c9b49114850b0c6c18e93b9001217947258e4926e20e24142931ca6e304cc1b782bd272244c410790fb00b607142d9820d212a0b14161913f1f4a00ec25b8a770046) (ReplayFast.packedGroup 6 0x1f44a28924728ba29dc26a8aff09161fa41d18b050a7a51f23f4c33f239a2b641d5833f15fe122c1c6946d15f251fc9ef9483160652143f48ab3053e0f4a8e6c2ad2399521611283c103f2084c10d829303b648f2a41caff09aa52063ad86dd0e1151fe29d84d5160a51f692b940494ef126415e89790fa2491ca2e81850306039c53b80dea8ef16e42045199a3321c6aa38c377250a04e40ff8322a8bb1f44a2887d1248e5174a3b9470a8f721848ad94798ac24172a3bc2ad06ae2b1a77ec53d0e123bf438d547186ae51c2a3ad1870e3951ce3598afca8e351741978979158e51b457c91cd076251bc581857d0e7a158436f8b050e6e14fc9d851cd8762135427c8aff15fa156c09586e109164732a37c47115f551b604d80dea8d70ec42ad812b0dc2067c18387cf0f114f7e2a293dea8d31b7c39b913f0e0d519e35a853f0e3551962a084f928ae15dc439852522ca1c6c38c853f0c322be404d845ca8c71504a2b8aff10ea1d6c36e8706a8bb1f44a2e9246a8c3124c079545f81820a42a2ec35115b1516e3b0885aa7bf1cf49ef54598e7a15f2a2bc5770a9a515657f94538dba1cdaa28cae903622c02a27c86123915136a24944583ae087410985df22f950e62af80af033d50b6433871a8fa30e6ca22942d28720f841dd837706ea19dc1f487450ac20ee456c86df0e6e21d43e7944b158e0cd415687d1060a17bc0f4821aa897075ca2494478e42096a3e8c39b288a0f841dd8ad90ac20ee436f873710ea1d6c3e783750fa21c2c38384d50d5a5124a238ac6a893075c1725447855a0c1c08d8182a88b0d643e85441873644c2a1cc7d11e7a5114a1687d128720d3c1aa8ad928822c12a22c73f160550e6a1c8b04a8871ae43845439a8720e6c1f083bb15b251062b0905d10e64594580853923922b1aa1ec663183d50e61cd83e107762b64582839b07c20dd42b0905d10e64594a1c943ca87f042c35682e6a87b2bf4085943b83ae0b8aa1cc39b07c20ddc359853d0e2e1864a1bc1d704b550d6581943386b248e2a18c6dd0dbe308aa16c7d11e7a1f441ac874316064d942b083b9285a507c39c542d8e8250b4582542fa6ee1172a16d42d01be25e2a16c87322ca0e6c1f08375285a2be404d8978a8571c7438c853d0d5a1ad4a15542d8a7e18748e487170d5a1acca15cafd158e509608582e6a843015c011541f8cb619645e64bff8d661ad45ff47d18fa227929efc63d101d46b635986df228641723e8c14b035e4f7c4bc9247235a1f44580540386761b7c82e86b309da450a3e8c74307ce44c41dd92390ac20ee45598ad9023e50743e8878b280550761978353158e1b7c8c254138c7e502e04d825ea35b46b404d8b03077215849f880db01521ce443c878b033e048457f5407960a501629e91c8a35b2be45808b0327e215841dc873910e621d443c91650f9e1e2ca0283e907c21d041dd8b0515b214fc30e811f06761b7c8d6871ca80b0ee419794050e822c1429f861d23921c74563835f27ae2b6408f86df060d50162b083b907ce44c41dd8ab315b2047ca01c19f27e702bc57d53f18cb22bea62ec0af18b94f7e1cd9246a7bb158c8bf513b8dc60ab489d53d3873a44c27e7c3c51f9d4ef61dc873722ba06729dbc6630e714ec643993a3a2ca47228fbd1f716314da6175837d04b54d4e29e86b30e354c7636f9148a3ef198c55f5167a36e1c6a8a1c709227f1d6c43a47d98fb221e289dc7e10e7544c61de83e6a24f138c8845115881e134226cc55d081e1b8c26c90fb89161322870c6e30e6d42c636f8123060d42562ae905d8766400e36f87369f9f030c9184fa58a8215e279ec35907d13c7e06182969dfb1d6c4334815902a21e2742c4490a61392e12c82290c8d391e25c889380764ad23b9c4b30ca11d761dc819f0e6e145e08d86d5064d110e0fc829085ff017420d427787760d3c1f242518476094402980511d09094611d8ebd009e3a2211dc043008a011c7e741b9808a10ac2eb80690fe6105a07ec96312ae02bc4a940b78082018a059c79700d5002600480b301fa09dc3fb9115016e175c858820f0a2d02de82e8f3d112602dc00480b304ee1fdc88a81b901fa02a477e8e4704a2400c87082230a2e083c85893dd03760fb43b2876323fe45e4926924925c6105420b823b04660bfc17c81290ee61d4c22187568a2f02cc44981cb01fa0024109914326bd09468708009016609dc3fb911504a21d8c8bc8517212a3e9402a905d1e7a224c05b81b901fa3bf47258e4904463c7c03b80d3034600cc2d992250eb9094679e80b704a1417682e8277001203f42ec85a30c09425600480fd2286002407e85d91dfa42540b4881b224d425600480b304ee1fdc88a80fd1e7a02dc0dc85d91dfa01a43b191790a2e19bc2c78604a0bb03f48a1800891274254004827701fa16d49e940b7801202cc13b87f7222a03f477e8025005600a401380b7212a3e9478f90fb0386083496f807727be42c4893883520061f5602a91668ebb12ac204427781fa10f48938423037209dc98e80fd087a449c2118efd016e43ec0b9806a84ef03f421c91150ec645e413b8517837202cc0048265051a42c41b4c5d703e509de07e8603227509460dc93a28447499c9ea41b9801203f42ec8efd007e011c210911481fb002477e80fd007e011402390b1283e)))) (q (q (ReplayFast.packedGroup 6 0xdbc1b581fb28bd52fe2df81e6a97b07ec10954b786a207fc1094c3b8a26127a14cc46f18750a5614c8377052952c61108246a89b020c06b4bd7832e13323e8c55b2899128e5eb8a1d150a1f4425154638cb24522194c1f90651510e1e081f926c34d8414953f38b6a079a53bc737227e5072251c18915d22a741d58a770a8a4fcc26a84f915fa2bfc2ad848b09462c0c39e8afb0dba1cdc43988750eb6507456383a1101e18ec57c84410a761f0aa0ec33f2885128e5748a9d075629dc15093f309f22bf457f848b0ab613542a2838f0dba52c439b887310ea21dc409875b109a133408d817d15f60cfc56383a115fe1b7454e82a115fa122c32c84a30c321cc435686830e09128e07a880b0d161bfc25153f3871e0eac57d856128b22c0c15088b510ea21ec409876107a60cfc563918103062bf408d8aff20ff1b74a484a7795d20eac2b093f315d22c1454e838f26a62bf427c92af14ee307c54e8b050c462be4200861915fe1b7439b887b0ec20e3c56392ab067e1ad4a0e83d328c60a6c11f85ef0d2e2acc334907e94ef4d4c57e84f90e321c7435686b514ed2f5e1ab8bd6a9630eac1e987e522b646ec57d4c6387b61cda5ebc351150a0cbc4bc80dd01522b1c56c82ad28d62bfa5e9c6b50d72318a50ec7d1150a28745e98bd6a9530ab4a35549d8a8a52daa1fc66322e21ceaa1ec149030550d629c91c897af2a741ac8bd7286a2c0ca50943d07322b1aa1ec359275e0f841ba8ac7160252f45828ad90aaa14e482e887322ca4d4c38d943f15f92f5ea1a83b9160252c4a0f8555072606245eb8bd504424ebc3f08c2697af507c1ac94a1275e0ee42aa8393031250f4a4e87e110e621d411087c70f9e1d6ca548bd6a87b30a45dc8539239221848ad943d22d952c62aa839d160a14e41dc93f3239109de1ce874104ed51561ce880ea8570e743a083e698c315841dc86e329612f4e50e8a850fa22f4c54e43e587320d541f24c1f89f246025e9cbd31e7929de53b8ac697a751545e98c1f0e8221cc8b28c610c3e0e5c1ac83e106ea50aa630d41f17ae0a74630541f86b249ea60fd41f069e158445a905d183d507ea2a927b283e45b2a47d48f10cd51561c5839d07322c1430f8ac70d6a0ee42b0871927e721848ad9454a2db0ee48b64c618ac20ee4110865b0e7221dc3d9827f015e31825e9cbd306b20e7433b874507d1317623b8afa97a72a741ac927b27e62f4c1da829d0442158432d873910ee1ecc62e827ea7e7155493d8ab3076a0a74110865b0e7221dc3d993f304fd45be1da916ea97b0e5c58254bb877a4552a5bc741101d52b629f871c8fc31b7c15687e10e6d479e18a805b23cd287650e8a850fa227941dc94ad153a52dc582839d0e8244c457d941f156646ec110829d015e45c2a5bc561072e187ca5b887310ea4594409871d0a122bfc09084e50dba1332a5cd15b296f22d457d54b587320f9250eca1d160552ce07c8fae943b2a14a569239065e1d0c2be84d50ac20ee450e839d07322b1ca0ecaff160a1ad436e8a538e1244fc39b4a1d950a15841dc913107ce0eec56c8a1d16aa2bec55986df0cc65074946873a943b15841dc8a5314aa287436f80af0cc652c6095873b295f45740cf51f3815247caa56c9e5035e2c023e0c7cf0f811ed63c587b4a95707e414954a9855a0ecc35a83350dbe0b243838305039617bc0f48214a94f03d426a8184a94b0ab419a82c8a947178433654a18e7e0fa2a4fc35507d152762a99002a937088414e8246a45f14fc917549986a2084aa4bc363059552560fc821aa9270d5c0c254918916136c266548f901a1282a46c205253d522e1d683d28c5b18e431685a0a9130eb4a29c55928a5521e36e9485875a1cda3e8c7d115094ebe1dd93aea903214c3855473902a1332a37c34d07c151960eb82b305c551768ad87e98aa641723e8c7d10fd22ba2437c48b09b61b74250886f0e6d515e2ad915b289b0ee4a2953df87464f7aa22c05d030545ae2a18576a17f025ca3248b58abe0ee48b547e9a8ba1f44923945112f21fa485f88b5158e1ad458283a30a8a4f7ca3e8b0328de2be245ad451217e0e7c45a93df230251cc5824a778a6614f457e810b278612e245ac97928a242fc58188b514ee42ec8c08afd09b62bfa85fc6ad0756062427c8aff15fa156c24586b3160a467c57c853b0dba1cdc43987c308822bea3f4c7d128a2491c1d5945d0fd22b1c1cf945709aa13e457f8afd091642fc1e783d1289a5114581544da7be2c1429e871b2902219a85fc39f217e4f7c582918d0a7a1c6c433886d101a1d8425083d301ea0ce456c82b1287542fe1cf90bf06722b64158944ca907177c302547f8cb61ce245ac8b5053e2acc0eb8225030a060c1099197020e040402d94658122008aa22c1d7053e08741098ab30bbe089430285af04b542fea2290bea8af0eac3e8924728a225e43f48ac729062bec1cf946527be4634a2b54658afa2c0c3a3854528fd515e1cf93df160a519457e853d0e3621848ad94570e72417428f85210cc62b648c78ab2a907157c57d547183ae084a53bc8b506722b6415881850306041c080813928e2008c04891968fd31f44a2892470fd22bf427c89790a822bec1d58a7707464f7c581947fa8fa11c457c547d81361914a1751cd8a4a117253bcb0515fa0e34a3247e992f2) (q (ReplayFast.packedGroup 6 0xdfc39086cd05c6378433b868f1a5646440358d158322063c0a5815d02d2345418c813ea323171429785290a4214ac3b2832b0efa20f42fa85a91996346c013940102d24a8c9b780e30bce485469b4d2b99c6363c695942902d202ca6f0c5b90322064c324864d0b3a46426e0cdc10bca17846dc4dc19caa17a46d84dbd808a019a68fc047082d23ce17081168ddb16dc35093431cb236f42e3c60b24e111362268dcb0b8e1bb43818dc08ddb4c6468f85c7089a372c15f95052592052c0c78c9b086a01ac3b291ff0b721bb41fd88f29a3f171c2268dcb0322063c68f813f0632541268fcd3f089a372c2e38de10322064c01186f71bba22440a98d1f26721bf46eb4de19a7e171c2268dcb057e536c6cf8de1086a326a6f0c5cb25920e0c1b886f71bba54242fa86770dfa375c6f085b70d421c849a186cd05ba0964200864caa1320f41958c9b02ba01aaa82c6f71bb9536ea6d91db1b8553ce18b86e6a9b734fc2608c9b02ba27b22e3c44d1b96536c2e354dd8322063c0a045c7889a372c98c92c929e600946e382bf193654142e38066a59316a401e8d788b8f1d948ff85c71bba4b24376c025007a00ec6bc8d1f03aa0af416386ed1bad4b268ff8025007a35e4a6e81d48b8f0cac41e85c70bea19dc3788dd71bc212bc390838306e24b24328950783c20962a82c191031e01140218d9f1a7e052419083151bba1be46e054f38b720afa94ec19103264a72a6ec4b1095e347c1638dd6a9b710cc64d5319889a064c0c880231713070c0e28216889b06440c98b89089a008a984c04702e601a2226c44d1b8e2e2415f85af038635e41b8837f25be10f468f8409095e375c17582c71155113666881c31af200b40e28b8926120afc226842329ba370c64d804726324f6e3b18066889b16bc2265319838a367c2eb8191031e45e4926933f1a7e052417792e2a61306440c99308a6230a4c0694bfb8b2a193a5c4c2bf0b5e33441c18371007a00ec12c8b89087a2fec226c44d0c0947ee2d7868d0c092fee68f8c9b0bbe17742ed8d9f1b8637745fd8d3f03220de41bf818f028205240bc8324971300ec68f8c9b1b8e05a45c48c9b0b5e108c1fb84391b864f6c98c8dd29713326c6e38431141f063c479c4a31ab111363498de0857f23cc15f8dcf19a2283c01e8d790486326c01281d30f321e743bb832b1712372c2268433011600140334b89807a00ec21e8cd11b9e35e41218d1f06e20e0c12f852f0a420dfc22e921d089a12bc6eb82eb058e2e22507cc9b1b8e47ec211842b086a283a8fdcc9b0076347c6e38169007a35e405981d2941f372c8fd8dc287fb128c6b242bfa9e60dc41c1825f11e6337c012803d0076536c6c58cad1a520ff450782bf1c364b746a493111c5654140358063085a011470091ed1b5954160c8818f02960502988c02525ba35249738e01008e018c0b08d64a5bb010c0a78062857f05a415f4a0f99be1d943b1876723fe45e492687bb249250a49c885810b4616b47158deb1c864c4470d8a0f1c024bdc10786771b5a0a9402292dd04ca537c68353118a5e1484257845d0805283e215816925fa283c724835126210ff6656803d1b1600ec694802507fa0feca8287650ec647fc9269249039e50a42d682bd1c56390c21c843d1c02386c97e86d10d423922a82c42300d6019c0b480471c3610dc700550180e2022aa79c3710706097ca798c83048214bc290845d29f31134a7c54f3a9e65404a82925f19a95416a8088f30852009402380670eca47fca708ccb0b56536c9248ccaaa07011c34285a5085a172441f5501889a14bc290845d04820dc41c1825f29f153fe21184330fee37f2a7cc0df132d37ee21484311bf553de0c9818f051a034aa79d4f304ca23cca7b8cb129f2320aa7ed1ff0f7153e633d8241054a1ee48ff81d3007a324aa7bc38306f253cc149829704ca23cc01294e129b653dc2d592490f321eec34382a4a9ef009429785290a4214aca6d8d8f0cf653dc15287bd065600ec68d94fd00d6018c211804729f153f60c8818f0296059c0a78d7d1a6e0c5409f54fb8aaa5312a7cc2ed26dd53de2e185eb0bbe35fc6c380470b4a10b441f54f5a65e019aa79d4e129b6064c0c780d306e20e0c12f80d512dd53c60228072a9df09c415254ed81a6342aa6dd4ed29b6337aa76c23d0482362aa75d4eb04e209b46d854eb8a5e14a4290852b19ee09bc68554df8326063c06948f386e20e0c12f852f0a42537c6e78cd129c211746bc8243089a23caa70c1910326481aa6fd4df0322064ca70823f048253a69038ccaa9cf064c0c780d304ca4faaa72d26b00cd53861b8838304be5382a71c3ab07a923ce0c8819311e6008aa70c1910326229401154df8322064c66f80230386362c11e83710706097c45254dd8872085aa6dc23f1995207e2a483a1103d18de0fc8351043518ae31586370b4153660d98950a9af080410b54bf85c252faa6ac22b052d18a631a86290b41534e35f86c50b4153462a987e9243e15c2a67c5970b1a1b42a66c3c3026e0692a65c3b70cc645caa64c3c3027a0692a63c1f9253e086c1be8691052553160ce87878f0e15c2a61c3bf0e99491e0fc8294943b16342ca864f0d2d128e50e84a3248d53063068448a95f122c26e84a0a8a30ee4a5744a3943a2a142519450a9630e3c14d94b0a8bf) (ReplayFast.packedGroup 6 0x32c465a860b0bc24b0a8f7c4271941476e6468c9719420de41bf8cbb065a131c1818bbc8547321c02b8c97007e016465085d703e61e8c3dd8d9b195a1e848ff9429192616ec02a8c8d001e0a8c11881e706ae0b6c6458c91029a2542151cc8700ae325c01f80591942175c0f987a30f76063c1518c9112de075c4b6832f035a25441a8897312ea0ab4a3589809b37090434282a491070014441805b191a02a40c780d527763242441c0a919360e0c1bc8c97052209b406a8970906b10ac41a47bd82ba13040dc47b98b26008a3b5c52f0a5214842958cd5047a4dba24dcd0304da36a223dc60b25e511362328cf281670e0c1bc91ee810f175c93140058936220c6cd847b08e211b4226844b0166476c95182bf0a5e0e0c0c883710a5214842958193240e096498d93250ed64dbc702823d25b61ee43de87750656019c00280868ed714bc29485210a56064c0c7804708c611946c78d0b047a034c03382650ed54c96a6d8cd49b3706440c99207199511ee44191db08f63354214844d057e02cc95192630b86173c9788ce288f7220c013844d0936112c05991db25460afc1c1819106e2064c90382592636366c58c868108f6363c702804724c616041114d9b88964c6c0c98191240e16bc29785290a4214ac6cd936f1c0a08f496d93250f72180c6fd91ff08064f5425795049b371a4c0c98191240e10a4992823d1b354c963018b9e9107126c225844d0166476c95182bf070606441b8819319063284903825919264c6c11e8cb10d02118ca0a8ba4893706440c988830936481c6494b8f8bb24bc224dc3710706072c12c88831906113411e82bf0166476c95185af0322126c6458b8f0d1a176498d94f7007618141f98111022e4c461ab8212971f32840c881931962118c47a934089370dc41c181cb04b2320c226823d23b6328405992a3057e0de40c9818f01ea126c658868108c626645c7931101b1126e1b8838303960964641844d047a0afc05991db254616bc0c881930c161a342ec931b0c9218141f9843d07ee329401188f7093632fc3908cb4a47b16bc91e4883857e113405991db254616bc29781910a52148429581931106108c2148cd5240e4dbc11e932525b6381491ec68d24794b6e0c9818f0d0253bc15292db19fd4c9601394bf0f71220e22680b323b64a8c441932519a9536e2318ce2a64b06440c994e9008e0afc2d7844d07060dc40e5802b04b2019c3b18767249a2014a6e8ce30d1a4c6ca7b8ccf26d6175ca738cc291074c94a6d83710706072c12c8a9f06e20e0c0e582590322064ca80802301be220aa82c5ad1c1154061b88383039609641fb8a9ca9b7113405991db25460afc297838306e214a4290852b29c209649b78047004e16bca0080671b1e1d8c346931b249a53dca6d54ed8a5e0e0c29483790a4214ac0c9818f052653b2a6ec68108c6120aa6dc0472a014c96a6d8763249a113411e8231004e0afc05991db254616bc99294dd280253846c7868d263653dca80cd7526d6175ca738cf2a9ef17640c88193038a008c1fb8604a9bb08f40c88193240e35fa992c44d0166476c99292a2a9b7113411e80b323b64a8ca089325808e01146d1820d1afd4a8e0c8819319b64a8c11e9324a547336c6548dfd0322064c9519325a40e361a951d2a3008e10a40138193031e500403382231c5e1d942c087752a02340ca7380d3051a36a2951c0470852009c0c88193031e481c6c3823d00ce088c3b385810f76498c2328471264a340a8edd1db254552fe3ba808e971f322c1b8837f041e327c17182c3171e50563498cbea78f01149958072a547481495153198d1a4bda951c1910326481c10b5261832200e416d817b021d48ee6678db11b46378467b51ef8526537a8f0d1e10c9146462e79262811748ec0454ccb8056009c6654e4f807252fa6fbc04724c24bf2059cdf70166108c727842726ae3282727c433016537de0c88193240e02cc2268193031e10cc6418cb1192619fc11e94290f321eeca7782a5190e099406f80c899df034c06a46a9a2f220b2059c44d19de02cc3448df729c2332c2d4802b1c9e0cac41e91ef0be902ce0c98191240e113467780b30d124642059c44d19de4c6435480b31b0610dc9515319804e064c0c785c9008e498c9f3940108ca363c67994e701a60a346ba46a98bde14bc29485210a564dbc9f393c7008a01040218e051b4633fc6a186a925930c5410e52a3831e128c6a951ef8b8610828c8c23d28524f9c3cc879d0082010c3dd832b054a01ac132814b29ba537c6784e4f80d6019c0a5804329ba331a6fbc1910326481c6658cd51bdb011ca0a485180a621426f0c0711a5711a49864d158d1e17848f74cef9906113415f838303220dc40c9920704b2324c11e93c71962182c677868f197d33be2dc81910326192c3448ba111fa0fdc01140b3889a0afc1c1819106e2064c0598c830b72481c12c8c93278e32c430586fd196a32fc390868f0c911bb62f191ee8167113415f838303220dc40c987030dfa1bdc90382590dda02cc6738ded1b264f9c9e380450082393c6da8d0d062e1aa2376cceb1b2e4f9c9e38045008239546dc94f71a1d02ce0c98191240e02cc9a18cef1b364f9c9e380450dd902ce0c98191240e12dc6958df719de366c68a80b3285134ae25b86a10326064490385b906e2))) (q (ReplayFast.packedGroup 6 0x10c40588e170ec6498496e8d248d53016402e805f007e1aa466d8d451a0636a424d8cac8d53017c02e8059031e37aca758989134a269c3548cf719e234246618121004e4f1a354cdcf08ce1d8c3548db09bd7006c151860b0b76178c2d0805900ba017c01f86891bd633dc6788cc30b96009c0338763065645e441e92c10bea343c686c5a70d4234326f5c05d00be14a4290818f1b9e1d8c8bc930f1a763554251819702aa10dc4a9857706b24b6a6e7c06b281e33226d6c379000a01641c1805f0522017400d82a31b3e33e46e58cd11a7e172c013843327de503c6e987630656182c2f19179107a4b046ee92c31bae169c2fa86770cd9362e91d8d9e9acb15dc3a24d49a4822542694c03b16f5341e0d78b16999333240aa8cc699bf179495447b98322064c3dc48f3896e23ca3bfc5ad058e1dfa656c027281e01c4058876290cb1754432482d84da056c17980b703df49ac0f740a387060dc40c980a1014600d412d42bf895e1b42151c82d057e0a8c66f838306e2096c06e83fc977306440c981c500be008a4e8d267249120b66e782bf1b1606440c98cad1aca00ac416805913a2008c0e28dad1772108c8ce87f71a9247bc71f4bb9808a0afc6c5802b031e128c0338439065638ac41e926e93a30a8c01b8cde905b0a8c66f8191032638044168dad038a015c01b8022905b0afc6568429031e35942518d8b0056014c0338763065645e4926883d26e649bc71543fd832600dc04f42bf8322064c90382bf1a9234a46e742bf905a0afc08d83fd1772341a1fecdcf195a0afc6d6882d1c0227440c788251c92386c6f583fc9c3701ac0aa8d649bd70afc6d6882d1c0227449da8e3f0bc2175c01f8763065645e4926883d03ea4dcc1778e2b23fa1a242fa85a71c8534a64168e0113a20afc6d680550096341a5dcc0a900c120b602e8059195a00fc6838d4913a20afc6d682a319be00d45dc8e2b0b9649b46f58dcf04da20b434487a30f4e1eec19582a500ce08c401492ab05b634a25dccd491a0e36b41c1837906fe10e41088dcf052237ac191826d05e62ee24e8c2bf1b5a538401f8cad085210cc218919d1c0238ac70d8d4900b24b7c6838d290052084496e89d11bd50afe65682bf0322064c2148e0100be481a15fd4e1007e015c02f805b1a0e32b47008d4908ca0afa2c4c15b00d50afe105820d1bd638ac0ad85c925050a8e04185891a0e4daca0a92cb195a16246838083277638ac15f804503d2016402a821105454eee6568027008a019c3b1924d22f21d943be81e925961624683852f0a42020c22e819106e2064c0c785ef0b9607d49039201284e016402a84991c0210fc6a482a3082e498425784fb0256048c0948d291c861cc450386b501fd4b2e65680270b12061c6c593bb1c5610cc2d494bf1b5a01149fe806727ce4b2aa5fc5891a0e020c02b82bea77716246838083277650566d6805700094eee9dd936b995a020c9b553bb995a011401385891a0e063c033876322f249341fe9373831e10e421e8e011c36175c97193bf03e60bbc6a482652641162665680a90106162400280d900be4dcc7004589810616249b5c52f0a42117421484331c0238ac2d993e1001e0afa2c4c071008236b42c48d49004e503c3b180b104da373a2c4cdad00824674a078763249a4dac70093bb22f207d41778588a777172c2ea8e2b1c9210e49b1519d885210cc2188e011c564b9c70d45898ec649340c8818f26d6380402e8148824b09e42e88467233902c60de877922f207cc0f780b10b1204943a853418ac2067299bc05929bd4c9621494fea637003c06952f38b4a17d2977c05701a54b6e0c78b99973225da96cc4631b854b568b183d4a547063c06f80cea3df05549e351db9b9610b46e14d9b993e32d623384651c091fae3d787ea993f14bc29485210a56342c2318cfe9907109c96c4b9992da06c44c14b7b83224b524cac56128f2457491b4883a852213ea7e82a490374cbc427479588525002151cdad1a9238046f585d7085249b20e9c005007e326c6418883190e015c151881b195a090465a8d9b000a220c6438057192e015464682a303a6084464f82f31906326c40d8cad04820dc41c1825f06fe0de4191899501822dec5cc829f07c22e4a0e9c0051936220c64380570546206c01f8cad1906090465a80591942325c2eb8c9303a61e548bc81f304ca19c46cdc691197d32d664b8c9b1962274e33d879e9037326c40d89d30d0232c24e9c2a3103619dc90d481b854600144418c8700b2328402b8c9700aa32346418c9b06f20dfc4e9823d1926084464f832305e632d4346881b194a130461a4cb5992e326c1c1837919620a4c13794151781274e15180051106321c02a8c8d00ae325c02c8ca1193600fc3cf8cb10bb21a34305881b194a13044e980c125dd206e151923d0846206a3cfc26f0f3e01ca40dc2a3000a220c6438055191a015c64b80591942326c41293b5197632c42ed868d10350a8e0028883190e01646508057192e175c02a8c8d1906326c00d8ca9054609bc6588427104a32ec2f08d9b0c164b0c65a85a727b220dc8bc933725c5366e64d8c830a5e0e0c1b8852104be32b422e824129f10a8e6438057192e326c65480591942175c02a803f003607cc3d191790f7620dc6cd8cad04360a8c06091db23de175c9ec93b50b4e) (q (ReplayFast.packedGroup 6 0xa446cf804500c21774151849b19a24fb4675449b99b6017469f815d06f2333c5dc838300b20a446cf804500c21774151844d00d21d8c8bc849b19d74bec6e94cdb80c20a8c9818004999f003c01b800499931d943b191ff249a10542c085cf2492363a663c4632321330e0d889d8996b4bc41514cad8bae45a2415c26525f501b64b980f912a10186151806100da108c980406d80c201b44158dca96f7070c01a802290570a8c0c881930b7200dc22d93010816029411882551b0e00ac4158da9038a2ee40118dfd007e015c02d80671a0635143b2876323fe49349249317104616b47178e371b8232b2415c02b008a019c3b2876323fe45e492485810b5a20ac0f98e331a0609942579337087d01b6030803700c20a8c22d806d177201841518193108f029412a821680db0184151806d108e2dec012802b0052116c0c980a504aa346c2dc9301081612c421f4b7b806e2dec3b2806700d6011c0228041008633fc6d18d43068a357418a816d1bc92dee8ff82a30a5e14a4290852b032616e422d93010816029421f84af04620954410936f1b26011c2e485a700ce4cbc9ec49c18d1237b2423c2a30326370c023844d00ce1d948ff884708b626d601b80a4908f0a8c1188255104235e2226c193089909ce410924f082901b6030806d038a09cc4da88471c0a171433f82a30322064c01b802310e200fc9fa48478546064c02385c924c6019c3b291ff08c600dc423845b104208c405249b5838a0a8c0c88193004a000c015884710e234aca10846890e314bc29485210a56064c4c6936e908f064c4da446983262634679427380da018415181931b86374c2e4827308d2113601289c084e7370c0e28057089a06440c98025004501b603082a3032601b402285cb04e6370c6e9884719f221c496c9263138300ac4c68d7890e30114007802529cd09ce036804500c2020c0c388711382003c012803500ce363c13994ec938321c470282a303261a246f689b59b1e263612a876a90e3011415181930cfe01cc3cf87a704620cac03380250ed7116c052406d80c20a8c6cf8da31b62011c33f8ded1aea16ec12a80350436079c16e8db50b4e4b32030c06100da02c2226d2d924c502c6002838306f2015c14992a280db01b4151860b000a018402a805701624c94438844d1bfa36a46a28825294638da226c0b100c24c940028055007e003c22687a706561fec033806b004e00a40a58cd5198e33145bd85c9267e3362226c0b100c201b499288710546182c002805500ae4aa4a51844d1b46350c9608e0c889b0014030805500ae00fc226876b004e019c3b1924d0d1234fc4118ddc90e3001402a8057007e0994060898d1bfa368c4389304931b001401f898d19b636a401385d727d52636002803f10e24c146cf8689130921c6002803f0f4e0cac033806b004e3322036c2a30c160014030805500ae02c401f868f10e232d4709806d04ca03042148005007e02c4030805700aa19dc7098591131a336c667844d0b924c14350917919ce20dc2d385f4931b00140308057007e009c033876322f2085c002806100ae02a400782a3031e330c251898d2402270410d855f0c7e0ee40f3819d06921e2c4da887928f1330e002806100aa015c058803f001e0a8c21f821b24c2330ca13863f03ce0d5c6a48d70998713ec6a48d61260a355265ac00500c2015c00d82a30b4216ec10b48718cee17843b58dfd19aa368c6a18e0d004e10cca7292c08ed71134013876b085236a46a288251c6d1dae2e1842d1bda019c3b1832b249a20f42fa85a70ed634ec4388d4e8ed7170c411933f1b2e36e47128e5d24da12bc6f982dd299d113666d8cc7199e33ac216882480db4a8c030c0b1000a00fc0308dfd1b8633fc66a80710866503c3b191790ef24c3c6d1806d016a09c42268e0480db33fc6e18cd50866503c3b19179261e368c036844d800a0a8c2f281fb25521a3c709406d996a33fa030c44d0162001401f876b085a1724030805b00da009c03392630ec60cac926883d08ca327c01f805b19e2208c6878cf90b920a8c2dd860b24e234349ec406d8b9210b4661941b1b9d01862168061004e3344661804b199d01861bc838305220014030842d007e0a8c29785290a4214ac0c780670ec645e46928cf919ee01cc9718d0b05de050c0368d0f0bc2269c689406d80ce1d8c8bc8df700da34040bc8cfc9a4b10b42e493c48ed7001401f8dcb19b6340c013842900ce1d8c8bc876b1a8a016c6d48d098bae20aa3b5c2a31b96340c66d80050852378471780b1023601842f2876b04ca38ec4d3c60b0d1e19b23b5c429007e009c03387630ef201c423280b4889b02c4002803f07060de466589a700ce1d948ff876b089a07ec148476b9bfa370c3b588211afd11360028217040600fc66580b1134e019c3b1924d1a121724931844d0d5237b423493e70cfe338a226c2a30c1619bc33b8ded0899342600282170406016c01f8ccb054602c44d380670ec6493400d8dcb1b0e336c6818d450446378441185ad1c5e38dc656d3931c65269e21484331bf91aa667993171b1d11a68ed8dc319f2372c6e985c508d2498a058c00500be02c410b449b8ba201cc0f9827919f102c6002805f04360de402c83830522017401f80d91b5a1aa405884331a0502c62198cdb1a8a36a424d802700e2) (ReplayFast.packedGroup 6 0x4e4266cc051277d3356076939699a713bc99e4757831a1d5a3b7c1c10edd0abe0e082ae994b15846524c978766325a1b4c05306d133460ba91e6999f00ec9c54ccb80ba47b2411c051104533261df9230998b0e448c444518b761142139c5bd04e532fe1ce949c997700f49554cb58ac613e42bc4cb1a4024c0412c4cad8ac22184436916122b61d840ce916d04e24832652c3b90e6d327e1d0810b0d8e0b9a64dc1f9253d325e2ac90e098c715641d686dd18c60f6217bc56122c2456c0cd82f70e6d324e2a98570991b07f433491c487b30d0c1ec4c8ba452066a17dd15b0e721cd428882fb0fad321e1bb8bbb86d6096a5dcc55b0242066a507c29f10c5269e39f91d69347158c3a1857a931b15c490f873690e3135c8c944438782110a423c5090a0e0eb436e94730e6d1e8e09b83c306451dae0d584a28ed30df41b694368ea70a4c14b807728411aa61c893528a5f0ddc1b5863f04bd126e02b929088d319141f5445783ae0872228c03504aa079a1b1c45108ae14c2185c5b70b8d0c2618583630611118610481a8889b00cc93e42a5808a4c12139c03b274109ae2db92c6844706bc4c141d3858e0752092c055029101d602a80d280c30a8c03081d304d601d49818ca080eb09ac0308125190e01d46528c9b03a60a8c0c88193031e1194212804b192e071401b93010046016c64684c116da180c0ff81fb04462eea135c06100ea074c151826b087e4c02135c0611952326c3448125190e074c151819304d62ee464b826d261e1e8c22d87bb014a08c4152426b806e074a111c26504e209b46588cdf192d0496030812500b2328403a8ca500aa323402b8c970bae00fc64d82a3084a4ed49df882519621ff465d87a90bc20da413289a7197d049603a8061194a074c2948521192215dc2b78124830f0d6410941258322064c01b88c9004502ce04d864680eb01d421b80b280eb0184151812500e904a60298cac824b049403082a30326074c094803708b6211a094cca9194217240e28423054606440c985b9006e116c011840b014a00fc02b84b1046209546438c8b192611940178272824b10f4059c061054601d698081d280c30a8c1c1819106e20de41bf819300c2333c0928075084602cc6fd8223038a177c1358129089a1a4c98092df0046015c14b80d9030e0834107827105c60f8c67e8c9f26f51136151807500c2088c2ef8423257109ae21191fa84470a8c0308075084648f403a80b31bf609ac092812904de0a8c03a80b302520e0c1bc829308460494030930125be001401f818701b2015422687a70656088c013802919891136039826b8852368a111c4291a464b746a14187831e033c6cd89a4825310a470240b380ea108c03080b18bba106203ac075024a333c03080b1016604a41068d7f0056126c7028681038a0a8c0c8819308b6008c052803f00ae08c40338cff0ece09c4a0c412980ea02cc0588ccf054604a40e58870825302cc03a8da3008a049415180611afe00ac033876322f204a2059c0b100c24c0c15140b1999e0a8c03085af01624f840928075000a00fc151806119aa009c033876322f202cc02b8da3025301cc5c78e0481670e0c1bc8cff01b2088c7028d9b052e4b92058c44b000a049466782a300c20e0c1bc80b301622ee402c829101b2268c98c94ea8163001401f8075024a01841518cd5247a009c03387630ece45e440280b08167112c002803f00ea049403082a30872335401380670ec61d9c8bc8805171e02c601f8e050d0201cc2418da300ae366a03acccf00c2064403a8027005202c46658cc525be084466c8cd30252045c17080b2825301840588075004e00a466292df19b2332c1088cd3096e02ce3808ce681630a8c0308ccf00ea00a40158003024a16bc0588d1b260210f422d8d830816126425b8d93016611a40258465261a35d46c785df25e102ce0238191031e354c0b7856f00d61d8c3b4924d10324b5c27a8d970e0213046be8d3700aa0c640a440b18546333c0c9898c80eb126c058840d024a333c0308075041a02cc6cd804700ce0a8c0c98cc904621daa059c0470326063c02b929d01a6019c3b1924d0252498c2e780b28253011c0338763249a4a7423180b38322063c0598e551046352c0fc81488167177c37240758106011c1f68187141e14bc05480b300aa019c93187650ec61d9c8bc924d0f22113420b846308c236c46a581bd06d24b8c0aa84c504d6099c17c8129025601d43a9452f941e14ba24dc0610bb232d2058c2a300c22e3c05842238bb2182c346838306f249142ec868d0c16490c00240b1808e019c3b1924d22f2049403080b1093614bc2c085cf19c6088c10686a88a5f14bc29485210a56498c23184651a15283e2e785d71b61126e2068d8b29d60da2226cd6700e63552092c49b00c210f415181251b8610a40308dc7089a3344a008b8f1ba511361518ccf024a370c214804700c216bc0c9844d08b6029411882551af2019c6fb87650ec637748ff924d0bb649242c085ad277e498c6eb8d3f25b21a846e992150c1649c4109449b824a370c2148a0e824b126c2118cdb00b233e46678bb91b3e011403082a3247a374c9818cd100e2049224dccdb00b233e46678bb91b3e011403082a30936371c21d923d1ba64fb4668844d27dd126e66d805919f20de46678bb90706))))) (q (q (q (ReplayFast.packedGroup 6 0xee42b08c9b1c360c92122d1d30ee20b041224469874611a2a95d49d068628d2a94c4fb0309549e1d18388aa4b16f4368523b8bfe48eaa91c2590c1616ec3235521803e006c064551f8dc2136c38440cd803a0064066551d86660c1a97fc54725fd31ee35c8c7aaa371a94366547faa3651fc5fc551b867e0cd460c551985720c92a8bc1f9078247eaa8ac2ad0591544e0fc9511878247128d3c3ad234d543e24a86aaaa1b0ecc98686e302464a3aa85c71105760e22a84c5990b3a19aaa82d16122b63812a80c6530e6553fe1c694dca8df0eeca37530d8ab24c3213ac2ad04e953f607c8b1ea9f3076410e46af8d5e20c2a7bc1c3038a08522c7c58f0ce953be0ec809d04b953b632c8bdca35f0efc8d754eb82464782a74c2b7064d539e1df94e587360f9a13ac6df04e9537e271870aa9bb0eb4a2454db8c761ca2a5fc7e5295b456ca2954a38c061a72a4ec33f06822932a4ac3bd28dd0f8e1dd834d07c552362ee85a0a83b136ca0e547f86722fc2a3ec6a1299e1b9aa34c3bf134d08661008218a6c30f040fc834d28d21e2c43c8ca522da1b543299360a8d30d341dc85612682066c054811b2897110c1be8c9aa8930cfc1ea543f856e326aa1bc34d07d150861d7865b0ab244ea42bc8670682215aa0dc0a9088547861d986e3251e325a2dbc5b723c150661028290a82b0adc1c4540f8ca62072a00c13328c14ff68b0915b0a2e0df470253f5a36e514a9f6c7c705914fae1d383d49c0b0ee470253e1855a21cc43a87c70f9e1d6c165830702a61c22695c3b11a554f669d89478a77f16c436653bd803e005405053bba5ae1d329dbc3bd134d4e861d691baa72f0e3c12253938c0608729c8d09527171b7c8a147a386ae1e8a9bdc00f02214dce37491009c6f077471b536f8ac20ee40cd536b87421b1c9adc5490e614d061dc93409b8f371c579533d873249ea99bc50909994cc611c8718a64b194c054829490b7166c2ca86ea8fa71f4c42d5319838e0714149531783fa0a52986c6e30e754bae38992eaa6130a0c94f53058b2a192209ec13d0276008a3d1c2b10f450bf61d98561194a0bf40cd4d878e22361a721c0331c854c0e36f8ae2a5f72b8c4ca8a8e98eb13b463a51c18d42470436552f3902a1322978c38f07ad4b9608d81e906454b762ac86e3192e1374245812328e5145e2b083b922c2456c28b4d438562350a930c55b09ba498296dc55d287d4b661cb9352a5af152c31d8730a5ab21e43c58bb885f70edc3d882fa9c7f041c71f52cd8c06086a965c055027d1f2e439917684eb0ebc8ad87cb04ea1f5a963c5df23d54b0601b92a6a573196c1db917119d54aae1db827f8cb609fa951c6e10916136c09584cc8eab1d54034529d877e455294bc74d103d322e2ad8c8aa5231d3440752838bee1a5a93ec13929190b561be82d504b545de1d79176a4df0e7c36286430e55386e36a811b1c351a5639f863d0d2949b636f9100a4cf1b7467152618916322a70bc3b90ac2385c8b651fb877247ea921c2b1064548f60d480550355406e430915b192d3c9e80d8f2704f240b291dc5f90b4148de1be8258a453176c3734497892e14c290fc55b0772325c0958e16a42b0edca2952078f9e0c228fdc22505224714054865323f64d028fec3bf22ad47ee8ae916ca3e70aac17546398ab233aa0f1c63903c5464e26e9192a3db047c18351e782360cb28edc561246d475e1d3833707a9473609186e306114676114825aa3230df4175518b87221c6a8c4d2971ae545a611283a10c7a1cc416e825aa1c30e3c5534efd8aba2c5a13ac2750e6939760eb825c9cab18fc12e4e498742512a721c1dd05c538fe0ee82e89c77046c0be47a383f21e8a71bc10705c538ce31d83ea9c5f15749db4e2b8e9240ca712c05502fd35266a4887a9c37329470bd15d0335145e65285170335384e08582b31bd538360e48d9690db0eb44364e05a2da47cc9a04e019ae235cc8c74dfd8a3247326fdc71304520e2217dc2fb04f921b6430886d05ef0bdc6a44df7826a4d6a6f9c6ad19bd37ae098946086cf075c10a427586ce09d41824de583220acc8c54dad818e36b26f0c1e1020e0ba26eec6b309da3bf26ebc33915c5374e0d580771ae9373e30184569b8f0d0c19c8a409b870eac1a192d51771370630194949b73111c6ba4db586722d5a05cc37d06de0e0c05c4db186fa0dbc1724dad818a008a6d4c1010045368e0d491950289367e15a86aa9b3714fc5864d978566008a6c9d331087d02e68d480b90711362e1d48d8a9b1f075c10b4d8b874e2efa6c3c2b50711360e2c891c09afb0e248d482290b4135561cf8d549af34b5491b4d75835206ac02a80cc9acf00dc205422f803a051203ec07d045d35860f0825c9abb35c48c74d5584b6353e16783889a9708a49fd4d498ec20f526a2c6030d2d350e1e183889a7f1ebca584d3b83ae1da41714d3786860f52695c12b0ab6066a692c39f03ae4da268dc61d2959344e0ef821c9a1f08ac22141e3873e078c686c22504b5342e33386690b41340e1d99468863b00bc18e4d018056217a416c045105930ee2e592f28a17142c61d4cff88564c2267ec42b1bed33e62a2947c99ef109c9664cf38b924f62678c04524d933ae1db947e90e3153c43841d38b5a074a673c02925b9338e2b093bc99bf0e7ca244cdb805e) (ReplayFast.packedGroup 6 0x383c3788e0b104b0b74a95479faa5639422dac6851875012e2da82f5042232ac6d580451b9a012c71880730d021e9c3cf832b0462019c0148d2705b632ea025c2f5042216d46d5804b273a57bc1088dff1956070c2f08e39104a351c01e885f00aa009c0148cdd2532349a025cdab1b9a1c4c1c2837b0522341433a804b0bc637fa2dac2f5042232ac2da84291bfd16d6af782f5042236ac6558dcd0b6a178c65d8e3105b6349c01493c702c2358a2dad5ef0bc638c411880452bca373217ac21b05ea583c1bd83812bde17e42ed85fb0bb20c942da96032c0e308cb0ac6dd1cc9581e36f8e648b6b0e041bd8325038616d4a4684292c0e383aa28c56128a1584e36e92bd24e90bd6b05960f195657bc64c8c9d070a0dec1c085db0bb20c9465e829305ea32caa46c7130e225232b08c0e702ee05126f7c5c10e221c3cb0448f3807a23ca6f3c4af086e4ee22cbc70f0de2379c6f784af0b2d583eaf7960b1bd217e4b018df8ac1b19645ea560b8bde086a70cc6f50df638d470c9609895e1b2ab03c38506f60a4c6e28da51c0e0bd617a826f2c0b1b745de560386e60dec387960187c21d1a914c711245157fe25986caabfb330c4f78a8f035a2bcaafdcdf90df23992afcc6e324e91c5e35686190e2d379e37c86f71bcd57de33e8dd4abeb19f46e285e31ba957ce38886e4abe3163437255ef8e261c440e185c10b4104a61378128abbb0e74aee4f15847e49224ebc23f1e29118618a84609397272c4eb86231391272e310861f139557b62ec85e5042d575e1d685392bad57ae31f8698abd306a425153eb86724faaaf3c563077e06a2a4ec23f29395796340879ea497492c03155e38056019a93ac5d724e94dee00c937aabc3026c12e50fb881e43eaaefc11f07621e1aaeec7410e59576e15694eaabb30a8497855d78722324c4c68829105e45943b0918b0dea0f52aeac2b106965092ae9d251231557461cd93aeab9f0a841e955cd873a1cfc71955cb930a572623b897ca7f74fec4be5593ab2625f2ae3c33f2a95564e29a897f2b264fee23983f312f11b0e31793fa8c8319043618730a8930e34a2455c58ace570e3a68468ab83153c26f8570a91f501435d948eab7f0ee40cf55bd8dba1342addc3b713194a8e2ad92a29b830d446e04c83809a320a67fc02b19fd568e0d695a2aa9b0ec4aa6543f86a250fa77ec5531df938fe1ab8e3e9bd7040c6f54d9b8a72366a717c3b71c5d32d62a08cb483a700bc0e9550f8576543aadcc05d24bd56de1c180610c320dc412f475d8ac21d72983c055260d1d4e98c875290df1564437513b876644ea3f0c3b30fc1098e02a8262a98f0f04a634a77875a29daadac3fb271e008aa85c1912a1532b61d48caca443154c9108570ab6356c4052555189e25542ad9c3970e3556c600e8110ab5f21b491755ada45e2a6aad5cc97150155beab788b0ab53005c00780a4ab4f44fca8f55a58b7a102aad1c3ab1771568600b800f013d567e2f585a0ab3b00dc2034d6788b6359aacdc3a10e6156662a9948485cb0dd41b582e481d703ac088558f8386563aacbc4fb087d565610386e48447159c111538f89264e3aac9c53712f555c615a95709a87063c6a155918c7a4daa3dbc26f0f6d37861cf81e11bc20b54171558f838e096aac6c61900c1562e2fc91ea8f6f17443db55898b661022ac3c5370a6a2c22111c96d04462542ac2c6df15c1560e26f84e716e90b561cf82d4ab0353444ba557f8742534c398498d8aa6263224bc2b307020ad424b557d86ae55ee0859528aad7070cab544ef89de30f2abcc09900454e3e159938eaaef164c2ce864e97f716345fd5575aaea06c426f8af0aaeb137c54646c98d920b92ab9c5390a6e2c42ab8c6c1092135f61cf8d7caadf06c4450556d8a7214d45914da9806636a2ab5c1c5042555a605280deaacf0d2410e556595d606c45435369873e4da2661ccc32aca2a0c661c1b3198555960d789e2aac716e42014d678b72359a949c38f07222aaa6a7c4f125251e1e2aa878703350b5e16b8d4eaac353644bb555f89be139c627555d80aa015c921555b92ee55660d8896c9b2f46a46cb838886cf0d5c1b3501f84e209b480f45978b2e1634365531183ae4c428cdc6a90722466aaabd165245d3c6678c824320e155561d38304aaa713c42738a48aaa3137c50954c58aaa0eaca62422f802e08ba702d15b22c208941e08e04aa9f00640078116aa9b156c095819eaa970eb43f794528f5b526c3d68ceaa66f4cdc8e44d1b99d646dc68d5549855a54baa9ac4c71f9154ae2df86cc98f754ac63d8c12aa571ad4a9a549d80d21e5c924412580aa0502064c0c902492fe6a4e952b17f1032600e80190191551e1ab81dd042555160c48a8eaa874fb4439554181525332288c511289d50fe099943eaa7f1fbc64b553d87220cc4a02953ba30e218aa9cd13f0e1550861109420aa6f04ac8f054b586a652d2986c3b326194ff61e093fcaa6b1acc60752d58c3e4b52a99c279214154ae1e4952aa65306f499481f0aa630e4438e4511872a09d68ad82750a224172353c5e70d4d36e62928db8a95f03e4a57458f8b1a163a8edd53123b552861ac94a0aa631e24a96c7cf2a5954be11083930ee154b636f91eca5ab1ad438c51ed855a0ccc8f652cf8b2e4b3a70dc3b925aa514a160c3c103f2)) (q (ReplayFast.packedGroup 6 0x1c441b9870f070238f469686ff2bf638a473086e723821634171400b8016071438987110ee638f42ef85b30b411dce005871106f60e043b99335064d1dce00583212bf5002e1778df9007a3674660802b06f60e046df832506464d8c70a92e30f421e9c8ff832b001633fc7308e290ee607549be85a91c7916c62ed86e4896700f438883730e1e0e042d895ff277d0b8e95284b305c51dce01e8d9d0e1e0af416282c31cc21dcc6984bd397a62ffc6015419867a5772721c3c1044a0ac48c78de5032656dc72180232aba5062b26c37d06de0b8a441c23d11055926b248aa6aaf3024cabc55259ace54943985553aaa659322ddc5bb0b8d4aee00992baaa331a84a8c430f830a0c3c0bf564d98a2315426e8a4cac975594586564994f606c454d564794f606bc4ed564586be0f528aece2f22ba48d29e6c34b2799590e649882722b6521ab20c3c3026e0d2c9fc563f8542552ab1ec6dd14ed58ee06194ccac730ac428b486f8d6614f4437563781860f148ef5635871a0cf41ea4f1f878a3c7ab19c39110b158c628f85270af53c9e0548f26ac570eecb15562f868e483aa99c55319d53cce799953321d142d68a290b504de43aa13cd09f04f2439a80fc39b283d3c9e80f8f26ac5b0e6ca37562b868e4fe2b14c6b32b65589e36e9128ac4b030c06e56238eb21c72b10c4f10ae1587e18a8144abeb0e14afa561da36e48bab0dc53d091603e4a475619878606a2b0bc0d301b9583e1a79364ac0f0dd48aa55ffabfe0b8a9d6c3992759580e1cd91ae9ca3030c72855f987565762afac03d04b557be01e838506e6096aaeed5a322c6538a915d22b07a94e8e9d18828abab1b7c004472b874618f439554558a921cfc31e9454ab3f46dc8b6552b8c7a3432a79c73f103d461e8c394e2a93b0d4c1f4545ba8b61c329c6c3ad27194eb61a393aca8770e8417354118dba322a9c6c38d297e5372997c3751ac546661c891988ed31da466f5299876e488292cc6e52c29482671791b70d51476e15695369c17382c86151918762476a78bd0c720de090c78b4f1d877a4962424c4630c12173c4244f15847a3c72728c3c5035538e62b985750a612126029826f109201ca71ac39f03ae46448cb41c185620e7ca1d41bf837e07043b84e27853e4832710d15b1c5d38662d5949c9c17434c2638fd29beb16342ca864a93a345e4926938d03e92106023802b13a118962d485f483a316ac42091ff0c4a074438a82bd0d9937be36395d49bd30e5c30f85390e3936ee6dd8fbb098641126ddc4c1097e3f126d5c5ab1e2935ce2a085769ac70fa41f0839d0e8935462d48cf299e3175c2148cf09a8f1514aee4d2d9bf21c0c71e4d278136036a688c4f10366575a676c5cb0d1233b2682c26f054932de3b58d5a99131c4c93f404d809a11949964c5f808e00a40b38068987757a46b945e98e2217a4a794bdf9c7a208e3788e608f3f198c32d8c5e8d4f328c7038dc51c0616d602289d28b2f1a04137846317bd14b638987112b3d0e1e2f2871308ca19d41468c88807b00f4106820b070e37a429685bf0b2d14b61c3852c8b2f38d437a82f51c7114b601e820d041637a4388870f2bde17a470c8e38870f00f4af785e9070e1bfc38186f91c4e37bc72f4387807a57bc2f4820b0b2e37d217ac7112669012e388879e807b16d417a804b007a369429381c30b82147c389852d070e1a9c6dd8d050de236da01ed5ef007a16d464c82f51b42012c108840d008e208c6d3843f0d124e042318db30bc21bdc6dd48239a0a36dc2d3842d008e57bc01e8cf719e636cc41b883d0bc249341958dbb1046019c0358d3d0052052c68e82db09620452412c45101bd16d6412883722f20bd42da804b1a0a32dc3788cbd0dd20bbc18c92b7191d209617a85b5193a012c2e587130a5a0e1c293851f038617043448d05196e169c37885f5197a1a9c92d479f8bce1b922dac04b104a011417a95ef1a0a16d461d8dd88b6b0bd4025879f0f4e0cac8bc8837104a10b46828045282216d40258d2700960bd468885a719e5349e67985a719d2114472248258f3e45e441b804b0b960bd4388870f1a5a2094af785c10e2614b41c385270a3e070c69385a71c16388435386f71cbd34b63cf9179106e1e9c195804b0b960bd468295ef1a5a349a697c6f1001134b602285a50b4e382c7228433282210dc9808ce89a4f10cc2fa86892be91e7e02584330f3d3416388870f10491e7e02582f50e2614b438883870a4e147c38781c30b821e7c69386a71bbe1bc46824d27abde0114388870f1b8a30ec682c8251bb130ee2d386f11bbe178467b8dd48f3f011402585cb05ea01cc61d86890f3e0b7416d8e511a5a169c0148ced8bea4cbc6de479f808a01cc2e581f505de1e7c3748e568f3f011403987110e1e1bc43cf4c3b80964c3caf782a504ca172c02281f505ea1c4438785e11a0a349ca088c3b19da16d43788d111a5e1144a958ce89a5f1c44387952b1c8934462e087130e1e0b740eb8e4519d2116c3274ced80960bd42e5804503ea4c3caf785e11a0a0a941328d27187620dc92695f898770114a0882ef1a2233b4344806700d600a40a58d2f05b611440048c3b106e493493a81231aa201549044d278b961c4438787630656493441e92750ce219dc2fa86e10b4e209472f4d05abde17842f187110e1e) (q (ReplayFast.packedGroup 6 0x8942dd4905844a477c2ddc291234a16ec12c48f18ac648c43ea81a890a30e843964849875a2632411c6b5067e574a129c12124c1093612682530711178603b80330fa904662f0880f0c1604623fdc22517764712185c30b0c161af4327452d829e14b23fac05908351e0e987926b016d0abe07282f1055e1e0c09747a98a6a15c23cfc1ad28311dce2a1857a8ed704cc09c95788deb00dc6b3840b0b7a1cc203dc60d00f61122357c42900d51a9e21392bf0099195632a8f3908ca441a32ac46308ce3cda2f4c5390aa6588a2e5c53d291d14b6015804300d10e1e7108860809746dc652400b870e1c3c005804b06e60dec29685ff2c0114b601e87130e2255ac2d085df042512ce2d786930c910e1e025803d0439074602295e28377591c5534063807a35ea025c03d00c612cc02585a91af5012e296800b00c606ec02581d1070e12cc6d085cb107a0cac022803d2bc635ea2e5c5cb2bee17d2296c063193912ce02580631b990e1e02580631b9a018c1c3441d8e221c3c2de960883a337341c38dcd007a35ec6d085cb0e2207446e2841d25c645e441b934f0c4a377c34186f11ba220cc6ec441d8e220bbc8dc86df1bbd0746293837b0fee32da0ddc063009606ec293837b1b9a356c0e8876b070f10cc64e41d18a4e0dec3fb834503a20c54af441bb80c6012c0dd95f71b9906ee02580631b9a37540dd8dc5007a35ec2d48cf7008e32720ddc03d1af606ec6ea8dcd0b8a16a41c381c50e1e14b43128c9d107247fc01581d50b7a16e46ec8dd10d2e182463389370d5d0e1e96281d19b9a109c6e24063883a012c005803d03a2018c2598387211a36246c68c951b0210cc5d085a519e61a5c41b8217249a013432a8cf4870f00f4353925b0b52085c2f48839106e47fc9268821000200ac6518cf7265a0e1c65946db8b9218922f4c6891aa2189436d85e91c1d1a9e7168cab1bfe16ac2d8c429108112ce031841d0e261c3c2dc93010c92193c34784b3195633746ff87951c6112ce2598677007a1c4492d88f1173e18ac10b85c303fa18945be88390cc647fca148ce4896700f42d84063883a00f4389870f00c616e498086490cee1a3c25985b1992a360466687951b2112ce11e8cdd190a37b466b4063807a12cc0318d8d1c5a270470140638966018c01b803d047e1a1c6c48d810b4a011c67b93810b62119467a82170cab1c4c2f2828d0ce912ce01e8c95047e32ba0e8c04b258a0742031c03d0966018c6c644b3847e08f4670441d807a0e141b98259260257d20e8c03d042d04a60158cec8097083c025406384823332025c00b0e260e141bd8129009617743fb86912489012e025803d070a0dcc293837b0a3e1c3c259829304b6018c0e88cb31c3e39042d884310d0e23c43538ba083a300f40e88d851b4e329c20e8e1c83a300f434081d119323254657826f047e2e1447486a683a300f421881d11b5e36342c5c26f0ba201149f495e283a307442d9948c83a300f44788909047e09bc6bb4063807a37246d08d7b1baa3274218802b27de4fdc67d404b807a0e141bd804b25ce0a4c0318da11af6377c6ad8d410b463272031c38106f64b9c19687110dea162c6d98d571a7a326434080430056055403187650b664bdc66791ff0d2634746d781d30c1208fc0e88db68b1719542c58d6f1cae32f401591ee8cab4b9c6a68d35191e00ac9e381610b66333c68b458b8376162c6598d690b4700ac432458b8baa013c18181f50f5209bc4828903291a1b5c2d185ff0b1619545e046f587020dec196803d1b2235dc6cc8d3904de1a04181890317821a9e2ff948c8b2f08fc4e9441d847e16d2094c00b083a00f438983850e220dcc1bd81290cee1a4434985f90bfe0a4c12d85a10b2e10a449a88f11212198c2d88dd48b2f326464e8cb3109232ba094c41d02520e141bd8c8905261a9c2148c99193a165c65946a7870a0dec149803d0d4e36446598db31a02395a36cc6d90cc619645f246d997b6196c63846a78f3e58345e645b1807a364411f8e4089671a4c6b2441d9b4a1c4c3878ca31b8a011420e85af0d264dfc3248e070462579220ecdc5007a36043898e03047e1a9c348927e8017107470a800b08523302094c7110b61002e00581291b7e0bd4b0a4129896638f400581291cb6176438892588253194c0f484b31c7a107470a8713070a1c441bd8de3052609bc09489090cb248ec5ea400b896638f420e8e15001600f46ce820f1b7e330493a802b0ffa1db46de44b3883a3854213800b096617a46df803d1b3a16a420e8e152be6178472d88511bc512ce20e8e15198210b473284b31b7e1b6417796128db3107470a842d007a367401585c90b521bd4b0986e10db2347c92792488db308c42f78bdf085a00f46ce802b0b9216a41f681bb0e1e1b8436c8d1f0fea1fec8ff8831107a075430d8625057a393433b85b68deb1c3c36f8c288967107470a8de3085a172401e8d9d0bde1c44259862517be19fc3428e5b06163932259c42d007a3674023802b29e910763898711096638f42ee841c896712cc2198cc0896712cc71486f50096399498f88228deb002c293837b02f230ea259c04b0966177437a8e648967012c73284b30deb1bdc71e44b38e261c4420ec5b324f21072005c00b05c737e417192291cca1bd437d8e61096638a2171cdf9007a) (ReplayFast.packedGroup 6 0x1acc87f48ff8a72462a47ec4f129a123ee27286e10e1123e69a0932522d923de44888a1132a22b21ecc8a51122229c14d83d90fca456c71788bc91eb139c3d448efa2ca50d2476c55509e223a629c857091af07140e383c519990bee110865b05f5227e27487a88f9b181410b4279875a468ca6e4187830e23a448382a1121d061e0c388ef053e23f20c3c29b053a24ca09fc939027e0eec1de88d7120623b43e682790e2a061c2c9859f0d9a227c475c3dd2ad5227e1cb81c5038643b485b889f04de567c38c48d784f21c540c3813f077a0eec2cc85930b3e1b9c36688d712020cd436f90ff07ba452a46bc5930b3e09e438a88d70d9a061c09f88e18b3e0eec2cc86e7038a1b7c8a590b507ba1a44a7b48d784f21c540c3813f077a0eec2ce85990b26167c33686e70d9a16742c987150c92235c474890f0c3e575246bc1c50dbe42d244cc5392b651f3609f83bf114109e609f83bf114204fc13c83bd114d09e613c813f077a0eec1df83a50f9a167c2cc86e70b3a006c00f867501a6226449389290cc602bc36e8f3e91330624156952f11ea1c7c47c47cd922e246c48f871f8cc602bc63042798ac204fc1dd83a510e609e448b86df0e76198c48d4279827e0eec1d282790e3e22b43e688730ac21b7c39d91ed0cc6226238fc13f07761c7c4398561027e0e94801471f8b26167c4978d470e821b3e368827f89f215f213cc8730ac2062413c87e9115909e647d871f125509163298f3304e209bc79841878d5a04fc1b581c503861b3c0c388eb0d7223dc2a4872d07ba084a0c3c6ad0d9e04fc1b58187048a1cc20c3c6cf0b3e04fc1dd85990dce1864356836b030e1cb4122c54911561ae44604187877e0eec1de86ad1a8e061c1d2859d0b321cfc1ee928b0aa609e4496891711ae240c14e8ceb07260624110824510e509e62a981c30dbe1fa443b87b304f20cd46f888e084f30714480892304420a7413c827e91c31b7c1c983350fc243041199082830f2384495890d030e248238fc22107261f82367c13f19120efc1dd83bd0e3e1b3a473c4a508b1235635a88d48e3f1ad445546cf924a239c4978913030f0e4c0c4856104421f8209fc5930b3e04fc387837322ae1b3438f818707c2002c36788ff123a24641f9893b08de250a48cc13f22ae164c2cf870f0d9a1c7c1b9818711fe0f8436785390aa61ad41cb870f123a002c4a4862307e624624a4c6b50e3a21848ad905d069a245a47fc70f038636546ec823d047e33a4722845b2aed1b3e2c9859f0e1e1b342cc894d069a1b9c49586df1cbd061e09f837307ce1c7c8ab85930b3e04fc38786cd0b3a1d0c00586490d9e061c47f894f07e61a1c48e8dd88d9f164c2cf870f0d9a149c28f8e450d9e247247fc5930b3e1c3c36681c30c3e32dc6ca823f1bb11c7e8ab85930b3e04fc38786cd0b3a32246ec8e610e3e1d0c32488fd0d0e391238fd1570b26167c09f870f0d9a322447f8e61001623ac47d87450a72154c30191c929ee21841a6915b20ba23b209fc13f073a1c7c1a983e092730d4cab5471f827e005400f801b038e07241ce8389000a0294ae6852100c2186439885990b26167c3688b8907e645f2327c6790e71061e0c3894f0c4224ea0c3c6230c3e24e209fc64f027e1c7c1f48399030d227e876823f2135061e2c980150042167c0e1818725021b344a48c89113e32147b8823f1f093216642823f2032058475c4c85a06605847674949838643b44a4909a8e3f0f9c09fc64f038e072438f83890e3e0f84642818f002a006c0108187069a4a0409f9241112132160e18d531ab2252611f88a4923b252435a891c8c9f01848d4864f0e3f0f7cab5464f830e32141f483990b3a164c00a80210b3e043c38f86cd11562244660834d19ae2f943278fa302c23bea66bc8ad1122006c010813f1142047c74981611e9d1c7e38f8b88999b030c148471f87d20e641c58593038a167c2f786cd069a23244558cc1199a234445685390e3e13c443390b70eb6472a666c59d0b2607140e18f0521da450484d90b700564f1c324868d228d32161cc8593038a0054010859f0386084c1ef92810d9a070c6424187838a070c0c3424384862292660c6b511a132f60e381c90736563cac68388996f248c35a894e929b248435a894c996719141d1958e995755bc4644147828e05940b781711ce1051e0a38ed302c639d20a3c14702c23e1a653cca7195605540b08f489957329c73a814d1d15329e0b2816f02b239a2651c16d02aa3f8264ec543285d326608d91e0991f0cbc94f4a678dc6299a644c8eb0d6a23fa44fc8950d6a227a642d0671155090e1219013047a40aa121c2430482403a4a4c9250d72252248ec6b31239299e156951c93970764109499f83f2483a4cbc9cb132e267430e899e94bb159c6428a6714b9321623b847d14b131c614b85c70521319e14b93191b59028601e83852bea09643478752802f005c00780a098770efca154c2982560cd437083b123092e7e00b800f173d300e158834b05cd2ffe207912697cb158c3b946c3845a1b0a5efc12109c21e1a5eac3c5018606925e6c62312112f068b1923497770e34ae34ba18536218a5cfc5631bee02fc0d34b8589c215c25bec54f0f5124de22f84630f8621cc3994935abce17846644909872251d41eb47598aa614d43ac94048b77)))) (q (q (ReplayFast.packedGroup 6 0x16c48278ccf084610e475680df208a05a40238cc71c320c74830800920ca182c3468d6708b648cc3234ccf8b62413c8188ead005e10c40b480df00d64c043b2800923fe36aa2d8d031087a3ab406f93010492002482285ab047e16c22c5c17302ce413c96f8f66825340c4039cead0056011409490450b16415c2d48ccf00e64c3c8308f2b0fee108c6764ccf80561e848bc91ff1a2e50a46d5842310573c3498080088b1700ac0228129208a10e4415858b1e5609b49ff87650ec647fc8bc8dab03e600242c0930127aa3c322c5c129208a1fdc2c59060905720ac218904e905704a482284390b6617740158ccf083e3d9c7e28ce7029e1d949e391ff20c24bdc6d5868d001104a609484291d5904a6756802b0252175c02993b520c207442ec87650ec647fc8bc8dab03e620ac0044129a0ae16a468e81291d59347621390569a2f00ac9ed483f8cfe17142198cc7107e411402193471f8933ee381904e99eb1c0c81d4ce98a721ad492891c899cb12c46b34ce18026003c0a2430d862a0c340794cdd952650145454cd7812242fc8f19400999b064485f95b68887089422149058782089414882050e1e0e8c48290bf03225052482c3a30e1e0f0411295b724262412660c33f11a932f62ac95bc849b00f4126479f871a1e7a65bc553290d32ce19995da99570eecb174c95874237ba026c427009919062a5864088ab1584adf40b986ee02e203dc45500f518ce3198d4a971300f464a494f866a4f824a0d23d1b4524be1c994209257156489d4921820e378224bc37f092d242e0d894c491ef0e4c96a48eb867642c2471c3b725b50b5e01e82d691c30ec48f6438586ae38da05cc3850171236e1dd89a691b3515c41348d5a45615c2466c2b702664a7a443c3a30c8a502a432c8a510ca072646a81c890cb221c4528865119a0e6c3e6466d866a19b2466c7cd0143005401088a722620ef4050894891731d0ca734865910e229443281c5038e0dac49088a6910f229444388b9119a22c20e4c3a312560722466c29f119922e645288b911ab0e8c4a748d18136395245cc6cb114a221c45841c9838e072406886ea910f0e6cac7888711721a4c5c448b98736563c443863d0c7e1864a7383e711a222e41dd88ad293a23442c9859f0d9a51e446a88e0917321cc8b288b90a7e1c741ca949d1155221e1cd88eb10cb022c43e47cd8d9622c2375c70f2a4d1b3e27c92ae8cdf1baca71466d855a47822d1d34104e245b21bcc66320c502cea8490632a120714068836b01660efc1de813f011654847948f27110d02ce0688746811716742c981c703860964059958e805b00b40459248848b0e3c452418789fa4a22068c8eb1162034433683d1048a0de41b588eb10fa1c3c2ce8015004207240e1801f2ad619bc46b83c32986061c2a285631966563c22487210b460d6c1758111094e35ca337c8eb2ad621f42cc8593038a167c0e18cab190a15141a88357042e181406f952507e619bc45688ab23b62312337c8d911c611c446d466daad60cbc1b588eb0cda24bcac7466d914a0e3caa588c48b47158c2d1857681a3034447588b10b3a166443e88d70cda229c49d88cd053e40b2068c59d0b32071433580d1052a02a446688bd22be2282068c01b003e034c2ce85990cd603422d1c5990b2607140e184fd0f9909162d19033038a408c43e859d0b32091446b866d20c609bc48542458b4616742cc801b003e091433780d301a109162d18245078223da2d1c24511d621f42d188d71909168e458859d0b3219bc46688a7117a0a7c32e90e8848b168c43e836b196e1b3c46b859d0b3219b4874859f07861b9c87781c52142070c83e8ecf005621947ee81a104891b3e47585930b3e32ac2a2872d2ad60d5c36745a390fa23ac65b85990b2607140e1956b06a2085c30285a311ae32ac487c4fd0af9168e2d180dc920f00ac67e4245838a091448545a38b3a1664337801b0b3e007c06981a10dce168c483890b053e2502485c90f0cb2242a2d1c1c5038642648598f032012168c8a44cb7829616742cc81c50386408c80c90331d5e00ac9e3906301ba0a3c3374c85916222840d6889091d73214475870f191332f409f4c85873a0f9c9e983bb0b3e1664373859d0cda24ec98e88ac9283198c4a0499f8672552a339c29f0ce645ba4a7c63d2b1d25361d1952a92930ef465e42bf87420afa4a1c3c1065924ce45888ab271a2312483c9330cb6241a49dc8a70cb62332068c8cd114e228406888bc92731514944492f9162233445e86cb0c8a11c445c492da8ba1f92353c4650d4d24aeac6958e92530d244cf4927838a071c0c38921aa120a4a489c56303511b2e0e281c30d9622441a183ad118a514c27286dd10ea1d6c38585ef042d23060d68dc28dd71f948b0915b11f11b2e48988ad067223042cc859f0dd6231437091010d960f2449087489183234448988ad06722314370892511822484464853909be208c1ab88aa924b14f435984db2ba5248648988ad118a1b842cc859f0dd6164c00d802109f2248c0a488a10256248408586cd11563304805492389f215049444921803600840ca814902fd2476a3d86a8923714e40d8891987220cfc8c391c892270d44ab5490d836214e447f8903a3a25702480c4df0f0d1b2e45688c5118223442cc85930b3e1b2c37583390dc2) (q (ReplayFast.packedGroup 6 0xb4026905725be413c215804700e2112c015803b01ce083c02d903b004633fc03787650ec61d9c3ba91ff0ef220140438f2b08ca073c05a84830b0240c414e9248810f07142f090310cae3c32038c073005a013482b92df209e00ec2c2904504e64194038820f207501c62d6802b19fe0b1418d404d810e408403890450372108c05b9017037a082c02b805b20763cac7e2804d0fe6162205bc087204201c482289c12061021e0dc820907e6021c3b19179054a099405b802d007604a480b82db197640c4a36930f022e553c9a68f2a841300b413990650dfa413c25894270411021e04382098252405a043c0b70372108c01682db010e0fcc089814b00d5021e0168273284e021c83240b7a06240ec2f782091e1a086c01381b9084601c4822804727ce405c0de805700b63cac7e2815b016d0826b05820900e3017c0384209a08a40ec12681bd00b63f140ad82090586413a126c5ef043906f68188071208a00b46b685c1041640ec0de906104e23c3401395030012171c37f906504e6393c352824d0c7e0a2c3384271a08a09c47e2815b19f60b0e2e481b9084600b4672800910361aba138c02d0076082482784b102ee029a104c1b90bde135421f41bd99f6011c01684b119ee1e542d28f0d1ace0022038c1b900e2418433e85c5086e413c2f58423005a06f403587030dfa0cac81d906520d220f416f84b70ca217d439085a5001106f60e2802d007605cc0ae903b1f8a039c6688315004608248f58dad29a901c60dc8437209e01c40de903b206206e4211802d04e6112c138800908b63c34adc8fc500864f9c37690170c7e393a138c5a50d06082c80b802b047e09c46d541bd861606e6016940d20ca1bfc016940d20ca06e480b93b9010f12c404341b9a07600b4a0690650b4e00ec0dc8129204240c4756802b037a12c49139477089600246d58685047e09c63cc91ff108620e431385870be906f6756802b206206e4016904f037a3f14021815d27ce386441541bd81ce05d402d961e837301cc756842d0585021e37e904e80e704a4810402d805a40c2038c6fd20c900b604390571ece3ab4014802d00e241142198ead2042011482b8ced0b4a019c004876322f23414152906104ca178c21a40719d5a00b4810808720ae3d9c014842d276a33b483085a70b4a4194004883320d100b604390571ece00a40dc8009005a540c822402d810e415c0de90610b8a06e400486850b4a01c480b802d1e563d9c2f582710bea20f41958072837b06e4004808720ae01c480b802d1e563d9c105903b037a41143fb830b886e33ea0dec42d0b92206c62f41b980e2405c043905703724184105903b0dfe41a441990648373021c82b8f67005201c480b85c50cfe06e4195883d0866331c2fa90450b4e4194105903b0e06379c82741b9810e415c03890171ece01ce219806b02ce082c81d4071805a3cac04390571ece00bc03985a920423ab40dc80090b7201c441c91ff285220840e98f0d0462419422d8d67061620fc8304071a0ae01c4039902120ae17ac13881bd0bd60a3421ac60b0ce906e675680732042415c01781cb0d0a36ac3ce91ff065620e40dc90450bd609c4312852d0b8a3f1483092c9068909c621182ec837310b436d40719aa24112016cead005a108c0dc901700e6408404390571ece00bc02093ff27ce01c43b2832b1e1a00248ff883d0b72116c6b3882103a608c4832830b037b41842e2867f0c4900b601680091d5a01c604390570372405c7b3802f1b561e74195868500e640849ff8ce71bda10d47e290451996413a016c1b9202e01cc810808720ae3d9c01781bd04e241842f282650b5216e49808f0d00e250a411e802d0f3a112c1958407001e47ac756821d19ce0c547e241bd9d5a010422f800926023c3444193e7037a19fc216800f20c24d5c822445f8d0a100e6d5823f109d0b0e9629044837b16a40388883047a00b4342844b256a00220dccf67037200a475641b99d5a021c82b8f67016e059c81d820b26e2408205bc783204206e405b9045086e082c67a904e816f02dc3b1924d009906e605b8763249a1e0c81092c5009a4112043cf6703723cac8188087208a3ab40148249204201cc80b920500ba3f1441681bc810f3d9c0dc8f2b08ca3ab40148429010e4084107903b18be073c3b2858123fe083c106903b27a2405a0e7c429278906e60dc805500b2015c7e28ead208a4084094901719e206f6108903a837316cc7b381cf202e083481081b9209e10f481882111d5a40ec014858b278e41849bf9068837348148229031039e405c756820d20423d9c0b48029008a13546b58d6f0f7a06e42158fc5097a12ec034876322f253c4830804500d21d8c926927722f24b8c177836904ca4c840d181a104ce0fb40de80a908be08440c28145260e038406f8755010648943ab89410a661f720e7cf6702524084818802f0b6616c4323904f087a3ab4107903b0b160b0c4af84af0806102422580371e1a08f40e787990f3a1ddc195924a92bf3d9c81d82c31d5a072c83282e9063a2564023817d25ce4112323cf67025240842d886471d5a1354218816912be083c0c2464789aa3d9c2d89031005e108c21c8ead208a05a402386af198e38643b29061001247fc146868d041e061481d895712d20a7466d45b1a062177c0e2802f0b66) (ReplayFast.packedGroup 6 0x516446f84d50ea91d5e2a287270ac6394494482c5122213544a583b70ea91c9e26588810e4e1d5c49c88d28ed70eb43aa41c78dd2071a3abc6db075a1354463875587e20fb43aa47298dba4bcca2947278db60fc41f6872709aa13dc1d68729128e1d5636e94530ab24bca394c6db09aa18a2327c4e50c9d1c9e39185412512191a391c6db118e230c26d86288ddb0ce48cd467f8f8619fa373c3ad07220d0ca5f83d48db722cc26586db114630ec46946db8996228c45983f1199221fc06188bf11521b9c29e86db0d66127471088088dcf158c36988c28db7136c46346cb8e865392323c4cb1145189e0cb846a8997189c3238741116622fc2b083ed07de1b2c32c88b510ea21dc409875f08d6132c0cb88c709a70fc41f686dd09a5132e1f786cb0cb20fb42b088b510ee1d7c23580af10f61d8431385450e1e132cafc85770a521b6c4448885111e53fc90f888b231e223236dc6cb0cb222d41f783ed0ac221dc3af862d08d51b2e31386470e7a233a33fc87328a5195e1c894e28c5745843c587e510f2538c37d94848c4f132c313862b0afa1d0c459464f913a136c44d462b91a618ac265916b0a9a06241f883ef0c9e1f0c43986570fa2252a32bc8b5117d193e225864e8c5715840c483f107de22ec46788bf0a7e18aa323c4cb0af9189e2b088d30c4e191c29f864f8a7a22ec1f988c28c8f06241f883ef0fb61f0c430887323161bcc652462d81520372315c3b90fb246ea313c627118d18a61f886b30a7a495c35446258c4a169a2d0c7c30b41132e26a84fd09962274313c55b07e20fb436e86250991132e46384d50ab6132c312c81310ea1f42265c3f107da048426545a190221682305c39924e5179635695b28bc308941b682b704b62dec8d245c5878207e4149866f06fa0cbc16045b199ba29fa2d1d16122b6168a2d4c2b12875169e28485070b431b74264459f89d250142e5886b0a1e1f8c44f459d86720cec19a8a2c8b331514398413d8ac604f40d44593871e573a2c5c53927621fa2194c3bb19360ca40fc837d0daa54041494589875a0e44aeb853907aa1bec38091672b31161e09b94cd02fa02ec05f82be82531f948ad83ad0aa6193c094458581860a5200ac015120914b600a8cd6897b005466644bb802a178225bc015173d12ae00a876a8233005408c4483802a23c222fc015126910d600a8e42885b0054abc43dd802a56d21ecc0152afd0c6e00a8da8827b005409e430b802a37da180c0151b590b4e00a862c8587005468542bf802a478a131c0150c51091600a862a84870054a694215802a42fa0e4c01504c5071600a92c283870054919413f802a1682011c015004503460d795de8167013c974408b8a3206a2031c54b29b5008627c9458803f0edc8b9401b8c06085a00ac1c50386022c00a813f073608c4ac788651ab640cc644894907ba0854349893b01650056045806305a6005445887cd11920724122889106860f543f2915b00360914448834307aa1f948ad85530e720f643299318803707243f483d9078222b200ac8b1002a00840e1801f0d961c3c0e4801b014a090c0688927201e356481991a90e460e84817810f1eb20b1c48f8c631129090e2a285930b3e1cf4a2c863b1c660afc394401b8d960b0c00d800503921c3c0e180d12352249c8198f0b0e4e090a169c08b05a50b0e39e82c285a755ac1ab89328587072400a81c3003e40cc80c8865047a08fc787905f0c7602920e3c6e10059022e169808b039204fc458408b85a6071c0e1808b116204fc161839b04b6116c9de40a189f235ca045c2d3116204fc1cd808b01420994180801b003e585a180c1c503860c0409f83bf19120e6ca7395ef01161a4c10b430191620b4e1e487cd10fa0f240e281c30602228464282d304260d5c456832f1156037415688c5015251aa180c1c9114a21f446b88a7053621f446b88a70b3a16642cf88bd0cea1b9446286630dba439a169c1c503860c02031c063027e0b4a180d4991909018e1d688b1039208c41d285990b26071400a80210b3e32248ab839b07c20d3494086cd10ca1b9c6908dd900c636846ef82c70602245a169c3ad11610b162b192b084e30a6c11083a904e10b0e0e381c3262604fa138ce2f0cc645c2135cbc124190936057824984424aaa104c6df0059076e36e802c837b1aa4430915b291106e68b387d083471d3c82f41298a722422093c1db1a1902de0af815b1d4502d62a5873081131a6c305869c810f1b74a2984e52a7101ce0f08e0c80e30174210406f8bca0a34954406985a6546a026c72104d500b6756804d20ae01c47e2802d27ca4112016c02d009a415c0349017042240ec6b6803b00e23f14106902101ce4b7c8278173038635bc21580731e5601542f087d51e1a01bc03f802700d61d943b1877522f24b8c1778149034612aca13844b011101ce0349017009a415c016820d20424b7c827842b042240ec0b990311a12049c3d34071805a013482b92df209e01a480b8211207601c48228835041a4082038c02d009a415c96f8069202e0844827903b08725034380906480d3013482b8069208a09240394069805a013482b92df209e10ac023840d005604a481080711f8a36ec0ae80690eca1d8c8ff924d267e104c2e79061010e11947954087851a40c423d8dab001101c60949021038a))) (q (ReplayFast.packedGroup 6 0x9320b5c05113a1051e0a3816a9aa70e7ca324249853a09225bec4d716f9182e1dd860a9aa30e3c8a840b782ae02da6a6c4dd2c3523b60d788ec94cf0ecc533493d836624f249ac3a3126924a61e089289a970d4c3284c9ba6ca08941de95b70736326a49bc55d126d27462eb89d097bf57bc6aa4a678246299a47dc33b11f51dfe0d78bde805f00bc3bf4435873e10d26a0c0a9003d34f6ac88ac89a770e8c31e87309a5b14e46964d358a7234d269cc0af29f534de2378a889a6b0e4446a4d31a59e1b42696c391100b13c44024d2188fa347e2378b18987311bc4f44299853230fc2398c38853311e414c4d1d89e2488268bc3a104861cb2685c46f15d9342657a847715d9341629b8ab499ff15445a14cfb844e08a42244a178536285a67acac1245e2a52676c3a919d933c61c783ad1a6d33b614d92f099bb4e8455f43db86721fa41ed8ba1871e2e8235dc3910d7531363b08a0e97cf08548cb49cf842a036a4d2c9cf0cb626924ddc65b1899241648289ba970f4a4c5f38b868147018405195b699b725c48ae897c99af180c6634cd18cb64a62667c043029e0c72666c9a908ee2692658d2011962096a34ac39b0c7a1a54108825a99974a1412c4cc786b2086a392c7250c623a122f0c63f2529028e30c80a285730ae410385e099370b5c12c4c8d86fa03cc9424c89822612b2642cac123922ab263ac2172bda47aa274c9f109d22c82633c1d9240505ae7ad8e6b1d3e05ac7514c638b1a420262fc19123f130b6725825c94bf14e429b8a5e81131a6c044867497cf0e5457b45f78bee1a6a130c39f04c12f06ac99580973f240c4be4b7b873e34ea530c5e70bb610fa51bc7e9185928b623b8b2e9457139c59149cd86722b9a1ecc54b07b127262738b12938b0eb446a49c392f211cc4be49c1a8922b2a4c4c53915ed25a629a8aee92c30d6c2ce903c92bf1ae44b9406d80da25fa4a5c94b08ee11bc4e4494b939e11f44e1494986ae373a4a3c43f0b66102a308c61100fe11222cec9470b3925166fd84488b3b16744a249478b3a0d0c19f8a2a928b28dc1a08be685ef0eb441382f7105d250e4e2846f139924fe9e08960927b0eb4b1a493b8daa238a250c6b30941167e07c859e92730d5c0eb94bc926b18f48d2493389e2139c5304931856e1baa493d42512fd247e2c58974922f4b4485e4915931206bc4ab49118fd21b7c19a914292130e1ca02490588de26f2481c46f12f523fe36f928f0fd123c64bc847313792396b26944705d1237e0eb919704ba1c846d848dd8b36165437245178a2e209a46bcd4f18ea29c2469c2c30d31233e15888cb840e250a275c4eb0d721c32410c4eb0d7217cca2d46a59a9e2082319d19f129a16fc112818f078a1bac64686a5058618cc09f48c9964e11dc58a400d825e1e1400648c78a6e2c2a462c6430c6204fa461cd4f0a02435245fc6df182d22f61e094aa91771b7c61a48b791162aea459d20710e922c62c8936c915b005c94348ab89fa45aa3f7c7ef212922a62c58bbc914f1b7c5ca48a5872e1fca451c6df2c0922861cb85530fe522763299246913715748d34895a2b64e8458a4891a7422db2447c1d722a522368ad888b9c5e2c521b2c365265100361b2800c8ea30d943a8483186ca20c23efc3650fbd222636f8c2e910b02a408d937491034d640a0487f8be61c2a43ecb2710d72c2c2388b14813b0f140c7863f073e08940f193cb1b0e57bc04e82c31bca319a432c5511629213e1048c3290870d4c22b483f868233a241cc209186d20d619b8d789067198c3b5413d878604f403b92308bc30b4c2f0482d81523c72415d353236e1fa2410c50120a1206e1d6829f229e33aa408c5431345202633191a6900b0d0c46a47f7875a0e3c717829b229d04a614f81291c4d1fce9a991d111e91f768b083d58fca209c43083d511d21c0447f42fd877206248b0915b05fa1f5a3edc2b106920b023eac39120ba0f6c9f547cd844a0f048c791fb1b0e57bc10382d284131ba4104479d87760d1cb1c47998bba4f3a3c1c2dd22a517f62fe869c8ef30d1c99e46f387e206aa1f7c6f30e350d961f788c709be0d923b5c221003d1d569d185708b4323843e785a08d7748bc14d953a86cb0d9446343f1817e02ec01143ed817e53221b2c3ef0ed622cc1f683650b4e204c43a83f08c8f14e448191c889a71ab48cf44cb8dba1de21f8c5370a7222ec46995cd119e1b748da88be87df0fc4465436587de0d943aa43f187e2132c45b88c711460ee435d43f18c8e0fc4af3811b118e134c40988750f06485445447839f9e21fa3bcc3410e11168643a8ca487e3156446343ef87e20fb41f785590b41191e32388b28eef111409f45798a8a1d042bc46478c8e0eb435d88c68eaf1b1c8cf4727806e45ea391c54325111b6e20c841b0b1a003c20346bb89c61d52314c5450c51193e35d92568c8f132c45b46298e7a15e20e3c2ef038d132e46384cb0cee1b6c1e486290e8e15f426a876a8c53191c2b186d30db615140c3864f0ed5132e265872311ba1c8c36d85630eae1b4c4a2893d0c52136c49f47238eee191c39385631ca21b6c1f683ef075a157439189151c5e198c43a887710f61f3c3af876108d602a491893750786046c49886df06720c1c184835f04da0f4a391c5630da61c8a3bbc4cb0eae239436d83ad0996) (q (ReplayFast.packedGroup 6 0x1f5628194cf0fa9284636e89ec8fab180c04440ad869a48e2006c9ef1c3e003405687d513c524662a084b88fab1f544a84897a7be27ca3eacfcf13b24f7c3ea89f28f9b0e7c3e647d58ac2545c3ea486d8ac20eac36f833919c65214054887510f60a543e7876103d2591418247d58faa2782056c9e713c625444f78e1f001a02b44ec80df012e04f433fc9e1038e27b2056d3df13e614fc2b087d512320e444ee89df13c232b41a482b11be61c6a006c9ef1c3e003405689508b4752fc97842fd843e3692056c9e713c602b44ed42479c661062072d563243a1a72056cfcf015a27cc29f86232a6221844ec916122b6390447c81f913c102b62a280ad01ca0e84396880f0d8a1afc16182630bf21a6a072c9df271a27b2056c38f1f9e1cf44f9853f245e2764436891913c21f6c4ef4085891619fa006c951001a29145088a1f0fee2962006ca19001a14fc0428a1b14120e4431183ad0e3a21848ad94531c39021604289da815709d43f24085979a48bc430915b1c5e291a006c9dd13b60e5c3118221179a225c4fd8189076a48bc430886922c2456c17e85a30fae1ebc9b7934128a6091c07280ad015602140064a1993de387c72282c514a2286451487f714d139164ec8e4393ba45744f44e41871e56ba5e6c53f179935266a494849b4734ac32d8da29c7b35445324e378e824f4a321c1e928e10a2e11281fb0516542c10a41278746049a176c2ed01b9049e32181269c671fd47194931844a0f044984e338bc64b1414a4e31947a0ce45234e298ce2196c8744d038be6340a710ce2f13d1387e4f389f108e227a25e6c29b07522f3270eca711f9e289270cd21f148538562b087d49c1f1b846744e078a7254c26ffc4e10aa60ecc3718ddf0a1226326b6cd910efe35b22f2d1650bc9379e0a192b299170ec43708c8a9bbf325c0918dde9b6f21d44099192907f138441f4d9589e21d526c8c77f1b2206cc6ca88c72ae6561c1d68de72b2236dc1a18d49196d379e0d9938d159136566c881b30efe379c5854d919bfe36443bf8e0f1c0e2bac58883bf27ae2b6c64b887322ca3652703ce071c1f51a45754e0789c22c4441f8ac89b2337fc3bf8d911c362a1a6ffc77f161537de01995b09bc3048c37191929b471e2c43c930c970b153c5c24cf18692490a598cb4b05422cc2649c29f15512e8e1cf8d428d4b159c35248d7ab5a2bda453cacf01f22c723f6c22b1b491dfe3bf81b30a6e379c3f647df86fa0dbc173476f8ede1f7a3f6c8d70efe2e8c0d985370fda06cc29b8cf10366229caa88848974737843bf8ba309e206cc29b88490daa24a455d4ba3836614dc23787ed036633b45d148d79bc21dfc0d985371b46324c6f38537177a06cc2b3959111ae56144244c939b4637843bf81b30a6e379c4c085371bee14dc27883ad0366324c91088270ca6456c6ff9513157537fea998b269bef06cc2b395910c7a235c42486d51bed37e6387918f086a14848b44df783ae0d2472e8b7b190e025c05393f89b471dfc6fb85370366379a3f6c7ed0fc6368a6fbc3ad0aa606cc6968b289bc31dfc0d985371bce37826f7c477159537866f08ace9bcf138436e88489bc7393c10e4de1836614dc1c68dac8117029c0454ddf8dc651ca6ecc32f0dba33a23bfc77f0d2935666ac86b514fd373e371898c8eff1dfc6904bbd88fa2c9a41fc6dd107d1dfe6858bbd0efd372664b8dc89af732cc5404bbd977a58946bd4d5b97aa3c7c2c2836f062a49ea5dec537190a2ef4a3483bf1b9e455c6ad4dd5992e48545574dcf90c2456c90a8d6a9ab714dc2378d5a977b06bc53e921510e6459445b8a7f239232cc54988db150122de0d786dd27ae1ba40a18a8102460cec1a98fe4913b1a6c34b863d0e911dfe45b85370efe154c2788af1177a15c4a6880c3104e2b5c8ad889d10391dfe29b877f1ca215345ea8c8509c215c4413915b0dba20740168653273e16123bfc537190a13843bf94d115021de49db8a7f0c8e2a4a6e2c6e903b532162378b14977b2bc4541877f87721dfa45bc537177a13c445b94691b8922de27885530ae2209c8ad88b71c36485453e48b78aa615c4413915b116d2ef664286e90a6e13c42a994d10ae2209c8ad81db177a38bc6174dc9a42a2cf26e2caf11b7e2ac2642c5370aa613c42b888271052456c8b28c8515e2370e90a8ab0990b4f5c6429215111536fe36e95ba8b130ed43bf43ef87220eb42a995d70b120f543f3915b22ca0fbcacc4dbd925a4faa6ddc477160d36de1c78a9e9b670e5c41541dd83ba0872194c34d065136be10a89349b5b154c1d688049b531a1400446698cd24c5a6d3c3ad2bb136961e092728bef19a42fb4da389e2324a6d0c0bd0182008a6cfc391152536761c78a7a9b335414a274d919b22279a6b6cd6d160d3656a1a9157159136460d78a869b1b06bc53e4d8988fa2a426c2c74529cd34c68f3819e8d2b11bc4be45bf8e7e0e74395863d28aa096c2df82dd1a621a526c0d38b0fd135ee0d78d3697f72fec34e4d79876e55226bbc377134d35be2a888a49adb11dc5874d6b88de2ada5fdcbfb011135a613790229acb085406f4d5b963647245654d598e360e5453f461d8c3a188450c41e5842a231412f825d04524a140f2813e8b0316049314d578486367a6aac659168527462738a2291ff0ecc47f424d853a) (ReplayFast.packedGroup 6 0x31bc3718c309867533471e4bcd9afa43845ee8bcd075a0a8497887e51866168e1d682a10b4530ce5f182fb186518e631c8bb2979b43846c5917f0a9a206c5e64d8b9b1615645384e4b88ba100422380229afb29ac72582a121c22c9472a83a10a960f243a6880f0e5a552c3178243065e375c1038d7d1251395659282a117762b42725cd991579362e40d8a269afb176c10d4cd98846019251ac33f14691fae1108ced0fd64e5a5eecd5116dd1e4e1c78d7c8e5f4e845ee4267a96e089c08341ed94d624ec0f688b904ce2b4213ad2a30e5e5532133cb1708da252458041ed857a392ca3f8a6b04ce362c1c6867715c62af415686df04ea1f9442994ff07a606dc3c68793249a20f458b84410cc638bc2ae887510ee1f3c3af87f1060a07b4136846b08da3364384870b0d6e17d2626c5490d5a34ea133c1891b160e345718abd055a09d436f85610fca52143f083d310ea099c6264e4b94d624ec72588b89c9f1b748a192149c972af41a8833f164a1b7490a88750eb6507458f85491a761ab438484d504e60612638c37d056a31c249dc8b91276392c727870f15c6395456883a11bae2a3c0c78bd5078a2c9408d91e105560e141c4822b061539565718ad11bae0d5c59286df194a21d44098561025654dca4882ab193e2c7a727c2bd28fe326657182ad1c9e2a3c5ea8c991649393e15695371649392e45c8a6b1c9624ea726c35103f218dc10985ff0796079a725d63b2a8a0eb454785611c962b4464a853b963e14ec592808508822c5a725cb25067e58ec54786dd0fa221d43ad8dc10c6e2c042f794de92772af449d8aa71c8b375c5d08e438fca456c7178b169257198c4954e29857e05fa710c38d067e2e843f2915b1c5e09d46184e1f81763876083817c9be70d442c3493b91723874553829b044237cc5688a8f05620d2c09b94cd07860c9c054893b162d37ce14d8df29c3b36645534df397762c926ccc7af162d354e14f874b1c5135068bf94cd0a9a3502535ca6b161924e61ab89390202354a69fc3ad2a7d34c615683312a6d29ae5358b2a998b19c452d4c0b8cb615845fdc62d003d2f9e8ad93a116dd213e57181c7109d2f366a88bdc94d711c458b4a5b8cb60a7c87449cf97aa030c0988135139d272e0fc943f08860d444e54a5988e2302a4e5c0c1017a272c0114a579002520249cc225127128f63b08a31867e164a507c33f141d041e0808107004524e649c8be693fb0ddc1ba83571c91268e0808022917300344a847d9866a14423eac5590dba52448e793528ed3110433187d88e731ad41ca81b88d97276409589e0801b09ec70f89ef0e8615f400688b91f9e0b144d18bfb0a82180c281400d93ce00344f7827b1c3e1f543a183e9065e15f439c86cb07762764374814309aa27f427b84a30ed21b74806846d025628f24feca3317991ce64f78e1f001a09ec3ea8743293a1ce44f947d5a76e50ac1dd87d514b628c44fe47d59a8e1d0c2be87d509ee128c23689e88fab4edca4e87d48fb314ec36e848b0fb21cea262c4c508d529562a287410af528ee1cb89da946715642ae8a629463296450f871f147528be03b80d28e7327641dc89ed27ea1ce2250c48b094109ee13d89e2941707840114897ac3a514a13dc27b12a11ce629f922f2392282a13dc27b13cd120e110829b299509ee4f78e1f04f61ce49ef88971466158c369848314aa1da62368a628907158c6b984d5075a14fc1c886dd28a6208c43991650e3a1c6c30c86ad0ac61b4c241846d0ed228ba241ca3103ae223c6928c87044e04342414a338ac61b4c52b846d14d1225e4f78e1f04f61ce444b8a331c3a29ac9048a6294670eb429f839128a621cc8b286a90e3a1c6c8e486190d5a28cc3b4c1d7111e037c6928c87044e025c2414739a7be27cc29f8391075a1ce44ee822513da514c43991650e3a472430c888f13bd1ce61d693df13e614fc1c889ed28a621cc43c91650f161c7438d91c90c321ab44ef8769069227844ec89e9015e55321c3c86122b6388213dce1f13de003413d8fcf13ba09ec16289e913e6276c1c3922e855f188c157922e84f7276c1c789e91a6227cc917886122c2456c1d6827b0aba42544ee8739290a278432986d5078207e49238293015233144ec4d3193d2110495894590a9a34c427b846d094534c64ec83ad031227ac6f989ec998b0df469847af84420a6c2b08d988d77406c91742af9a7e21a213dc3a913b2276c0c485610c46088414d86bb245e3314430886922c2456c3d887d70f5e1f44a4294b10dae020c06d80a908aa09ec02782ae910b0ce48bb887b0ec221dc3d988750f9e1b7c507836106be4aac44283069c8303d40794e3389b6122c24e4d7d9afa526a6f9c53b0109285e6f98a17149d37ce14f829d1419366633180af003d1bbe1c6833f0ddd35f63f58ba0995b455c38bc377111d0be617c845485cb075c1a99157190e1c5c1724c4d8f9e555250cc72b031e18f4387926f05aa1afc44783771afa17e434e46ef989a21ea006ce1f13de003450c86ef0e8651024ffc9e10dc627b2377c74329ce53941dd8e4313ee27fc4fc86630dbe418c377802c979b27cc4f091ad13d5286600689ef1c3e25444f38a191f9e276450c8e370e8644c41cc836f077a27cc4ef853f1b3128664a880ad01ba037cad48077014a034c00981452bcd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bcc16681191a761ab42df8b5716de2d4c2ae83328b7f2b8c5688561059a046469d86ad06670e3436f95150f8a521218dc119001a07b44e782cd05f651fc4a681cb15e62a3c568838d0ac22b8c58f86df055a1ae4aa1948485f700540608daf097a24c209cc13905f507b657981ed16190bee0998214859b0b34a368118859b0c6c0068f3d02320c6c00682cd13fa4552166c11907460c6c00680df283e16fc08c83a3275e0d648d883a5190e072c5958ae305f61b7c39a88750eb621cc3e3884b059a0ccc356935a8b7f04641d18255283e02441ac960304264bbc06e43338dbe0b3435c8b1e859b0ab419a82cd294e1c2218dc1192b8629aa13dcd770b7d069e185851b0a3206a40d38375017e0fc418d80f28233046413d95cd15e617b408c8333074209ec96b86ad0e0b0eb459286dd09ca514c1a191428bdb2a9c08c827b2b9a2bcc19983a10bda27bc33783ad04f6046496b86ad0c764dac58f8ae31bae2c94ad394528bdb09ec08c95cd0bda2bca17cc3b90442198c057877105f20a022f6c11904f657342f695fd164a0ccc1d0827b023218ec9b58b1f075a4b5c35686dd09b6514c4958875108e1d6c08d87090e0a0cbc2f78de302f917b62f6833313de19bc4274a0fa5ae1afc362863b05861b0c34b85f907b124ae26d848b28a6203e439880b093917b608c827b2b9a2bcc1998119074209ec96b86bf0d8a17b45718e45151e2af4161886c8f572af48ae8b168bdb0eb41998a8f164a514c43d876119da1f6c55e427b84f62a9a2c2c73f293d12462ac8de084f70ccc08c827b0e7e5272131cc190dbe0ecc0a58dc70dd231542ac84e529d6048c64b8087101e0aac43a85ef0d8e4dac24887cf10261a3c13191cd09a207a420685ec84f72bcc2c2827b068658943d5466fa99a04dc1f6834b1c3d09ee13d8af284a70ee436e825284f709ec0a5858484f709ec33795fd25f519be13d892b2bfa2af41a1866e925709ec721829b071e0d0c43148e1872608844954333954e2b44199811929422bcc4708e2111c2283a3e5c5490f9524ee05e94d4922f0adc081946091c323841998df30666046454789171b322bca470c333023252845688af311c224ec507d47f19322af249dce4511c323841998119122f393455e48e18666238409b8cbb06a2460c10e843d09fd23865798d99151d161649d8b0c86670464470946906662ce42c28b97171a573445c81bb23210cce48b811911c257341ce873f28d22b441d988b9072644c436f8abd04420ccc547494fa3222a3a48bc58515c52386568858515c60ab46e389ef29d62c9246dc39301562e823e5c63b0f81161608c88db0f961614b1295fc8b0b2bcc87087cb03f22fe447085850ca63bf48d348e18f962fe4337c1f921c219bc54747cb97f21eac57947c1885a392a2e3c3c307da171c0d247aba1c22af45538b250c730a6caa5411982322caa199c2ad03121f044704119823218e41ce941f066518e61998119073a0d64a3791af07c20dd431c8c9f0f562e0c59c8b97174e45bc43a881325462eaa3d5c39d157a46bc14e822118162a3a31cc119073a0ccc1ac91af28de19c417d95450c722a9c14e8bb316922efc3d582ad2a6e2f8a31cd0bd0f5618e45c68335172d1eae5d98335177d18e61108c0b0f562d4a199c119066647f4199811927921f2c0dd811906660d4c31c89ef15c60cec36f8abd053a196c48b90c08c7304649eb8333929e589419945c78276171a199c1190c7228545c682fb05fa2e5c15683332a1a2eaa31cc6390ce20bec5078bb317e20a7436f86e921cd283e50789ee946b026406f4a0f85f61ba49818efd21ce1ccc14e887517c62efc3e78a668d170ccc345494f8f9627bc31c8ad1129e2a3c1dc916d15c654b443a494f8cb2341c5b7484d929e1cda425ca5918111eb6110829d003e02a4a2687ac906b138c88a480f98a2293462a95530916377a09ac0c3026a2f523e5c119073a51bc42747b189ca393a3d5cb571af21f2a397c99515c51a2e1a08bf08c73046417ec39d28dd0bee32d94ec823304645794219874e06b441a411996562a9c08c82a121c22c5c1d691bb10f61d841a1948a82330a848708a6b05f604640618bd504320bf409ac1350262171e21680d4879b0e8494842fd85420f245208a711b8e34fa10ccbd5023639442a680c307924384a668a7114ca0eb48dd887510f6204c3b083d317ba030ca668a34823335f415090e1075a04645b791bb10f61d846da83d2823335f41d682fb079229ac2a582a121c20f045b791bb10f61d841e9832f14622d4c10c91bf237a1d341d08119101e171c90742199afa0bec50283ad14d62dbc32c91bb10ee213443d876114622d4c43991d307420f24387874d0432396417e42fb879a43846eb82a129161f948ad872f22b60a8417d93a118610f365e690e113de1a2ca6683ed026e02ec1e6834b1c390f368bf854d299a02a43d583cd0f6218e46758be28f6321dc43d87b30ec228c41248bb28c730cfc31c47ab8542522c3f287b12c7e09245f1468b93de35f45358b490cb608845078b5317ce1eac425821986960e842a582a107921d3440786190c5e1a2c9cb8d170bde072c10c4a0f969243845f387e5141d2f763a6881f20fe29b243fc4e310fd2f366be90e1179a2f740618c33075a0a84728854d25e21f948ad91510e6e) (ReplayFast.packedGroup 6 0x1f8e239855312d238bc43c87e32abe15c40ca8e2f10ea204c0a58ad715e22bbc0da86df09161e4449b876700d632e25c6c42d01bd2e0e576847315d12d5e52681a716ad26e626f8553137a241423989b9126e122c1f989be926f24dc2644b57a53a25da3d5ce2f0f5529360d38b5723fa29325bdd2ad155129364f18d6d0ace29341d087d315de342429a83b70aa64b5c3568aed0cc638bc68e887510262bc43d8815720fd29366b6856715ee1d246848a4d15360e5c578921510e645949a98b6f95de2bb423983f315d12d5e0d391fd12ed1eaea998b18834f069c3d58aac96a711f45694b399596231623b8ad290970ce442547ab834e1eac59c8acb118a2b2ca368a970cc60a6c11083db1a822b0a59cc1a716722d266b689de96730ea456589df0366198c68e8535159a11cc1f98ac694e3137c6df48c588de2b220d3c7ab034e2314535cd6b15692316462866f155e2adc1e4856714d62b041d087d31572139c53284770d5a4b5c55f4a6b872220ac55c896187e611cc55948a38dd2228c01648c5918a27740d983c90ace1f4c55c85351b5a0e3c54a89610fcd23164ee81b31189299e5f0847717b1069e0d387aa94b334846dd4a2d964211dc58948e389e218f626f89ec87af0f241a18e30834f0f242b381a70e9a0f5c33782638dd219c413186710dd2561436c914884c71b748a486630cb62c62113c6e908d200b20d3c3d70cde238c5168a41073e296431e9591044e098c04881a71a761ab452e892b14cb0ce46c04a5d89be139c58e4a598dd20f242b3874912560ce436f83572201290654f846f154128b61ed892b95b611bc56e48e387ae0d5c49580dc91772c6c3fb8aaa87af238c1eb872f9ada2972234c6dd11750f5e1eb83c90ace238c3a6881f08d21cbc4a748e3945a238c4b083d691c7238c516cd91129b30e44f348e387ae18ec9b585530e5e276c4f4829b04420f6c331801f14822782397c55303661cbc29a8aa30fee2c4a397c1b30752201468e838f0cc62a821ebc8e307ae35b42a989f3072225321ebc8e307ae026c39789f313e2154c675887322ca381c30c8e5c8e5f238c1d481b30aa61cbc6968a2c87af253c9498a1903660f5a471c3c90ace1d241d488e3149a36444f389f313da514c43991651c0e186423c869d0c062792526c39f0c7e57aca09869d04524b82471c8e31b220ea44f389f313b6225c4f648e391c60a6c5558d1113b5238e94983d70366276c508822107b627844f488e3148302a42e343d78aa60ea41eb87e522b638bc3974a198536324a4fec3f707e1259e09d938e92c318f404d8e5c929f27a423b89f0929b27c468d89e6926b3754445492b817602fc08380df085a04c40be48e59116587458547ab8f5625c246fc5351b59231639a8ac08f571eac4b9484b8dc224923d5c84b0f5625f423b89c3129226123d5c84b12fa1eac4b7484b879255844b389810a9e564cb21483189be26023f3c54b0c8a0f323e9c3a10d8e4eec40f47c5ab8252b441347ab84420a6c2a8866307b6007caa089748eef1d249b947358a720fba397c9e91a5a2c6a395c56719a6141482847098dc6325c382c81510e11a2e64b8a9885970b2416581cb01ea08740c285ef09aa1c32333c2ad075e54bc9a846618d6a1c2442988551002459499b45ed876a50e229dc2ad07261f9c29d87c72a2916fe61487d32a3d15262558917085914ee3f287e70fae459499844918cbe1984418431b826653a217dd21107fe1dda16fc36d270d0b36009800f02910ace76a903702c23e22101d04b1d4e05a47b041ed80aa482c03a41279ebe3d0c0ae8e6a823300ec203408b80224c6a006c11928da04641d1870f024e07b40c7800d044a3c7c06183c51b0e16ec1488de503f60852006c1ed024e00340a581190116080ca73427b892220549864263812e3582045c119024e07b40458a1901162af43388af314b62caa045c119024e07b4006814b04f61d3404586ad0e0a098a045c63d1cba025c0eb8c872b2234ec0458d2484f709ec3a641ed824e07b4a4e81ed024e0464006814b04070e8c0eb835311be239404b82cd0566080a166c3531c920ddc8ab4203840604420f6ca8f001a07b40a595fd0e5d080e9b586c711be337c10a82b5118a080ca3841ed824e046414593d703d90a2e3878015231e030425e427b8c7a09ec44741ed801a052cafe81ec84f708a41bb95910c7a39740eb8349012e2dec6d880a70486080467841ed8f562a3a093c12703da4edc53541ed824e07b45358ad10e7e04643959455001a052ca3e81130d16003408c945529fa2b8c36f827b1f1907b608c8127074651ba093c11903da00340a582cd05f62b8c09395fd129e2b42093c935044a0e8c78f80c3078a199c148828b024e49c2166c1ed001a052c5fc82cd06b61d3457182df2bfa258216fc119044a3c7c8df91b924d90b3608c83a3002a02f406084bd12620854633802283db2bcc08c81ed0c7a00341d18ad1164a156427286dd0e0a29dc356935b163d07b60f68c5b188611c462541ed8e9a2cac6628abc801b0464a3682cd001a52845798119001a07b44e78a8f02320b3418d81ed001a273caa295910ac20eb429d8b0c84bf060c16f817e844f097412f81e106ee089c18581a9034a148c05f810719190c6e08c800d059a07b44a681cb05f651fc4e7831b0a92)) (q (ReplayFast.packedGroup 6 0x1cba522c349289518062fd8601027d28fe2b38a1f0e9928de83f8ade8c17182c50fc2bd279209a2500c82722b628dc29a8bc68c172fc415e82691302182c0618243121b287c5a08af084870e8431d92d70d8a1afc16186c3052a1a5c2ef82428c1726843058b148b77030c1e2818f044a0e7cb1b809b1b0e16ea45bc225073e541a305c55108ee315c1d6860a903b0ddc17281a704d2207466188b727ae2784480c71f13d122de4ec881d916e330a134c26927ae2072461c53913e52076486826906ee0b940d3881d11860ed470c85391201230e4fc8a07075e2eaa40eca450dd2050c2b394f30e7e14046a78a0111863fdc8968b7d098e209c885915b23b242b4137881c940328fc5004a4597ce2762480c9e1025624022b4cd2b0256458441395c10a1215a4645490d86ee09a40d38e1b27ae37fc5404589904e456c6e4426985ca0ddc2c48a45034e276413489f31492159c48687d3149f14dc4f34a49921a14d44f5490d87521f12134c3910a7206241d4854f09be2434ae08d3513a2242c3568829065e0a6c13487710556337c4ed4a4585ca16240d389fb06ee0ed45228a510a72137ca7d80af148d29162b38a4f14921f4c5f08a44949f14d43e24589949e0ddc17281a71ada2d8460583a9189616245dc853922c21f946768aab03ae23444c34c4b96c2302c1d4854f1a5a2a4a5b0c4e11ada0e8496b86c716c20ea462581210b121424a084c4b96c20ea451087c496c32d84621c3b517721e2c43c921496c32d845c2c53514e1293e1bb82e5034e26845c28a4f13b227c414f84df13a227ca527ca4f08ee291a5c2cc0b170a162429c8c39965e30c623b8b1a970b299c5c2882f0ec22a447138a92981726242c48a8297cf27c46d189e0947f487c51f49a18ace1d345f3437785ca069c4d083991192302c6188c1922aa26041bb9413186732145854c31983216149eb8a8d154a2ca4570839705f22c5260cca8d035e27b2605c1a705ca2a345fcd15d16292fc66b689ec97cf207c3524be388de2f1e56e89c929a12dde301843e96e329ec5498a8b1b662a02452c98712fe22944b74b678976060a5add3d716b527d64fa8a07114228025a3c6630cb62dc24d0cc8513412d061f78b28934326845854a7388de2baa4d0ca7305ca2bc44d081b1076a155459483910fba48d458a49a18ace26043e9946d03622d1c5a0915d13410be60c48e2f10e621dc43c87b30f160be25a6c3ef14d12d1e29a915d16252d160578aa0968315544858571015e20bc3b08ced15412cf64c483b529f602bc5764a73834e2a32533c5391525176633a85d90d39288e6ce922c944314d45454a1f8a722ca24fbcd1f161d26ae29c853516ed26862738c6a92af1cd459749158a6a2c82476c8ed16d611cc5b848ed88ee11fc5b348df95221dfe23b8a888c1729cc6968c7e8bcb179414f829b167517965b1829d16650b9655682998532069c305877f073214e453e85e5275e2abca3c887322ca0b922f2ca7d06aa0e6429c88df02162a54a119155155e0dd4a3c82e70bca21ca46fd42315722a546d98aae91b32364ae0477f834e1dfc305853907de2ac2305c2990c162b042c28bcc8f3b4cbc64f460b834e182c3bfca7d03622ac2305c1a70efe2b042b3879d1a0a1f4c305479d8f3a0eac3e28aba8f3b159c5e49457104e57045be8537178e1f4c5e1477f967e2d345a383ad0f8a159c29b853516821f4c5a2460b8a6a2ae228bc5670fcd0d1e0958c8a85ab57346b64299955a069c14c82d513ba36346b695cd14fa1e7456083bb05620d1c28b88ec85ab069c14c89dd1b1a1dfc2b38a7d05aa1d149d6879c85ab13c46b6860b0eae19148cf88872bc20b541bb82dd11be1e72305c70f122a4dac30c862f0f3a0184305807d00f2036248ac4f10f3a0eec158834711bf155455c85170f511e764ca8aae8eff255c4ee8ccd14fa24543bf88ed104e1e743bf84f10a7203444d0477fab9a26aa14cc1a712e22ac450f8ab10ace57f414c877f0e6a28a23bfcb3d14f90a662b395fd05322ac4a36863b26d60eb43bf88df13ee288c29a92211216119c51048df8c764dac54a8ab9071e237a14cc56705321d3cafe8ab113ba299c59ec555075634b45604a67969a0d0c81e8cff1a5a0e9c1a48b3c8533299c14c8a1f9ada28944fb8a1f03620eac5f0c5370f89299e2b395fd14ce2f6604d86451cb9299e2b387d314cd2f3655f8477156d299e5338ab094130a845044bbf952a0a8455f4a678efe2efc53385550f5220bc3b08a952bf22afa5dfcb4b08ee2d0a4e8c5392c65255e6b689568eff13c44e8429994361dfc5e141a78532069c8fe8aac834f0a640d38ab096930e748d7429985322ce45a48299034e2f3414c8bd9177e51a41db8acf15aa2b2444b8a96977f2f64a348299177d2f7605f80dc977f2b2c54b8ad517ba38ba5a4cbbf05322f84a368b4897c32f64a348299152e277c56a8acb1c5e35b45eec39710e645942399353158e0fcc5664bd98532069c5624bcdac062b125dfc29912e52eae29c87c4974f2bdc5768a9b1ade2bba5abc35305cd043608693a88d93077c3644a4d94a22924b148a0c8533069c5268b57253a0a62277c4df09dd26ee45f91490fc7198c4dd42998cde22fc3748aed0fc62e9cabe8298974f00b42b785670fa61d248968b9789f62e0a45fc6dd117d) (q (ReplayFast.packedGroup 6 0xb0e8b0929307aa2aaa121c555104e45848a6819b07622b5a0ccc2350332090c8b089812b26209cae0424381460d5c0858e3b229906661218981033214e43ed921f15cd06664c095c10aaa028c4139161130234ac0cc8ad701460d5c11a810b058506661ab819885870ef41cc915b22c2541447c81fd0585066615883c103f250fc93e83232a8e008c08d822b28360662167c61900c20d8a161c6c90d821f7a121c0a3046a325439742358aa6034411a8243166a028c47a882722b62cdc65b94bb166509a655282c31531090e11a8aa30a6a0ee43e28aa4846b08d4068824314420b3cac180d1014609a4541838f109236f436a861a859f03441218a2115220b5c54182a12b06034416742438a5617a41c7824309ce0bda121c52b0bd20e3c12182f79b7a0f62121c52b0bd20eac1c78555046a14d43d4890b11aa209c054832f04860bdc9fe8be315b517a611a80a304d225a42f4426987420d54134452b8bee0eac2958b212bb21f948ad8cb7163917de2fb82d715dd17de29a80a3297617a6051955f07722634a6887870daa2b5c08d93cc8a5714d427384f187560e3c2aa857110b2242c46a8787105e0a84054832f02361d84a2593eb15c908d611a956d014613c4a5d83ef153513c6555823581a208d427842cf8aa60eb451142358a5655b405185e929760e5c2aa82350fe62bba11ac5550ae220a48b283970e3a56cc413916103120eac42c890b1a6a453411a80a902361f5c52282f1059d17a62aa8571105e1d844139161014652ec57b838f12164534054811b148a4fac573452baada028c51594bb07de557a278ca9311422a2a170c4e715450b7629c8aaa85af52ec05142cf8d662b7a161c3b102560d1c284878685174cf43a442698e7e4e52130c2b124fa041c0c9c1930fd90346b1280d083c7175499581f281a3028c3d1872e8147034415e82690146159c0f1828b0ef21d243bc91891ab9078e6e2811d13d9028e15e826901a2159c0f1872f0ef24624051918e83c7034415e82690ace09848c4872f231e35c40f18df90e91078e06885670e9e078c3ab8d4f1abd09864c082bd04d21de46e241e38e9e1d5c280411d9ada03441cf82bd04d208942fb8567023a504c31f898104c246948a995ef05c2078c3a485e883c7078c11283bd267a1de46f282d705ba0b3c37487530a561aac16142e1844a18fc8a9839f25ae1d5c6fc82dd05c214046f3411d9ada03441cf82bd04d208942b3811d0e8a51042788981231217a66e28d711b4913c615e826901a235b4274c2250347026c8cb411d844a1f9c8cf86450f064cf2068c0d1023a35b431e411d81a217dc46940d1823a034431e411d89d2159c0d1811d040e03442aa88c30ae2209c8ad872a89d317dc06889d8840f57343e9411d81a2047427485f7057a09a44fa85550ae220a48b28207149a13a42aa8571104e0ee494988d505ee0cbc9fe89e089d314e429a8a6e840f047406888c30bee27642aa8571104e456c8b0936f268232948b6811b0daa58ac2338a00823b068c15e86bf04d10346278811d040e13a4aeb8995057a09a456b83c115360af40688268840f04744ca85e9023a386c27481a3057a09a42b382070c3a1f4c486461d8a6a26541ecc7db15bd081e4ca83b90aaa53ec91088050152194c949838f0d8618ec54c8295040e0f622f4c4e90ace17a43e98af68bd304741dc84e903460af41348af712d218ec3c39221131a046c32986d50d862b5c46783d8823b047427485e88c3724a454045e98bee575c541411d89d217dc2f485670fa62d94533811c8bd32884541811d875a154c6ce880481a314e42aa8571104e456c65286d71052459406883972b6617a4358861b023913a627893d7057a09a41de84e90c3a155429c8571104e456c652916d1052459406886d715ba2a6432f839711321ac408ed15b22c206241dc950526de45b4652821f023a17340df876f0fad18769eb84e90a7217dc47e8a8089d34f5c27481a32b9a265457344e9834657342fb8a6709e253445ad41a389d226846b6864d0ace27c44f3861d1266068a4d0c9a112674f5c2748d6d0cfd234e6b68a4f0aa615c46b6882722b62764395c7d113d913a651f872b11a60fcc274893291a70af413488d3143e006451f84230bee09947578a49078207e44948cf10692408c911929b207a411c7b481670bae00a442e4a49a0a217dc2b385011107050c9c744478d12220a040c22b017a111c0498080943f037406f80c10859283e5948d2b15cd13a623b84e8892b00b4929904c83f7086c10e81fb29c2077410d80231c1a365c0fe92eb017212546ab48d38bee0af4134872f03f20f046788a49024b4974092472f9b8a2602352c429220519a60d281a9254e37f2305c0371bf917de397860b057a09a4334872b0d4a207c1f98d6d14be37144a880c307da17dc7968421208e11949d68b4d148d17f62b385011a9e44b2122c5f7048a17f446946698cd20af41348a0f018624fe6b6893e941f19a46b680dd127d19a63348567143e22963e987488d930df436480b88d8b030c12187488cd3159c15e82690e5e19a43a486bf8742283a334c60b057a09a433480c30e5e02742a7873f114919a615e82690e5e0f142b38a1f0e920e8496b86c50d7e0b0c14b866901711cbe51f872b0e5e1a92524c92903f2494c14a472f87e6) (ReplayFast.packedGroup 6 0x388c544846f126e559424588a51515035e15e810106ee034404281fb2b56035c439880b09f62a2c2458d3716e255941d092d70d5a127206bc0d1010a07ec15e810106ee56ac43b87b310ea204c439916515021b8c14c83b70ace592411080c51522179432d82491bd211f413e80a91526559406b83f30a96020c54583cd10e218641798793150504061ab80c5034a020408082b1078249f40838a1f063604cc46684ad2b2904060d28085018a159c0fd88df143e04040c886bf01be05f43a480ef05c6159422c41a586ae031417b80c501ba037c06080bd1c3a0b34ad491e50149031606882bd03f6556c0d387a303f6159c062874901a2260436e86e91cc60d5c88090ef12ea0f4464b8875102626e2063c1a90c1619a2062c0d103f60af4aad81a7078a260406383570dba031470986c726d6327c71f8635060231c2062c2bd034e031408d82bd034e1afc4c0890512861c1465b40c783f6034415e80c7034e556a063c1fb01a2556c3d181fb0dd226042b3874d06ae031c36e910105ae273457b40c781a207ecaad86e91302159c3a6826502960e8440f8831018a252c36e912d09fe05dc2118fb11e0e00a42a583eb0c5e345c2e181fd10ba42e2062c357078a069406280c71c390a2e4598c9683f70af40fd8399057a0d5416e828a85af0b5c4c289811bd221848ad8477192e26da16bc99d08ee2662145c2d729760a2c38a8355073202149d7832316e10d1e3a28f3c85bb49ec0d3428ba53a0214145858515250a2e16b828b010a2a4415e94bb053208841bb829d0a9e196c5fd42d7810a25b2145d29d010a29ea121c6b3037106eeb0e905c810b06ec2b3819501a259240d8808515ee0e5c121887322ca235c9a9956515de0fcc251847315d9090e3e88af08377021406881af0aaa065415e8567048620744f9822303764f5c51d89e1105641744f5887322ca48bc4f38883143d090e1cc8085032a0af42b3835504860a641bb828b275e0b5c19182dd15bd0c8e085817d2642037216ec71f16250b5e15e83770916135c2aa81891baa1b740cd887515ba204c49b428b876a06244c3896f28a60e5c11088730ee206e415586ad0d66249a121c35505160fa20cdc12b0e1102160cd80d1036206542b380850fa6090a042c19b01a206c41dc81950ace57f42aa81892abe2bbc10380850fa221cc43a880b10264a8c83f8ad702360d2c0be80f50a15090e6859564840f06c4578419b83360af40fdd3c91039066e2b383550b0a1e742c28a2d057a52ec14c858503f603440cd83a1242a21d443b88130f66081c9518235a8de2b92103c221076a155414e865b003e065c13e887103d21b543718cab146d07ee1aa82bd267a0dda0cdc0d1035e276c1d080d1032a0af41aa927b0b0a0a641bb8aa9242a21d4409847f08fa128c54f83f315464a8c0ccd46f1531034615e80d1034e066c0fd8a670331066e11a8537033607ec15e80d1034e159c54383f3040e23b211ac2bd01a20ddc26f82bd01a2069c0fd80a3033632541bb854f0b1215c20fdc2bd01a20ddc26f82430a7207ec11a82bd01a20a644c482dd19da1f948b092351635090e15e80d106ee153c2b8882f0ec20a641da94fb015e07ec11a8aa119da2cf20fdc2bd01a20ddc26f80a3046a090c29c942303f5090e15e80a306aa066c0688299076a042c71d8786846b0af4051819b046a4dac30c8c950d8e0e840688299076a0624085837704860b5c1108ced05360e3c3f587e50fae072c8f942d78ad22a6211ac0a30336159ca7983550f39066e15e80d1034e0ddc2a782d7033626acac182350ae1066e16b82bd01a20ddcab684df03360af4068829905ae0ddc2a78571105220bc8b28761064633b45d3432395562a8c3548a9a83370af4068837709be0af405182d72ada034414c83b506ee153c2b887871052046c095880b033603d4a118ae709422b7a16bc2bd01a20ddc0d382d705322e1454542d7857a034414c82d7064614d44b48aa319da1f948b0923516250c8e15e80d106ee297416b8299076a153ca7d8571015e20bc3b0832319da2bb2191c2bd01a2297414c83b5168a53ea16bc2bd01a20a641da83a106ee51bc52e87c50a1214d41a38ade858704ac4ba4235904e456c90a829883370d540be4199857a03441bb8a71053103460cc823501a2066c53d838f0586299c1f78a928587028c64a8dbd1501066e0cc80a301a252ec54141998332066c17b80a283370b0c16b819b0e6a0e3c6de8ae683f72b9c2b48b28833706640cd80a303f608d216bc2c30336028c11a82d705ba0fbc55542d7903e4dac64a868f10da2a62161c0a3033252ec17b824283f70bdc1ab870f0742207c9b58c9f0d1e1a4c31a86e906ea24ec0fd426988fe3172121cad70ad22bc20cdc0a3046a0664a5d85550216159c1ab82d705ee066c1d5929304d2090c16188e909aa060408d87dd22990b0e1d582c30fca458450742c3abb22cba121c3ab105e090c3b0811b2bb2060459784d50a7213c2134c3ab0aaa0b0c8a6811b0302135413442f786ae0ac40fc943f24fa551c01180bd1a1d066e4c4855505ee0c8c2b884d509de060408d83d507b221848b0819b0762570460b43d9a45e37a41f98c4487ab570462c4323904e20a4121916122ca0c8c6f48c1b1a56315a191cc590256307217bcb930ad22e6a16bd4bb252d)))) (q (q (ReplayFast.packedGroup 6 0x69c16488bf15ae2bb454d84df11c22e5c71142c984c604d40d382c9071a0cfc31c8a9885930b240184263826a159c338826316921ba43a689ba84c704d42b383c90e9a098a0f5c13503d651a45588031026a2abc55d82c989be29945ee86ad0f964b5c1b68dea83d704d40f582c916922f22164c13503d6159c5a486e90ce21d345e28bcb0dba518a0f5c1a715762efc5dd418d96522aac1ba8ae6831738bc07dc8ef10e503de4d286630cb226a2055c6b9059100c601880ab12fd00c607b80ab006214d44be89710cc6297494c40f78156260401880ab1b8a03dc4bb85350aa629742b88137104e456c19440f7815600c400f938d12e502ae05580fb15722a8c0188b1308de1fdc58480f715dd03ee05580312c762b7c0e38b1c815758940d3801f015603ec619836b03d503ee0559625034e00c407b8abb09ae1d6407d8ac0815702acb128031031a062c5be882f14821d845358ced06022bb20c6c18d0157589401880ab03172bc455d8aa50fee2c52055d625034e14d401884d709162df4413882922b6202c8b294051baa45fca6683ed026e02a405582f30c762bdc45d818a85e7149428c852308ba10b424f82b71c8100c61798031173d034626f80d085e70bcc0188b0908de2c4a1bac29b066234fa191cc4108de3122179c031003e0bcc191836b826e0d3c06f844d02f90c8e00f8031018e0bccb128c3303d7135c0628a6b28d207aa179c0312c4a0bcc619801f018e29045358301039a2bb2180c2210cc611bc6a0829b15d50bce018818dac4a007c063892b148224b40c642e39baa21ec3b0818d14810b762378a9e831b0e4c16e846f15da2adc0c68adc85bb0e4c55a8aeb15b6063614d833110c5031e564846f159500c62b6803112fe00c400f80c7031a573416e8137069e26042458a5d12e6261c2e580f502f90b76ae6801f05af25cc166c91f130d063601895ca818f00c44c0801f006225cc26b848b2b96063409b80c7130e172c07a8dd902f9031e018818d078604dc31d80c6831b25d464b86e310e621d48b288130eb621c408d8245034e50141668ac1031a2bda166c63b018e0dac96b86ad05930cd4a8f4245803e0f1406386190c762e1c38e898681a30cd4707403180620f240ca814b036a1e343c080d101ef04d40d3801f0ace2d2407b8a5d048a07ac56f858b164509161a78137230613fc0fec603197608720f5c93510e64594a028b2915ce1ae419a8e4e81ef1eac439916501ee2c845518de9164503de3d588770f6621cc8b281a701ee533405494051556092459740f7926a21cc8b294051871034609a81a7152a0e4c55c8abb0916135c55b80d1034e06540a580fb158250142e5886101ee162c3ea86dd100204b420884c881f757345e64031806204d40d380fb15de2bdc5768909156103ee0188135034e03ec0c581eb16262a8c3318221053635020f5c1eb04420a6c0e68d410cc62c520f5caab12122a820e6c29b1775062e5608ab9037a2aea07dc031026a069c07d818b1c5e2c4c58d8aa115ba0a6ca9e418b90f606343b08aa303162b7a0c6c87310f645943b0940515562b9c0c5c331174103ee0d38ac115725014430915b03f903462a78864806304d400f803122fe53341f681370a4602a4055863b1bfa10b465d82b701e60d448c192df043902ae68483ad010a21dc3d98bcd01a2286405540d19632092455040ab8cc611dc5bd40318aa604d40d38195029602ac5778a9b115e2bb40da8ad71562088471786630f1a1e441d9887310ee1d9c6bc87b30ebe14540c5818d01ba037c0548083050211ac0f586af0ea2073407d8030815704d4068863b01ba02a405f80ab048a2a8c14d8ab8848b0f440d3838d05920a6c54c8aa1055a38bc43987c708e6091454e42c9834e0e3455b8aaf055a07f443987c708e62acc122c6030d2e31d40e586b9059107f63f48aae81570eb42a981a703fa02ac54c883315b902ae1c6833101560f4a0fec1a7071a2abc198892d07a5034668481a7075a021443d876101a2035e50c8bbe81a30e348d540858f56337455b401f810a14dc00f80d11ada279a068c2bd003e20749e480d1003e021429c80d7118606cc57b40d781ae159c3e940d7803e0344042856b0a6a142428389eb036625a49eb8b1d1bbe2b7a00fc0852b2603440428537057a007cac3957301ae069c166956481af231c2b5853729762bacab28bd50236211a00fc2bd048a069c06880850a6a14e406b801f03fa0e641aa93af06450b361aa9607193d07f62b381fc803f0af41bb81a705320344042856b0a6a1424283956d144225a455185850442485448a86dd10ea0a7432d881317ae007a06bc567079206c406b424581a20214a5d81350a6a14e42b380d7036225a40fec7d31311035e54987d3151502160fd80d7010a558406840d781ae02140d2cd6d1299035e15e8085103a07ec06885672bfa030c0fe85c70dd21b140d29571048a141466980d7225907f604280d103f634240d9894e834b1ba42fe80d7917e06cc4ff40c594b227da042c2bd010a069cb1280c4810b034404280d7094604062398a8881af034404281fb2aea035c1a5957b15160af4080829906ee485443a881310e6202c36e80d103f655d42458871023605f407a849e81af0af4080837703f6021406880d70a9e56ac43a881315021b8c2b386e9225a) (q (ReplayFast.packedGroup 6 0x404ab2851715ee06c45494101939e069a018c031154200c416e819900620fcc54e8473154100c60808b9f03320fcc018418b8fa22602080c199006213ec1ea818c806300c44e140d5a39225ca018c18d01aa00c400f8f3d0e7e04042518ac7160a191c57f4101831a0d64080818b0726066c35a8473286a2184433916122b61f243ad824301ba02a456e83bb28de0db43ae419b81aa063479e873f08e62c6a0c5c01f08e62b2a06ac18d0ace0d1c0c6835902020664018801f073a51bc93d80d5033607f45698ae5164e062c55f41fd831207f423e832883fb11f456441eb881e1892080c10103d6063400f835903f90f8e329836f295504060188a85006204020ddc18501be12ec06e40d5843a084c2ef91eb0032003c02d80570376035430286412b51066e1ce864103ce0044007803519dd06660cd8aa303320f8c0cd801f152e2aaca02886122b60ee4170d453154906660cd83ef031a0e740c6819b05c21ae4488819887df007c54b43e3806229ec0cdc19b12fe0f8c0cd89810a6a00c400f8973130e1ce44b643eb968e35521f1c19b07d6139c1f143eb833626140cd95c887c7007c0c689730e7e0e744af891107c625d21edc861280d0f661ec8f190482275a1ecd0891e2a433a0cdc18d033613541eac0dd01be0d6417c432381be037417ccb6703090b2e1cb922f26a63012121c335055a0b2a025cacd00964d4a11bc567068d066e00f8031031a0c8c0cd83db048614dc22583eb0d6a037406f80a900ee029401983d9245e219c406886122c20be41ea823715c211541a78e3a87d714dc5948b230d721f44439880b1c650f6e0cd80311a6d0f563598e3286470634a50818d0336007c1ea8b53177a0e7423e8b21064608d21eac19b006236220cdc01f0062066c121956d07aa2a2c59183d98e722c721eac01f006206340cd824307aa2a34594943510c245848ad858b15c20d3c1dd93af06da18b43ae43d5803e00c40cd82432ada0f5424586b907b10f5624586b92ada00c400f92570b61090eab68ad514fe2b3456783970485066e0c68031003e0e741ea95cd275e066c5438adb16120c8c585419b97d62d3c602819b180d0f560f583d5031a0e74a3783db15be2c7419a91da87b71ae41ed891115c10f6e35c853509160f6640787d087ab007c59c43b18cb61eb2194cb0f15b62c2c4978ab4846f144c0c4922f10d21ffc43387c910c2188c1cb83b1055a52943eb8237089d0c8e35c83350b7d0be6327922e85c7154c4e242458dba137c411418d848a06344bb41bb830605f427d8116831b0914576824514e606340188245150606ec0548b8326824584413855507e623d4577418d848a2a6c0c68ab1044200c454183b515da0c8c00f8ac5072606ec0548e2f0cc60be443b8ad70f660d4414080df03d2026410d82130bfe079a0c6c01f048a00c450f8a83287e2b5c171812b0319062e0c4812b03150c8e1228d08826704cc48b4245848a06ec19181b10aaa02a41d5819d22c21f9400f832908de2702194c01f28922b22191c031065209160dd83d50646155405483ab033a45843f2824507b22a548ae8aa087b333b4a7f82e4848b155405483ab033a45843f2801f048a512454b42458aaa0eac0ce91610fca007ca248555075606748b087e5071e1e2c43c824522da194c2e2432386460f562a9803103622a2400f8031018e15bc23984a303620fcc545963d031906ee06e80312ab6007c0dd8980879b457457d437585ca4574565436baae60fbc58843299a6e2a1a179c2f305c90c8e018801f14fe4e34546430192362cba179d38d15750b361d691bb147a21ea131c3ab0aaa3302122d3eb1585081e2f28b3083d700c446f40c7818e2b120c6c2071519031e0d88a7e8063031c4c080c7173e031c4b780c70062063400f81eb2b9a25cc1668137069e270c27d818283d7063401880c707e623c40639593003e0eb44b994530dba2eec4398875053645943e78971048a046c09b87f112e906ee4b9938d12ed063606395ca83170cd43708666818f06340dd80c703162b84b1d81ea831b031c17981a70376062c018826301f6370c0c68dd485e758ec0dd818b125506ee06381bb0b16069a0f5caa511ca2aea0ddc2f3018e062c00f8e5117aa153408d81bb03d62e2a0ddc1eb0376301a179c0c72c4a03440d340c7831600c406382f306020ca40c68322865330dc6158c1728d211f461a430183160bcc06383c915c258ec5528b1506022aea179c2f3018e062c0189625065206345768a9b06022ac2194cae715b62b5c23e946915c90bce063818b04c7098c0d38bbb14d60a6c5204263ac7624aa0c6c34f0b0d031e0c580c7003e06345858b2904c611f45789469164d098e1798aba831b2f54567811b03d5031e64b887322ca031c17786e9031658940d3818d06520dac1318cf486d7062c5a4818c86532d24588418d831a069a171cac503d70cd415688fe818f062c00f8c9710ea1f3c06381a70792063617782e2818f1b8c5ea811b0fe2031a0c5c031026a069c6f9818d03d622a42c5818b185d07ae0188df3031a04d40d381eb059303ec90a41eb92c22ada0c6c1eb165204d40f58ac1034e1ba40c6826395ee2c6c5558ae70dba0cd447083591be1063600f8b91031907ae0f5826328d20b245788ae105e70f6c55242c98062098c3749469026a) (ReplayFast.packedGroup 6 0xfae29c85531b290f8e3c5887928a50986ac987c483270e7c1a5819304c20ac49d4927d141509ae14f826a84c7098c545437993be06bc53f437592fa02bc4b8436b8dba56120cec19d13e50cc61108770861f27644f0890113b90c0607c8aee85e711dc11ac0d1023a069c58c883f023a069c06882f3165e2bd4659839d04690bce2a7833d071a06cc4048abe85cb06642dd801e84d3026c32283a3234905ae06185c6823b0344001894e81a303440b5826905ca047470d8a7e85cb066400181af05ca14e40fdc1990006159cafe8a7f03f607f2172c567033a5734afe426982d658940d3416b81a220fc0b541a58682393a0cec1af152505ae0b580d1033a066413482d51c3637fc0d28a9284d3067413442638a9e227c29a826284d303440cc854f271a2e0c1f98aef12d2227c131c6b925da52ba0b5c0d1033a13842a7819904c60b5456083410dba48541db8e4f010e56ec43a88770d6e142440987b30b4e133458d946d08ca118c2078aab255a0884679828102d620da131c19d03460edc3e2853503324e345b741a385e62ac20cec0d1033206bc0ce81a32b9a2a4c0d8ccb3034b030c2e38ae6834703440d981990006330c0618cb30b8e2b5a0cec0d1035e06640ce95cd28da2a4c5608aab19660d0490a83b704422b9c58d808710ee171c33185ef0f6602a414081e9069a086a0cec0d10366066455883410f621ae45b740d18006034405189df01a2191c0d2800303320674ae688c301a2137c3e295c129a20ee441381a3140e456ca078d5a834b0344323800303320674ae688c301a229c4514419d8006034405189df033a034400181a509be27ec36e83b919c626343128465148d0696068938c8347191c521419d800603440cc819d0186171c33f419d81a206c4001819d034a068c50641b1800603440cc809b0c7e53bc06d8dfd0a5e0fc40d4813b0cfd03460cc800301a206c4ae688c3036a277c0fdc1fb046f026c64d41b583fa277a0d8c0030ace57f40cc8003034e030c06d89df0136007a068c003033206c4ae688c3036a08dc13183bd0a9e137ca1a80d10e721b74674886113f20cbc8ad927b07c61cca131c1990006030c2e380d113c108de0da943510c2456c90a800313b906d60d881992b9a000c4f941b18006330c0d8962513b906c6001819928da276c0d2c1cd13c5068e9c68a12833b28949c68a1a8333000c0d24101968e0fac5a540c7844a0f0400a86eb017a030415f830e818b0c2c03a40858a6e55cc69e95868007021401880df01360314001901f15d5000e0188003018e037c04d89cf150e037405481b11b82338c36f8ada818b02140188003018e037c04d8b070aa2024406e8ab51c5e21cc8b2810125de034c02c80c48203037c04880970136037408080bf061650d40cd8b11161251a457583ef1615031630182172b2e509a042c0c5010a00c480f8d0a818b02140cc80310006031c06f809101ba4bbc66b8d0a810b066429b80310006037405480c5018212f4042846f15122b2c1d681b10f9a1f14ac28ce2810b06642a9853701ba02a41c6846f15120eb40d8890b010a0672062c3c90aa614dc1d68d370362242c0ce84df22c206d43f294490189066601881992c06342a0cdc4fb1c5106660188003018e037405f81010aa6159c1e48603113a11bc92f8b152b2e0fbc58940c7806251b4063803128da11e42398b0682530d2c21a40c795f611bc57c40c58062031c080837514fd000e0628237000503160188003018a026c32283590f35000e684819b0252000c54881990601000e0cc81290062273c55f80030ace1d2c58c867106f10666094819913ed04a60cd80030252098c29c8c310006066c0948263071a00c413485370aaa159cae181a284d300c411288870a6e15545838225110e0e348af86590152469c00a833115b5098e062838d04c611dc4e483f304d1068e40d8ab48253000c0d182e508ee04a455b42e588fa11dc0cc8b06834700c44e7877e8337068c00184110756255c569803113ee0e7c04d86450eae46940cd8915036a2c6426f8d38834711f46f7844d000610440d182e5036a0a7c23b8b1b09be2742094c1291635068e0018031044a068c1b5444d8062296404d864508ee39745654411806204045488a7f089a06d40cd854f07520a7c2088a6715260e4423e922d150e11fcac1844f87e62a12208c03117b21042226c03109d2104623e8a868007000c062418d88e22ada001cd090ace112c0c687150e96000c0d88a9115120eb48dd887322ca10443388a5b14f910461c885390e3a1864018809b2796472406340038896000a145c6e305150fbe26d963c84c30d2c13043d58a8e1f02093cca7024d0e4e2ab883486ef0cfc46d43478a7a128215cc5591bbd081610282b885ab052c16a43298ab241fa16ec097116d0a660c8893084870b945d9411d829604720fec2bd103906d615e837683370af414c408f829635b2046c70f0e4902162b0862a800700c44e781950136063438a82310296159c3a58671010a2bd40da8aed15621e3c32e87751e42023c001808c810b06340188101139e0e5429c86b50e3621848ad8084831b00c42b3818d018e066cb258aeb161e273c55a95330062273c3778ab4833700c40cc8af703622a4c4e78ac1165e2bdc2b38d528333571401840c78202031a0c6c031057a))) (q (ReplayFast.packedGroup 6 0x6be19f83ad0dba15645dd945307de21d43ad8b2110fe0a7c5e741a78006248c00641a3875a30bc04e8bda83270eb4611809d17a104de54b81990346000c0068193026e4f747e781a7035d064e001800d0a8a13e494483f3154a0eb4a2988750eb64e3436e833f0326128c43f8b3a835f0eb45d68b95013a2e020d3c55917760fbc5d4829f16fd068e06e80df00ee26d20c9c33f0dba4e343e884a310ea2aa43ad887e826f064c59b8559026d064e2b081928333000c00693df256251642a684f90331067631d80630e4e37f20ccca9703272a8c0b5c3ef154904de59b83ef166904768dd887b0ec2164a06ac6dd0772294a068c39507a64664286853a81470e440de954b06722fba04ec29f1109023e2ac83ee810b14fc39c403180064c0a00fc48b09b6172a001c085003e06cc00189ed0062021400f81b3023900c6001808529b2007a001c085003e000c01883c90ace2e6404780a312e625f4ae5809d1205028e00f80030146261cac982451301028e042801f0006023c1e4897d0ace2e6401895cb0c66240a047c0031302023c0d380d10146023c0d3801f000600c44c0854f130e25c41f784df067e25fc6268e4e81a30b244b840a3811e069c00f8003130225c44c2829f1775023e042801f0006556200fc08f01aa028c0b581370326007c5658acf01a2231200fc199046e007a0c9c16b026e58940428193107e30620c9c435026f05ac1de80850ace088c0c7813712e6007c112936528822f7c2f0893e826f04dc4a8416b8a7202140b581af032606740d381fa833b05ac41f8abb286a2234430419382d607f409b897282d727741c381b48147035404780850ace5584afe89e301462b1441f8af0826f20fc4c040d5811e1c540188003026e064c047813702d6069c15e80030a7225c40ce887322ca03520cec0030899064ea5d960f05ad05ae001816b0062260429c897b12da064c4c2863f0e7232b44b94193800657220b5c0030d2904de001897681f71f8c11a408f81f6023c4c380d11651023e07d81372b9a1cfc04781991e7a254209bc0fb08ee25da094c4cb10a621548ad87c7292e1cda07dc08501f6261c001819913e606740518ad5025206c4594412996362ca4042800305e6067207dcd092b9604a4ae59625033209a400f8085073a49ec197800306f251bc60c80fb13c2476c4ec412985fa04a409b8b2705fa04a409b8671034e2aeca9988730cb605ac57086e92b0a2a947298d7882d751b40cc4137834e047465982f315b904a617e8003010a3064001808503fa0de418780fb810a06bc6bd40a380060b940fe408582d6007c05180fb044a02141e281db073e350c09b834b2c820bd49214085810a05ac051812904f2071c5404085810a05ac0518539034504a60b5801f014603eca5d8567231204a2042c16b003e028c13c80fb2976098c0428a931506064cac883ad14421042042c16b003e03ec05182790006487c042863f2bde04a44ba408582d6028c13c83b9003e0af404287c484c705ac051800312da05ac00f80a301f652ec2b38279243e098c3f3874b1c022b9a131c16b014609e490f826315b611f4572426382d6028c00f80fb03262cbc23e8b1083271c3c14c819282d7098c0b582d501a22b3a16ac16b1671098e4b9816b84c6238c0b5426382d6137c13c416b82d608261048dc515c105ae16a826308d6154c0cc800301f611bc0b583eb152511be461875513e5098e16a819901f6098cae6846b02d6237a235c46f04c5070e0e193a684c711ac13182d5033211cc58a446b85aa03449c68d0884c711ac16a80030ace044c13188a70a023d7a237d36101f5098e16a846b033203ec70d816b04c511ae16a8003086b04744f642d585aa14e42a9875485ab0b544c342e386a2103c87942d585aa2f020edc6e903b609e216ac2d5073a525407d42d5ab2625dc1d6838d01f6212417192210daa0cbc329944284c3386c4c541a391b209e207dc1a304c203ec21a81a707d62b020d1c1a304c20b5407d8bcc84c303ec13089dd04f3000c4c0426181f627740d18031073609820d1c0fb034508d65e58659178903ee07d808f086a069c11a846b05aa09e4068846f08f211ce23983f315fd11e621a81a701f608d423582d508fd11be16a85532ada5884413915b1c5e11bc58d4279811e4fec13c446b846a03ec2a98435034e11ac23b838d067a469c331847888ff0fac58d447981a22c5223bc0d115e111ae07d8435034e113443d8761127a25da226ce2f12f90ede1a087b0846b11ac1db88c901f610d40d38cb309c208d4668853905e62c6c17e8adc876f03ec1db9593089a3472235c0fb086a069c3d5887b0ec224f46844279930e167c4bf4261a75e371207dc435034e09844a88279023a03ec7178a6284f309e421a826108d609844a743878a720e5435a83870e3511aea3489f284f310d40d3846b08ee154c1c689e90cc609e223bc435034e000c9c6898088d7278c130c3b700060982226c663134910d62358a7d08d610d400181fd14fe11341f58476889b11ac21a800303fa29fc23b855308d61134541838d067a469c3318a88889b11ac21a8003089a237a23bc46b086a000c4ec446b88d610d455d80d1179911be2cf8b1288d710d45fc8c4322ba000c4f4444d95260b544ec443599b625b2208d5831b9e2a02130c2611301) (q (ReplayFast.packedGroup 6 0xafe001898284f3000c242426980062c5a133c00318f1098e6c191c2848b042c36384b8848708cc21f4235936208d211bcaf5035a2a4211ac06d1f5d08ce27b942684473abc0a78f68840b2bdc0d68a9283fb0894a9191a483f7004400782dd01a5076e3c488131979073689592532259071e2d7935483770d2c0c141b78e221c4c09f41b583ae0e7c8cb8267275106be0018ae2834f0e7c1ab94f912420e142fc82b505a506760018b2c826f000c595413580062af2084c003157a2b8c59687d915a1034600a80c380062bca051c4711541005600180a3164a028c06193dd1f9e00545678ae106ee2aea061c0a3002a2b3c061833f075a034427c84fd163a2bfc0848b27104228c2084caff25621cf40ce8b1508da2c2a068d459162a047459340c3802a028c567833f075a0e3c5948a8d0ac21ad40c480c31576042457087e101a208cc199410986a20374a1f81f901be084c01a8da081871ebc58a40a380060204006801502961d240848195026a0cfc051963b17aa030c01886e9109e3d047839101008205e40ba912d1f62138c01480670ece1e440db41358006003460983ad28a606f444b887b181e30243b08df3026a51fc5d082428213000c0068193067e2cb454780a30e7215641f791db1b362c7c5718133143d028e00181cd1579020602580150102248c7e781cd011e2ae2040c04b27ba1ba47e784b7002a028c33b8109010215140c3841b034d02067e780810e8e2f92084c0150096028c9ee86e9096e13e42a08187083606ba051cfcf27ba0e3c4918109058a04dc05181bd05362ec2084c38f17e604245da4081875a0e3c0408137976e2fd4084c29b133d02069fa82ca8097005401082a11776008400a82a1071e29fc1d686dd0ab2514caa5887510ee0cbc19c88130f662b0c0258acd0916136c19484c90236460c27e8ac7081e2b2a025c4f922ea061456582bf08e2093456480811559008600a804b026e0cfc11880211522156c5dd91db07de2c8406b8ae509f20d440fc8637030a084c08493f280430084549855907de516427c8a8a8043156c19f8bbb23b60fbc14d8021036a13e427e8b2315be2c4c57e82470e7a0b8a0dad45915ce460c1a881ba80432b040108ab8826f1c5400a804b026e1ad419f81b5075a1b742ac81bd112e294c5458a8709c6113a0dac55b07561ad419f86dd271a514c529887310ea135427191650eb6128c91f870701ba18642f78697273a10fa025c04b15aa2b4c1d686dd0ab2514c39e945910ea243c56584d509f2204c56390fb1599012e1c78a7f075a1b74a298897009621e4564878b15961ebc06f80dd155a02a4060954d0a922b0a0d9cb2110962b92042c5af26fd005600a8085036606d459481b5038e225443041c780062c9433b94050d9e2c720dac33f071a19dc1d686dd0ab22eeca2983ef10e621d48b2875b036a000c59186cf165906d635a87190d0a1c1a0d9c00315a200540428acf0cee2b540de86cf1599021600a80850326000c59283ad28a621cc8b28003154e000c59681b1a3920666a368d9a8327000c5684085802a021456783ad0dba1564a29887310ee21e48b2875f0f16064c56a8a9714fe0e44a36818900962b2427c8541014214fc291871b15961ab422084b90f8604240818199155a368406e41998ab217b433180af0989064e2b180a115aa06f45664085802a0214552833f075a1b742ac83ef03262a8c53d8aab0e721ad429f8a53153e138c1f98a9c8327158c0508aa2810b064ca36838d033202140d88a8d16522c2c35a853f0e3621848ad8ca522da222cac28653157608941e091df052624ec06082050a5a037a0d8d46d03320cfc1c68a8d163a2ca4359853d123a1c6c570886110ce456c3ad916d0ca606c426a84fd0e1a17bcab18696810b51b40cc808509f20eb4a2988750f9e21cc8b2946d071a06cc61481b115ce519c56d41b39526519c54341b181be04e48c14085875a514c43991650ab20fbc2d88b23010a2c220ccc33f27ba273c0cc81b1251214cc55d8ae10a222ca20d8c33f09aa13e458e8b1515c22ca4359939083330cfc1d6855928a60fbc4399165033214cc2a091c9164506662ac86dd030e4a2426a84f914a62f4c35a8c6d08da31a20c9cb27026f15641f786cf164100560cc8137002a064a0d7c3ad0dba514c43a875b035e2ffc563419395a6000c0068acb08e211d45648193158d069e33883ad0dba514c43a88130eb6069c0d786592232103c5f4809d175d06be5fe8bed067221fa0d3cc0d1822300426c8bf2832713f467c40158326000c00681a709f233e400a887c818f38143f2401580060cfc00681a709f233e41d686dd271a2eeca2988750eb6005414f887f09461b4c2be80dd01be148c2948097018e063455a40c78006003427c85451b42031c08186e909721ab43908da90e0d005600183ad28a621e43c5833f001a13e454891db16322b940d78abf002a030425e80c6835f17b408d9182834f000c00681a7164e06bc57f84fd19f221aa0d7c1a7164e17cc0d781b10cb22c520d8c33f036245b20d7c5f3067e2dd4448913f09d5069e001833f075a0e8c00685450dba15649c6945307de21d43ad8b2110fe128c27e8cf903471bd406f4193800600342a293dd139e061c0d381af164e064c59385f3067e0eb40d191bb036321d43ad84eb1639) (ReplayFast.packedGroup 6 0x12e025856300fa06940d4407d9f9e0f0c03e865904f62aba03ecfcf00fa27720d2c11b031b1b741948815236902ae24582b880fb3f3c2b1807d1156028e55b8475156501f603e8fcf156901f67e7818c80973f3c55b401f80fa0b5400f804b14f6158c06b8a9b0af22aacaf3811b0156276c0518aa502d7156436e84e50cc1035e05589db00fa012c53d82d5075a0e3419e816b155225bc7e780d707a61f948ad91bb154105ae1d6801f00fa0b540258a7b0ac618a48b58aab153e14fc8e4886122b60b82055caa500fa012c53d82d527ba2a6415682bd0146478408d95e7153600544b7401f80fa012c53d82d502d62a8c00f89db27ba2a6455280ab227e325a00fc07d02d6007c551416b85aa05ac26a807d009629ec2b180a109ee2a944ed8a9d0ab232cc05186dd15320f0c0d4811b0cc22aac3a0873d15362aa41d685f3010d05ae26a807d05aa012c53d81a5155205ac65a84f713b62a9454e80a30be606ac04383ad153505ae55181a5155201f455285590372276c00fc0f9154a156403e804b14f60b540b5801f153630ec55541b980fa012c53d82d527ba13f454c8a9d066a1ae468141a589aa01f40258a7b05aa06e44ed93dd196a2a645518aa5034a1b8c2ac8a77153506e616a804b14f6158c958857b0a822a8c03e82bd07ca2a920d5c04b14f60b54af3811b00fa2a9461d80a30ab21b743308aaa80fb06e403e8aab15422a6c16a804b14f6158c4b78fcf152a38bc439887522ca204c3548aa312461b4c4ed8a9d154a1b741c9811b024606a41e18a9880fb0b540258a7b00fa3f3c4b7407d952a09fc0dc8a9b075a2a5c16a804b14f6158c38783a10e7a2aa404e8a990786350c193807d03550aae359853d2ba509fe55082ab15560b540258a7b12de3f3c54a81b91536158c717887322ca1aa413f42ab809629ec16a85630a8a15ea13fcaa30a8215ea0f5c5591b6e52120dcca9703724f5c54c41b985aa012c53d8a97154a1b742ac8cc92bce015408d83bf0766325c43a87cf10261d6ca488aa3037245544ed41b985de0e640a588eb11f6051415586ad020a2d5a051c04b14f60b541a0833513b64f7454c404b92de012c24f89db05aa028c554827f0e7a2a6c555929309122a8c2a084f9002a042c0508aa50a462a8425c86ad037214fc54f83f3153a138c0f5448985aa012c0518aa90e7a2aac13f8a9b037a2a92051c49f13b60b5402580a306ba15842448a9b0e822aac1ca8a9729760d5454a8ceb10ea204c552849d154621bc19480f51c75127624f89db09122a6c051804b05aa1d045558395152e0d54abd849c89131274051838d152e0b54949854506ba127c4ed84fd0aee2a942919453048a21d4551881306524a8c08d81bb1531028e051849f13b60b542448a9d09fa12dc1f98aa2896f012c1dc8aa528a621d4409887322ca127c4ed82d525464d4c1948a991556046c3a0818315360d2c00a404b896e2a6c24f89db032a0b542628aa5009625ba262c4b71536127c4ed82d5154a25bc2be84f9154613142658a992546204c43a868a89970b544878a9d0696037426583d11db210a421990f327ee43da265cecf085210cc86693f721b9131624f89db05aa25bc4878a9d01ba3abc2148433208e4fdc82c44b7893e3cf44ed44ad82421f44250c8150651127e2b083b9154a048427287d110ea21e4409878b197a067c2328aa08147028c54f449d953a122623a8aa087c70eac1f195a284ff065413f848913b509fe16a81a50e8609fa244c2d50e8629ec55281a5024215f427b8aa1153a1b743e8881507250f965558d4d152d069616a87431546069424f8a7b09120ef49db83e5093a2aaa24fc2d50e862a94af383bf1876046c1f28aab152e0e543ea41a5954a2a8c0d289da89130b543a1848913b6243c54e849f1556573454f846d1541127e16a849d06aa48e224ecaa30a7a2a5c39c8aa489130b543a1814b093a2aac2b08488893b2a5455195cd153e15841da818915421da455244899546276c38a86b328062a649d68a9702261944a5941a589160b543a184ed05722a649d68a970d7235340d28aab276e2a521f7d269036e14c21cec58d26090b764cb8cbf073a0b7431083ee890f04840918b58890312040c88371031e3684060800528de00cc21692cb08ee12169208d191922053c699448186b212021fec00529c20e0c1b880610c32096c1fe4481877a0dc41f0447f9efe40ac0b08ec8856700b476681551fb50706272962682cf0acc0b38ea702c639e20b3c16702da3d820d3c1b503ae069c0e08091296e268a23ec465082107562d985b90d3901ce1cf83891b2e01cc04b81d488f31a1c3408689225d07561b6923683a310ac01581d10b5a33f442087650ec647fc8bc81d506d2199c97143278e1e0e846a183c30ac6063c2a282b10b36165430786150dca566c9b586a306920c9a006c81310ea325a001c003001911de00188b888e7000c353446f800631ea235c0032a89113e0018c82889b000c50244418006285221ac003144d1046001848087df000c4ea43eb800632021cec003138d0e1e00184f4870b000c24443798006121a1bbc00318490cce0018a6c85fb000c63242f580062c92179c003151d0b9600189ee85c7000c53c42dd8006266a16bc00317390b560018aa685a7000c58042cb80062c32164c003163d))))) (q (q (q (ReplayFast.packedGroup 6 0x82ca3681fd052502160348d6726ca0d6404d8477012e01a49e48113044a0e6c27f8fcf09960ef412d95ef04160a4c1488611090203046d0838923d203c471c812680d301a411582250736108ca368cb080d308ac1de91b104564d94112839b09fe1d0c1de942b099602142a084f70da61014293852907120fe41fd82d100d212e2042cfcf0286128c33f8b55048e3edc34386890d023f047df80851f85091e2518c27132a2daa115c22b09963f3c1ff8143052e0df406e80df096200dca308da084570ffc1de829706de0f84115822d09fe1d0ca158fcf0996037406f80a905060a1c250824709664f2423e44b38286128c33f849d16aa3ed47db93b51f7512861fd83f3014911f61978423048e0e0425986e906d6142c27a8ad287ff0a5c1b7941e870312dc250847d1db50d8e37484a309e10a5e14b8363003a004cab4436381ba028c6d04297a7920e04284854109fe1d0c1de942b09f2287c1f9840509720644005836307fe1b3464e950b237e0f7c17c82968703287c2658fcf028613fc28483bd28560644a30849307020aec28a857325fe037a28ad32707fe1b321b1c5b7264e15cc1b145118dba20e2284c4b10a11142e004829d8cf20a72284c50901ba030406f842d020a0ef427f874322d6149c65d8c5f07be0fcc1ff821d2906084a284c0df0066029405e80dc89ff0fa41ac83e7877a0f9c265945f09fe0db4a208fcf01ba037c0a180bd006e008c05280f30a461dca282c50502aa053c7ae45059f7605847a344ff8afa0ef4a5a84b1022513d65488b2729522b92278c36b005913be35a86b9164513b67a781551cf913ae0aa8e78894f044c2538fa489cf1644af844dfa75641ca265c4df09960ef41a683e12472139a274c6b50d7231f2273c36f24a652aa270c4fd0645137ea1b834d03f2000c1de83e106de52ac10d86910e89136686b867921b1135e2a2800289970d3426544cda8a222d2265c3c1098b49ec1b681f90649126e2ee8a1c876305840aa8f52864f3a040a68e9686030c0456242e19cde3d640b78f7a835706ac33c867d226505ce10b821d062e126a0afc15f1fd243c40ad8eda82bf057c7ef815d1da1057e0af81731d1104c609880030cee1d2cb1283268263000c0ce867702620efc1a68d6282630ec4262867717aa0b840c982f5035e1aec65982cb05ca04c450f44c58cee007c0018d84876319dc38a874529ce09a400f81350aba0e5c30f83b088fb12dc2138ee88083010423293a508f912de250842f084a3b72250c43308621a9223ec42908f90e4e11b849f08e20e4c543449f951206b4576449da09a3aa40ae8fc2891304040d680fa82af12240b881571fe5122687a81591fc5111625c93990b31101628d93c287d712c499943e39f820f8c75343e5895e56921f1c14f1ec10f167e1814f1ec507860778140821b0e7c0f0810c846708cc9004393835a2baa093cca7024d054e0b98fbc824f049c0a9814f02d23ef20a9cea302a63a0a010c02118ed06ae89e81ab226d091637480312291070e0e1813e837714749c141b38a3a4dda055cb5d1786310461f871f1829028657a8081964e06ec0f58021079206cc09b854509f2020412285230141008605581eb004106ee0f589f081572c8454881bb0156158c1e48393160613f413f4393875a15641c9826686531284a29426789b6122c39440ab952202ac4f841bb8006099c0de83ea804304dc1e283ab032a0f244f88b210042514c43a881325460ca4572811b03750f1626a81370ab60eac4f88b2109fa122c36e9453160621d440984c90727103c58c41b3965e04dc4f883c9002a06cc1a58c1f037a2c820d9c3c90d9e06ca0f5c0ab07c62a4207ccad301f22c82055c985015604dc1c983c3122607ac08d83ad09ca514c1d4c81519790e4e4c2813701562b941d681230dba2c84a29807d10ea2c0c4098393163107ae58c8b21081e01f458140ab89ba06f436e81eb0156046c57283c31226000c1f54399875a35220b5c34102d50cde2a28850864f19c409a8a5b01850b861e280030e8a52d210fd0e30d06437206bd6250ce1027601b938480970b4c17080d70096027456c40d785c22bec00582d3078648c405493dd00960a7c9d0855d10f6120c95c8761043e0d8443180d713ca2e8c19e8ac685c30b4c0d28ae885ab0cdc56c427f8afa4a842bb409d875202720d5c68521d106960d28fcf0cee19c413f8249077e455c61d804b0dd206ac328865b05aa1bc434490e685ab1a2487241ababce332405f8249028a03b413f85f3077e02ec054804b0ac6063c2a0807d001606ac4a0839b28da251214ec68721cd09fe7e786770ce2012c32d82490dd209fc16a836b21ce0a7400f42d5877e332405d80bf2bce063c1cd960307c233546fd8ce10016158ca36844912821504202427f84921ba47e786770ce2012c32d83bf22ae332405d80bf1876579c0c7807d034a037c089865119c20514a8780ed04fe0e6ca368dfb08ee180482a8ef302c23e7213fc6e90cb6158c052854306d6395c89a8941088a18020d5c1ab15f50926025856322fe51bc1cd834d0cb63f3c33b8671199202a400f829d1d9640b485e876b02da28ca0dcc6dd111106ae71788770f66092400f41a5999202ecaf3830b014700dc06f404b809601f47e780a280973f3c55d804b1f9e2ae203ec5630da5) (ReplayFast.packedGroup 6 0x285c504419b88f2136433e868321bd04e625d8146821f12044bb4103830a051c23b407b82fe098a02fc07b00be1122080c3c51d5102ae055816f02b23a42055cff302aa3bb204bc5f3009501fe10a8cca80bf01fc06d405d8202048436c4019803a00640694015802a017c257805c802b005406e408d80061d041f44015802a017606f84d70746026c37a40158006135c944801500ba4dac36387570c6207ec95a8cdf08ae0ad4300405d8006005404884d725120e8c046809700b9024617c80de811b000c26b9289002a0e8c06f8091013611dc2bb81470a5209cc0878731003203a412a824f01a61bac1448212802b005406f405d83b2480c045401589ae01748cf83a30dea025c02f80031a8e03742028445002a368414c8103020a0d6a00ac0dd00ba0e8c02f919f012e135c0018405088a12ec39893010846093c12a86f501224a2430c80611a8e4f7c118867101a6006402c808d0216005457a80fb23061ba445f80ab212e44647808471087d0236168810f0dd60d241e3405f89ae0e8c398861900c21cb48cf80030ae6037c04886f5094a023202ec4d707460174257946d034501762de832f00064f7c26b83a32512037c048809b012e1bd4139840709521b1c35e84cf00ba00540bf857d01ba04e403280c50e4202a471286e9117e066c004824b051e0a745698c5716c652a460d405d899e0d6c25e836100be082c0f2821500ba12ca0f2d379056e0c44125405f8746085ca6b805f061a0792267c0030e8215f2125c4bd06c2085c02e824b29c21baa25ec3a304221804318919c8967026c13144a39fa61a047f940218042314a250d02b0d12414a241c47f0cf240b476581611f0110fe420802b0b01103e26b8545057d0a469a2933b05210f9e207804a87b73e2c81c81611dad0e061c0841a879b1d0c1f3438d8d22497c1b04381a4be4a0c2104241803e08f678b823d1e2608fc78d423d847a0904843437786860cec56b4367ac4a0afa1b1c0310eed0d8621f838100950d2e0ea84088683134428784ce860b156436e84e514a503562ad80d484e304d41348271003d0b56279804a85a70ecc42641298682139436e8559025109f647b86b510ad09de36e89808317456c0c54263824e11da025c2d305aa2c1402584a3150a09dc3a0873d15d22c0c2b08263158e0e3419f93f1234d098e1b1804b150a0b4c16a8b0504ee0ee42b0873d0e822ba4251827d15b20ce436f802d290a0e64131887506be0e3c3e78305153a07a41b3427d86c6012c54282d305aa2c1413b83b90ac21cf4581874115d2128c1a587db156645bc40d865b053e21dc1b0838f0f6609f43218a9c86c7012c54282d305aa2c1413b873d160627941b194b90fc90d8e0258a8505a60b5458282770e7a2c0c251874115d20d0c3398ab3132a2b641dc9635096509de0258a8509460b4c16a8b0506ee2ba41b1827713ca386c57f436380960d8a1bbc04b09460f6c1e6837687b7012c2518ac7271a2bfa1e6c04b09460f3481e8a8505aa2c1440f834b15fa27941298afe879b012c54284a306720cfc56c8ac70fb60f32025c97905aa2c14169804b058a2c0a16ac2d515d20f6c54283bf0906455c563448385aa2ba416983db150a579c08d8aff090627949ee866d15b1120e16a8ae905a60f6c54295e7023605ac57f43db95fe065425183db243e2b621edc19509462bfc16a8ae905a60ee43e88e1b10e621e48ad89e522ca1e2c1a7936f02360f6c57e84f903050f6e57f86dd005a139c38a849910de0f6c9a991d501ea2b1c1c58c02879b0f3455942d592f20b4c16a8ad915fe156425084a307da158c1e18fcf246206a457d8ab3015204ec2418d651539128657f84a113ca1c548c684b78ab21b741a1839889671f6c56344a185a60b5456c93dd150a128c57f86dd0c5a338a16ac2d30942128c16a89e512462bf40de8afe85ab0b4c25084a31f9e2acc17782d5074e1c548c68aff1966048c69f8087158e0a2c14d85ef03d2363c54e44a185a61c548c68e15150a3f3c55984a113ca475c3f2915b1c5e2bea250c3a705a6248c3768afc890306b44b642fd8d1244ca066c697026d01969a2820f062a07a408d832f090210fc17e8065041e10fc240831500b612840c7804b0afa4a2428f84b319920efc1ef8359028a33548f880cc8967158c33b827e8943083c21f8481062a0d8a1bbc6e9286200b2032c20f087e120418a81e902360cbca1886e905fa019425042fd86ee0bf2032c20f087e120418a81e902360cbc0328aff09ca0a2c51c4065862a1ba4240820f087e50c403284a300590dde145837689434424777820f2246082c6f6908a80cb158c107843f0902016c18a92f503d2046c197814b0afa35cca188b030e8612cc37484a100c912ce4c08c3d06ae0052250c4db05163082032ceef224644247cc8029008e11cc2e480651e761d8c1a2924d2252118c20a4481841e0e0223ec2bf00063cf43a2847d108611f479e8693195911f6ae8800307360d6493d946d04b2366c084419b81220854076819a87ff1d0c48743fb89d22b4a039c4bd00e50fe62af82688713030c0d7826907221fba14bc391072e0b5a143c3572622115c02b958a84b30674123c003057d08ae1e48014844b0df498441fd9d7a1fd473340f19efa1a0c7bf408589fe1d0c1de942b073608949b2808504b2)) (q (ReplayFast.packedGroup 6 0xcbc1e683b908ee204452986b513be4eb418740d588ee0234172881113b102364f4895104d60b9406d95e713e21964169916d10ea21dc40987b3049a02344ee84cb00d2035453a8a43254629ba06ac231147610ca046c2e51a8e1d04147808d0d5a15f4512832f09aa0352169c2e501b6579c4ec426b88ee2544a36801e81b727b406d89e8849307b406e40db93e211dc169826b06aa0de417182fd0492026c0f680da85fb046c199811b01fa13344a942e386aa11dc4f882d304d60b8c3a0837907760e1c0f6811b01ba0bf21c3c543031e06942b186d31b72374c22e85b911620e741f74379828608bc1df81a50ac635d21aac9f104d60b4c08d8355034a0cca1aac2d30236050c265847713e20bf61f982fc8667158c36982fc84d727c415f811b08ee04c40a1844d099607b421a826b1a4e1102171c47713e20b8c181d43702850bf60c6896485c706945f282be85a7012c4f841cf8d0e0bf20d1ca170346286a0e2d027097e40920bac03104d206bc0c986b50aba0e5416941738b9e118c340830280d71a241d1806b27c60e12097c16b1589038e0ea959c819b00c4183928d28f101be9dc821c80930ec42138ec2804f009c8388eb1084e010e0218eb1004e41c40ba804880873ac40139071008601140238fc920d641bc037906d041e41cc37b81c480df3ac4022906b008e41bc2f580431f92009c83887010df641e490c907a8093038c8398173009241bc2ee898126760372024c02720e2012483d80cd1d610126758812f20de012423b80e320e605cc2d983f300de073c19990790d66091c171412f81c610e483940e3804e41c437e90790dee41ec381906d06aa485c7e485e70d4205cc75892f91ed600a40718cd90ec61e0498a812e86ab009c2f7836086334af420b430386f210520e2d22320f505ce0e2835502e6009c8388303004e41c421283191f92130421c906e8633009c83884e508ee150c9be90790e0241b418c928902850d56013907109ca109426d817306660ca61f98476860741ec9c484bf1f924f948374173838a05cc75841c5804e41c483986f70dfa1c0c83d907920da4d2410b4181a2f220dc215417582de403a0b9c0490f3241ba024c02720e20fac0a5802720e201247e484c1065201be023840d004e0d842be806f06a901260a5802720e201240ba906d00d607143809078809305cc023814b1ed600a466c876322f2060402486e883033dac014840d004e41c47e481810f7a0c0a0e2c173004e29840e2876322f2216c024c2ef06420122194c173008e052c194906d20fa1034013907106c216cc1aa87f910320e1c3808499039e41e21aac4170826173c2eb846520ee41ac797869126bd0ca683e8173008e052c21d907906520afc001846f06aa093a1bcd26506f10ca62068027065241c221dc40d004e41c42de81cf065312641c38817249a105c2eb830387a641aa0e7c24723a905ce83d802720e2052c066d2fd00df1ff43b6806a80934b8c83540279d6210ec06684f7009241cc0b9868320ea0c0c6b38f11004e41f483785c9065219dc0e78f2f1a2a41ec037885f20d50c0e21b843a82e710ec024907302e63cbc239830282e710ec0b98303886e41ba0b9c46d1e22119c8358eb1060610ec06684f7009241cc2e480471ace41d42d2842b19ee20dc0b9907688db119c8358eb1060610ec0249073004e10dc83785c9008e1e5403390770ec605ce1468345249a05cc18a84172a6a41ea233c04903d2085a181c04904390336066843b1d6210dc02485011b2612c423b83031ed5033621d8eb1086e41bc023804920e617240a584fb019a05ec7b58029057e336406f832b1ace20f483a85a50d0610aa066d07320da1be437f907d20f641e45b493432756033221dc04920e60e8c758404980923ac2181c161201d0126024906f087a0f1a0fac00f081101269738fc90876119c107906b03ea41ec18185d500924fdc7974467a58a084a0fac43b269501269738fc9009207d43d3832b1d62339c96f8f6a88af1fd406e444987ce0d02135c26b0499111677a83c7221d076e233846303b6115221fce9f206a05747dc415982b23fd40aa8eee886727ac4f686cb0fa90566016816f02b23a521e9c20f06c10b5e95d95a111010a5e14b887310f645943b0922f07a60b5a218c4af06c110be1cb801e884716cc9bf43d998ae2b4c5b191db183508f61ec83b104790e662ac86dd0731019e21180668857108c2fa4411884610421c3c423070d0e16211838486f3108c1bc44178846105a035c42300d5105621184148827108c209404b88ea012a214c46d0095109e218804a884b138c02543eb8856012a1e3c42900950f16213804a8763109402543a38866012a1a3c42f00950cde2f8804a83b3136c0ec4291a3ea0a42194d08f09bd0c9e1d8832685bb186416e404188520102186c0ab0939099e1d68266834f0d440d341b586ae06d208ec3ad02390c0618089e285a30eb4194417782ee0faa124c2490261071e34681c6858b4ac400142b5a8b2000a0d2c1a502610a6619b8246851f38dc0014273858a000a08cc5b3023109ae3da85ec84c704d4179826b04d1095604580190221081e2f28207167d093e1238748849706bc1798193006216820fdce0b098212fc7ed41e59fa2382c26190ca83b321bc1a386b30a7a0d74406942c8347) (q (ReplayFast.packedGroup 6 0x27a421e804a83ef3b0c75d80530bae07da172cf010d023b32171cfed1fb6113c7914165840605940b08eea83f709dc0fd42dd9fe205bc7df42d3877645649d742cb904a085a164c5d90d310b060248ec5078e430a15fcecf07460f1c86e80b121990a1614280dc856318b463042ad9dfe0f1c88b41dd90ea204c1a0417d81ba02fc05d962506ae041c0be830b2a8e4b1c0ee415b9f6e05bc7e940398426086c01c93f282a7054c0b78ca282a710fc0ad8152805f0ee42ad873b10ea21dc409875f09920d042898626800f0c74003802e853f3b9c1d19113052f028cac4428b84ba007a143c3d121e5064e0af8193078e02dc7694271a1923f6426090d084d71cf413582b484db13f413689ec84df0f0c1f6891302762e32136c4fd08ee13dc134873d04d718ec21e869c84d327ac04689f3037a278a131d39d09364cea12ccd6701bd07ee16e864d001105660ac802c83cb07ec0f2424f849e42ec0b78ec0849f05b40b88ec4849b09340b681631cdd093676081611eed092e672836083e707cc9698414848f16cc3024245808a2554a7842398056019a114c3bd07c249548d042218cf6182413785d10cc9086674e8e87029a39ba0f4c5d50b9a174c85341d786ae08aa0dac23f174906c607c83fb1f4506be59b8b6d1aa22de20d3caf1035a2a320cece77078a39ca0cccff902aa414a0caceed07460f1c89092f7220d05d60ba8eea83273fa41e38e8a8313488c9a2832482eb0f1c88241379e0644dc1e380b1223504d61d092ae8263524c1ab9445020d04ae5fb86b9189d04a63908e46821b0d2417440d581aa158c8b583c307da4f740d4850302760f52084c22f19c2029206ac563078648c40d4813b13f90346780815502c2401c7d4937b2c21033682d8ef902da05540b090f920023e849bd811306925842063c3e3018e05840a68e8e818f13ac7a540c3871e007a057ca8b035a2bba03fc5dd05d900c6a0b80de8007035405782bf019a007c00181a7006202bc06a82b100fe0bcc13495fd018e457419782c10269000e01882bf0006033400f80d5073e02bc03f819d018604dc06881b503ae57f4901826281ab064c03f80310186035417295fd067a031e057807f05e609a415f8003033a033400f80310186457432b80c7026903560c982bf021204d41348003033a033400f8e2f01aa21ca084c0af057e03344e5801e815f00c412780ae81ab45940d840af8062030c15f8003033a06bc03f82f306720eac1c4803101860afc001819d072206bc134807f05e6157c10c82e50672033400f8109026a02bc14f813701aa0d5c1438f34821300c406182bf000606741c881af04d201fc179855f04320b94066801f127203560c982bf000606740d7807f05e6033400f819927b1034613482bf019a007c04d8471059501fe13482bf2c4a04d4717887b0ec200c40618003033a01fc0c9822b29fe04a4172407f84d20afcb1281351c5e21cc8b28003033a00c4061839126a60b2406880cd003e0e7c4b383ed0692075c086807e81a309a415f9625026a38bc43991650cc604c409b80310186000c0ce8391019a007c12780d103ae23446cd871d0c32223c11482452bda19d2068c2bf2c4a000c0ce80cd003e066408440cd857e03440c980cd035e04ac17b80d1032603340d7812b0cde0bcc01880d5018504ae0188247033a03340d78231018604acafe962504d209c409a80a91c5e171c4399557059504ae01880c30256589409a87f704d104ae01880d1032603340d780c305e604ac14d87db026904ae01882471c55035609a87af04d1034606882bf01aa0bca068c031057e000c0ce80c3075a0af406681af0462589409a80d104e209a414d82e5015238bc19e85c7052e0b2a06ac2bd0062030c17a822b0f3e0b92066c2590062030c1c780cd05e6035417283f90431035601880c306720afc38a82ef04560d5c1b140cd8062030c19c803101860afcb12813505360e9c1778388806309340d780cd026a0ebc01883350676064c172824708fa4a740ce801f085e11ac179822128f221cc43c87710f160bc415f862d08a900c615f803105e60efc126800304b209a42ae80d508fa0b948ab817481ab09340d780cd026a007c217822122ae064c084850d0fc100c612681af0ac20354156819320ba21e43c58031019a04d417a86e902560a2caa6826d06a6430206ac2590ac206240ca824d035e033409a83af0062417443988750f9e0c1c06a82e508fa007c2178330819b096406681e910c2456c12681af212a09a2066c259077a09340d7835d06be0e2c21783e108fa0cbc172836705e6035406641e98472007c9b2832f08fa0b9412681af00620ecc1b382f301aa51e42b0887510f21f3c3c58309033e07a4416423984720d9c1794239877a09340d7818904960b948aa8193055a0cd435a91c9247e141ca3c87e110e608e49f6424b832a4f24125824d84d60932094c6b5072a0bd40b5814d02510a0635a87b084d709a41a683bb057e000c265819d27ae46cc09a82f50326007c717887322ca1ad496c83b7059237cc172424d87760bcc15f84cb026a58b400f8221069a51bc1b68269076a02bc3318e2f10ee21e43d9878b05024b942f640d5835e047c179408d92a203544f48a33011a0b944f68477079a57341268a290e3e02b4521424d8dba1d0c2be84d52472) (ReplayFast.packedGroup 6 0x6ae05981ab1dbe0f1477841ab87460f1c88641198232040a059c1b5037e02c40f5934b00124b1485782ff1ff202cc3d3832b035612c46738f9a83d7109c88f41bf836a02c477841b5874606d41a38eea836b06ac2578efb269634ba0d5c41b083216340fa417782ee06561e283a31dc905de16a91231dee00b40aa81611ffa05dc7cf419385e6013a0b8c5030001057e11b80d682731634123804f277246f4027803101360a7c0d583c5027244cc86e81b5212504e61e28463226d025e4f6809715c10246141821e8003000406e40498322124c22c4001843e028c06f8077260206fc17e845706c24e1422580010cee1a440248091078e40fc8619105220e04e4851820d25de4214132802b080504e69809105218616d402287b7047e0f44842821121e102467628eeb1dda3b6c30485cf08c609e440188450442199475f826525dd012606f84570092028c1b0938501364c0421383b11d423b7c00f823f1d6608440488ed102e210944f6400181be06fc22b836105fa4c0403b80a924aa091c2ef8139042207f403a8265032601240af8001084e0ec47708eb31dbe1a04201419388ae0d8412385df24aa065406f80a308ae0d849c2809b26020b040ba868103d608fc2018001032507f606f845706c2091c2ef925501464e1404d930104a2057c0ca82c102ea064c11f81eb9d6a0f1c84241938d022e944e984632145057e0248427076207f47708eb30b2e3b7a09cc0df08ae024406b813902be0ec40c941bf85d2068ca0b412d8512085c10e846123d503ce1b883830f72096cad440978246047c546404f843e00be017804f095e0cd2031c12302422a02027c04f162a087c17682f107de00bc046804f151a0fa41d38abb1c5e21e43c585ed023e0d34570404f805e0fa4197821f05e202341d382ed07de013c0318b7316860a04a4e8b5080c7087c178802f011a048402783e9069a087c17882ed07de00bc18184570dd206e47f6821f05da0f1c10f82f105da0fbc01783031d29013e10f82ed07ce0bc41f7802f0606023422b804f1fde0554773402f843e0bb401780f2809f087c1768062805f087c17682f107de013c01781a700c500be027821f05da0bc41f78063093e025c017404f843e0bb402782f113c503ce027821f05e20fbc541402f843e135409086dd03b600ba04bc1a707ce127a031c45700c5013e22b804f00c7411c1e38eae809f0ba40f0854d043e0bc41f7845709aa018c1d680f313d227b48668e11050e1b74a4483d1079e447443988750dd24c8c18b81bf10261d6c1778fef21521324385804f256e123c24683370f421e942488785005e04b2031c3c905d207842a6821f05e20fbc22b84d5035a0d0c0d3849f012e0f9c21483ad0dba52148668287150e0c1488e887310ea1ab4374932306260c5c8b2881300c633c42d38d59040907560ea8406812f07ac1a18097075a021a1f7c289043e0784174850282d7037c06e80770277005405180a4825f124c2814129840a04bc0d6816b14fd01861e1813b0de5004609483ef0a06186403082f30366002c00892b487df04a4178956287db005c20d425d82c205347494011894a004412e430f8fea0c3a094d2010b724c041f783ed025209c41ef8c2d0c9904a61f6956305d20c741d0812887db1a4c1f643ef9126040a1f6c6db06c10f8e05192b4821f043c4a843d58096261212ed4c10a610906266897c81ab0974120400381aa000a1e6d39b000509be137800284db09b4001426b84d6000a1dbd43300050ed61ff800286f30de400143b39232000a042c08500050ebe253800280d301a400143ab89c2000a1d3c4ff000508ce1198002837706ec00143a1880a000a03ec07d000509fe13f8002873f244c001439d921e000a121c24300050e563918002815b02b4001438f94aa000a1c5c8ab00050e264088002827b04f400143878b32000a1b6d16b00050d9e491800286c732740014187830e000a1afc45f00050d765f2800286ab58c4001433d9ae6000a19dd5e700050cd66a38002866733240014331997e000a192d3df00050c769578002861f4dd40014309a472000a183c57f00050bf6944800285ef4ac400142f58da6000a179c57300050bc627c800285db13dc00142e98a82000a15dc4fd00050ac639e80028513158c00142838e86000a138c7410005087e2be800283c315ec00141cf8aee000a0d9c5750005068e2a1800281af035c4f8419f9bea0054631405f8c1a017a09fd39d01b904d68158683205103ce4f683e713d1035e23b80f301be116c0cd867701ae11dc04680df08b604d406e80f303364e7433b89ed24a604fc0d186831b9a43146e590db08b2131c0cf8fd48347116c03090c71ba2002422c84c71fae067e02a81e0827f11dc22d809b013219dc3448687034638b4030910d0012368422c84c701de3fe209ac00308ee03cc08e8573039e087a08ec0df01ba0d8402c845b24be066a079c0df000611dc33b80990136024c06e82e9080a06cc39189e900960234a04865907e60fd422d89ed033e368408e85df05060a341448617027e0aec09a935d01e504d6001950b026a044a0cfc08d0cee068c338807504e10476001847705d21c8c8b589ed01ba27a4046854d013602646d089e313b24e8443c878b075a196406e80a90562067c00f89e10236047415b8c8e85d3)))) (q (q (ReplayFast.packedGroup 6 0x140c0128187006e102c1838453014e000c0a18349043607e412440038512000c24b80dd034225041b9803d033b107417541878b1a077c68982170692016c0a1962523d505f614182590d3904c6967934e8197003c23b826d06d902564608a92801f02540078980812b032c007c00f05760a1406e8603012a04c49ce8697268a0b2a085c98b037a2642065c0cb001e0ed404a840d0339032e00782e907e6061c4bd896d019614fc00783b9112e1ce400f894912e5032e4c3800f05620e7204ac00f05762dda007c17d012a087c00783610d260d8c90080ca801f02c4962817d012a1b6c1b1841b05fe16e431f800f02fe51dc08581e7042d032e11e828a813f0a0c34d409d888a0f141d18ee2812b05f400081ab2602027401b83612b120d9c10f8423013e02540d880cf01961fec10882f8836300040d583611302087c211800112fa109432a409f83560d8410f842305820a0c00080372b120d9cad092c1013e007400f897703620a5492383d3287906c614d8970813b02741b041ab83560004ad0841a835706ac9b380b1276506ae00083ec833b15644bb826712fd05f601a898105760bc41db897d12fe15641f3826712ed020e1188b15010609bca44887b0ec258940be83d717422ada0bec17d0455020e144897d160e007cb1282c5156e2c6c157808301bd06661418aec832b25ec4be84711309059e096814d0271038607083c70746410204bc063012d04e60b3813882f7121c61a811f16f105e61449618827304e47444167878e0e8c7f54061878601840d4416589de2b343598ad482c73a440b08f4c82b3053473d413d86d60562065c057019504e61e28e8c825b067409683c71f1d04b61d1819c822b065477b83c7222103fe01b84090b2249a4a0b80ff01ba002c02a87b908b20bcc9808037069604e207fc41f0b1a0202078c5590e16214c8ad88010e6e1f44a4283a513f60a240d48a4702361122070cea5078a3a8206ac28903c1031e08a80a0813322fc09e80990dba292a059c2ed08ad026636e81a680df069c4f64035857600d41788296806b0aec178803500dd02060518408806b0bc415d803105e20aec9dc80df05764c0406f809902f603740bc82f1057656243938409006a0d446c18217068a4b1434b8469032a3ff47cf91391dee333c84840218042306c62b827516c500d605986830d0e066c76383c726ce4312015c65107f639f2012c2ed0576044c15d82ed004a03fc015803501021a1c341843d1d8d020615d80d705da03e47378e6d0b5608fc21b843d1ce639dc679883b0f760204154403581ae044c06380d50d0e038401a8b0e81c3112ca1340d59cde3b1c34180f8818f0f2c10893f3002a194406a83fb0d0e093474e402b887a00ac21b80c680570aec07f80d705da00ac070816501e203e47c1812d0ca103c60788161087a04d20a7c14f1e8a05847db414f829e05547ac40e18056059415d80ff01ae009417681670d0e04b415d80d705da194407080f5008e10dc7c9402b857603fc01282ed0226058c01541678d0e03e20b1c68702c500ae15d80ff01ae0bb4021802b02c70fec096c331014100ae01580dd09064e74096804700ce1d948ff81d301e310f4078412da04a05847bc40ff8576037c06e8077086e10f434e86970506031c9c9801b2bda0d6c0ff828d025a034a07ac02b1b561e5c11c40e19ede058480a40d59d560f6c0b18e7c818f090c01ad46d197500960b280c501be031c01a80250e8e033677f8fa702c2417a063c03505da0aec07f80e1018e0e9c1244035806a0aec06e8167018e0d6c18a860300361a5c9ce8243013632ea01ac2832945009617682bb0662005406f80c501ea05940b380c706b60c5406a8025006a4aec00d96250ce204cc0668e79048a3dd206ac0dd018a059419882bb02ce0d6c17680df01ea01dc00a80a5027a09ac0998e791ec208dc344843d01a9059615d82ed022503d6764902b02aa11fc07a8fd6818b0aec0624133860203e408ac2a1003d03fe17682bb01ae037c070811302ce031c1ef946f028503d6019811481c30cc4328835f034a06c206ac19920a612ec0b08f9a818b09b406b4093818a03d405980d5012603fc070817481ff0aec0bf409381fe1d8c926917901ea03840d180b301be037404981750576061417e84ab041e01d4374826500124bf41b490aa81c3038405940ff808e00a403380b281ab0354059847701c310f407a816481ab0314023802901ea02cc0a582bb01be0a140bf8cd901ba01543b285b3006e008c3be840b0616038409984990dd24c8407f800900d20af411588be818b03d40598edf0052028c06a91050b6605a418381b5081611dc142952902fe0e8406e80c5041e12e413290a526fa06aa0dac0b31dbe037c0498175030a05fc06e80c5041e12ac13290a50dd206ae02281e30011035676f80b3057603540bac60301ad03560b09042816706ac05981752b1200dc9dc81b5078e03520bac1b5078e07d40da81ab0166109c0ba92df05e23e444c0904302c202344ae896307aa155c36e9485055a21cc43a82b122ca204c4b585a72a6107d605981ab054600040fe8e0303e907f61e381b483eb06fc02741b5835602cc1518edf195e0ec40ba81b5037e07ae0278296837f0bcc14b80df0146129422c9384836b02cc0d58edf1dfe108c77c846312f9) (q (ReplayFast.packedGroup 6 0x22a002c02f0146002c22b80070042037c06e809b2602012406b869700fe11640c880051b42015c967821b042e32ec1a4836b269e045203fc00701be4c04010804901ae1a5c06e80a30002129409780811b42163a024c0df005e002c22b800701c2028c00080210092239c22c80ff01d6059a024c0dd004234a40b68004805f0004010819302e1001e03f8021009211dc2d9813700020a5c2fc81b7005e12940c992df02fe037c0038d2308b105fe2d9817e800f16cc09b8001052e17e40db84a5032600840248477080200bc257849925be037c22c837f06e2382465080071afe084417393f282ff037c04d959c809303740f5800101464e142d98137052e17e40db819325be037c0df8049085a05b602a8484826f0a5c000802101ae4b7c0c984a5026e01a400580a3270a037c22c818f0492121209bc001048e064c252800b02da12bc09b83cd070e0dc40df41378e8e49542f78137057e1a04050416d859e067a0adc21106c104e602083270445023601c808c8083010409c8fef078e3a5a09cc139008202c209cc0411ffe0e8c74b4041843e0bb401a8fc700820314136896512c626040c68984808310f47ff84371fde172417680351d2e0c9c0b6803b1fce04e422581a300820784792828902b6092c06f925d0221056e80286831bda1dec7e641398466102c7e685b91bda1a0c80241358cb225f2096c6870269030e01c8976813b02740618980813b003c0b88001005e12940c983c7013a0f145c48ca902b63ada04ec3c7081a00bc0078171000212c40968431013a072c163821d042e0f140bf8349062e0c5477b8139098e2b3a0bfc6e906d63bda0add20108b2037a017c5b3005e028c203402f801e05c400085b30bf206dc0c980df11ce063c04183e7005e0a0c03783c71921054614692ee81870f9c041409587220414546408f8686030c5468105075a0c1404780950d5a0a6453f4087856a021a082c6dd0faa07640a88ddc810f02445418a930122003c0438a8b037a01bc0de83ad001e466c1a18a02810f056c0bf83910122021c25b8a8c810f0d0c17483ad00020e840d38305010e1ab42f784b9020a0fcc5438897003e037c10a80dd00b20d820bfc001001e0ca20adc00f13b229fc19f86b5075a0c1454640c381860c946cf4061851201820a7c14f043105360a68fd50cfa3f620a6c6810d123fea0a5caf1095a2a0a0a4c42f25262bda08cc021001e046207cc0f913e100160c88005085a0ff209dc26306c104ae0b2825d09d904760a6814a820f013c0be40b5a4a600b2021d09d02d23dca01bc15b02aa05748134021806a00e4007831d006a037c0108037050a00e40078015014a04740504021806a000414280df0072003c01083f302760c72010c03500020a1406e832301be00e4007804302fe00cc010825f020e0b6402c89471ace02d418e402181be04ac6b38020825700d401c800f051209fa010c035008608ac01c80dd0152003ca0485b30306008437488bf029200248df86d1030a1a1c0f2812a830b1a1c8754183806a460a0a4c0dd015200e40078021117e142a021c035064608442d980010bf60d5c1a880dd00aa019406f811b065e00e4007827f0dd20a2421081d71ace0f6445f80090a1646fc36886870086434c8758ddb1d9a427c0e890ca823326144bf818d12f900d615d8035001e045a038c2c312d900e6038800f00720aec08bc3d512f901c601a8039807201c466340e781460fc2038c03900b74d141b04039801e00e402d83bb069e0c6c191818527ae0b4c2ef8247032a0fcc1fb811680b701c401c821f06b20c8c0c180e70232052480f805a81cf0d641918039043e003c073824724aa177c114813104ee446478083eb2251039e1ac81850306039c1f983f700b64f2408b40398dd20d3c9d7818503060e6c19093d7007101c62ee835900e2060a098d1f70cb2196c55b40c986ae0bc48c0408392fa04c458981b50332032426a808315da2c6c18483a70d660cbc55b8e4f162906d60cc81b5163606f458a41b582622c4a0ccc40f010607842a680c909aa066418489a7066a0cbc1d283bb0d5a06e45294199833204c41928273093e06d41a180c307322c520dacb5f188e094c62441318106013a064c21f010706d41418b15010606f4576408392fa2c4c14180c9162a066424f828905ea1b74b1284570106004457683ad0686021c2f78697026205da041c283019206d458a8199093e2bb4b128289067a139436e8559075a0d0c0418ab714a6007c14086ad01362b2c2588e348333003c4f440c98562003c0cc81d314d2032463941d383320e440078b15096e27a20dac2b11635032625b83911635016e15d83ab00b6032414483bf06da0f841cd814984e20a0c0fd405b8756260415d828306660614073814900b6084c47986710dba03dc89490fd0e0245120b7cf6502de3e5a0cec0091f463dd47b68f910d3e174c2d6836482c30a144da414d82aa053473f414b9d2a05847a8410d821a0aec17880fe821b06c40a5819d02864b7c21e8503095e04320d8cd6705da4c020cec14b2ace050a0c3c0a52b52482a0a5c037031e0a2406e807700aa12ec1f88e0d029603bc22c80a507ca4da20a5c373033900f60a58143007a061c0c983490436016c1008321028255c4119804905f5061e06f814b030d06ae1a4821a830f) (ReplayFast.packedGroup 6 0x8c0ae81531f8200bc1b08fbb0422011c07a8fb2805f00b400e802302ba00ac7e086870026037c06e80770006000402c843901a60b7413285a5268a4cec7da85c303020a92011c0df003a004c01681270066037403b802b00063a9c7418687005e0164069802301d20164001838126764774465817a805f0074009802d1d0602dc74f802b1d4e1a1c06f80dd00ee087c001800106c23a84108805109823a640b9823f061a1a4492981510ce205ec5d682df1a1900b600e80df01ba004c10f80030002008425d804d00aa0194101802f02d23a6c01e803b1d42118c0298ea902860e3492982ef005a12fc024403d803a004c02680df01ba12ec101802f02d20084001930b005a000421c86f71d4900be06e80df00ee000c03a801300ca12ec0158001004239ac7ab804501ea028c7aa85c10286056cadc95110692079a015c013204e037406f8e9d003a00dc0b484bb05c1007606e80a90026000c01080d7007a021a009c013003a04b4250401d8056089c00980dd01be01dc001801d02a2194c00082ed01061a740be86e9056200b445f851107224b34197889a8057004c06e80df00ee000c00e8151000206ac012401d81be00040628013000600bc21b80dd00ee00940cd8697003a4bbc0fc8226803b000c0008251035605ec7dd8fb702e63f0a009c43d0001002e1e481ad15160254102400780121a1c159400380160d7400183c9000e1d1c00a96250ce2031c0988012800f000c1e4800b072a000451a806106ba001c26a962500fa0ac400e802b008605241a1801f00be249424582b915cd017e31c8ab880871b7400e402ba8da002a00ec00b06ba0ac40018395000228d4030800709aa01f41b5834316520aac58e4003801628d403086e906ba589400e86710d1e0a0c45f802d001628d41ca800703460a240c780dd01be0fc42298003073e04741bd84b480070e540008025034601f401080a7000500760059625003a00ac1c481308057007400580012c4a03ec06f860308b61a5a00ec00b072a000451a80610dd2001c03e8021005622fc00e402b80160e540008a3500c21ba4003807d00420e240d28469003b03440164013801628d403086e906d6439a005c00b034a0cec009840f004211dc000807d01be0d7c00e8091009a352c1a980f907f605bc015401d80160cec009802103660fa4a73834d0211002e0498013003a06cc06e80df001612ec0d080bf0176000428f802108ee58940c78109028a03b4021802500e6017c33886e9019a0dac14e80a080bf1a6430982c8808701e412b400b802600740d980df000201f40058d672945002e1cf83c30042002c1ad8001003a1ba400981b301ba02fc06f84772c4a01f43388041027237dc16d8c87033e47ac021836b014205541724043914640cc6b490628017002c00ec021000201f41448093003a09fc06c80df00f64d140898df7008651c200ec0930039013603f80dc80870004010835b0c06037c6c78160803b0a2413f800100fa008467080a7020600841178ce100020d6c032860301be363c05240138102000400e802100fa035400980610dd2010c14182b106b61674328836b02ca43fa021c2fd0002004c030801d004a017c374802100fa044c06a8477009a02cc00a827100860d6c2ce813306d63e32059c6e90042000403e81130e8e069407c83fb08d23eb200ec0b30102004c00e80df014a000403e8d67051257bc38b919481670204009801d01be029402f8cfb111d024e05180608103039c06e4043831e0a2438785310042000403e811301de053a01dc0dd0106010c010803b00020fcc999814701ad010e01080d90076050c00083f306c24ccc059811b01c6020c0f680d704ca132c24f80430ca60844af08b19040600b470b8687038a06bc5af40438076020c00080650042035c06c814305de0fcc1b0933308961044401917901662c6428581e903e2084402180810d0e024a021c04303ed038e000803b07e6096201dc03b01b9024e1b0809300123e447ca89071ed900ee01084770076051c1b080d9004200040a18603069a05ac18e40b38166037402a83610b66000406c80212576050494d8307128e03bc9be84b88167036407080b301b9038601082490996050a059c0d901c20d84000808301660fdc06c802106420c7c109925326fa0c740e481ed238a16a49f940e18042050a059c0d900424c2a040c0d90042020498580b281b3000403e83950146251a059c0810042050c1a68081004203740a1834905de0d8400085fb0c06035c108803b00ca02cc0f68265171e19ac303831d002a05ac58c83f30d0e160c099819c8167020406e803b004200041b0860301ae17ec03285b306920c440f691c5052608b410f87470386127c0998e6a81030374010808301ae01fe0a3803b804200ec0e440578bae014c0f940498bae0c6201eca1119c500c60908206805f00041768d67004a00f408640118c060002005c001087a08cc10e4007818a0002002c1b106c100060058011000200140108477000e028c018840709ce02cc0bb400b8016001400380a307c6101c8de819a802300149008007043a002c018816b009e1d1c1a68468801700149008007005e000402481b30022002c051803101be037434b8407094a1844079853080930014900800701ca038c0ea869b05d2036410b828d01aa))) (q (ReplayFast.packedGroup 6 0x2e000828912d9002636e8004800f00044bf4005800a023401c8096800b1ba401c81431fb600142258007001202747f680b126ce027a004cfdb000e0a0c33b83c9070a180c403809f0f7e002c13282a6800f00044c286890d021a1c7fe900724360022002c03902861ba400280011fb63ff43448985013e0a0c4c0808d001609940038f09088e3f2c27282331fe9002e0008ffd0112033c2f182e2800f0004456801724be0b8a002c6e90072050c0028603013a1b6c7f64005800200e40a186e9130a01041388fdb0d021a1c80381c70011000e00082d112fd000600080210006004c00280d708ee007413583f3005500160008007000a0a0c3018106800b000c0098005015e001c00881ad011e0ac400540118006004c002814b015d00160008007000a0bb4027813f0d220d82003c0df000a04fc01980130022000c0108005000219c411b8015004a494c494814306d6001a00ac0130022000c0008015034e001409f83f3015e137433880dd051a08dc92980190d0e093c86990c3213a3b140ad8d01004d006600080130022000c0108005002a494c0d383f3015e137404d8a35219e00240638098802b004c00183928023001433884cb237e46e400880030042050c09e4011800a46f4338828f010a471c00093c90049001600180dd01be01dc00d80d300b2004400286970262037406f80770006006c069805900220d8400080c505da022c03a801900260084088802280230374001801b0116037c03b80750032004c0008021002a0074008830d00460bb408840118022006c098402382c605540ac401d8002008406b80c501210056000802102ea037406f80770006006c0698001003a0054ad483f3007d0056041800101ba037c03b80030036034c02c80750026005401482ed034e02ac231802c803b037c0018013003a026c1c9401d8026000c1c980dd01be01dc001801b011601d400c8013000200841f981a7022212240a7803102c5006e06f80dd0006000401080c1006e0f0400d801d09764aec0a082b7031200f42d985fb03f2544c45e821306de02e49f9951905cd007600d803701ba089445e401b806e037c000803b03f2544c45e822d003a1144165801b0b5e116c325401d803a00dc017802103f20f0445e837d065a0dbc01180011a8a035c0939339070e0c7201dc349006d008e00e803701ba030406f8023007a010c0008603041e00ea021c03700020d24012403d805e001401e4023878210848ee829106fa232a00ec0130006008406f8037062a00bc000801d018a127c03782ed015e008c08d803f031a08da01fc00104d600a200ec02f0002008400e803d02ea00bc06f80dd0976007401e80010c0600bc0108003002608dc037848309ca1a043439124807b004c00180210d2e066c0af4037807a00bc001803f1502004c0018021007a035c017803706ee127c00081a70aae13940a182370bde048c37084a305da02bc52b9192807f004c001802101ae08dc00981ad15ae047c06e80a90006000401081a70286139413a84a305da02ba01ec011006f00bc06e80c101be008401b86970d3600f422d8476807b0ac400080dd01be01dc009800304b20bb4043801d034e0f740908128806f000c01081430026035c01781a7046e018c0a6402f80420e9c14180d700d209c400980032792044c32880e1025500a60098003005100b600184e50106021c883812103b500ae134806e805302bc005814a8027004c017802d0056099401480030002008406e8ea91d4a5024750846302e6015c0288e9b26ba3a0a009c013027e00ce5c78004805f004c2f7802f000b001406f402f827e4d142f7802b0026000414a8059017a10dc12c801d006500b60148e9c805700a4009800101ba037c74e802b00b200fc75081731d5211ec002402b8006037451780de805300ac01480dd0026000c0008021281200f4060847b005e020c349821f009e031412a802c805f00ac06e803d018200bc01494090476010c01580dd002600f4060847b006e0004176802101ae00a400182550201010e01080d70006000402e80431f6d00de01080d7002600ac06e803d018211ec0178029281208ec0018001006e0c3402e804382e63eea01ec02b01ba004c06f80770006034c10480a308b62e3ca8980a48077000417683c10b5e0084a88829306fa08b4196864b0bb61b942168cf1191100ae017802901be037403b8013000200ac1b080591ace00ce1ee82ca805f037c009802f0362016a017c029004200bc06b802b041e054a015c02b002500be00980df0d2606c410f402d8202118c28240298052004a015c1b101bd00a606f81b10039008e001802102860f0495d91c5030d00761d0821f01ba037c03b800300ea015425d80210286116c6b384cb0782040c1d980650e421d1c1c691c50d2604ea009c013003a3a8c0118045008e40749a2903e80470074009802b1d46412c06f80dd00ee000c000802101ea404401184bb00ea050c7af826505de00a40fc806703de4072011c013003a3a8c01580010042008c03d81270896035c03586032091008e00e80131f7a00ac751904b0146170434380df01ba087c00180010042008c06b847707e6026c65d867f04aa0b6ca63402381be037403b800302a6082c0ad82db00b20e0492f81e701a654440bd401d8056004c000801d005a) (q (ReplayFast.packedGroup 5 0x25644ad87db01f9005600180010b462612009c001006a00141e4810e801f000401a8950800b000c0008985000a003c4c08013002a00d4176895d137e12b44c58179023606344de401580120db2009c0030002001400783d51379003e004836d00120004009838f05da02344c0962d003e00044c380030002139436e8985072e09f408293d7135d00161048005002a00044ba80090006000419d8039130a005c17a83791302003c65992dd279226ba00bc00300020cec01c898506f226040078cb300224f244d64015800226cc00a801113790056004800107160bd44ae898125ba26fa008c00100060f52002c0010022001408740138006000408b40118002030a007c03901b500361dc8001075a262a005c11b02f1000e000800d12ea0004001800f015a043c005898100221b9c4a84011800209844ae4003800202b44bb800900020f0c0d4811b1302000c004800113020f0c0d4811b067a0bd426a809d07525222005c0010016261a006c009000200341418309001607841748d4b001e0d54290835303760ebc11a400d80120004006833905de003c008847701960db426a86df130219fc04e86e9021e522407888750bde204c1a0811b061e0452008c001001a260409186e1001200044c08011039e139400182ed291202740ee401185d2000a006c00f13c60024008800d05ea001a006c0011302048c27286df013a00341a0401180024b744c0400b85ee00260008013002200644c28017001600e44be813500124eb400a804b05da01b40898faa801300041448019130a00240058039026a02340098011002e149428c827105e607040ca84e711ba0d34b1681570c920b5c22e40198026002c0568010802f004c0058671077a494c008834d0989004e0008980801300040048980800b0dac002400980160a240048013015a002a00ac00b011a1b7427281cc8027005408d8019002e385c009401785e6005a00cc001130a002c04682890cb2386c4c740178002002c01c8289024a3cb408d90631c2e56e44c78465208d0056000898500160234144801505e60104090898f0cb21b7405a9062802b002c0468e1b002700044c2800b011a0a244c786590dba139424a401180160a24004400b80020a244b680010016003c00886710512033c01a8981130a03dc4be8375009611c479c897b09b60fcc4bf40118002002c0078981002225dc4c2921f00261f946d3801f2a2e25d2009c00103150046000800b0512003c4c2803513020044120811b230601c2008c001032e02a4005897d001e26144bb8981023203244b98d31059a25d4221801e80170004144810f1302002c0008e1b12a1) (ReplayFast.packedGroup 2 0x18001032a00241b68005001a00440008981000e003c0018001130a25f432c827b05a2002c4ba4011800600041768116801b0004006801112f900360008005006a26040098015003e0bb41e4800d002e254c08583431326134c18240178002001401a898100264e3490f92671c36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38708 : (runProg 6 (evenMask 217) (s38708,get4 s38708 0) p38708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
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
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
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
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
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
  intro h8 h14 h40 h60 h63 h64 h68 h78 h80 h84 h88 h98 h103 h104 h107 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s38708 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,Z7388,(R u1 Z3 1)⟩,⟨(R u84 Z971 84),Z4930,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u98 Z1756 98),Z5613,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u84 Z2670 84),Z6582,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z244,(R Z3983 u8 8),Z7519,Z244⟩,⟨Z1174,(R (R Z5061 u14 14) u78 78),Z1174,Z1174⟩,⟨(R u40 (R Z2052 u8 8) 40),Z5864,(R u40 (R Z2052 u8 8) 40),(R u40 (R Z2052 u8 8) 40)⟩,⟨(R u40 Z2850 40),(R (R Z6763 u64 64) u68 68),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z488,Z4370,(R Z7732 u64 64),Z488⟩,⟨Z1378,(R (R Z5152 u14 14) u78 78),Z1378,Z1378⟩,⟨(R (R Z2291 u107 107) u124 124),Z6142,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨(R u60 Z3068 60),(R Z6879 u68 68),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z615 u68 68),(R (R (R (R Z4762 u8 8) u14 14) u78 78) u107 107),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u93 Z1495 93),(R Z5425 u107 107),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),Z6368,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3422,(R Z7234 u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R Z7421 u80 80),(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),(R Z4971 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R (R Z1817 u97 97) u103 103) u107 107),Z5665,(R (R (R Z1817 u97 97) u103 103) u107 107),(R (R (R Z1817 u97 97) u103 103) u107 107)⟩,⟨Z2750,Z6644,Z2750,Z2750⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4122 u14 14) u78 78),(R (R Z7577 u64 64) u88 88),(R Z295 u78 78)⟩,⟨Z1216,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1216,Z1216⟩,⟨Z2159,(R Z5994 u68 68),Z2159,Z2159⟩,⟨(R u113 Z2921 113),(R (R Z6784 u68 68) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z519,Z4450,Z7819,Z519⟩,⟨Z1406,(R (R Z5174 u14 14) u78 78),Z1406,Z1406⟩,⟨(R u109 Z2317 109),(R Z6188 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,(R Z7033 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z767,(R Z4814 u8 8),Z767,Z767⟩,⟨(R u93 Z1533 93),Z5469,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6404 u88 88),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3500,Z7283,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,(R Z7455 u80 80),(R u1 Z89 1)⟩,⟨Z1111,Z4997,Z1111,Z1111⟩,⟨(R u45 Z1873 45),(R Z5719 u107 107),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2777,Z6676,Z2777,Z2777⟩⟩,⟨⟨Z332,(R (R Z4162 u14 14) u78 78),(R Z7641 u88 88),Z332⟩,⟨Z1316,(R (R Z5113 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2198,(R (R Z6028 u64 64) u68 68),Z2198,Z2198⟩,⟨Z2982,(R (R Z6818 u68 68) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R Z560 u107 107),(R Z4634 u103 103),(R Z7847 u64 64),(R Z560 u107 107)⟩,⟨(R u60 Z1429 60),Z5226,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2356 109),(R Z6248 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3306,(R Z7172 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4860 u8 8) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),Z5528,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z6450 u88 88),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3555,(R Z7302 u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3873,(R Z7484 u80 80),(R Z139 u68 68)⟩,⟨Z1146,(R Z5029 u103 103),Z1146,Z1146⟩,⟨(R u40 Z1982 40),(R Z5766 u103 103),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u63 Z2804 63),(R Z6708 u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z406,Z4234,(R Z7680 u88 88),Z406⟩,⟨Z1353,(R (R (R Z5132 u14 14) u78 78) u107 107),Z1353,Z1353⟩,⟨Z2249,Z6084,Z2249,Z2249⟩,⟨(R u60 Z3009 60),(R Z6852 u68 68),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z576,(R Z4742 u8 8),Z576,Z576⟩,⟨(R u29 Z1470 29),Z5261,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6326 u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3339,(R Z7197 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z926,(R (R Z4909 u14 14) u78 78),Z926,Z926⟩,⟨(R (R Z1653 u80 80) u88 88),Z5568,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3596,Z7346,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3707,(R Z7394 u64 64),(R u1 Z12 1)⟩,⟨Z988,Z4952,Z988,Z988⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5620,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u49 Z2682 49),Z6590,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z3995 u8 8),Z7547,(R (R Z269 u8 8) u14 14)⟩,⟨Z1191,(R (R (R Z5065 u14 14) u78 78) u103 103),Z1191,Z1191⟩,⟨(R u40 (R Z2056 u8 8) 40),(R Z5960 u68 68),(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨(R u40 Z2859 40),(R Z6770 u68 68),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z500,Z4382,Z7780,Z500⟩,⟨Z1384,(R (R Z5158 u14 14) u78 78),Z1384,Z1384⟩,⟨(R u45 Z2298 45),Z6154,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6930,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4770 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),Z5434,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2497 49),Z6380,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3463,Z7243,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R (R Z7428 u80 80) u88 88),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),Z4977,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1825 40),Z5670,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2762,(R Z6652 u64 64),Z2762,Z2762⟩⟩,⟨⟨Z300,(R (R Z4135 u14 14) u78 78),(R Z7604 u64 64),Z300⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z5098 u14 14) u78 78),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u98 Z2170 98),(R Z6006 u68 68),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u113 Z2934 113),(R (R Z6789 u68 68) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z528,(R Z4490 u107 107),Z7828,Z528⟩,⟨Z1410,(R (R (R Z5181 u14 14) u78 78) u107 107),Z1410,Z1410⟩,⟨(R u109 Z2321 109),Z6214,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3205,(R Z7078 u80 80),Z3205,Z3205⟩⟩,⟨⟨(R Z773 u80 80),(R Z4822 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1555 29),Z5490,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),Z6426,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3506,Z7288,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3825,(R Z7468 u80 80),(R u1 Z99 1)⟩,⟨Z1120,Z5005,Z1120,Z1120⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z5726 u103 103) u107 107),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2782,Z6682,Z2782,Z2782⟩⟩,⟨⟨Z347,(R (R Z4170 u14 14) u78 78),(R Z7656 u88 88),Z347⟩,⟨Z1329,(R (R Z5118 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2210,(R Z6042 u80 80),Z2210,Z2210⟩,⟨Z2992,(R (R Z6824 u68 68) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R Z564 u107 107),Z4666,(R Z7851 u64 64),(R Z564 u107 107)⟩,⟨(R u84 Z1441 84),Z5230,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2361 109),Z6274,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7181,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4872 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,(R Z5536 u107 107),Z1606,Z1606⟩,⟨(R u49 Z2578 49),(R Z6468 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3566,(R Z7308 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3877,(R (R Z7488 u64 64) u80 80),(R Z165 u20 20)⟩,⟨Z1151,(R Z5034 u103 103),Z1151,Z1151⟩,⟨Z1996,Z5800,Z1996,Z1996⟩,⟨Z2820,(R Z6748 u68 68),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z440 65),Z4314,(R (R Z7684 u64 64) u88 88),(R u65 Z440 65)⟩,⟨Z1357,(R (R Z5138 u14 14) u78 78),Z1357,Z1357⟩,⟨Z2255,Z6092,Z2255,Z2255⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R Z6863 u68 68),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z580,(R Z4747 u8 8),Z580,Z580⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5271 u107 107),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u40 Z2446 40),(R Z6336 u80 80),(R u40 Z2446 40),(R u40 Z2446 40)⟩,⟨Z3355,(R (R Z7201 u64 64) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z936,(R (R (R Z4913 u14 14) u78 78) u103 103),Z936,Z936⟩,⟨(R (R Z1657 u80 80) u88 88),Z5588,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),Z6512,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3616,Z7363,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R Z7404 u80 80),(R u65 Z20 65)⟩,⟨(R u84 Z1030 84),Z4957,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1783,Z5634,Z1783,Z1783⟩,⟨(R u113 Z2719 113),(R Z6597 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z276,(R (R Z4050 u14 14) u78 78),Z7555,Z276⟩,⟨(R Z1195 u88 88),(R (R Z5069 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z5970 u68 68) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2871,(R Z6775 u68 68),Z2871,Z2871⟩⟩,⟨⟨(R Z507 u78 78),Z4407,Z7785,(R Z507 u78 78)⟩,⟨Z1392,(R (R Z5163 u14 14) u78 78),Z1392,Z1392⟩,⟨(R u45 Z2305 45),Z6164,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6947 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4777 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1504 29),Z5441,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2508 113),Z6388,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3471,Z7260,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z61 u34 34),Z3767,(R (R Z7432 u80 80) u88 88),(R Z61 u34 34)⟩,⟨Z1095,(R Z4983 u103 103),Z1095,Z1095⟩,⟨(R u40 Z1836 40),(R Z5682 u103 103),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2769,Z6660,Z2769,Z2769⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4146 u14 14) u78 78),Z7625,(R Z321 u8 8)⟩,⟨(R u93 Z1281 93),(R (R Z5104 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u98 Z2177 98),(R Z6014 u68 68),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u60 Z2957 60),(R (R Z6794 u68 68) u88 88),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z539,Z4507,Z7835,Z539⟩,⟨Z1414,Z5208,Z1414,Z1414⟩,⟨(R u109 Z2328 109),(R Z6232 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,(R Z7106 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z787,(R Z4836 u8 8),Z787,Z787⟩,⟨(R u29 Z1565 29),Z5514,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2550 113),Z6434,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3536,(R Z7292 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R (R Z7473 u64 64) u80 80),(R u1 Z103 1)⟩,⟨Z1138,Z5010,Z1138,Z1138⟩,⟨(R u98 Z1956 98),Z5733,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2786,Z6692,Z2786,Z2786⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4182 u14 14) u78 78),(R Z7669 u88 88),(R Z351 u103 103)⟩,⟨Z1336,(R (R Z5122 u14 14) u78 78),Z1336,Z1336⟩,⟨Z2214,(R Z6054 u88 88),Z2214,Z2214⟩,⟨(R Z2996 u124 124),(R Z6830 u68 68),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z568,(R (R (R Z4733 u8 8) u14 14) u78 78),Z568,Z568⟩,⟨(R u84 Z1447 84),(R Z5239 u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2384 45),Z6288,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3317,Z7186,Z3317,Z3317⟩⟩,⟨⟨(R Z905 u20 20),(R Z4887 u8 8),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1623,(R Z5545 u107 107),Z1623,Z1623⟩,⟨(R u49 Z2588 49),(R Z6476 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3578,(R Z7334 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3881,(R Z7505 u88 88),(R u1 Z195 1)⟩,⟨Z1158,(R Z5042 u107 107),Z1158,Z1158⟩,⟨(R u40 Z2033 40),(R (R Z5824 u103 103) u107 107),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6753 u68 68),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4330,Z7698,(R u65 Z452 65)⟩,⟨Z1363,(R (R (R Z5142 u14 14) u78 78) u107 107),Z1363,Z1363⟩,⟨(R u60 Z2261 60),Z6106,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3054 60),(R Z6869 u68 68),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z584,(R (R (R Z4754 u8 8) u14 14) u78 78),Z584,Z584⟩,⟨(R u93 Z1487 93),(R Z5288 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2458 u64 64),(R (R Z6346 u64 64) u80 80),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3368,(R Z7214 u64 64),Z3368,Z3368⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4917 u14 14) u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5593,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u60 Z2642 60),Z6525,(R u60 Z2642 60),(R u60 Z2642 60)⟩,⟨Z3620,Z7377,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,(R (R Z7410 u64 64) u80 80),(R u65 Z25 65)⟩,⟨(R u84 (R Z1039 u68 68) 84),Z4964,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R (R (R Z1812 u97 97) u103 103) u107 107),Z5658,(R (R (R Z1812 u97 97) u103 103) u107 107),(R (R (R Z1812 u97 97) u103 103) u107 107)⟩,⟨Z2734,Z6632,Z2734,Z2734⟩⟩,⟨⟨Z286,(R Z4090 u103 103),(R Z7563 u64 64),Z286⟩,⟨(R Z1199 u88 88),(R (R Z5090 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2136,(R Z5980 u68 68),Z2136,Z2136⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z6779 u68 68) u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z511 u78 78),Z4434,Z7792,(R Z511 u78 78)⟩,⟨Z1396,(R (R (R Z5168 u14 14) u78 78) u103 103),Z1396,Z1396⟩,⟨(R u109 Z2313 109),(R Z6174 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6975 u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z746,(R (R Z4805 u8 8) u103 103),Z746,Z746⟩,⟨(R u93 Z1527 93),Z5450,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2514 113),Z6396,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3491,Z7276,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R Z7441 u80 80),(R u65 Z69 65)⟩,⟨Z1102,Z4992,Z1102,Z1102⟩,⟨(R u98 Z1847 98),Z5708,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2773,Z6668,Z2773,Z2773⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4154 u14 14) u78 78),(R Z7632 u64 64),(R Z325 u8 8)⟩,⟨(R u93 Z1293 93),(R (R Z5108 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2185,(R Z6021 u68 68),Z2185,Z2185⟩,⟨(R u60 Z2962 60),(R (R Z6805 u64 64) u68 68),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z546,Z4606,Z7840,Z546⟩,⟨(R u60 Z1420 60),Z5217,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2332 45),Z6240,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7154,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4849 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5522,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6442,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3546,(R Z7296 u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R (R Z7478 u64 64) u80 80),(R u65 Z127 65)⟩,⟨(R Z1142 u88 88),(R Z5021 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u98 Z1968 98),(R Z5741 u107 107),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u63 Z2795 63),(R Z6698 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4218,(R Z7674 u88 88),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1345,(R (R Z5128 u14 14) u78 78),Z1345,Z1345⟩,⟨Z2244,Z6074,Z2244,Z2244⟩,⟨(R u60 Z3003 60),(R (R Z6838 u64 64) u68 68),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z572,(R Z4738 u8 8),Z572,Z572⟩,⟨(R u84 Z1456 84),Z5254,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6302 u80 80) u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3331,(R (R Z7190 u80 80) u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4904 u14 14) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1631 u64 64),(R Z5559 u103 103),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2602 113),(R Z6484 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3591,(R Z7339 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3885,(R Z7509 u88 88),(R u65 Z226 65)⟩,⟨Z1167,Z5049,Z1167,Z1167⟩,⟨(R u40 Z2041 40),Z5843,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u40 Z2843 40),(R Z6759 u68 68),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z475,(R Z4346 u107 107),Z7723,Z475⟩,⟨Z1374,(R (R Z5148 u14 14) u78 78),Z1374,Z1374⟩,⟨Z2281,(R Z6122 u88 88),Z2281,Z2281⟩,⟨(R u60 Z3061 60),(R Z6874 u68 68),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z601,(R (R (R Z4758 u8 8) u14 14) u78 78),Z601,Z601⟩,⟨(R u93 Z1491 93),(R Z5299 u107 107),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2484 u80 80),(R Z6354 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3382,(R Z7229 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u84 Z967 84),Z4925,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u98 Z1752 98),Z5603,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u84 Z2661 84),(R Z6532 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3647,Z7383,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,Z7390,(R u1 Z4 1)⟩,⟨(R u84 Z972 84),(R Z4931 u107 107),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5615,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u84 Z2673 84),Z6584,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z247,(R Z3990 u8 8),Z7520,Z247⟩,⟨Z1186,(R (R Z5062 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u40 (R Z2053 u8 8) 40),(R Z5954 u68 68),(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨(R u40 Z2852 40),(R (R Z6764 u68 68) u80 80),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z489,Z4374,Z7776,Z489⟩,⟨Z1380,(R (R Z5153 u14 14) u78 78),Z1380,Z1380⟩,⟨(R (R Z2292 u107 107) u124 124),Z6146,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨(R u60 Z3072 60),(R (R Z6880 u64 64) u68 68),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R (R Z4763 u8 8) u14 14) u78 78),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u93 Z1496 93),Z5426,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2491 49),Z6374,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3424,(R Z7235 u88 88),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3741,(R (R Z7422 u64 64) u80 80),(R (R u65 Z34 65) u97 97)⟩,⟨(R u29 Z1056 29),Z4972,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1818,(R Z5666 u107 107),Z1818,Z1818⟩,⟨Z2754,Z6645,Z2754,Z2754⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4123 u14 14) u78 78),Z7598,(R Z297 u78 78)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5095 u14 14) u78 78),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R Z2160 u34 34),(R Z5996 u68 68),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u113 Z2927 113),(R (R Z6786 u68 68) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z522,Z4454,Z7821,Z522⟩,⟨Z1407,(R (R Z5176 u14 14) u78 78),Z1407,Z1407⟩,⟨(R u109 Z2318 109),Z6198,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3197,Z7066,Z3197,Z3197⟩⟩,⟨⟨Z768,(R Z4816 u8 8),Z768,Z768⟩,⟨(R u93 Z1535 93),(R (R Z5482 u103 103) u107 107),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2522,Z6414,Z2522,Z2522⟩,⟨Z3501,Z7284,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R Z7456 u80 80),(R u1 Z90 1)⟩,⟨Z1114,Z5000,Z1114,Z1114⟩,⟨(R u45 Z1886 45),Z5720,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2778,Z6678,Z2778,Z2778⟩⟩,⟨⟨Z334,(R (R Z4163 u14 14) u78 78),(R Z7653 u88 88),Z334⟩,⟨Z1321,(R (R Z5115 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2199,Z6030,Z2199,Z2199⟩,⟨Z2989,(R (R Z6820 u68 68) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R Z561 u107 107),(R Z4642 u103 103),(R Z7848 u64 64),(R Z561 u107 107)⟩,⟨(R u60 Z1432 60),(R Z5227 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2357 109),Z6258,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3310,(R Z7173 u80 80),Z3310,Z3310⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4868 u8 8) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),Z5533,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2575,(R Z6458 u88 88),Z2575,Z2575⟩,⟨Z3559,(R Z7303 u80 80),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3874,(R (R Z7485 u64 64) u80 80),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1147 u88 88),(R (R Z5030 u103 103) u107 107),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 Z1983 40),Z5772,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z2807 63),(R Z6709 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4238,(R (R Z7681 u64 64) u88 88),(R u1 Z408 1)⟩,⟨Z1354,(R (R Z5133 u14 14) u78 78),Z1354,Z1354⟩,⟨(R u60 Z2250 60),Z6086,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u63 Z3018 63),(R Z6853 u68 68),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z577,(R (R Z4743 u8 8) u103 103),Z577,Z577⟩,⟨(R u29 Z1473 29),Z5264,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2412 109),(R Z6328 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3351,(R Z7198 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z927,(R (R Z4910 u14 14) u78 78),Z927,Z927⟩,⟨(R Z1654 u88 88),(R Z5572 u107 107),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2613 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3613,Z7349,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,Z7395,(R u1 Z13 1)⟩,⟨(R u84 Z1017 84),Z4953,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z5627 u103 103),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2708 113),Z6592,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z270 u8 8),(R Z3999 u8 8),Z7550,(R Z270 u8 8)⟩,⟨Z1192,(R (R Z5066 u14 14) u78 78),Z1192,Z1192⟩,⟨(R u45 Z2084 45),(R Z5962 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2862 u64 64),(R Z6772 u68 68),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z501,(R Z4390 u103 103),(R Z7781 u64 64),Z501⟩,⟨Z1385,(R (R (R Z5159 u14 14) u78 78) u107 107),Z1385,Z1385⟩,⟨(R u45 Z2299 45),Z6156,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z6934 u80 80) u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4773 u8 8),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1500,(R Z5437 u107 107),Z1500,Z1500⟩,⟨(R u49 Z2505 49),Z6382,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,Z7245,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R (R Z7429 u80 80) u88 88),(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),Z4979,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1827,(R Z5674 u107 107),Z1827,Z1827⟩,⟨Z2763,Z6654,Z2763,Z2763⟩⟩,⟨⟨Z314,(R (R Z4138 u14 14) u78 78),Z7613,Z314⟩,⟨Z1254,(R (R Z5100 u14 14) u78 78),Z1254,Z1254⟩,⟨(R u98 Z2171 98),(R Z6008 u68 68),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2942,(R (R Z6790 u68 68) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z531,Z4494,(R Z7829 u64 64),Z531⟩,⟨Z1411,(R (R Z5183 u14 14) u78 78),Z1411,Z1411⟩,⟨(R u109 Z2324 109),Z6218,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3206,(R Z7080 u80 80),Z3206,Z3206⟩⟩,⟨⟨(R Z774 u80 80),(R Z4824 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5494 u107 107),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2529 49),Z6428,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3527,(R Z7289 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,(R Z7469 u80 80),(R u1 Z100 1)⟩,⟨Z1127,(R Z5006 u107 107),Z1127,Z1127⟩,⟨Z1924,(R Z5727 u103 103),Z1924,Z1924⟩,⟨Z2783,Z6684,Z2783,Z2783⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4171 u14 14) u78 78),(R Z7658 u88 88),(R Z348 u103 103)⟩,⟨Z1330,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1330,Z1330⟩,⟨Z2211,Z6046,Z2211,Z2211⟩,⟨(R Z2993 u124 124),(R (R Z6825 u68 68) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z565,(R Z4679 u107 107),(R Z7852 u64 64),Z565⟩,⟨Z1442,Z5231,Z1442,Z1442⟩,⟨(R u109 Z2363 109),Z6278,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3314 u127 127),Z7183,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z883,(R Z4874 u8 8),Z883,Z883⟩,⟨Z1611,Z5538,Z1611,Z1611⟩,⟨(R u49 Z2579 49),(R Z6470 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3572,Z7318,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3878,(R Z7489 u88 88),(R (R Z166 u8 8) u20 20)⟩,⟨Z1153,(R Z5036 u107 107),Z1153,Z1153⟩,⟨Z2003,(R (R Z5817 u103 103) u107 107),Z2003,Z2003⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z6749 u68 68) u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4318,(R Z7685 u88 88),(R u65 Z441 65)⟩,⟨Z1358,(R (R Z5139 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u60 Z2256 60),Z6094,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3049 u107 107) u124 124),(R Z6864 u68 68),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨Z581,(R Z4749 u8 8),Z581,Z581⟩,⟨(R u93 Z1484 93),Z5273,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2448,(R Z6341 u80 80),Z2448,Z2448⟩,⟨Z3357,(R Z7203 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z953,(R (R Z4914 u14 14) u78 78),Z953,Z953⟩,⟨(R (R Z1658 u80 80) u88 88),Z5589,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),Z6514,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3617,Z7364,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R Z7406 u80 80),(R u65 Z21 65)⟩,⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R Z4960 u107 107),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1787,Z5645,Z1787,Z1787⟩,⟨(R u113 Z2720 113),(R Z6598 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z277,Z4065,(R Z7556 u64 64),Z277⟩,⟨(R Z1196 u88 88),(R (R Z5071 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2116 109),(R Z5974 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2877,(R Z6776 u68 68),Z2877,Z2877⟩⟩,⟨⟨(R Z508 u78 78),Z4414,(R Z7786 u64 64),(R Z508 u78 78)⟩,⟨Z1393,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1393,Z1393⟩,⟨(R u45 Z2306 45),(R Z6166 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6950,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4782 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),Z5443,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),Z6390,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3473,Z7262,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3771,(R (R (R Z7433 u64 64) u80 80) u88 88),(R u65 Z66 65)⟩,⟨Z1096,Z4984,Z1096,Z1096⟩,⟨(R u40 Z1837 40),(R Z5693 u107 107),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2770,Z6662,Z2770,Z2770⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4147 u14 14) u78 78),(R Z7629 u64 64),(R Z322 u8 8)⟩,⟨(R u93 Z1286 93),(R (R Z5105 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2178,(R Z6016 u68 68),Z2178,Z2178⟩,⟨(R u60 Z2958 60),(R Z6797 u68 68),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z541,Z4538,(R Z7836 u64 64),Z541⟩,⟨Z1416,Z5211,Z1416,Z1416⟩,⟨Z2329,(R Z6234 u80 80),Z2329,Z2329⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7117 u64 64) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z796,(R Z4838 u8 8),Z796,Z796⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5516,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6436,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3540,(R Z7293 u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R Z7474 u80 80),(R u1 Z104 1)⟩,⟨Z1139,(R Z5013 u103 103),Z1139,Z1139⟩,⟨(R u98 Z1957 98),Z5734,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2787,Z6693,Z2787,Z2787⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4183 u14 14) u78 78),(R Z7671 u88 88),(R Z352 u103 103)⟩,⟨Z1337,(R (R Z5123 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2215,Z6058,Z2215,Z2215⟩,⟨(R Z2998 u124 124),(R Z6832 u68 68),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z569,(R Z4734 u8 8),Z569,Z569⟩,⟨(R u84 Z1450 84),Z5242,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6294 u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3319,(R Z7187 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4890 u8 8) u107 107),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1628 u64 64),Z5546,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2589 49),(R Z6478 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3579,(R Z7336 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3882,(R Z7506 u88 88),(R u1 Z206 1)⟩,⟨Z1160,(R Z5043 u107 107),Z1160,Z1160⟩,⟨(R u40 Z2035 40),(R (R Z5826 u103 103) u107 107),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6755 u68 68),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z455,Z4334,(R Z7704 u64 64),Z455⟩,⟨Z1368,(R (R Z5143 u14 14) u78 78),Z1368,Z1368⟩,⟨(R u60 Z2262 60),Z6114,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3055 60),(R Z6870 u68 68),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z585,(R (R (R Z4755 u8 8) u14 14) u78 78),Z585,Z585⟩,⟨(R u93 Z1488 93),(R Z5290 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2467,(R (R Z6348 u64 64) u80 80),Z2467,Z2467⟩,⟨Z3370,(R Z7215 u88 88),Z3370,Z3370⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4919 u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u98 Z1749 98),Z5594,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u60 Z2645 60),Z6526,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3642,Z7379,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R (R Z7411 u80 80) u88 88),(R u65 Z26 65)⟩,⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),Z4968,(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨(R (R (R Z1813 u97 97) u103 103) u107 107),Z5659,(R (R (R Z1813 u97 97) u103 103) u107 107),(R (R (R Z1813 u97 97) u103 103) u107 107)⟩,⟨Z2743,Z6634,Z2743,Z2743⟩⟩,⟨⟨Z289,Z4095,(R Z7565 u64 64),Z289⟩,⟨Z1203,(R (R Z5091 u14 14) u78 78),Z1203,Z1203⟩,⟨Z2152,(R (R Z5982 u68 68) u88 88),Z2152,Z2152⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z6780 u68 68) u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z512,(R Z4438 u103 103),(R Z7793 u64 64),Z512⟩,⟨Z1400,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1400,Z1400⟩,⟨(R u109 Z2314 109),Z6178,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7004,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z747,(R Z4808 u8 8),Z747,Z747⟩,⟨(R u93 Z1528 93),(R Z5458 u107 107),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),(R Z6398 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3493,Z7278,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3795,(R Z7442 u80 80),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1106,Z4993,Z1106,Z1106⟩,⟨Z1852,(R Z5709 u103 103),Z1852,Z1852⟩,⟨Z2774,(R Z6670 u64 64),Z2774,Z2774⟩⟩,⟨⟨Z328,(R (R Z4155 u14 14) u78 78),(R Z7636 u88 88),Z328⟩,⟨(R u93 Z1299 93),(R (R (R Z5109 u14 14) u78 78) u107 107),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2191,(R Z6022 u68 68),Z2191,Z2191⟩,⟨Z2965,(R (R Z6806 u68 68) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z550,Z4614,Z7844,Z550⟩,⟨(R u60 Z1423 60),Z5218,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2334 45),Z6242,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7156,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4850 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5524 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2555 113),Z6444,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3547,(R Z7298 u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R Z7479 u80 80),(R u65 Z128 65)⟩,⟨(R Z1143 u88 88),(R Z5023 u107 107),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u98 Z1969 98),Z5743,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u63 Z2796 63),(R Z6700 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4222 u103 103),(R Z7676 u88 88),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1347,(R (R Z5129 u14 14) u78 78),Z1347,Z1347⟩,⟨(R u60 Z2245 60),Z6078,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z6849 u68 68),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z573,(R Z4739 u8 8),Z573,Z573⟩,⟨(R Z1462 u124 124),Z5256,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2395 45),(R (R Z6304 u80 80) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3333,(R Z7191 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4906 u14 14) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1632 u64 64),(R (R Z5560 u103 103) u107 107),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2603 113),(R Z6485 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3593,(R Z7341 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3886,(R Z7510 u88 88),(R u65 Z227 65)⟩,⟨Z1169,(R (R Z5058 u14 14) u78 78),Z1169,Z1169⟩,⟨(R u40 Z2042 40),Z5845,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2844,(R Z6760 u68 68),Z2844,Z2844⟩⟩,⟨⟨Z479,Z4350,Z7725,Z479⟩,⟨Z1375,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1375,Z1375⟩,⟨Z2283,(R Z6124 u88 88),Z2283,Z2283⟩,⟨(R u60 Z3062 60),(R Z6875 u68 68),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z607,(R (R (R Z4759 u8 8) u14 14) u78 78),Z607,Z607⟩,⟨(R u93 Z1492 93),Z5419,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6356 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3385,(R Z7231 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u84 Z968 84),Z4926,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u98 Z1753 98),Z5606,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u84 Z2664 84),Z6574,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3649,Z7384,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,(R Z7391 u64 64),(R u1 Z8 1)⟩,⟨Z979,Z4932,Z979,Z979⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5618,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R Z2675 u124 124),Z6586,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z266,(R Z3991 u8 8),Z7532,Z266⟩,⟨Z1187,(R (R Z5063 u14 14) u78 78),Z1187,Z1187⟩,⟨(R u40 (R Z2054 u8 8) 40),(R Z5956 u68 68),(R u40 (R Z2054 u8 8) 40),(R u40 (R Z2054 u8 8) 40)⟩,⟨Z2853,(R Z6766 u68 68),Z2853,Z2853⟩⟩,⟨⟨Z495,Z4375,Z7777,Z495⟩,⟨Z1382,(R (R Z5155 u14 14) u78 78),Z1382,Z1382⟩,⟨(R (R Z2293 u107 107) u124 124),Z6148,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z6882 u64 64) u68 68),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R (R (R Z4764 u8 8) u14 14) u78 78),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u93 Z1497 93),Z5427,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2492 49),Z6376,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3427,(R (R Z7237 u64 64) u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R (R Z7425 u80 80) u88 88),Z35⟩,⟨(R u93 Z1070 93),(R Z4973 u107 107),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1823 40),Z5667,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2756,Z6646,Z2756,Z2756⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4130 u14 14) u78 78),Z7600,(R Z298 u78 78)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R (R Z5096 u14 14) u78 78) u107 107),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u98 Z2164 98),(R Z6002 u68 68),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u113 Z2928 113),(R (R Z6787 u68 68) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z524,Z4462,Z7823,Z524⟩,⟨Z1408,(R (R (R Z5178 u14 14) u78 78) u107 107),Z1408,Z1408⟩,⟨(R u109 Z2319 109),Z6210,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3198,(R Z7067 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4818 u8 8) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1553,(R Z5484 u103 103),Z1553,Z1553⟩,⟨(R u49 Z2523 49),Z6416,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3503,Z7285,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,(R Z7459 u80 80),(R u1 Z91 1)⟩,⟨Z1117,Z5003,Z1117,Z1117⟩,⟨(R u109 Z1905 109),Z5721,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,Z6680,Z2780,Z2780⟩⟩,⟨⟨Z340,(R (R (R Z4166 u14 14) u78 78) u107 107),(R Z7654 u88 88),Z340⟩,⟨Z1322,(R (R Z5116 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2204,Z6034,Z2204,Z2204⟩,⟨Z2990,(R (R Z6822 u68 68) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R Z562 u107 107),(R Z4643 u103 103),Z7849,(R Z562 u107 107)⟩,⟨(R Z1434 u20 20),Z5228,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2358 109),Z6270,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7176 u88 88),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4869 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5534 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2576 49),(R Z6460 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3563,(R Z7305 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3875,(R Z7486 u80 80),(R Z163 u8 8)⟩,⟨Z1148,(R Z5031 u103 103),Z1148,Z1148⟩,⟨(R u40 Z1984 40),(R Z5774 u107 107),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2810,(R Z6712 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u1 Z420 1),Z4239,(R Z7682 u88 88),(R u1 Z420 1)⟩,⟨Z1355,(R (R Z5134 u14 14) u78 78),Z1355,Z1355⟩,⟨(R u60 Z2252 60),Z6088,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),(R Z6854 u68 68),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z578,(R Z4744 u8 8),Z578,Z578⟩,⟨(R u29 Z1475 29),Z5266,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R Z2433 u103 103) u107 107) u127 127),(R Z6330 u80 80),(R (R (R Z2433 u103 103) u107 107) u127 127),(R (R (R Z2433 u103 103) u107 107) u127 127)⟩,⟨Z3352,(R Z7199 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z928,(R (R Z4911 u14 14) u78 78),Z928,Z928⟩,⟨(R Z1655 u80 80),(R Z5573 u107 107),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2614 113),Z6498,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3614,Z7351,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R Z7397 u64 64),(R u1 Z18 1)⟩,⟨(R u84 Z1019 84),Z4955,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1765,(R Z5628 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2713 113),Z6594,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z4003 u8 8),Z7552,(R (R Z271 u8 8) u14 14)⟩,⟨Z1193,(R (R (R Z5067 u14 14) u78 78) u107 107),Z1193,Z1193⟩,⟨(R u45 Z2095 45),(R Z5966 u68 68),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2867,(R Z6773 u68 68),Z2867,Z2867⟩⟩,⟨⟨Z505,Z4402,Z7782,Z505⟩,⟨Z1388,(R (R Z5160 u14 14) u78 78),Z1388,Z1388⟩,⟨(R u45 Z2301 45),Z6158,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6944 u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4774 u8 8),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1501 29),Z5438,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),Z6384,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3469,Z7246,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R (R Z7430 u80 80) u88 88),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),Z4980,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,(R Z5680 u103 103),Z1828,Z1828⟩,⟨Z2764,Z6656,Z2764,Z2764⟩⟩,⟨⟨Z317,(R (R Z4142 u14 14) u78 78),(R Z7617 u64 64),Z317⟩,⟨(R u29 Z1255 29),(R (R Z5102 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2175,(R Z6010 u68 68),Z2175,Z2175⟩,⟨Z2946,(R (R Z6791 u68 68) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z533,Z4498,(R Z7832 u64 64),Z533⟩,⟨Z1412,(R (R Z5185 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u109 Z2325 109),Z6220,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3207,(R (R Z7081 u64 64) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z783,(R (R Z4830 u8 8) u103 103),Z783,Z783⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5495 u107 107),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2531 49),Z6430,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3528,Z7290,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,(R Z7470 u80 80),(R u1 Z101 1)⟩,⟨Z1128,Z5007,Z1128,Z1128⟩,⟨(R u40 Z1940 40),(R Z5728 u103 103),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2784,(R Z6688 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4174 u14 14) u78 78),(R (R Z7659 u64 64) u88 88),(R Z349 u103 103)⟩,⟨Z1331,(R (R Z5120 u14 14) u78 78),Z1331,Z1331⟩,⟨Z2212,Z6048,Z2212,Z2212⟩,⟨(R Z2994 u124 124),(R (R Z6827 u68 68) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z566,Z4702,Z566,Z566⟩,⟨(R u84 Z1444 84),Z5233,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2382,Z6280,Z2382,Z2382⟩,⟨(R (R Z3315 u124 124) u127 127),Z7184,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z900,(R (R Z4876 u8 8) u103 103),Z900,Z900⟩,⟨Z1612,(R Z5543 u103 103),Z1612,Z1612⟩,⟨(R u49 Z2586 49),(R Z6472 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3574,(R Z7319 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3879,(R Z7501 u88 88),(R (R Z167 u8 8) u20 20)⟩,⟨Z1154,Z5037,Z1154,Z1154⟩,⟨(R u40 Z2031 40),(R Z5821 u103 103),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R Z2835 u127 127),(R Z6750 u68 68),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4322,(R (R Z7686 u64 64) u88 88),(R u65 Z446 65)⟩,⟨Z1359,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1359,Z1359⟩,⟨(R u60 Z2258 60),Z6096,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R Z6865 u68 68),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z582,(R (R (R Z4751 u8 8) u14 14) u78 78),Z582,Z582⟩,⟨(R u93 Z1485 93),(R (R Z5286 u103 103) u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u40 Z2450 40),(R Z6342 u80 80),(R u40 Z2450 40),(R u40 Z2450 40)⟩,⟨Z3359,Z7210,Z3359,Z3359⟩⟩,⟨⟨Z954,(R (R (R Z4915 u14 14) u78 78) u107 107),Z954,Z954⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5590 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2626,Z6522,Z2626,Z2626⟩,⟨Z3618,Z7368,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R Z7408 u80 80),(R u65 Z22 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4961,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1788,Z5654,Z1788,Z1788⟩,⟨(R u113 Z2726 113),(R Z6600 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z283,Z4070,Z7559,Z283⟩,⟨(R Z1197 u88 88),(R (R Z5088 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2128 109),(R Z5976 u68 68),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2888 u88 88),(R Z6777 u68 68),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z509,Z4415,Z7789,Z509⟩,⟨Z1394,(R (R (R (R Z5166 u14 14) u78 78) u103 103) u107 107),Z1394,Z1394⟩,⟨(R u45 Z2310 45),Z6170,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3158,Z6952,Z3158,Z3158⟩⟩,⟨⟨Z724,(R Z4801 u8 8),Z724,Z724⟩,⟨(R u29 Z1507 29),(R Z5448 u107 107),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),Z6392,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3488,Z7273,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R Z7437 u80 80),(R u65 Z67 65)⟩,⟨Z1099,Z4986,Z1099,Z1099⟩,⟨Z1838,(R Z5694 u107 107),Z1838,Z1838⟩,⟨Z2771,Z6664,Z2771,Z2771⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4150 u14 14) u78 78),Z7630,(R Z323 u8 8)⟩,⟨(R u93 Z1287 93),(R (R Z5106 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u98 Z2180 98),(R Z6018 u68 68),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u60 Z2959 60),(R Z6799 u68 68),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z543,(R Z4558 u103 103),Z7838,Z543⟩,⟨(R u60 Z1417 60),Z5215,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2330 45),(R Z6236 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7127 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z4839 u8 8),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u29 Z1567 29),Z5517,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2552 113),Z6438,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3542,(R Z7294 u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3859,(R Z7475 u80 80),(R u65 Z125 65)⟩,⟨Z1140,(R Z5015 u107 107),Z1140,Z1140⟩,⟨Z1960,(R Z5738 u107 107),Z1960,Z1960⟩,⟨(R u63 Z2789 63),Z6694,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4202,(R (R Z7672 u64 64) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1342,(R (R Z5125 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2242,Z6066,Z2242,Z2242⟩,⟨Z2999,(R Z6834 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z570,(R Z4736 u8 8),Z570,Z570⟩,⟨Z1451,Z5248,Z1451,Z1451⟩,⟨(R u45 Z2386 45),(R Z6298 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3320,(R Z7188 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z907 u20 20),(R Z4894 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1629 u64 64),Z5547,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2590 49),(R Z6480 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3585,(R Z7337 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z218,Z3883,(R Z7507 u88 88),Z218⟩,⟨Z1161,(R Z5045 u107 107),Z1161,Z1161⟩,⟨(R u40 Z2036 40),(R Z5838 u107 107),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6757 u68 68),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z459,(R Z4338 u103 103),Z7714,Z459⟩,⟨Z1369,(R (R Z5144 u14 14) u78 78),Z1369,Z1369⟩,⟨Z2264,Z6116,Z2264,Z2264⟩,⟨(R u60 Z3056 60),(R Z6871 u68 68),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z594,(R (R (R Z4756 u8 8) u14 14) u78 78),Z594,Z594⟩,⟨(R u93 Z1489 93),(R Z5292 u107 107),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2473,Z6350,Z2473,Z2473⟩,⟨Z3373,Z7222,Z3373,Z3373⟩⟩,⟨⟨(R Z960 u20 20),Z4922,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u98 Z1750 98),Z5596,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R Z2651 u20 20),Z6528,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3644,Z7381,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,(R Z7416 u80 80),(R u65 Z28 65)⟩,⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),Z4969,(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5661,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2748,Z6636,Z2748,Z2748⟩⟩,⟨⟨Z292,(R Z4099 u107 107),(R Z7571 u88 88),Z292⟩,⟨Z1205,(R (R Z5092 u14 14) u78 78),Z1205,Z1205⟩,⟨(R Z2157 u34 34),(R (R Z5984 u68 68) u88 88),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R (R Z6781 u68 68) u80 80) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z513,Z4442,(R Z7796 u64 64),Z513⟩,⟨Z1403,(R (R (R Z5172 u14 14) u78 78) u107 107),Z1403,Z1403⟩,⟨(R u109 Z2315 109),Z6184,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7017,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z748,(R Z4809 u8 8),Z748,Z748⟩,⟨(R u93 Z1530 93),Z5459,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2517 113),(R Z6400 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3495,Z7279,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3799,(R (R Z7443 u64 64) u80 80),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1107,(R Z4994 u103 103),Z1107,Z1107⟩,⟨(R u98 Z1858 98),(R Z5711 u107 107),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2775,(R Z6672 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z329,(R (R (R Z4158 u14 14) u78 78) u103 103),(R Z7639 u88 88),Z329⟩,⟨Z1307,(R (R Z5110 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2194,(R Z6024 u68 68),Z2194,Z2194⟩,⟨Z2978,(R Z6809 u68 68),Z2978,Z2978⟩⟩,⟨⟨Z555,(R Z4623 u103 103),(R Z7845 u64 64),Z555⟩,⟨Z1425,Z5223,Z1425,Z1425⟩,⟨(R u45 Z2335 45),Z6244,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3304,Z7165,Z3304,Z3304⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4851 u8 8) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5526 u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6446 u64 64),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3550,(R Z7300 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R Z7481 u80 80),(R u65 Z129 65)⟩,⟨(R Z1144 u88 88),Z5025,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1974 u104 104),(R Z5763 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2797,Z6702,Z2797,Z2797⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R Z4223 u103 103),(R (R Z7677 u64 64) u88 88),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1348,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1348,Z1348⟩,⟨Z2246,Z6080,Z2246,Z2246⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6850 u68 68),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z574,(R Z4740 u8 8),Z574,Z574⟩,⟨(R u29 Z1468 29),Z5259,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6314 u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3334,(R Z7193 u80 80),Z3334,Z3334⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4907 u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1639,(R Z5561 u103 103),Z1639,Z1639⟩,⟨(R u113 Z2604 113),(R Z6486 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3594,(R (R Z7342 u64 64) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z3978 u8 8) u14 14) u78 78),(R (R Z7511 u64 64) u88 88),(R u65 Z232 65)⟩,⟨Z1170,(R (R Z5059 u14 14) u78 78),Z1170,Z1170⟩,⟨(R u40 Z2044 40),Z5848,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u40 Z2846 40),(R Z6761 u68 68),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R Z480 u14 14),Z4354,Z7728,(R Z480 u14 14)⟩,⟨Z1376,(R (R Z5150 u14 14) u78 78),Z1376,Z1376⟩,⟨Z2286,Z6126,Z2286,Z2286⟩,⟨(R u60 Z3066 60),(R Z6876 u68 68),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R (R (R Z4760 u8 8) u14 14) u78 78) u103 103),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1493 93),Z5421,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6358,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3413,(R Z7232 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u84 Z969 84),Z4928,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u98 Z1754 98),(R Z5609 u103 103),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2666,Z6578,Z2666,Z2666⟩,⟨Z3651,Z7386,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3696,Z7393,(R u1 Z9 1)⟩,⟨Z980,Z4935,Z980,Z980⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5619 u107 107),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2681,Z6588,Z2681,Z2681⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z3994 u8 8),Z7534,(R (R Z268 u8 8) u14 14)⟩,⟨Z1190,(R (R Z5064 u14 14) u78 78),Z1190,Z1190⟩,⟨(R u40 (R Z2055 u8 8) 40),(R Z5958 u68 68),(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,⟨(R u40 Z2856 40),(R (R Z6767 u68 68) u88 88),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z499,Z4378,Z7778,Z499⟩,⟨Z1383,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1383,Z1383⟩,⟨(R u45 Z2297 45),Z6150,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z6883 u64 64) u68 68),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z618,(R (R (R Z4766 u8 8) u14 14) u78 78),Z618,Z618⟩,⟨(R u93 Z1498 93),Z5432,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2495 49),Z6378,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3460,Z7241,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R (R Z7427 u80 80) u88 88),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),Z4974,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1824 40),Z5668,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2757,Z6648,Z2757,Z2757⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4134 u14 14) u78 78),Z7601,(R Z299 u78 78)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z5097 u14 14) u78 78),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2166,(R Z6004 u68 68),Z2166,Z2166⟩,⟨(R u113 Z2933 113),(R (R Z6788 u68 68) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z525,(R Z4482 u103 103),Z7825,Z525⟩,⟨Z1409,(R (R (R Z5179 u14 14) u78 78) u107 107),Z1409,Z1409⟩,⟨(R u109 Z2320 109),Z6212,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3199,(R (R Z7070 u80 80) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4820 u8 8) u107 107),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1554 29),Z5489,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),Z6424,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3505,(R Z7286 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R (R Z7460 u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z1119,(R Z5004 u103 103),Z1119,Z1119⟩,⟨(R u109 Z1906 109),(R Z5725 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2781,Z6681,Z2781,Z2781⟩⟩,⟨⟨Z343,(R (R (R Z4167 u14 14) u78 78) u107 107),(R Z7655 u88 88),Z343⟩,⟨Z1327,(R (R Z5117 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2209,Z6038,Z2209,Z2209⟩,⟨Z2991,(R (R Z6823 u68 68) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R Z563 u107 107),(R Z4651 u107 107),(R Z7850 u64 64),(R Z563 u107 107)⟩,⟨Z1440,(R Z5229 u107 107),Z1440,Z1440⟩,⟨(R u109 Z2360 109),Z6272,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7179,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4871 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1604 u127 127),Z5535,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2577 49),(R Z6466 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3564,(R (R Z7306 u64 64) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3876,(R (R Z7487 u64 64) u80 80),(R (R Z164 u8 8) u20 20)⟩,⟨Z1149,(R Z5032 u103 103),Z1149,Z1149⟩,⟨(R u40 Z1987 40),Z5784,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2817,(R Z6735 u68 68),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z434 65),Z4246,(R Z7683 u88 88),(R u65 Z434 65)⟩,⟨Z1356,(R (R Z5136 u14 14) u78 78),Z1356,Z1356⟩,⟨(R u60 Z2254 60),Z6090,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6855 u64 64) u68 68),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z579,(R (R Z4745 u8 8) u107 107),Z579,Z579⟩,⟨(R u29 Z1477 29),(R Z5269 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,(R Z6334 u80 80),Z2435,Z2435⟩,⟨Z3353,(R Z7200 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z934,(R (R Z4912 u14 14) u78 78),Z934,Z934⟩,⟨(R (R Z1656 u80 80) u88 88),Z5587,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),Z6508,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3615,(R Z7352 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R (R Z7399 u80 80) u88 88),(R u65 Z19 65)⟩,⟨(R u84 Z1024 84),Z4956,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1770,Z5633,Z1770,Z1770⟩,⟨(R u113 Z2714 113),Z6596,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4027 u8 8) u107 107),Z7553,(R (R Z273 u8 8) u14 14)⟩,⟨Z1194,(R (R Z5068 u14 14) u78 78),Z1194,Z1194⟩,⟨(R u45 Z2096 45),(R Z5968 u68 68),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2868,(R Z6774 u68 68),Z2868,Z2868⟩⟩,⟨⟨(R Z506 u78 78),Z4406,Z7784,(R Z506 u78 78)⟩,⟨Z1389,(R (R Z5161 u14 14) u78 78),Z1389,Z1389⟩,⟨(R u45 Z2302 45),Z6162,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6945 u64 64) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4776 u8 8) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),Z5439,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),Z6386,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3470,Z7259,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R (R Z7431 u80 80) u88 88),(R u1 Z43 1)⟩,⟨Z1091,Z4981,Z1091,Z1091⟩,⟨(R u40 Z1835 40),(R (R Z5681 u103 103) u107 107),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2768,Z6658,Z2768,Z2768⟩⟩,⟨⟨Z320,(R (R Z4145 u14 14) u78 78),Z7618,Z320⟩,⟨Z1278,(R (R Z5103 u14 14) u78 78),Z1278,Z1278⟩,⟨(R u98 Z2176 98),(R Z6012 u68 68),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2953,(R (R (R Z6792 u64 64) u68 68) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z536,Z4506,Z7833,Z536⟩,⟨Z1413,(R (R Z5188 u14 14) u78 78),Z1413,Z1413⟩,⟨(R u109 Z2326 109),Z6228,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3208,(R Z7083 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z784,(R Z4831 u8 8),Z784,Z784⟩,⟨(R u29 Z1564 29),Z5511,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2549 113),Z6432,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3531,(R Z7291 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R Z7472 u80 80),(R u1 Z102 1)⟩,⟨Z1131,Z5008,Z1131,Z1131⟩,⟨(R Z1949 u34 34),(R Z5732 u107 107),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2785,Z6690,Z2785,Z2785⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4175 u14 14) u78 78),(R Z7668 u88 88),(R Z350 u103 103)⟩,⟨Z1335,(R (R (R Z5121 u14 14) u78 78) u107 107),Z1335,Z1335⟩,⟨Z2213,Z6050,Z2213,Z2213⟩,⟨(R Z2995 u124 124),(R (R (R Z6828 u64 64) u68 68) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z567,Z4714,Z567,Z567⟩,⟨Z1445,Z5238,Z1445,Z1445⟩,⟨(R u45 Z2383 45),Z6286,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3316 u124 124),Z7185,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4879 u8 8) u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1620,Z5544,Z1620,Z1620⟩,⟨(R u49 Z2587 49),(R Z6474 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3575,Z7323,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z194,Z3880,(R Z7503 u88 88),Z194⟩,⟨Z1155,Z5040,Z1155,Z1155⟩,⟨(R u40 Z2032 40),(R (R Z5823 u103 103) u107 107),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R Z2836 u103 103),(R (R Z6752 u68 68) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4326,(R (R Z7687 u64 64) u88 88),(R u65 Z447 65)⟩,⟨Z1360,(R (R Z5141 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u60 Z2259 60),(R Z6098 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3051 u107 107) u127 127),(R Z6867 u68 68),(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨Z583,(R (R (R Z4753 u8 8) u14 14) u78 78),Z583,Z583⟩,⟨(R u93 Z1486 93),(R Z5287 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u40 Z2453 40),(R Z6344 u80 80),(R u40 Z2453 40),(R u40 Z2453 40)⟩,⟨Z3366,Z7212,Z3366,Z3366⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4916 u14 14) u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5591,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2628,Z6524,Z2628,Z2628⟩,⟨Z3619,(R Z7369 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3725,(R Z7409 u80 80),(R u65 Z24 65)⟩,⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),Z4962,(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z1789,(R Z5657 u107 107),Z1789,Z1789⟩,⟨Z2731,Z6630,Z2731,Z2731⟩⟩,⟨⟨Z285,Z4077,Z7562,Z285⟩,⟨(R Z1198 u88 88),(R (R Z5089 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2133 u97 97) u107 107),(R Z5978 u68 68),(R (R Z2133 u97 97) u107 107),(R (R Z2133 u97 97) u107 107)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6778 u64 64) u68 68),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z510 u78 78),Z4422,(R Z7790 u64 64),(R Z510 u78 78)⟩,⟨Z1395,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1395,Z1395⟩,⟨(R (R u45 Z2312 45) u61 61),Z6172,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z6973 u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z729,(R Z4804 u8 8),Z729,Z729⟩,⟨(R u29 Z1509 29),Z5449,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),Z6394,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3489,Z7275,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3793,(R Z7439 u80 80),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1101,Z4991,Z1101,Z1101⟩,⟨(R u98 Z1846 98),(R Z5696 u107 107),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2772,Z6666,Z2772,Z2772⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4151 u14 14) u78 78),(R Z7631 u64 64),(R Z324 u8 8)⟩,⟨(R u93 Z1292 93),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u98 Z2182 98),(R Z6020 u68 68),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u60 Z2961 60),(R Z6800 u68 68),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z544,Z4575,(R Z7839 u64 64),Z544⟩,⟨Z1419,(R Z5216 u107 107),Z1419,Z1419⟩,⟨(R u45 Z2331 45),Z6238,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7138,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R (R Z4841 u8 8) u103 103),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5519,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2553 113),Z6440,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3545,(R (R Z7295 u80 80) u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R Z7477 u80 80),(R u65 Z126 65)⟩,⟨Z1141,Z5019,Z1141,Z1141⟩,⟨(R u98 Z1967 98),(R Z5739 u107 107),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u63 Z2792 63),Z6696,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),Z4206,(R Z7673 u88 88),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1344,(R (R Z5127 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2243,Z6068,Z2243,Z2243⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6836 u68 68),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z571,(R Z4737 u8 8),Z571,Z571⟩,⟨(R u84 Z1453 84),Z5253,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2393 45),(R Z6300 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3323,(R Z7189 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u84 Z920 84),(R Z4899 u8 8),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1630 u64 64),Z5549,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2591 49),(R Z6482 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3589,(R Z7338 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3884,(R Z7508 u88 88),(R u65 Z221 65)⟩,⟨Z1165,Z5047,Z1165,Z1165⟩,⟨(R u40 Z2038 40),(R Z5839 u107 107),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2840,(R Z6758 u68 68),Z2840,Z2840⟩⟩,⟨⟨Z469,Z4342,(R Z7722 u64 64),Z469⟩,⟨Z1370,(R (R Z5146 u14 14) u78 78),Z1370,Z1370⟩,⟨Z2279,Z6118,Z2279,Z2279⟩,⟨(R u60 Z3060 60),(R Z6872 u68 68),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z595,(R (R (R Z4757 u8 8) u14 14) u78 78),Z595,Z595⟩,⟨(R u93 Z1490 93),Z5296,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6352,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3375,(R Z7227 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z962,Z4923,Z962,Z962⟩,⟨(R u98 Z1751 98),(R Z5602 u107 107),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2660,(R Z6530 u64 64),Z2660,Z2660⟩,⟨Z3645,(R Z7382 u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3738,(R Z7419 u80 80),(R u65 Z29 65)⟩,⟨Z1042,Z4970,Z1042,Z1042⟩,⟨(R (R Z1815 u97 97) u107 107),(R Z5664 u103 103),(R (R Z1815 u97 97) u107 107),(R (R Z1815 u97 97) u107 107)⟩,⟨Z2749,Z6640,Z2749,Z2749⟩⟩,⟨⟨(R Z294 u78 78),Z4114,(R Z7576 u88 88),(R Z294 u78 78)⟩,⟨Z1210,(R (R Z5093 u14 14) u78 78),Z1210,Z1210⟩,⟨(R Z2158 u34 34),(R Z5986 u68 68),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u49 Z2895 49),(R (R Z6782 u68 68) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z518,(R Z4446 u107 107),Z7818,Z518⟩,⟨Z1405,(R (R Z5173 u14 14) u78 78),Z1405,Z1405⟩,⟨(R u109 Z2316 109),(R Z6186 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3183 u61 61),Z7029,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z750,(R Z4811 u8 8),Z750,Z750⟩,⟨(R u93 Z1531 93),(R Z5465 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),(R Z6402 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3498,Z7281,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3800,(R Z7454 u80 80),Z88⟩,⟨Z1108,Z4995,Z1108,Z1108⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5717 u103 103),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2776,Z6674,Z2776,Z2776⟩⟩,⟨⟨Z331,(R (R (R Z4159 u14 14) u78 78) u103 103),(R Z7640 u88 88),Z331⟩,⟨Z1309,(R (R Z5111 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2197,(R (R Z6026 u64 64) u68 68),Z2197,Z2197⟩,⟨Z2979,(R Z6811 u68 68),Z2979,Z2979⟩⟩,⟨⟨Z559,(R (R Z4627 u103 103) u107 107),Z7846,Z559⟩,⟨(R u60 Z1426 60),Z5224,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2337 45),(R Z6246 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3305,Z7168,Z3305,Z3305⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4852 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),Z5527,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2557 113),(R Z6448 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3551,(R Z7301 u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R (R Z7482 u64 64) u80 80),(R u65 Z130 65)⟩,⟨(R Z1145 u88 88),Z5027,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z1978 40),(R Z5764 u103 103),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2801 63),Z6704,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R Z4231 u107 107),(R Z7678 u88 88),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1349,(R (R Z5131 u14 14) u78 78),Z1349,Z1349⟩,⟨(R u60 Z2248 60),Z6082,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6851 u68 68),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z575,(R Z4741 u8 8),Z575,Z575⟩,⟨(R u29 Z1469 29),(R Z5260 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2397 45),(R Z6322 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3335,(R Z7195 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4908 u14 14) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1645,(R Z5562 u103 103),Z1645,Z1645⟩,⟨(R u113 Z2605 113),(R Z6488 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3595,Z7344,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z3979 u8 8) u14 14) u78 78),Z7516,(R u65 Z233 65)⟩,⟨Z1172,(R (R Z5060 u14 14) u78 78),Z1172,Z1172⟩,⟨(R u40 Z2047 40),(R Z5858 u107 107),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2847,(R Z6762 u68 68),Z2847,Z2847⟩⟩,⟨⟨Z483,Z4362,Z7730,Z483⟩,⟨Z1377,(R (R (R Z5151 u14 14) u78 78) u107 107),Z1377,Z1377⟩,⟨(R (R Z2289 u107 107) u124 124),Z6134,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨(R u60 Z3067 60),(R (R Z6877 u64 64) u68 68),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R (R (R Z4761 u8 8) u14 14) u78 78),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u93 Z1494 93),Z5424,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6366,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3417,(R Z7233 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u84 Z970 84),(R Z4929 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u98 Z1755 98),Z5610,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u84 Z2667 84),Z6580,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3675,(R Z7387 u64 64),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38708 ok38708)
