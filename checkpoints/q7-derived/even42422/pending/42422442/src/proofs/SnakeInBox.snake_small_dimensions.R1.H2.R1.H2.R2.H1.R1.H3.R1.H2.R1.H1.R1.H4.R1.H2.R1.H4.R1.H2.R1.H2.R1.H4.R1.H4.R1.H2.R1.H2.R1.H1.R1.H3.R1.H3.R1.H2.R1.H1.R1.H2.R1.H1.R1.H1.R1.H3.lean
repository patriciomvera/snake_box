import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s15809 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109955995140142) (lf 57349) (lf 57349)) (node (lf 9002857885867424759956) (lf 891794095985967124) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6778560549) (lf 13087473688)) (node (node (lf 40133852274697) (lf 137997836943368) (lf 40133852274697) (lf 40133852274697)) (node (lf 1613893) (lf 16509747304) (lf 1613893) (lf 1613893)) (lf 16443416757) (lf 112161125400640)) (node (node (lf 117110136316053) (lf 16375513115) (lf 117110136316053) (lf 117110136316053)) (lf 130306155323589) (lf 3424537) (lf 376848)) (node (node (lf 846763051944411276) (lf 9127526408) (lf 846763051944411276) (lf 846763051944411276)) (lf 53332287332425) (lf 3228003) (lf 9371765730346996776988))) (node (node (node (lf 1597575) (lf 1474624) (lf 1597575) (lf 1597575)) (node (lf 9076653869361651826838) (lf 11006705700) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16577847527) (lf 963856087936163868)) (node (node (lf 1155085) (lf 16845488142) (lf 1155085) (lf 1155085)) (lf 12027736542807803314182) (lf 16577650871) (lf 1144024267454660680)) (node (node (lf 87421443301523) (lf 137999850209318) (lf 87421443301523) (lf 87421443301523)) (lf 14027432137) (lf 3309863) (lf 5829873772398985314328)) (node (node (lf 352291) (lf 78074720927756) (lf 352291) (lf 352291)) (lf 15101305045) (lf 3228021) (lf 918833290633904158))) (node (node (node (lf 4630814725) (lf 13690830912) (lf 4630814725) (lf 4630814725)) (node (lf 2056381) (lf 17181229094) (lf 2056381) (lf 2056381)) (lf 7315742765) (lf 963857187447791646)) (node (node (lf 1171471) (lf 16845553686) (lf 1171471) (lf 1171471)) (lf 48933166964745) (lf 208914994790460) (lf 17046683715)) (node (node (lf 7896026205551489900678) (lf 1130517868967493702) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12544182333624451366932) (lf 3473729) (lf 1008889885857529880)) (node (node (lf 1035927981061849222) (lf 891789697939456012) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 193520556769360) (lf 3359103) (lf 9371900839435329765406))) (node (node (node (lf 2617368583) (lf 117661971955796) (lf 2617368583) (lf 2617368583)) (node (lf 12685058205) (lf 13288407110) (lf 12685058205) (lf 12685058205)) (lf 1941713) (lf 100067639058486)) (node (node (lf 1543675923) (lf 16845832248) (lf 1543675923) (lf 1543675923)) (lf 114362699792520) (lf 3416479) (lf 10469212176)) (node (node (lf 84122707067016) (lf 1130537662727225452) (lf 84122707067016) (lf 84122707067016)) (lf 65426915254295) (lf 3391829) (lf 86871887822876)) (node (node (lf 90673421238057828838834188) (lf 134149948997646) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1876131) (lf 548880) (lf 123151745286188)))) (node (node (node (node (lf 548871) (lf 13422362670) (lf 548871) (lf 548871)) (node (lf 31339772796967) (lf 101165136543766) (lf 31339772796967) (lf 31339772796967)) (lf 15369543845) (lf 1143997876692082712)) (node (node (lf 9740205143287027277828) (lf 1130538755527983112) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 117111747322053) (lf 135255768875116) (lf 117111747322053) (lf 117111747322053)) (lf 69826975260727) (lf 548928)) (node (node (lf 6641530511650192507012) (lf 2097403) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8707854109071898132676) (lf 3490077) (lf 100059853537296)) (node (node (lf 8117414155484147122316) (lf 134149546344456) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12691792317210438467608) (lf 3178857) (lf 9371864809538799108124))) (node (node (node (lf 1335443) (lf 14362771542) (lf 1335443) (lf 1335443)) (node (lf 101717107974297) (lf 135250937036836) (lf 101717107974297) (lf 101717107974297)) (lf 15503777959) (lf 98966986539038)) (node (node (lf 24740957921293) (lf 1130538755930636302) (lf 24740957921293) (lf 24740957921293)) (lf 1035945575462789314) (lf 17249001657) (lf 954875276826345539)) (node (node (lf 118208171548823) (lf 1130538757541249062) (lf 118208171548823) (lf 118208171548823)) (lf 5704933395) (lf 3359023) (lf 711652306961285144)) (node (node (lf 1400995) (lf 91268860657676) (lf 1400995) (lf 1400995)) (lf 14832803997) (lf 3277175) (lf 918821190502973470))) (node (node (node (lf 10000375941) (lf 15033172032) (lf 10000375941) (lf 10000375941)) (node (lf 1466539) (lf 135252279214136) (lf 1466539) (lf 1466539)) (lf 13429720636300764741676) (lf 12080930860)) (node (node (lf 86871016292486) (lf 1130511268676403222) (lf 86871016292486) (lf 86871016292486)) (lf 48933166948361) (lf 9445881521099733975230) (lf 1144030866671910996)) (node (node (lf 48929945346069) (lf 1130534361642156102) (lf 48929945346069) (lf 48929945346069)) (lf 134705007206597) (lf 3195205) (lf 918817891968090136)) (node (node (lf 1368201) (lf 140746884317196) (lf 1368201) (lf 1368201)) (lf 140752589668572) (lf 1335363) (lf 12080119852))) (node (node (node (lf 4765048839) (lf 1130480481410842632) (lf 4765048839) (lf 4765048839)) (node (lf 175926223011896) (lf 13959364688) (lf 175926223011896) (lf 175926223011896)) (lf 7852679219) (lf 112162266251331)) (node (node (lf 7748434236364146507923) (lf 13288128539) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 13758980235) (lf 3178761) (lf 10603446288)) (node (node (lf 101165338624136) (lf 76974940848136) (lf 101165338624136) (lf 101165338624136)) (lf 1108007568553951430) (lf 3391835) (lf 10469343260)) (node (node (lf 1360147563759878158) (lf 936826793724870670) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 1925283) (lf 123158389325840) (lf 13690830892)))) (node (node (node (node (lf 1106053) (lf 14227767342) (lf 1106053) (lf 1106053)) (node (lf 65424633258023) (lf 17181098006) (lf 65424633258023) (lf 65424633258023)) (lf 7047274567) (lf 89620667023388)) (node (node (lf 110511187370117) (lf 1130494775330652172) (lf 110511187370117) (lf 110511187370117)) (node (lf 125908377247941) (lf 936839987864404006) (lf 125908377247941) (lf 125908377247941)) (lf 13798732086116386390102) (lf 117653516083264)) (node (node (lf 7822230220957683957892) (lf 1130534359360454692) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8707854107422429315212) (lf 3490079) (lf 139646432968720)) (node (node (lf 122606218043535) (lf 7674728314962298044424) (lf 122606218043535) (lf 122606218043535)) (lf 1810635) (lf 3342697) (lf 9371909845535072895004))) (node (node (node (lf 1409359877) (lf 12214337590) (lf 1409359877) (lf 1409359877)) (node (lf 1515701) (lf 108862791794726) (lf 1515701) (lf 1515701)) (lf 1621353597059760200) (lf 900806791725080606)) (node (node (lf 81000834017446539126980612) (lf 1130504671472320532) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1035945575395639430) (lf 16510779576) (lf 14227767363)) (node (node (lf 118208171532435) (lf 101162049536027) (lf 118208171532435) (lf 118208171532435)) (lf 14295916691) (lf 3277113) (lf 7822131139562495524888)) (node (node (lf 1315106069256880132) (lf 114358605185036) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 15101321375) (lf 3187075) (lf 109961766567966))) (node (node (node (lf 13221666949) (lf 117661166649416) (lf 13221666949) (lf 13221666949)) (node (lf 9224227824150015983770) (lf 13154058308) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 69826438291503) (lf 4496818220)) (node (node (lf 9346855575561) (lf 1130537656955863062) (lf 9346855575561) (lf 9346855575561)) (lf 57729796874249) (lf 17249067233) (lf 98966247243792)) (node (node (lf 31337759285257) (lf 138002668650576) (lf 31337759285257) (lf 31337759285257)) (lf 990909030104334484) (lf 3342663) (lf 112160387203096)) (node (node (lf 101166211170440) (lf 101164599672846) (lf 101166211170440) (lf 101166211170440)) (lf 843877) (lf 85766403489808) (lf 116560312827948))) (node (node (node (lf 10134610055) (lf 9127026696) (lf 10134610055) (lf 10134610055)) (node (lf 565315) (lf 134154378182736) (lf 565315) (lf 565315)) (lf 9224480056519836713138) (lf 1597620)) (node (node (lf 46731190542357) (lf 720923) (lf 46731190542357) (lf 46731190542357)) (lf 44535388872717) (lf 3244301) (lf 100059182366736)) (node (node (lf 1286299) (lf 82472499068936) (lf 1286299) (lf 1286299)) (lf 1108007568553853078) (lf 3375457) (lf 85766202310684)) (node (node (lf 12282405043) (lf 91269397528596) (lf 12282405043) (lf 12282405043)) (lf 7315726437) (lf 711652308504789016) (lf 15033172012)))) (node (node (node (node (lf 1597573) (lf 1144030862041055278) (lf 1597573) (lf 1597573)) (node (lf 7010591510958326464662) (lf 107763145932836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7449927719) (lf 918823944650850332)) (node (node (lf 9597722763) (lf 1130537656284774412) (lf 9597722763) (lf 9597722763)) (node (lf 8412670170696942895236) (lf 936857581124190278) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 17114783975) (lf 13423370312)) (node (node (lf 30238650343447) (lf 1130511269750145062) (lf 30238650343447) (lf 30238650343447)) (lf 53331750395921) (lf 3326245) (lf 14362001424)) (node (node (lf 8191210140077751713934) (lf 936823495189987336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1728715) (lf 3244399) (lf 1008893184392396830))) (node (node (node (lf 2483134469) (lf 139650191573046) (lf 2483134469) (lf 2483134469)) (node (lf 1564861) (lf 129753513033766) (lf 1564861) (lf 1564861)) (lf 7449976939) (lf 10603749406)) (node (node (lf 918820095354028164) (lf 1130533258775068692) (lf 918820095354028164) (lf 918820095354028164)) (lf 40136939708425) (lf 2056435) (lf 15033720928)) (node (node (lf 6715326495144419672198) (lf 1130512371275055172) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 64327403610181) (lf 3522875) (lf 10200907800)) (node (node (lf 10846928735012479320070) (lf 135249326424076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1843297) (lf 3416479) (lf 116558836432926))) (node (node (node (lf 1543577607) (lf 123158993305676) (lf 1543577607) (lf 1543577607)) (node (lf 532541) (lf 135253084520516) (lf 532541) (lf 532541)) (lf 1958125) (lf 12080930862)) (node (node (lf 1224988445433233416) (lf 16845668388) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 114912455614601) (lf 3260675) (lf 1143997876691730448)) (node (node (lf 10330573011789929414664) (lf 138005084799064) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1098999269653250196) (lf 3391821) (lf 123155503644696)) (node (node (lf 33538124849165) (lf 9530179598) (lf 33538124849165) (lf 33538124849165)) (lf 942147) (lf 12080144400) (lf 109955995140140))) (node (node (node (lf 13356032135) (lf 1130511267736879112) (lf 13356032135) (lf 13356032135)) (node (lf 1614019) (lf 16509747288) (lf 1614019) (lf 1614019)) (lf 16443662549) (lf 100059853537315)) (node (node (lf 117108525670547) (lf 2056296) (lf 117108525670547) (lf 117108525670547)) (lf 12249124496039062568972) (lf 3391763) (lf 116553870049296)) (node (node (lf 1286173) (lf 91268592222216) (lf 1286173) (lf 1286173)) (lf 48934106603545) (lf 3514795) (lf 963856087935991836)) (node (node (lf 134702859460757) (lf 129752305074196) (lf 134702859460757) (lf 134702859460757)) (lf 7852630117) (lf 83567380529176) (lf 1474606))))) (node (node (node (node (node (lf 155653) (lf 524334) (lf 155653) (lf 155653)) (node (lf 9002839869819446395028) (lf 81370840498196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15906676933) (lf 954846689523949592)) (node (node (lf 9740205138888510980100) (lf 1130533257969762312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 46734412161093) (lf 2097256) (lf 46734412161093) (lf 46734412161093)) (lf 1103514964915290292) (lf 112155286855744)) (node (node (lf 99516339626117) (lf 16375832692) (lf 99516339626117) (lf 99516339626117)) (lf 114912724033677) (lf 3375389) (lf 112162266251280)) (node (node (lf 990878240020267148) (lf 9127657480) (lf 990878240020267148) (lf 990878240020267148)) (lf 53332287332377) (lf 3260771) (lf 10469507100))) (node (node (node (lf 1204363) (lf 963880283500363848) (lf 1204363) (lf 1204363)) (node (lf 1515577) (lf 129753378816036) (lf 1515577) (lf 1515577)) (lf 16040911047) (lf 1144021518205829148)) (node (node (lf 24740152582155) (lf 1130494775464869902) (lf 24740152582155) (lf 24740152582155)) (lf 98531217821732469624815622) (lf 140204310192311) (lf 1144024264971190339)) (node (node (lf 118207768879251) (lf 1130533259983028262) (lf 118207768879251) (lf 118207768879251)) (lf 15101206733) (lf 3326247) (lf 6715317487938654404632)) (node (node (lf 417827) (lf 81373255860236) (lf 417827) (lf 417827)) (lf 15101305037) (lf 3277173) (lf 12080889886))) (node (node (node (lf 9463472261) (lf 1144026463994478656) (lf 9463472261) (lf 9463472261)) (node (lf 1564851) (lf 108863999754296) (lf 1564851) (lf 1564851)) (lf 7315693645) (lf 1008895937332641822)) (node (node (lf 17043571204107) (lf 1130493676490096662) (lf 17043571204107) (lf 17043571204107)) (lf 57729259986953) (lf 25636626550) (lf 963886874261880899)) (node (node (lf 1253401) (lf 138001997561926) (lf 1253401) (lf 1253401)) (lf 12544308436063486623764) (lf 3506497) (lf 12080840728)) (node (node (lf 1368229) (lf 891789699013197836) (lf 1368229) (lf 1368229)) (lf 141302345490641) (lf 3383707) (lf 100059182383148))) (node (node (node (lf 4764852231) (lf 139652204838996) (lf 4764852231) (lf 4764852231)) (node (lf 12819292319) (lf 129755660517446) (lf 12819292319) (lf 12819292319)) (lf 2105553) (lf 12080144448)) (node (node (lf 3422724115) (lf 13153894427) (lf 3422724115) (lf 3422724115)) (lf 114362699776136) (lf 3482023) (lf 1144000075715018768)) (node (node (lf 101165338640532) (lf 1130537662861443182) (lf 101165338640532) (lf 101165338640532)) (lf 12617969311018801217558) (lf 3359063) (lf 7822131141761518780444)) (node (node (lf 61026049810471) (lf 135249460641806) (lf 61026049810471) (lf 61026049810471)) (lf 1925351) (lf 116553870237712) (lf 139646432968748)))) (node (node (node (node (lf 548875) (lf 1144024264971190318) (lf 548875) (lf 548875)) (node (lf 31339772698647) (lf 108861718052886) (lf 31339772698647) (lf 31339772698647)) (lf 1892455) (lf 1144021517937393688)) (node (node (lf 10268778631) (lf 1130484879725854732) (lf 10268778631) (lf 10268778631)) (node (lf 125907840344261) (lf 135255903092846) (lf 125907840344261) (lf 125907840344261)) (lf 69826975162455) (lf 1597504)) (node (node (lf 7822122132367603810436) (lf 891802896575283236) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8117504253868195217548) (lf 3359007) (lf 954863182198259728)) (node (node (lf 1302559) (lf 135249057988616) (lf 1302559) (lf 1302559)) (lf 190221015138330) (lf 3211625) (lf 117658213859356))) (node (node (node (lf 1597587) (lf 15033860192) (lf 1597587) (lf 1597587)) (node (lf 12416639157) (lf 17181212708) (lf 12416639157) (lf 12416639157)) (lf 1108016365720617126) (lf 98966650249246)) (node (node (lf 42333143965709) (lf 9932333076) (lf 42333143965709) (lf 42333143965709)) (lf 963880284776317062) (lf 17248985273) (lf 954875284275494988)) (node (node (lf 118207768879239) (lf 1130511270958104632) (lf 118207768879239) (lf 118207768879239)) (lf 102158438002440724053245970) (lf 3277107) (lf 7379409281792660979736)) (node (node (lf 1466531) (lf 101164465455116) (lf 1466531) (lf 1466531)) (lf 14832738461) (lf 3309943) (lf 10603724830))) (node (node (node (lf 11074117765) (lf 17046683712) (lf 11074117765) (lf 11074117765)) (node (lf 2056371) (lf 17181376568) (lf 2056371) (lf 2056371)) (lf 130307833233612) (lf 12080144428)) (node (node (lf 9597698182) (lf 1130512368188047382) (lf 9597698182) (lf 9597698182)) (lf 57729259970569) (lf 9445881521099197104318) (lf 1144031961552699459)) (node (node (lf 31337759301641) (lf 1130537660177088582) (lf 31337759301641) (lf 31337759301641)) (lf 121510330671253) (lf 3342661) (lf 10201071640)) (node (node (lf 1515685) (lf 82472901722126) (lf 1515685) (lf 1515685)) (lf 1153045214564942032) (lf 83565232717840) (lf 109963242962988))) (node (node (node (lf 9597689991) (lf 1130481580922486792) (lf 9597689991) (lf 9597689991)) (node (lf 175926223011896) (lf 13959495760) (lf 175926223011896) (lf 175926223011896)) (lf 16577896691) (lf 1474595)) (node (node (lf 1220629) (lf 13288824902) (lf 1220629) (lf 1220629)) (lf 15772246155) (lf 3211529) (lf 954849988058529808)) (node (node (lf 237595) (lf 78074452492296) (lf 237595) (lf 237595)) (lf 999917328870719638) (lf 3490139) (lf 954848888547016732)) (node (node (lf 1466419) (lf 78072305614862) (lf 1466419) (lf 1466419)) (lf 1990819) (lf 734172511369134104) (lf 1144026463994478636)))) (node (node (node (node (lf 1138821) (lf 14362001454) (lf 1138821) (lf 1138821)) (node (lf 65424633159703) (lf 7305658333195195957270) (lf 65424633159703) (lf 65424633159703)) (lf 7047274535) (lf 89620667170844)) (node (node (lf 13490135177) (lf 1130512367516958732) (lf 13490135177) (lf 13490135177)) (node (lf 8412670172896167502018) (lf 7674737355146901635140) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13798700558169410289718) (lf 139646432993344)) (node (node (lf 7822230220957885309060) (lf 1130537657895387172) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8707854109071898083468) (lf 3522847) (lf 13422362640)) (node (node (lf 999886538786652302) (lf 882780300735184904) (lf 999886538786652302) (lf 999886538786652302)) (lf 2056413) (lf 3178861) (lf 86865713922078))) (node (node (node (lf 2483101701) (lf 954863182198341686) (lf 2483101701) (lf 2483101701)) (node (lf 12416622745) (lf 114360350015526) (lf 12416622745) (lf 12416622745)) (lf 1621353597059760200) (lf 918823944785068062)) (node (node (lf 112710479093899) (lf 1130512368053829652) (lf 112710479093899) (lf 112710479093899)) (lf 1646665) (lf 17181884600) (lf 14228676692)) (node (node (lf 100615985488007) (lf 138001058168888) (lf 100615985488007) (lf 100615985488007)) (lf 16309215443) (lf 3359035) (lf 9371657641756916432920)) (node (node (lf 12148056197) (lf 9395961868) (lf 12148056197) (lf 12148056197)) (lf 17114587351) (lf 3219847) (lf 9371846796239801221150))) (node (node (node (lf 13221798021) (lf 123158724870216) (lf 13221798021) (lf 13221798021)) (node (lf 1548349) (lf 13154189380) (lf 1548349) (lf 1548349)) (lf 1648378493627318318) (lf 1335340)) (node (node (lf 44531361898509) (lf 1130538756467507222) (lf 44531361898509) (lf 44531361898509)) (lf 57730333745161) (lf 2105569) (lf 83567178874896)) (node (node (lf 48929945329673) (lf 138002668781648) (lf 48929945329673) (lf 48929945329673)) (lf 1098999269653364884) (lf 3244363) (lf 9371864807339775852568)) (node (node (lf 3154485291) (lf 107761669537806) (lf 3154485291) (lf 3154485291)) (lf 942181) (lf 86865915133968) (lf 100059853537324))) (node (node (node (lf 13355835527) (lf 1130493675550572552) (lf 13355835527) (lf 13355835527)) (node (lf 581699) (lf 135253889826896) (lf 581699) (lf 581699)) (lf 2007157) (lf 117659824472131)) (node (node (lf 10182981044251920580612) (lf 2056280) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 59928820162573) (lf 3375377) (lf 4295327760)) (node (node (lf 1302683) (lf 6124994647185017716744) (lf 1302683) (lf 1302683)) (lf 9076798001593970114710) (lf 3408225) (lf 900805692213280796)) (node (node (lf 12148170899) (lf 107762072190996) (lf 12148170899) (lf 12148170899)) (lf 7852597349) (lf 89620398571544) (lf 17046683692)))) (node (node (node (node (lf 1138823) (lf 900819993112412214) (lf 1138823) (lf 1138823)) (node (lf 9076653869361651925158) (lf 108862657576996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7986798663) (lf 10940022812)) (node (node (lf 13624254603) (lf 1130538755796418572) (lf 13624254603) (lf 13624254603)) (node (lf 8412670172895966150788) (lf 140750776631366) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 17114783959) (lf 954873077803057219)) (node (node (lf 47830836387863) (lf 1130512369261789222) (lf 47830836387863) (lf 47830836387863)) (lf 53331750363153) (lf 3162407) (lf 15033171984)) (node (node (lf 1335331) (lf 936823496263729160) (lf 1335331) (lf 1335331)) (lf 2056403) (lf 3285391) (lf 1144001175226777630))) (node (node (node (lf 4630618117) (lf 13422362688) (lf 4630618117) (lf 4630618117)) (node (lf 1548467) (lf 130853024677926) (lf 1548467) (lf 1548467)) (lf 9224444023324234301610) (lf 13087522846)) (node (node (lf 112159649513604) (lf 1130534358286712852) (lf 112159649513604) (lf 112159649513604)) (lf 48933703852103) (lf 2056427) (lf 15033172035)) (node (node (lf 7895918115861830975622) (lf 138001863344196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 48933972254741) (lf 3350935) (lf 1143997876691894296)) (node (node (lf 10847144907794593103878) (lf 7305793435686459179020) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 193520556769360) (lf 3473789) (lf 117658348077086))) (node (node (node (lf 2617319431) (lf 139651667968076) (lf 2617319431) (lf 2617319431)) (node (lf 4094009373) (lf 17181474884) (lf 4094009373) (lf 4094009373)) (lf 2105583) (lf 112161125400622)) (node (node (lf 1225023080250851340) (lf 11141341222) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 114912455598217) (lf 3293443) (lf 85764859985936)) (node (node (lf 10330573028832560988180) (lf 138005219033176) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1761367) (lf 3457357) (lf 139648178307096)) (node (node (lf 59926403915789) (lf 9530310670) (lf 59926403915789) (lf 59926403915789)) (lf 106994141370981130044981282) (lf 109955995164688) (lf 524332))) (node (node (node (lf 1122313) (lf 1130512367248523272) (lf 1122313) (lf 1122313)) (node (lf 1630403) (lf 2097240) (lf 1630403) (lf 1630403)) (lf 16443662517) (lf 12215148598)) (node (node (lf 86321931657349) (lf 15838961772) (lf 86321931657349) (lf 86321931657349)) (lf 114912724082829) (lf 3277077) (lf 139646432804880)) (node (node (lf 1279055281468424212) (lf 101164197019656) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 53332287348809) (lf 3539297) (lf 1144000075715166236)) (node (node (lf 134702322458773) (lf 134150351650836) (lf 134702322458773) (lf 134702322458773)) (lf 7315693605) (lf 900803493190197272) (lf 12214255662))))) (node (node (node (node (node (lf 548869) (lf 116553870213166) (lf 548869) (lf 548869)) (node (lf 9002857885867424645268) (lf 90170020102166) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16443547845) (lf 963853888912908312)) (node (node (lf 9740205143286557491204) (lf 1130534357481406472) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97926681079912863791333380) (lf 130857722298476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2023543) (lf 524323)) (node (node (lf 117108525670533) (lf 16846323828) (lf 117108525670533) (lf 117108525670533)) (lf 121509793800333) (lf 3391773) (lf 1474576)) (node (node (lf 990895282651873428) (lf 129751499767816) (lf 990895282651873428) (lf 990895282651873428)) (lf 48933972287513) (lf 3309923) (lf 954848888547180572))) (node (node (node (lf 1335435) (lf 1144024268595511368) (lf 1335435) (lf 1335435)) (node (lf 35737953558553) (lf 130852890460196) (lf 35737953558553) (lf 35737953558553)) (lf 16577781959) (lf 89620801224734)) (node (node (lf 24740957888523) (lf 1130512367651176462) (lf 24740957888523) (lf 24740957888523)) (lf 127008023060679) (lf 9372058511608756486326) (lf 13690830915)) (node (node (lf 87421443301511) (lf 1130534359494672422) (lf 87421443301511) (lf 87421443301511)) (lf 15101206729) (lf 3391789) (lf 85772107743256)) (node (node (lf 1351843) (lf 82472767504396) (lf 1351843) (lf 1351843)) (lf 15101304989) (lf 3162487) (lf 819741997895434270))) (node (node (node (lf 10000343173) (lf 14227767360) (lf 10000343173) (lf 10000343173)) (node (lf 1564843) (lf 12348751928) (lf 1564843) (lf 1564843)) (lf 7315693613) (lf 1144001175226966046)) (node (node (lf 25840603766799) (lf 1130494776001740822) (lf 25840603766799) (lf 25840603766799)) (lf 57729796874309) (lf 25636626542) (lf 1008922877850550356)) (node (node (lf 13745439023113) (lf 138001997692998) (lf 13745439023113) (lf 13745439023113)) (lf 134704470319301) (lf 3522881) (lf 7379517368183718068248)) (node (node (lf 11208532105) (lf 936825694213242892) (lf 11208532105) (lf 11208532105)) (lf 141302345474257) (lf 3408255) (lf 123151745138732))) (node (node (node (lf 2617434119) (lf 123159664394326) (lf 2617434119) (lf 2617434119)) (node (lf 17114325175) (lf 135253218738246) (lf 17114325175) (lf 17114325175)) (lf 140753462198480) (lf 109963242963011)) (node (node (lf 82814444134824463330082835) (lf 13154607172) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1663051) (lf 3514795) (lf 86864371630096)) (node (node (lf 828746454143238280) (lf 1130538762373087342) (lf 828746454143238280) (lf 828746454143238280)) (lf 118211661586583) (lf 3293529) (lf 9371657643955939688476)) (node (node (lf 61026049777679) (lf 882783598196326414) (lf 61026049777679) (lf 61026049777679)) (lf 1990887) (lf 116561319460880) (lf 13422362668)))) (node (node (node (node (lf 548883) (lf 13690830894) (lf 548883) (lf 548883)) (node (lf 65424767508519) (lf 10067050518) (lf 65424767508519) (lf 65424767508519)) (lf 7449944167) (lf 734173611149213724)) (node (node (lf 110511187370119) (lf 10403020812) (lf 110511187370119) (lf 110511187370119)) (node (lf 125908377215173) (lf 17181818990) (lf 125908377215173) (lf 125908377215173)) (lf 69826975162423) (lf 116559171977280)) (node (node (lf 7822230220957885309074) (lf 1130512369127571492) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 8707800064226900869260) (lf 3408159) (lf 524304)) (node (node (lf 157232243359766) (lf 17180983304) (lf 157232243359766) (lf 157232243359766)) (lf 1827037) (lf 3260777) (lf 123155772080156))) (node (node (node (lf 7158066364012550996100) (lf 17047126142) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515703) (lf 101166210285606) (lf 1515703) (lf 1515703)) (lf 1621353597059760200) (lf 89620801388574)) (node (node (lf 42334217707533) (lf 16845537300) (lf 42334217707533) (lf 42334217707533)) (lf 1035937878814244998) (lf 17181884660) (lf 963882476215304259)) (node (node (lf 118209782161559) (lf 1130512370469748792) (lf 118209782161559) (lf 118209782161559)) (lf 14430150867) (lf 3178809) (lf 7526983234382605828120)) (node (node (lf 1351717) (lf 107761535320076) (lf 1351717) (lf 1351717)) (lf 15101321431) (lf 3342711) (lf 954849988058808350))) (node (node (node (lf 13221601413) (lf 1144030862041055296) (lf 13221601413) (lf 13221601413)) (node (lf 2056363) (lf 108864805060676) (lf 2056363) (lf 2056363)) (lf 1957999) (lf 100066497314860)) (node (node (lf 10604372106) (lf 137998776336406) (lf 10604372106) (lf 10604372106)) (lf 57730333810761) (lf 9408965512754617893054) (lf 702645106632753168)) (node (node (lf 48929945346057) (lf 1130538759688732742) (lf 48929945346057) (lf 48929945346057)) (lf 134704470204565) (lf 3162439) (lf 109961363914776)) (node (node (lf 1351817) (lf 90169483231246) (lf 1351817) (lf 1351817)) (lf 140752589668560) (lf 83567380201488) (lf 112162266251308))) (node (node (node (lf 10134560903) (lf 1130484879457419272) (lf 10134560903) (lf 10134560903)) (node (lf 175926223011896) (lf 129756331606096) (lf 175926223011896) (lf 175926223011896)) (lf 16443662547) (lf 1474723)) (node (node (lf 15944596496403) (lf 16845946950) (lf 15944596496403) (lf 15944596496403)) (lf 1053954476615417994) (lf 3293449) (lf 1144001175226662928)) (node (node (lf 253979) (lf 639585919782993928) (lf 253979) (lf 253979)) (lf 1108007568553951382) (lf 3539291) (lf 1144000075715149852)) (node (node (lf 3691405331) (lf 82473304375316) (lf 3691405331) (lf 3691405331)) (lf 8929278100447367282850) (lf 702645109250031640) (lf 14227767340)))) (node (node (node (node (lf 1204357) (lf 15033172014) (lf 1204357) (lf 1204357)) (node (lf 101717107859607) (lf 91270471270436) (lf 101717107859607) (lf 101717107859607)) (lf 7986864231) (lf 900805692213452828)) (node (node (lf 900803497552822404) (lf 85221547114508) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7822338331541218279556) (lf 936856481612562500) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 17114783987) (lf 13423108168)) (node (node (lf 1237015) (lf 1130538757407031332) (lf 1237015) (lf 1237015)) (lf 1712209) (lf 3178789) (lf 13690830864)) (node (node (lf 999903581552459926) (lf 7674737322161552801800) (lf 999903581552459926) (lf 999903581552459926)) (lf 1827027) (lf 3195245) (lf 10603560990))) (node (node (node (lf 4630585349) (lf 1144014369366474806) (lf 4630585349) (lf 4630585349)) (node (lf 1515673) (lf 11140792358) (lf 1515673) (lf 1515673)) (lf 197919140266056) (lf 918821190502998046)) (node (node (lf 112710479093893) (lf 1130517865612050452) (lf 112710479093893) (lf 112710479093893)) (lf 48933166964805) (lf 17181868216) (lf 14362001475)) (node (node (lf 118208171532423) (lf 1130537659237564472) (lf 118208171532423) (lf 118208171532423)) (lf 14430134419) (lf 3391803) (lf 819738698689380376)) (node (node (lf 15369412773) (lf 9396092940) (lf 15369412773) (lf 15369412773)) (lf 14967038111) (lf 3375485) (lf 112160789856286))) (node (node (node (lf 1105927) (lf 116561923440716) (lf 1105927) (lf 1105927)) (node (lf 4362575917) (lf 129755526299716) (lf 4362575917) (lf 4362575917)) (lf 17114718443) (lf 548908)) (node (node (lf 44531361898505) (lf 140754333909014) (lf 44531361898505) (lf 44531361898505)) (lf 114912455614661) (lf 3187075) (lf 10200743952)) (node (node (lf 48932092846101) (lf 16845176920) (lf 48932092846101) (lf 48932092846101)) (lf 1098995421161226388) (lf 3293515) (lf 116558433779736)) (node (node (lf 15771984011) (lf 108861181181966) (lf 15771984011) (lf 15771984011)) (lf 827459) (lf 2953076752) (lf 12214255660))) (node (node (node (lf 11208417415) (lf 1130494775062216712) (lf 11208417415) (lf 11208417415)) (node (lf 614467) (lf 852056) (lf 614467) (lf 614467)) (lf 7852564565) (lf 123158390014048)) (node (node (lf 99516071190675) (lf 851995) (lf 99516071190675) (lf 99516071190675)) (lf 59928551661581) (lf 3457297) (lf 109955994976272)) (node (node (lf 1269907) (lf 7305586267904576503816) (lf 1269907) (lf 1269907)) (lf 53332287348821) (lf 3440993) (lf 10469359644)) (node (node (lf 16308936883) (lf 9932832788) (lf 16308936883) (lf 16308936883)) (lf 7047258181) (lf 819738698689306648) (lf 1144030862041055276)))) (node (node (node (node (lf 1204359) (lf 12215287862) (lf 1204359) (lf 1204359)) (node (lf 9076653869361651925142) (lf 114360215797796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7986798631) (lf 10469531676)) (node (node (lf 13624270987) (lf 1130484879860072462) (lf 13624270987) (lf 13624270987)) (node (lf 1630279) (lf 114356189331536) (lf 1630279) (lf 1630279)) (lf 17114783927) (lf 954873085252239432)) (node (node (lf 47832447049751) (lf 1130517866820010022) (lf 47832447049751) (lf 47832447049751)) (lf 1513254010118275088) (lf 3211559) (lf 17046683664)) (node (node (lf 303139) (lf 140746615881736) (lf 303139) (lf 303139)) (lf 2056395) (lf 3482023) (lf 10603577374))) (node (node (node (lf 2483200005) (lf 954873077803057216) (lf 2483200005) (lf 2483200005)) (node (lf 1548459) (lf 134151559610406) (lf 1548459) (lf 1548459)) (lf 1941613) (lf 954849988058832926)) (node (node (lf 112160656171146) (lf 1130538756333289492) (lf 112160656171146) (lf 112160656171146)) (lf 57729796874311) (lf 25502318652) (lf 15033983072)) (node (node (lf 7896026205551489900690) (lf 138001863475268) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 64327403610133) (lf 3375425) (lf 83567179055128)) (node (node (lf 10847144912192639614982) (lf 882782498684698636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 23623114840) (lf 3506557) (lf 123155906297886))) (node (node (node (lf 4764803079) (lf 9371900864724097204300) (lf 4764803079) (lf 4764803079)) (node (lf 499757) (lf 114362497499206) (lf 499757) (lf 499757)) (lf 1958097) (lf 376867)) (node (node (lf 1225023080250851336) (lf 16845684774) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 114362699792580) (lf 3326211) (lf 98966515712016)) (node (node (lf 84122774184073) (lf 138005084799080) (lf 84122774184073) (lf 84122774184073)) (lf 65426915254343) (lf 3244369) (lf 9371900836136794882072)) (node (node (lf 11068316684945203691532) (lf 129751902421006) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1892581) (lf 286736) (lf 116553870213164))) (node (node (node (lf 13745036271623) (lf 1130517864806744072) (lf 13745036271623) (lf 13745036271623)) (node (lf 1663171) (lf 15838576744) (lf 1663171) (lf 1663171)) (lf 16443547861) (lf 109962102112320)) (node (node (lf 99516339658901) (lf 16846258284) (lf 99516339658901) (lf 99516339658901)) (lf 112713566560397) (lf 3277079) (lf 100059182383120)) (node (node (lf 1279055281468424204) (lf 108860778528776) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 53332287348761) (lf 3162467) (lf 918833290499686428)) (node (node (lf 6936804533563976614036) (lf 135249863294996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7852564549) (lf 900827138058944536) (lf 954863182198259758))))) (node (node (node (node (node (lf 286727) (lf 117653516058670) (lf 286727) (lf 286727)) (node (lf 1499191) (lf 91269531746326) (lf 1499191) (lf 1499191)) (lf 16443547813) (lf 1143997876691820568)) (node (node (lf 9740205143287027277830) (lf 1130537656016338952) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97926681115941660810297348) (lf 134156257230956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 69826975260759) (lf 1335360)) (node (node (lf 117110136348821) (lf 2097179) (lf 117110136348821) (lf 117110136348821)) (lf 130305886822541) (lf 3473693) (lf 116560312827920)) (node (node (lf 990895282651873420) (lf 130851011411976) (lf 990895282651873420) (lf 990895282651873420)) (lf 53332287234073) (lf 3342691) (lf 112160655638556))) (node (node (node (lf 1597579) (lf 13691682892) (lf 1597579) (lf 1597579)) (node (lf 171527639580696) (lf 134151425392676) (lf 171527639580696) (lf 171527639580696)) (lf 16577781927) (lf 86865915248670)) (node (node (lf 24740152582149) (lf 137998239465486) (lf 24740152582149) (lf 24740152582149)) (lf 118210990497927) (lf 17249001717) (lf 13691805772)) (node (node (lf 100615985504407) (lf 1130537658029604902) (lf 100615985504407) (lf 100615985504407)) (lf 5839167571) (lf 3457325) (lf 9371648634557661675544)) (node (node (lf 1368227) (lf 90169349013516) (lf 1368227) (lf 1368227)) (lf 14832804045) (lf 3252619) (lf 900806791725056030))) (node (node (node (lf 13221568645) (lf 14362001472) (lf 13221568645) (lf 13221568645)) (node (lf 2056383) (lf 12348883000) (lf 2056383) (lf 2056383)) (lf 7315497005) (lf 10939121708)) (node (node (lf 86871016292486) (lf 1130504671606538262) (lf 86871016292486) (lf 86871016292486)) (lf 57730333745221) (lf 9445881521099734106334) (lf 1144030862041055299)) (node (node (lf 31337759301653) (lf 1130533262130511942) (lf 31337759301653) (lf 31337759301653)) (lf 117112149942421) (lf 3547567) (lf 100065759117336)) (node (node (lf 1515687) (lf 76972793987084) (lf 1515687) (lf 1515687)) (lf 1153045214564942032) (lf 3506559) (lf 139646432821292))) (node (node (node (lf 4764917767) (lf 138005084799003) (lf 4764917767) (lf 4764917767)) (node (lf 17114325151) (lf 17181491270) (lf 17114325151) (lf 17114325151)) (lf 7986913395) (lf 112162266964044)) (node (node (lf 10134659219) (lf 16845930564) (lf 10134659219) (lf 10134659219)) (lf 12175328511995280900106) (lf 3547567) (lf 86865713807376)) (node (node (lf 101165338640520) (lf 1130538762775740532) (lf 101165338640520) (lf 101165338640520)) (lf 135804116066455) (lf 3359067) (lf 85766202294300)) (node (node (lf 1360112928808026126) (lf 882783599270068238) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 1892515) (lf 117653516083216) (lf 1144024264971190316)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144026463994478638) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 65424767508503) (lf 135249997512726) (lf 65424767508503) (lf 65424767508503)) (lf 7986815079) (lf 711654507528044572)) (node (node (lf 10268778629) (lf 16845471756) (lf 10268778629) (lf 10268778629)) (node (lf 117111478853765) (lf 135256305746036) (lf 117111478853765) (lf 117111478853765)) (lf 69826975031351) (lf 116553870237760)) (node (node (lf 7822230218758660702340) (lf 137999715860516) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8707854109071898132620) (lf 3473695) (lf 116553870213136)) (node (node (lf 157232243359758) (lf 7305658325498614562824) (lf 157232243359758) (lf 157232243359758)) (lf 1810643) (lf 3309929) (lf 139648446742556))) (node (node (node (lf 872488965) (lf 918834384642506806) (lf 872488965) (lf 872488965)) (node (lf 12416622745) (lf 107763280150566) (lf 12416622745) (lf 12416622745)) (lf 197919140266084) (lf 86865915412510)) (node (node (lf 42334217805837) (lf 1130494775867523092) (lf 42334217805837) (lf 42334217805837)) (lf 8486466154191170060422) (lf 140753999134904) (lf 1144026463994478659)) (node (node (lf 100615985488019) (lf 138001058037816) (lf 100615985488019) (lf 100615985488019)) (lf 16309199059) (lf 3211577) (lf 86871619387416)) (node (node (lf 10773348923200854310916) (lf 108861046964236) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 17114603743) (lf 3449251) (lf 1144001175226941470))) (node (node (node (lf 11074183301) (lf 112163608428616) (lf 11074183301) (lf 11074183301)) (node (lf 2056347) (lf 114362363281476) (lf 2056347) (lf 2056347)) (lf 69826438324271) (lf 10939269164)) (node (node (lf 10604372102) (lf 137998776467478) (lf 10604372102) (lf 10604372102)) (lf 48933703852041) (lf 2105599) (lf 83565836697616)) (node (node (lf 48932092846103) (lf 140754334302278) (lf 48932092846103) (lf 48932092846103)) (lf 1098999269653364932) (lf 3293511) (lf 9371846792941266337816)) (node (node (lf 1515657) (lf 91268994875406) (lf 1515657) (lf 1515657)) (lf 140752589652176) (lf 107212584452112) (lf 1474604))) (node (node (node (lf 13355786375) (lf 1130485978969063432) (lf 13355786375) (lf 13355786375)) (node (lf 21475369020) (lf 130855843250256) (lf 21475369020) (lf 21475369020)) (lf 16577880275) (lf 1474627)) (node (node (lf 46730922074131) (lf 16846028880) (lf 46730922074131) (lf 46730922074131)) (lf 1679437) (lf 3326217) (lf 12079955984)) (node (node (lf 221203) (lf 81372987424776) (lf 221203) (lf 221203)) (lf 1108003719927611542) (lf 3318163) (lf 819740897712652316)) (node (node (lf 11289920813158002606098) (lf 90169885884436) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1876069) (lf 734173610880778264) (lf 14362001452)))) (node (node (node (node (lf 1335429) (lf 17046683694) (lf 1335429) (lf 1335429)) (node (lf 135801968320663) (lf 101166076067876) (lf 135801968320663) (lf 135801968320663)) (lf 7449927751) (lf 900827138327379996)) (node (node (lf 1006739467) (lf 137998105247756) (lf 1006739467) (lf 1006739467)) (node (lf 8412634141899923931268) (lf 140750642413636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577880279) (lf 13422362691)) (node (node (lf 30238247673875) (lf 1130504672680280102) (lf 30238247673875) (lf 30238247673875)) (lf 44535388905489) (lf 3195173) (lf 14227767312)) (node (node (lf 999903581552459918) (lf 1153030365385375752) (lf 999903581552459918) (lf 999903581552459918)) (lf 2056415) (lf 3244397) (lf 954849988058644510))) (node (node (node (lf 1409392645) (lf 123157516910646) (lf 1409392645) (lf 1409392645)) (node (lf 1414163271698956314) (lf 11140923430) (lf 1414163271698956314) (lf 1414163271698956314)) (lf 197919140249672) (lf 10940039198)) (node (node (lf 85771370446980) (lf 137998642118676) (lf 85771370446980) (lf 85771370446980)) (lf 57729259987013) (lf 2089211) (lf 14362894422)) (node (node (lf 118209782210711) (lf 1130538758749208632) (lf 118209782210711) (lf 118209782210711)) (lf 1744981) (lf 3506491) (lf 918817891967926296)) (node (node (lf 1026919682161262724) (lf 134149814779916) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 17114587295) (lf 3391869) (lf 8265060166213724373022))) (node (node (node (lf 1006706695) (lf 117661435084876) (lf 1006706695) (lf 1006706695)) (node (lf 4362575901) (lf 134153572876356) (lf 4362575901) (lf 4362575901)) (lf 17114718439) (lf 139646432993324)) (node (node (lf 44531361882121) (lf 11007123492) (lf 44531361882121) (lf 44531361882121)) (lf 110514274869385) (lf 3219847) (lf 954846689523597328)) (node (node (lf 48932092846089) (lf 138004547862616) (lf 48932092846089) (lf 48932092846089)) (lf 9003002017000365523092) (lf 3375437) (lf 117657945423896)) (node (node (lf 59926403964965) (lf 114358739402766) (lf 59926403964965) (lf 59926403964965)) (lf 843843) (lf 4496654352) (lf 954863182198259756))) (node (node (node (lf 13355901063) (lf 1130504670667014152) (lf 13355901063) (lf 13355901063)) (node (lf 680003) (lf 15838576728) (lf 680003) (lf 680003)) (lf 1675403390463279188) (lf 139650057355331)) (node (node (lf 99516339626131) (lf 1269864) (lf 99516339626131) (lf 99516339626131)) (lf 12248998395249496195084) (lf 3522833) (lf 360464)) (node (node (lf 1269899) (lf 90169080578056) (lf 1269899) (lf 1269899)) (lf 48934106603593) (lf 3490145) (lf 954848888547033116)) (node (node (lf 134702591025301) (lf 9932963860) (lf 134702591025301) (lf 134702591025301)) (lf 7047258149) (lf 819738699561877528) (lf 1144031961552699436)))) (node (node (node (node (lf 1335431) (lf 109963242963008) (lf 1335431) (lf 1335431)) (node (lf 9076626847213796245654) (lf 11006574628) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6912794663) (lf 954848888547205148)) (node (node (lf 7453250302387237781643) (lf 10403037198) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12027736550504451858498) (lf 1071971067906162768) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 16577781975) (lf 963880277192015939)) (node (node (lf 84023517546404981246148614) (lf 137999850078246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 123709085556937) (lf 3260711) (lf 1144030862041055248)) (node (node (lf 319523) (lf 140746616012808) (lf 319523) (lf 319523)) (lf 9224371956932425629850) (lf 3178869) (lf 1008893184392413214))) (node (node (node (lf 4630683653) (lf 1144024264971190336) (lf 4630683653) (lf 4630683653)) (node (lf 1548443) (lf 135251071254566) (lf 1548443) (lf 1548443)) (lf 7315742797) (lf 963859941058854942)) (node (node (lf 112160656171140) (lf 10403102742) (lf 112160656171140) (lf 112160656171140)) (lf 57730333745223) (lf 25502253116) (lf 17046986878)) (node (node (lf 7896026202252887867526) (lf 1130538759554515012) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 64327135043605) (lf 3408193) (lf 10200924184)) (node (node (lf 15503646887) (lf 882782499758440460) (lf 15503646887) (lf 15503646887)) (lf 23623114832) (lf 3539325) (lf 139648580960286))) (node (node (node (lf 1543626759) (lf 9371909871923351961676) (lf 1543626759) (lf 1543626759)) (node (lf 499741) (lf 13288276038) (lf 499741) (lf 499741)) (lf 2105581) (lf 1335342)) (node (node (lf 1225023080250834952) (lf 12348489755) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 110514207752328) (lf 3350935) (lf 85766202163216)) (node (node (lf 101715094462613) (lf 138005219033192) (lf 101715094462613) (lf 101715094462613)) (lf 48934106488855) (lf 3277139) (lf 711654507326717980)) (node (node (lf 11068532865973856059404) (lf 130851414065166) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1925349) (lf 1335312) (lf 117653516058668))) (node (node (node (lf 40133315338247) (lf 137997836812296) (lf 40133315338247) (lf 40133315338247)) (node (lf 1728707) (lf 16375513192) (lf 1728707) (lf 1728707)) (lf 16443547829) (lf 109955995164736)) (node (node (lf 117108525703317) (lf 16846274670) (lf 117108525703317) (lf 117108525703317)) (lf 121510062301381) (lf 3326231) (lf 4295344144)) (node (node (lf 103914386137229) (lf 114358336749576) (lf 103914386137229) (lf 103914386137229)) (lf 48934106505241) (lf 3195235) (lf 12080873500)) (node (node (lf 9002857885867424759972) (lf 882786896731209748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7852564517) (lf 10201096216) (lf 1008906378532012078))))))
set_option maxRecDepth 524288 in
private def p15809 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2d261af8b48969714ec27f4b4984e6107c5a4835984162ce210fc4a1043d0d561aa838f06b1106e034841a853309e414c4b49966a0a8a5a3c3a903052d1610784929687082c0de430584f20134182441b88362cd40444b4180ba15462a880848113067c04444498872112259acb350a9d0c16183829685fb0c1417e839e967f105c1504495892a0fb259ec05d08352c1e29d85ac8aff16cc2bf83da8b63167c2d2c5b10b490ac625082b095f70264065441d833e016c044c41d160d021e043800101112be61388035050d1546277853b0aa22c0a0afc15f15f5152657c8548967700d41b84b39833e107c0de45918a9e2cd40dd441b84e6106c1ae82a28a47164429144fd8826082c27e8aed16612cde0fb810e966b15bc2904b33860e02ea598c3f108652cbe277853b0aa20a82596c433165728ec2c4437184e20ff419c828686df0dbc1ca837095d301e45744b29865a0db2593c33b050d2aee13c8aba8007016408f800301092c9610984fc8b2314ec2c8842e96472c6402e858f010a13b62b784ec8443109403782ae843f087c1218220939706744e544fd833e13f2590c19f041a06f4576843489fb104c03281bc855309ec154423b8b3613f2102c0730559080e102823b040506360b684c30a22063258fc129076a0db23e4c0ff07520d4a0a0c25904ba1f2209ec141003a04f2084c0e702112c4e1928b12963b008c0598abe963702b428c844703be16ec293c59d0a4d2c66208843283d3074c0f44b17881206da1a3c347073d08fe04c80b6832f08fc11c83b1032d2c5613c8409036e03dc083802d01660a6a589c4d307992c4629d8590961f104c0348b0d88662c2e2c485b10a9a0a820d7c19d0072076c0d74b09820e08021e7c0990175070621381c0879b0f3c1c683cc8a7308dc2a38538830f05c40c3417782ee05c405c4b07841a06f2582c01f07d92c0e20f82a184e60a822d1c59b0b452be62d984ea95db15f42c44abd8a9a16c4274446f87da12e4237839e8b6f08dc29e85c30a6513862db84e10ae60ef2531c25704d90a161388284947716c42a64a0b833a06ba236c4b908d9281e13883f5058a0a12236c46d073d272e1fb803d0361236e1fa82c7086514b6113851b0b6214b2265c0e7021502fe1db8267099502f605e8013017d22fe1318abc89af135c1de4745874e0a2418545af896e0ecc25184c8823305b408c818c8a33097422384be8a2f0964280c3bf09af09bc0cac5770af2150a0bdc1730329044e0b583bd067a05ea086c10d002a044a214c051052901f603b807c86931314067c5c10ae101fe2d7850080fb09ec1b384250561001e02c805b00ba01fc06b807d14ba282c51880cf0816001a10ac3f7035d001e53080070002070c57c40cf80aa29840d38007000207040e18217143629941fb840f14c501f602c805b00ae015413d807d117e272c5038429019e0ac457083b504c6065203ec27b01ae016c02b805500fa275c51984290a322b8203ec07d00fe016c02b8055042a28ec2118aed15d60b54517421580aa2c0c22e89de80fb035c03f805b00aa001c000807d14662b845358215042e070c2068a1d07ee10cc2c584d70a2e06bc0ed8a6d0557117c259407d80b6015c02a807d146e2c0c4ed407d84f6236c03e807f00b6015c02a8349139e2bb40678a2f05aa0aac09b81290e890d2602a842906922c0e570842904f61466067813705610d2657582d513a614640e189cc868b0d141a4839e95e300240008af0960312042584aff84b209ba297caf30a5d2bf62d8858895f7039c09f44cd896e1332298c59b0a61236e02c805b00aa081c57d88db15c2281a57dc20701ae01fc02d805d00aa001c0008a5d1462069c0e0840b0386298457cca1b07ee298e219858b09ae145c0d781db08c2298a46dc0d700fe016c02b805504f62be451988db139e237406780cb0322004c04e8aed145e0b5457582ab07ba0d9414b82ff073d2bb602a8a3704f62bec158842515d92bee51b836715db28fc57682f508c228e257cc20700aa2b8257bc43315e6162a57ac40900a60a5a579c5b30a2d2b7e02781fb021d146620683f5000e000456f8433015a16440d784df89be146204fc177013d2bc61fa843315a60a1a577c27b05552bae13d82ac95d309ec57544e78a260efc273857a8a172ba42854aed881e2b5a575c42905592ba62e1857095cf041407c802c830b0ea40c24ae5874e0d42571c27b05612b860d38429038113c62d384f095bf103456b44fb8b3613ea2cbc5a70b2d2b762d985488ac7170c2b14adb8a0a15ca292c5b90a492b66559857295af002400083f5050a2b562198ad38a9216cc2c54ad189ca16f2567c1a903560942271cac504d9036e27184f501b52b3629f85058b721412565c27d04fe0e7a564c0eb08e60d4a563c16b02f5056e075815a958b2acc29f4ac384c22b0607e8aa6957f061c0c18261021d2af60b9812703292aee20282988afb16c428d40cd819a006c067454589ce151226ac4d50afa0f6a294c5c30a512ae6073802c956f05cc0cb4ab5865a0d4a559c5b90b6d2ac629e8aaf8b86142a288c5c70af214422e0c5c30b812ab61ed85890b6215f2555c5c10b8614f2554c25702d609bc054854302fa13962728508830b05c407f8184954f05c40c24aa582d6095c0bd4aa382da0632550c09302d1) (q (ReplayFast.packedGroup 6 0x8020dbc04f036d2ffe1fb803316ea0f425fec1fb02212fee2c583d097f3103c2194bf786020a5a5fac157010923de1f1844a91d723ac15b88f697e70bd4165828497e32d3c2c84bef95e6162c2174bed815e05f25f5c4e3097d2fa61da84a1026e0db204ec3a9013a02641cf8241030d2f9e098813500592f961968350836f07ec0db4be384f209f41844be184c60ed409b817a97bf0ed4094819297bb0ed4094817a97b72a5456d83bc97b32a5456d83be89ef13dc2bd4bd7816a062254cc18f0a17142c1de4a9584b602a40be499b952a266c15c8a98955b2ab42184343864e0de41a14bd581fa080a0dbc407036d2f4e24d83b309912cfe07f8b3e978309845e04bd181fe0d425e7c3a515852f3655584c29797134c1e44bc98a52079a5e3c1d30ad52f161d783c8978702840ee4bc181fa06025d5c0eb17552efe24e84c8977b0e845cd44c1888e13025ddc3af09a20f225b2c11516c92ee60f88200976f2b1425e4bb5958a12fa5d9c10106a52ec62028296975f03f41004bad865a0daa5d5c47304012ea60758202974f130c288818e974b10941544ba3865a0d3a5d0c107154d2e7e29585c6973b123c2614b9b875a0f2255ecabd05ed2e661d083c8957b156c2834a13884a0ab24c7c115090a08724bac07715dd25ce27a850e80cf284c4ba806900ce25ca4baca13131e01944ba4a1380b2016c02e8a12883f016c160841f010a2af41514b978a5e2dea55cc0711571001e0428007010d2e562098b9387ee10c2593c0730a6d15260188b550a922c9a1fec33f07f92e4601a8582971f104c2194b8d8826236a5c5c3f700662d7c2754b8188122e025a1c40116852e260268294970b00bc5c24b878812014c14d4b858106152e276854a970700d404241c1805e015c0e04b8180a60a625bfc1e50b3516062c080b696fb05140424b0d881a2c322e1c0510b8515a6026856896f70ffc0d84b7983e20872297c52f044d2b5656a828496ef01ac57d4b6f80d2104c1fa82b71619010602082b716de06c25bacb5f0b152dce1c6836c96e30f7457540e9824603a25b7caf30b162c622a5c58f07a1137e020840116de152c26f81b096df0cec1434b6d88262bde4e583f715ed2d7e57981b0969b082c5b34b4981fa09845a3c3ab154d2d0e02081b08627016c5aa430d861a0e44189403b8b3a00ea59ac26304392c2e2088b0a8697019c1a54b2d877a13e42b94b23869a0a6a590c505154910d60328b42885310d42144b1b84ce0edc55b4435947610d258ac20703792c46298822695a72b742c588da957f055450f42f187e610ca01dc03b05e10ff61fe8286957716242be8b58940f07cc074490d8756060a485c35107320c2a21bc297052a10141a944358b120f4621b83d10869170e1a68aba8b7301bc57745a985d2027a2d3c90b121a0e7a2cecad30b21166e20981ba8b230fd4218458788522cd459c42f185e2281a27dc3b1156d003e27d800e8b0b104c590458385862c8a2c0c1a5162915e60b88abe8aef104c5af4417882e16422b7c05b169915b60348b488ad7097458d456984f22cb22a3c2bf16210d660348358842b067410a418f82da063a0d8c19d036105f60b5817c8373067c0dc42a384e60a8a0ddc19f0375144e2a3851289ef151c27b452b8af214aa29dc5790aed137629d84dc89b315bc26c44db8ade136a2b2c56f0ac9153e2b7854e8ab716742ad44f58b3a13d227cc5b909f108de2dc823681cb16e407245598b72156229ac5c30a690cae2cd832a83df166c0f745678b3616a2173c5a705cd15762d3855c87b7161c1ed455f8b0a0f6a2aac58307b5154e2c083da871715b41c545358ace0e2a295c56b071513e62b4838a8657157c19542e78aa60b9a26cc55505cd08de29a823683df14ac0f740e589f20392007c4d9001d136e26d800e89bb13740074b3f82e22d1a59ec063167d2ce60348b38844309ec1104b1785822cf2102c27b04092c0e0d28b16835f0fec0d7442980d22c0a0bac279085103a60ba80e888e312e423844c7896e131a264c4b709910bb613e82ec830305c40c0418382e2060a0c4c171031106de0d281b6852b09e414a429b84f20a6a21dc4bb08750abe13d82ae832705cc0c9419982e606625b5c25f09790a5e13c8296852709e414945b3884a16ca2d7c2650b5d02fe25b80be95c301e45704af584f22bd25b4c413160d2cb61818296853f10441398b2d053d0486090802c960f0b1c5834b6787ea06f6209819f15da06f259bc0e7166d2d96075816296c70b5c5754b27858e2c9a158c27b05612bf6037853788462baa28dc4110a362bf458c430588060c12284c509046e15e429b454d871e0da228dc19f04e6146c2a681bd0546081c1ad813e96c304fc01180ca960f00fc46d8ad3164d13fe58384fe96bf0224576caed08652d761fa841116192c761d58b1c8ac316e42b04b2784e20fd45934b5b834e07425a9c05b08662d3c5aa434b84e62d4a1a3c34b068d0a1e138828696b3067c0de4b43833e104c5a14b5788220a822c8c19f167e07942c84b2f88222cba0e0c0d1010501d603a81a7042e07025aac03102a602125a9c35f05452d4604d839e96230fcc58c44ef89de2c442184b4f962213ba2d9c27b00ee0d9c15742ad84f601bc15645958b6616525a6c20d0a5a02222ccc5a70b3114ce2e18533046d) (ReplayFast.packedGroup 6 0x12e02583ce81d30cd40744c518a321b92081c261020601340c04ac184c22b0410081ff034a3142631c25904d9315603a836896b706945ad422f845e040455041f3852e005c1f640e983e603a247bc3dd11ed133626682670b6605ea623c22304d925a66238969136203444bf496981a603544b44c4793ae268406b896a8a17142c5514c3580ca1c0a5f7c26102e22b3c6238250955711cc1264111803630d200ec01d0022044223cc47915552ebe1d48bae8ad7004c2b540fb875603ec5f74c49818a025a61cc53d0fc12fbe05a8182892f096425f4333892e0ccc1b4446f884a11ba063c025003e031a594c49b16512f5e1a8835308fa0a5a5e1c25718712c765638b6b01d62c725dfc3b516512ea6242822d04352c762398ab481df133c0774b0995462b961b084c2895f11cc2574aab88fa0fb24b9c025002e02e246fc27f04f20d3a42cc9e9138a03444cc48498036004405d4357874e0c441cc8356906f11cc258481588e62ea23ffc48509611fc607581888f6f0cb43cfc28915c904ce19683a705120d3a097c133025e00b23ccc3a71569012e024804b04051e365f781b08eb3099c629456b8022032a08cc231023108f61d5826117ad049655587e08233046440a87f103a615ac12e878d04c205c43ac81f104c6212442c812515fe0eac58e853f030e0e5c2928ab301420944624823c826f098c09b4759902a1fc43c681d30ad60974130884910b220dc0928aff07561d6429f8187044a2acc05088df097a11cc4b9474189022c22083c4810752041a08cc78d109204943cc8119102a074c0f8825504de14fc55985250a7a2abc2df8c3b04c21edc1d584bd030e11cc0508bc282330954137853d155e318c3cf874102321ffa4c7caaf0b82263a5dbc265177d093612c824c847b07740d6823c92e7149463682368fc3097413747998fc209641378ab10f3109365db826e820f041c55a40d992e603620efcc5503bd027e126809e8f1b1e344248aa90fe131be0e981dc98db07ac5e1cbc303b92b165628b6a98af315c54a4c6b8a062abc61d4c69959a09b2633c25701e303c4563447b84be12620fac333092e11ec0fa4c658b8a130a4cac2b71329045e0508116872b0e540bd45118086025210ecb9d023a144208bc4e5167503be24e8c0c81cb045c07780e4826f128409b821c98670ea461942f385e612fa556c489091a2ab2630c22504d931761188a4a8f8b096425e47998f3230ec3e24c098902040410140bf817e11546044c39989a12625e1c1ad03fd2dfe12b8498824b08cc09245118a222a8a4c7c4c3131e2a8a560c1ab188d1ef65688b3a824b0964137853f15662f0c0928c3904b209bc29e8aaf031e1ef2092c26116922f04560838d097a11cc5bf8bd504863172090c12502412f0e12c826f0a7e1414630450f835a2f0c0c440db81b6143a631caaf18761ef2630c7f1152a1e3262fcab115451f2619687c898bb2adc02583ce98b7097c62b8ac697af040c5eb4c59835a07f262bcad116d53156293850698a72adc04c8c3697932bfc0e98bc90a793116622850c98a303dc081802c989f133c24e84b2989b2b341374c4b956209ba584c26116112d86558818e88e3303424e8b60847b092411e81fe83eb07d42384c4988e612f2623c1f3005930ae1d3828918560d3a5d0c25d152a2b4425f4b1d84c22e8458e8c36988b141454a4c43820230a2620c04d05c530fe5538187009202ea61ec27904f60b7261dc0c5031d30e640a80c50f7930de0bd8ab700e2032a5b0c3b704ce30340bd8ab7093601c45b04c35804604fa184c289061113361db8267099930ce083818898430ea46104c27888e309a618cb6b01d611cc1aa45bf84b214642df854504dd30be1308ba0985b04745514c2b87320c22614c28906a9309e05681de966b07c459a4c2584c22a9a2c0c0530b012c1615e8b0497eb104c598409d82e202725f5c25917d52c3602d8bf48a930b1c2a44401857a2c32020c4010081308e1638b6696bb0adc5ae4b1d80262c72600c481180130561d48c1497f30fcc5fc42a180ba0a825d7c32d17a12dfe1308bae800f00bc003431385a60c4a599c05b16fd0cae0268b3282df09dc19540e582de03920f7c1a303dd0b9e13a82e689b309d426c4bed84b62fb259dc25f02f90ff61648b3a807f00fc1fe44c184ba13025d0c3a917412c8e2028b229607014c581436d89862a8c242811506d93086553818701322b9a600c1f1020e300260fc5bf183b151457f4bab84be14145598ac717562daa60dc0f11833097c5634c17875e099426443c787460c8c1e34c15820e12041a94c13893a087244bc4cf017d225644b8895073d30461088532812f063c4b980dc801f025c01b800e981f046c55140cf877a033c2614c0d876e099c2644bb389022eca093c12704c60862605c3ab030d1266055817c892b126424a4c0984ce0edc05f84c908ae1252603c03307ee160a2cdc05b0b352d0e5798b42964701445914c0580da039c0ae813e960b01a458641bb95da06ea381c20b0379105e03484168ddf008458244198da203c436e430185aa0c0457a40af8dde02bc3814177809a0c0c0bb42a185720a8201dc419058a00ea5fbc25f097d03ce2938540801f003c079441f829a0d7c20f44038806011c16d8bf691d723ac4724c03856e10442c84c018456))) (q (q (ReplayFast.packedGroup 6 0x247a02cc2cb07ea00d425d84b9080e01c420784330b1616242c78add0afa13b457c8285083a0cdc1778483036607ec22588af1246054402c80851122015c1e788a280e3101c16583f509760e7425c824f072e0e4c0d2820b04f60fb4237840b0866162c2c78add09da2be40388227866e07ec241420b85960fd401a891b171e163c2768067128501c649488bd00b6054411d405389760e741278397072624fc49c827b08dd012e470820b044e0a8c001805301ce0b0c025829d005e01c41f989590a962c32038c02f05862e3c2c1858f0286055c276851b038201c445342a380a60d341ac429d853a325c1f883f31132258418388f6853b2384105822700a6012c1618b0e80970b0c02e8c97123e0a740178891160606dc49383f30a8e162451d8b17125210844928b3d0802228c48e830300950a7648f81570b060fcc0db892680a70b0c02e8053123e22bc2a58b5480a70c04161805d053a325c0e6805305c215441618031054622dc45a8305083622e445e83f108422c1445d405386020b0c64b8053055600c415188b70606106c1e788bd113a108420b88ba86b30a742048053039a0a6c5c0832105c10c060ab8151116d0aae1618b40854700bc018888a844f082c0e68875039a21fc15f84288417102413c81cd11c212ec1ce824f072e0e4c0d2820b10ea21ec2378889041a089c43f84b1192e102c0e6845f036e220c436894f02aa2c442c64227872e10240d28279072612ec1ce824f08de12ca105cc970416089c48d894700b623dc23083071282224c16880d71709089e10588e1081209e425d839d049e0e5c1c981a508de0aac4918a8912ae016c1698584841723840018227192e108c1cb8409034a09e41c984bb073a093c237807707e2102c151820b11b90a8e1f88c97081624a44b2895b00b60b4c0ab8b310376163c0f284ed11520c4c00388bd0546226a113c3f111c2325c20580031236082c4a684211292089c2c4858f0afa13b459988a500e2250c16981570626001c4598893054702642c04227992e102c4a7420b8a461072033c2d31619000e0e6800310ee245c49988c700b6104c03389370416089c49585910b1e13b411d814d125d089e0e688771266082c02d84bb073a093c1cb8393034a09e4204846f125a2c2c0e688771266082c151822712690a8e20982f0844f0e5c0d28279072612ec1ce824f081211bc49681b7116200c420f892e84170b2c161892b125a109464b4067839a000c43b891700b6231c4998b250a4215f4276858900ce0b4c497406797f224d40db88b100622df202cc02f07e22fca001c00300b2019c49088cf029615ba033c003081e016403383d1085e0b4416582c307e2082c2b7814b193d082e48e891912360c0449140678b1216342be8531083a2314107822680b30734440887510de2c942be85890a3e159c1068413039a10bc1e9849306c221fa001c1cd00060164440887510de22242098435084a15f464b858910f2236c43f405984f612ec1ce824f072e0e4c0d28067124223144948059029610942378c97080e2464493823b123e082c275406780b6019c205842512be234c21a814b0a4215f4276858912960b4c4ad423b85962e0a033c05b04f612ec25c81a5192e0fb41f7840700ce08ec209805b0e0610cc46488d1119a082c2c5423b80ce233c49e895d029600d404284eb12aa082e56e83fc80cf019c49e82c912a9019e16982cb1275000e1258247043207342748c971936019c1058003110221d45a688788007082c00188d4841712e425b88cf11a6232c4648b57094a0d6c1518b2b1805000e105814b00060d6421a8944800712e425b851f0a4208ec2768003010a0d6c01a84a5127d235649088c5123624640a583f5172113a60e68067081623544908875118a246c1618ca112ce13a2650c14b0586021401888af036e249c178858912cf28ec1a5891e91ab102c0e6806711aa10844af888911a625341618435029614842be84ed0b12252e04282f10062259c0db88bc91ab102c0e680670856252c105886f119e232c1618b0b11a9327e0ab88cc9297102c5ac857d0b12327c4a5494f87e210ba4a5c40b039a251465082f1129e129c4a54ca190f60b4c4a14c9f88162d642be85890a3e14c40e688d5193e089c44082bf1939327e0e683d11102089e0a5822691ab21bc46782c305e2235425388d0993b2554161887e9937326c43f8943057224ea64dcc9b10f20b0449c4c9b856a0b2443d48ef91e60b344774c99884a0d9c252406991da01a446e4c97897612e40d2827908120fb25abc4110826246a031c06316ad32562028c828377104c0dd4195877a06541364c938a7e150c648c505156614ec0898b6a8a5b14b459c4c8f80d60252041c03301053236133817a991731345524c8986ea0ef25e6cbcd15fd321e1d0834e87230e641c8834e990b0eb45d64c8387422ad2640c259077e15c42b9857b0b822acc2a284c3097a09b42428c7f88e6088c2584c7d846a12d2600c22b189d2f461d48bd08c7f0984600451b80d2146a2f7c63f06fa17ba1a4c349077931ee2e181fc9813097425e40f584663022074c0f501d131e60628a9895a32b4428c4c778a321bca63ac7d3043a1f7a21dc04d052d07560ea843a98e7095c2804c71848608e40ff40158046005405d4c3384c230ca636c25702f9) (ReplayFast.packedGroup 6 0x162c4a7408380b6020a01fc90908c6242447c803f09560a7201fc3051212071c01f88f911ba000c0be8b8f0b162bcc2548359122905f647c81c7007e23740be826b03c623e40e388dd0826067c57983710afd09ae01f869683c724240e3845b007e23e4182833f11ba08442098223096e119c24484330b1212ac2be886712c620fc2cd81e304b216dc13543719212071c22d803f11f20c1446e8223096e0dc441f825904d614fc55987e7088212fa1b8c413000610cc2c4857d0b36113c4888359806606c219fc30511f200fc48481c708b6000c19f8911124a0fdc02d81bc867f0c1447c803f1212000c1ac805b067e0c7c254891486b3071c46e433f881a000c02d8b590afa16245fc831f0956244a18fc3f703790c160e788f9007e24240e3845b000621f443a888510e60fdc582887b037621ac001887308262e4c2c58af3060a01cc57d4305800621cc43481af08be220a167c3f70377079403081ba807f00fc4a98955059e073c440403f839e00fa14ec00307ee0fcc489403f807e0b44169895084fb0e4c1cd843684f7000c46c42799656151a0d9c04500da057404a417d8b162e3a09fc257189a05f2010caff156230ea00cc29d0366006413e868b027e185c01082790c4504fe18f813f0d160d64010833f060a09e613d827905ba0c54640431f8ce20d64240831e86b304e4345435784b20ef406785730af6121455985450f8a31fc136433f8c160e0c364433b964215ca19cc3af098d0c7e35983830c010c1613e83048617138425f430789a60f2a0d9c1b30d790c1634e83830bf9036e06d818e827f0ea446f413984b2135a015c2c31321008614e8021099e04e2010c4cf005600841838bb7027e0c14646863a860f0edc31d83058d6e1804182837d0a15046e1be811b0a150c1635b811b0c0109fe5578c2c82732f4c133827b0056008413f84cf0b5e0ecc24d813906e50c061338bdc85eb07c41328c1285832b3456342bb84b2318214ec27d053a1a6215cc319077d0a8e1d6836a84fb09f415c82bf054609e452942b984f20a8c13d8a4c854709f415a82c704f62982143c3b1050b0e941e4427d94ea09e413e82b714a109f613d8a5e842f0b0410b4227856a0afc4c9421785922932105ca5114be0ae44c041b383662c4c34c41b384f609e40d9821711d6082a10bc27b11da0adc47c420b8416085c13d8070842f09f413f83c3078a0e7a105c1b304f6299c15a8a7a836706cc13d82790415006610b827904f6293400c8a53057e294210bc019042e0ad415b8a74842f006413d8a61058e297a105ca4d057a294a0dac2cb132905e65688bec804f06840d1823680330a1435e86990416089c10b82a302f2006401380b9050e0bd40da82ba85eb29a41e28a7a850f00640bc80270d32082c05c821705460c040da82870d4e085c34c80ab05ea2fdc2de84e518360a742e74301803205e40138699041602e411382a305771aac2f280ab064a26c2143c27d04fe22544e283c31391089e14282270d790a1615183bf05760a1c10b82790ae61414559828518322cec5b58bf701d60284239843d06ae1aca15dc217057615cc2828ab316760bd45fb42bb85460efa143c2a3077e085c13c8573050a0a1c3554217854606cc13c8217050e15cc1df86bc855702ac55e42178556085c15181b304be1b1435583bf0ae6141424c85e48557085c15181b30d3209fc1558b6b0b7a139429d8c1901d61e7c1df86c48557085c23986b3074e237a14ec27b04f2024c16f4217854606cc14e83bf0ae614145598c1916d60cf410b41b3855606cc13c83c3078a239c4728aca855709e4527420b863e082a151c699062a30f2105c3a304150a762f481190ce90a1e2828ab318623062142c5051566306419f8b6a844f09e413f83a1044e0d44127c47301d6316a113c27904fe321a10bc27914a1082e13e827917c60c2c21e81fb81421ef45fb41b586720cec62d41b384f2296a0a8c6ef019504460218c4080e301c453a8a69057a297a058c0b113e60ce44fd40b1867a0cec52b407180e229ac15f8a5c80e30b3415d8a6080cf08e40c0405980b606ea029cad306e100c602e803102a20212005c59f0b421354278800b0161000e0e18002809f0f445a7823a809712e425b8427042e129201fc87d059a21fa011c3f505962be2001c1cb11f2238400181cd048e092c025803f10ea21e420983f516de21ec027800100c221ac03e821b1112083421781cd11120fd420984b90b16162456e85a500460d6c249887f08ce0b1c5838887050e21b42038226804701dc1fa81cd04820e4c4ba8afb030e032c15984b10026008c088828702d20cdc5fe404f839a2dbc43d8413097212dc02785890afa02245ac8889040e3262027c3f5082610ba01fc04b007e01745ae88e6807f012c4708003034a00fc48c805b009e1614169893a809f24e425c84b7127e014c1b384250b660fbc25282b3162900fe470800307ea0b2c02c81b3007e2b742c58433171e2d5c03e8928807f238402c82cb07ea00fc276858f171e01c201fc8e100b20b2c0278067124e00fc457406780b60c0411d404f87ea00d41658af9066e000c47080590366069402780e700e2016c033823b0286043c0da88ed09760e741278397072609ec237895a83670b2c1fa840f0866162c2c48add0afa1074038c92707fa)) (q (ReplayFast.packedGroup 6 0x60c05d8071034e069415982890216034450a89f1146a137c517410b94ea288452984df13ed01c603d81a70356086408a821b090a005c00f80950442049c0858071062a037c27984f5155e150457f8aa30c59042e3508bcd0cf90346209833705660a240688af116cd034650c8af713e5032619b81a7002e007c0bf815d069a26a44d989b5012a26b420982b315e2308a034c1a7002e007c0d280250726090446c88dd11f22a9c61f83f7082605741778095056606f456b806905ae239a01dc025002e08b400f8029136e02dc48281a7147a06945138903035206ac103803b04c6049c5ad8a7f04a20254209817f05662bdc4fd403b834e28f40d28a27018e27840308a7f07ee104c55d842e807318a406286588053197c085803b007202a405681a502a22c6c01480c9018a18da064c0a10192073c1f840299636099405081a7003e00a40d5821b0432274425180d1018a04ec4bd860d030e18ca0a8c01f004a032a085c039015202b401d80a10216062c063815104720764062822d13a1076632d8c0b0c21054601c803b02a2069412981d911b2235c567410b807202a4056803b01420094085863702e630dc1cb8acf04a6054634386bf034e06ac134853d0b822ea4261410b8472098c3068c0b0c6503264e681db13b900e6116803b0c8e00e41318625018e03144e84039834e00ec51681a5142e06ac103821b043200e428a8af30afa162c59c8a430b660acc5ca8a46807300e410a8a468077194c11180a1002e06a401481ab034a02b405480c90076054419f83fd0802076c46c825105620c841868289059e042c1148abf13dd10060508017035200a40d588fd04a20ac4190830d05120b3c085822913f2055453b43fd802e007c04a8b5a867f235c0ed88fa859f005c01483ab0af10ac630c82610ccd054610380c9059e0ac400b801f012a0fa41f383e107d60694012845908be0ff419f815113990ff600f80250196276a19fc2b3014e0fdc5ba8431081a2a32158c0c9044600ec0d381ab04320cfc06b821b07ce007c0d2897712f211644c3898307ee2c14158897c867f088c5ad80a7015a005c00f80950566069c00f8029034a11845198a1d14d60fdc2098ad5149e146c16b8a5c859f028400b801f034a030406980d1067e10f41f88095059e118450e43f188c225a219fc1a7002e007c0d2833f03b628544bb8a1d00c2025416d8a21143e308c50c433f834e005c00f8985147229b404a806105b629f453b8c2314a900ee01d80d301a2069c00b801f034a0fc450a8977143a0254230845d14420acc511833f14490fc60ed81a7002e007c0d282cf012a0742167c1a705660b3c51c8a7d14da0fdc0dd845d15090b3e2308459146629ac1678a6e8077098c06381a7002e007c0d289cd139e076c4ee846108b22d6c4ed89d713be02541fb803b160a274c16b89d4819302a411181a70356049c064860d0c22008430940c984460fc40508bc10446069c0d581270286029c056801f034a00941038b970cce061c4bb80d1019227320c3c1a703560eac486818702ba08e410c43f181422f041f083eb167e120c1f481a70356069451381db150e112c1d5890d08c2061c538823901ae08640ae8988845317ac05485f28173006c00880b8840307c4114820087db312c61d43e386360f021b9c4d106e50f4e1be83bc83bf02a40ef8a94879709645da826e878708cc0b142c184ae0b0453143af8a0a2acc58e439d955e2a8a1cdc5051566306456484bc86e70e945e2437181220234016404187ea010450c436387e213f42bb81bd140a28a4103806d01ce301428d83671435006604c804900310d7e55b8239030d0d7624e8c1686b311b41a2848281ab29cc4f180d51315003e60c800f16750c161938362853f02145a78bf88033006455c41f3803207ca14ec019158109f600c8bee84f7006423c412f803204ba090c019024102fe00c80be84970064610423f80321252113c01917cd085e00c8ae683c700641f6402d803200b20dfc3f7036300cc5ba8b8e824b2bac1f182ec80972e2c04140438766126c263400b801611da020c06f16c500fe10b822712f900f602382948007010c5748043047e00f41cd839d00060e5c1c985a7009600fc02081e30482092c092848506d2208c63d84b0824b0064021823f007a0e6c1ce8003072e0e4c2d3804b11f2078c0d384bb0972245421383ed07de0a7a025c00306b60d741af89150096230a01ec019007e23e4021804103c6069c00184bb097209041cb84b704960e6c1fb8125080a170c1f681fd0816109c21983690b162bcc4128823036206fc01e881b091e22f2092c0030496090401f81ff03c612c424287cb096e078c412881f024a130a11fc04103c6010c47c8003121e0fdc11f89431632162c57989cb116e170c4ac8b7b0066072443f404191f208fc13d804111cd09ae5a1858a80830104476423f95d2010a0f1c8f90086078c574823e82fb10340be423f9286072464e41e385a60afc57481c910f5010e01f800303a20e4c1ce890908c6117c182803f11f20a740f18043061e08fc13e826a847f011c135404384820e4c0218aa7047d078e0d981e2860b242447c829d08b60c1219fc3f103750c1600188d911ba23fc16788a0853b118c477426b91e623744568b6911cd078e46088dd11c213f447e417d95e6) (ReplayFast.packedGroup 6 0xbe1d482171569008e2698b9a800f2a040178a590416016c4c5800714ca01740184007805e296402d898b150229e4003840b0826085451f8a4900f2055c5708ae317c203344f18057009d001e0178a5915020fd45768a79150200bc52c805b131600d40298a8f0046278c039804915f626e4003814302ae05340a98a49141e27f402581f7038e039c51f8b59040e032c066815f002606441b2810f013a0422024c02f14b22fc4540402394f22a040178a5900b6262c01a8053151e0fd40318023066e13bc02d898b150200bc52c80570a9227f40e0823b1372050c0ab814d0092292459b8a0e80c72a04017859d14b1016e540802f14b2080c53c404b80b601c2018ca81005e2d7452c402f950200c4514802f1316035c16d8a7300d6299404185891476018c4f1804b039228fa041c03114520fdc06b82b300d62c645324031806206c406b82b300d629942088a790106283c13c834a810700bc4c58083038a28fa041c02f1316035c01880e702ba020c54783f300da0acc035851b14c9020e1a68ade80d700bc4c582d701ae2a02017ca81005e061c51f402f805e086403584ed0b1e104c06b82b3172501ae02d80d7056601ec018806b145200cc04180850286021c16a8a7914ca053450780d516462a3c585854681ab039c028828906060bfc2bc84ca810f29cc02580d480d7072c017c0d7056600c452481bf145206940e1802f13722c0c0db8a8f07e630d4507801900d60c0c5c38c2f017901ae159807b01aa01ac04341c38826035c159803109da163c17881b1836e2a3a017c02f05662c3453c418781ae0acc0e18bff1451035e06b82230062170c25840d79492086452480711492035c01885c3151e0fcc0e781b11315035e0e780d7131500c60188a4904322a040188a49042a29e40c3898b05a627f41fb821b16a628fa10dc031038e292210ac41300e3071c51f4031806229945408a79030e262c16989fd042a28a40df8071147e081c5704215950229e40c3898b05a627f40e18a3f0a960c4a018c9fd14f2061c4c58a8105a6017410a8a49165e00c210aca8113fa29e40c3898b042a08660e58a28842b054c603418794f207345148187150227f40e48b6d147d061e54089fd057e0b345328a730806061c5448a8b02fa272a06bc2d314f102662cb85a080d7055c53c404b809626e40358b77131501ae02589b901320cac54483f700660b445ba8bf4809701ac4c582d101ae012a035c41307ee01ac10c8a65057a085453c8093039e29242b68af7141e27f4073851a842b011c04a81cf149229e4209856d15ee085210cc04700d6104c1fb82d7012a073c5248a79059a2bdc61a821593fa0574507420b858e29e2101c1cd039228a451f826b171907e60b883b3065a0bf45d741f384ae135a0edc4730b6a1f120ecc2570a7a14fc5578505154605245634041874e01020ebc375060906d616281b4837b10344a741b987422e8a0d4c22b05e9018e15e8062831713441ae418785b22bf20a8c25d184d04ee1db84cc817f133c05f412d84ae31cc13780d316c1049e1188c7082170dd428540b78c3602dc1118039034a03661268473040603ac068cc190a0a14fc57f40b7807208c401c861b04ae069405b88150581032626983c6818f075c60840bb870e0ef205bcac504d901a612b8c6918cd01961c183bc80c3193c2f982250c9901061908308807f134c14340398072007e00b801f1626025426983e907ce0f841f583cd064600a40f98695007700fc1054039846a177c1f383e107d6134c25a84b309060e845de8bbb00021292014c3e7003e0c94575402587662ca2000c1a7002e007c0d581a5004a081c014822d007611cc0208039043219b414e8203016e05744d389a9012a0acc1ff89b507a206f42c5800116bd00e6020807b007611cc1168029034a098c63886290072196406c8c3a808308b45ad403b845a069c0d281d10082081c014822d007601a411c83e707c2069c00b801f07d6009404a806102c6087c2e182af00ca02ec05b80fd090502ee4d489ab136626bc4d289b5135a0b1c2b640618082005c00f80950286081c014822d00d2098c11c83e7035606940ae812d03fa0abc0308089135614b44d74089802e009405b8b470175018606381a70072273a020c069045a081c1318b5b01260acc06381a7034a01845168a15146a28dc4e7807107a227c42c4804114760b5c0318a3080c301a4116820704c62d6c15980c701120b5c030858714c1018620983d10b1215f459c8b5900c22752044c207005208b4034826316262d6c04982b3018e005c012808908260f442c4857d16b201844d089d301760bbc56b4089834a081c5238a751442276c52980611686147404481b91502031425085ef0c850106159810b00c2010416e846101a20322085c1a7034a285451b8a2f16862fea020c3e7034a104c5ac857d0b1210c45c9804080cb069c00b801f004a02540c2815d016e26944d489b3135a019461189b481a3018418f40c9834e069450b8a1514422734511806106c501a601d822d0052069c00b81a903560094103821900d202dc447888d04a226ac0d289a7002e26cc5ad89b500e2268c0fc815d021101c64e581550a5d01a60d3822d0356086410d802907c2005c0d4801f07d600941038171094212745ad806904fa094424183a90192)))) (q (q (q (ReplayFast.packedGroup 6 0xa340b680490c5d012e06384470c9500e636384cf18f90016344812f06ea00fc00682ef04e200e400280fd0ce6126c2678a5b164612b2002c12f007e00e4006825907020cdc177827704ea00142da804b009a240429a404d81621014035829b052611ac048804d02d206040c184ab04720e3426440b184e2133c52d406b880a0a6c0818482809709dc13a833d115614d2002c33705de00141eb83d50a3212f4239833d01622e1c4f78a0b15e6162c21689f68073195c2df800d801a1abc5a48676801b012c035827704ea003435480cb0d860dec34d80390b6a14d42678906807309641388497097a10f423984cf0642296c23284ad0516115401c40cb84b209dc13a83010c7a05b427c85350a7e16d424d8c63097a133c11184ae801b0dd400686ad169219ca042c23515410036035837507b20f5c180849b000e12442d68b4b04b2050c0048635169218aa004c00d001209dc13a816d0a6a022429e811f041e09b2035c6831692198a025c185167e090402586930d0607e4348837b00d619fa025c18504a603fc13b8275009605b40448535022a14f4623816280972cfc05081850472012c5ee8645021e04ea025c0ff0196061411c8b3f010a03ec05982890522042432086cb076e012c0bd410986f61a8c0248630819709c413b827511c60d5429a81da810b09c4357863516360f3c267804d14b500fe09780850d6a0dd401f80cb0d5230bc33440cb8d6a042408b8b3f0142032c32881a50bad045e35a83750d6104261be85fe807f1ad41bd837506fa042401f81a7032217e201fc6b506fa0dd41bd8117007e066c13888e304e623a400480050d360b5c5e6824d11ea0a7c438419b84e2238c144866480d70c8403541098d6a04241bd8271033618c4144862f11c600fa084c27704ea05b45cf8108834f243434780ff0bf1064605980b5009606440c280ff0cfe08e41ca879e834b0c64640419b8c820dd431e41918d220dd43474085810a0644094866e832319bc561838d071e064413b827502da13e42e2850d06d906465e080a1169204ea042c12f0bfe0e1c1c186b103220214344409d865a0ed45df8187013a00d20c8cc2f0c56199407cc3b5185e0cb41d4817101f22ad45538351030611f411c8241051e0d640bd809b006903e61da832d01f204140c3809d006a00a41538082830f0ed419683a902e2064c55b835f006a091c5a84131899e3032094c12901fa0f0a07bc335026203dc503415f88ae010a063c27104ea031c24b40cb84e209d4065413b84e209d431380cb0c6904de13882750ca204dc341412f825e09dc13a88f1165904de22382f8825f1aec017c02f0d11043e25b810e82432c6c593813a822f2d246178602821f07e459f402f89a600bc19183cc82132b94044402f805e1a92078c003073d039e1548aef07ba004414b40d9852e06e2017cb1301b20dcc01740d98d2e178406c861c810b096413a827702da14ac2de84bd09f214341ec83d5181e02142d88476805f00bc31c827704ea05b429585bd0a32195201fc27504ee00fa05bc27704ea05ac01fc52b0a862bfa017c3b1005e0e845e5402f805e0bbc58984d304e209cc54b8a9b052a0a4c0088b70805f00bc01f80b706ee0e141d88b1309a60a1c1e4838f01e203642f380e70b9903c62f6862101cf2f7c0948b1f06d6127c10240b79626176c2698b13050e0f3430a8315016d00fe01785e316261a6c06c803f0c3d00be360810f0d62039c07883a50772134c5cd86b506ee0de401740f1874a2c4c318837709a62e6c32040e79626042407880e70c6103c612b816b04ee09d429a80890a06045455280f116fe176407583c30b99042613b82750c1e17440b685350a060422087c4d314f504265bf861c81cf174c06cc317016d035e1478be481ab07c409b40638512018c2398c2b072210f40fd87448197146422380c78b76156c17c40bf88e612fc21e8c2a80630e8c01840b784e209d41558b7e811305b413b82750716144c551402f82da09dc13a84f9005e17142868b08805f09640b6827704ea13e40178084810f0d845e6408587b20f5c2e2850d0a7e130c5518b4504d9020e1da8bac80f311cc604407184ea09dc27c406b85120e9c07f8bd112160cc4059805705c5018e1d38c5b16d603ac2de81171215018612c84e30f890176268833880b7123c067402f871215942d54001800200ba00cc0010031015e000837080a7000413d404f800204ba025c0010241012600080be808300041254039800208fa01ac001044d00ce0008216805b00040f14029800200b200fc10100820e643cf4017875a0322000c687002e069451581a71482000430d866d0052088c06c40018bbe000400b81a51456069c520890704b2007c01482230066196433081d315fe08242db4033835606941308aab03fd00a652581cf131a2a0c019841307ee1e3200fc649006a018462e4017802e1ae434382590a02177c12c84cf034e066c0d283190636000435f8aff049a0f2c29e83f90b82007c26184410cf6172455688f5146e031c510401f8b820fe426284c3082a10e422484670b26165426a858b04ea09dc21688f50a69005e00f8039179e02dc30985df07c2005c0d284d301ea2c4c1e6868d053219f419180290d0225cc14180ab137a26fc15f89ba806b098407e8089178100c61d88323060d) (ReplayFast.packedGroup 6 0x217c1e9857b0a8a057a0acc14f0002003c1be835681cb0df419383d30ae615841a0857500fe15c42b180cf090a122c5bc80e5022a153c0eb82a102b1057e3f087ea82ab0df426b414f80da210209bc0cf0a72121c24581368263303c3d0406d800201b457f853f0a862acc29d83d30261051e2678470826f07bc063406d826e01b415c41378002003c1be83bd0ae62acc63b41318a321fba097c11b0f5504b623987c481bf095c09683bd032a037c285410f8632043a00cc0190dc104b612b812d03b209b4281814f073904b6552825703b2055413640fb82d6142454a4091812207b407d411188c629ea056c0ab015a1da206fc147067500fe267803e817b133c0af409f84be0eba033c25f1925005612d81de800300540008067101a02763da80210e29000600a80670e2a2bfc126853d0a8600e423985c10a76216c2618131090a0cb42568be90001005600a831900ce020e2df86f680db15cc55985190fb5019e00a8059825a1c32029c5190fa500ce40785bf0f8d005628b8014805730742bd40159082043c3ed4001802a0004015812d06321fa43f0853f0a0a2a543c385430a7614f42e0856b019a133c09784c3090a0274098402d8e922f1c39e402b8a2e200c003c841178e1f6a000c4630002001c00a401982f21bda003c0bd12d2117c22d81cd000e04b418c878715521fa2003c9b114da29bc53580071439000600a8001003204b418c880d00421ed200cc0010a2e06c2000c001002b1c341e58715088e1bda003c17d035d0006000812d06322bfc2a1853b02620cb460a8826800300ac22d845f0002028400a8849022200a404f801900f6072406f813700da13d4003854115fe06d200cc11105660b841718ae1054a00b419680190752014c1a9402d80ce0a6c54889e9153e2a744cc83ef03ca0162000c2b3076a00040e681c9143a29b453589d714de28cc1fd81ba800f0ed4196803305ae0a340418333005a027c003403387520d3c1a88053013e00ca09ac1f508fe00b204fc2eb03a900060b882e105c6216457082a70502019c61983a9160607442558ab50a2e000404f82e510820ae42b985590269027e04f8346826b0bdc05687da812b1f8c5e3884280cf145c0da402b88b6117c1da813500ce2124288819312fe29b453589d714de06f42c4857d166628cc5708095171200ac28b883a80cf0ed40c983b512d206cc0338ab6812b000c0b8832d075202541b4839f0952129c1c88af503a10716254836e80db0a94036409595c23152036c49f08550116196804500da0252022c047008a0d42036c06d00de2eb20e1c7bf018a205a0e0c0b90a2106fe12f81be836b06d442241bf8b8a32442e341b780ca2b6c60d41b587061d2a0d8c0cd13ae060e0c187aa835707c41158baa834f11fc25a41a584622c020cdc093084a0b820cccaff0466093429e84730323170400641338266093c3db4187905a08d40064183818a200a045c08b02c903fe18c80fe83031064383417f818a20420bdc2310961035611580d482a320dc3e2413f871e2dca015c99b036a00ac549413b890612b209bc3c109ee037a09ac31b0632213a098c2b902621d4208fc12b023d04c615c806510a904be18c885a825b0c644204123865a0e9c5d9411f824600a207fc4e7187502de1fc80fe811311ec56d82b8801f02240078846811321944238719016e047c12c826f0a8614ec1df8089169220a2090c4cf0969047e3c58259049a09bc6458bc308e6150c075853b077e324c42b831b10c230a442840ff81fe112208bc4d901c9043e1df8ad90a3102c605887ba821331ac23d410584b20f2c126826f088610fc29e85c10986131420a846708a6166407c410388ee168c06340b7908e0264007c00f10261c6401880b681ff165c07c40b780421eea007c0b7108d0016002800e81f7001426e40f9800a154a072c0050abd035e002857e819700141ed40c7800a155205fc00509a902de42b85bf0fdd02d60e9815081630314409409990ca1d5c42385170e320c6c18c831510ae214457f824d0796150c239843d0a76019461588608123001423384750aaa157c2b384db09260ca407240898632215a039c449013211da038c0bf097901ae096813e809b08e44c7404b880a0a4a020c4810265001634480b7000900fe1198035890212d2017c473040100660bf8105030e00640208073010500961da80350331001601780050d7500363ff84c2800b001430e4009816602d40144007875204d401a803301ad0016097803f000a00341ec83d7004a18242fc860304b20dd4302849b007217c4003849109fe002201cc49b026100961c1837d0d8e1a3c361849b004a04c431e402584ee09d40b68535011214f40a78c62801b09c400680250c1200e4302837b009617ea012c271070e0df401280390d3e012e2678049051a296a01cc3b701f2126c196812106d1009635180f90d9500366178677185e003401c816d00e214340128605154630b41b085f7093a001a01cc5f106fa1902012c37d0ce500360128115011218e2002c005025e00fc0068c2f0d61003600682ef04e200e4239804b0d8e133c52d8b230099012e1388275167e028402585bb0ab60be417b84470632175a025c7c50982194201cc00d05de09dc13a803901fe2cfc3e483550142012c34881370d260dec2ab867f0a6a)) (q (ReplayFast.packedGroup 6 0xdbc242849b09861f0437680490f6501661de87b907061cba02ac6ed0eca2aa43cd405380021fe2024c38107c500060008049100608cc0ca8816809f043c0b68375064e0c2c0678a99165a111422084870916030c08b4049900608cc014c4cf183e04b425a4027831e001602f8005158d00063fc873f00160004027879d004e037c08d877902720e1c1c18028804f00043b881b7100a0e9c08d8807004e027c024404f985e01a409c880280531dcc0208776804f201c4008041100900360c186fe801700340058802804b02ac05487cc802b15ac647400d8016208400680d30029007e3c185051836211200ac147001b002c42580250016009c006800f0e1a1f6c0e98bdb17b200541ba837b00b210f4422801f107500363868233000e1f6c0918c57108a11cc0df800c804f1e0c5a48027012a1c42013cb490252003c07e8c25071a22fc01380fd04c206145a48129001e01641dd837506f6021441e40278ae215cc2e08ab3173a014c4174007800e1c32012c02700161d2c000884b0f06013c386810701aa1a1441888450fb60e0c03281d304ba033c1a485710ae615d4185848d0912113c2948ab300fe10f42228c090196035c239858b0052009406081e7041a08442178533046224c2014c1d301ee0eac11e80290182079c612820d0426056a014c24508e6149412e81d306b600a40ee81ad024d00a605080a7014616a401480550121009611e81070756098401280b305d20c3c18885a9064209241188b8103fd013e007805b06fa00041d5823d04c20f4c0678573090a1584617868510622114131822b166a013c03180b30fe20d0a031c37d0692113c067848708e611d45dc80eb01c900b65598070804f002c013814f0da600b40448736804f002c42582ef0772009c0318099014a02d436a8383070e1c5c0998712816b074c12d8a95015203ec28185070a0a00542e085270ae613140ee844f07f6315c0bc874a814b1ce41c18387016a1fb2031c37d06f60dd43aa874d0642018a013c16b0692033c1de844f08a215cc2828ab3016e009c36a85dd0dee097c18581b71676306425e8445014a03b423380c701f205bc1738b2c804f0ef42b98ab317b6097c25e8467004d02de1a48451089e033c2438073004f0ef42b98ab3069205ac12f830b097a009c05b40b582661f92039c1d304b605ac1de8349019e0c2c2b885730af6113c24784450a661414013813701c62b1a024c573017500e612a8c6e80671da43c780330e4900de0f984d704aa1b6a019c5bf017d00ae09c851706ea0c6401b400b801600ac3fc87010466012401c800f033200cc3e38b490ef62f6c5d0837b06ea10f4405801f103100e61198129032a1f1c554877a806f0964137824d079614f42e083f9179a13142438072801700e438280390056002c07e8bc102520984612800f030a0e3445f875904b209bc26b853d06ea170438f8b9d0e15002e015823300920964137853d0a7e150c2e08505156614ec05a85d50db61bec12683cb01a231b41de84c50986145c1fc8037067a1144227846705e6002a05ac3cb088209341fc825904de1c742a1853b0a7e141429e85c1098a130c2ee86e108a2119c0898102807302d40a0802b04de14f42a185290a7603bc0aa8267076e225c01c8b1b18a6113400780c1167e32240f487d082ab0504137853d0b8200ac1268473030d03be0a0826f0a7e14143bf8a950f9d02d601580b501a708cc024c049099e069a05ac02b0332096406980b50252098400781850a02135c18c837510b902d612c826f0a7e141429280b50eda2f0c3f540b5952a02d43c440d383322d243c78aa90fe501a61c1881080c312043cc402b80c201a406986d100560ee406a8099045603bc36c8c890dae12040c840d395fe14f429f85430b822acc29d8743049a11cc07782590772035404c8c890a2e0c5418d831901a61d743a780710ea501a603083b915fe150c29d83d317c20262030c14700c21d1c030817d04b201a40aa86fd077202643e18aa902721dbc1c181070ff901a60348000817f1f8429e853f0a8609341e585c10a4a14ec05f406985de2bfc12683cb0a7a14fc2a185c10a4a14ec05f883880c3051c0be80690e7e089415d80610a7a11cc2e080d3102d01a60be806902f6088c3ad8195849a11cc0c8caff032214f20bdc25904da018429e84730b821d6c069c4c3090a05ea034c001044a0aec1778beb00c214f429f85430b82149429d80bf0fe60ee415d85430a760f4c04c853f0a0a089400080d3032a1b8c034871f074e027a0caca950f1d034e1dc82bb0a8614ec1e98099020e089443183830462291205fc3f904b2131426183bd077e0194228844f08ce0e1c23b859f0b4202fc2cb855d0342067c0ce8449063a2f2406981dc82fb20740a3817d044a1d0a0bec25917d609b4030853d0a86170429d87f90e861f3c1fc8441105a1314261806508a2119c23b859f0cd602fa0bcc469034613140328451020505c64fa89ed029a25ba0afc051052d05660d081a30a6504c6390811d0e45008e1d2802281c3097c1cd406d8ea21ce42df874a800b0384002405d89360172000c3b900020264036813102b20f4c2bd8545057621020acc37d027220ba098c14f01de0004036885707a615c455781311802053a02dc37d00b501e65598078829f01b4000814f02b2) (ReplayFast.packedGroup 6 0x17617d82ec80b70f74156405992f629140a68a0880af04fc5cd405580aa298453a803914a5015602a803f0092293202aca5f00762942029cb9b071e04fc50982a280a30eb41b581c5071e0f22027c3a117ad00061648000809b0b2c0004049858e0002021c37f000101061618000807f0afc000403b856e000201cc2b5000100de169800080430084082402b806e0174268849b173600ac09f8077162614da01bc043000d00d61c2800080570eb4015403381020002012c0250065009e0b08026806300ec000c83b00021ec43898021101100063f280010b7e00c442740338dba02b43be4025804a02ba013c02700d9002614b8c95052900160048004805f2e64086402d81b206e40288c82805715341e4402982ae2832013c171004e05140a98a0c804f26040a48970803f0c0c5c440018002214a005c001000e0464002400980020462003c0011055001638d80018002002c02988210e0a00843d140018012001400f8233000e002c000802700560dd401f80290f5900ae0e9801f077a15cc2bd8525156615143f086e704ba302428c8bdb08e61ea43af8bd50756098407e850e804f002c0028009003e08cc003835b0002009c13080fd00560ef464483bf06f60c5401680f50c7e30cc60a81ad01420cbc01c81a50f4e066c252402d8f5a06543e0402b8ae215cc2bd85c1156615143f087af18122e7423982010f49009e00580050012001c000801f004e0dec1ba802b0202069404284850f4e2f343d9402b8f5a1bac5548762804f0ef42b9857b0a0a151401387e100e61d7a004c005000e002c00f879300121e6c12c84d706ea00fc3cb4009800a002c3c986e50056001a002c033000a00b400f803f000e0dd4000801f0466002412a87e107da14f45578c4f185a1c2a004c3750e1e30ec286807902410016016801f000a03f41308007000200cc1bd8375005e074c07e826102da08cc24080f518661d040d680a103d600e40d2848504ba002411b8c65009100be1ba801f008230ec2868aaf156614f43f0802f009d00ce016801f000a03f41308001000e31e428583bd023a15cc2bd8ab30a8a1f84384802f805e3022016c033005a001c1ba801f06b6000401f80348067001c0168375000a0d6c00080350c7e00cc01086fb043a1bc201ac03500421be2016c00118f204e43794005803e08cc0038037005a0dd4002803f00521e12002c00706ea007c119825f028600145b58473024100b601b802d000e142c1de8115023a15ec0d485450fc220c2024c84d1086310c41f4037805a000400f8233000e00dc1bd80490202058c0d28085022a1214551818d155e30e441f404986ea010461d8061155e30e43c240418e3e0124387403798f200dc36f80730e2100b600f8233005a313c000801f000e0d6c026837b06ea015412c83ed00c604040204055800e01341bd801f06b6017c01a404d805a007c11983bd00b215cc2b881f10ece1f8c02681aa805b007c119800706b6050c016803f099e016c1ba80350ed6096425a8005025900b6003835b0002007c019825907da015408081a5090a00b41bd8041810a1bd2016c00706b60ef4020802c80ab135c1ad805700a9018e01a86f900d61daa01cc7e101e600e2030cc45187500162da85bd155e13945518aaf02da063c0ac800480bf08bc3ec404f80be20cc33c8709106a0974027405f843a0474085884c80b7142c08e87d480af0dd410e87d680ab1fd41ba87f68083007c11985710ae62abc2828aa316ca2a9201ac7dd06ea1f7a019cc750fc500b61de80cf0ae21e4413f8780804f1d943768a950f35007e0208033000e014c0168027006a18fc00f40498fc2021c62f401f80421b3436785cb003d00d60038033008200b40138035185e012410e85f50e6a007c39140498c0e1cec00f8726806b001c0058033008200b46008027099e0d6c09e8c2f1422047409885f5003e1cd2013c027027100b60208033000e002c01a873300921cc409c837b0e56320418a872904b21f842df853f005a1cb201ac0330016010400384cf00921cc41188034809309641ba84d680831d2c019c00b000e0f4c2bd854515fe04ba013c3750ea9002628c825d088e002200fc2570fc230e429f8067155e14140138aa2801316d42dd85330a4e07ac62c81e0800f0024029800b000e007c01980ff010500ce57f853f0a862acc29d82b918a1007e04e88408013003c004801f0092014c019812304b20fb438b86e10dee019c3f040338086002400f80530092010403080eb01a200ca004c23d0756041c130801f0092014c02080e9046603f40c480b30012047c0454041827201041c180210e2d010601086d4803f012402a801f0466048c021884510961e0c3ed81bf09861214258847318ae1c3200fc74b003e010419683a700ae0e1c41d4057877a15cc0708782803f2114032801f0ae501560298107047a0eac130884500b603a411980fd00aa06241c080b3023e059402b883a80b7041c422874b0706015202cc3bd0af615143f081f30ed1015663c870c8093002c3dd800b0092018407581070f56016c29f8505154a1d82024c00b0f56012457f8543008614ec02a819900b1010e267849b017a010c22a81350959016e3f08794809308f41d582610f562bfc29e85430b8214ec02c80e9046603f40c480b30012047c0b2806f011a))) (q (q (ReplayFast.packedGroup 5 0x4c034806d000a002c004400d8022003c00681c3002601a4036800500660c5406e884b002f13d412c854104dd0036008801300d201b40028033062a3124032865d001a008440640118dd2003c38e80690012004c036800500161c340c78aaf0a7a14345598ba718c612141118150801701bc0118a7b00860042004c06900320014009806900da002c0888043006a0044004806f0101002e00580cd000a227c03488a1000e0122005c00b002e0334009806900da001400d87190086276200dc9d50036017c4b5401b808a00f2005c00b00d2018a005c017019a006c009806900da001400e89a10172007c0bb843b07be017400580610e32010c4b6401d80d20014009802a80370334009806900da001401989a1038225aa00bc0cd000a00ec4e9401380ee004c0378017046a12cc25a8ba500a600c200bc23500de013c03484b5002e011c5d84017802616e402a401380e601bc03f806f002e01dc009804b18f9004e00d806f00ee00740098166803b006c018806f00ee04ac00e402d80de12cc03e803115ea01d40e8401d95d616cc1f283dd096608cc09d4013846601cc044807f00a2015c0b0849f003900460588718801305fc3dc400781ce01cc003800900260044575812507ba0a4c1a2802c800f001c0ba403b93aa00ec4ed400b80e601c4196800b00b1011603980710089014e2e18168803701cc04380530126023c14b829500b6006a029c235012601bc02984b306ce0152024c9d313b201244ed404f80de019a00dc08b065a0574027400b8036002a029c05300150146028800a81173214005405780ae002a027c04f0015005e00b800a80130024005402d805a002a017c02f0015008e011800a81130a1400540878192002a042c2870015020e27d800a81032ef4005407f9732002a03cc197001501de589800a80e70eb400540718742002a037c4d3001501ae1d8800a80d30c8c0054067879a002a02cc3c9001500c616f8030805301ec02c814b005101960198096803b00745754063815a1fa40548786801f002c1b9800e805707044d0400f8016018c1918315001e1e1c40680c501b602a43f4400f80160c8c031802b001e0194033877516fe140c5578c2d03161fea033c315018a02b406d406590062104084878280c7002c191801980321c5200dc3c501e1001e0af834707ba001c00d8aea800f0f7c14882ec8003296c53d8001131900161928007064a001201fc99d133e00fc4cb406180c2018c000803713cd018e4f2804d13d501862b483dd15d6018201cc063138e270c01c89be80c7018c4de803b1381018e01f80491375017604d805c80c3275402fc04113b5) (ReplayFast.packedGroup 2 0x1e0378a03095a01042d98a0080030004001c00900de0212000c0050026118c00081cf039a0054009800500d20704004806b00b2064c041807900e206cc121803d03fa12cc5098025007100060028069001205cc23180030002001c01f4009801a0014009806900da004401983150f56002400b80dc8013)) (q (ReplayFast.packedGroup 1 0xc009806d00f608c40168028800700240358003000a004c034806d000200cc03d806f00fe00bc0c080270016001c0258a03009a27fa005c03713ed) (ReplayFast.packedGroup 0 0xde019c00280690002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15809 : (runProg 6 (evenMask 217) (s15809,get4 s15809 0) p15809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h16 h26 h31 h39 h46 h47 h56 h62 h64 h80 h84 h88 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u84 Z1234 84) 88) 120)
  have u86 := (R u120 (R u88 (R u84 Z1240 84) 88) 120)
  have u96 := (R u120 (R u88 (R u84 Z1245 84) 88) 120)
  have u72 := (R u120 (R u88 (R u84 Z1246 84) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s15809 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5532 u87 87) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1356,(R Z7258 u108 108),Z1356,Z1356⟩,(R u49 Z2532 49),(R (R Z4092 u39 39) u103 103)⟩,⟨⟨Z159,(R Z6008 u116 116),Z159,Z159⟩,⟨Z1712,(R (R (R Z7477 u16 16) u80 80) u116 116),Z1712,Z1712⟩,(R u124 Z2988 124),(R Z4518 u96 96)⟩,⟨⟨Z501,(R (R Z6337 u16 16) u80 80),Z501,Z501⟩,Z1962,Z3434,(R (R (R (R Z4818 u39 39) u72 72) u87 87) u103 103)⟩,⟨⟨(R Z718 u80 80),(R (R (R Z6786 u16 16) u80 80) u108 108),(R Z718 u80 80),(R Z718 u80 80)⟩,Z2253,Z3769,Z5137⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5600 u26 26) u39 39) u96 96) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1411,(R (R (R Z7405 u16 16) u80 80) u116 116),Z1411,Z1411⟩,(R u113 Z2612 113),Z4167⟩,⟨⟨Z247,(R (R Z6112 u16 16) u80 80),Z247,Z247⟩,(R Z1788 u39 39),(R u124 Z3035 124),Z4586⟩,⟨⟨Z539,(R Z6428 u116 116),Z539,Z539⟩,(R u120 Z2068 120),Z3505,Z4904⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6886 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u109 Z2356 109),Z3845,(R Z5238 u26 26)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5717 u39 39) u96 96) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1488 93),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u62 Z2743 62),Z4231⟩,⟨⟨Z300,(R (R Z6236 u16 16) u80 80),Z300,Z300⟩,Z1827,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z4647 u39 39) u103 103)⟩,⟨⟨Z563,Z6572,Z563,Z563⟩,(R Z2158 u46 46),Z3617,(R Z4974 u87 87)⟩,⟨⟨(R Z988 u87 87),(R Z7002 u108 108),(R Z988 u87 87),(R Z988 u87 87)⟩,(R (R (R Z2461 u16 16) u46 46) u64 64),Z3880,Z5297⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5817 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1532 93),(R (R (R Z7455 u16 16) u80 80) u116 116),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u120 (R u88 Z2882 88) 120),(R Z4422 u26 26)⟩,⟨⟨(R u1 Z408 1),(R (R Z6308 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1869 u108 108) u116 116),Z3331,(R (R (R Z4760 u39 39) u72 72) u103 103)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6680,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z2199,Z3708,(R (R Z5065 u39 39) u103 103)⟩,⟨⟨Z1120,(R (R Z7079 u16 16) u80 80),Z1120,Z1120⟩,(R u113 Z2510 113),(R (R (R Z4019 u39 39) u72 72) u103 103),(R (R Z5459 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5543 u39 39) u87 87) u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1362,(R (R Z7296 u16 16) u80 80),Z1362,Z1362⟩,(R u113 Z2558 113),Z4119⟩,⟨⟨(R Z167 u20 20),Z6024,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1749,(R (R Z7481 u16 16) u80 80),Z1749,Z1749⟩,Z3012,(R (R (R Z4523 u39 39) u96 96) u103 103)⟩,⟨⟨Z506,(R (R (R Z6348 u16 16) u64 64) u80 80),Z506,Z506⟩,Z1971,Z3456,(R (R Z4838 u72 72) u96 96)⟩,⟨⟨Z722,(R (R Z6790 u16 16) u80 80),Z722,Z722⟩,(R Z2267 u60 60),Z3793,Z5164⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5626 u26 26) u39 39) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1442,(R (R Z7409 u16 16) u80 80),Z1442,Z1442⟩,(R u113 Z2617 113),(R Z4202 u26 26)⟩,⟨⟨Z261,Z6164,Z261,Z261⟩,(R Z1812 u103 103),(R u124 Z3085 124),Z4595⟩,⟨⟨Z545,Z6444,Z545,Z545⟩,(R u45 Z2090 45),Z3536,(R Z4922 u86 86)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6933 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 Z2362 109),Z3855,(R Z5259 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5727 u39 39) u96 96) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1493 93),(R (R Z7442 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2757 u56 56),(R (R Z4318 u26 26) u86 86)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z6256,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,Z1833,Z3260,Z4672⟩,⟨⟨Z569,Z6588,Z569,Z569⟩,Z2179,Z3633,(R Z5003 u96 96)⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z7021 u64 64) u108 108),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,(R (R Z2484 u80 80) u108 108),(R (R Z3943 u39 39) u103 103),(R (R (R Z5432 u26 26) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5956,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z7461 u16 16) u80 80) u108 108),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,(R u49 Z2902 49),(R Z4435 u26 26)⟩,⟨⟨Z455,(R (R Z6313 u16 16) u80 80),Z455,Z455⟩,(R u109 Z1906 109),Z3351,(R (R (R Z4776 u39 39) u72 72) u103 103)⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z6716 u16 16) u80 80),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R Z2236 u108 108),Z3735,(R (R (R Z5094 u39 39) u86 86) u103 103)⟩,⟨⟨(R (R Z1172 u24 24) u31 31),(R Z7145 u108 108),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,(R u113 Z2517 113),(R Z4032 u72 72),(R (R (R Z5473 u39 39) u86 86) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5559 u39 39) u87 87) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1375,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1375,Z1375⟩,(R u49 Z2578 49),(R Z4134 u87 87)⟩,⟨⟨Z182,Z6052,Z182,Z182⟩,⟨Z1755,(R Z7605 u108 108),Z1755,Z1755⟩,(R Z3020 u60 60),(R Z4531 u96 96)⟩,⟨⟨Z510,Z6388,Z510,Z510⟩,Z1975,Z3465,(R (R Z4858 u72 72) u96 96)⟩,⟨⟨Z768,Z6840,Z768,Z768⟩,(R u109 Z2315 109),Z3800,Z5182⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5655 u39 39) u96 96) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z7414 u16 16) u80 80),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R (R Z2651 u20 20) u56 56),Z4215⟩,⟨⟨Z270,Z6192,Z270,Z270⟩,(R Z1817 u103 103),(R u124 (R (R Z3102 u108 108) u116 116) 124),(R (R Z4623 u39 39) u103 103)⟩,⟨⟨Z551,(R Z6509 u116 116),Z551,Z551⟩,(R u109 Z2116 109),Z3585,Z4930⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R Z6938 u16 16) u80 80),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,(R u109 Z2412 109),Z3866,(R (R Z5269 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5762 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1499 93),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2805,(R (R Z4327 u86 86) u96 96)⟩,⟨⟨Z354,Z6284,Z354,Z354⟩,Z1837,(R u124 Z3296 124),(R (R Z4738 u26 26) u72 72)⟩,⟨⟨Z579,(R Z6604 u108 108),Z579,Z579⟩,(R Z2184 u108 108),Z3651,(R (R Z5021 u39 39) u103 103)⟩,⟨⟨(R (R u84 Z1039 84) u116 116),(R (R Z7071 u16 16) u80 80),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,(R u49 Z2490 49),(R Z3979 u72 72),(R (R Z5436 u26 26) u86 86)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5969 u16 16) u80 80),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7465 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2942,(R (R (R Z4440 u26 26) u39 39) u103 103)⟩,⟨⟨Z472,(R (R (R Z6321 u16 16) u80 80) u108 108),Z472,Z472⟩,Z1937,Z3375,(R (R Z4801 u72 72) u86 86)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6764 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R Z2240 u108 108),Z3758,(R (R Z5104 u87 87) u96 96)⟩,⟨⟨(R u93 Z1281 93),(R (R Z7189 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2523 49),Z4055,(R (R (R Z5483 u39 39) u86 86) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5571 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1407,(R (R Z7401 u16 16) u80 80),Z1407,Z1407⟩,(R u49 Z2588 49),Z4154⟩,⟨⟨(R u65 Z221 65),Z6092,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1762,(R Z7770 u116 116),Z1762,Z1762⟩,(R u124 Z3030 124),(R (R Z4560 u39 39) u103 103)⟩,⟨⟨Z518,Z6412,Z518,Z518⟩,Z2045,Z3496,(R (R (R Z4877 u39 39) u72 72) u103 103)⟩,⟨⟨Z776,(R Z6856 u108 108),Z776,Z776⟩,(R u109 Z2322 109),Z3821,(R Z5217 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5686 u39 39) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1484 93),(R (R Z7418 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2682 49),(R (R Z4223 u39 39) u103 103)⟩,⟨⟨(R Z295 u72 72),Z6216,(R Z295 u72 72),(R Z295 u72 72)⟩,Z1822,(R u109 (R u93 Z3150 93) 109),(R (R Z4630 u39 39) u103 103)⟩,⟨⟨Z559,Z6536,Z559,Z559⟩,Z2150,Z3596,(R (R (R Z4958 u39 39) u86 86) u103 103)⟩,⟨⟨(R Z957 u20 20),(R (R Z6944 u16 16) u80 80),(R Z957 u20 20),(R Z957 u20 20)⟩,Z2435,Z3875,(R (R Z5285 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5791 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7451 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u120 (R u88 Z2870 88) 120),(R (R Z4370 u26 26) u87 87)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z6296 u16 16) u80 80),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1851,Z3323,(R Z4750 u72 72)⟩,⟨⟨(R Z587 u16 16),(R Z6644 u108 108),(R Z587 u16 16),(R Z587 u16 16)⟩,(R Z2188 u108 108),Z3672,(R (R Z5031 u39 39) u103 103)⟩,⟨⟨Z1112,(R (R (R Z7075 u16 16) u80 80) u108 108),Z1112,Z1112⟩,(R u49 Z2502 49),(R (R Z3999 u26 26) u72 72),(R (R Z5454 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5992,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u124 Z2975 124),(R Z4469 u96 96)⟩,⟨⟨Z492,(R (R (R Z6328 u16 16) u80 80) u116 116),Z492,Z492⟩,(R Z1949 u46 46),Z3403,(R (R Z4806 u72 72) u86 86)⟩,⟨⟨Z671,(R (R Z6780 u16 16) u80 80),Z671,Z671⟩,Z2246,Z3763,(R Z5109 u87 87)⟩,⟨⟨Z1352,(R (R Z7197 u16 16) u80 80),Z1352,Z1352⟩,(R u49 Z2527 49),(R Z4079 u96 96),(R (R (R (R Z5513 u26 26) u39 39) u87 87) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5534 u39 39) u87 87) u96 96) u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1357,(R (R Z7272 u108 108) u116 116),Z1357,Z1357⟩,(R u113 Z2554 113),Z4095⟩,⟨⟨(R Z164 u20 20),Z6012,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1723,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),Z1723,Z1723⟩,(R Z2997 u126 126),(R Z4519 u96 96)⟩,⟨⟨Z502,(R (R Z6338 u16 16) u80 80),Z502,Z502⟩,Z1963,Z3451,(R (R Z4829 u26 26) u72 72)⟩,⟨⟨(R Z719 u80 80),(R (R (R Z6787 u16 16) u80 80) u116 116),(R Z719 u80 80),(R Z719 u80 80)⟩,Z2255,Z3771,(R (R (R Z5140 u39 39) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5611 u26 26),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1413,(R (R Z7406 u16 16) u80 80),Z1413,Z1413⟩,(R u113 Z2613 113),Z4188⟩,⟨⟨Z250,Z6120,Z250,Z250⟩,Z1789,Z3044,Z4587⟩,⟨⟨Z542,Z6432,Z542,Z542⟩,(R u120 Z2070 120),Z3506,Z4909⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6902 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u109 Z2357 109),Z3847,(R (R (R Z5239 u26 26) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5724 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1489 93),(R (R Z7435 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u62 Z2751 62),Z4234⟩,⟨⟨Z302,Z6240,Z302,Z302⟩,Z1828,(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),Z4651⟩,⟨⟨Z565,(R Z6576 u108 108),Z565,Z565⟩,(R Z2159 u46 46),Z3618,(R (R (R Z4983 u26 26) u39 39) u103 103)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z7003 u116 116),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,Z2469,Z3881,(R (R Z5419 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5822 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1591 93),(R (R Z7456 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u120 (R u88 Z2886 88) 120),(R (R Z4427 u26 26) u96 96)⟩,⟨⟨(R u1 Z414 1),(R (R Z6309 u16 16) u80 80),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1870 u108 108) u116 116),Z3335,(R Z4767 u72 72)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6692,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R Z2211 u47 47),Z3716,Z5066⟩,⟨⟨Z1161,(R (R Z7080 u16 16) u80 80),Z1161,Z1161⟩,(R u113 Z2511 113),(R Z4023 u72 72),(R (R Z5463 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5550 u87 87),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1368,(R (R Z7298 u16 16) u80 80),Z1368,Z1368⟩,Z2575,Z4120⟩,⟨⟨(R u84 Z175 84),Z6036,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1750,(R (R Z7484 u16 16) u80 80),Z1750,Z1750⟩,Z3016,(R (R (R Z4524 u39 39) u96 96) u103 103)⟩,⟨⟨Z507,Z6366,Z507,Z507⟩,Z1972,Z3460,(R Z4842 u72 72)⟩,⟨⟨Z724,(R (R Z6791 u16 16) u80 80),Z724,Z724⟩,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z3794,(R (R Z5166 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5627 u26 26) u39 39) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u124 Z1443 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R Z2626 u116 116),(R Z4203 u26 26)⟩,⟨⟨Z262,(R (R Z6173 u16 16) u80 80),Z262,Z262⟩,(R Z1813 u103 103),(R u124 Z3091 124),Z4596⟩,⟨⟨Z547,Z6496,Z547,Z547⟩,Z2107,Z3559,Z4927⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6935 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 Z2364 109),Z3856,(R (R (R Z5260 u39 39) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5731 u39 39) u96 96) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1495 93),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R Z2785 u86 86) u126 126),(R (R Z4319 u26 26) u86 86)⟩,⟨⟨(R (R (R Z349 u72 72) u87 87) u103 103),Z6260,(R (R (R Z349 u72 72) u87 87) u103 103),(R (R (R Z349 u72 72) u87 87) u103 103)⟩,Z1834,Z3261,Z4691⟩,⟨⟨Z573,Z6592,Z573,Z573⟩,Z2180,Z3641,(R (R (R Z5004 u39 39) u96 96) u103 103)⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R Z7053 u16 16) u80 80),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,(R Z2485 u80 80),(R Z3973 u72 72),(R (R Z5433 u26 26) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5960,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z7462 u16 16) u80 80) u116 116),(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,(R u113 Z2921 113),(R (R (R Z4437 u26 26) u39 39) u103 103)⟩,⟨⟨Z459,(R (R Z6314 u16 16) u80 80),Z459,Z459⟩,(R u109 Z1917 109),Z3352,(R Z4777 u72 72)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6733 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R Z2237 u108 108),Z3739,(R Z5095 u86 86)⟩,⟨⟨Z1254,(R (R Z7152 u108 108) u116 116),Z1254,Z1254⟩,(R u113 Z2519 113),Z4050,(R Z5480 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5560 u39 39) u87 87) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1380,Z7323,Z1380,Z1380⟩,(R u49 Z2579 49),(R Z4146 u96 96)⟩,⟨⟨(R u84 Z187 84),Z6068,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1759,Z7733,Z1759,Z1759⟩,(R Z3023 u60 60),(R Z4551 u96 96)⟩,⟨⟨Z511,Z6392,Z511,Z511⟩,Z1976,Z3467,(R (R (R Z4860 u39 39) u72 72) u103 103)⟩,⟨⟨(R Z772 u80 80),(R Z6842 u116 116),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u109 Z2316 109),Z3810,(R (R Z5211 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5656 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u124 Z1455 124),(R (R Z7415 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R (R Z2652 u20 20) u60 60),Z4218⟩,⟨⟨Z282,Z6200,Z282,Z282⟩,Z1818,(R u124 (R (R Z3103 u108 108) u116 116) 124),(R (R Z4624 u39 39) u103 103)⟩,⟨⟨Z555,(R Z6512 u116 116),Z555,Z555⟩,(R u109 Z2121 109),Z3589,Z4936⟩,⟨⟨(R u84 Z923 84),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u84 Z923 84),(R u84 Z923 84)⟩,(R u109 Z2420 109),Z3868,Z5276⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5763 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1500,(R (R (R Z7447 u16 16) u80 80) u116 116),Z1500,Z1500⟩,(R (R Z2810 u39 39) u56 56),(R (R (R Z4338 u39 39) u86 86) u103 103)⟩,⟨⟨Z357,Z6288,Z357,Z357⟩,Z1838,(R u124 (R u120 Z3307 120) 124),(R (R Z4740 u72 72) u96 96)⟩,⟨⟨Z580,(R Z6608 u116 116),Z580,Z580⟩,(R Z2185 u108 108),Z3665,Z5028⟩,⟨⟨(R u29 Z1044 29),(R (R Z7072 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u49 Z2492 49),(R Z3983 u72 72),(R (R Z5443 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5976,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7466 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2946,(R Z4447 u26 26)⟩,⟨⟨(R Z483 u26 26),(R (R (R Z6324 u16 16) u80 80) u108 108),(R Z483 u26 26),(R Z483 u26 26)⟩,Z1940,Z3392,(R (R (R Z4802 u72 72) u86 86) u96 96)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6766,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z2241,Z3759,(R Z5105 u87 87)⟩,⟨⟨(R u93 Z1286 93),(R (R Z7192 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u49 Z2524 49),(R Z4062 u86 86),(R (R (R Z5487 u39 39) u86 86) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5588 u26 26),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1408,(R (R Z7402 u16 16) u80 80),Z1408,Z1408⟩,(R u49 Z2589 49),(R (R Z4158 u39 39) u103 103)⟩,⟨⟨(R u65 Z227 65),Z6096,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1763,(R (R Z7781 u64 64) u108 108),Z1763,Z1763⟩,(R u124 Z3031 124),Z4563⟩,⟨⟨Z519,Z6416,Z519,Z519⟩,Z2048,Z3498,(R (R (R Z4878 u39 39) u72 72) u103 103)⟩,⟨⟨Z830,(R Z6857 u116 116),Z830,Z830⟩,(R u109 Z2323 109),Z3823,(R Z5221 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5709 u39 39) u96 96) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1485 93),(R (R Z7419 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2731,(R (R Z4224 u39 39) u103 103)⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z6220,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,Z1823,(R u109 (R u93 Z3151 93) 109),(R (R Z4631 u39 39) u103 103)⟩,⟨⟨Z560,(R Z6544 u108 108),Z560,Z560⟩,Z2151,Z3613,(R Z4965 u86 86)⟩,⟨⟨(R Z959 u20 20),Z6992,(R Z959 u20 20),(R Z959 u20 20)⟩,(R (R (R Z2456 u46 46) u47 47) u64 64),Z3877,(R (R Z5286 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5795 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1508 29),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u120 (R u88 Z2875 88) 120),(R Z4386 u87 87)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z6298 u16 16) u80 80),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,Z1857,Z3325,(R (R Z4753 u72 72) u86 86)⟩,⟨⟨(R Z588 u16 16),(R Z6648 u108 108),(R Z588 u16 16),(R Z588 u16 16)⟩,Z2189,Z3675,(R (R Z5035 u39 39) u103 103)⟩,⟨⟨Z1114,(R (R (R Z7076 u16 16) u80 80) u116 116),Z1114,Z1114⟩,(R u49 Z2505 49),(R Z4011 u72 72),(R (R (R (R Z5456 u39 39) u86 86) u96 96) u103 103)⟩⟩,⟨⟨⟨Z141,Z5996,Z141,Z141⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u124 Z2976 124),(R (R Z4482 u39 39) u103 103)⟩,⟨⟨Z496,(R (R Z6330 u16 16) u80 80),Z496,Z496⟩,Z1954,Z3417,(R (R Z4812 u72 72) u86 86)⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z6782 u16 16) u80 80),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,Z2247,Z3764,(R Z5114 u87 87)⟩,⟨⟨Z1353,(R (R Z7199 u16 16) u80 80),Z1353,Z1353⟩,(R u49 Z2529 49),Z4083,(R (R (R Z5524 u39 39) u87 87) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5535 u87 87) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1359,(R (R Z7293 u16 16) u80 80),Z1359,Z1359⟩,(R u113 Z2556 113),Z4099⟩,⟨⟨(R Z165 u20 20),Z6016,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1735,(R (R Z7479 u16 16) u80 80),Z1735,Z1735⟩,Z2999,(R (R (R Z4521 u39 39) u96 96) u103 103)⟩,⟨⟨Z503,(R (R Z6340 u16 16) u80 80),Z503,Z503⟩,Z1968,Z3452,(R (R (R (R Z4830 u26 26) u39 39) u72 72) u103 103)⟩,⟨⟨(R Z720 u80 80),(R (R Z6788 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,Z2257,Z3773,(R Z5141 u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5616 u26 26),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1419,(R (R Z7407 u16 16) u80 80),Z1419,Z1419⟩,(R u113 Z2615 113),(R Z4194 u86 86)⟩,⟨⟨Z255,Z6136,Z255,Z255⟩,Z1799,Z3051,(R (R Z4591 u39 39) u103 103)⟩,⟨⟨Z543,Z6436,Z543,Z543⟩,(R u120 Z2073 120),Z3528,(R (R Z4913 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6917 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z2359 109),Z3850,(R Z5247 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5725 u39 39) u96 96) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1490 93),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u62 Z2752 62),Z4251⟩,⟨⟨Z308,Z6244,Z308,Z308⟩,Z1830,(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),Z4656⟩,⟨⟨Z567,(R Z6580 u116 116),Z567,Z567⟩,Z2170,Z3619,Z4992⟩,⟨⟨(R u84 Z1018 84),(R Z7009 u108 108),(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2475,Z3882,(R (R Z5426 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5823 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1592 93),(R (R Z7459 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u120 (R Z2887 u116 116) 120),(R Z4431 u26 26)⟩,⟨⟨Z429,(R (R Z6310 u16 16) u80 80),Z429,Z429⟩,Z1871,Z3337,(R (R Z4769 u72 72) u86 86)⟩,⟨⟨(R Z615 u108 108),Z6696,(R Z615 u108 108),(R Z615 u108 108)⟩,Z2230,Z3730,Z5072⟩,⟨⟨Z1167,(R Z7130 u108 108),Z1167,Z1167⟩,(R u113 Z2512 113),(R Z4024 u72 72),(R (R (R Z5465 u39 39) u86 86) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5551 u39 39) u87 87) u103 103),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1369,(R (R (R Z7300 u16 16) u80 80) u108 108),Z1369,Z1369⟩,(R u49 Z2576 49),Z4122⟩,⟨⟨Z176,(R (R Z6042 u16 16) u80 80),Z176,Z176⟩,⟨Z1752,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1752,Z1752⟩,Z3017,(R Z4526 u96 96)⟩,⟨⟨Z508,Z6368,Z508,Z508⟩,Z1973,Z3462,(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103)⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,(R u109 Z2313 109),Z3797,(R (R Z5167 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5631 u26 26) u39 39) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z7412 u16 16) u80 80),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R (R Z2649 u56 56) u60 60),(R Z4210 u96 96)⟩,⟨⟨Z263,(R (R Z6176 u16 16) u80 80),Z263,Z263⟩,(R Z1814 u103 103),(R u124 (R (R Z3099 u108 108) u116 116) 124),Z4599⟩,⟨⟨Z548,Z6500,Z548,Z548⟩,(R u109 Z2110 109),Z3581,Z4928⟩,⟨⟨Z883,(R (R Z6936 u16 16) u80 80),Z883,Z883⟩,(R u109 Z2409 109),Z3857,(R Z5261 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5737 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1497 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2787,(R Z4322 u86 86)⟩,⟨⟨(R (R (R Z350 u72 72) u87 87) u103 103),(R Z6268 u108 108),(R (R (R Z350 u72 72) u87 87) u103 103),(R (R (R Z350 u72 72) u87 87) u103 103)⟩,Z1835,Z3263,(R Z4733 u72 72)⟩,⟨⟨Z574,Z6596,Z574,Z574⟩,Z2182,Z3642,(R (R Z5013 u39 39) u103 103)⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R Z7068 u16 16) u80 80),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,(R (R Z2486 u80 80) u108 108),(R Z3975 u72 72),(R (R Z5434 u26 26) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5964,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z7463 u16 16) u80 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,(R u113 Z2927 113),(R (R (R Z4438 u26 26) u39 39) u103 103)⟩,⟨⟨Z460,(R (R Z6316 u16 16) u80 80),Z460,Z460⟩,(R Z1920 u103 103),Z3357,(R Z4783 u72 72)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6741 u108 108),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R Z2238 u108 108),Z3741,(R Z5101 u86 86)⟩,⟨⟨(R u29 Z1266 29),(R (R Z7173 u16 16) u80 80),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u113 Z2521 113),Z4051,(R (R (R Z5481 u39 39) u86 86) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5561 u39 39) u87 87) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1394,(R (R Z7398 u16 16) u80 80),Z1394,Z1394⟩,(R u49 Z2586 49),Z4151⟩,⟨⟨(R Z189 u72 72),(R Z6074 u108 108),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1760,(R Z7742 u116 116),Z1760,Z1760⟩,(R u124 Z3026 124),(R (R Z4558 u39 39) u103 103)⟩,⟨⟨Z512,Z6396,Z512,Z512⟩,Z2030,Z3488,(R (R (R Z4868 u39 39) u72 72) u103 103)⟩,⟨⟨(R Z773 u80 80),Z6848,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u109 Z2318 109),Z3811,(R (R (R Z5214 u39 39) u86 86) u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5662 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),Z4219⟩,⟨⟨Z291,Z6204,Z291,Z291⟩,Z1820,(R u124 (R (R Z3104 u108 108) u116 116) 124),(R (R Z4627 u39 39) u103 103)⟩,⟨⟨Z556,Z6524,Z556,Z556⟩,(R u109 Z2122 109),Z3591,(R Z4954 u86 86)⟩,⟨⟨(R u84 Z924 84),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u84 Z924 84),(R u84 Z924 84)⟩,(R u109 Z2421 109),Z3873,(R (R Z5277 u39 39) u103 103)⟩⟩,⟨⟨⟨Z88,(R (R Z5789 u39 39) u103 103),Z88,Z88⟩,⟨(R u29 Z1502 29),(R (R Z7448 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u120 Z2815 120),(R (R (R Z4339 u39 39) u86 86) u103 103)⟩,⟨⟨Z360,(R Z6292 u64 64),Z360,Z360⟩,Z1845,Z3318,(R (R (R Z4743 u39 39) u72 72) u103 103)⟩,⟨⟨Z581,(R (R Z6632 u108 108) u116 116),Z581,Z581⟩,(R Z2186 u108 108),Z3668,(R (R Z5029 u39 39) u103 103)⟩,⟨⟨(R u93 Z1088 93),(R (R Z7073 u16 16) u80 80),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u49 Z2493 49),(R (R Z3989 u72 72) u86 86),(R (R (R Z5446 u39 39) u86 86) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5980,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z7468 u16 16) u80 80) u108 108) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u62 Z2963 62),(R Z4452 u26 26)⟩,⟨⟨Z488,(R (R (R Z6325 u16 16) u80 80) u116 116),Z488,Z488⟩,Z1943,Z3395,(R (R Z4803 u72 72) u86 86)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6770,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z2243,Z3760,(R (R (R Z5107 u39 39) u87 87) u103 103)⟩,⟨⟨(R u93 Z1287 93),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u49 Z2525 49),Z4073,(R Z5493 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5590 u26 26) u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1409,(R (R Z7403 u16 16) u80 80),Z1409,Z1409⟩,(R u49 Z2590 49),(R (R Z4159 u39 39) u103 103)⟩,⟨⟨(R u65 Z233 65),Z6104,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1765,(R (R Z7797 u108 108) u116 116),Z1765,Z1765⟩,(R u124 Z3032 124),Z4564⟩,⟨⟨Z531,Z6420,Z531,Z531⟩,(R (R Z2053 u39 39) u56 56),Z3500,(R (R (R Z4882 u39 39) u72 72) u103 103)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6868 u64 64) u108 108),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z2325 109),Z3830,(R (R (R Z5227 u39 39) u87 87) u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5710 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1486 93),(R (R Z7420 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2734,Z4227⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z6228,(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,Z1824,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z4632 u39 39) u103 103)⟩,⟨⟨Z561,(R Z6548 u116 116),Z561,Z561⟩,Z2152,Z3614,(R (R Z4968 u87 87) u96 96)⟩,⟨⟨(R Z960 u20 20),(R Z6994 u108 108),(R Z960 u20 20),(R Z960 u20 20)⟩,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z3878,(R (R Z5287 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5801,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z7453 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u120 (R u88 Z2876 88) 120),(R (R (R Z4389 u39 39) u87 87) u103 103)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z6300 u16 16) u80 80),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R (R Z1865 u108 108) u116 116),Z3327,(R (R Z4755 u26 26) u72 72)⟩,⟨⟨Z593,(R Z6664 u116 116),Z593,Z593⟩,Z2197,Z3691,Z5041⟩,⟨⟨(R Z1116 u24 24),(R (R Z7077 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u113 Z2506 113),(R (R (R Z4017 u39 39) u72 72) u103 103),(R (R Z5457 u86 86) u96 96)⟩⟩,⟨⟨⟨Z146,Z6000,Z146,Z146⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7474 u16 16) u80 80) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u124 Z2986 124),(R Z4514 u96 96)⟩,⟨⟨Z497,(R (R Z6332 u16 16) u80 80),Z497,Z497⟩,Z1957,Z3427,(R (R Z4814 u72 72) u87 87)⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z6784 u16 16) u80 80),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,Z2249,Z3765,(R Z5118 u26 26)⟩,⟨⟨Z1354,(R (R Z7200 u16 16) u80 80),Z1354,Z1354⟩,(R u49 Z2530 49),Z4084,(R Z5525 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5536 u87 87) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1360,(R (R Z7294 u16 16) u80 80),Z1360,Z1360⟩,(R u113 Z2557 113),Z4117⟩,⟨⟨(R Z166 u20 20),Z6020,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1736,(R (R Z7480 u16 16) u80 80),Z1736,Z1736⟩,Z3011,(R (R (R Z4522 u39 39) u96 96) u103 103)⟩,⟨⟨Z504,(R (R (R Z6345 u16 16) u64 64) u80 80),Z504,Z504⟩,Z1969,Z3455,(R (R Z4831 u26 26) u72 72)⟩,⟨⟨(R Z721 u80 80),(R (R Z6789 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,Z2260,Z3774,(R (R Z5157 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5617 u26 26) u39 39) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1437 u20 20) u26 26) u60 60),(R (R Z7408 u16 16) u80 80),(R (R (R Z1437 u20 20) u26 26) u60 60),(R (R (R Z1437 u20 20) u26 26) u60 60)⟩,(R u113 Z2616 113),(R Z4195 u86 86)⟩,⟨⟨Z259,(R Z6144 u108 108),Z259,Z259⟩,Z1800,(R u124 Z3079 124),(R (R Z4592 u39 39) u103 103)⟩,⟨⟨Z544,Z6440,Z544,Z544⟩,(R u45 Z2084 45),Z3531,Z4920⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6932 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z2360 109),Z3854,(R Z5258 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5726 u39 39) u96 96) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1492 93),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u62 Z2754 62),(R (R Z4314 u86 86) u87 87)⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z6252,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,Z1832,Z3258,Z4671⟩,⟨⟨Z568,Z6584,Z568,Z568⟩,Z2171,Z3620,(R (R Z4994 u39 39) u103 103)⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z7016 u108 108) u116 116),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,(R Z2482 u108 108),Z3885,(R (R Z5430 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5942,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1595 93),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2895 49),(R Z4434 u26 26)⟩,⟨⟨(R u65 Z434 65),(R (R Z6312 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1894 u39 39),Z3339,(R (R Z4773 u72 72) u96 96)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6704,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z2235,Z3733,(R (R Z5091 u86 86) u96 96)⟩,⟨⟨(R (R Z1169 u24 24) u31 31),(R Z7131 u116 116),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,(R u113 Z2514 113),(R Z4027 u72 72),(R Z5472 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5558 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1370,(R (R Z7305 u16 16) u80 80),Z1370,Z1370⟩,(R u49 Z2577 49),Z4123⟩,⟨⟨(R u84 Z181 84),(R (R Z6044 u16 16) u80 80),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1753,(R (R Z7486 u16 16) u80 80),Z1753,Z1753⟩,Z3018,(R Z4527 u96 96)⟩,⟨⟨Z509,(R Z6376 u108 108),Z509,Z509⟩,Z1974,Z3464,(R (R Z4852 u72 72) u96 96)⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z6809,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,(R u109 Z2314 109),Z3799,(R (R Z5171 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5654 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1453 84),(R (R Z7413 u16 16) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z4211 u96 96)⟩,⟨⟨Z267,Z6184,Z267,Z267⟩,Z1815,(R u124 (R Z3101 u108 108) 124),Z4619⟩,⟨⟨Z550,(R Z6508 u108 108),Z550,Z550⟩,(R u109 Z2115 109),Z3582,(R (R Z4929 u39 39) u103 103)⟩,⟨⟨(R Z906 u20 20),(R (R Z6937 u16 16) u80 80),(R Z906 u20 20),(R Z906 u20 20)⟩,(R u109 Z2411 109),Z3861,(R Z5267 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5753 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1498 93),(R (R Z7445 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2802,(R (R Z4326 u86 86) u96 96)⟩,⟨⟨(R (R (R Z351 u72 72) u87 87) u103 103),(R Z6272 u116 116),(R (R (R Z351 u72 72) u87 87) u103 103),(R (R (R Z351 u72 72) u87 87) u103 103)⟩,Z1836,(R u124 (R u120 Z3295 120) 124),(R (R Z4736 u72 72) u86 86)⟩,⟨⟨Z575,(R Z6600 u64 64),Z575,Z575⟩,(R Z2183 u108 108),Z3649,Z5020⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R Z7069 u16 16) u80 80),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,(R (R Z2487 u80 80) u108 108),(R Z3976 u72 72),(R (R (R (R Z5435 u26 26) u39 39) u86 86) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5968,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R Z7464 u16 16) u80 80),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,(R u113 Z2933 113),(R (R (R Z4439 u26 26) u39 39) u103 103)⟩,⟨⟨Z463,(R (R Z6320 u16 16) u80 80),Z463,Z463⟩,Z1924,Z3359,(R (R (R Z4800 u26 26) u72 72) u86 86)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z6749 u16 16) u80 80),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R Z2239 u108 108),Z3756,(R Z5103 u87 87)⟩,⟨⟨(R Z1278 u26 26),(R (R Z7188 u16 16) u80 80),(R Z1278 u26 26),(R Z1278 u26 26)⟩,Z2522,Z4054,(R (R (R Z5482 u39 39) u86 86) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5565 u39 39) u87 87) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1406,(R (R Z7400 u16 16) u80 80),Z1406,Z1406⟩,(R u49 Z2587 49),Z4152⟩,⟨⟨(R u1 Z195 1),(R Z6076 u108 108),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1761,(R (R Z7753 u64 64) u108 108),Z1761,Z1761⟩,(R u124 Z3028 124),(R (R Z4559 u39 39) u103 103)⟩,⟨⟨Z515,Z6408,Z515,Z515⟩,Z2043,Z3489,(R (R (R Z4876 u39 39) u72 72) u103 103)⟩,⟨⟨(R Z774 u80 80),(R Z6855 u64 64),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u109 Z2320 109),Z3813,(R Z5215 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5682 u39 39) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R Z7417 u16 16) u80 80) u116 116),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z4222 u39 39) u103 103)⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z6208 u108 108),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,Z1821,(R u109 (R u93 Z3147 93) 109),(R (R Z4628 u39 39) u103 103)⟩,⟨⟨Z557,Z6528,Z557,Z557⟩,Z2136,Z3595,(R Z4957 u86 86)⟩,⟨⟨(R Z934 u86 86),(R (R Z6943 u16 16) u80 80),(R Z934 u86 86),(R Z934 u86 86)⟩,(R u109 Z2424 109),Z3874,Z5280⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5790 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1503 29),(R (R Z7450 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u120 Z2818 120),(R Z4367 u86 86)⟩,⟨⟨Z366,(R (R Z6294 u16 16) u80 80),Z366,Z366⟩,Z1848,Z3320,(R Z4744 u72 72)⟩,⟨⟨Z585,(R Z6636 u108 108),Z585,Z585⟩,Z2187,Z3671,(R (R Z5030 u39 39) u103 103)⟩,⟨⟨Z1102,(R (R Z7074 u16 16) u80 80),Z1102,Z1102⟩,(R u49 Z2497 49),(R (R Z3991 u72 72) u86 86),(R Z5447 u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5988,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2970 u26 26) u60 60),(R Z4467 u26 26)⟩,⟨⟨Z491,(R (R (R Z6326 u16 16) u80 80) u116 116),Z491,Z491⟩,(R Z1946 u46 46),Z3399,(R (R (R (R Z4805 u39 39) u72 72) u86 86) u103 103)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6779 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z2244,Z3762,(R Z5108 u87 87)⟩,⟨⟨Z1349,(R (R (R Z7196 u16 16) u80 80) u116 116),Z1349,Z1349⟩,(R u49 Z2526 49),Z4075,(R Z5498 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5598 u26 26) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1410,(R (R (R Z7404 u16 16) u80 80) u108 108),Z1410,Z1410⟩,(R u49 Z2591 49),Z4163⟩,⟨⟨Z244,(R (R Z6110 u16 16) u80 80),Z244,Z244⟩,⟨(R Z1786 u39 39),(R Z7799 u108 108),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u124 Z3033 124),Z4567⟩,⟨⟨Z536,(R Z6424 u108 108),Z536,Z536⟩,Z2067,Z3503,(R Z4888 u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6873 u64 64) u116 116),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 Z2328 109),Z3842,(R Z5230 u87 87)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5716 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1487 93),(R (R Z7421 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u62 Z2742 62),Z4230⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R (R Z6234 u16 16) u80 80),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,Z1826,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z4646 u39 39) u103 103)⟩,⟨⟨Z562,Z6564,Z562,Z562⟩,Z2156,Z3615,(R (R (R Z4971 u39 39) u87 87) u103 103)⟩,⟨⟨(R u84 Z971 84),(R Z6995 u116 116),(R u84 Z971 84),(R u84 Z971 84)⟩,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z3879,(R (R Z5291 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5806,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u120 (R u88 Z2881 88) 120),(R (R (R Z4390 u39 39) u87 87) u103 103)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z6305 u16 16) u80 80),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R (R Z1868 u108 108) u116 116),Z3328,(R (R Z4757 u72 72) u96 96)⟩,⟨⟨Z594,(R Z6668 u116 116),Z594,Z594⟩,Z2198,Z3703,(R Z5062 u96 96)⟩,⟨⟨(R Z1119 u24 24),(R (R Z7078 u16 16) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u113 Z2507 113),(R (R (R Z4018 u39 39) u72 72) u103 103),(R (R Z5458 u86 86) u96 96)⟩⟩,⟨⟨⟨Z148,(R Z6004 u108 108),Z148,Z148⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7476 u16 16) u80 80) u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u124 Z2987 124),(R Z4515 u96 96)⟩,⟨⟨Z498,(R (R Z6336 u16 16) u80 80),Z498,Z498⟩,Z1961,Z3430,(R (R (R Z4815 u72 72) u87 87) u96 96)⟩,⟨⟨Z714,(R (R Z6785 u16 16) u80 80),Z714,Z714⟩,Z2251,Z3767,(R (R (R Z5119 u26 26) u39 39) u103 103)⟩,⟨⟨Z1355,(R Z7250 u108 108),Z1355,Z1355⟩,(R u49 Z2531 49),(R (R Z4091 u39 39) u103 103),(R Z5527 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15809 ok15809)
