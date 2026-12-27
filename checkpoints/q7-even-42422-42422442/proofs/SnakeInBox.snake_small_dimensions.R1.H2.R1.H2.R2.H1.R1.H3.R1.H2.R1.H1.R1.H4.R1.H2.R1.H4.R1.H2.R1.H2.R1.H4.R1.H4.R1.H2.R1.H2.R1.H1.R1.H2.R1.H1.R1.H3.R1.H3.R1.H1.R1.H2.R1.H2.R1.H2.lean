import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s26590 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827140743299136) (lf 57349) (lf 57349)) (node (lf 26941189316623) (lf 8855446057362144362542) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134423) (lf 828743699055116308) (lf 14430134423) (lf 14430134423)) (lf 7986864191)) (node (node (lf 1188989885655097350) (lf 117658348077086) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 12416622761) (lf 1130493675953225742) (lf 12416622761) (lf 12416622761)) (node (lf 17248821471) (lf 140753461166112) (lf 17248821471) (lf 17248821471)) (lf 3195187)) (node (node (lf 10256524826167014998022) (lf 123158993305676) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11806208975238779502624) (lf 138005219033136) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1908841) (lf 9076897071433748742214) (lf 1908841) (lf 1908841)) (lf 3482023)) (node (node (lf 53330676293657) (lf 9298023791147809767454) (lf 53330676293657) (lf 53330676293657)) (node (lf 1044945627757707400) (lf 8560117987306438590472) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129856946225) (lf 16912449603))) (node (node (node (lf 1335435) (lf 112163272900684) (lf 1335435) (lf 1335435)) (node (lf 1369155863667154990) (lf 8855355999663247949896) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 123159665246360) (lf 140747554996246) (lf 123159665246360) (lf 123159665246360)) (lf 3219847)) (node (node (lf 11476770955) (lf 95669054717996) (lf 11476770955) (lf 11476770955)) (node (lf 417835) (lf 1130537656821645332) (lf 417835) (lf 417835)) (node (lf 1990887) (lf 8560172045895129923620) (lf 1990887) (lf 1990887)) (lf 3195205)) (node (node (lf 14429708439) (lf 138553498501216) (lf 14429708439) (lf 14429708439)) (node (lf 1663171) (lf 1130538759554515012) (lf 1663171) (lf 1663171)) (lf 15906726091) (lf 3539325)) (node (node (lf 125905692598437) (lf 95668786544686) (lf 125905692598437) (lf 125905692598437)) (node (lf 130306960629901) (lf 1153055654153191432) (lf 130306960629901) (lf 130306960629901)) (lf 16577896691) (lf 900827138461597726))) (node (node (node (lf 9463472261) (lf 131948912214083) (lf 9463472261) (lf 9463472261)) (node (lf 93091568025198314593337364) (lf 1130481580922486792) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056403) (lf 1098968476816801824) (lf 2056403) (lf 2056403)) (lf 3244303)) (node (node (lf 43433863667727) (lf 11677630510) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389140541) (lf 138005084799008) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 891820483057057840) (lf 7315693605) (lf 7315693605)) (lf 3424597)) (node (node (lf 84122774184073) (lf 7527055291976643887128) (lf 84122774184073) (lf 84122774184073)) (node (lf 98531217785703672605851654) (lf 1130538762238869612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132507057823917) (lf 11544059948)) (node (node (lf 101166412497032) (lf 1135017068535447624) (lf 101166412497032) (lf 101166412497032)) (node (lf 6510207049) (lf 891790796242812942) (lf 6510207049) (lf 6510207049)) (lf 138554908754100) (lf 13087604820))) (node (node (node (lf 1543626759) (lf 112160387203096) (lf 1543626759) (lf 1543626759)) (node (lf 16577405107) (lf 140754333794312) (lf 16577405107) (lf 16577405107)) (node (lf 1826911) (lf 1107986671322202144) (lf 1826911) (lf 1826911)) (lf 3309861)) (node (node (lf 12013707411) (lf 12885540928) (lf 12013707411) (lf 12013707411)) (node (lf 4362592287) (lf 138001057775654) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 1153055657374416952) (lf 1892455) (lf 1892455)) (lf 3490145)) (node (node (lf 14765490316) (lf 6641602572536254922782) (lf 14765490316) (lf 14765490316)) (node (lf 57729259986953) (lf 828737101985218568) (lf 57729259986953) (lf 57729259986953)) (lf 7584210991) (lf 639043)) (node (node (lf 59926672416805) (lf 9298077842039919706156) (lf 59926672416805) (lf 59926672416805)) (node (lf 1089988771729391762) (lf 8707745986390446866446) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1693418338862825528) (lf 1135002774548742190)))) (node (node (node (node (lf 286731) (lf 1135012667535679552) (lf 286731) (lf 286731)) (node (lf 91277957943850287122169870) (lf 864790090139303988) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16577650839) (lf 8707908119275567382548) (lf 16577650839) (lf 16577650839)) (lf 1720439936224313406)) (node (node (lf 110512261111943) (lf 11544100908) (lf 110512261111943) (lf 110512261111943)) (node (lf 12416524441) (lf 1130512367651176462) (lf 12416524441) (lf 12416524441)) (node (lf 876645) (lf 90163175014436) (lf 876645) (lf 876645)) (lf 3178809)) (node (node (lf 10268893331) (lf 14362001486) (lf 10268893331) (lf 10268893331)) (node (lf 106115624304824) (lf 1130531062167699512) (lf 106115624304824) (lf 106115624304824)) (node (lf 132506789404841) (lf 9076861061328427384936) (lf 132506789404841) (lf 132506789404841)) (lf 3424633)) (node (node (lf 352291) (lf 963857187447881758) (lf 352291) (lf 352291)) (node (lf 1053954476615417994) (lf 8707745983091911983112) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7584194665) (lf 878307490654584856))) (node (node (node (lf 7158066364012550996100) (lf 1080976068271767619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1482931) (lf 1080976068271784012) (lf 1482931) (lf 1482931)) (node (lf 761931) (lf 1153029266813255702) (lf 761931) (lf 761931)) (lf 3547567)) (node (node (lf 1155085) (lf 112161729380396) (lf 1155085) (lf 1155085)) (node (lf 1548459) (lf 1130531059885998102) (lf 1548459) (lf 1548459)) (node (lf 1925315) (lf 8707908128071660404772) (lf 1925315) (lf 1925315)) (lf 3162439)) (node (node (lf 18143619768341) (lf 711652309242986520) (lf 18143619768341) (lf 18143619768341)) (node (lf 55531042021381) (lf 1130534361642156102) (lf 55531042021381) (lf 55531042021381)) (lf 68727060930667) (lf 3441023)) (node (node (lf 6641602578041397330052) (lf 918833291304992820) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1062970472097464460) (lf 1153003977374351372) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16577880243) (lf 963877533244899358))) (node (node (node (lf 10000375941) (lf 1135024762163740739) (lf 10000375941) (lf 10000375941)) (node (lf 134702322573461) (lf 137997836402696) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321749) (lf 107756703236128) (lf 6510321749) (lf 6510321749)) (lf 3277079)) (node (node (lf 9961593105864873598986) (lf 138550143057966) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12953559221) (lf 137999715450916) (lf 12953559221) (lf 12953559221)) (node (lf 107598678076773038304034852) (lf 140753058463792) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3408215)) (node (node (lf 12416393367) (lf 7084360455804573614104) (lf 12416393367) (lf 12416393367)) (node (lf 127007083520135) (lf 140754334629998) (lf 127007083520135) (lf 127007083520135)) (lf 139104127590605) (lf 12080930868)) (node (node (lf 127555698237576) (lf 1135019267558703180) (lf 127555698237576) (lf 127555698237576)) (node (lf 7583932489) (lf 738668406764765198) (lf 7583932489) (lf 7583932489)) (lf 974963) (lf 878307491996762156))) (node (node (node (lf 4764917767) (lf 123155503644696) (lf 4764917767) (lf 4764917767)) (node (lf 135252682408114) (lf 137998104838156) (lf 135252682408114) (lf 135252682408114)) (node (lf 6510338079) (lf 1107993268392067104) (lf 6510338079) (lf 6510338079)) (lf 3227943)) (node (node (lf 1220629) (lf 131954281152576) (lf 1220629) (lf 1220629)) (node (lf 516127) (lf 138004547862566) (lf 516127) (lf 516127)) (node (lf 7986864231) (lf 1153030369411907652) (lf 7986864231) (lf 7986864231)) (lf 3195235)) (node (node (lf 86441664234464075638292494) (lf 774706002963824670) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 7047028745) (lf 1062924286098145288) (lf 7047028745) (lf 7047028745)) (lf 110620845065368920025317422) (lf 1597524)) (node (node (lf 90673421238059478307651620) (lf 900815588220796974) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 64327135043605) (lf 1153052356020912142) (lf 64327135043605) (lf 64327135043605)) (lf 2056435) (lf 918833290969448500)))) (node (node (node (node (lf 1204357) (lf 109962102161480) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260750) (lf 1008905279020630068) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101255881) (lf 828744798566613014) (lf 15101255881) (lf 15101255881)) (lf 141303419248833)) (node (node (lf 900803497552822404) (lf 13423149128) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106115288604825) (lf 1130493676355878932) (lf 106115288604825) (lf 106115288604825)) (node (lf 876611) (lf 1098968476816818212) (lf 876611) (lf 876611)) (lf 3350935)) (node (node (lf 118208171548823) (lf 14362001492) (lf 118208171548823) (lf 118208171548823)) (node (lf 140750441922744) (lf 1130538758749208632) (lf 140750441922744) (lf 140750441922744)) (node (lf 132506789159081) (lf 9076870070726705397868) (lf 132506789159081) (lf 132506789159081)) (lf 3187075)) (node (node (lf 1466531) (lf 1134993975838146590) (lf 1466531) (lf 1466531)) (node (lf 5167947789) (lf 8707754990291166740488) (lf 5167947789) (lf 5167947789)) (lf 132507192107241) (lf 963877532842246168))) (node (node (node (lf 2483101701) (lf 13086916686) (lf 2483101701) (lf 2483101701)) (node (lf 1990835) (lf 1135019264605585484) (lf 1990835) (lf 1990835)) (node (lf 12765570287955020955674) (lf 9076861016248450646038) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3293449)) (node (node (lf 11610988677) (lf 123156845821996) (lf 11610988677) (lf 11610988677)) (node (lf 2056383) (lf 16844718112) (lf 2056383) (lf 2056383)) (node (lf 8929278100447367282850) (lf 134148203610150) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342663)) (node (node (lf 31337759301641) (lf 864783497632940056) (lf 31337759301641) (lf 31337759301641)) (node (lf 1026932878649893058) (lf 1130533264412213352) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 62129722466349) (lf 13087604771)) (node (node (lf 1324083581831888902) (lf 918839888374759488) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 7449731143) (lf 9002749775282748817420) (lf 7449731143) (lf 7449731143)) (lf 8389566549) (lf 1135014319085289502))) (node (node (node (lf 13221666949) (lf 1135039060579942512) (lf 13221666949) (lf 13221666949)) (node (lf 103915996881045) (lf 1130511267736879112) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389369941) (lf 108856349163552) (lf 8389369941) (lf 8389369941)) (lf 3408159)) (node (node (lf 783713206178758790) (lf 12080234548) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12685058221) (lf 1130512369127571492) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 1099009158747635760) (lf 15638241445) (lf 15638241445)) (lf 3391835)) (node (node (lf 12416393353) (lf 864774696573861912) (lf 12416393353) (lf 12416393353)) (node (lf 8486466154191170060422) (lf 8707493781512778776584) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9298240007368016167084) (lf 12885450816)) (node (node (lf 11611234443) (lf 8855220876281263800364) (lf 11611234443) (lf 11611234443)) (node (lf 1513271053890732104) (lf 7305649321597894688782) (lf 1513271053890732104) (lf 1513271053890732104)) (lf 16577781975) (lf 94563637682220))) (node (node (node (lf 13355786375) (lf 94568603549726) (lf 13355786375) (lf 13355786375)) (node (lf 135252682358934) (lf 1130512367516958732) (lf 135252682358934) (lf 135252682358934)) (node (lf 778319) (lf 1107994367903711264) (lf 778319) (lf 778319)) (lf 3391789)) (node (node (lf 12147925139) (lf 13422461000) (lf 12147925139) (lf 12147925139)) (node (lf 1564847) (lf 17181925414) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 9003083072441500418116) (lf 7986798631) (lf 7986798631)) (lf 3228009)) (node (node (lf 104464276177038) (lf 783713201815928862) (lf 104464276177038) (lf 104464276177038)) (node (lf 110514274869385) (lf 8707601867903835865096) (lf 110514274869385) (lf 110514274869385)) (lf 1080995317913796782) (lf 14362894422)) (node (node (lf 130303739125901) (lf 918829986730311726) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308434414017740820) (lf 1062930883167911956) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1711436585663037500) (lf 107214463991860)))) (node (node (node (node (lf 1204359) (lf 963880284506996808) (lf 1204359) (lf 1204359)) (node (lf 62125695688749) (lf 1080969471202066496) (lf 62125695688749) (lf 62125695688749)) (node (lf 15034138824) (lf 7231862349700968775702) (lf 15034138824) (lf 15034138824)) (lf 141303352131776)) (node (node (lf 900812294652502148) (lf 14362673238) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 499739) (lf 1130512368053829652) (lf 499739) (lf 499739)) (node (lf 1990885) (lf 7305739405685070168100) (lf 1990885) (lf 1990885)) (lf 3506497)) (node (node (lf 118208171532435) (lf 123159664394326) (lf 118208171532435) (lf 118208171532435)) (node (lf 614467) (lf 1130531062973005892) (lf 614467) (lf 614467)) (lf 1080992019110232232) (lf 3416479)) (node (node (lf 10773348923200854310916) (lf 918828893258481708) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713566560397) (lf 9003056017858387312648) (lf 112713566560397) (lf 112713566560397)) (lf 132507124990184) (lf 774706001822973982))) (node (node (node (lf 4630618117) (lf 138551552344142) (lf 4630618117) (lf 4630618117)) (node (lf 31339638464533) (lf 1135030259721961556) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056413) (lf 1153056754604359702) (lf 2056413) (lf 2056413)) (lf 3244301)) (node (node (lf 1171471) (lf 105564793733166) (lf 1171471) (lf 1171471)) (node (lf 1126004373065187498) (lf 138001997414432) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 7047258181) (lf 1108015258624950310) (lf 7047258181) (lf 7047258181)) (lf 3211601)) (node (node (lf 31338296188937) (lf 7084324427007554584600) (lf 31338296188937) (lf 31338296188937)) (node (lf 1026932878448541828) (lf 140754334580840) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 132507057873101) (lf 10940039198)) (node (node (lf 101716168319113) (lf 109962437705800) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028197523471) (lf 6051198666989325418510) (lf 61028197523471) (lf 61028197523471)) (lf 139104664576181) (lf 112161460944931))) (node (node (node (lf 1006706695) (lf 95667712540696) (lf 1006706695) (lf 1006706695)) (node (lf 9002857885867424759956) (lf 1130533257969762312) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1843421) (lf 17180262432) (lf 1843421) (lf 1843421)) (lf 3277089)) (node (node (lf 95668115988614) (lf 131953475846196) (lf 95668115988614) (lf 95668115988614)) (node (lf 16980091053) (lf 1130537657895387172) (lf 16980091053) (lf 16980091053)) (node (lf 16443547845) (lf 8560172056890246201400) (lf 16443547845) (lf 16443547845)) (lf 3318163)) (node (node (lf 14832279693) (lf 1134990677303214104) (lf 14832279693) (lf 14832279693)) (node (lf 57729259987013) (lf 8707529810309797806088) (lf 57729259987013) (lf 57729259987013)) (lf 9298240007367613317292) (lf 13423370312)) (node (node (lf 8633859947400709554314) (lf 900814488709169196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7718215763) (lf 140747018125326) (lf 7718215763) (lf 7718215763)) (lf 7986815033) (lf 1135014320024813612))) (node (node (node (lf 1122313) (lf 109961766567966) (lf 1122313) (lf 1122313)) (node (lf 3825639449) (lf 1130537656284774412) (lf 3825639449) (lf 3825639449)) (node (lf 15101321375) (lf 1099008059235991584) (lf 15101321375) (lf 15101321375)) (lf 3506479)) (node (node (lf 810731505810817156) (lf 138551887888456) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35738356228145) (lf 138004279394352) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638257863) (lf 9003056051943247773766) (lf 15638257863) (lf 15638257863)) (lf 3162479)) (node (node (lf 999903581552427150) (lf 810734799580200990) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 15638012101) (lf 891787497708060680) (lf 15638012101) (lf 15638012101)) (lf 131407344877742) (lf 16107462768)) (node (node (lf 1062944631225090188) (lf 1080959575597367342) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12618104422856248672326) (lf 7305649324896429572116) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 141304224719085) (lf 1080962877555081268))))) (node (node (node (node (node (lf 90117) (lf 105558753960000) (lf 90117) (lf 90117)) (node (lf 61026184060967) (lf 9298239972726016966702) (lf 61026184060967) (lf 61026184060967)) (node (lf 14967038151) (lf 1098959680723877908) (lf 14967038151) (lf 14967038151)) (lf 210014640652382)) (node (node (lf 1188989885655097348) (lf 123155906297886) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 12416622745) (lf 137998239055886) (lf 12416622745) (lf 12416622745)) (node (lf 17248821469) (lf 1108019656671526944) (lf 17248821469) (lf 17248821469)) (lf 3391797)) (node (node (lf 84023517438318590189256710) (lf 131955086458956) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11806208975238511067168) (lf 17181925424) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7584161865) (lf 1153055658313941062) (lf 7584161865) (lf 7584161865)) (lf 3252619)) (node (node (lf 1297089471455674392) (lf 900806792127774750) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 5302231115) (lf 1153022668803866632) (lf 5302231115) (lf 5302231115)) (lf 7584211049) (lf 16913031292))) (node (node (node (lf 1597579) (lf 112155823800387) (lf 1597579) (lf 1597579)) (node (lf 1369155863667154988) (lf 1080973869248528456) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 15034024088) (lf 140747555078166) (lf 15034024088) (lf 15034024088)) (lf 3350935)) (node (node (lf 13624254603) (lf 98967589650476) (lf 13624254603) (lf 13624254603)) (node (lf 11584834534455200006170) (lf 140754333892628) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1892547) (lf 9002893903664964468772) (lf 1892547) (lf 1892547)) (lf 3227973)) (node (node (lf 14429642887) (lf 138554572243056) (lf 14429642887) (lf 14429642887)) (node (lf 1728707) (lf 140754334285892) (lf 1728707) (lf 1728707)) (lf 15906726059) (lf 3359103)) (node (node (lf 99517145063557) (lf 1008901985317683246) (lf 99517145063557) (lf 99517145063557)) (node (lf 1062970472097464516) (lf 6051171644292049518604) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16443662547) (lf 86867056287774))) (node (node (node (lf 10000343173) (lf 138546787287107) (lf 10000343173) (lf 10000343173)) (node (lf 93091568025198314593222676) (lf 1130484879457419272) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2056395) (lf 1107975676205760544) (lf 2056395) (lf 2056395)) (lf 3260687)) (node (node (lf 9961448981879698046982) (lf 117659421818926) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4094074925) (lf 135247849324571) (lf 4094074925) (lf 4094074925)) (node (lf 7852564549) (lf 1098986069003108400) (lf 7852564549) (lf 7852564549)) (lf 3490133)) (node (node (lf 10268893333) (lf 783709903281045528) (lf 10268893333) (lf 10268893333)) (node (lf 98531217821732469624815622) (lf 140754334613612) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 139104396091597) (lf 13087637548)) (node (node (lf 127555698237604) (lf 112161460961356) (lf 127555698237604) (lf 127555698237604)) (node (lf 7583948873) (lf 1071934784021987342) (lf 7583948873) (lf 7583948873)) (lf 134706416615604) (lf 131954482937968))) (node (node (node (lf 2617368583) (lf 10201186328) (lf 2617368583) (lf 2617368583)) (node (lf 16577454265) (lf 1130484879725854732) (lf 16577454265) (lf 16577454265)) (node (lf 6510338135) (lf 140749836845088) (lf 6510338135) (lf 6510338135)) (lf 3326245)) (node (node (lf 14161191059) (lf 12885590080) (lf 14161191059) (lf 14161191059)) (node (lf 532543) (lf 138001863180326) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 8560181070686570725444) (lf 7449944167) (lf 7449944167)) (lf 3514795)) (node (node (lf 120958896734348) (lf 7084324430306089467934) (lf 120958896734348) (lf 120958896734348)) (node (lf 7047028805) (lf 882780298318970888) (lf 7047028805) (lf 7047028805)) (lf 7449960527) (lf 1597518)) (node (node (lf 59926672416781) (lf 1135001672419541036) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327135158341) (lf 9002893891570336563214) (lf 64327135158341) (lf 64327135158341)) (lf 206716105719864) (lf 900818892459933748)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135014321366990912) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 104465350082702) (lf 9298023803242437673012) (lf 104465350082702) (lf 104465350082702)) (node (lf 122609976533143) (lf 9003056024455457079316) (lf 122609976533143) (lf 122609976533143)) (lf 141304224686305)) (node (node (lf 110512261111941) (lf 11678318638) (lf 110512261111941) (lf 110512261111941)) (node (lf 106115288703145) (lf 1130531059349127182) (lf 106115288703145) (lf 106115288703145)) (node (lf 942181) (lf 882795691481808932) (lf 942181) (lf 942181)) (lf 3359035)) (node (node (lf 118207768879251) (lf 15033172046) (lf 118207768879251) (lf 118207768879251)) (node (lf 1153027620231151800) (lf 1130533261190987832) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789388489) (lf 1153051262549065832) (lf 132506789388489) (lf 132506789388489)) (lf 3449251)) (node (node (lf 417827) (lf 1080950779504345118) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 8781532959386884407304) (lf 1679437) (lf 1679437)) (lf 62129722695729) (lf 918817891968114712))) (node (node (node (lf 1089541) (lf 1080976073842098252) (lf 1089541) (lf 1089541)) (node (lf 12148170899) (lf 1135019264605536332) (lf 12148170899) (lf 12148170899)) (node (lf 761883) (lf 1153030366324899862) (lf 761883) (lf 761883)) (lf 3178761)) (node (node (lf 1207006482449645572) (lf 11543363628) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 2056381) (lf 140754333909014) (lf 2056381) (lf 2056381)) (node (lf 1925283) (lf 9003056033251550101540) (lf 1925283) (lf 1925283)) (lf 3211591)) (node (node (lf 13745439023113) (lf 711652309645639704) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681079912863791333380) (lf 1130537660177088582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 68726792478797) (lf 3473791)) (node (node (lf 8412490009117514285188) (lf 98967321477172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1062970472097415308) (lf 1107962482066194444) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2007157) (lf 1080950779504255006))) (node (node (node (lf 11074117765) (lf 1135024766928781398) (lf 11074117765) (lf 11074117765)) (node (lf 101716973625493) (lf 137997836484616) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321741) (lf 130849265991712) (lf 6510321741) (lf 6510321741)) (lf 3424537)) (node (node (lf 9961593105864873598982) (lf 105565196386356) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12953559213) (lf 137999715532836) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 1099008059235991600) (lf 15906709733) (lf 15906709733)) (lf 3424599)) (node (node (lf 101715094446217) (lf 7379508360984463310872) (lf 101715094446217) (lf 101715094446217)) (node (lf 1035945575462789314) (lf 1130538762775740532) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 139104127590573) (lf 12080144436)) (node (node (lf 1044936279962452104) (lf 138549740404814) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7584096333) (lf 738668407435853838) (lf 7584096333) (lf 7584096333)) (lf 974951) (lf 900814494413422636))) (node (node (node (lf 4765048839) (lf 131951596797976) (lf 4765048839) (lf 4765048839)) (node (lf 1107989974287270038) (lf 137998104920076) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6376054863) (lf 140750642249760) (lf 6376054863) (lf 6376054863)) (lf 3260711)) (node (node (lf 46732801155093) (lf 138551351017536) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581247) (lf 138004682096678) (lf 1581247) (lf 1581247)) (node (lf 7449927751) (lf 8707908145663846449220) (lf 7449927751) (lf 7449927751)) (lf 3424613)) (node (node (lf 86441664369572614550798358) (lf 9297933719155262193694) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12101532526851584983048) (lf 1107960283042938888) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 132507192090799) (lf 14362001443)) (node (node (lf 90673421238059478307651596) (lf 8265042160611307880494) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12544308438262509879364) (lf 1153055654555844622) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2056427) (lf 98966985883700)))) (node (node (node (node (lf 1335429) (lf 109956397858883) (lf 1335429) (lf 1335429)) (node (lf 130854635823246) (lf 9298167918430513791028) (lf 130854635823246) (lf 130854635823246)) (node (lf 15101255833) (lf 1062931982679539734) (lf 15101255833) (lf 15101255833)) (lf 141304157569248)) (node (node (lf 900812293645844612) (lf 13691584588) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 864792845361676440) (lf 137998641709076) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 106994141370981130044981282) (lf 891802890870849572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375425)) (node (node (lf 10268893319) (lf 15033172052) (lf 10268893319) (lf 10268893319)) (node (lf 140750441906360) (lf 140754334187576) (lf 140750441906360) (lf 140750441906360)) (node (lf 1080992019110461640) (lf 9076897092324469669996) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3219847)) (node (node (lf 1351717) (lf 783720904437121068) (lf 1351717) (lf 1351717)) (node (lf 7315496973) (lf 9002902895471056437256) (lf 7315496973) (lf 7315496973)) (lf 141303419363565) (lf 1008889885857701912))) (node (node (node (lf 4630585349) (lf 117660831105102) (lf 4630585349) (lf 4630585349)) (node (lf 1482805) (lf 131948912214094) (lf 1482805) (lf 1482805)) (node (lf 1827037) (lf 1153051257046138902) (lf 1827037) (lf 1827037)) (lf 3326217)) (node (node (lf 13758472325) (lf 131952938975276) (lf 13758472325) (lf 13758472325)) (node (lf 1466539) (lf 107756703186971) (lf 1466539) (lf 1466539)) (node (lf 1876069) (lf 17180262438) (lf 1876069) (lf 1876069)) (lf 3375433)) (node (node (lf 18143619751945) (lf 918826693161484312) (lf 18143619751945) (lf 18143619751945)) (node (lf 918844288368394372) (lf 1130534363923857512) (lf 918844288368394372) (lf 918844288368394372)) (lf 68726792429613) (lf 10939990040)) (node (node (lf 1324114368627269666) (lf 1008911880922333248) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 5302181903) (lf 1098955282677366796) (lf 5302181903) (lf 5302181903)) (lf 8389566517) (lf 94569275613228))) (node (node (node (lf 13221798021) (lf 86871619387416) (lf 13221798021) (lf 13221798021)) (node (lf 134702322458773) (lf 891787497707888648) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389369933) (lf 130849266073632) (lf 8389369933) (lf 8389369933)) (lf 3440927)) (node (node (lf 86871016292486) (lf 12080283700) (lf 86871016292486) (lf 86871016292486)) (node (lf 1548469) (lf 1130531060825522212) (lf 1548469) (lf 1548469)) (node (lf 16443613413) (lf 140753461166128) (lf 16443613413) (lf 16443613413)) (lf 3440987)) (node (node (lf 828746454143238280) (lf 9298023787849274884120) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1035945575395639430) (lf 8707502788712033533960) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8855504637150434525356) (lf 13087801408)) (node (node (lf 15772000427) (lf 7379508371979579588652) (lf 15772000427) (lf 15772000427)) (node (lf 1513271053890715720) (lf 8560027918612425900046) (lf 1513271053890715720) (lf 1513271053890715720)) (lf 135805928259798) (lf 1080958479508570156))) (node (node (node (lf 10134610055) (lf 95668115193886) (lf 10134610055) (lf 10134610055)) (node (lf 1515577) (lf 1130531059214909452) (lf 1515577) (lf 1515577)) (node (lf 6375989279) (lf 140750776483872) (lf 6375989279) (lf 6375989279)) (lf 3440941)) (node (node (lf 10268876933) (lf 117661166649416) (lf 10268876933) (lf 10268876933)) (node (lf 1564831) (lf 138001057775664) (lf 1564831) (lf 1564831)) (node (lf 6912794663) (lf 9076897070334237114436) (lf 6912794663) (lf 6912794663)) (lf 3309929)) (node (node (lf 122056462221454) (lf 8264925058224903012382) (lf 122056462221454) (lf 122056462221454)) (node (lf 15638012103) (lf 1062924286098194440) (lf 15638012103) (lf 15638012103)) (lf 1080995317913796782) (lf 15033720928)) (node (node (lf 130303739076749) (lf 8855355985369596788782) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308438262509764628) (lf 1107966880112705556) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 1711436585662906428) (lf 963869282075697204)))) (node (node (node (node (lf 1335431) (lf 1080973872671359048) (lf 1335431) (lf 1335431)) (node (lf 62126769446959) (lf 1135012667535818816) (lf 62126769446959) (lf 62126769446959)) (node (lf 123159665246360) (lf 7305649325995941199894) (lf 123159665246360) (lf 123159665246360)) (lf 3162371)) (node (node (lf 1006739467) (lf 15033761888) (lf 1006739467) (lf 1006739467)) (node (lf 516147) (lf 1130531059751780372) (lf 516147) (lf 516147)) (node (lf 1876163) (lf 8560118002699601379364) (lf 1876163) (lf 1876163)) (lf 3522881)) (node (node (lf 14429642899) (lf 131955757547606) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 1130533261996294212) (lf 680003) (lf 680003)) (lf 1080992018976014504) (lf 3441021)) (node (node (lf 10773348927598900822020) (lf 1080958479844114476) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886871693) (lf 8781713103371979554824) (lf 130305886871693) (lf 130305886871693)) (lf 140753663541480) (lf 810734798842003486))) (node (node (node (lf 2483200005) (lf 117653516222531) (lf 2483200005) (lf 2483200005)) (node (lf 64325255864357) (lf 1135039055815114836) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827027) (lf 882795691481792544) (lf 1827027) (lf 1827027)) (lf 3260685)) (node (node (lf 25840603750411) (lf 109962840309806) (lf 25840603750411) (lf 25840603750411)) (node (lf 1548349) (lf 138004279394336) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 140753461166118) (lf 7047258149) (lf 7047258149)) (lf 3244369)) (node (node (lf 10330428900450345598996) (lf 7527046284777389129752) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1630279) (lf 1130534364192292972) (lf 1630279) (lf 1630279)) (lf 132507057873069) (lf 10603749406)) (node (node (lf 128105521160357) (lf 109962437754952) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302231113) (lf 1153003977508569102) (lf 5302231113) (lf 5302231113)) (lf 139104664461493) (lf 112163273637964))) (node (node (node (lf 1543577607) (lf 98966247473176) (lf 1543577607) (lf 1543577607)) (node (lf 9002839869819446395028) (lf 1130534357481406472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980353229) (lf 882806686598234144) (lf 16980353229) (lf 16980353229)) (lf 3178789)) (node (node (lf 1543675923) (lf 138550545711156) (lf 1543675923) (lf 1543675923)) (node (lf 2072765) (lf 1130538757407031332) (lf 2072765) (lf 2072765)) (node (lf 16443547813) (lf 1153029269094957112) (lf 16443547813) (lf 16443547813)) (lf 3375457)) (node (node (lf 12617678988) (lf 1134990677303263256) (lf 12617678988) (lf 12617678988)) (node (lf 40136939708425) (lf 1153002877594271752) (lf 40136939708425) (lf 40136939708425)) (lf 1957999) (lf 13691543628)) (node (node (lf 1417261) (lf 8855337969871575646252) (lf 1417261) (lf 1417261)) (node (lf 5704933395) (lf 1071934784022118414) (lf 5704933395) (lf 5704933395)) (lf 7852597305) (lf 900815593925050414))) (node (node (node (lf 1188963496369373188) (lf 112160789856286) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4362543129) (lf 1130538755796418572) (lf 4362543129) (lf 4362543129)) (node (lf 14967038111) (lf 1108015258624950304) (lf 14967038111) (lf 14967038111)) (lf 3178801)) (node (node (lf 1237015) (lf 13690847308) (lf 1237015) (lf 1237015)) (node (lf 35737953509409) (lf 138004547862576) (lf 35737953509409) (lf 35737953509409)) (node (lf 16577847527) (lf 9003074066341757288518) (lf 16577847527) (lf 16577847527)) (lf 3211631)) (node (node (lf 35736342749209) (lf 864777995108745246) (lf 35736342749209) (lf 35736342749209)) (node (lf 13490495625) (lf 1098953083654111240) (lf 13490495625) (lf 13490495625)) (lf 1974385) (lf 16107044931)) (node (node (lf 1062952877763674252) (lf 1135002771931119662) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12617996332616565440534) (lf 8560027921910960783380) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 9445872513900345000124) (lf 1135006073083625524))))) (node (node (node (node (node (lf 90119) (lf 963877535526600768) (lf 90119) (lf 90119)) (node (lf 61026184060943) (lf 7527136372163099492404) (lf 61026184060943) (lf 61026184060943)) (node (lf 16577650887) (lf 1153022669609173012) (lf 16577650887) (lf 16577650887)) (lf 210014640521278)) (node (node (lf 92919001325703) (lf 131951999451166) (lf 92919001325703) (lf 92919001325703)) (node (lf 12953526441) (lf 137998239137806) (lf 12953526441) (lf 12953526441)) (node (lf 140752589668572) (lf 140753863868448) (lf 140752589668572) (lf 140752589668572)) (lf 3424565)) (node (node (lf 10256777027746147745798) (lf 138552156323916) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11806208974138999439392) (lf 1130511270958104632) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 13282160193960349040712) (lf 1153056757825585222) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375481)) (node (node (lf 303139) (lf 918821190637289502) (lf 303139) (lf 303139)) (node (lf 15772262603) (lf 7305793433487435923464) (lf 15772262603) (lf 15772262603)) (lf 62129856913457) (lf 711652308504789016))) (node (node (node (lf 1335443) (lf 963882476215304259) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 1135017065582280776) (lf 1466419) (lf 1466419)) (node (lf 778333) (lf 1153022669743390742) (lf 778333) (lf 778333)) (lf 3416479)) (node (node (lf 13624270987) (lf 105564659515436) (lf 13624270987) (lf 13624270987)) (node (lf 1564861) (lf 137998775926806) (lf 1564861) (lf 1564861)) (node (lf 1892515) (lf 8560181053094384680996) (lf 1892515) (lf 1892515)) (lf 3293509)) (node (node (lf 7895918115861830975622) (lf 6346391613663047041048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1613893) (lf 1130531063107223622) (lf 1613893) (lf 1613893)) (lf 16040943819) (lf 3383707)) (node (node (lf 125906229469349) (lf 864790095776448564) (lf 125906229469349) (lf 125906229469349)) (node (lf 990904631520952460) (lf 9002650696090946486284) (lf 990904631520952460) (lf 990904631520952460)) (lf 16443662515) (lf 107212987596830))) (node (node (node (lf 11074084997) (lf 138551552344148) (lf 11074084997) (lf 11074084997)) (node (lf 134702591025331) (lf 1130485978969063432) (lf 134702591025331) (lf 134702591025331)) (node (lf 1126021967398977738) (lf 140748494503968) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3162391)) (node (node (lf 9961593097067773902854) (lf 123156980039726) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8389107765) (lf 17180131355) (lf 8389107765) (lf 8389107765)) (node (lf 7852564517) (lf 140750776483888) (lf 7852564517) (lf 7852564517)) (lf 3539285)) (node (node (lf 101715094462601) (lf 7895990173451506008088) (lf 101715094462601) (lf 101715094462601)) (node (lf 98531217821735768159698950) (lf 1130537662861443182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 139104396091565) (lf 11678277678)) (node (node (lf 127554691563656) (lf 112161461010508) (lf 127554691563656) (lf 127554691563656)) (node (lf 7584096335) (lf 1107963581577822222) (lf 7584096335) (lf 7584096335)) (lf 138554908639412) (lf 138551552704636))) (node (node (node (lf 4764852231) (lf 10201235480) (lf 4764852231) (lf 4764852231)) (node (lf 16577405079) (lf 137998104789004) (lf 16577405079) (lf 16577405079)) (node (lf 6510338127) (lf 1044942872669356064) (lf 6510338127) (lf 6510338127)) (lf 3162407)) (node (node (lf 14161207443) (lf 117660629778496) (lf 14161207443) (lf 14161207443)) (node (lf 4228243487) (lf 138001997414438) (lf 4228243487) (lf 4228243487)) (node (lf 7047274567) (lf 8707755023276515573828) (lf 7047274567) (lf 7047274567)) (lf 3539297)) (node (node (lf 1302559) (lf 7379472335485979164702) (lf 1302559) (lf 1302559)) (node (lf 4899512329) (lf 891787497707929608) (lf 4899512329) (lf 4899512329)) (lf 7449927759) (lf 1335380)) (node (node (lf 59926403915789) (lf 7527082325669036064814) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734814781461) (lf 9003056021156922195982) (lf 46734814781461) (lf 46734814781461)) (lf 206715971502136) (lf 900818886352986164)))) (node (node (node (node (lf 1106053) (lf 918844286085726280) (lf 1106053) (lf 1106053)) (node (lf 130854635823274) (lf 918833285265195060) (lf 130854635823274) (lf 130854635823274)) (node (lf 135804116066455) (lf 9076861015148939018260) (lf 135804116066455) (lf 135804116066455)) (lf 141304224686273)) (node (node (lf 110512261243017) (lf 12080971828) (lf 110512261243017) (lf 110512261243017)) (node (lf 106115288703129) (lf 1130533258372415502) (lf 106115288703129) (lf 106115288703129)) (node (lf 827427) (lf 891802890870767652) (lf 827427) (lf 827427)) (lf 3391803)) (node (node (lf 87421443301511) (lf 16107044942) (lf 87421443301511) (lf 87421443301511)) (node (lf 1153027620231151800) (lf 1130534360702631992) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789388457) (lf 1153055660595642472) (lf 132506789388457) (lf 132506789388457)) (lf 3506553)) (node (node (lf 1351843) (lf 1134993975838097438) (lf 1351843) (lf 1351843)) (node (lf 5167996997) (lf 9002893888271801679880) (lf 5167996997) (lf 5167996997)) (lf 7584194609) (lf 83568521404440))) (node (node (node (lf 872488965) (lf 1135019264605519939) (lf 872488965) (lf 872488965)) (node (lf 16308936883) (lf 1008918473160163404) (lf 16308936883) (lf 16308936883)) (node (lf 778323) (lf 8707908120375079010326) (lf 778323) (lf 778323)) (lf 3211529)) (node (node (lf 11610988683) (lf 11543412780) (lf 11610988683) (lf 11610988683)) (node (lf 1564851) (lf 137999715434528) (lf 1564851) (lf 1564851)) (node (lf 1990851) (lf 9003074047650059616292) (lf 1990851) (lf 1990851)) (lf 3227975)) (node (node (lf 31337759301653) (lf 9297870665461944008728) (lf 31337759301653) (lf 31337759301653)) (node (lf 97926681115941660810297348) (lf 1130538759688732742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 68727060930637) (lf 3506559)) (node (node (lf 8412526037914533249156) (lf 1008905283852566580) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302214727) (lf 7231862344203410636812) (lf 5302214727) (lf 5302214727)) (lf 8389566579) (lf 1134996726899245086))) (node (node (node (lf 13221601413) (lf 1135030259721961539) (lf 13221601413) (lf 13221601413)) (node (lf 134702591025317) (lf 1130504670667014152) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389402717) (lf 135247849373728) (lf 8389402717) (lf 8389402717)) (lf 3490073)) (node (node (lf 96217938911371) (lf 109963242962996) (lf 96217938911371) (lf 96217938911371)) (node (lf 1581245) (lf 1130504672546062372) (lf 1581245) (lf 1581245)) (node (lf 16443580645) (lf 1108015258624950320) (lf 16443580645) (lf 16443580645)) (lf 3490135)) (node (node (lf 10268876937) (lf 810731501045317656) (lf 10268876937) (lf 10268876937)) (node (lf 963880284776317062) (lf 140754334679156) (lf 963880284776317062) (lf 963880284776317062)) (lf 139104127393965) (lf 13087703092)) (node (node (lf 3154485291) (lf 7379481350381815316524) (lf 3154485291) (lf 3154485291)) (node (lf 1513262256589733960) (lf 6789140487533087719438) (lf 1513262256589733960) (lf 1513262256589733960)) (lf 974935) (lf 918828892922937388))) (node (node (node (lf 9597689991) (lf 138548666662936) (lf 9597689991) (lf 9597689991)) (node (lf 135252279705750) (lf 1130504670935449612) (lf 135252279705750) (lf 135252279705750)) (node (lf 778327) (lf 1044943972181000224) (lf 778327) (lf 778327)) (lf 3309863)) (node (node (lf 10268876947) (lf 112163608428616) (lf 10268876947) (lf 10268876947)) (node (lf 12953575599) (lf 138005084799014) (lf 12953575599) (lf 12953575599)) (node (lf 7449927719) (lf 9003074065242245660740) (lf 7449927719) (lf 7449927719)) (lf 3178857)) (node (node (lf 86441664369572614550798350) (lf 6641611579735509680158) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 13490512069) (lf 140746615422984) (lf 13490512069) (lf 13490512069)) (lf 132507192058031) (lf 14362632278)) (node (node (lf 90673421238057828838834188) (lf 8855337970971087274030) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12544200348022960848916) (lf 8707538824106122330132) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2072701) (lf 107214463942708)))) (node (node (node (node (lf 1597573) (lf 109964249645128) (lf 1597573) (lf 1597573)) (node (lf 1071961176664260750) (lf 105558754050112) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430052505) (lf 1107967979624333334) (lf 14430052505) (lf 14430052505)) (lf 141304157569216)) (node (node (lf 7379454317793297612932) (lf 1376334) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 516157) (lf 1130504671472320532) (lf 516157) (lf 516157)) (node (lf 1892581) (lf 1044925280483147812) (lf 1892581) (lf 1892581)) (lf 3408193)) (node (node (lf 14429659287) (lf 16107044948) (lf 14429659287) (lf 14429659287)) (node (lf 565315) (lf 891820483057057819) (lf 565315) (lf 565315)) (node (lf 1080992019110461608) (lf 1153056760375722092) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3375485)) (node (node (lf 55528357404677) (lf 810742502201393196) (lf 55528357404677) (lf 55528357404677)) (node (lf 59928551661581) (lf 1153030365385375752) (lf 59928551661581) (lf 59928551661581)) (lf 141303419363561) (lf 1134990677303123992))) (node (node (node (lf 1409392645) (lf 131954482479182) (lf 1409392645) (lf 1409392645)) (node (lf 31339638579237) (lf 138546787287118) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810643) (lf 1153052356557783062) (lf 1810643) (lf 1810643)) (lf 3178765)) (node (node (lf 13758734477) (lf 138550008840236) (lf 13758734477) (lf 13758734477)) (node (lf 2056371) (lf 138001863180320) (lf 2056371) (lf 2056371)) (node (lf 7315726437) (lf 1062977062656868390) (lf 7315726437) (lf 7315726437)) (lf 3457357)) (node (node (lf 31338296188949) (lf 92369177919512) (lf 31338296188949) (lf 31338296188949)) (node (lf 8412634141899923931268) (lf 1130537662458789992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68726792233005) (lf 10201096216)) (node (node (lf 10847144907794593103878) (lf 1135012670488936512) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731087) (lf 8707908114877520871436) (lf 7449731087) (lf 7449731087)) (lf 7852433461) (lf 109962438402120))) (node (node (node (lf 7231862348606289805445) (lf 11275534360) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6936804533563976614036) (lf 1130512367248523272) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101305037) (lf 134148203610144) (lf 15101305037) (lf 15101305037)) (lf 3490079)) (node (node (lf 95667109314694) (lf 117659824472116) (lf 95667109314694) (lf 95667109314694)) (node (lf 16980091061) (lf 1130533259848810532) (lf 16980091061) (lf 16980091061)) (node (lf 15906676933) (lf 140753863868464) (lf 15906676933) (lf 15906676933)) (lf 3490139)) (node (node (lf 253979) (lf 918817892102406168) (lf 253979) (lf 253979)) (node (lf 1646665) (lf 1152999579059339272) (lf 1646665) (lf 1646665)) (lf 9298240007368015970476) (lf 13423108168)) (node (node (lf 11745452171) (lf 7527082324569524437036) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 8781388847497343172622) (lf 1728595) (lf 1728595)) (lf 7986913385) (lf 1080971124496269356))) (node (node (node (lf 13355835527) (lf 98966650126366) (lf 13355835527) (lf 13355835527)) (node (lf 35737953542169) (lf 1130533258238197772) (lf 35737953542169) (lf 35737953542169)) (node (lf 778271) (lf 1108013059601661984) (lf 778271) (lf 778271)) (lf 3457325)) (node (node (lf 12147957909) (lf 123158724870216) (lf 12147957909) (lf 12147957909)) (node (lf 12819226783) (lf 138001863180336) (lf 12819226783) (lf 12819226783)) (node (lf 16040927463) (lf 1153055658179723332) (lf 16040927463) (lf 16040927463)) (lf 3342697)) (node (node (lf 122058542669974) (lf 9297942726354516951070) (lf 122058542669974) (lf 122058542669974)) (node (lf 13490512009) (lf 828737101985349640) (lf 13490512009) (lf 13490512009)) (lf 131957436268718) (lf 15033172035)) (node (node (lf 846771849111306380) (lf 9298077843139431333934) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1761367) (lf 140747420729364) (lf 1761367) (lf 1761367)) (lf 1711436585126035516) (lf 963877534721294388)))) (node (node (node (node (lf 1597575) (lf 1080973874818842696) (lf 1597575) (lf 1597575)) (node (lf 62126769446957) (lf 9298239982621621616704) (lf 62126769446957) (lf 62126769446957)) (node (lf 15034138776) (lf 8560027923010472411158) (lf 15034138776) (lf 15034138776)) (lf 3187075)) (node (node (lf 2885804043) (lf 16107503728) (lf 2885804043) (lf 2885804043)) (node (lf 516139) (lf 1130533258775068692) (lf 516139) (lf 516139)) (node (lf 1876131) (lf 9076626836764408348708) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 10671546503) (lf 138552827412566) (lf 10671546503) (lf 10671546503)) (node (lf 1614019) (lf 1130534361507938372) (lf 1614019) (lf 1614019)) (lf 7449976939) (lf 3473789)) (node (node (lf 99517413531813) (lf 900815594260594734) (lf 99517413531813) (lf 99517413531813)) (node (lf 121509793800333) (lf 9003074032256896827400) (lf 121509793800333) (lf 121509793800333)) (lf 140753663525096) (lf 878300893987373086))) (node (node (node (lf 4630683653) (lf 117660831105108) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864341) (lf 138005084799003) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827019) (lf 891802890870751264) (lf 1827019) (lf 1827019)) (lf 3162383)) (node (node (lf 43432789794827) (lf 112161863598126) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362575925) (lf 138004547862560) (lf 4362575925) (lf 4362575925)) (node (lf 7852630117) (lf 140753863868454) (lf 7852630117) (lf 7852630117)) (lf 3375445)) (node (node (lf 10330428896601853558792) (lf 9297933715856727310360) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 47834058006599) (lf 1130537662727225452) (lf 47834058006599) (lf 47834058006599)) (lf 139104127639725) (lf 13087522846)) (node (node (lf 128104447385737) (lf 1008916278968844360) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510207053) (lf 738668406630514702) (lf 6510207053) (lf 6510207053)) (lf 138554908754148) (lf 13087604814))) (node (node (node (lf 2617319431) (lf 105563317338136) (lf 2617319431) (lf 2617319431)) (node (lf 9002857884217955877012) (lf 1130537656016338952) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810637) (lf 891813885987192864) (lf 1810637) (lf 1810637)) (lf 3195173)) (node (node (lf 3422740499) (lf 109964048269376) (lf 3422740499) (lf 3422740499)) (node (lf 1564735) (lf 140754334023716) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 8560181064089500958776) (lf 15369543845) (lf 15369543845)) (lf 3408225)) (node (node (lf 14765162636) (lf 864783498035593246) (lf 14765162636) (lf 14765162636)) (node (lf 7047028807) (lf 8707538817509052563464) (lf 7047028807) (lf 7047028807)) (lf 7584211047) (lf 13690830915)) (node (node (lf 59926672416811) (lf 9298059827641410191404) (lf 59926672416811) (lf 59926672416811)) (node (lf 16309215443) (lf 1098956382188994574) (lf 16309215443) (lf 16309215443)) (lf 206716105818216) (lf 918829992434565166))) (node (node (node (lf 1188989884648439812) (lf 10603839518) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1405158271937314840) (lf 140754333827084) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1843297) (lf 140753326932000) (lf 1843297) (lf 1843297)) (lf 3211569)) (node (node (lf 17044108140551) (lf 13690896460) (lf 17044108140551) (lf 17044108140551)) (node (lf 11806208975238779568176) (lf 138004682096688) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040911047) (lf 9076861042636729712710) (lf 16040911047) (lf 16040911047)) (lf 3285391)) (node (node (lf 53328528793625) (lf 864777995511398430) (lf 53328528793625) (lf 53328528793625)) (node (lf 128106595131529) (lf 7231952413996934955016) (lf 128106595131529) (lf 128106595131529)) (lf 62129856946281) (lf 16107724912)) (node (node (lf 1062952877763625100) (lf 1008901980485746734) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12618104422856248672278) (lf 9002749779680795328532) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9445872513899808129212) (lf 1135006070465912884))))) (node (node (node (node (node (lf 155659) (lf 1135012670153392192) (lf 155659) (lf 155659)) (node (lf 61026049777679) (lf 864790089736650804) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430036119) (lf 9002893894868871446548) (lf 14430036119) (lf 14430036119)) (lf 210014103650366)) (node (node (lf 110511187370119) (lf 138549069316126) (lf 110511187370119) (lf 110511187370119)) (node (lf 12953526425) (lf 1130511268139532302) (lf 12953526425) (lf 12953526425)) (node (lf 843877) (lf 140753998102560) (lf 843877) (lf 843877)) (lf 3522869)) (node (node (lf 87421443301523) (lf 688206) (lf 87421443301523) (lf 87421443301523)) (node (lf 141300197744825) (lf 1130512370469748792) (lf 141300197744825) (lf 141300197744825)) (node (lf 132506789404873) (lf 9003074085033454960744) (lf 132506789404873) (lf 132506789404873)) (lf 3408249)) (node (node (lf 319523) (lf 9298077834343338311710) (lf 319523) (lf 319523)) (node (lf 13758980235) (lf 8560172030501967134728) (lf 13758980235) (lf 13758980235)) (lf 7584210993) (lf 864774695835664408))) (node (node (node (lf 1597587) (lf 1008918473160097859) (lf 1597587) (lf 1597587)) (node (lf 11289920812058490978322) (lf 112155823816780) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 761939) (lf 8707745990788493377558) (lf 761939) (lf 761939)) (lf 3449251)) (node (node (lf 909820592747806859) (lf 109962706092076) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1548467) (lf 1130512368188047382) (lf 1548467) (lf 1548467)) (node (lf 1990891) (lf 9002902910864219226148) (lf 1990891) (lf 1990891)) (lf 3342661)) (node (node (lf 1253401) (lf 7084261376612771282968) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 1130533262130511942) (lf 46734412161093) (lf 46734412161093)) (lf 1941613) (lf 3408255)) (node (node (lf 99517413499013) (lf 900818892795478068) (lf 99517413499013) (lf 99517413499013)) (node (lf 1062962225558880396) (lf 6051207673089068548108) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16577880275) (lf 963857187447791646))) (node (node (node (lf 13221568645) (lf 1080981565829988419) (lf 13221568645) (lf 13221568645)) (node (lf 99517816152213) (lf 1130493675550572552) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810525) (lf 3221536800) (lf 1810525) (lf 1810525)) (lf 3211543)) (node (node (lf 9961593105863866925062) (lf 131953073193006) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8389107757) (lf 17181925408) (lf 8389107757) (lf 8389107757)) (node (lf 6778560549) (lf 1099005860212703280) (lf 6778560549) (lf 6778560549)) (lf 3359063)) (node (node (lf 10268893321) (lf 9297942723055982067736) (lf 10268893321) (lf 10268893321)) (node (lf 118210990497927) (lf 1130538762373087342) (lf 118210990497927) (lf 118210990497927)) (lf 132507057627309) (lf 11677491246)) (node (node (lf 1044936279962452104) (lf 1080976072030158924) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6510190665) (lf 140747018076174) (lf 6510190665) (lf 6510190665)) (lf 2023543) (lf 810742501865848876))) (node (node (node (lf 2617434119) (lf 117657945423896) (lf 2617434119) (lf 2617434119)) (node (lf 104465954128022) (lf 1130493675819008012) (lf 104465954128022) (lf 104465954128022)) (node (lf 794719) (lf 1062957271447273504) (lf 794719) (lf 794719)) (lf 3211559)) (node (node (lf 945853788350218387) (lf 123158187999296) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 516143) (lf 138004279394342) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 9002902928456405270596) (lf 7047274535) (lf 7047274535)) (lf 3162467)) (node (node (lf 18144022421519) (lf 7527046288075924013086) (lf 18144022421519) (lf 18144022421519)) (node (lf 57729259970569) (lf 1044909887320227848) (lf 57729259970569) (lf 57729259970569)) (lf 7449731119) (lf 688195)) (node (node (lf 90671650296583557193433100) (lf 7527172397661583638574) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132995510293) (lf 9076861011850404134926) (lf 51132995510293) (lf 51132995510293)) (lf 2072827) (lf 900827139937992756)))) (node (node (node (node (lf 1138821) (lf 109956397858851) (lf 1138821) (lf 1138821)) (node (lf 130853629149326) (lf 1135006070466002996) (lf 130853629149326) (lf 130853629149326)) (node (lf 9076798001593970114710) (lf 82466593570838) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224555201)) (node (node (lf 756688309476966532) (lf 12886278208) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716973658265) (lf 1130534357884059662) (lf 101716973658265) (lf 101716973658265)) (node (lf 843843) (lf 1044925280483065892) (lf 843843) (lf 843843)) (lf 3522875)) (node (node (lf 10671562903) (lf 16912449614) (lf 10671562903) (lf 10671562903)) (node (lf 140750441922748) (lf 1130537659237564472) (lf 140750441922748) (lf 140750441922748)) (node (lf 128108474212521) (lf 9003083094431732973676) (lf 128108474212521) (lf 128108474212521)) (lf 3539321)) (node (node (lf 1400995) (lf 963857187447930910) (lf 1400995) (lf 1400995)) (node (lf 7315497029) (lf 8560181037701221892104) (lf 7315497029) (lf 7315497029)) (lf 7584161841) (lf 963853888912908312))) (node (node (node (lf 1409359877) (lf 1135019269370642508) (lf 1409359877) (lf 1409359877)) (node (lf 1466515) (lf 1080976068271833164) (lf 1466515) (lf 1466515)) (node (lf 680011) (lf 1153049058022850582) (lf 680011) (lf 680011)) (lf 3227913)) (node (node (lf 13758472331) (lf 117659287601196) (lf 13758472331) (lf 13758472331)) (node (lf 1564843) (lf 16844636192) (lf 1564843) (lf 1564843)) (node (lf 1990819) (lf 9076861023945032040484) (lf 1990819) (lf 1990819)) (lf 3293511)) (node (node (lf 18143619768329) (lf 810740302104395800) (lf 18143619768329) (lf 18143619768329)) (node (lf 125907840344261) (lf 140754334302278) (lf 125907840344261) (lf 125907840344261)) (lf 68727060930605) (lf 3539327)) (node (node (lf 8412526040113556504708) (lf 900825489865244736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989319) (lf 7305649320498383061004) (lf 6375989319) (lf 6375989319)) (lf 64329148440629) (lf 1134993975838007326))) (node (node (node (lf 11074183301) (lf 1135039058432458864) (lf 11074183301) (lf 11074183301)) (node (lf 134702591025301) (lf 882780298318929928) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241820749) (lf 17180180512) (lf 6241820749) (lf 6241820749)) (lf 3359007)) (node (node (lf 96217938911367) (lf 112162266251316) (lf 96217938911367) (lf 96217938911367)) (node (lf 16980123837) (lf 1130511269615927332) (lf 16980123837) (lf 16980123837)) (node (lf 15638241477) (lf 140753326932016) (lf 15638241477) (lf 15638241477)) (lf 3359067)) (node (node (lf 12416393365) (lf 7527136356769936703512) (lf 12416393365) (lf 12416393365)) (node (lf 1035937878814244998) (lf 140754334695542) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 9298240007368016167116) (lf 12886237248)) (node (node (lf 11745468587) (lf 783720898397323308) (lf 11745468587) (lf 11745468587)) (node (lf 1513271052682756168) (lf 7231862345302922264590) (lf 1513271052682756168) (lf 1513271052682756168)) (lf 16577880279) (lf 918841537910636588))) (node (node (node (lf 10134560903) (lf 11275583518) (lf 10134560903) (lf 10134560903)) (node (lf 135252682408086) (lf 1130511268005314572) (lf 135252682408086) (lf 135252682408086)) (node (lf 6376054815) (lf 1071965570347876384) (lf 6376054815) (lf 6376054815)) (lf 3326247)) (node (node (lf 99516071190675) (lf 13422411848) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953575583) (lf 138005219033126) (lf 12953575583) (lf 12953575583)) (node (lf 7986798663) (lf 9076861041537218084932) (lf 7986798663) (lf 7986798663)) (lf 3211625)) (node (node (lf 86441664369572064459407374) (lf 7527055295275178770462) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128106595147973) (lf 7305649318299359805448) (lf 128106595147973) (lf 128106595147973)) (lf 131957436268774) (lf 14362001475)) (node (node (lf 95119232770189) (lf 9298059828740921819182) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308438262509879316) (lf 1153003977911222292) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1711436585663037532) (lf 98961684193332)))) (node (node (node (node (lf 1138823) (lf 109964249694280) (lf 1138823) (lf 1138823)) (node (lf 35737416622125) (lf 963875879145603136) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101141145) (lf 140747554947094) (lf 15101141145) (lf 15101141145)) (lf 141304157438144)) (node (node (lf 900812294652502150) (lf 1376340) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 499763) (lf 1130511268542185492) (lf 499763) (lf 499763)) (node (lf 1925349) (lf 1098968476816900132) (lf 1925349) (lf 1925349)) (lf 3440961)) (node (node (lf 10671546515) (lf 16912449620) (lf 10671546515) (lf 10671546515)) (node (lf 581699) (lf 1130512371275055172) (lf 581699) (lf 581699)) (node (lf 1049465172316979368) (lf 1153056760509939822) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391869)) (node (node (lf 10773348927599370608674) (lf 900814494748966956) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 100344827939107644646129676) (lf 8707908112678497615880) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 141303419347177) (lf 1135014318682636312))) (node (node (node (lf 2483134469) (lf 138546787237955) (lf 2483134469) (lf 2483134469)) (node (lf 64324987412517) (lf 1135024762163740750) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810635) (lf 1153055655092715542) (lf 1810635) (lf 1810635)) (lf 3195149)) (node (node (lf 918828891447050372) (lf 98967723868206) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056363) (lf 108856349032475) (lf 2056363) (lf 2056363)) (node (lf 7852597349) (lf 1099008059235991590) (lf 7852597349) (lf 7852597349)) (lf 3178833)) (node (node (lf 31337759285257) (lf 1008898685709058072) (lf 31337759285257) (lf 31337759285257)) (node (lf 1026930679425286276) (lf 1130538761970434152) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 110016382146554406048989228) (lf 13087473688)) (node (node (lf 1324114368157466630) (lf 918844286421270600) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 61028197556239) (lf 9076861010750892507148) (lf 61028197556239) (lf 61028197556239)) (lf 68727329169461) (lf 109964250382408))) (node (node (node (lf 1105927) (lf 94568200896536) (lf 1105927) (lf 1105927)) (node (lf 9002857885867424759972) (lf 1130531058946473992) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16980386013) (lf 135247849455648) (lf 16980386013) (lf 16980386013)) (lf 3522847)) (node (node (lf 95668115988618) (lf 123157382692916) (lf 95668115988618) (lf 95668115988618)) (node (lf 1548461) (lf 1130534359360454692) (lf 1548461) (lf 1548461)) (node (lf 15906676901) (lf 7305793459875714990136) (lf 15906676901) (lf 15906676901)) (lf 3539291)) (node (node (lf 12684796045) (lf 83568521494552) (lf 12684796045) (lf 12684796045)) (node (lf 4899528773) (lf 666607514862911496) (lf 4899528773) (lf 4899528773)) (lf 9298226494919463764140) (lf 13422362691)) (node (node (lf 15772016811) (lf 7527172396562072010796) (lf 15772016811) (lf 15772016811)) (node (lf 5839167571) (lf 9002749776382260445198) (lf 5839167571) (lf 5839167571)) (lf 7986913337) (lf 1135001675037114412))) (node (node (node (lf 13355901063) (lf 105563719991326) (lf 13355901063) (lf 13355901063)) (node (lf 4362543157) (lf 1130534357749841932) (lf 4362543157) (lf 4362543157)) (node (lf 15101321431) (lf 140753058463776) (lf 15101321431) (lf 15101321431)) (lf 3457327)) (node (node (lf 12147925125) (lf 131954818023496) (lf 12147925125) (lf 12147925125)) (node (lf 1581121) (lf 138001997414448) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 8707908146763358076998) (lf 16577798375) (lf 16577798375)) (lf 3244397)) (node (node (lf 122058542669966) (lf 7084360459103108497438) (lf 122058542669966) (lf 122058542669966)) (node (lf 128106595147913) (lf 882780298319101960) (lf 128106595147913) (lf 128106595147913)) (lf 131957436235950) (lf 15033983072)) (node (node (lf 1062952877763674276) (lf 95663149400110) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65426780905495) (lf 7231862348601457147924) (lf 65426780905495) (lf 65426780905495)) (lf 14020088509751603462204) (lf 1008905279020490804)))) (node (node (node (node (lf 1204363) (lf 1135017070347386952) (lf 1204363) (lf 1204363)) (node (lf 1369155862660497452) (lf 918844280381472840) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14362935448) (lf 1153011674626949142) (lf 14362935448) (lf 14362935448)) (lf 3195139)) (node (node (lf 9597722763) (lf 16912810108) (lf 9597722763) (lf 9597722763)) (node (lf 516123) (lf 1130534358286712852) (lf 516123) (lf 516123)) (node (lf 1925351) (lf 7305793448880598712356) (lf 1925351) (lf 1925351)) (lf 3178821)) (node (node (lf 118208171532423) (lf 131956428636256) (lf 118208171532423) (lf 118208171532423)) (node (lf 1630403) (lf 1130537660042870852) (lf 1630403) (lf 1630403)) (lf 16040960235) (lf 3506557)) (node (node (lf 95119098552453) (lf 918829992770109486) (lf 95119098552453) (lf 95119098552453)) (node (lf 130305886822541) (lf 9076861008551869251592) (lf 130305886822541) (lf 130305886822541)) (lf 7986913395) (lf 878307491057238046))) (node (node (node (lf 4630814725) (lf 123151745450051) (lf 4630814725) (lf 4630814725)) (node (lf 64324987297813) (lf 1130480481410842632) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056415) (lf 1044925280483049504) (lf 2056415) (lf 2056415)) (lf 3211535)) (node (node (lf 43432789794823) (lf 11677581358) (lf 43432789794823) (lf 43432789794823)) (node (lf 4362575917) (lf 138004682096672) (lf 4362575917) (lf 4362575917)) (node (lf 7315693637) (lf 1098979471933243440) (lf 7315693637) (lf 7315693637)) (lf 3391829)) (node (node (lf 10330428900450345582600) (lf 7084333434206809341976) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 47834057990151) (lf 1108015258624950299) (lf 47834057990151) (lf 47834057990151)) (lf 139104396091621) (lf 1376419)) (node (node (lf 128105521160329) (lf 1080973873006903368) (lf 128105521160329) (lf 128105521160329)) (node (lf 7583948877) (lf 78068547059726) (lf 7583948877) (lf 7583948877)) (lf 1135041812513980596) (lf 11274977347))) (node (node (node (lf 4764803079) (lf 109961363914776) (lf 4764803079) (lf 4764803079)) (node (lf 9002857885867424645268) (lf 1130538755527983112) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2072797) (lf 1098979471933243424) (lf 2072797) (lf 2072797)) (lf 3227941)) (node (node (lf 10134659219) (lf 112163071557696) (lf 10134659219) (lf 10134659219)) (node (lf 4362592303) (lf 16844718118) (lf 4362592303) (lf 4362592303)) (node (lf 9003074085041038983332) (lf 9076861034940148318264) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440993)) (node (node (lf 14765490324) (lf 92369580572702) (lf 14765490324) (lf 14765490324)) (node (lf 4899528713) (lf 1153003977105915912) (lf 4899528713) (lf 4899528713)) (lf 7584211023) (lf 13691805772)) (node (node (lf 26941055082509) (lf 8855355984270085161004) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 140747018207246) (lf 14430134419) (lf 14430134419)) (lf 206716105818168) (lf 95663149309998))) (node (node (node (lf 9740205143286557491204) (lf 10603888670) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12953526453) (lf 137998239006734) (lf 12953526453) (lf 12953526453)) (node (lf 1585320401457348640) (lf 1108016358136594464) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3244337)) (node (node (lf 47830836387863) (lf 117661435084876) (lf 47830836387863) (lf 47830836387863)) (node (lf 11806208975238779568160) (lf 138005084799024) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781959) (lf 9003083073541012045894) (lf 16577781959) (lf 16577781959)) (lf 3342703)) (node (node (lf 53330676293663) (lf 8855301933377975222302) (lf 53330676293663) (lf 53330676293663)) (node (lf 15638012041) (lf 7305739390291907379208) (lf 15638012041) (lf 15638012041)) (lf 7584211053) (lf 16912769148)) (node (node (lf 1433647) (lf 1135002771931168814) (lf 1433647) (lf 1433647)) (node (lf 14430134471) (lf 1098959680723795988) (lf 14430134471) (lf 14430134471)) (lf 9335178535360133824700) (lf 1135014320561684532))))))
set_option maxRecDepth 524288 in
private def p26590 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39bc3574e91873e0cd21cec39d07321112744c4cf1d1116962d282b89c77164471d4e8f8e261ba42494e8d89f20dbc745c4cf0a2d39fe12785c28107061c02e8e7e8103020400080829d130dbc2894e87862a00cc1964e858b2213d42b94e7b863a39ea732ce650a9d3a0e0eb82b89c0338043504e81830e39fe27881b69cfb16842e94e7b80a20de419b4e0b830e04c470580809cf308040da4e77830e13cc0db4e7582a2025a6a1c00d003a350a739cda10d5539c612780f89cdf1b643364e6d887a0e8a735c187036d100620084449cd337843764e67840606d2732c4a70b79398e26c8ddc9cc30c746a144ef89de0fdc1a14e5f8db218c272ec1471cb701bc04a426f89fe01c41a8426d84da0ab41374e59808238ba081c06102ce040a72bc4cd0a2d395603884fd08060d42726c1871c99394e33486418e061902728c40706a1393e00681249c9b139c03381b686970c7c1a54e4b8cd6192637e86489c9306fc1bf809684bf01d41a7425b84be0a9c12d45c5880a0d2a2e0c5c5093217022acc01f015e35222aac559092e1552723c4570c161212722c71d0ceb1c0433a4e438b6616d450d4e4182ba037c6a44e3f89ba06ba71ec0e7005138ee28f85709c730a94131c47902ed09861318261057138de17882669c53037c09246f58d221bd2338ce290ce138d606f80f89c67027c06a4e31813e0342717c09f016d38b606f809f005138ae2f386169c531c64393468f8e5e0a8c34e868e9c4f0c7426c83389c4b12542b84e23863a137419c4e21813e034a70fc18f03a200a26fec05f1bf9387627a856e9c370bb41844e19803612c270bc4f31c2b0c5c1a04e1389fa15ba708c31700d60d0a707c229057138360c3812f00f6382e0db8e098aee18aa072c0e508020f822fcc35f0bf1381e0ff80d89c0b381446d85b111a538162d985b5122d380e03e865d8cba3806389862c8cff1c0c33f4dff8a0a06d46fdc5770dd919ee388867a8bf317e46fd807c8d6f378435b4dfd862e0d0403e86a91bf71c4431547238e461c9435e4df98032007c0694df795fe17545804df586d20d7452a4df3839e082a6f8c3b311dd37be1e288949bdb2c3c11c8aa09bd716c45504de987d6379e38d86c18e161b026eec31d06f6011c19b45a7896217a42d384448bf3061c33281b6848b134c2c985f90a9e09141cf8ddd0aa1379627a8514926f24dc1e289348e2f0b7c17e46258e2e189436e847e8e131c6c2ef86278c4e1c226f1c3150655378638886a8833306140cc4d3790aa09ec44742458b26134c2fc85510a9e17e42c986130906120430a82cb09a637841d2844301b2360469b8d77039e09126f0c4d30736168c2de42458b7e091415c4ddf862a12e41b1832a9bbb185416580d91b0234dc6bb81cf0b7e09340fa46898cca1c443444d4785e6351a6eacdd508fd376e0aa82e5018205b26e4c2df1b9137662e686029baf0b1c29a85f49bab0c042fec6e10dc61a62189c45b0bf90c460c6804509b609340dc81ac81330c4c1528310812f026400680968c430144199461f8016188430f45258a4a0e221a9c07706a5374e3038dd19a521b6a325c70b0c950d4e18f840d09fe0d4a6e7c4bb0331373611882b89b9708a41344dc985820c026e3c05101f1371618e818d00a600a26e1c36f1b751be638886f89b832a3c2224dbf89ba014c19a46a58db21a926dec7130cb936ee27c8db49b73038415c4663809e094c07c46238c46198a052c0a501a536de18f834c9b6b0c7c1a74dad89fa0832327cdad0c9d36ce2ad82109b63147c2b74daf88b20c126d6c7250db536ae27f8da9863e0d4a6d3c2cd061d18e638186389b4b0b3c18746f78e061bda343c5a10b7918a631486869b47179c2fe4da18e261a82363c7250d8d367e38c86709b3b34cc36e4d9b8d8e1c9438a46cd8dc61b326ccc6270d95365e22e8d95859a05826c9c6a50db2198268ec45d1a39363622f8d8c9b231a8438986ee9b1f086c45d4d8d85b605826c5c5b3058a17ca6c4c2cd0611361e28f85509b0b34a43024d8384e60c222d1c5e90b46111228dc1cf0419146628c84950a35360625084a70add35fe24a84970add35f62388d389af734a438a4d7988e2157c3014d7785960c226bac291061135ce1468d249ae309c410ac2b3042935be05981609adb063c0c882b89a3f347c17f4d6b839e07ea68fcd1f0c0d348e2af8d229aa7354c47b4d698bce0b642a685fe9acf353c17f4d659a9e0bf26b1c19d05a207d24eec2c1057e27726b0c0cf02ed1a0e38c86829abf0c8419184449abb0f5c1f74d5b87ae0ff26acc52f03d5355e1148d55839e0b4415c4d53843a229a6a8c2770b660bf42f88d4f9a661a524a5c27b04ee252a6a6c2d301ea057a6a5c8ef018221e26a4c16102ba0b4c07c4d47821e05d26a2c4cd0a25350e26c83368aef1c4433245759a3e0c0a06cc575093e15da06bc0d7002e0362373c72f05fa1a6e314869a8c3b187437384929a83181c69fc2090e5619de38086769a7b158469dc4750c0d34e62af86069a6f0bb430a4d3581be00a2699c7190e2d34c603680d29a5f1a4c696c7250c9d34ae39686558dc61952694c7250e45349e1458d2585920c22691c2e308e2181c690c3011a3f1c8c39286929a3b02d4182c2d702c10c0e18282950605346e0aa846905c205aa68cc3850745) (q (ReplayFast.packedGroup 6 0x306c61e81671da221e231bc4b30669123611580e680173ba40058f011e0e3bc42468167194205440a681270c6e096c31d83b3193e2fe464c8ca7047a0fa4469463b90fa05c40b982a50c7310cc0af463780c218dc1d98bf9191a036c64981010402392c0d84637921221f40b882ad054a0bbc05582550306173464e46358b2a144a246cc3b06ae30f2005c00b091a3afc5e8814d02a2398c5dc8bcd17ae096c11e86350e4a234231acbcd177a133c27a85131796165417d809911951236038870b17f502ae27b8e7c8017053400580411dfe398c7748f0102a2096c64d8c1d187e059c76880aa8307234413b88e0815725e41ae8ef48017049c7748657029a060c0058ba3179e0e44476803588ba0572005cee90cae053409381831e02002c6f88bae80173ba432b814d024e060c7808035062a18dc030809b00720e4447783b317f2036c05586350c72002c351848d1bc500d631b8061175a2fdc61d8c9f0136036c01a8167062e0ecc062863f101e187a31bcba71836306404d803907220ecc03280ab0c6a18e46f086a31de5060e0c18e931dfa3bc20c1cf011e0e018431d835707662eb45fb8c3b013600d40b380c50c7e190c31b865901560f1c0c1463b80c2327c5d78c3d00720e4404d8167015618d431d863d0cb203141e081829e0f306c1ab8c189e0b1aec3514657808e05340ae845d066510c632b84309a4708746914f0388f205ca780c0711b6d3bfe2678e9e9dfb01c43854bfb97a605447318bcd0bb62f5a4bccca519562fec1d9823d12f13bee1c380a69df32b442224c1d983a0d7460d4d7185e235c277bc2b304e13bd62ed8ca69de7378c2438e149de32f441ab8bce9ddf36447714dfb9bf63b8a650cca1194a0d8c64f4eed9dc612e401e86ef1dd736847654ee9828e107a773c4e51c293b1e0318ec69dcb139c0da4ee38972141264dcc9b06ba326275fcbd306ba2f42749cbd306c62f3a738c4e50b1e38541e8c6b707a139be0378d809cab385c729ce6f1ced388e1d98201013613cc38c4e0d8722377a650c35d06ae3282389c7131c2d376626a8334987f30fc1ae8c3c9b9f165428c4d81828e02426b7cedf09e608043894d619b020f9a6acc61101312f5622c815c8e4b0ecc1d88bd48e33031c72981b48e271ac433781b48e23324c2c78ca48e1713e41a840bb8176187a2fcc4f10bf11c0e02d8e0c87cb139c1f24701896a3afa37ec0531c45091628f82448dd70b1c6ac46e3829e39c2370c05d1cf11b6618f8e54836f019c0db46d780d63a4a277c31709dd1b560c28dce8da711b46ec416d82aa05b2368c45d1add065e0c28196833706140cd416f82aa05ba0b5c15502d505a60aa81688363061c0d84343862e0d0a0dac187036906ce0c381b28d3b0bd46b04345862e0d1232bc69d0cad1a0637186808d871b8c37046918dc61b0a326c6e30c9918ce34886328d5f1b6435746b58e021ad2264c70b09911a1638586848c371c6430d42a38e320a8a346c7250d19196637e86588d771c0c35d42278e26089a31bc7130c6d002e388800a89931bac26444318dae10c2367c6d308611a3636784308d031b54218461b8da210c2151c68d0545089e34082268017186c0054ee1894e154276fc4f300d60ecc70a4edd89fa0d2a757c0651d5d39260a88e489cef01ac73b425f863e097a71fc18d1c7d039619180e49c2f01ac70b452586421492189c5e70625376e2398dda8c430c743104d7785da35da0ecc18f03b10e2619083889a3705fc68d41af831a06ba0d6c18d035906ae0c681aa86670c741994339863a0ce22fdc5e70bf50d4618f835087c30c8c1f041a9831a06a22ffc5e70bfd0cd618e833486630c74198440d89fe10326dfc31d1b7d35a622d8d689db70acc15782689db3041c01441fd80de0c7c1ba81fc869b15ec2b741fd880e0d320fcc1f9055207f276bc3751dab01c4748c4fd1b6909be1ba831f080a09ba6ffc51f0a9d355e26a8e908d970bc46ab46a9846603e2337c6910cdd1a8622e838707510f9e27d85d287cb061c10185851bfd0d066fd8504865b011c1bd8e5c865700f418b86ef0dda1c4c38886a10d520cac196834306820f9c1f2846b070610c436583fc9da7003c06a4ed185e605c2734ce690a09156622e85588b8b13fc2e24ecf8dba1afe38c86be9d9b0fa4765c3150659399e0c38e669d9310c4365c6cb0e161b4a763c4e71cf13b1603a8da89d8712e427185850a093aae0178eaa8c631b64318807c8deb18cc37a85049d831bd43194ebf8b16141275ece0900f539461aa8db48df701dc728440d863e01dc20683508dd314742b4849389261bec38986e89d7713e41a7c31f00e20d3a19bc01d001a0cda31ec7110c793ae6332821e9d6f053402180949d6b15a437fc66f0d221bfa73dc4cf1cf51a2e392868b05453a2627c8e889d67061c10080811c1206c273cc1871cf13ac6265851f0b22154a757c4eb07723852756c2ef02e13aae03f8e091ced3aa60a68ea780860242752c31f09f20ddc1a74ea382820252750c47b05de05da74fc31d066d3a7671b867b85e20acc10546658cf6199274dc2a904153a6617d88dd05d6099c15383089d170df474546458e2219120dbc48d090e06da748c31d009a3a4229bc51d0a6d3a5e06d81049ca313e418f83731ca13a560ff80d49d270c5c2778e771cdf) (ReplayFast.packedGroup 6 0x1a262718583076239a2321c4c71bc606641c581db1c5d00160028cfd0c7634440028cfd199a2fe465c455d80fa00b45db42f980a23982002c057173e001402d8688800b34446668057173e0014606802f12660be403d448b898a3832002c00500ea015c5cf855d091600cc6e18cee8abb015c5cf83650ab9122e6668d1100ae2e7c03e82f98c5615dc65c809b89da399a002cccd1a22015c5cf8be7000a15dc04d8cb8800b001466f82f900ae2e7c02c862b00fa122c03d455d9cf633ba245c63b19fa015c5cf86fb0c850be602b8b9f005600c40178caf181a07b60dd84d1018f092c0d6400580ae2e7c002809d806600bc6778e7b1819026e27686e0801308ec7664005999a344459f820500ae2e7c04d80591dba18b4315862f0cfe3ba431e8005018e0024003809d03da15dc2ae8e79197107b66de821f04420afc17c84750c0a1c9c6cf82a303da08d40cd848b044d3ba61da8d108137015c5cf8ccd1a22081402c802d01363b74315863d076a031a76ec057173e01f403d8131026e30c460686fb1cf633f41ad8cee9daf01dc6dd4ed3898e378a766c4c503353afe2758e99805a0ec46fe4e75845209aa72ac13918f5392e26783790a2d388e70481b4994f04cc63d4c3f89f20dcc28b493380ae2e7c09586898df630c2334cecd1a25190e0308c308c77015c1af8b9e84b7015c5cf8061825e31ea02bc0570082018466f815104b633f403883750121096e12d84f31971096e0308cdf04b63924684425b999a329c12d806d19722f9c76385770dda09f212dc0570082018466f81510122329c02b8ccd06aa09f43768cb90aee01ac40781b517ce07fc719405780c2337c6668bb700ae06e40df8caf1a1232e40ef80370daa196c12d83750e3233f212dc05700c2337c65c8ccd04b630c403381bf1a12139c0dc8caf176e00dc0ef86d50cb615dc73c8be700da06d40ff81511da6024213ec58f06ba141202bcbb700c2337c0a88ccd00ae09f404a835506ea0dec1bf8cfd0c8633ba13ecbb7199a011c0228cef195e07e40ef827c80af333402b807100da33f465c8e2317cd096e5db8ccd04b60cb4677863b06aa0dd41bf8cfd0c873424272858f17a518ee5db825b00c239d466f427d87220e9c4cc425b80c2337c66681b9037e32bc6848cb90976077c2738e0d0cbe36f433f86ef0b1e141410f835506ba080c67e8d11080e3b72030cccd1caa0dfc31d8bb700c206f413e8caf03f230c40ef86fb1cde229c67e804706ae33ba030c63b04b6018231dce5506fe01047378c3104fb09cc07d826c80c32edc0308e5506fe33bc1d38391136e0d5c67e80710df63bf475b8c3108263034096893284b7190c72a40619caa0dfc12d8be7187e33347258cb900c6080473c863b0cd219b404d86410d5e2edc0308041084202441fa8071068a33f212dce5506fe392c666806d04b6010404980911d5231ec0de8cb9024e051c60682fb195e30c411c8d6f0d1209f212dc06d1caa0dfc12d8e99008a06f40494e99999a2edc65781f903be229c1e088b084b739541bf8ea9181a36ec67e827311de0d5c6778e631876344c0de823d04b62342030c14718f601846184e699cd23852749cde31b22141272acd090bb6344c7318cef199a392c2c783631dc62f4c3768bb71caa0dd467e8cb90e162f9c738c06d013e2fda72accb9199a176c6898e6319de392c1b1858f17a62edc0208ee30dda15dc3858d6f17ce30c46c0c06d1b01392e7258d0909c613946888ed719f9392e1bf8cb909e613b467e8ed51a21383601b81df033137ee31a8d149be30dfc02281bd1cb935be0338e6a994f12e425b8cef1cc6344a652c6c10d9d328626d81ac993b08a4178826a993712546da410b8216039a64cc4d1035532561768d26992736f43778504987f0ecc61f46a7876639c2311c6a70c46066a647c3bd10c518d627a8634991b13740d64c8b842e215a644c4dd035530fe75d8cfc987b01c47524c3b808e0df40494c1d8bb6344a60dc0f518330b4c22e815e97f700fc25d85050dde36846de8de303320e2c0ed8e588d5300fc354819a8e17139c38543ab86aa0db467785831dc50e9e1d3843707552fe6279806b04060ec43894bf789e601ac2bb8e95036918de272835d1c2a1ab46f086bb0dda18da5e9ceef0cb1040606d812d0201148e143830883b30ae40f8852303b12f46175830a979f11fc30d86dc83af037c6e340cb84520952064c1d709610016065800501912f3635b8e14979739cc7574bad840a15a20ecc0a103b101860308bac97931bb45dec5771cd52ee6177830e975f13d426585910a292eb60b380ca974f11f420e4ba3871e377a4bcce170d6e0f32388c4fd1b51002e005837f00160d543888bd3191e325440783751949203e0318d6e8e4b15dc726471180160d541ba871117922f2c5e884e70b1e0dec5e78ee30dda1c662bb8e768e23002c1ba83550e223224646858f076601942728e151bc21bb4771837b19151c461aa84e70e320ecc3888c931d8e0dec2bb8c9f0dda3b8a38cc06309ce0d547358e550aee1c44376837b1dc6327a385cec70b1e37ea32cc0391c19195e2618eca8c6f0f3c282838b0c6d0cd602384cf0669190e2678ddc8017002c20f463b84021c62005c63b1dd2002c0a88bcd177a3a645e5463b9e02002c7748df10c7518fe166815e8c77))) (q (q (ReplayFast.packedGroup 6 0x33ba128c2510006056403a8e3284a302ec02b8b9f000a000c65c805d000e32bc018807d0c5615dc0ac806103fe3b941b98d0882b333f465c80bb00ae2e7c0038caf00620174081807c8177000c002835500c218ec67e406180ea3a42003c00500ae2e7c030800706aa3a441af8cfc800f01840028cb9000e33f427e8e911b5202ec6068ee91a260dcc68484b706da101c6778c3102b21c9434f415980ae2e7c0198005168219646f18bb7071614940ac832a817701840038cfd000a13f46d48e91017633bc1288d091a2a1654268851484a3015c5cf802f1972017427384b9080e10542088c31025601fc49b86f4817701840038cfd000a0db47484007800a02ec68484d1000d03161f486568177015c5cf8cb900ba02ec0628251181a013c774824b1a2606b425b84dd19de00cc03f862d1b423b2c0a785b5125d094606280bb000a32e42798057173e0174017807f0c5a18ac72f85770de606d40ff825b049a344c25b825084b7015c5cf802f1b4219a40d68053009633bc32c8bb6818b02ec65c8057173e017466f80c5090d094628281018af60362062cee9183902ee02b8b9f0176395466f40bb80ae2e7c05d824b194e303205dc25b186202ec6e18c0c817701840c68003009e037c12881ad0352126c0148e1f013e07ea030c057173e000c0398c3100c2000c039807519fa015c5cf80bb1a120d840628cb900ba040412584879d563032081c7190c55040602b8b9f000601d467e80bb1a120d840068cb900ba06b425984dd09b633bc1c08d130066269c03f862d0b6a3baa062ccb909e630c402b8b9f00ba382c66f40bb89a20014003cd111bc9000e06280bb029e001c02b8b9f17ce01640018cef006601f4315857719721b84062800700ae2e7c5f38059000633bc019807d0c5a36f46d080bb1972121c2738de31a120e2c0f68caf0332076c6668e0d176e0124354801f016d031602b8b9f19be31ec09c800717ce016465c8eb31999030e25385c2800f001402b8b9f000633bc1b38d0909ea0d6c67e835506960fd437d8c3119722f9c02c80c50c5618f43228c7b025e059c08180070186080466640c5800633bc02b8b9f06b633f41b38d090df630c40198be700b218ba001c0bb1972015c5cf8be700b239ec6848003195e00c432e84e700b22ef43154003997202ec0288e7b1a12139c02b8b9f17ce016426e86fd1d9a3a7c1c58cfd06aa3b7c1d986ad0d6237f44bc86410c66000c062808102fa31ea05dccb900ae2e7c5f38059181a00bc2628cdf026e01ec05d8c31020213cc2738cfd0df63422080cbe700ae2e7c02c8cb9181a00bc2628cdf026e37ea06dc04b035502ee31586450aee18b40c38d6f01b6123c0d880bb020137ee03d862b0aee1b8673c8ccc898b30342628d090dc23332499ce731c2d1b8665c8057173e00bc5f380591d8e19b472f865d86d201f2262c057173e00bc65c8be700b213144998cfd09e6333473c866d1cbe0d7c03e44c580ae2e7c0178be700b201ec65c8057173e1974657802f17ce01643158577199a39e426284f31a2633f4266800506e637ea32ecccd0376134400284f500ae2e7c0178cb917ce016432e893319fa13cc37085171ddf19b4318c3550c6119765f38cb900ae2e7c0dd84d1005e016403d862b0aee39e42798c3f19f91316262823f00f619740cd41ed809e07b2354c4c70d5119a625984dd09b619a46774251809e094416b81a89dd3013c26d825303593b7602683329d9b0db474f440b881636a274cc4bb1c19149605185249a23165468a440389ca0d8401884bb167d0eae019807e81c3129c24b85c2800b34440028d0901c22edc20183ab195e3334730c4bb09c616146498e0c875734440028d091cc20eaa2aec0df049603e21d5c55d1cbe1bcc20180e1176e34440028d0909c6015c5cf8ee30a0a33bc25980531d320eac67e455d80ae2e7c6e2840300ae2e7c070855c9ccf00b403e43ab87563a7a59fc6f500f91be626e80531d3d18be030807a8807015c5cf800506d23422195c40307fe1112070c0051a12015c5cf8369000a34241958caf097634442718e6901c2397c3798e6681c30384244c05700fa2e7a195c0e100ae2e7c1958be700b201f41958be71a22001468484e30c56397c37c86f3199a16142828489076a2eb2195c62f181a03841958cfd000a342402b8b9f013e370c734807f0c5615dc59f4e6980ae2e7c6e2c05d1971370e02b8ca7173d18be02b8b9f00960cac67e831f031a18bc5f38075013e00a406f8c3100b6038403e862b0aee00146848b3f80ea03540ff8ecc8c5f012c0708ccd00ae2e7c02c8d11000a34242718585040a01f43178e5f0cfe1bcc10f8ee30a0a076c67784b71c7e094c68940e1800a342468885831cd20cac67e8d11076a2f9c04f807501aa07fc59f8057173e00bc606803319de00c4657832b19fa137468883b517ce027c03a8dc501c2035471082f5000a34242c1802b09c62d0428284b71a26094c2e081af05b207bc15c4b3f8002001468486ed0aee3b32195c057173e017c68880051a12138c59f8dc3005601340248cef181a12e476e85050de6397c195812b00fd3b760028d091cc23442766cee5197139a62cc890c9ccf1414730c5851999370e02b8b9f00be34440028d0909c6160c1d886891c2a12cc25c86ad19de1aec1e7838b0671) (ReplayFast.packedGroup 6 0x3dee178820a9ef305dc2f04f7785821aa27bac04b03e606ba7b9c2f302e93b9602e8ee49ee3014419c4ebb86fa3aea732c4d31cc93dbe11985c09edb01ac34449ab87d208fc4d54341868206d27b5c091012605440e14d4b9a9622ea389c06b0e253da601f84c70331386600e8e189bfb0ec46fe471389e61c4a71dc1ff1c753d9e02e83e49ecb147c2c985709ebf012c7af4f4b89963d2a7b1c3b502ce21f27b0c141011d3d7e26b81f303553a2e27b8e8a8e0713c43814f5d837630fa7adc4c7007e380e70181989eb30fdc4194f5789da160c5e9c36317a53d5620b841306953d4e23a816c9ea33c146f14f4f896a14127a6cd2f05fd1a9e1ae86a68cfb3a6433e821e9d7f08044c94eb986be3afa6c9c2031d72026a015c03f098e00ac6c98de299273a6425d8c929e97165c28a4e858a3e3a127a4c23b13293d1e2c383b1079d15560fa85549d7b017475e809a9e8b3d147a388a5043223a27a3c217043622ca7a2c8a1118e087445c4dfd89d637f2201c05f08053d0e03583e49e83127c2ab407b80b604ac03d4f3f9bc63cf6700807c8cfb36f433e4f3b88d22e7a74bc05b02563a5a332c20309da017410f8665036937061018dc09e73382403e4f3785c20bfa36acc930da93cd60c7820a9e670aac0b04f319b1a0124787411f8232047c0144f2f83aa0842796c31d06420e8a2ddc5b90b7612c2795c2f308f604840ba4f29894212542e14e279b1a117c16d815f00920ce4713853f0bfd3c9e179810f02e13c9623d811102e53c8e23d811102e93c8617385671a813c7e179811d02e13c3626c82f91d3e34560598162973f05b4327c64f08fd178678685e1173d23ce16d85fa8bc3178443c88f31a2a2372339c45f0ce53c3e22f8f0e9e370afc10b8f1a9e3b136c0d74f1188be3c421c6c2890381084e217838d07d9083e10982af041d3bce1698ef29e3707340f54f198a860e8a67ec46f19f923ce2f088f311b93c5e1788edb9db60832479c8f110f20b8423a8f170cba173420988f28cbb181432e8c7a9e2f3c4c4664c7b84ee31ea78ac5cd1ab53c4e22c8d4c9e2303d478746578b9a0f5c1c1844f0cae1812787c2db02bd3c362f088dc9bb3115c6ec4f0b8ace34fc3044f09889a362a618c60d01320b3c22f8c309e0f0bb46ba45e18a461782780c2cf0c1e015a6c1c2ed1b053bf61678ef58c1e0c3a148c2911b11148e16685229b87370c38d4d3b85d234ea69ec2e51a793bce07a815a9d670bb46b94e7981822f6a6ecc60f1b4517862f088791cf2217c0be88f508b2229c6ec88f9058e3bcc7594dd98c1e3762779c7151a5211cc4774ef188a617d2775c5cd1d57177c32e86049cf321e473c8eab11ed3ace35488f09d57184422c8dd89cf323d40be885e9b6702e46d946798412195433c4e738ab60832734c2eb1b113956166830c9bf7136c26b85fe9baf073410c81ea8ce70b6c6d1429d88a6375a14dc2bf1bf61a5417e829d053607ac12086850ce537ee6cf86831bf5394614d82409c1b11dc2424dfb83d60a841204dd9890a371623b841e9b871b041f7453b8a8214ec2584da785c6337e2368cde9b2b173469cc2e30c09148e17585228bc3178443c4bc9850a0c222f0cbc90bc2237269ac3d70b9a0fbc39186049a2711bc6948cfd85d2337a60ec2d9183911ce23982e91a7133be0ce82548eab158430346c5887a0ea2314c4d51d3d17866778d15173e344c16b845902be23c42da8d1d11da113c3aa875919fa0af407481130826053447983d704ee0fbc36286bf0c521c1c1218193112209b40e385c70a021782692cd650be534560bf88f48c7711442ef863b0be5344e16b845902be03d44664d119a9e17d2684c45919fb36bc0af8049015a03b40144c1d88ae3072677cbc911ba2e7c1448890898b131434b470f8d361c3a60ec60b1839337e2e68604999b1c6c2f94cb981ea0962657c2cb0c892f265e48ca7850e0b2c175830898f716d42ef4c31829e057a5e4cbc910bd30762a28da2981b11446c54be7849e17025e4c17d11ea0b5c68e817b11ba2ede5db88f711da0efc4774bb78c220bac1874b9f90f205ec42f4b4188f2351a49bc2e90c0a1c96695816c8deb159c30346e18e4e1b366998d8a8d5311442d885f28d0335ec2f946698bbe197631387288caf1a0439645538d820faa061c4d30186154a322c2ed061d1906074863d88b218fa31dc6270e3518be366872c8a4b1c6c262c6270bc9129e1758da6891f01446ec448985d609fc6924487809e06a2195c0fb0b8e09aa0acc4591b2902ee22c8160813b01dc6db405785d60a1c186402b898e3832003c1411c51001643188590182214a001c0bb000e0014001802b00c2056467e4007800e015c04e8b9e84a701cc69a402b800e0de4015425189e606d2015ccef005633f402b8b9f00660d540acce6902b100ae1b9800780ae2e7c6e28d091972139c5e48d091972139c666800719fa163c684800509fa000c03a8e5100c23b8c1b68cee800f015c5cf8251005600cc017802d19de30345db8007195e1374129824b0655094e0038caf09ba342466f85db1a26094c195c6fd04b702d40d742519a12015c5cf836102b3122431585771cee32e2003c0570326071466680bb00ae2e7c0028003197201740038caf006201f43168dbd02b201841288bb71c1a3a642638d0906de)) (q (ReplayFast.packedGroup 6 0x3edc0be818110ed3ede429817f10b92e7e23482e1173d168612c85a11c8a3eda841d0831115421615f82c11169420e10b88888dcf0b8c3738cde9baf12b424d85c28ce3375c338875487fb0ff46c550818eaa35ec7784a399af617d2089c11304d9284e26d85be9423284451c8a12942316cc5084fd980da3f64048502180e604927e7c01f002240820cfc19f1f9d41fe05880f302b541f60a28174a0f7003c00680d2a0f301140475077803e006406850739e1e03b48398f26a0eb02e4793415d88ba03cc0ae42a182120a827d6c2d71f5940fe178903e942316c45084cb3840e32ca120c2bd048135462978d5082bb02cc0ae50739e623ec2838c2c10be9169e27f85a6870f10f41c3506f81d63572827c5471f2d400e174900319bd3eee007801f01f138967878f3101f10a8e05c904e846f0bc417484751c6e3eec13441e99b3e0a8c11b81e89b0f361c28f8e24a0db35fc6ff4bb9859a2ee2835c2d9057141a60d081f89fbb14347ee506783ea147c832c4d70a9d418e00f801901a928e62da8a38a0c30bc47e9451b85e2146a68fc2e31a3d417e15e905697930bac5e4505d831a070a6bac2ef1ae9416e117826aa0b30b2c1875041a0821a4a82bc2e31e39415634990539a52337a6d9cd2d1a5236ca828c5110b3908d60e182350391413e07d904d8b8e156c6b8504b85da2f22185c2eb050a0c2a824c4f90961411e1eb83ec9ff70bcc7fd504585de369274ec2f1050a3a7432a872d1eca34ec2e38edb8ab63b6a74ec28505d211d47a9816b017203ec74e4f1d84ee0bfa150c22f1c6d08d60228f1c83cf0a8411a81e6a08713440d650419a5a3d4a81fcd2d1a523b641598db2a07b35ec66f4db385d236ca646c053191940ee26685bea07301b406a503780220064047503583f607dc650c04b194140ce8028618a0630b547fc830ca05f0bb46d2502d85c635f2815ce2100ea01b41c04017802e003405b502988ea0ba40b54f5385d23d4a06dc2d301b5405e80b804504a9409e1aa8ed281b703d406d8ef2a04b0b2470d43fd884e0ff2811c1d5015e3bea810c0b702c533161d98cc4a03f156c80ec0b9041d406e0c7820ca03338dc039820e8e4b34ec17484750e49405e12a8e45035540560368e20a027135c2a84e838bd63a0a24fc49f0aa1047608e8117005108b62f4822c9ff33fe44794d1588ba0b4c68a50118c5e0fe20d1c2d301ee068a807c2bf0601194e329864b02753ea6169845d18361b442ac8fa91f2140362d580e91ab9402e6bd8fd481b7391406d82549db311d41748ed8a0131c543544ed99a5a34a476c4e4584aa136c12c45f78b8e103a0f5c2c703d639142fb4fd185e63f427c9c2291f253c2e2388f0aa00f0b1c354500588b6150c2ff50038e5a19547c0500185c60c027ffcd4f06013ff61c78ed284130b9c2b082089ff711ec09081789ae70bbc6b94ff9849e3c3a7fbc501038d368e30c8da29feb117c787824f0bfd3fce0898e369fe30b440d38fce9fdf128c254856e9f77171c07d8fba9fdb18342a286729fd710f405680a69fd3173449b4fe78386165c04c4fd385d23f4a7f2c22904cd3f8e0ba807302ed314e0478fe10086056a623cc47177e081c6294e339c6605c27f0c041011d3f7e2de82569fbb14242584fdb808202427ecc00f01a13f5e32a872d1ec93f561738cde848f091c15c4fd3839e082c28d80b90ab63d4c6958d3a9fa304741334d5585ea35527e7c0b103e93f3607d81749f97171c07d82709f930b042f94e2b9c562b1a7e3c5c70ab618227e2c19d03f1068e0d182549f8703ec0a943138a860c4a37ac4710de93f0630b8c589f7f05240ba4fbd9f361cba7ddcf651a5605aa76ccf65065605aa6d9cd3b1b663d4a362c4330d89111e2238d4c83a717ac0e982b8821b043476c4fad816a3eb27d8c0cf1f6118ee2d8863a9a2b03dc68a4fb982ee027c7d04fb78b7a09627dac0f101ee00a27d9c2e104f63d347c04f9d8a223e721c3c3871f413ec606680289f5f095c12c804f0355193632686988cf3376c17286789f5b11740b14fab88ba0b4c368815f0d3a15647d4c0f100513e960af8fa502c103266b680c905713e9e0258c989f4b012405b4fa382c2057c0248e2e845b08b415c4fa182ea05dc03980d49f3f013419c4f9d811a07227cdc69b05fd3e66237816c9f2f0b5c05a81fa9f2b0b5c05a8d6a9f270bcc15c4ef18a5a3bc27c8c2d302bd3db60e781f68ad715ac2b684b084b7012412d4f4f86ba3db2214c4e71e9d084e21482128d130d74344427d89ca09f2385c3630e15382e02e8e0a8ab3003c2ac4f0d89b23c323aac2e70ea93e262318d5a871b02141c6407b805e01ea49bc475126d32e61698cb8844f062c1134f6588ea3e22769c03f1da53b3627d8f6484a301ac12840c5807a0312205c4fd0815001e03780068db3014476645c5863e1712277c3750db101a603484ee9f1f0bbc1314d51858235427bac4d71ee93dc626c8f709913014c6444dd9859e3762479c45f11e50cd61be83349c7f014c71f4f8d85de3c8a7c5c1611e6202da6e4c4750e2a1c846968d290d3605b469d82051b913e2617486049e1b0cc422e8f0c9f0f119c23f4d0985ae34227c2c56d0a353e0e13d8302855f0abc15281f69f0311bc07f816a9eff086c38b4da58c1a36927bec6110909374623f8dd10c09) (ReplayFast.packedGroup 6 0x29cc7168a9aa22f2c9452b8b19006617e288acae715f217ac15b82b104162a2c2bc880f222713f45925111a21206ec0808a57221e0d9458c510f86aa1be22c0c5811b25443688084fd1666076c02e8bad15f1442e2f485d307ea394a884c1a5020207220d2c2b1056a3ee40d251038b9a2d3a0d2c14105620ad40d28268a0931734729ce531c213ee627b82689d5f17ac2f4831f20912d2e2f58443087e10e45908b17063e169a587c02d005e298a2bed10109ba0c742f58443087e10e40c685a709fa17645a3857d00051a1e2af89ec872b0e546f143ab86ce0eaa1a9c36106ce2c5a1a6cb2306b6298219fc2ab0562179c1848614820306e4080814084432c4c2ec8b4e813b101c04e4101820201141aa8e6e83fb0d741b18b168367136c2de41a58bd210242e94141856a0ac41334101837206f415882b502020504592826f04d1050608081bd0d0e15dc73b8ae6820306e415882b504ce06e43438b0f02021bbc6d081a509c2139c0a090fe834b1a1c2bb81b31cd606cc0dc8687161e37840d28ae506860fd4110910903f9088615b82ab087e0ac421c820d1d5e2a0c06b8fb902c107f60dc8b4a834b06e4570826f1621050618f80450bd617a40c6910109622b8c26d81a515da031454981411c6906ce0fe835303fa06e43438b0f0aee17ac110806b067e06cc101910316510cfe0ff81b2844306e488581fd0d0e2c3c08086f10cfe17ac15b82b1067e07fc10684fb221a0bec1a68220867f2b9488582ab05620c2488680651506035c17d8f2b11ca0cfc47041fd837207f48858b1100d61764596510d957201ac557510b960e01ac570510589fa15e2587c57715be2bcc2ec8b0104de39dc57b4687837206f42f38b0f15f22bcc2ed8aff09b617643438b008b07160c57e50f98b062bdc27e8afc961f06e415882b5161e06f40dc86ed02022b9c87c8b2509e601ac59b9105036a19b43578e1107ea442c884c4fb2211442e15b82b1041a2c2415582b106122aec17d88b8a21317a42e95107892a174a882c1bd166e2b9c2f581ff04062ccc881c4fb0af144062f585e9031a0c7426e84b0a1f306f487c826f166d43e60dc8ec385620ad4587c5c704d104062f58443087e10e40c68101063e384c26e85a7161d384e2f590f915c22c142738ec31dc62c342bd8e12a1f30c7c2f584430bd210fc21c818d21f2169c25884fd2202176459051019d8617645a350fd96763b0c58d50f989ae136c87c84e70bb62bb287cc7011d9b176c59e41018bd643e487e90ff020207fc766910115c62c4477184fb069944068808b170b1e3b8a880c5e904a219b43578e1107ea43ec2ec83e716413b3658390fb1609040687f8ecd160a040477150ff89ca139c5724ecd8bd61c0487f84fb0ae215ec7718b1b1d9a2c8a87fc5d9164243ec59650fd8bd617a40c6831d09ba12c427d8b0e96972b84588c5d915dd2c3e5a58b111cc617545874b4b8bb6398c2ec8b4aa1f343e45838b291d86176c58b8e63165543e687c8b0d0bb62d1487d8e63163943ee25c827ca1f313942c28ec30a0a12dc87c8bf915c543e65fc8e6315d91c4e10187129d5f37842bb8ec715d63abc57250f7964a2c641ad8a56a1eb12e425b8b1e9ea30e3c25f8f5107a5436e16790daa1e701ac1a050f183c20662877c06304020d02876c4f5038943ae1ab838f097e38540008de28dff0ed437f434189ce0d0286bc2e3089a435a874c4491f0d439e0ba85e0a1cb11e41778174a1c7422c44d4ca1849a3282751c06f00863a8a5d6c5871b251bfe10284ed036a1bfc5d650e1806201f286fc05d00f938462798e10a1bb07fc12850db8c1e17ea820d0410605436610e900ea1af0b047c38dd10dba1b94699869b1f92175c17f50d58e123f22869c21d05f94346167860d0625433e27c834aa19b09dc3734f1d857a3c72347c1cd0d1e1d526e1cc0d0b6e370a0b7c2e902dd432e1738dd09f3b0a247ce46a780ca1a9a7cfc17b1f3d0a8614482a08deb0b9c37a440b80ee102a321c03f0c8534d62368d348bf301ac2fc465d85c619726e4c2df1b91374e2338dd308fd0d4620383508be7095c17c825482170b1c2f940ef81de042a7cfc2e11f010d4603b835099bb005c0b04b7f873e3e7a5becb7d06b22dfa66cccd906b63372210c407084143262338d38a18f0ab41528256a18b007c00880b6a177063485d50c38e6e06043a950c188be17fa85fc3691cc142f67da815ea177063c0fb50018582400285cc4d70aad042e1ef810aa16f112c22488fca113422443850b588be363404f8f8aa1670b547fa4a1b889a112450d50b19b3a17ca857c3eb0d231a4434c45bb85aa16ec2ff4dd188ce3742856c85502fa21ba855c45d074542a607d909ca14f06340e050a58e8a085c3a04f41893a12ac2ab410b8456042a327c4951e8105a6234864f02d10346007800d01a1428e26a83309f3f13547cf50a184e60bfa71ec14b028a38f284fc071008a024a84ec4690c9e05aa84dc46308fd136626c85bca133138c2825097a11a21da84ac5970701424e226844b130d420e841888e989708141008c4aa123128424a85bc9fbf06340c88fde9fff0b047ff8fc89fbf12bc24e8fde83d707342d8853503d5359e7bb82c11acd423e699829ca11b21c410b8872a117223c0bf886ea1130a744435087889a112c2248a309f6f)))) (q (q (ReplayFast.packedGroup 6 0x6b401e80930af606ac27285050dde36845d141ab8af6040425f8527035a00f4884833b012601a415b82ab071e26dc6f183810d3e1a8c02286f70356076c29b8b3303f644547388ae6820306b4884809300d204044d489b1072a130c1f489bb0f8226d45988a3d068526d603485eb0bd2179c0c68f5f09ae29cc25885070a9d26c60348391138a0fa459e89c3175e2cd24d4d109020206b403484e513520e445e989c50b1e0fa457f49a9835a442408084e5012601a41ca80c507d21a7c4e28eed1bc2163c1df8e1715bd0ebe27285891dc50e560348b3d1ebe29e21a1c09300d226a47af8a5900be00cc79e8e8684470bec4da89b10a6a088a01cc039072906b603481ad221217ac2f38343071e0e441d784d1142628f47af854f0b2e29f251ec4d1012601a42f585e9031a2bec51e84b109ea2ba4521cbf9167528f61bf87b6942701a42688ee9012617ac2f485e7031a26a47af8b3d14b2130c02f803300fa18b46d08ecb1bfa2cec27a84b10b621f124d4c4d1012617ac2f38a3f14ea00cc2a785911bfa29da1d7c391071e01a477483af135201a47748f5f16163b3459849a994da29e42ed8a72875f01a4774833b0126179c063824b09ae2cf41d79120868706b4884833b012601a44db89c5068607b41d7d03707010d0e88480690bce27242d881ad00d244242f389c908a2024c77485eb147a26a459a84e506862cf47af84d70a9e29e42bd8bd2868712e427285890a0a1bbc3768da11bc22e8c8758001075e0eb41a183d7194a35724e1cb450762270a4d4c0690f7617ac2f482b1056a06342688fb9096106b68848069135206b44e280690bce27245098dea935301a41c78391153a3d7c53141ada21226a42f485e70b7a0cec04980690bd617a415585e7056a06345508259224206b400a8045009612c4521838114c63ae427a8a9e935301a415585e7056a135c26d8e45153a2a841c789c5139216dc4d45125a1ce2b1a891d0e7156144864e089bb0b6e269a81bc0450496052c81b80f88e332b9c38c869ea23f427c58c40c7809e031a88ecb390baa2d32886c06901262242511c5670ac2288a549c2031339024e1aa8093221a36fc549911986be0d5c5284a9381260d548868dbf1526445e52a8365162d44361aa86f92211160652a8b2915ee2c9c02e8580a21301a42218439074a3d7c1d1435386a629541ac8a50a1fb3edc43488e702f6220a049c069012601bc1aa809702a2050287dc3b3117d3cce2c38203076227e272ec4391e65024e022835500d2024a716cb2506ae2c62549c355152638b472e41a980d20adc15581a9035a135c0fd4a93952629141b48b1921f329145738069221a322284fc5d90baa2c145098b1ea0271be458e4e5d9526443c5284e4d8baa2972549c363152538b6034909e954b13fc52f4a93948a0d541b28a5700e2326c0348a4506ca295c1aa8071008a025418f85eb088610fc1588439056a06342d3826b9cba05441354a45831a1344757470385620ad413846d7a1ce2aea344c03317450eae5828b190bb62c7a0d9c58f0b0504062f485e7036501a688486d70e062b7c0348ae30aba2b9487d86ef1b421c0c36b8101149201a45718367221215745728a1315da0314549804f029e092c07c80df154a017c3798e5f075604bc557455d94262bb427f85d515dd13fe2f484fe80d31c0c88486d700d22b94040c43f063a063426e84390bd6110c2d38aef14261754576406982021c0c524910915be1b5c029ca1315da12dc1b0805f2202014c344827d15d61bb437984fb1bc2397c577806900fa0204552802f024e157454947039c5a1bb42bb810122121c0c36b8a1314ba175452f82651c9a2912716c10122121c0c52586d709ce17ac221843f087206347168a51063a13742c78a1314ba12dc2ea850514be169c6fa4e2d8202442438186d709ce38b452e85e90baa297c530901306b2295427fc4ff080a174a809c5e71dc615ec14286149c5b284c8844703a212284c36b91170aee1bb43818361221243e488c8e2d0cda397c02e8e6709ce17ac2f390f50a0a15ec87e85d514f2404c59e50fd8dae445c2bb86ed0e060d8427385050af6017488490f922320f94716866d1cbe399c88e911f09f60a0487e8f7514ed447e2f585e7000629ec809c1f3202544762f5856f22162d1a88cc36100ba284c57f85d52232442c58050f98dae1c0c02e91092202284c87c911915fd43e688486d7222e19b472f85770dda1c0c1b08a1300ba399c71686d721f20a0488450f984fa12dc53c8f7516791c0e88b85770dda19b472f86d709ce44245098703220243e402e84b5096e2cac59e83691cce0db46ab8a78a1f30da4282858f21f11c0e8848a13222e15dc376866d1cbe1b5c87a836909ce1414381858f15e9446e2f59104942717a42f38a12a23312dc2ea8b0109f61a2457e4ec18a0a3b0486f4a13849a284a88bc6d72223139c02e8e6a9c5b162c2144aa98d6218cc86f47038066437a36bd111221206ec0808a5715ce017457c86d71666026c2c3866d1b26397c0ed807d006600bc58c8a9b049638fa36bd1090376040452b911115ce445436b807509fa36a488084051632101c59b803315521c0c55d46d78376040459286d72202442c88b8b368daf06ec592810114ae063425184fb166e1b5c554911700a617e4039802d005e) (q (ReplayFast.packedGroup 6 0x13d457e83b1160625e4081c47d0c25014e04191010126014c0818af915be13d457e83b11c2e1ab435d853b079d040e04980832202014c081810100d214ac27a84fb16622b9c59b8f5f07ca17e2295c05f0106440427080930a562b9c57583b11c2a1ab435d8f470a770e2c1bc8dbe8a570404041910100d2024c5fc8b3b1666135e7af84f70a562d1c01685f882070adc1588a4b1492295c27a820d14b60ec410189e90a0e27e2029c09300a6040c5258a4917f2296a081c10100d2024c02f84d7020601f4016852b1ebe290c57d452b94d62fe453b44d7820201a45748aeb1ebe3ae453440538106440427d84d70a562b7c57780530bb22b82295c08300be440427d8101012614a479c91108a53140404184dd00d200bc1f28f5f00062a742ec80c716150f9604184dd00d200b458780c707c9135e041910109f601a46468a5f0bb229341268e4c88530ecc1d88a8e8443088459c43e594e629ec2ec8a6c80e701cc710410181061bf40348c89088610e429380b50751023e0c090d6810704040418a45011e024c26b8589096a10a457a8ae300ba1ee41f281ff22362c72214c1010126023c0418a4509ae16243448da10dde10a456f855d1c25135e58c8ae7006612fc1c7826b8e32378a080c083148a023c049810116362cc401984b915d22bec0d5c4e70b1e3b02080c1ab0106291418f808f2212024c03485e9031a3d7c19d85290a7613f4080839114e629dc5358a6909723d9a080c18d0106135c52281010a562c620d5c083221201a415b82b1035620842ad8af5041a2b8c101899e8357020c522831f011e442404985e9031a00cc0d58b31067614a429d8af909c213f45738b3303f7080c37841ab811e00cc0419109012612e46ef869f1b4215dc37781ab067626a42bd90988357023c8888ae88107023c03c91090202024c0348b1701060e040d58b271ebe29c41c889b68357040458b8083011e01e41c09109012601a40d4c38f136d020e0478101162e00cc884809300d20634268826b164e12fc1c78de30d461bdc04181db03522ca43dd857b1bc906a62bf85368107040458b826b164e0e3c0478033012612fc6f1869f0aee134403485eb0bd2063464c8015096213dc596808315c9023e8848101012601a42f585e9031a023c2688a45162e2954022904303f609ac593838f0f762ca40d481ab13611eee2f585e909ea12c44158595165d09ae0808a4522120cec2cb8b2e83f704040478a4515ee44242bd858d06762c9a047c10103f629540808b17164a1f0c593838f008a442403482ab0872063457b826b14e22b9438587bb151201b404749b1876a2a22135c58904d51f0e0808b17221201a47af833b14e215ec135d0ff17a507ee884806903f61f0c1358a5914a23d7c19d89a9147e15ec2718bd293530c7c88480690bd617a40c68f5f09ae0cec258857b09c213f45e98a7690430c7c2f585e9031a2c6c58e84d709fa12c23e1c1fb063e442404980690bd60adc2f482b1031a2cc458c8a571ebe135c53984b115f20e4457384fd16660834101837513cd07ee0fd826b808a01a415882b500e20dd4137826b012907ee0fd831f0bd617a40c68a5714b613f425884db14ba1f062ea8aa483f707ec528838f0afe156c293910900d216644e341fb8afe156c2939109012601a40c680450f8620842cc87c1096a01c42bf831f055610e40fd808f106b2a1c8778ae2811f027c047802901da057a0fdc527056e0aac0fd8a6f0726078c4ef4821812644242bf855b0a4e2bd42cc87c1871e1f023e1c57f0a4e2c641c7855b2212024c2cc87c186ea28823dec06f1ec11ee602e83408f6f080c77247319372156c2b3820d13391c6670090de8de3017471190de8b5b3de4558452ba13e2d2a294c5eb0bce42e2243c5eb1c390ebe2f585e70b22153a1d5c2b70562082c06c41ab80da01a421c81aa867717ac2f39064844720d42c38afa8357353483c41a99452287c410850709610406884809300d217ac08083af152e3ba40d58b1909ca43d40d48a6f1ebe2c6c2c485050dda1bc46f0867f15ea088c063824b092a121c0ed821f03fe0cec1d8857916390cee70b8ae284472ad457a82ab0562179c5828309044506b603283b31dcd06a605481ab00d204041d78a971dd2013c0d4824b075506ae0809109012601a42f585e7031a13440d6833b163606ac2a743af820201a4155843901d20ebc58d8f5f02c50ebe0808093075e12542948b2122162b8a294c101035a447a1d7c1ad02022c641d7909f16410ebe08081ad163212d42f585e9031a0ebc25884fb15c63d3c58e43af835a040458c84b509ca024c2c485050dda442418b80690bd2179c3e287310f7614ac30e85ad072b16f458f41ad8202442404980690bd617a42f3818d09a20cec0d581ad164213dc25887c50f7614b43e1433b8bd617a43db84b109ea2c741d889b8835b024c08085cd1ca62b8a0d5c5eb0bd2141c59184b10b2a2c741d887bc8203442418b809300d217ac2f485e7031a06b401e8101097e06ac268838f136e27243dd87b91bc612c434f84e109ea13dc28389c70afe14a45a385c90c3906ae08081ad007a442404980690356136c19d8343974636441d7433b966a0e3c1f489c48357040425f81ad007a024c0d5838f0e32378a0d5c1ab02024424034838f0b12271a0d5c101097e) (ReplayFast.packedGroup 6 0x1e7c3c480ff0b9a30e23d8c7c30eee11e40bd873c8e331f0c3bb847908ee0c4c1a1871901051e5e22883d701d6370a189c3430f861ddc3f383131016207c1718411108a212c23685cd19be1ca43968d990caa356c3cb80fb0f6211e47b943138f861ddc22c8fef0046307416d860b06263e923f3c3430f861ddc1aa87831b8a1fc21a1c7c30eee104c7898dd70fce298c47983431016211442583e90ffd0d0e1a187e78f861ddc78984170826200440b87e710320fa62e6846d0cb90d0e53183e886470d0c1914a638f861ddc22c8fef063e0c742ca855d05560d4c0a6815e87d31f0c3bb8f131bae0c7c18e83e919ea0d5c6814a5f9d92356a51cc2871aed1f0e3e1875f8ebe0ef43b14833859220ca428c287013120be19d85788fb30b2c6ba47cf897200fc74947c386420c7485587c31fde151c29387cf0f061f643938d33089a17d416387428fb3156c69d873c8f9328e469d47c39fde1f3c29385470b262ee43e48783089a1f0c2fa47c99fde164c5dc87151a52156c233860705c61d4a3e1c2c1058e1f22356c3e90d5914c63e188510fb214c44174a4580a607da521c2e91ba50d4e1a990f6947b014c15b82ab03ed27164e28752943f0b047784a139f3e34bc79b49e78efa0f143b149c78e7a05f439b47978f2e3e7c42549c582fe1cf24e1c5fd05fd1b3636686dc9377150c33949b788ba357a186c27f061926d624d84ad0b7926a62da8d5c933f117c16d86730626267a3e7c45b0f9d267e2a28f8a906320c466c8b808cf30734060867892f3171c73a49338a8a3db240ec2e3103920f616d8162906709fc5e846238592188a418cb7d06c20d9c66b482b8b62205240ec2bd20aa415a40ac2c11a491fd61628d6518191fc62f3845f1abd1f16114828319710fa62d883e88c4708a413f825886870d0c6af43e98b661fc21a1c2b50556014c1f486230f8a014c56e831d16460d0c55147c580a62b7418f8b2f05620c740a68143029e0d345898ac70476439c20a87f48c4709740a7825687d3188c0138015063a2c8c1f48aa301f216c42f382ab00a60ad412b82810f89188e18e8b230986205431183551039188e18e8b2300a62b7401f8623020120862e991028feb128c25685d322061fd240ec31f165e0c7400e801501220d3240ac05315ba009c00a8233047e03e4551432386420c8c5a68444900b1b743eacd3318191f3e190831d1e311e8622b85e706420c8c3d047c38f8620ac29a87d48f8714b429787ce8f83179c30a47bb8af6144a3dcc2ed1be51a8e1d8851d0d451e8623c84448f230bd479146a389d61a8a38cc791100a05ec3d446ff9d9e0fb2356c8450b6a1ffa1a1c3e9047e1fc2041c4590bda0d0c37f86ad0936009c00a84ad063a157420b82b50556020c2de861502be03e413f82568d5b1a2422c86ad103a12a4251831f0ade20542af8c6e8d5b1a2440e832106461c6435684448dff1a2418f832106462b1c63986ff08b2111438cc4790e311bfe18f8c73158e12a42518027003a0c842568323082e104422c84450ba611e4643856f024a320460b83b11eb10d0e22c86ff063e31cc1a185ed0d12128c24d8027003a0c842568323088a11dc23c8719082e174c2de8125190e321460b83f70b6220f238cc8150f420ecc1d887248dff0d0c2ae46bb88aa3cb21a1c6890bda126c18f84ad063a020c55a8ac715722ab41a18abf076220c42de85b115810d0e01f85950b262aec1a18abc8d5b205425484a30ade157c55f46898d5a1a2418f835715711a262ae86888d5b0c7455a855d18d51a8e03582031d6a026a344c31f063a31ac1ab8c728b4f018c37f457d9a521bd22aec4830902357a29dc2e305fd14ae2328463106507ee1d881fa8a53386406a44d780be00c470143e5897614121e7c05d1cce380401c433b859a1912015c391005500e625f8038849b130487841fb86ae24cc7fe4101807e3b2a049c45721b502061bc86f880d30834549405380a6020c1bd910c80a7020c26e806900a60cec06383cf010243e4041910109c2024c5928a9909ea00bc57b8b2903f62b92040c3cf00d2020c26e833b018e32341268053012602045958a99096e00bc57b81ab15c90206041833b0102020c88084fd036601a464683cf031a137421f831d087217ac22185a70676093408084e11912076c192809300ba14a403e8e5f0de614141b684b72026364c57f43cf80d2020c646833b049a014c52a8a5d148a1f0452b433b80a6020c26e831d0bd6110c21f82b108720ad40c6833b14aa169c134433b80a601a40418c8903b6440419d90f9164a2bdc57284f500ba2eb4594433b80a60404041910109c2024c034833b1ebe0f3c5388af7160e2b9401686f10bb2080c59684fb16510f3e2808083220213840348c8903b6137418e80930bd6110c21f8439031a169c27e81b307ca0f3c5798b0d03f62b821e7cb1100ba17645808d93168d0cee03480831912076c8808b2715f62c2c57484fd0afa01746c98b3a80a7020c88080530676292c2c7858714ae13d452d433b80a615ec08080832202024c034833b0b1e161c1e78b331676135c57543cf81064404270809300d213d45988ae71ebe29cc0168e070de10cee02f80530af60404041910100d2024c57d8adf1ebe0cec535838b005a0f3c57c81b300fa18ac2bb90dd01b10f3e56f857b0bce))) (q (q (ReplayFast.packedGroup 6 0x179c05581bf14aa2bdc02e82210996165c31a85511652076c5d6422195ee014c56885eb164e07842c085951c3902ae572805315a20adc15582b10a322bdc2ca8597041a2ca40fb8b27040607844c9406980a60adc22182ab087213dc132806915a22b945538ab901563d2c72583a303ee2c9c57b8b17071e07844cc40ab80a62b442f381bf050a295457b8615006204bc2ca8ebd165101a600a84a307ea099427b85eb0bd201a405584f300d639dc33686af068a08840df833d2231088628c8e4b0b2a0d5c0a4c3b1163902ae1af835714922b8c0df8e8a80d310fc15890e71ca62aba02dc06904422ce402d8b2f0156052427b85850a25052603482211672016c59780ab087e11040a4840f0b0a0d34196855c8b0b016c597806904422ce405581bf0abb0d7c530414982921c0a289ce4b069b39241a641498156052420f44a38bd2097627b85d280d32bc41108b3904ba01a45a484f507ea17a441040698946156c15b82b100d22c0a251c0150ab6088459c805b165e17ac15b85e905622c0c10682030e261f6c2af8fdd13d9097602d8b2f04ba2d2425186b10cde2bc4035809b1605097600a82211672016c59780ab00a62b742f585e90bce13d412e87b51382395c2588b4d0966133c59183590d56128e7088af086b300fc6d08dbd020216dc0cd425d80a62b740df8af114c238440188aa88443016c597835d04422bc40298add0976016c597910b09f62d247a18b028443016c597822114c20d845a7904915e108865a7805b165e1394581822104ba128c591425d8a020972110c05b165e14041ac825d1645016e00a85eb0bd2016c1108b3909f20cf626784b100263a7a110c05b09fe2d3c280822106d2298412ece632239088621f82b1224a0884203841e844302ac21f82b10292449202dc22114c209740298add1646131c01f8b03067a2ce437d8aab00b601f47ad862d03c236845a18de3071613e42f585e70996144c1d785570af62bc45a481db1b250cf61108a61160609740298add1646131c01f81ab15e1088612e80ab02a2088419e8b388947014c56e843f0562163c0158a7d17f63de4563433d80e2014c56e8ed51fb62d2453e8e611605097659180ab00a62b7412e8b3906ce298403881511daa2d247ed8a7d15e22c0c2c2820306790976591822106ca2982110c4f9164602ac0298add05560ad403881bf1d6e395c551825d13562d32055cb1300a62b741108a6100620ac415a8af104d2099c2068b2f1cee199c6de8009169a128c204819b015612ec59c4221834a0882256c5e90bce13342de422196260884251c05315ba179c119823b0b822d32110cb39044209bc59784e500a62b7425d8b030bce128c7318b23007e0d640cd86611b7a1a943778de30a0a1c041c5857b1cca2d0a251cb391626176c5a6449b854a057a200c459080205d219ec1df0cf90c8e18f893104ee24ba18fc27904f6269218ec0111c9d088e07a8cee81071bd46958dda80470a0c64e401d84e640fa00ac015067a007401180d30d761d8a00ac0831e56106400a82231e1e053416d845f1e22020c18f831d1bae23cc2ff90950d1d088e0418223067a005424d84ad0c2e16f464287c50d59020e19e832301061e84344881e867b00542518b410ed2128c00a84130ee2157423a87c305c2128c19185e1002a3c4c1eb85cd19be19743948d9907f20cf43f6455d8946005478984130f861e943d483e90f3914ae2e6865c89471ddc3e182e30446271400a8f2b0ee214ac3b485cd19be1974393874d1a663c447bb87828647105c00a402784523b6200ac7190eee005434484a3095a1cdc3ac87630822174c3b885cd20061e2439e855d0f42009a00ac7190eee1164111801d002a1d4c39b817b0e7a11e43d08d5f0f060aac0af80e90fe2024419187588fe3088c3a982e308221da43b887e78b62114469a471984461d4c011801d0fce435c3c187f10ffe1dc423d80d30e7a1d8c171876908922e7c6e983b90e311ffe17185cd1ba211243b447e78446430a3e1c2230ea51df615e827505fd1d7e2b38dd286470c7c18e8322804f009c18f808315722afc1d888388e8711e422c84848d1f088c30c432181720c821fbc3f718a110a617584288c4b119c3aa452997be32cc66943219896311a111c32104461ddc68e875e885309fc73a434385ce1a3a190c52308520d0c19082230eee271c4db847b08390c86312877d04461ddc21490d106420c748558527068626dc23085288d77009c38c83b107662f0a312c57b0446279c3bb45319b423b4a294c7430f060b1c22684a98c4a17d2241c2851cd110a6111875f0eed0d0e254849b004e0adc15884a3095a008c3b18343041a14a21a1c02708520d0a111c0270952126c18f84a70c22183c24184810f86154435d85311abe2c9c59d83b104451f0e16584a70902120c30786110952126c3e18d1d0a9d1f0e6af87b1856e29123cfc35d06d22e123c4c027063e345c1d88d048e33009c18f8bc1076a31ba1a1c027063e26c45944323a232445a013c4a909463fbc3e18777004e184441743139af60a72013c7c30eee11640138d5f062617b41a189b506450d0e3e1877708b20aac0b08053056e3fbc00a80230b2607dc35d80b6804f0d0c39b87c30eee0d0c240847908ee009c00e81250e320c4c25184ad0ba61e243d880828f13) (ReplayFast.packedGroup 6 0x61c0a58ad516622c9c2c784028297061c02981e115a62b4425a827d09ca017c3768bbd1591052601f806900b6014c0a4814b030e061456981e11661061e0298a4703c229620c2c05b00d200fc0a4814b00a60da40c28ad5097600c40d58ae8830b0da42c78053096a07840e28ac9137e43bc2cc80611501052e0c28053020205242c7814b00c216640e2899a82970614080814b1482014c15b82b1038a082c75f8a48830b06140a480530bd62b4c5988a570b1a130401881990cbe1bdc33f821f03fe3b741c58537220a2cca0c2c1490202110c21c83a9015606145988a73072622a20c2c149015610e422183a90202014c0a58a59147e0e4c0e2899882970da445340ab80a6052c0558ad4829707840ef8a748293040402985eb0bce13546ab85510af6164c0e28149056e0ac4106814b00a629245648aeb217e29a20a5c05309ce052c0c28a4715ae299c1b48203005a1bc20c2c4bb03be0d1451f414b932e264c1b4820314b505260298ad314ae29cc5998ae703be1992080c053056e0aac0fa8d570f6100fe034805302022b4c58c814903b600fc52b83651eb60174573403f856e0aac02981f503b62b4c263803f15ce066432d8185164a05440a541859bc20d5c76f8e711515052e02080710121052603481011632052402d843f0562179c0c3835706ca2c9452b807102a2052c0c28359072a0d440ba8fd8872b110c21c85e7094a193c1a683a486b32ccc54583b5040a22fa0c2c5931b0d052e15b82b106b2084479a8593030a052a1acc2b705620d3e030820c830f01a40808b190292016c2f5843f0562179c55d85e11f7e061c2bd85870aa235fc5994187856210fc55d90e71ef2014c569802b14e600fc1ac8b33030e0d3c1c585310d710d662c988f6869f061c1c583d31e8e11f42108b24830f179c3278e5906a2295c6fe8b248297014c15b8443055610e42f3834e82030524034805b00a60adc22182ab0872179c2c7814b06c6061c0808593103606141a7c3a50aa906160c283ab069b005402082b50882027c71e8090830b01b41d5410186c604041a68041087e0ac40c28abe8203040427183630b1e014c5e98a670082014c21f82b1155a06167bc8d8121cd040627183630972163c2f5843f0562179c01587cf07ca0e2c37786ed1b7a3da40ed855709a60d3c5fd8f79158200fc6de819b1b4204040c283150bce0d642d78a250ac618721a7c4b9007e36f40cd8da1020216d453c434d80a62b5c0158a76830f016c034814902960d8c2c78053056e0ac40e28187137e164c3988aea830f0d8c25c858f00a60adc15889bf0b2608344ce820315ae296c01f81aa8297163c0298acf0976061c0ef8a6f15c6052c528834586d207ee01881aa82972b8c0298acf09760aac21c804103f643bc543806d0122052c0af41fb8bce07f403884ff1642175458f90911b69061e0298acf0976061c5288369006206ac5714187856e0aac029818703ea2b3c25d858f008207ec58e8ae31e9e2c5c0388f6a83f7164c0fd80d8867b024483e8e3083f72b8c0298acf09760adc15881ff0416018458b81fd21e5061e2c785eb056e0ac40c381fd03f613f42c98061041615c20fdcb1d056e0ac4571820d040622820c3c2b70562276c2c98b1d15c6083410189cc829301a402982b708860aac21c81f7074605245678b191636163c26081e1030e275c4cb839314de07ec0e24187830e125458c836903fa0d3c5284187963217a42f3833d030e0e5219ec0151632014c5678b1b03c213042c7843908860e8c15b82ab03ee17ac2f489d713b61f2c4cb83930b3212c48768a6f03f7396441a418783fa13fc2ea8b20829310e422183a300d2014c0a481fb09be0cf400a83450b16014c2f585e9071e0d8c5108187101a166456c84b109f6175456d4345802a014c15b82ab03ee17ac2f48ad303c20e3c2c689d713be1f341ab8599222612c219ec0150872110c1d18053056e0aac0fb85eb0bd21384258833d15a607841c787cc867b0d8c1c7880c83f701a40a4843908860e8c0fd85ab00a60adc15581f700d209cc21f82b115a607841c7858d13ae277c1ab85990bca2c942ad80610e0a05dc6948d3b12cd07ee21c844307460d8c1c788ec830f162c25f803f03c21b520a4c0530bce2b54598858f007e131c1b18149030e3b8c3778dbd1ede066a0a4cb31167a05240c3c4e715d105260298ad5098e00fc77186ef1b4236f408085b5033502ae0f18a6680d301a427f82b505621bec138406980b6014c15b82ab056201a4055833d0a3215ec2ca8597041a07dc1a28187069a07ec2438ae3163a052410189a0890f124c2438ae906ae0ec40f089d8892708841ab8996890f080c1ab899c83f72b7c57d8afd03f62bd21a6c2b1056a0cb4138418780a60adc15581f70562083418b85e715962b5c5648ad515b613ac1d88187040614744e789fb0ad217242998492868b014c15b82ab03ee0ac4106834506be26744dc834d132d0cf600a80ab00a617ac15b85e905560ac40df833d0af616542cb85090a1a08340fb84b1068a0d7c40887cb0fb60d362b3822115f90d165248a4b14b61a8c52c433d837e02ac03482b70562121c106833d06be29245258f3314b50cf615b82b1041a014c1328ad714b62bac5a380310bf10996511868713d108860298ad703c22cea055cae50bd6)) (q (ReplayFast.packedGroup 6 0x135e1668d6c896321ac1e28862895b21f41de887a8423084480d81b2856f0adc3d884a98b260832251c2ef1df9124e7a6816a84b308a41418258890f0bd413144438a6a0e4a220c2f506a510fe15e90cc8843085c38b440d87da03a47c84397889e0c9c1cb43e58b6a34d2080c2c70a6a04021cac2cd08b202ec1ca815e87a3118c12943ab8bfa11fa1d4c3ad0762186c3938602872b43941328f8e87270b046888300871315347ca43599d9e0fba09fc13f0c9a0bfa1a9c47904c600540ba434d82f60b841a2c65302d50cfe13d82c1067b05ec509432d85c63742135c03306ca09aa132c09f0092005212ac177054a0582113c45708f20b6c0af80bb1e62098c0ba809f0029037606e82270c8e0412129c44908fd08fe1eb846307f508f629080a30711005600a82528473005485e4221802a16ea10fc0151f69047600a811c821b00540864207802a41ca0fec0151f51075e00a8faa836700547d840c9802a03220d6c0151a1106a600a856a823f005408f4187802a387a0a2c015096100a600a80288157139c02e8e6b00ba12ec01886670cda36f472f819b04f201fa01fc35d07a206b2004c03f0012051405541858286075a0a2c18500a60ad46fa850102920ac40e1832d04cd050622684671ba211fc14a90b08203113423384a881570024280803f00a6070c448406987ae016e2288dc28013002401f805b00a617ac15b84430bd20aac21c85e70202050481d833f0b2e07dc0d980ab028a061c0348e7b074606a40fe8365160a08ec58f41fd8bce27044cb85b303c22cf20d4c053159e2b541b281a8830f014c15b82ab03ee269c4ca836506be061c0f08acf1d1a2b420c3cb1b1d1a2c9a055c0ab030e292a0d9c015214e3f720c3c9a706ca0d7c57a8e8d15ed05160298a4d148e061c7a48a5c8283014c15582b502810406004803f00a60aac15a8101028312b412b4101802a016c01f800902020ac415583090bd6110c2f48439028201bc3e0859703320e8c0a281fd096214340d941fd88720aac037850903673adc0af4199899e011c74f4141807e05020a2c7e30fd20eec3f5410185620aac1848053056e110c2f484390bce08cc81d80691cf61f042cb81f70746337400a823300d2053402185eb0bd20254284850d0962009407c40ab80a62bcc565823b15fd01a60298069159a2b6411e8a9080d337b411d823f1529019626585970aa1002601f8053038600240298ad3161210fc1588065163201a408089a7047202ac54d410180ca2c64034800900a60aac21f82b1056a0954055cea30dad01960298b0905560ad405585f300c902ae0298ad3047608e459a82f9153501a60c28325029100260298ad316120aac15a8a57039600c40a28257166a08ec00489a70cb615dc034406595f2014c5698101132a07840ef806480d3295c573805d1d022cdc03480aa828b05140348ec3166d051602981cb16122be415582b1028a2aec18482fb135d061615882b500d209a20a2c19906a501a615882b5081a099a032ca731aae2cc2031c05d21c100fe029803f03fa018c25d8aca80c7018c02d803f00d2061403281fd15be05143798e5f00ba014c8708aca828b139c2c1850480c7018c01f8a4a80c707f4032805b00d200fc0c2814500a62b7c5658afd150a06cc25d820700c60d020a2c2b1087e448c036814501222b7c57e804700822bd47ab8a6a83fb01a401f8af880cb01a401f8af9007e01a403241998bd2179c26c418595f20614032c06506d20d8c5258af509fe398c6fb418595f2014c5658adf09ce17a40c28af71cee394c2bb83f50dda0f9c1f28b010b12175457d824515fd061621f82b100c216b20a5d08f0d2905260fe8e2c815737d452b835f1649019657c835d15ed00fe01f80651aae3972032c03f02920d140328047087e0ac483e809080cb0cf4034803f0292052c08082b70562178403281ff041a082c2ad80b900c202ac0f08b31164e2ba425d858f21e502ae392896480cb01a401f814902960d1419e8047020202ac0c2819900ca080440789cd03c22c9a032cae715ca163c03283b30c6d06666da822109fa16640cc826515d506165458a83043e0d32055c5e1088610e40c283a90156275c55e839314c90d362f08a8b15062a3454484bb0b1e0784035834112ca020c4ec4345867a052415b843f056201bc03690e702f2082c6a58a7e867b01a401f81490296040415b82b1069a01c4036833d04160d1410088a103c243ec5934345868a2a2a1a6c069007e052402380531ed50d161ae8a88867b2b9c1ae8ae484432cc42c681e115ce0adc1588a8b041608044e88e910b31087e74881998b3206cc0cc89d113f208840f083b515190666221843f087211041008dc0830b10fc158833c829704040298443087e10e42208ad302963be427f8e6315b6175456c414b80a60d7456a84b504fa1bb46f081ad150201b40a580ab013e2fdc564414b80da014c56a844308721f2c1a683a914ce0e4c4eb4149807e0404034805b00a605240a5821f03322b4c52383690309066602981991662295c59284c106be135a10fc14b020217ac2f384d51aae15442c9821f14ae29cc5928eb91665087e02981999bea06160e289968297040402985eb0bce052c26a8d570aa215ec2c98185148e2b445338eb915ad06160ef8a73147e100c538414b80a6) (ReplayFast.packedGroup 6 0x31fc25b84b51906000c1228c86832f147c2bc409b80563132040c6f9188501ee62680610102310a035cc4d00c300ac62b40318bb6320a015c02b18d200c45b5806b18e23aec023837100e2064c7b5402b80f62f140188b6b00d631c404d8c7f00c20d541bb802b18ea2eac273858f17f5026e03d8bc500622dac0358c7109da161c04d802b175601045fd8c7506ee1a9204dc06b18e200c45b5807106aa0d8c6dd8c7480f700c45b5806b18e201c43858ea518e900c603d8c6906ca00c463a807b18d2131c02e868f04d63d6c63f838b071e076c7588002806301ec63484c700620d9c0d5407b806201740358c7100f631d425d819701363b1c63f8bc500c20d540d541978062199c2bb8dbd04763a6412683551756355c001407b80d631c41b784cf09f200c436c835117e6305403d812b0c5a3af46de8c7f1d1209342c8800280d701ac0cb835f16d5065e035819706ae31a20cbc06b06aa06640fd406b80d6065c5b5406b806207ec279806b17f231fc03184f50c5a18ac6de8577049a06d471d800283f731d425d837d091607ec5b5448b832e0df61ae8c74847700c4315807c83f315dc7388ec71789065e279880f178a065c63a84bb04fa1aac3768e711755065e4078bc500da07e45d580411ce2196c34f864318d20df46ab8c3b000606fc260824d03c2318401d819717e608ec17c8c8283f32fe463f84f300d6064c054802b03be31a41be86ad0916196c2bb81b503fe3a140fc89db0b2a321a245c03709ea09342458003190616446a246ad89e61aac63a84f5005631a426787ba8d57163c64946a59cde1a8e724826c8d1f018c70484e08d130de41bf8c6916d60e3c25f803300be3cfa343c00d1b6d19fe22685b30e12362a33ec2db2181199613b82008cc3112444b465388ce3652309c05d1ccd138602e809a8737010c3de422789c2089a0b7c47502dd08f61cd823c83d30b0c0f441d79836075a11cc2d30471180e0bf8b9e852f08746a841e7852e079a2fac2e71e1516b61758da48a9f3ba40fc4533a07e1a4a289cd130db5080e0e7904e8403270c23f40d58e8203540a4c20109b1035606a82030e82144c16b81490a661d120a4c74502920ebc22c85ad093a12bc2a745ad875e06443a7873302f61ce417a84791aaa0adc24243af8b5a1d3a0a4c18f031a42ec2a3857b094a1274009801b067217d430982f51e4635b41068da9056e2b745788b23075e052459784c721e62ce22fac49d095e3c4c2a7c5bf0a420bc46b682b7169914ce32282ed056e14ca289c5130e81035606a874084030b6432940d58a9e07fc25584a50036008406a85790401153e2a785f50c061cfc009801b031a0b5c68e90bb0ca61d6c29385970efe114c83881c50e2a34a430b8f6b1faa10443b646038a9e1d3a2fac67d0e9d153e16582eb06120a1439f44d789b2144a101c7410cc217d416590bb0406151426c420189ae2fa41008cba84070b2c85d818f031a07d405a874505d612ac24e82030a9d17d63a086650cc21d043a78603054a0b7433f85270a8a151c3bf875b0582114c2fa87210d360bfc13982771fbe1d22301c5270cfe151c30182d70405180e0c8818f0cde1f7430182d7057119fe3a2867d84361de2337c5e720d5180e00482e30efe1cfc16084530a2217d482e872104e63e6a101cd6d155e2b1c10185930c05199616b90ba8cc31d0425584a5093a063c2578191031a198416b90bb03ea02d42a782f1041a03242c98ac68cc3063416c893309b1197e144873e8c6f0a3c7ef45bb8b763cda2b8c45f0bfe127425785708c4b131c13545719fea170a26cc5e709b2138433287790e9e18943a787790cbe1ce427086610e663c4c31b87490eca16d42b8866585e21d122b8c74f0ef212ac25281ff043615842b88cd08cc305ec13d82f10e8a15d610d85751a79197e17984e08c4b363405487730c4a149c30c86728c4b18943938d9f1e361d041e58d1d0eb5194e2a290ba8c9b0b64499453385da14ca31bc49d095e3c4c2e1461d85e209c2309c7390ee605fc3a74603831e064455f82b8807f0ecc01f45f98502372a2f1c17b1f6516ee34985819a5a34a42c0458582fe11342c285af9b3a426a2d6c73303021dca2c2c44d1f91160e23482528b033d4c80f8d3a8ad734cc784456988d2113423f455d88ce181a0f1c1e3199514c622f883c8a530bfc38785e289c71d3c3a0821d0ef10e7e175839e8217113408544d78ab614a4102820317b10e7e24e84af09ae179c15584890b7e138c298830f0c2615ec290800906aa179c255818d15b22bb457f81df03c229e459e8f4100ca0e2c1cf8b35163e155627387ce8a63135c155830f09c6122424e84af09ae179c2df84ab0c2215442aa8531109e16342abc52115fd155624e84af0bce16fc2908b3c8a63127425785e70b7e0634297853115b2078457f44e38912127425784d70bce16fc25584e315fe2d342aa86110aa21f4c2c68b3c8aab122424e84af09ae179c2df84e30f662d3400486130a220a1482e41e58afe181a0f1c55503ca078c64b4555976207845d9453786c63a4a299c18f03220b2c15c45318ff216cc42745218efe16cc3a4451d85ae02da289c4ab093a347416b854f2175142617184ff981a353c3be44e18bce13821d5c3ab0605138e3e385b30fad138616d8d6c89bf0a9413344d985d6))))) (q (q (q (ReplayFast.packedGroup 6 0x8e208fc00704410476003821e821b001c08e410b800e043206ac007040d02ae00381fc8137001c0eb4091800e06ca035c0070351019e003811e808b001c0d6403d800e0512014c007005100ee0338e80806316942fd4025886605d200dc5670cf1004e0b38852800f006c23e8031000e1cfc04d8013004a0ebc7e04025893a00c4257873f008a16fc01280070036004c3a4852104ee197c65f40258e7e026c3a7402185ce3502009c09b0e9e026c06a81db0026063c01290a50efe065c17a84670422156c30387271a660244085401b80761dcc39f800708b2026c06a81db09c606c40038f2b0e7e026c06a81db09c60644252873f000e026c22c8479090a03540ed84af0ba6138c2bd8031093a004c0c7801b004a0634010905d038a3dac1bd83551a9216f405b838b05020bcc07c85211f4208442c9806b015632b46518cab192212fc01e81ec815707840018ced196e341c27887ce80d706346058bfd17fe1554603403b800e1cfc009801b031a1dcc22c8479033200ec0af8485036a01ac0e28f6b050202aa035c15f093a12bc73f873f006200840df8e7b0b2e42ec7d2838b00d602463bf85b10ec901ae0c68c971962330c3128b7a8077127401884af0e7e001c16985bf05ae06640db847908b2004c00d818d090a00ec0358157015602440e285970e8214840f1406b893a12bc16985bf0a42300a01dc459000e11e4242849d006212bc16985bf054a06642bd8013031e00940c6802101d22f54035838b038608f41cc8fa10a42084464b8cb11996330c2ca803b0982331c0f6c4e70a6d070e22c847905560a9401284af088a10041f041b788b206c60d882a502be053c0dac01b031a070c0e085111d5106c623c818d02ea3efc0a381c083331cfc0038031013611e422c81498c2a1212018c73f0026006c0c682db09b206640188571038606c40e0403189b236340a480130042150c05b40078e7e026c24e84af006206d400381ed033201142df81f90a42335467082fb0e9d0646288841e800f06d4018873f013607e40db818d0382026c25284af0322066430b84590826174c1368269000e126a0fcc73f00620a240f6c09b036f1d3c399817b0e7106d639f809b09b2185424e84ab09ae13642a881b5199e12ac252856f0ef215fc66941b589ae1cfc04d84e280631cfc04d84ab093a00c426b84d90aa218540c68c7d18b231140f080d480631cfc0188199004a063471281b50382071485985971ff106d601281991c4a004c00d818d0502070c0d8c5110121066616d845f0292127425780211e22170c8028fa480631cfc0cc82810061066639f809b093a12bc2df81b10a4206620d8c8070f5a1fec15e827720be11d42dd86931a3e1f84696855b06423d4a0ccc09b0956063462a8c85188203540f081db058e31e42f880650e42065c82e869b21421d3a04dc49d073e052425784d703320a2c2df81db01aa026c2908cd48137127425785bf073e0c1c2ab809a83330e7c16590bb031a3f9a0cbc2e30e9d039610b81cd05be03920a8c57d0d25039637a85671a7d03160e682088157004c012841701f1026e16b8d6c81031734000407f9eee1c546948da680f7114403cc68119f901ae22c80130042057c28e8bd480c30394222404585a618da01cc44d072500c61698fde805f06847b64001806231d40178c6906c6315c0008c4c805718e40ba400180022dac0178c69006600c463a84b903550006000800318ae31340158c43031a00c463a84e7005e31a42c78bd3008a1c2c5d58c71178a027c7ba81f300e239641d08238800300c463a8c4d09ce315c0178c690972162c28290ef0dde2f146d0806d00722eac04f8ba300023a541a04045806231d4273802f18d212e413e858f0dda2f4c0fc8baa8063313403c806b006201845b5802f18d213440228c3d18e20dfc03d8bf300fe054418880950a2e320c03684f5018a2f145e58c7e80f701845b58df103da09b2018c06116d600c4626406b80f601ac621807f80c22dac6f8826c80f7313403c806116d606fc0178c6909a230fc1ab8c7080c331340178c6900c2318403d835b18e2315c0158c4309a23d7203dcc4d00f201ec60a806118c2313402e802f18d200cc0f681bb17e604ac62b807f0c5a18ac6d08577018a13846418c7f19422ebc5d583cf000501ee0308c61189a1bec638807b00d6310c26881bb18ae138463f84f5175e145c344800280f7313403c866d1cbe199c6d08c4d00c231840178c6903da06ec5f980c5190632843098baa80c3313402e802f18d200cc561806b188601ec03086670cda368472f86af00fe049c09b813117e6305406f86fb0cc631c46418e111c2e130c2358de31d0e0e0c22783e314bd01ee017836518d10186626805d005e31a40198f3d00c231c403d86fb182901ee626805d005e31a40198d6f036e06c42768de303fe31fc742838f0005018673b8c4c806306f403c402f80f600bc1bd8b6a805f00bc0188e7b18e900c66268081006200bc0308c430496347471f40818dfa01e60308c42806301ec1aa802f0a0201e46308c4d039202ac6218ee9006101ee0358080805f315c04d8c4309ba377404d8c4300f62fcc5b5802f033231c48878b6b189a017463a81ab096a01f4001862b0aee1edc7728c7f03fe13f40cb419996d6313403d8c7517e600bc1b08bf90356) (q (ReplayFast.packedGroup 6 0x1e8c2248467062a0c6c12983ed0dba03a407586bf0f360fac2d58622842b0854868877b078a1d8210ac3a105f208541d742f98e7605f439a421f83860d4c23382f910121e540c08317105a112c10f431788ce210c22e818106de0fb217cc1c306a6119c78780e90ea20fc40c087348477014417c86290cf9087e13d823a8387070c1a981b50ede0d0418b80e908ce055410f8766862f3c3c404863f08ba0c5c41641c386a60bdc23381c306360c641f183fb1e1e210c2248bcf0c2e2b121fdc46701d20fc63b383ed862a0c6c22486ff04a50f8e1a981b502fe1dbc1a0c73b1e460bd41f183410e8d0f8e787878086830c5418d80e90ece1d8422483410de90f3e5bf867c86630af42da833105fd0ebe18d831902aa11a45e743a188f63a841778d8d1e1e0e7e0038174840f11a40aa82070ecd0dde18d831902aa11a40be8bce86c30f7c08c80f1091906d60da835306570cac3ae435383861dd2195c3bd0ec108560e18215107e113c4134317877a20da10ac4490896208a0dac1b5042a1e0418b844d07c50c5e0e1884d0386306c3fb8221107d05c617a809102e108862288220842b08540da421f862a0c6c18c8449043d085622e8d4d1e1e03a418b83e306c2085422482e706a50c5e0e18315062e20fc3fb85b507c606dc19581f886a71e8c06a87de836b06d40e1879307c6112c3c5844d0f2a0fd41d7878705334344258423b86360c6423f823b0db60a6434641b5836a1d9a1a8c44d0b5e362a11dc31b0632080414f8bce847317341d041b583861dd41fa81c3062a0c5c0da823b162a106c1ba8239149d08ee1fa81c30476106a11cc351047108ee0da844908da0c5c11d835108fe0c5418d83170db61b7436386bf07f604ac1f6435188920c5418d8317025e04cc1a8823e86830d04393423b86da0dec52941b5889206d211cc1c3062a0c5c55b82391565009617780250c7d08e61b6841a84131b7435f820883fb03ac1a941c386ee070c11c823b08a207f43078849031e0f3a11dc1fd06ee183c11c83e3109208ec1cf43e3836a0a7c1b041fd847207f420f885106ed070e11c883b038608543d143cf842a1eba0e1c18f0386200a1d0c2790bbd0e7e0c787a686fb140c2ee41b586360c5c18c846d036908e61be837708ee1d743b38455031e121439d860f02aa08e43c0437d86ee11dc0fe837d08b23df43bd4209862a0c6c104437783861d421b5cd3b076a3d4a132c28504d9070e0e1826507861d82198c69103f1070e1ad81c306621dea1a9c5b503f10cc6198860b0f010cc622c848508ee26ec1a98848838711640e181fd062a0c5c414882d05c60d8430585e71b1a3c3c3398825047a123c23b844507fe33a2132c1fd0ead065e16b8daf015a057c0588196848b0ccc198800d1935088618a831b181a16dc6f441c383860884209873502f63cac39d422184ca0e2c1a98847073e0884424860b03fa107c18a8f131e1e389c3f9814f04ee336a0e1c1c3048a104c5a08376848b09140e182e304ca0c5418d836b0f561e143d18c1d0c1609ec2278799057e23cc17f85ab215d0dae0fe82bb9e56107a122c1c303fa107c1228f2b0f5d09160fe841f0386088479587a2843f32941f641c388ea05541718265071607f418a831b09220c6410f8459079e1a340e186930d7a1c9c3288d3b1ea609141f680e917aa057c76e82bb0602169c624424587421e3210fc1fd08ea05541718265062a0c6c18b8319043e0f3c34681c3048a1a4c35986bd0e4e1df47b287ef0fca0fac1f685d502560daa1e7c38b03fa0c5422784531082210c3058673214631aa10fc1fd08ea0554132838b062a0c6c18c821f0d261a3422784531082210c13d860b0ce6428c66d82810f7d087e1718265043e113c2298841108609ec60e82ff057e1f4210fc47502aa0b8c132831b06321a340e187150e4e3d941e7884104f6087c17f8843057e30743e843cf86320c6c0aa868d0d7a116418a840c875f0d4c3c743a188260e7e1a9883a84cb15ec1c58264872b1a1c199437d87920efc409437786a61e9a1b8c45905ae36bc003815e86a70b8c1b041fd88220d4c0fe873b0f021dbc11382dd06c10dbe07480eb1f221ff21b0c31b062e173466f846d20210c4630d831086a70d4c1adc2210ecd0d4e0fe873b031e1d421a8c6c906831afc1f6432b8d8e1af2190c5270cf909160aa831b06320912188c72719bd0c1e13d82fb85823cda156c27b1acd09f6229852d072509ae2d88ffe84cb1d843ae83bf0ef509363469008848b10c40b5423b82aa20ec11cc475040d088618a831b0b6211446f48f76843f0b047e485d71e6d06d630d81b483fb104420b81fd042a1e3a103c451040d0856237831b062e173410883f883fb10443b7846f03fa08466cc872919f908262d8845107d5081e18a831b063216c42a986ce83fb0c6c18b80ff07f506d636481b483f70b2470741f987e2109c1f9413b84f604ec19585de83db02440bc41e58b5617920f1c2290502068c7e8802883af073c153822f03ee35ac025802883870c6418d861a836f109c21281b58b9a0fe20d9cc0d00b61c7c21686c304a506c623c810d02e906b615f90d283530b6c85a4199855a085201cc6931a520b8c23381e50071001e0038264832f001c2204191800e0d4a0c7c007072900560038014831b001c7574145800e) (ReplayFast.packedGroup 6 0xb8c3be424780a6091a033c0ad00cd07b617a81ec836703ac0d940678162019a0cfc1cf033d13060218530833f0b5c0cf44b5839e358c2608ff109691306147819d010a070225fc6e50d363c72213c0ad084d12f616b81cf05e20dc425e861911e619cc2a585c2897b1514326867d09b6170a25bc22f0cdd12d6056802887bf0b5c21a83df060a057c05880f882ef23cc33e85450c31046623d82f502ee05d408c809087e3347478890871e460b74792811108f60fc41b08d4d1de610d4056802900ea17dc6e844af878a21f2255c87302fa216224ecf2b093a347425483bd10fa05f464744a990c205f443d449d8a461272252c4150bc112767958437093705fc68e84ac886f347424940a7815a029c21b83048927237c1de88e084470b5c111425d84620972248c019001a03e2247c12b1809123630589ba891716d42f2448785ea089a0f3cd9f03cd0cc613a80eb066111062fe8f86886308bc1384427816200a2212c54b0a7a00f220dc5b501d60902206c2f10419100617a81cf05ae0fc401581710122042c7f581768057041c076802a87f7126477043f185ae41fa1f6cd7b18190116234804487c70bbc6c443cf858e0c5a1cfc2c708ce0c5a1b8c5e91b99065e22c8196811f023c7474353811e187a184c2d707250a6e76e862117a908b60489022832309e433f40af845a174a022c465131100e60c8803906e202bc01c830911ca24441cf88d50b6a09dc78780e905c20a6c48d82bd03220d4c393872f0d061a6c12181ad032622bc44c838d00890d4e18488e505c20a6c1a9891a853706440578c1d115e182c18488e5073e235422b85e71e1e363416d88f30ce6267c07480a90b56134c29380a10b8609dc018829b042e0bc446140398612239405781910072219c0bd832b11010ebe23c8e46873f064478980af03220b5418488e50072219c0bd83931101098e22990d4815f2474057819104c60dc65a0888084c7098c48e80af03223c4c46a85b30612239413b845905820b5c022815f122203a4606871b0d0a090c0c9838d1131098e45784750612239448e80af03223c4c46a827705c624443fa8c0d0cba085c38a85c71132230c694828905e23b6c69d40af83220c244728867007205ec440827b05c611e4179826302ea0dc44578393055202bc461890908e20e7c47f829d0e2a34a47398606873f00e418488e510ce05ec440819105e6098c23c8175022e09ec1bb88d51fc60dc445780af118602441c982a905c60a5c48d81c317aa1d0c02884a9074d02be18488e50582085c057439388b202ec0af804903610dde22c82d31f2202ec07b81b086df14bc33841b185e606c404f826286b70bac77e43539afa24220c8c91900720644461830911ca05fc0c0888110ce0d4c06a891c86a700e4484818110ce0b8c233844d06a623546c587151a5234e430388990b8e156c1448f1686a7306c1a941919232119c01c830911ca05fc0c0888110ce064445781cd042e3c9c05c8f21121102be38b80af0d25064668e88ff077a2422057cd290dea242201cc03908e2242201cc039110202bc48c819106570bcc11342f985c6086c6908754832300e444080af1232116417c88af05ae36bc0af80b1015a0bcc0c842f98656219c01c8881015e24640c788e508f2242419d88c3090e1a7406682f8865700e444080af1682246217cc039110202bc48c8459028a23540c788e505c6247427f8910815f02bc48d83c5121102be48482f9015e1124488431b852609b2057c31b0656239445789090676230c17182bf015e0d4e1de88fe815f0c6c19588e5007222041a98f0f01da36347988171015e042a1a9c867068309ec100433b85c60afc37a82171a410cae01c904511010c6e48e831b21ae239217cc3bd05f10c6e4888317058a122446a43178d52367412942f99a3a23fa01cc0391186020c484403980720be483088af062e0c6c46a9061115e0b0c817832a85f300e448e9061115e0be418bc91b043a0c5c47242f9915e0c6c46a82c705f20cae47282770b750be646a83151232113417c431b913208de1148281046d0c66035820c807311d4174803911aa0c5c47282bd06021a4c69486070ab634b480e8f52862f3a7444c43158c220cea17ccd8b1a660c5201cc47505d200e448c8f1310ce0be448e85e705e21b2c457831711ca3e0c13d82bf0d26410468f84931a5202e42ad80fb0c0a171c6b843178c1e40c217cc2e904762394800869305e208a476c82731ace244201cc039123a179c18b823b11ca0ba417c900e862f1b2c45742f98d321b0c874891080730be448d823b11ca00e480042f9811e11340ff847505d21dac2bd82f911ca0e4c7ff9001097a1a4c6968d291ea61814303859f09d20ed437442f985d2427417c8dd0862b235434a905f11ca0c2616682eb06120a1444c42f98b8e03ec214402785d609fc013423b84fe4092110c17b20bd087e177847b073e3a820bcc47b00ce05e2104c53321b1081e16d823b1e1a0f3c2984087810e36340e1c0af016600a20dac4cd099619f2047c1b506a6070c3b7808f0e6a081c39d8f8d06b61d42047c76f011e11341bb873b08f60bbc7f1876704421d2c055832a811f023c0c08750811f023c22684670411023e0478802842b1b3423f4209841211fa0e1c1b50ede070c1a9821f0f020e8417c82150f0a))) (q (q (ReplayFast.packedGroup 6 0x112c220432d8b9a0cb218cce3520b603e20ebc1d706e2150418c41d7839e0bcc16b8d6b147a02b415c820b019e075a298c101174d14862e6867e895303a407d8024832317340c841fb9e6238d4787410183f62184080847d030e12a40c08e2b000e07ec290845f05b636347d290c503aa14f471245218302435c48244a9830e07ec46f4187860a3cac0c381fb0951061e0fd88610a620e840fd81870a4114c6080902f020207ec003818713c2259c2a88530830f061c48245518dba34cc36d89e112ce3c2481f827f13a907ee79581fa8a6f0afc29b454f857e0af4451453788ce0b8c1a0451d890642b20fdc0ef060a07ec0be84ac83f707ec003844b0a6e153c43b846710e20b8c28e454f820214dc36e8d33205e001c844454b8172413229ec2f11c1d14de08085810db50c2e2b6830a8a4b0afc4b044c19b7203e20f2c1e50cf910a677b8f7a83f7119c225847e828314946c541018282040479584a883a33c3c2f382cd05d607ec6dc8e24828307440a083bd090624d20e8c10102fa05042418f2b077a257a0c3c2c708ce0c5c47e4101830e04040e889f1078a27ca0e8c1d10892289c1e284c083a30b9c3af82e7145215846e94187820205040c381d10b5a27d20e8c1870202050479585ad1456020c4c34187820205040c389f108ca11342f6847f0db61b746968d291a6607448148f651e1203ec2e3842913c9061e795814102020b9c22681870ebe26120c3c2e7089a020c4aa85312196427436e85c701f634cc2148f09141904060a08537030e0ef40808483139514de1de8007115507466998f2b09120742185c5070b35061e1de8141059e112c79584ad060a22fc1728dd30c1a0c2c0c3441b84f6106a111c28f0445031610c80c483f70bac0fd4533857e348a298c17d0ad1130e0c084c28a5f001c01c43a9839e3dea190c2f10bf10ade23883a885630ac415b42d985b215142ff41e98b560c840f4449d889a1272290c0071151147615f8340893b0b041a041418282124c24e818110c112760a088fb000e124c24e88bc82830ef424981410302218a27fc275057a08020a0c44b077a124c00388bf028222ac16f82bf08ce3752260c44b089228ba183c69b060d127619d88a888430b7c10b900e87970afc21042cb8d363dfa11dc90d0ac222fa0a0c8bf042e22aa025c1af009e012c298410380821302003c007028232bc08181410406001c0a0849d1e560bb47e984ac8207001c0a08a39000e050411d800702820b2c08187b91bf23892165c007093a0e8426c806708ca11fc36e8d33078a13fa102cf09110d061e445856711290506003814105d641620a0c007194e001c24482cb000e183426c849d0b82119c702847f02821b6c36e8d291a663cac1e58601030e3cec28e820518a9147642c88c9118206cc45b4187830e221a1e5cdd31a760b9c4394141a196050446442cb8596347444e83cb112513fe46c8d8b124513f64918d3d110d0b2e00382cb179113b61e288be884b179c339845f0849123e2478c24884b00c421244e38abe250a26ec4331cd912f62a6854f1ad107464ba8f0912d9072603681c881a341dc06880f8814f0744053443988fe15f436d44359e760304470411f88b6047a211c2e304010ee643c83c110f90c1618283c5077a240a182c90d079623ea17dcd3307e1091e45c8ddb11c107d648783bd1209074e7028c5e83570b5c0af40e18a7a038433e41a78246046c01440f19c86282c2d88a08800f347485b8437000e127423e8f870dca1a6c07884bd09ba42dc7c386e50d361b6c69486f520be2342078c00708fa05dc21b849d1a3a42dc19685c708be0b5c0af830501e2093c213812304d9061e43f8c0d10e905a647e83bd120d03be647886080c70b5c15c81d3039e15e202ac8e311d63034465400780aa001c23e86171a3a421c24e80631e4a119c23f86db0dba34b46948d3307e23d9481485c701f6138c141826c80ab001c68e841508fa185c24e8e2b00aa1b2c2714055a10e3fec233847f0dba34cc1f886db1a5234ec69690290dca1a6c23e8617086a01541ba800509262db409883b505f6243a02acc731a760ee447090d7121d001e23e8617093a138c02a800700ea03bc2138ef280ab11f4211800706aa11f430b836d06ea0dcc02a85c11c0a33d46868ba1097200cc65e81ab19a90156003849d1a3a421c05c843500ea0d8421382f3000e0dd41b68169034e03dc02a4169893a347484380b9086a0d84003807505ae061c0b4816308723e4a0b4c49d1a3a421c05c843506c2001c03a818705ae091c0fa4007817211f430b8d1d210e1274003843502d2138e2e084fe886b119c23f86db0dba34b46998f5307e321fc43b8f77110d05a624e83f0800f001c031c47d0845001e23e8617000e018a033c863121e23440d9890680c7170428e40078172347485b84fd00ce02c4056835508fa185c16b849d07ea001c0af8063086a10cc2fb4067893a03ec033816880c71274271811909d9001e003811d18e6305c0368b6d189e13cc7088e0b0d62318c319824b00c6311228ec49d09ff381464244fd9a3a42dc05c849d060a10d42198f2b09da171c20780fb02d305a443b84f1a1ae221a276c46708fe1b6c6c282e9065a21da274c22904e1138e19690cb1171137682f88b689b31134224891689af17442e78e188987) (ReplayFast.packedGroup 6 0x5e20adc11d02b51106493892b00fe24b221cc303062f0fd45d343038912011216fc2df08920ff418142df85ca3cec060823b148507ae492892d073e24aa022c03903d610e41d080450a5e0b7c0bf8316887301142494435914a0f3c47141eb808a0e84010843505be424c080887b000e0b4c07a815b0152425c43f81eb10e110d644382df9e220402022c0390042123c02283a118360b7a1d5c0c1121d0c5e26c84690c0642140608907062e243a16fc0070755011602283a1086a112416f44358106285216fc2e5086901161d08021091e0b7c4c784491312011421c42df891e306c25782df089221fa16fc007211a110416f44af92fa112417384af091e374a257c56712f512ae22684491321123e60d8fb68607020c51942df85be403c181827b1249116e257888487fb0f1448343a1916e0096012852307410fe6289909a8743009401083a1117205fc60d896f077a25c21d0c3a121ae22e21d0c8c91e220092013d0d10a61009645b8021004a12ac4398469004e085e12988c0804f1b6c0138872826f112c0f140258a62347445088b9057e085a010c021004a04dc45b8d731171061e27688c6826f04dc10f8025116d04de0128021117100960c383a10042232c01287d9111900960c3802511b204dc1d0802111963e3401c8463114607342b08562804b0e840c3802111963e3401c82ef059a234c22485cd1faa1c9c39486bf1b323e2407d802502ea3ab407484330bf23e8c86888da8743061c01088cb05de0b342988d9708ba0d06368863f1c6a124471942d5803e389209bc219114504c6247813702622fba096cb5f170604b45ad41878aca061a15bc2b707f1061e010818705aa11f41d0841c85ab21740c3853105ce119c16a8f2b0072238c47085cd1faa112439490cb078a36644748f15200a04a4164c5ab1a69061e10f8f2b0a621174173803911d63e4447180e90fcd05ce0b98186843f0b2423e8531083a05ce22e863f043e058205ac4490681008601088b7004205cc17b847d1e22085c29882bf016a228210bc46705c621640c08341089223020b9c0211192435c0c0856510b102d605a845a804305cc01088d1042e216c13d853107fa0cec451852f1ad216ac2cf4173804205cc1fe88d1042f3cac01c821711463474232c3bd119d085e0e682170b9a41d42fa41738042435c46d402182e63c4417b802108fa119422d853088cb02d429840218756060442b8863191607342328567077a008443080b91e3e02aa1d5c3ab089212f21d5c2df0756085c3af88aa897b241c19d88ac8757119c6ea83ab057e215a05ac545016a3eb47e284bc88b7116c2a685c883c7426c82986da82e7078c00380390ad2306c0b9828f03ea183603f88968ad315a486b81811a3a03ba2b4c0070072118c43681810a6202d426c83ab0ad2151c7e2889e83c7078c2b2cd4d093b10cc6a3426b842e22b20f1c2f705be1594226826b0302218c64588650b620ef440a88611a6e02ac2ac801903c509ae16f826b042e322c24e88aa84d71134135890710ca1276232849c8acb421416f890f10da11940c084d90681158e83a802082e703d47798f91016202b4219810b02e640e40a943fd8302216a153c5b30bbe1c1438386c71a660ff2047c5630aca023a084c10920b5039e15380e68c03284467045ff8b9a337c13d866889bf0a9c26f45f785d217da2e4c2d51b4516fe0b58d2d0d2643622a4c2771359047e2a4811e8397012c0e5442985e210a2025c2db08be37ec025459f8b9a19a47ea40dd82aa34a43458f650b92037229fc53f0b8514d614180db8452036a0c5c45f1a9a19cc06188f2831306240c5868a803721a42df801a87d711b42e68d5b1b361aa21d7c2e90fcd07c62d982c500f107460f881d0872f115c307848487070e0c238815505d20c4200dc01b10b909361eb824c86270c4c66f401b8b3e21a400d8861075e0e5c1f5842f9e5600e21f5c07f10c90ebe43683af072f219422782e307d60e5c43643eb88b2182c78788f301d216ac69a8e0d00710e5e22984590b623ddc03f871b0e3a00e436086b50822178419383eb03f210bc0748bd502be02a416b83970a6a215a2fec1550cad17c60e6821708ea17c22fdccdf0e46411a1beccfd0b9a1ca4313837c8bf316c46ae4311889e0c422fbc44f07c917c62b380c100410b2e69e82bd04ee0b2a2edc27707950b2e165872e8037006c43485bf8b5a167a2ddc2851ab116b630884a6803721a400d85ad10d216ec00d45bd8dea218a2ddc5bb10b2020c43145bb8612214a00dc869003616ec43041d5855207547d245bb90ba215c2de82e30b7e337c01c88550b763cac42945bf8e4e34cc14e886c8b7b121c42988550b771604349905f046e216a188c3d70621006e434859f0b76216442e801b0886215a00dc01b075e21b200dc857042e214c00d88628b77253c49d894106762552221c453088516be7de8d388b3f21ac2cf88608b5b065c83088528b4f0bc41b845a58a7a0a4a25bc1cf05e212da2cfc3bf10c5162e42c821b10b9138e2b084e28887085c16f84428afb40fc4944017a18a005c09243ab84f60eaa2b8c55f11f50796280859703c90c36164830c8adf04740b1456d84d208bc09241d785e60b5c0e781d683db04340f645698436248a2abc2811fc915560ea853c8aa7067c04883a88aa3)) (q (ReplayFast.packedGroup 6 0xd444a34249903a24fa116cd1d00b5033e06780c882231144088420184f2122a0f5c4510bf1077616b8424821f03d40874027824e009a0b9c2cd02e506562368f1481df03bc00d4189824e03220c1c233087105c60938530806317a4018416d85560ac2085c3510071039e07388b2820b144c1e840d5879e236a02dc52300b50236313848a80b7023402d8492817b0d9c59f405b81aa016c05e40d580b6023445440bd877a22aa02dc0bd01aa112c012805b077a234205ec0bd01aa015401288750aa2417a05ec05501aa02f41e384a481bb119c21140d581aa023485b802500b6233a06ac08d00aa21ea02dc2bf05c205fc02d40bd80720154233808d004a42dc196817f10ea023e295887e811b0154047808d08ce02f443b86db1a5a34a48148f6501f6171c0f5888e817f0a240e340bd84a6238a047c08f011a015443888ad08d20b841298025097e228a047c10b057e0234012817107ea023c05e8583120d02f6372869b03063cda047c127004a023c05e80d50d2502f6234802504a602f2047c6db0dbe1b9434d808f017b417c469408f88d20b84696816d1a5215741db90c902aa0afc0c480bd017e0c0479b8d1b08921a341ed83d9020a191c1a9808f0652065482f80dd0bae17640ee84c882e300e468986db07a208020aec80507a1042e0468055004a119c43a905f0d321b0c129887e811b015404688a502fe21c2046c10b00aa0094233815d11962384161817111d608b447183c10bc202340748069047d02361e085e1011a08fe20a8038811b30341e085e1011a1c54363844d02aa09341d682891f8608fa0b8c02500aa11f47878d8d009603b40e1838d21c505760b8810b80aa05740bf810a845b0154845415d82ba06a647483c511c105c602a887682bb01540bf845a822316dc6068de707e5042e4378f9d0771039e1e288aa81ab34b4694836a80b711a4332405580aa016c06a80e7115a23f4460891705ce0c4c21740e781ce035606a805b0042015448388c1122e1bd42b5872681ab016c0108055115a241c46086f50e5e1a6c1e2891521a2176c471405b80aa00ac0b4405580aa0354085842f07ae008423381f50a560b141f5805b0952124a085c05501cf06a479340d580aa1e4401c80d508ce039c2e6852b09260b340fa8d830cfd039e012846511a1015602a8f250056418c22e8f23054a05840e1807500da057c0888f8d01ce0084012847d0b82185c2da8cbd1a0630dc5d084f3029e0d7c7058ce080ab039c015802108ba119c224802500720f5c2da852b00aa18fc074805b1a6a0b9c464405580aa402c45c41078476159c2af88c681cf10bc0738f0f01d200ac0108449020e43440a98186820f054c45c40e780560084233852a805705740158107045a042a015c2f502e205d4076802b0876039a10fc4bd11c5080640e88d283d70a24136415385ce0f9206dc6e10de9009601180250892036c298815302f321940be887e82a7036c119843902f22e9a06dc447004b036c01280230a62033e11984391f6e13b40678f1e804b159460d80250959036e06d8523043d036e2918023046610e464a90ac804b008c0b28153091e009429840458b6201e2012c02302a6009407a817f046623ac47188a5058e16c403c828301b6043c0224153804a08cc23e852308720bb413f834d06190096012802302ca123c7888530804b008c7888233087232540be8854804708cc01180210606118c1b080250956080423f402586c2136411980c9004600941818153050608a41b0846308fe1b940f5869b197210842d585851169054e0648447046603241468023004a0b9418183f508fa03d40a98419011a1022100c6db1a523f54012410f85a60a3c12480530195008e087802304020d842784249851e0b4c11482a10aaa3fcc0d180288403008c08780c906c23acc124898082a742a40a940238192080423480c906c214dc011420186c210d429d844705c20afc234847f003b080400e86da8a7711a40648a1b004711fc36d8d2d05d2374481485c701f6008a29bc44d0892278a24bc2291c6d10d675980c8881303d416982290506405a1b0cf1101910d36812861683d710d4475410f819208a408782831c6d032629880c905a208cc21c81cf0812151c51e853c8277374c6e88f3b05464272064c531019204ec1a68361046610e40f5846908fe1b6c6968d29205214ec7b2434d889a11244ad413b881208cc2b08438819304ec80182330872032460c80e9069a08dc330434d88d209ec1a680fb05d214dc6e840c982761224204823308720b4c60c85630892286c50b85e7200a047c17882290b72093c24b80c88ac70ba41198439213a374429dc0fb0a6f171c1cfc2f109d109264b1839f12f904ee09d8489089a119c23f86dd1a660d8486b8963058e1aa44be413b86c2122460c80e905a6102411984390a6e1124255897d12d2401413d82bf0b56093c124853b0d2e192c31382f1027514de244840906c208cc21c8561130214dc4b54561823e0b4c80285b900d63064124824f203213b224bc5d11b95047e24a8497023d15366fc902089db11742ac814488132e9c119843905e213b419084090aad095e114853d00a6095a098cdad1d8904b6098812c89db37bc44e44af998a2f7a1fec3fd12290d8618b8233087200e4080817985ea0d8468a80912046) (ReplayFast.packedGroup 6 0x21cc43e86f50e4e34cc6068178819f1134067885901b6218a067c18310b5033602a8021004e02d642e842f0322008a02ac0271f6e0072013c523086e016a011c02308fa009c02a80cd00ce033c05a841c819f03340108233019e21b41028170819f08b40fa40cd803a221c0be852310d90156475802788fa009c7f690d100b60d3420e40279e1e03a416d8f3108ce01540138119007202d442e81711a3a401406788a50b56232c2e682790586032611c87050e0e34a43418e510c0902d6200805a804f007478780e908be21dc4718fb705d2009a02ac8b900aa10bc45c8055004223840b9885d045a0ef446f405585ce007478780e908be238c7db80278892016c00382d9059200e2011c1a90046019c2918ba68047148c00e84b102fa116a00ec01d05c6119c01180c902e2033410180550312153c05a88d2803b007402a80c90312049c23e88cb00ce107200ec023019205c4066820300aa06242338875004e232c2a788d305d2008c224801d04a5009e064818900aa234c02a80c90312008c0b882031146009c06a40cd80aa03240c480dd11b101560648055019a119c1718136819b015406484c3019a05c423386970c4e09d415e8d1f0ab6150c4dd81e50b310336064846700aa130c34c86c304a61a4c6948915205a241a02ac1e9019a015406480270312039c443806707c6243c01c82731c0a0402073c0c9019a015401180271d3a227a02ac0cd019201540338127174d0156066810508ce032402a825307f9015607382c30dba1a0c36d8d2904f2008c085813b10fe221407585b500a904ee01183c51d3a2272085c87d1d3a2252082c1b3019103360f480cc820317342ef87050e1a34a436386c30da6426c1d881b6819b23ac06481a902e20b6c80285ab1376008c10184670312042c08288e30072094c7fd812108f61b7c06686270202223a085c189030e0eaa082c02310ee238c17484490275040e8018876820316ac02581010b8e177c2ee82730a0208d2080c2f104e209b40f68273020607940e240cb81ea0a0c06580530a7903860e782f106e201ac28d40dd878a2342064c0dd01c20324181886d06523c2486b80390e2a21740338d2d1a52214c7a98d3b076a218a070c0dd0046016c1968401020a0384759810110e90386011805b080211f430b832d08c6016c26c847f0db62b1c070410581ba008c02d8401065a0c34080c2e909b2078a06ec0dd0606179c011805b065a10041c480e10db642dc7c340e1804634a43658cfd10e9037606e80e1065a00e4431810121a20f1443540e188ce0384432886308920f441eb85cd03c61b6c14f86c7056d0386011805b0802041206ec0e1065a217443282bd04ee112406e40e1821608cc18082db08be008c02d854505b203840e7864d206a3ca40d085a70079042e23e861902160cb4297885d10c621ac42b82bd1a4504160ae822d10ca0414429415da16e426c36d8d2902ba016c67e885282bb008c17681cf1b66148c429410b91e608cc794810b00b60c02085c023039e0bc40ee40559ca235f2011c10b02ba119c08580550046008410a84c30d321b0c10b421580aa22e2085c10b07ea085410f852300aa008c01090450499087e10a85230961085610f821500aa0884123805a843f0154182822d10b10856011802100aa0922085c055065a216202ac055021605760ae802282e705c416d90050b560aaa085c05500460084233810b0a5e05cc129821e82e71b6c3728d290d361bd426188e082bb049c0b880210466081209bc4d909fd042e119828f0755015602a813700460084033810a826f01540118021051a057409b822d10c904de02a802300420a340ae816880ab008c10a80550072019e7c6817280ab085402a822d053221b202ac023042a0b9c182813700aa019a09bcfed026d08560118215051b14bc14642158046008410a828d05de08b4180c81d10b90bbe12381f4851b015442b885d0676218a123c023004208cc22f82d90b560eb4787421588ce008c0108305045a2174146886a840b0bbc22e82cd0682365a0c3c0eb06b1008e011818710e507a622684670429061e011818706d6060c429887503d214bc438887d0dea0cec39388771a66009c10241e980460b9c0f48887089a0c046e941e980460dac429818310ea0b9c0c38247004e21c484b81e886d7008c173805b048f14bc0f1844b1a3a21ea0d9cd1d02e104de84381e280cf05c409b88608047008c123822d0306019c1d088c110b206cc46440678106019a123c4d9069a0fe401c4221874223040ae88c880470dac0c390d10046150c33e85ab076e016c17484690442020c1d088c110b222e415e80b48443061c1b585430cfa434401185ab076e016c48382e908d211241298f3b0db61b94696869b048e001411088d0876f14bc7d683ad81d20d641d5c8d3103a238a1b5c34d00720ba485b81e283d307341738fd504f2078c393859f085607a20c3c18708b50b7e32a872d19bd061e16f818686c305fc43a40239a3a008a1acc44907a20f5c1ac435385523bea071c0e301f10d4610e88ac82130a240848113084d0d36080800700b5091e123887683db08bc0f6432d8a5e016a194c85b06a221b2186c351110d0c0e064885a8603159c43e42b187562322155c2790b3d0a3e2318253089216d4767906e851b0af417c424d928a)))) (q (q (q (ReplayFast.packedGroup 6 0x236a02bc07900ae3474246804b00f2363401080851119015e01080570152028c17188db119e0c4c45140a380f2008478780e9082e028a054c0211195028e46788cd11a60b8c193844f0bf5015e0118079032e008402b88d110ea233c469846b05c617f202bc977140a281c1c18a088043148c01040318c7a03b407982ed0c1e024c3718e54804b11b41718eea804300c401080791682015c01285b304ee11bc1708eea804b008c03c82f1004a2d04443802300f20bc401280b4806301e45a08877019a008c03c802105e223ac012c45905b63074246860b03aa00c4479853f0ce5008601085ed0c2a17042d9802504ee3384144860c804b01e401085ed0b8218540788b4110ee00940548a18804b32145a0837d082e1782010c025004201e45a080a3110e3634025808510dd028e01182f1168211641fa82d7039e36bc68e815f020a03a444b82770b6a028c38386830d7e09044d48225089e19bc4c340a38b9a31ea012c02108de009401080bf01460d4421f40a38146008205fc02300f20fd46d78105112e028e237852a804301e45a08021017e28744bf8a191b1a16d405140bf804201e45a080bf13023634025808512b902fe084807881473c3c076802307ea028c0e180bf08de041a05fc2f11fe6044c159823107ce0832051c0791e1e03b416d85e70146008a042c02307ea0a84144810b038602147f9811304ba02fa085c02305420b6c2f380a385e211641fa81d51f4a062c1b880a307c21204222410991c616d41be841711b9008603c8b4108b20b5c68e802102bd041e13980e6820b0bc428d8d61021101e600388d700f2008c1668f070203001c44d40e78b9a0ba475540db800e247c015888305c20a5c68e88b081ab0b8c1044079800e11b403c40238046035478988b701aa3c4c01180db031e18f407480e710ea234c17287e681cf036c06a8f1300463c0446d40db81aa2d0406d80d51e26008c46580dd80fe234a06dc0d51e26008c46d88751196055423782e511a633f439386bf01b6228c2f888d081b73c3c0748d1d119e084c18840d5800e2314291802301aa031416980f504b2033c2d582e708a2007481e8fc881ab001c0628f111241033e0038912818b001c46b408f9e0605d4034c2a51f45008e0118b41000e23140348007011e3f5204ccc0d1225023e39387d5122501a6003802300d223140c788c107d222e2043c46d013101a60118b41000e008c490846d00d201e604388e680d3001c173846d12263c3c074890b0ace17342da86090e4e1ca439586bf1b3219dc6ae8195089e03ec4808ead1a3a434405c88b1018a247a02ac08311dd008e011805500af11b4047402380aa008c13b85b308de0b14295807919fa114c39788fd0d36347446083cb1159015603480cf059a015c02a40cf90ee008c066c8e3015311440f8407b88a607c2034c23300460b1400385ed1422220c003807b12250156011805510e6221443f846d07da1d5202ac055004601a445c863d118203a41d7406980aa008c06681590c7a02a4074846f019e34741628069122a0dbc45640cf858a01a448a908111f9033602a802311c6114447484591b1601a438e80e90cea2f540af80a905ae3d1445281cd0dd5019e0038d8b181a114c5164055800e239c17582911135008e02a802310e611bc033405580aa008c44380b588de0266295891680ab026422c8055004608cc3058c1d1b1a23cc339823d09a6170c2d18461087e14ac1354099800e008c441846f010f001c295891280ab008c02a846d00cf14ac4604055804611b4047805508de00962958914804700940118c3100b60b3402bc61100ad016e003892080470094011808700b6019c50189ff12ea16d41be841713dd019e0128023010e016c4438087004a008c02d8d97015234740aa846d0466248c45a84fd058608643938e0500cd016e22e805b0c7d021e003802500462484003845d0c7e03b468e823300960264500897313fa17342da8cfd06fa1ca44f589a3050e189c0438ff70bb902660038d97015234744418155000e11b4489891f11621d5416182190b6a1c9c033c34303ce167a011c025004618f40748f0100ce27fc4ba85f713e9019e01280231e0218f40748067147628c41df8a3480cf0b9c2da8d35089e120c4e4405b8c1e024c07680f30dc60262011c00712423c3c0748007122623140118900804b009402d801d091a23aa02dcd1d1e8a035c43b80d9117223840838e78804f07342fa402591d63c3c010c0e90041008e22781528043238c43b85f711bd00764738007800e0074011818102fe214c2178317000f008400e802300b6001c01c817f080221fc012807f110d009602d802108020092010c05b1a3a05a4013805b05ae019c0108007007201a4074849d02bd019e011805b000e00e4329805b000e008c17b8d1d216e00e423e87270d7e07d40b48f0f201a05da02ac21b087d009e00e80230936016a012c01d004605fc02d887f000e00e42318f110a560d82011c027004600740668055059a386c13980cf02e205f468e8025016a21d44518067058e00e42e6863b11a5033e0778d1d004a216c05ac2cd1c3609cc05a80670a4200e205ac51d003901560138055019e05c468e8025016a232a067c02710b903360138023019a033c06a80670042064401c40d5803a033c0be818310ea) (ReplayFast.packedGroup 6 0x21478985590316069c1cf416581aa064c17b823300f205920c4c8ef03260154453833b11760bd4042847902ea1734090803881ab020c47c40558106064c47c805501aa059642f850911e1035602a823300cd015646681db0326035443c818900aa22ea06ac2d107260212041c165032603544778879010622ec11b889081ab063c0b282f7010a02d407780d5119a21e405e88f0831f021424680d511ed0596195808481ab0354448410d8b9a00e206ac0d51a3a229c0c9818e81ab03542bd82e3032623e4476827d1b1e006c6a940d5810a035408682f1044e21e2086c2e3032602146c780d5021a03bc7c186931a5235f416d839313050436086808481ab064c23a80d5117615d417c82cb119a09ec15f822901de088c45340d58326418423a82e303260bc411b80d502ca1a4c6968d291b6605ac7b282b31f9503560c9827304ee03544e94193810a0bdc0c980b5083d064e79585e082cb05942f08f3720be0afc4e94191a00600e20c4c8a7032223320a5c2e30312052a0c8c0090d95063e29988ee831709ec160833d00710626139829d08861c5481f88ba830f1be42f9418388da173413d813e80473c4c01141818b1e342a0bfc2e30295056e00f82d309da43140ad417da05a01aa0bcc47100d503ce14180f282e704bc5ac41718932441a071c0e3088905a61c886591e0a02420aec51f0c9e15e20aac133025e2fba0a9cb5b02522d7a0a5c2bf02960bfa076c3b316a9016602c83b3179a0d7c076414f89d20c6a0a6c4111d3d050e0a183630f3d04ae6098b6902562fc20a1c14306ca0d5c5c74143970e0d7c671410d85ee02d207cc10d19bd026604c80f9110a04ec1958922827f0b8c2d7413b827e23642d9813b11d203e4442891508a23ddc38d86c100f221ac837842e827f03e44428377013104ee07c8103110903e604c80f910d604560108413007103f613c811481f304ec1198127027e23a404c863d02b2012407e89230b6609e4174847505d63aac71a80f90b8e10c209fc0fd124604ec0bd8509122903f609d814311d2245405ec0eb0b6a09d40bd82e1057a11d482f865d068a1a5434b8331027e172c07e86830c4e00cc1218201098e02f20a1c35b013104ee44e88d9028608dc09d414391b202640a6817b02850536474848911b1050e789886a8277231c041890c826f333c2c48cc8825b17340ca862f1af1045623685cd054d044e13d86e6821f03fc67e810d8c5e0652085c281092d0426694847300d5041e24a849e820b184432241039e5600e4010818f083903c625b8552809703c4031804b04e603ca07ac0bf010601aa079c229004203d41698f110072168408a826c81e309ec00e40ed8766027a070c4cf09aa167206dc36501b5037633e82db03b2363201fcf1301dd001e003803e81b7001c7a840cb800e1a9a05fc0071189027e00383cc8133001c48f4091800e0f4a03dc007110501ce00388b080d7001c4854063800e21a2029c021007100be03b806f0701006e00d851b005e0b5c05f402f8036146c1788f85005e01ac051823100c500c65b6812b17e900be2a0906880370b5c00d80cb005e038200dc19f0752027c00d810d00e5006e24180310072067c04c83a90a360bc42ab8053003602446b084308037001c00d807b119602a60bd887480f701ec0bd827510f6221c2d985cd04c501ee43b88eb00f6237a029c007090600c401c80990036014c0cb8103103a418443a4053800e007440e88d680630bc40cf83a9013e069c2ab82d70132146c1ef904b1e561854054803120da3db2018c19f0752027c0d382d7039e014c7108075039209842078477006102a600382d705e2067c1d4809f034e155c04c801b039e146c0548a3d03ee0ae40de81bb045e03e409640cb8a82038205fc1cf20ce35aa05ac4591a9a01e2054c4cb1bfd028e2f485eb007902660338223045612d2046c4591f2101a601080391e4a01a47914079804200e4209804a80af35f4397869b0359012e01080390132012c02b80791e56001c2e08a11190a02a40df90e280f3012c30b8057829a3c3a025c0990096001c28088d700f2015c489808d0e35012e04c8f0f036a3cc405a8e9f0096053c051404b8132012c33e85970c31012e04c80b51e5206d428b8f0f00ce012c0a781c08133001c05f80cb0132008401c85c114223cac642828921c5033622e81c300520d4c0b040cb817e0264054c079015102fe30b80999e1e053c787814d004200e40338f0f016a081c0a181cb013202fc418840504d902fe00389bc816b008411f40a9800e170430040a380f2001c66d8b8306ca23d204cc0070a9226ca042c00711e901e600388d704ee239a033c5230045015e00388d701322482011c0210072104c0038057004610040e788d71242220c03382031202114c6c587151a5234ec2ad840c80cf001c01184011106015c49088d711ce0af448f80db1202114c29687c90ab6146a02bc02307120b5c0bb80310c9a136c0704031800e242c48083bf123d008e00380231a3a235c462892100ce1c5469486f51215008e0038f0f01da363421380e911ae23144738913057a09dc2da890b0dea1c9c341824303260e3444d4021804200c4011810f0a6900c601082d30046073c0654021804601e40108057031e18f4074803111b621d41d788d280af02a402b802101ba)) (q (ReplayFast.packedGroup 6 0x3d600e85ab0b66024c45a40b38b5a007203cc115003901b647d80c11179019e7898066804f105c2088027082e1234077402790ca040401c8027020a110467e87271a6601b403f886c80db254c8038938804f040401c85cd08da11e4013895301ea03a403687151a521b1c302819500df0b747e6406d981a02344a4402788f200e42e680ef00fe03e407d8f0302ea02e417a8d1d0276251c49e802712b101a66e781490c6900d600e8f1301de00d4032c17b111d00d64378023803a008c0818035183601e201ac393004602cc1698023006a0a9423c817501be371c16d8e39055201b468e845d0e863cac0324023820601bc00e802308b201a2037c01d06ee04c400e81b1020601bc09880b11e6203bc444889f1126223c446827502fd04c66c6806f01de040c2e08293063e074a037c01d0206079c0379083090e0aec208808f80c600e2037c1e7003a023c098806f08b23e8c0ab806d01de040c14981328263079c00e84591c72057c7dd8fa4811f116423c808e816702cc0d8406f803a2f5406f80bb05520a9423c845904aa363403681e702061d0c6e385c11e5601940778293063e381465f4065874e0e941c28065070e04c402d406d80da01bc1cd8fe117a901b623c8f0302ea01b41528c52826704cc09c813516ad04ce5ba81331801079e184801c83cb2dfc02d41b580ba3bbc270407180e23a9a0a0c5b3028105262868149013105ce0b28b688293143c0bb80cf11f600740da85ed099e132c28684dd08aa052428781770996133c0da84d1099a14346bf81e503d205cc76b85c504c905ce1d3817702e6079c7ed815100da083c11d8cf083d316cc468828b218e349a0f3ccfb0afe33fa0f2c01d092a12642098f55120e00e42e985b10b9a34040a88cf2836b143c0bb81b5121d078e0f1815102aa2e220f1cce502ca2e420eecb6302b62d9a0edc4571c1907665b0816518b5075e0b28c6483ab135c1cf41cd887e149437341b782ca2e5a0b9c17319ce05545c6417382ca06da095c12b02e604cc0948b5c82e705cc5f641cb86da0cca0e4c04b03f1070607e8129010506062c68180837f073c17886cb098106f62c5809883770a9474d40db8b1a036a04dc09b02e906de0a88b92836716a42e9417d82fa18c437941ad877e026204fc6b7013d06a617b80b501de05ec43d41a18c8203d20cfcb9902aa33e2070c0e11afd01162288044832f03d443f4193803a11dc01c802110ba238c00e84770072173423c887708c203fc1088d5a831f039c04c418b8c7a00720c4c0b5003904fe23685cd027d01f61aa807c82fb0d54282409f86aa027a048c355012105e61aa8e1480570d9c0154177878600aa0b4c3bb005505961b2802a82b70d8c015415586be00aa0a9c35d005505461ab802a82970da401540bf9b5a02fa00cc01902b5050e0aa815280b30d7c02c405785c6015a09dcc8b10b104860e781d482330d8c0b440db8066036a07cc2e301f1010e22c8bd500863522084c2b1110d041668e80ee8203120c42a40f58fce07ac2d88451052a1b0466640f388aa0072078c4c520bd025600880190129039e281802a81bb3ca46da40cf879200aa064c4570039031626a8ddc817f3b14105407b81c20ce2035c4790039018e44b889f00fe223a02dc381028600aa025c3270055007603580f30192007403180cf0096016c03f842e809701ac03182f3019200741718179009608a403d85ab00e63aac01c85c7024209c203dc06300d60b4c2f38f9305e60324114817711e61864802845f0bce075406e406381920074171817900c6012c03d90fd017e38ac07480cf1ace0d1402d80fb018a0bc407a40c59b1a032400e82e302f2012c035822905a60ae405080c50b56093c4bc8eaa818b117c064806b05a605dc47990331f4902fe064804b003a01ec87e82e11e1e033c6b3805a80d7041406280c900f2018c067806b00b61e5c217406b817e0264082806b019201e40fd8e251b1a075c00c82f31c6502fe082806b01920074062807900c609d415e82e301ce0bf468e821b020202fc078801a81cf0324073801c820b0314064801d00f2018c13a82bd00f643f479b86930212032400e80cf018a01e403180bd00f5039e3498d2902f901ce2368eea80d7033c064801d018a01ac1f4803880d7032400e80c500f2018c13a82bd05c601ac03980e705fe1a4c6948d2d019e041403d8f651a763d4c0fd854a820b0314064801d00f2018c13a82bd05c601ac03980e705fe1a54341817905ea04fc2e381210836089413840e7a1fa3cc408c40738192007403c8063018a016c06785091e5643f2035c073017e01ac064801d018a01e4031827502a20f2a06ac46f01cd03262418100810b0b4c2b7408384f2173423680c88057021408a885f01aa020c01581030bc20644015808508ee0e5c47c408381aa020c01580851a3a040c2f082cd114e23c480387151a5a34a47a98d3b11de352c2af810502750356015810310f1026e07d80fc810700ac1668bb7010901562aa8fba8057237406a808300aa27741718193010a052c45388ef08e20cec302813f11761c9c699829d11da059443c84790056026c4a5416580aa229c0c988ef11220cec45d8165046e23320a5c1890b8e015445388ef10f217c445d80850326035443c8055114e052c4768165119a3c4c42f80d51a2a) (ReplayFast.packedGroup 6 0x24a2095c94313f60ab44fb4119822a238208bc27b200604fc160898c80eb01d410740d1818206fa027c19302f60732021c07905261444068806b05e63f8c0ba811700f204d40218fbb009e0712068c0390256164c03c829301760aa4206813501d2363400d851104e615ec7028be701a200940848be5174a2f7408c81df17c638fc5eb412b80f204d407480bb055236341398e0509223eec5f380d317d63dec084c10901aa065a091c87701bf01fc43f400181be0002061c15302962e4a049c4fb0ba616a41334083931a207407a8a0e804f04ac0b9887d00f203bc0418157025605cc43e807901de048c0bd8027026e1224049814903a2030a0b9c123028f0b6c0bc412b835a00fa091c1b1007e06b4091812b1316020c0a38157824e0642095c123028e00fc0d68083121e21f42298157004e04ac093803882af287c18387208247040c0914147828e040c0918147807e06b4041807901de243c43e8453024e00e4095817b11c104ae24481f111a1048e30a8158823b05dc431406980d205540a58c6c80df01bc0ee40df87ee303a027c0df009e00a208dc15b185d02760358f72809b074c6154037806e018409981230236027406780090302013409a409d8c420614028811d03860272030c053083d013602683991d3e1264030409d8c521a8204ac5c11c0a063c0cf4037813a051c04a80371cb5027604e805a80df052c0eb406996ce054c5b2404198b6054462e403b807605440b28b7880772ddc0aa8cc08023004401bc0410085004e2c781188007004c00181e31dfe00b602681d48027000c0098b9102a62e5a009c14b02aa33da001c0130006056c0db4013800613e476b825f002600b40348ed102ca05cc5ae8f63173500b60b28b528027076c867400380de00dc0c6812b0026055c65a81eb013a171461680030076199c3358dbd0c9207a41fa813307fe3a5c1ce86f918122ed465486d9005a12cc24a819b1b6a08cc248415781ba004e01b8ceb09f2097c5f08ed7184e055c7688c670396004a037c037048a33ac8678ed700dd06365988b1b099e0632037c06f039603ba095c03717122e5c06ec4cf066e36ea01bc14b171207a420380370c4204ac0f3403783d21be45b884bb080e2d74202800307fe04cc52c839d16a200dc5b9803b0cce36f40cd82330baa2e746a180dc83d336dc0f4834a83d701bc0ab8db703d3125419b41e781de01bc1ca41cb984e319c0978b88808f011c0e541db819e06620eac0510269074e0a88c28809323ac02488ca837f21cc45c88c911820b8415641b180f203ba0b4c169007d06a622885ee834302447829026829b133c0a6417782ee0262013c03f01320efc470401d804e0072021c04300390666706801c829b053400e408d811a00720cac48d003906262dd801c83030a6c00e417f872e00720bcc3930039057e18a801c82b31d0c00e4093812600720abcf55003905266ec801c8277307400e40bb8176007209bc159003904d65ea801c826711dc00e413189020072093c4110039047e305801c822b184400e40fd8c1e0072078c4850039033e22c801c818f060409b40b59d8a083a058c4f904be083a04dc3b109d6026a033c01d08aa13d47428d190ae5005600e8015096e019c7124015803a0b5c22c801502bd020e041803e803736bc00e40158036007400a80b11b5d005600e8067016a0a4c00e82d708b2058405681cf05e2019c105801504ce0ad40df40b5803a0b5c0e7863d05da0c546bb8d1d1dfa120c28d8d7f1bfe031c0fb40a59ac2066200dcd1d0035027e03a80a48137027c0bc4083819e0262037c413003901b613c8140807f020c467803f0912237a01fc083119e007478980ef007e01bc43d827b013624142f3806d0d263cdc15f88a9183a1b2c04c8575117901b6037887b007e11d46968d2920523d4c69c8d3b01f602e42e3855b1ae201bc43d803f1a5a01b47a9409b807e01bc43d82e11ace23f201fc083119e01bc43d801d02f600fa041c06f003a020c46f81a911fa020c00e80b501de237c13b82bd00de21ec23a8d1f0ae202f2041c2cd1792224a037c2f300de2414113801c80df3cac01c80f5119e007423c806f01de0bcc04d406f9e56014a02ac2e10b7d012613c85b30326035403980fd00de21da012c01d004a020c01288a5004200e408a8025114a0b8c13d8049026222d2024c0f1026621c401288a504f6007430580990aea2284010803905b622b400e84570bce049c78780551f4a104408f88a30b6a012208fcf31034e0b6c1788229028a047c74181d482670074099832b116904ce01288a505c609ec098cd67115903c64568025114a03c445a9085004200e400e80830d521c8434d827b05c60bfc08ac17b1e5621c2078c0210072076c00e404984f603c407380bc804b009445a82eb059e3bd400e4025804200e400e88ad1e5621c4174847508a2009438a8d290c0a171c0ac863d0092122429182eb06320a1444440259b1612244514021804a229401088a3115a20cc00e860f034222d2012c02511460bdc00e8da70e5a195407a88711f3e020a07ac3770039009601280f510ad009601288b5057a007416d83930bc621c207ac021031100962d98021114a09dc0124083816a215a010c0830042215a041c27901ea007404188b509460354438408381ea007416286410105))) (q (q (ReplayFast.packedGroup 6 0x2f9c07480a704e604cc01c806b03ca04c40448145002a38140848bea800f04c4000801d003e000c288802f0b36003c018800718e631dc0658bc6800f00040018511003a166c018801f005e020c219800b018a2dfc01680471c82001a005c0010006144400e859b0062016c00880010266007c0018511005e00742cd803100b606e4005857b086600a46a48019008500a60148019218a1704702838b034233d2014c089005203340508f7b02b900c609984ef0e22102c0e2803104961242007c59b0106000c0078c58805f01ac2198df920f635245bf902a801f09cc099803900d612bc277840b009e071412580308003007c0008035020e04cc1fd85d3007202041398133007201ac007802f08810006098801f04e604cc0358ff911e63c3c0fd8e251e5212446fc8db11cfa36a46b880011e8a00d668e80268003003409980390002003e0078098805f008c0c9401f8262007a011d08510ca0114436401f803e10cc21e83a306f21674219843d07460de40638098803f007c0018026803f04c48288026802f04cc086400f804e34740c9806b02f621f402b8870801b026403580d701b2138c00281bd17b5000e02f815f001a000c0b48082801b017c0068017001e049c6d587111e2d005e007800d00be01e403b8349068e02d41788093029d003e0068003019e017c178800f068e048405f400f80f20a4c169805f001a000c011812705e2007c028400d8006017c03c8017005e003401a829305a6314c01e82d30616033c042800f0aaa01ec01d80a2807b01e401a829305a6005c02f802f019e003462980231c4205141858f2f0aaa028c070803b8a16016a00fc0cf0a9a0c740928e290416007c0b181cf016d00d6093802f001a008c03c803500be005c185812702e239f40d980a300760b4c3658fae8077005c02f8127061606cc017800d0006005471b8023019e017c03c854d024a38a40dd8fce806b15b40a7402f85e2017a006c05f024e000c01a80170616033c03c800d029e024c149812105a602ba006c003002e003403d8127007200bc2c8867300c500d602f8003019e04841064017823e049c0018023019e017c03c803500760c74720803d002a005a01ec0cf02420b4c04682570a7a38a47b881a5005d00d6001805f019e04840418079052600d4169808d01ee16940b0816d157238bc1d98a7e8077017c178807900763f94191403b80f2000c0778023006e00e460880ff00b9000e03c807d01be01f4093803b000600ca01dc05f001201e4011803700fa04cc067806f00d201641ff839d02c100de42a806510dd000e01b807d00be080c04185970b2a02c4001803d0116013401d81e10049022e016814c806f01f42e7807d026612642508517006e017c00483dd019e1114011840f013e10a203ec195011d017e011805e80cf1bd4041405f8166020c03c805f10de223c0bd81050231017e02f806701ae020c03c8bbf000a03444374067823e316202fc115210604ec041886f00f203bc0688169024e00e47f4886e80bb21fc443807f10ed016615282a9069e06ea014c08b011200a2028c2f11b5602fc159861c800f04bc003404d809a055408b404d96de059464f404781da2e52019c1db00c100c600381430061004e03c8100800f001c61480130066133c0238c2b02aa37745af40478066004c00380dd185100ce0098007185230bc0a5815316be30ac731826f186e175461c4013800e01446144007864a001c009804d06fe2d7c01980590a220dcc615805f008e01f461a862b0aee308412881ff00cd01660268c23000e0dfc5af80db18660174003804d06fe2d7c0198c23036a3082026c007064a05940268c3d16bd011e02f809b00270164003837f008e0162003c0130122001a009cc2f1752004c6114091985e163c6114007823630bc1928091000e056481540079776001c1ba8c2a8123046c6178b5f00b200cc1c58ddf1e0a024202ecbaf186901665af803302ca00fc1c78c33004e020c2bd8059185e12e461084e700ba05f202cc3730b2230ac1d88c34808f01640238c29023609bc3514059985601340a98335185d0146093807906f6305c028801d10ca218c01c812d013101461bc8c2f06da30ac272807916be050c09c8051184a04ac1c580f3065e01640788bbb00d604d40f28df91a9104d63628c330b12100c60f824b04b504ae37e8339183e135420185891865046601280e590ba216400280e4822f0ec40a88b8a807b00f437c83a71f4e07bc7cb403d86f200f204dc38b0135045668e9082807b141c285803c81bf049c04b40a584da029471b403d81e600f468c85390a2902ae2c685871a1d020e0418079019e02ac0cc801d083d02ae04184a701560b8c13d808302b2033c0cc80391b4e01cc39685ab0caa23cc7cf80df131902ae0418159019e25ec0cc8039021e2852041c1350106045405581170232241c03f810f140e03d44bd41198b660b140e0411780f204fc4a840ab80f2218c0418039023205ec795887c8107047c03c8119025602ac4ac8a372006020a055c12b0232047c03c80ab0072045c09fc07f12ad02ae03582f31fc604641608079027e060c40e80ef0156253209fc039025704ac09ac11f121d04ae08c82e3023e01e416089071ace1aa409a827304f61c540958f2b0af904d616082e31ace1aa413d8dc91e56) (ReplayFast.packedGroup 5 0x2382001c0010006004c01c817f1cd209cc13f8e0501aa040c43a887f0f2e221a001c00500020264093800901ce0bac03c80f303b603f40c58137059a1b442418003012e362413f8be71c0a02540718491198e3a4411e80aa8007000c28c400785d20b8c43b400580060624005800510ee01e442e800711c611440878039024e003446580eb00da056c088400d80060624005800510ee003438a8d291eca171c19080671171003616980bb00060a0411481a3031201e4003800b000a217443b810f007216c480381a9004a149c056819d034e0abc7f2400580f2001c00181890016001401c807f02460cfc432400580f2001c005800d10ca214c7bb87151a523d9469d85c70ab600142de8858800b001c03c886508a216c40778559024e002c00180050642083c78b85c110b609cc69880d3028201d4061400d824e002400280070006062400582e3058209ec006817b10fe0fc42d884510c7620ac38a871b0b8e34a432586c10c4e17940078011212e0c8405480eb03fa00ac09e4011819e34740d5803f01d20722007c001019e03ec09481f907de012c1ea842d007e111420786071a3a027c2ad8d71212d0036003800b05c60b0417f8d670d2621fc69685811ea6230406080828017001400181891e5600e403c800b10ba03d4024400b85c60014795803901ea018470285ff0039001e0028003031223ac003888701ea3cac46d80870071001e002807910da000c0c488eb04f615ec0bd90030072049c48b80bd11b60a04169808d0452061c0ec80710081001600080c9023e03c2000c001059a0bac098830e800304cc02981330072001c0068193000203bc082819500450006002800700220ba400081330072003c7c086550e5a002a002c007000a0052005c461041e3f1c0054015801a001c00a800f02620074019401582660052006c00d003e006c00b8011000e0ba400084611eca1cb432a816b01f6006200fc007026600e404c800f02ce218c09688648037001c002c133007201ac002800f2005003600380171fae004400382e9000204cc01c8f9902de003c07d800d003304cc0524011802204cc035854d000209b200ac00705d200e416f8f52802304cc035854d20f6035c000817105e2004471b84df1fca06cc27b80150a3606bc0e390150175005603585c70172001c01b8936802301ac06b813305e2024a007c17b0325002e178813300d609b4134854d0cf5001e099803900d6064c42982e304f601cc2d58007026223ca003cda705f61c9a000c133083e0004003811f1ff20b544cf4007803e00040018511005e001c00d81f30006144400583750389002e00d84330356)) (q (ReplayFast.packedGroup 2 0x9410e82bf0a66015482085291a3e0a8c45f400b800a00240bb887c8013049c01c8079000634740108005057e026410e82f700122194431843f0dce03e4072885b1a6e03ec0854009800a0afc04c821d0225000e00280990006002401c807910ba238c0878877013a03ec09688e08013049c002800302ee) (ReplayFast.packedGroup 1 0xa009c000800500060bdc079800701e2051c30a4007800a002403c811d000a002c23a80090132039c00182f7000e09ec0bd85751a3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26590 : (runProg 6 (evenMask 217) (s26590,get4 s26590 0) p26590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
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
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h40 h44 h60 h63 h64 h72 h78 h80 h83 h88 h91 h103 h106 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s26590 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4516,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1154,Z5577,Z1154,Z1154⟩,⟨(R u108 Z2219 108),(R Z7227 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u63 Z3229 63)⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z4778 u8 8) u72 72),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u91 Z1441 91),Z6116,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u108 Z2467 108),(R (R Z7485 u64 64) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3555⟩,⟨⟨(R Z533 u27 27),(R (R Z4871 u8 8) u72 72),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R Z1630 u64 64),(R Z6488 u88 88),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2628,Z7794,Z2628,Z2628⟩,Z3830⟩,⟨⟨Z796,Z5266,Z796,Z796⟩,⟨(R Z1867 u104 104),Z6833,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2844,(R (R Z4043 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4592 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1226 u8 8) u20 20),Z5757,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R (R u108 Z2293 108) u124 124),(R (R Z7331 u64 64) u83 83),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,Z3320⟩,⟨⟨(R u65 Z226 65),(R (R Z4799 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1477 29),Z6224,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2512 113),Z7525,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3633⟩,⟨⟨(R u91 Z557 91),(R (R Z4896 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6564,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2713 113),Z3879⟩,⟨⟨Z922,(R (R Z5332 u20 20) u103 103),Z922,Z922⟩,⟨Z1970,(R Z6882 u64 64),Z1970,Z1970⟩,(R u113 Z2921 113),Z4216⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4659 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1330,Z5960,Z1330,Z1330⟩,⟨(R u109 Z2323 109),(R Z7408 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3385⟩,⟨⟨Z320,(R (R (R Z4819 u8 8) u72 72) u106 106),Z320,Z320⟩,⟨(R u29 Z1504 29),(R Z6340 u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2529 49),(R Z7643 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3710⟩,⟨⟨Z593,Z4970,Z593,Z593⟩,⟨Z1788,Z6684,Z1788,Z1788⟩,Z2773,(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R (R Z1036 u83 83) u88 88),(R Z5380 u20 20),(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨(R u40 Z2035 40),(R Z7073 u80 80),(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R (R Z2995 u106 106) u124 124),(R (R Z4288 u20 20) u106 106)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4742 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1390 91),(R Z6028 u64 64),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2382,(R Z7442 u80 80),Z2382,Z2382⟩,Z3495⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1556 29),(R Z6408 u83 83),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2575,(R Z7731 u64 64),Z2575,Z2575⟩,Z3762⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z5209,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1828,(R Z6782 u80 80),Z1828,Z1828⟩,(R u63 Z2796 63),(R (R (R Z4019 u8 8) u72 72) u103 103)⟩,⟨⟨Z1108,Z5479,Z1108,Z1108⟩,⟨(R Z2133 u106 106),Z7132,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u60 (R Z3076 u44 44) 60),Z4414⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4547,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1172,(R Z5601 u106 106),Z1172,Z1172⟩,⟨(R u108 Z2225 108),Z7278,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z177,(R (R (R Z4784 u8 8) u20 20) u72 72),Z177,Z177⟩,⟨(R u91 Z1447 91),Z6136,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u49 Z2491 49),(R (R Z7489 u83 83) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3581⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6512,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2661,Z7835,Z2661,Z2661⟩,Z3860⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5286 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1920 u103 103),Z6843,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u40 Z2852 40),Z4080⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4607,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z5792 u103 103),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u45 Z2299 45),(R Z7361 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3339⟩,⟨⟨Z247,(R (R Z4804 u8 8) u72 72),Z247,Z247⟩,⟨(R u93 Z1486 93),Z6272,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2516 113),Z7552,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3642⟩,⟨⟨Z566,(R Z4929 u103 103),Z566,Z566⟩,⟨Z1732,Z6588,Z1732,Z1732⟩,Z2736,Z3883⟩,⟨⟨Z930,(R Z5343 u20 20),Z930,Z930⟩,⟨(R Z1974 u104 104),(R Z6931 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u113 Z2934 113),Z4232⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4687,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1343,(R Z5980 u83 83),Z1343,Z1343⟩,⟨(R u45 Z2330 45),(R (R Z7413 u80 80) u83 83),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3427⟩,⟨⟨(R Z324 u8 8),(R (R Z4824 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u93 Z1527 93),(R Z6352 u83 83),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2548,(R (R Z7677 u64 64) u88 88),Z2548,Z2548⟩,Z3718⟩,⟨⟨(R u108 Z601 108),Z4980,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1801,(R Z6700 u64 64),Z1801,Z1801⟩,Z2777,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨(R (R Z1040 u83 83) u88 88),(R Z5388 u20 20),(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨(R u40 Z2042 40),(R Z7082 u83 83),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u63 (R u60 Z3000 60) 63),Z4328⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4746 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 (R Z1408 u83 83) 91),(R Z6052 u83 83),(R u91 (R Z1408 u83 83) 91),(R u91 (R Z1408 u83 83) 91)⟩,⟨(R u45 Z2386 45),(R Z7451 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3501⟩,⟨⟨Z459,(R (R Z4855 u8 8) u72 72),Z459,Z459⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6432 u83 83),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2586 49),(R Z7740 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3767⟩,⟨⟨Z746,(R Z5215 u106 106),Z746,Z746⟩,⟨(R u40 Z1837 40),(R Z6788 u80 80),(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2810,(R (R (R Z4024 u8 8) u72 72) u106 106)⟩,⟨⟨Z1117,(R Z5543 u103 103),Z1117,Z1117⟩,⟨Z2156,(R Z7169 u64 64),Z2156,Z2156⟩,(R u109 (R u93 Z3150 93) 109),Z4434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4558 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1198 u88 88),(R Z5633 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u108 Z2273 108),(R Z7296 u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3310⟩,⟨⟨(R Z189 u72 72),(R (R (R Z4789 u8 8) u20 20) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1456,Z6180,Z1456,Z1456⟩,⟨(R u49 Z2500 49),(R Z7498 u83 83),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3613⟩,⟨⟨Z545,(R (R (R Z4883 u8 8) u72 72) u106 106),Z545,Z545⟩,⟨(R (R Z1657 u80 80) u88 88),Z6528,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2673,Z7844,Z2673,Z2673⟩,Z3866⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5296 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u40 Z1937 40),Z6851,(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2867,Z4100⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4624 u103 103) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5800 u106 106),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z7390,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3357⟩,⟨⟨(R u78 Z290 78),(R (R Z4808 u8 8) u72 72),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1492 93),(R (R Z6304 u80 80) u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2521 113),(R (R Z7575 u83 83) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3651⟩,⟨⟨Z573,(R Z4941 u20 20),Z573,Z573⟩,⟨(R Z1759 u106 106),Z6656,(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2750,(R Z3910 u20 20)⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R Z5364 u20 20),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨(R u40 Z1983 40),Z6956,(R u40 Z1983 40),(R u40 Z1983 40)⟩,(R u60 Z2958 60),Z4248⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1350,Z5992,Z1350,Z1350⟩,⟨(R u45 Z2335 45),(R (R Z7425 u80 80) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3462⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4830 u8 8) u72 72) u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1531 93),Z6368,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),(R Z7682 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3735⟩,⟨⟨(R u108 Z611 108),(R Z5004 u103 103),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1815,Z6726,Z1815,Z1815⟩,Z2782,(R (R Z4007 u8 8) u72 72)⟩,⟨⟨(R u93 Z1076 93),Z5427,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 (R Z2055 u8 8) 40),Z7086,(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,(R u91 Z3045 91),(R Z4343 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4769 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 (R Z1412 u83 83) 91),Z6068,(R u91 (R Z1412 u83 83) 91),(R u91 (R Z1412 u83 83) 91)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z7459 u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3528⟩,⟨⟨(R u78 Z491 78),(R (R (R Z4861 u8 8) u72 72) u106 106),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z6448 u64 64) u83 83),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2590 49),Z7763,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3795⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5227 u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1848,Z6801,Z1848,Z1848⟩,(R Z2835 u127 127),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z1131,(R Z5551 u103 103),Z1131,Z1131⟩,⟨(R Z2160 u44 44),(R Z7197 u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R (R Z3180 u61 61) u64 64),(R Z4444 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4568,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1205,(R Z5734 u106 106),Z1205,Z1205⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u124 124),Z7310,(R (R u108 (R Z2289 u106 106) 108) u124 124),(R (R u108 (R Z2289 u106 106) 108) u124 124)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R Z193 u72 72),(R (R (R Z4793 u8 8) u20 20) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u29 Z1471 29),Z6200,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2508 113),Z7513,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3618⟩,⟨⟨Z551,(R (R Z4889 u8 8) u72 72),Z551,Z551⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6548,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2679 u124 124),Z3875⟩,⟨⟨(R Z906 u20 20),(R Z5318 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1957,Z6871,Z1957,Z1957⟩,(R (R Z2889 u88 88) u104 104),Z4195⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4644 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1321,(R Z5845 u106 106),Z1321,Z1321⟩,⟨(R u109 Z2316 109),(R Z7397 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3375⟩,⟨⟨Z300,(R (R Z4815 u8 8) u72 72),Z300,Z300⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z6316 u80 80),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2525 49),(R Z7625 u83 83),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3690⟩,⟨⟨Z582,Z4955,Z582,Z582⟩,⟨(R Z1763 u106 106),(R Z6672 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2763,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z1029,(R (R Z5374 u20 20) u103 103),Z1029,Z1029⟩,⟨Z1996,Z7039,Z1996,Z1996⟩,Z2979,(R Z4277 u20 20)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4737 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1356,Z6012,Z1356,Z1356⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3472⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4834 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1535 93),Z6392,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2556 113),Z7691,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3756⟩,⟨⟨(R u78 Z715 78),(R Z5034 u103 103),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1821,Z6759,Z1821,Z1821⟩,Z2786,(R (R Z4012 u8 8) u72 72)⟩,⟨⟨Z1091,(R Z5465 u103 103),Z1091,Z1091⟩,⟨(R u45 Z2089 45),(R (R Z7106 u64 64) u83 83),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u60 Z3061 60),Z4364⟩⟩,⟨⟨⟨Z141,(R (R Z4774 u8 8) u72 72),Z141,Z141⟩,⟨(R u60 Z1429 60),Z6092,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2412 109),(R Z7480 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3542⟩,⟨⟨(R Z509 u106 106),(R (R Z4866 u8 8) u72 72),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1611,(R Z6472 u88 88),Z1611,Z1611⟩,⟨(R u113 Z2604 113),Z7784,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3818⟩,⟨⟨(R Z776 u77 77),(R Z5239 u103 103),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u108 Z1858 108),(R Z6820 u88 88),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R (R Z2839 u103 103) u127 127),(R (R Z4034 u8 8) u72 72)⟩,⟨⟨(R Z1144 u88 88),(R Z5562 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2210 u44 44),Z7206,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3195,Z4454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4527 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1155,Z5582,Z1155,Z1155⟩,⟨(R u108 Z2220 108),(R Z7235 u88 88),(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z4779 u8 8) u72 72),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u91 Z1442 91),(R Z6120 u83 83),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u108 Z2473 108),(R Z7486 u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3564⟩,⟨⟨Z534,(R (R Z4872 u8 8) u72 72),Z534,Z534⟩,⟨(R Z1631 u64 64),(R (R Z6492 u64 64) u88 88),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u60 Z2645 60),(R Z7795 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3854⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z5269 u103 103),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u45 Z1873 45),(R Z6838 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u40 Z2846 40),(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4595 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5764 u103 103),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R (R u108 (R Z2294 u106 106) 108) u124 124),(R (R Z7342 u64 64) u88 88),(R (R u108 (R Z2294 u106 106) 108) u124 124),(R (R u108 (R Z2294 u106 106) 108) u124 124)⟩,Z3328⟩,⟨⟨(R u65 Z227 65),(R (R Z4800 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6232 u64 64),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2513 113),Z7528,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3635⟩,⟨⟨(R u91 Z558 91),(R (R Z4899 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6568 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2714 113),Z3880⟩,⟨⟨Z923,(R Z5335 u20 20),Z923,Z923⟩,⟨(R Z1971 u104 104),Z6887,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u113 Z2927 113),(R Z4227 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4667 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1333,Z5964,Z1333,Z1333⟩,⟨(R u109 Z2325 109),(R Z7409 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3386⟩,⟨⟨(R Z321 u8 8),(R (R Z4820 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1505 29),(R Z6341 u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2530 49),(R Z7649 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3713⟩,⟨⟨(R u108 Z595 108),(R Z4971 u103 103),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1789,(R Z6688 u64 64),Z1789,Z1789⟩,Z2774,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R (R Z1037 u83 83) u88 88),(R (R Z5382 u20 20) u103 103),(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨(R u40 Z2036 40),(R Z7078 u80 80),(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R (R Z2996 u106 106) u124 124),(R Z4300 u20 20)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4743 u8 8) u72 72) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1393 91),Z6036,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u45 Z2383 45),(R (R Z7443 u64 64) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3496⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4852 u8 8) u72 72) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6412 u83 83),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2576 49),Z7735,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3763⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z5211,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u40 Z1830 40),(R Z6783 u80 80),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u63 Z2801 63),(R (R (R Z4020 u8 8) u72 72) u103 103)⟩,⟨⟨Z1111,(R Z5492 u106 106),Z1111,Z1111⟩,⟨Z2144,Z7134,Z2144,Z2144⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64),Z4430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4548,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1195 u83 83) u88 88),Z5606,(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨Z2233,Z7280,Z2233,Z2233⟩,Z3304⟩,⟨⟨Z183,(R (R (R Z4785 u8 8) u20 20) u72 72),Z183,Z183⟩,⟨Z1450,Z6148,Z1450,Z1450⟩,⟨(R u49 Z2492 49),(R Z7491 u83 83),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3589⟩,⟨⟨Z542,(R (R (R Z4878 u8 8) u72 72) u103 103),Z542,Z542⟩,⟨(R Z1654 u88 88),Z6516,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2666,(R Z7836 u64 64),Z2666,Z2666⟩,Z3861⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5288 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1924,Z6844,Z1924,Z1924⟩,Z2853,Z4087⟩⟩,⟨⟨⟨Z35,Z4608,Z35,Z35⟩,⟨(R u93 Z1286 93),(R Z5794 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2301 45),(R Z7369 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3351⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R (R Z4805 u8 8) u72 72) u103 103),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u93 Z1488 93),(R Z6292 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2517 113),Z7554,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3644⟩,⟨⟨Z567,(R Z4930 u106 106),Z567,Z567⟩,⟨Z1735,Z6592,Z1735,Z1735⟩,Z2742,Z3884⟩,⟨⟨Z932,(R (R Z5345 u20 20) u106 106),Z932,Z932⟩,⟨(R Z1976 u104 104),(R Z6944 u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2946,Z4239⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4688,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1347,(R Z5984 u88 88),Z1347,Z1347⟩,⟨(R u45 Z2331 45),(R (R Z7419 u80 80) u83 83),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3434⟩,⟨⟨(R Z325 u8 8),(R (R Z4827 u8 8) u72 72),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1528 93),(R Z6356 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),(R Z7679 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3719⟩,⟨⟨Z605,Z4981,Z605,Z605⟩,⟨(R Z1812 u103 103),Z6704,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2778,(R (R Z3999 u8 8) u72 72)⟩,⟨⟨(R Z1041 u88 88),(R (R Z5395 u20 20) u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u40 Z2044 40),(R Z7083 u88 88),(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u63 (R u60 Z3004 60) 63),Z4330⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4747 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z1409 91),(R Z6056 u88 88),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u45 Z2393 45),(R (R Z7452 u64 64) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3503⟩,⟨⟨Z475,(R (R Z4857 u8 8) u72 72),Z475,Z475⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z6436 u83 83),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u49 Z2587 49),Z7754,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3778⟩,⟨⟨Z747,Z5220,Z747,Z747⟩,⟨(R Z1842 u44 44),(R Z6791 u80 80),(R Z1842 u44 44),(R Z1842 u44 44)⟩,Z2817,(R (R Z4025 u8 8) u72 72)⟩,⟨⟨Z1119,Z5546,Z1119,Z1119⟩,⟨(R Z2157 u44 44),(R Z7171 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4438 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4559 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1199 u83 83) u88 88),Z5645,(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R u108 Z2275 108),(R Z7302 u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R Z190 u72 72),(R (R (R Z4790 u8 8) u20 20) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1465 u124 124),(R Z6184 u83 83),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u49 Z2505 49),(R Z7503 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3614⟩,⟨⟨(R u91 Z546 91),(R (R (R Z4884 u8 8) u72 72) u106 106),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6532 u64 64),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2675 u124 124),Z7846,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3868⟩,⟨⟨Z883,(R Z5313 u20 20),Z883,Z883⟩,⟨(R u40 Z1940 40),Z6853,(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2868,Z4103⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4628 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1307,(R (R Z5819 u103 103) u106 106),Z1307,Z1307⟩,⟨(R u109 Z2313 109),(R Z7391 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3359⟩,⟨⟨(R u78 Z291 78),(R (R Z4809 u8 8) u72 72),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 Z1493 93),(R Z6309 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2522,(R (R (R Z7577 u64 64) u83 83) u88 88),Z2522,Z2522⟩,Z3652⟩,⟨⟨Z576,(R Z4943 u20 20),Z576,Z576⟩,⟨(R Z1760 u106 106),Z6660,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2752,(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R Z5368 u20 20),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨(R u40 Z1984 40),(R Z6979 u88 88),(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R u60 Z2959 60),(R Z4254 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4734 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1353,Z5993,Z1353,Z1353⟩,⟨(R u45 Z2337 45),(R (R Z7430 u80 80) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3463⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4831 u8 8) u72 72) u106 106),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6380,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2553 113),(R (R Z7684 u64 64) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3737⟩,⟨⟨(R Z612 u80 80),Z5010,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1817 u103 103),Z6743,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2783,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R u93 Z1077 93),Z5433,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 (R Z2056 u8 8) 40),Z7089,(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,(R (R Z3046 u124 124) u127 127),Z4354⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4770 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1413,Z6080,Z1413,Z1413⟩,⟨(R u45 Z2397 45),(R (R Z7460 u64 64) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3530⟩,⟨⟨(R u78 Z496 78),(R (R Z4862 u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z6452 u88 88),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2591 49),Z7766,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3799⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5230,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u108 Z1852 108),(R Z6813 u83 83),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R Z2836 u103 103),(R (R Z4030 u8 8) u72 72)⟩,⟨⟨Z1140,Z5555,Z1140,Z1140⟩,⟨(R Z2162 u44 44),(R Z7200 u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R (R Z3181 u61 61) u64 64),Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4574,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1210,(R Z5736 u106 106),Z1210,Z1210⟩,⟨(R u108 (R Z2290 u106 106) 108),Z7311,(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,Z3317⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4794 u8 8) u20 20) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1473 29),Z6212,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2509 113),Z7516,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3619⟩,⟨⟨(R u91 Z554 91),(R (R Z4890 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6552,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2680 u124 124),Z3876⟩,⟨⟨(R Z907 u20 20),(R Z5323 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1960,Z6874,Z1960,Z1960⟩,(R (R Z2891 u88 88) u104 104),Z4203⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4651 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1322,(R Z5848 u106 106),Z1322,Z1322⟩,⟨(R u109 Z2318 109),(R Z7401 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3376⟩,⟨⟨Z314,(R (R Z4816 u8 8) u72 72),Z314,Z314⟩,⟨Z1500,(R Z6328 u80 80),Z1500,Z1500⟩,⟨(R u49 Z2526 49),(R (R Z7629 u64 64) u83 83),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3691⟩,⟨⟨(R Z588 u44 44),Z4957,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1765,Z6676,Z1765,Z1765⟩,Z2764,(R (R Z3983 u8 8) u72 72)⟩,⟨⟨Z1030,(R (R Z5375 u20 20) u106 106),Z1030,Z1030⟩,⟨(R u40 Z2031 40),(R Z7067 u64 64),(R u40 Z2031 40),(R u40 Z2031 40)⟩,Z2990,(R Z4280 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4738 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1357,Z6016,Z1357,Z1357⟩,⟨(R u109 Z2363 109),(R Z7434 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3488⟩,⟨⟨(R u1 Z408 1),(R (R Z4836 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6396,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2557 113),(R Z7696 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3758⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z5040 u106 106),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1822,(R Z6763 u64 64),Z1822,Z1822⟩,Z2787,(R (R Z4014 u8 8) u72 72)⟩,⟨⟨Z1095,Z5469,Z1095,Z1095⟩,⟨(R u45 Z2090 45),(R Z7114 u88 88),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u60 Z3067 60),Z4382⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4775 u8 8) u72 72),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u60 Z1432 60),Z6096,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2421 109),(R Z7481 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3545⟩,⟨⟨Z512,(R (R (R Z4868 u8 8) u72 72) u103 103),Z512,Z512⟩,⟨Z1623,(R Z6476 u88 88),Z1623,Z1623⟩,⟨(R u113 Z2612 113),Z7788,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3820⟩,⟨⟨Z783,(R Z5260 u103 103),Z783,Z783⟩,⟨(R u108 Z1859 108),(R Z6826 u88 88),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2840,(R (R Z4035 u8 8) u72 72)⟩,⟨⟨(R Z1145 u88 88),(R Z5564 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2211 u44 44),Z7209,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3207,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4532,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1158,Z5599,Z1158,Z1158⟩,⟨(R u108 Z2223 108),(R Z7247 u64 64),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z175,(R (R Z4780 u8 8) u72 72),Z175,Z175⟩,⟨(R u91 Z1444 91),(R Z6124 u88 88),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7487 u64 64) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3566⟩,⟨⟨(R Z536 u27 27),(R (R Z4874 u8 8) u72 72),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R Z1632 u64 64),Z6496,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R Z2651 u20 20),(R Z7796 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3858⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5277 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1905 109),Z6839,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2847,Z4055⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4599,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1254,(R Z5766 u103 103),Z1254,Z1254⟩,⟨(R u45 Z2297 45),(R Z7352 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3331⟩,⟨⟨(R u65 Z233 65),(R (R Z4802 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1484 93),(R Z6244 u83 83),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2514 113),Z7533,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3639⟩,⟨⟨Z560,Z4922,Z560,Z560⟩,⟨Z1712,Z6580,Z1712,Z1712⟩,(R u113 Z2719 113),Z3881⟩,⟨⟨Z924,(R Z5341 u20 20),Z924,Z924⟩,⟨(R Z1972 u104 104),Z6898,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u113 Z2928 113),(R Z4228 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4668 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1337,Z5968,Z1337,Z1337⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z7410 u64 64) u80 80),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3422⟩,⟨⟨(R Z322 u8 8),(R (R Z4821 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u29 Z1507 29),(R (R Z6345 u64 64) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2531 49),(R (R Z7659 u64 64) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3715⟩,⟨⟨Z599,Z4973,Z599,Z599⟩,⟨Z1791,Z6692,Z1791,Z1791⟩,Z2775,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R (R Z1038 u83 83) u88 88),(R (R Z5383 u20 20) u106 106),(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨(R u40 Z2038 40),(R Z7080 u80 80),(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R (R Z2998 u106 106) u124 124),(R Z4308 u20 20)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4744 u8 8) u72 72) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1396 91),(R Z6044 u80 80),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u45 Z2384 45),(R Z7447 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3498⟩,⟨⟨(R u65 Z447 65),(R (R Z4853 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1567 29),(R Z6416 u83 83),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2578 49),Z7736,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3764⟩,⟨⟨Z724,Z5212,Z724,Z724⟩,⟨(R u40 Z1831 40),(R Z6784 u80 80),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u63 Z2804 63),(R (R (R Z4022 u8 8) u72 72) u106 106)⟩,⟨⟨Z1114,Z5512,Z1114,Z1114⟩,⟨Z2145,Z7160,Z2145,Z2145⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64),Z4431⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4554,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1196 u83 83) u88 88),(R Z5617 u103 103),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z2235,Z7285,Z2235,Z2235⟩,Z3305⟩,⟨⟨Z187,(R (R (R Z4786 u8 8) u20 20) u72 72),Z187,Z187⟩,⟨Z1451,Z6152,Z1451,Z1451⟩,⟨(R u49 Z2494 49),(R Z7492 u83 83),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3591⟩,⟨⟨Z543,(R (R (R Z4879 u8 8) u72 72) u103 103),Z543,Z543⟩,⟨(R Z1655 u80 80),Z6520,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2667,(R Z7841 u64 64),Z2667,Z2667⟩,Z3863⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5290 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u40 Z1925 40),Z6845,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u40 Z2856 40),(R Z4095 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4615,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1287 93),(R Z5797 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2302 45),Z7383,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3352⟩,⟨⟨(R u78 Z281 78),(R (R (R Z4806 u8 8) u72 72) u106 106),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 Z1489 93),(R Z6296 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2518 113),Z7558,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3645⟩,⟨⟨Z568,Z4935,Z568,Z568⟩,⟨Z1736,Z6596,Z1736,Z1736⟩,Z2748,Z3885⟩,⟨⟨Z933,(R Z5347 u20 20),Z933,Z933⟩,⟨(R u40 Z1978 40),Z6949,(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u60 Z2947 60),Z4246⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4703,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1348,Z5988,Z1348,Z1348⟩,⟨(R u45 Z2332 45),(R (R Z7421 u80 80) u83 83),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3437⟩,⟨⟨Z340,(R (R Z4828 u8 8) u72 72),Z340,Z340⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6360,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2550 113),(R Z7680 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3722⟩,⟨⟨(R u108 Z606 108),(R Z4983 u103 103),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1813 u103 103),(R Z6708 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2780,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R u29 Z1044 29),Z5421,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 (R Z2052 u8 8) 40),Z7084,(R u40 (R Z2052 u8 8) 40),(R u40 (R Z2052 u8 8) 40)⟩,(R u63 (R u60 Z3005 60) 63),Z4334⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4749 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 (R Z1410 u83 83) 91),Z6060,(R u91 (R Z1410 u83 83) 91),(R u91 (R Z1410 u83 83) 91)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7455 u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3505⟩,⟨⟨(R u78 Z486 78),(R (R Z4859 u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u93 Z1581 93),(R Z6440 u83 83),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2588 49),Z7760,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3793⟩,⟨⟨Z748,Z5222,Z748,Z748⟩,⟨(R u108 Z1846 108),(R (R Z6792 u64 64) u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2820,(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z1120,Z5547,Z1120,Z1120⟩,⟨(R Z2158 u44 44),Z7183,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3158,(R Z4440 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4560 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1200 u83 83),(R (R Z5725 u103 103) u106 106),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u108 Z2277 108),(R Z7305 u80 80),(R u108 Z2277 108),(R u108 Z2277 108)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z191,(R (R (R (R Z4791 u8 8) u20 20) u72 72) u103 103),Z191,Z191⟩,⟨(R u29 Z1468 29),Z6192,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2506 113),(R Z7506 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3615⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4885 u8 8) u72 72) u106 106),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6533,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2676 u124 124),(R Z7848 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3873⟩,⟨⟨Z902,(R Z5314 u20 20),Z902,Z902⟩,⟨Z1943,(R Z6855 u64 64),Z1943,Z1943⟩,Z2871,Z4115⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4636 u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1309,(R (R Z5821 u103 103) u106 106),Z1309,Z1309⟩,⟨(R u109 Z2314 109),(R Z7394 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3372⟩,⟨⟨(R u78 Z293 78),(R (R Z4811 u8 8) u72 72),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1495 93),(R Z6312 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2523 49),(R Z7618 u83 83),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3675⟩,⟨⟨Z577,(R (R Z4944 u20 20) u103 103),Z577,Z577⟩,⟨Z1761,Z6664,Z1761,Z1761⟩,Z2754,(R (R Z3975 u8 8) u72 72)⟩,⟨⟨(R Z959 u20 20),(R Z5371 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u40 Z1987 40),Z7022,(R u40 Z1987 40),(R u40 Z1987 40)⟩,(R u60 Z2962 60),(R Z4274 u20 20)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4735 u8 8) u20 20) u72 72),Z87,Z87⟩,⟨Z1354,Z5996,Z1354,Z1354⟩,⟨(R u109 Z2357 109),(R (R Z7431 u80 80) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3465⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4832 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1533 93),Z6384,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2554 113),(R (R Z7686 u64 64) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3739⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5021 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1818,(R Z6747 u64 64),Z1818,Z1818⟩,Z2784,(R (R Z4010 u8 8) u72 72)⟩,⟨⟨(R u93 Z1082 93),Z5434,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2083,Z7091,Z2083,Z2083⟩,(R u60 Z3054 60),Z4356⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4771 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1425,Z6084,Z1425,Z1425⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7477 u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3531⟩,⟨⟨(R u78 Z497 78),(R (R Z4863 u8 8) u72 72),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u93 Z1593 93),(R Z6456 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2602 113),(R Z7767 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3800⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5233,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u108 Z1853 108),(R Z6818 u88 88),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R (R Z2837 u103 103) u127 127),(R (R Z4031 u8 8) u72 72)⟩,⟨⟨(R Z1142 u88 88),Z5557,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2189,(R (R Z7201 u64 64) u80 80),Z2189,Z2189⟩,(R (R Z3182 u61 61) u64 64),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4576,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1216,Z5748,Z1216,Z1216⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u124 124),Z7314,(R (R u108 (R Z2291 u106 106) 108) u124 124),(R (R u108 (R Z2291 u106 106) 108) u124 124)⟩,Z3318⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4795 u8 8) u20 20) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1474 29),Z6216,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2510 113),Z7520,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3620⟩,⟨⟨(R u91 Z555 91),(R (R Z4892 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6556,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2682 49),Z3877⟩,⟨⟨Z920,(R Z5330 u20 20),Z920,Z920⟩,⟨Z1968,Z6875,Z1968,Z1968⟩,(R (R Z2892 u88 88) u104 104),Z4204⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4652 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1323,Z5942,Z1323,Z1323⟩,⟨(R u109 Z2319 109),(R Z7402 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3382⟩,⟨⟨Z315,(R (R Z4817 u8 8) u72 72),Z315,Z315⟩,⟨(R u29 Z1501 29),(R Z6332 u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2527 49),(R (R Z7631 u64 64) u83 83),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3707⟩,⟨⟨(R Z589 u44 44),Z4964,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1770,Z6680,Z1770,Z1770⟩,Z2769,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z1031,(R Z5377 u20 20),Z1031,Z1031⟩,⟨(R u40 Z2032 40),(R Z7068 u80 80),(R u40 Z2032 40),(R u40 Z2032 40)⟩,(R (R Z2993 u106 106) u124 124),(R (R Z4284 u20 20) u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4740 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1358,Z6020,Z1358,Z1358⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7435 u80 80),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3489⟩,⟨⟨(R u1 Z420 1),(R (R Z4849 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1553,(R Z6400 u64 64),Z1553,Z1553⟩,⟨(R u113 Z2558 113),Z7699,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3759⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z5197 u20 20),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u40 Z1824 40),Z6774,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u63 Z2792 63),(R (R Z4015 u8 8) u72 72)⟩,⟨⟨Z1099,Z5471,Z1099,Z1099⟩,⟨(R u109 Z2121 109),(R Z7115 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64),Z4386⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R (R Z4776 u8 8) u72 72) u103 103),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R Z1434 u20 20) u27 27),(R Z6100 u64 64),(R (R Z1434 u20 20) u27 27),(R (R Z1434 u20 20) u27 27)⟩,⟨Z2435,(R (R Z7482 u64 64) u80 80),Z2435,Z2435⟩,Z3546⟩,⟨⟨Z517,(R (R (R Z4869 u8 8) u72 72) u106 106),Z517,Z517⟩,⟨(R Z1628 u64 64),(R Z6480 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2613 113),Z7789,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3823⟩,⟨⟨Z784,(R Z5261 u106 106),Z784,Z784⟩,⟨Z1860,Z6829,Z1860,Z1860⟩,Z2841,(R (R Z4036 u8 8) u72 72)⟩,⟨⟨(R Z1147 u88 88),(R Z5567 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2212 u44 44),Z7212,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3208,Z4463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4546,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1167,(R Z5600 u103 103),Z1167,Z1167⟩,⟨(R u108 Z2224 108),Z7254,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z176,(R (R Z4782 u8 8) u72 72),Z176,Z176⟩,⟨(R u91 Z1445 91),Z6132,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u49 Z2490 49),(R (R Z7488 u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3570⟩,⟨⟨Z539,(R (R (R (R Z4876 u8 8) u72 72) u103 103) u106 106),Z539,Z539⟩,⟨Z1639,Z6500,Z1639,Z1639⟩,⟨Z2660,Z7834,Z2660,Z2660⟩,Z3859⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5283,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1906 109),Z6842,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u40 Z2850 40),Z4079⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4603,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1278 u27 27),(R (R Z5789 u103 103) u106 106),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u45 Z2298 45),Z7357,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3333⟩,⟨⟨(R Z244 u77 77),(R (R Z4803 u8 8) u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1485 93),Z6260,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2515 113),Z7536,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3641⟩,⟨⟨Z565,Z4926,Z565,Z565⟩,⟨Z1723,Z6584,Z1723,Z1723⟩,Z2734,Z3882⟩,⟨⟨Z926,(R Z5342 u20 20),Z926,Z926⟩,⟨(R Z1973 u104 104),Z6918,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u113 Z2933 113),Z4231⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4679,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1341,Z5976,Z1341,Z1341⟩,⟨Z2329,(R (R (R Z7411 u80 80) u83 83) u88 88),Z2329,Z2329⟩,Z3424⟩,⟨⟨(R Z323 u8 8),(R (R Z4822 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1509 29),(R (R Z6348 u64 64) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2532 49),(R Z7675 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3716⟩,⟨⟨(R u108 Z600 108),Z4977,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1800,Z6696,Z1800,Z1800⟩,Z2776,(R (R Z3995 u8 8) u72 72)⟩,⟨⟨(R Z1039 u83 83),(R Z5386 u20 20),(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R u40 Z2041 40),(R (R Z7081 u64 64) u80 80),(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z2999,Z4318⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4745 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u91 (R Z1407 u83 83) 91),Z6048,(R u91 (R Z1407 u83 83) 91),(R u91 (R Z1407 u83 83) 91)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7448 u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3500⟩,⟨⟨(R Z455 u77 77),(R (R Z4854 u8 8) u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6428 u83 83),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2579 49),Z7738,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3765⟩,⟨⟨Z729,Z5213,Z729,Z729⟩,⟨Z1834,(R Z6787 u80 80),Z1834,Z1834⟩,(R u63 Z2807 63),(R (R (R Z4023 u8 8) u72 72) u106 106)⟩,⟨⟨Z1116,Z5542,Z1116,Z1116⟩,⟨Z2154,Z7165,Z2154,Z2154⟩,(R u109 (R u93 Z3141 93) 109),Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4557 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1197 u83 83) u88 88),(R Z5630 u103 103),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨Z2241,(R (R Z7295 u80 80) u88 88),Z2241,Z2241⟩,Z3306⟩,⟨⟨(R Z188 u72 72),(R (R (R Z4788 u8 8) u20 20) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1453,Z6156,Z1453,Z1453⟩,⟨(R u49 Z2497 49),(R Z7495 u83 83),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3596⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6524,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2670,Z7843,Z2670,Z2670⟩,Z3864⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5292 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u40 Z1936 40),Z6850,(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u40 Z2859 40),Z4099⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4616,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5798 u106 106),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u45 Z2306 45),(R Z7387 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3353⟩,⟨⟨(R u78 Z282 78),(R (R Z4807 u8 8) u72 72),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1490 93),(R (R Z6300 u80 80) u83 83),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2519 113),Z7559,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3649⟩,⟨⟨Z570,(R Z4939 u20 20),Z570,Z570⟩,⟨Z1750,(R Z6600 u64 64),Z1750,Z1750⟩,Z2749,Z3886⟩,⟨⟨Z934,(R Z5363 u20 20),Z934,Z934⟩,⟨(R u40 Z1982 40),Z6950,(R u40 Z1982 40),(R u40 Z1982 40)⟩,Z2956,Z4247⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4714,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1349,Z5989,Z1349,Z1349⟩,⟨(R u45 Z2334 45),(R (R (R Z7422 u64 64) u80 80) u83 83),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3460⟩,⟨⟨Z343,(R (R Z4829 u8 8) u72 72),Z343,Z343⟩,⟨(R u93 Z1530 93),Z6364,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2551 113),(R (R Z7681 u64 64) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3733⟩,⟨⟨(R u108 Z607 108),Z5003,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1814 u103 103),(R Z6712 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2781,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R u93 Z1070 93),(R Z5423 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 (R Z2053 u8 8) 40),Z7085,(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,(R u91 Z3041 91),Z4336⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4768 u8 8) u20 20) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 (R Z1411 u83 83) 91),Z6064,(R u91 (R Z1411 u83 83) 91),(R u91 (R Z1411 u83 83) 91)⟩,⟨(R u45 Z2395 45),(R Z7457 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3506⟩,⟨⟨Z488,(R (R (R Z4860 u8 8) u72 72) u103 103),Z488,Z488⟩,⟨(R u93 Z1582 93),(R Z6444 u83 83),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2589 49),Z7761,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3794⟩,⟨⟨Z750,Z5226,Z750,Z750⟩,⟨Z1847,Z6797,Z1847,Z1847⟩,(R (R Z2834 u103 103) u127 127),(R (R Z4027 u8 8) u72 72)⟩,⟨⟨Z1127,Z5549,Z1127,Z1127⟩,⟨(R Z2159 u44 44),(R Z7187 u64 64),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R Z3179 u61 61) u64 64),(R Z4443 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4564 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1203,(R Z5732 u106 106),Z1203,Z1203⟩,⟨(R u108 Z2286 108),(R (R Z7306 u64 64) u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R Z192 u72 72),(R (R (R (R Z4792 u8 8) u20 20) u72 72) u106 106),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u29 Z1469 29),Z6196,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2507 113),(R Z7509 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3616⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4887 u8 8) u72 72) u106 106),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6536,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2678 u124 124),(R Z7851 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3874⟩,⟨⟨(R Z905 u20 20),(R Z5317 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1949,Z6869,Z1949,Z1949⟩,Z2877,Z4116⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4643 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1316,(R Z5826 u103 103),Z1316,Z1316⟩,⟨(R u109 Z2315 109),(R Z7396 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3373⟩,⟨⟨(R Z296 u72 72),(R (R Z4813 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1497 93),(R Z6313 u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2524 49),(R Z7624 u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3689⟩,⟨⟨Z579,(R Z4947 u20 20),Z579,Z579⟩,⟨(R Z1762 u106 106),Z6668,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2757,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z5373 u20 20),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1993,Z7029,Z1993,Z1993⟩,Z2965,(R Z4276 u20 20)⟩⟩,⟨⟨⟨Z88,(R (R Z4736 u8 8) u72 72),Z88,Z88⟩,⟨Z1355,Z6008,Z1355,Z1355⟩,⟨(R u109 Z2358 109),(R (R Z7432 u80 80) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3467⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4833 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6388,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2555 113),Z7688,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3741⟩,⟨⟨(R u78 Z714 78),(R (R Z5029 u103 103) u106 106),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u40 Z1819 40),(R Z6752 u88 88),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2785,(R (R Z4011 u8 8) u72 72)⟩,⟨⟨(R u93 Z1083 93),Z5464,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2084 45),Z7092,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3056 60),Z4362⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4773 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u60 Z1426 60),Z6088,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2409 109),(R (R Z7478 u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3540⟩,⟨⟨(R u78 Z502 78),(R (R Z4864 u8 8) u72 72),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1606,(R Z6460 u88 88),Z1606,Z1606⟩,⟨(R u113 Z2603 113),Z7782,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3813⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5236,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1854,(R Z6819 u88 88),Z1854,Z1854⟩,(R (R Z2838 u103 103) u127 127),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R Z1143 u88 88),(R (R Z5559 u103 103) u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2209,Z7205,Z2209,Z2209⟩,(R Z3183 u61 61),Z4451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4584,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5753 u103 103),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R (R u108 (R Z2292 u106 106) 108) u124 124),(R Z7319 u64 64),(R (R u108 (R Z2292 u106 106) 108) u124 124),(R (R u108 (R Z2292 u106 106) 108) u124 124)⟩,Z3319⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4797 u8 8) u20 20) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1475 29),Z6220,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2511 113),Z7522,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3632⟩,⟨⟨Z556,(R (R Z4894 u8 8) u72 72),Z556,Z556⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6560,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2708 113),Z3878⟩,⟨⟨Z921,(R Z5331 u20 20),Z921,Z921⟩,⟨Z1969,Z6876,Z1969,Z1969⟩,(R u49 Z2895 49),Z4212⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4655 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1327,Z5956,Z1327,Z1327⟩,⟨(R u109 Z2320 109),(R Z7405 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3384⟩,⟨⟨Z318,(R (R (R Z4818 u8 8) u72 72) u103 103),Z318,Z318⟩,⟨(R u29 Z1502 29),(R Z6336 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2528 49),(R Z7640 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3708⟩,⟨⟨(R Z591 u44 44),Z4968,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1783,Z6681,Z1783,Z1783⟩,Z2771,(R (R (R Z3986 u8 8) u20 20) u72 72)⟩,⟨⟨Z1035,(R Z5378 u20 20),Z1035,Z1035⟩,⟨(R u40 Z2033 40),(R (R Z7070 u80 80) u88 88),(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R Z2994 u124 124),(R (R Z4287 u20 20) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4741 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1359,Z6024,Z1359,Z1359⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7441 u80 80),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3491⟩,⟨⟨(R u65 Z434 65),(R (R Z4850 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1555 29),(R (R Z6404 u83 83) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2574,Z7725,Z2574,Z2574⟩,Z3760⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z5200 u20 20) u103 103),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u40 Z1825 40),(R Z6778 u64 64),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u63 Z2795 63),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z1107,Z5477,Z1107,Z1107⟩,⟨(R u109 Z2122 109),(R (R Z7117 u64 64) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z4395 u106 106)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4777 u8 8) u72 72) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u91 Z1440 91),(R Z6112 u80 80),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z7484 u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3547⟩,⟨⟨Z519,(R (R Z4870 u8 8) u72 72),Z519,Z519⟩,⟨(R Z1629 u64 64),(R Z6484 u88 88),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2615 113),Z7791,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3825⟩,⟨⟨Z787,Z5264,Z787,Z787⟩,⟨(R u108 Z1864 108),Z6830,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u40 Z2843 40),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z1148,(R Z5570 u106 106),Z1148,Z1148⟩,⟨(R u108 Z2217 108),(R Z7224 u83 83),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3209,Z4464⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26590 ok26590)
