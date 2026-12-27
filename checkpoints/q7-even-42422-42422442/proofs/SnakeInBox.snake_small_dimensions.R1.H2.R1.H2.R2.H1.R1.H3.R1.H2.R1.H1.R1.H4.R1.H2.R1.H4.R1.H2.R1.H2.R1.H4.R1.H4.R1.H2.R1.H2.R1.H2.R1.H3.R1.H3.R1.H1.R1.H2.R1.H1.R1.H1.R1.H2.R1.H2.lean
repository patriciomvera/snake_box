import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s31116 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 140753461166168) (lf 57349)) (node (lf 846763051944411276) (lf 711654506655629340) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 1130533257969762312) (lf 1581121) (lf 1581121)) (node (lf 7047274569) (lf 8707908115977032499214) (lf 7047274569) (lf 7047274569))) (node (node (lf 110510650499207) (lf 10603749406) (lf 110510650499207) (lf 110510650499207)) (node (lf 10920940896786378440740) (lf 10603528222) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128107132035209) (lf 747687708499165220) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986896951) (lf 11812503588) (lf 7986896951) (lf 7986896951))) (node (node (lf 11745353871) (lf 963880277192015907) (lf 11745353871) (lf 11745353871)) (node (lf 97318457409680) (lf 1008911876090232872) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287348821) (lf 76974940848136) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490065) (lf 17181802604) (lf 3490065) (lf 3490065))) (node (node (lf 7822230220957885309060) (lf 9664118800) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953443865) (lf 8265006135112823734324) (lf 35737953443865) (lf 35737953443865)) (node (lf 141302345490641) (lf 8707800026287440527368) (lf 141302345490641) (lf 141302345490641)) (node (lf 3547567) (lf 1107986675215024184) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 734173610343907344) (lf 872488965) (lf 872488965)) (node (lf 999903581552459926) (lf 1008892084880736284) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 10403086356) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 893029) (lf 7231862348601457147924) (lf 893029) (lf 893029))) (node (node (lf 11476770955) (lf 810742494416699427) (lf 11476770955) (lf 11476770955)) (node (lf 11068532865973856059428) (lf 7379508364282998194206) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1712209) (lf 1130504672680280102) (lf 1712209) (lf 1712209)) (node (lf 16443580601) (lf 127554489745446) (lf 16443580601) (lf 16443580601))) (node (node (lf 114908697043081) (lf 8264825971336519286800) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325255864357) (lf 7822230229749414133804) (lf 64325255864357) (lf 64325255864357)) (node (lf 778267) (lf 11812274184) (lf 778267) (lf 778267)) (node (lf 3473695) (lf 96768029818916) (lf 3473695) (lf 3473695))) (node (node (lf 118208171548823) (lf 702645108377616408) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548467) (lf 1008916274136809526) (lf 1548467) (lf 1548467)) (node (lf 1876131) (lf 101164465455116) (lf 1876131) (lf 1876131)) (node (lf 3490133) (lf 135251742343256) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221601413) (lf 89620398653464) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 8264925057125391384604) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182341) (lf 1130537656955863062) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449976937) (lf 91269531746326) (lf 7449976937) (lf 7449976937))) (node (node (lf 95118293082253) (lf 11678277678) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486564) (lf 7822320294045380313118) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1089988771796639890) (lf 138004548419692) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 210014640652350) (lf 107764488110136) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12013723795) (lf 86871082516496) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 117659287601196) (lf 134702591025317) (lf 134702591025317)) (node (lf 1663131) (lf 8560027915313891016712) (lf 1663131) (lf 1663131)) (node (lf 3309867) (lf 1153051257985663012) (lf 3309867) (lf 3309867))) (node (node (lf 48932092846103) (lf 7084324427007554584600) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362575925) (lf 8265105220901695832128) (lf 4362575925) (lf 4362575925)) (node (lf 7852564549) (lf 1062926485121859596) (lf 7852564549) (lf 7852564549)) (node (lf 3473761) (lf 9002947957855609290808) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208351879) (lf 864780749122306076) (lf 11208351879) (lf 11208351879)) (node (lf 88859811120685952352403462) (lf 109961632350236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 720923) (lf 44535120437257) (lf 44535120437257)) (node (lf 16309182643) (lf 1107982275423682582) (lf 16309182643) (lf 16309182643))) (node (node (lf 9961448981879698046982) (lf 548918) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 105015240155303) (lf 954858784151683112) (lf 105015240155303) (lf 105015240155303)) (node (lf 990909030104334484) (lf 138002668650576) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3449251) (lf 13959364688) (lf 3449251) (lf 3449251))) (node (node (lf 99516339626131) (lf 94567664025616) (lf 99516339626131) (lf 99516339626131)) (node (lf 93694038668630720082395158) (lf 7896071250339426730030) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510338079) (lf 1062946278210371592) (lf 6510338079) (lf 6510338079)) (node (lf 3178809) (lf 1153022670817132582) (lf 3178809) (lf 3178809))) (node (node (lf 101165338640520) (lf 954846689523843096) (lf 101165338640520) (lf 101165338640520)) (node (lf 864795044384964764) (lf 1130485978969063432) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7986815079) (lf 17181032462) (lf 7986815079) (lf 7986815079)) (node (lf 3375473) (lf 1153049061109858372) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 9003074085033454960744) (lf 1106053)) (node (lf 8117414155484147122316) (lf 7822131141761518780444) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 175926223028284) (lf 1130537656016338952) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241481) (lf 1153003977911222292) (lf 15638241481) (lf 15638241481))) (node (node (lf 110511187370117) (lf 94568939094056) (lf 110511187370117) (lf 110511187370117)) (node (lf 3154485291) (lf 6641602572536254922782) (lf 3154485291) (lf 3154485291)) (node (lf 1925323) (lf 1130504672546062372) (lf 1925323) (lf 1925323)) (node (lf 13798700558169410289718) (lf 11006574628) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 44531361898509) (lf 14362001443) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466419) (lf 1008916274136809512) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 78074452492296) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277079) (lf 135256305746036) (lf 3277079) (lf 3277079))) (node (node (lf 47830836387863) (lf 7822284257551779889168) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526453) (lf 116560312827956) (lf 12953526453) (lf 12953526453)) (node (lf 140752589668572) (lf 140746615881736) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293509) (lf 1044942877501489220) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409392645) (lf 89619861782544) (lf 1409392645) (lf 1409392645)) (node (lf 319523) (lf 7084324429206577840156) (lf 319523) (lf 319523)) (node (lf 565315) (lf 138000521658388) (lf 565315) (lf 565315)) (node (lf 130307833233580) (lf 936845489449074708) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1155085) (lf 11543085091) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 8264952079822667284510) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223377) (lf 1130533259983028262) (lf 6510223377) (lf 6510223377)) (node (lf 135256306679992) (lf 135251071254566) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 936828446616682632) (lf 6641530507245635469328) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568025198314593337380) (lf 900814488306368556) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810643) (lf 9127526408) (lf 1810643) (lf 1810643)) (node (lf 3195173) (lf 140749300858916) (lf 3195173) (lf 3195173))) (node (node (lf 711652314142883974) (lf 8264843990133075312664) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564851) (lf 963886874261880886) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 129751768203276) (lf 1990891) (lf 1990891)) (node (lf 3424599) (lf 1099005864239333480) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7231862348606289805445) (lf 10200834072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026915284114751620) (lf 7822230220953321111580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026937276696404100) (lf 11007123492) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 202317522370664) (lf 114359276273686) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 774698310208405636) (lf 98966985687092) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 117658348077086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972254741) (lf 1130517868027969592) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248821441) (lf 129754720993336) (lf 17248821441) (lf 17248821441))) (node (node (lf 29139004465171) (lf 783705503087001616) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 8265105209906579554348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794717) (lf 792724803009429512) (lf 794717) (lf 794717)) (node (lf 3359023) (lf 936845490657034278) (lf 3359023) (lf 3359023))) (node (node (lf 48932092846089) (lf 783709901670432792) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094074925) (lf 7896161336625625464904) (lf 4094074925) (lf 4094074925)) (node (lf 16443580645) (lf 1153051256375050252) (lf 16443580645) (lf 16443580645)) (node (lf 3162467) (lf 140749837107256) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1368199) (lf 954848888547205148) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 116558702215196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333810761) (lf 16846225512) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852679221) (lf 8707691947592964833302) (lf 7852679221) (lf 7852679221))) (node (node (lf 87420906365063) (lf 123156241842230) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384938639) (lf 900818886352863272) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653250196) (lf 138004547862616) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3178761) (lf 17181573200) (lf 3178761) (lf 3178761))) (node (node (lf 117108525703317) (lf 7084333429808762830864) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407757334) (lf 116559910174766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101321431) (lf 828737104132898824) (lf 15101321431) (lf 15101321431)) (node (lf 3359035) (lf 1062940778773020710) (lf 3359035) (lf 3359035))) (node (node (lf 1286299) (lf 7822284261949826400280) (lf 1286299) (lf 1286299)) (node (lf 4362592287) (lf 1130493675550572552) (lf 4362592287) (lf 4362592287)) (node (lf 7986798631) (lf 747675609374965774) (lf 7986798631) (lf 7986798631)) (node (lf 3178869) (lf 1044949469739286608) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1153055660998295662) (lf 1138823)) (node (lf 10551816850382935736334) (lf 783712100156768284) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 141300197744825) (lf 140754333794312) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315742763) (lf 107762072190996) (lf 7315742763) (lf 7315742763))) (node (node (lf 900799099506311300) (lf 10939187240) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611234443) (lf 8264916051025648255006) (lf 11611234443) (lf 11611234443)) (node (lf 1958097) (lf 1044925283906158628) (lf 1958097) (lf 1958097)) (node (lf 17249001717) (lf 134151425392676) (lf 17249001717) (lf 17249001717))) (node (node (lf 1225023080250851336) (lf 15033720928) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16308936883) (lf 1008922871206674472) (lf 16308936883) (lf 16308936883)) (node (lf 48933972287513) (lf 1153002877594271752) (lf 48933972287513) (lf 48933972287513)) (node (lf 3391773) (lf 6789149506826970382372) (lf 3391773) (lf 3391773))) (node (node (lf 47832446984211) (lf 8265042144118633463824) (lf 47832446984211) (lf 47832446984211)) (node (lf 516157) (lf 8265096207105371308084) (lf 516157) (lf 516157)) (node (lf 942181) (lf 1153051256106614792) (lf 942181) (lf 942181)) (node (lf 3162443) (lf 114361021169744) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 9664225296) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 7895981168451274506268) (lf 1368227) (lf 1368227)) (node (lf 55531042054213) (lf 1130537656821645332) (lf 55531042054213) (lf 55531042054213)) (node (lf 1957999) (lf 7674674278363839266836) (lf 1957999) (lf 1957999))) (node (node (lf 24740957921293) (lf 954857689941966892) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390243469) (lf 963857187447685150) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085524113) (lf 1130538757541249062) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056427) (lf 13960085584) (lf 2056427) (lf 2056427))) (node (node (lf 936845489248239752) (lf 85771570872336) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101716973740197) (lf 7379562415175108132908) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827027) (lf 134149546344456) (lf 1827027) (lf 1827027)) (node (lf 3162407) (lf 8707691955289546227748) (lf 3162407) (lf 3162407))) (node (node (lf 963857191877664902) (lf 8264852997332330070040) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1466539) (lf 7822320312737077985344) (lf 1466539) (lf 1466539)) (node (lf 1876069) (lf 1153011673955860492) (lf 1876069) (lf 1876069)) (node (lf 3293529) (lf 1099008063262589036) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1543626759) (lf 954846689523949592) (lf 1543626759) (lf 1543626759)) (node (lf 30239724216359) (lf 10469425180) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646727) (lf 1441947) (lf 1646727) (lf 1646727)) (node (lf 7986913395) (lf 130851950936086) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171471) (lf 12080930868) (lf 1171471) (lf 1171471)) (node (lf 11142112669538808283150) (lf 8265105202209998159902) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102762089264516544363790356) (lf 1130534360702631992) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3195139) (lf 114362363281476) (lf 3195139) (lf 3195139))) (node (node (lf 46732801155093) (lf 9664004112) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 864786790262161454) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761885) (lf 8560036922513145774088) (lf 761885) (lf 761885)) (node (lf 3375413) (lf 1098975077242667046) (lf 3375413) (lf 3375413))) (node (node (lf 84122774184073) (lf 8264925054926368129048) (lf 84122774184073) (lf 84122774184073)) (node (lf 499757) (lf 123159530176596) (lf 499757) (lf 499757)) (node (lf 15906676933) (lf 8559964868217642598414) (lf 15906676933) (lf 15906676933)) (node (lf 3309923) (lf 1153055657374416952) (lf 3309923) (lf 3309923)))) (node (node (node (lf 40134926016521) (lf 774708756708950046) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833174537) (lf 8265096193911231774748) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101460473106039078920) (lf 16846274670) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16443662549) (lf 936831191771381782) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671497359) (lf 12886237248) (lf 10671497359) (lf 10671497359)) (node (lf 8781505959783715651726) (lf 105557411676200) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12618104422856315822162) (lf 17181139032) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3178765) (lf 16375513176) (lf 3178765) (lf 3178765))) (node (node (lf 99516339626117) (lf 8264925050528321617936) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772813353) (lf 8265096203806836424750) (lf 31339772813353) (lf 31339772813353)) (node (lf 14967038111) (lf 1153022668803866632) (lf 14967038111) (lf 14967038111)) (node (lf 3522875) (lf 1153051258119880742) (lf 3522875) (lf 3522875))) (node (node (lf 1286173) (lf 116558433779736) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 828747552714588168) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 828740402667782158) (lf 15638257831) (lf 15638257831)) (node (lf 3211639) (lf 8707908152260916215888) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 86441664369572064459407374) (lf 900805692213231644) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197728433) (lf 137998105247756) (lf 141300197728433) (lf 141300197728433)) (node (lf 15906726059) (lf 129752305074196) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 116559171977256) (lf 1006739467) (lf 1006739467)) (node (lf 24741897609229) (lf 7822203200455068467230) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663119) (lf 1130537657895387172) (lf 1663119) (lf 1663119)) (node (lf 17249001657) (lf 101166210285606) (lf 17249001657) (lf 17249001657))) (node (node (lf 97316511015049) (lf 6641512492847125954576) (lf 97316511015049) (lf 97316511015049)) (node (lf 64325255864371) (lf 7822203208151649861676) (lf 64325255864371) (lf 64325255864371)) (node (lf 12691792317210438467608) (lf 8707538817509052563464) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3522845) (lf 8707610890496253411364) (lf 3522845) (lf 3522845))) (node (node (lf 84023517546404981246148614) (lf 8265096187314162008080) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516139) (lf 963875879145439286) (lf 516139) (lf 516139)) (node (lf 106994141370981130044981282) (lf 792711609138135052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195219) (lf 127555160834136) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11074084997) (lf 89620398538776) (lf 11074084997) (lf 11074084997)) (node (lf 29140078370853) (lf 7379481341585722294300) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 138000521674774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909359) (lf 1062930883168370708) (lf 909359) (lf 909359))) (node (node (lf 95117487743115) (lf 810743601377476654) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577741) (lf 7822284265248361283614) (lf 130304007577741) (lf 130304007577741)) (node (lf 102158438002440724053245970) (lf 138001864065092) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 208914994790460) (lf 15973351534) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 5570224147) (lf 6641539514444890226704) (lf 5570224147) (lf 5570224147)) (node (lf 103916265447589) (lf 8265006130714777223212) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728715) (lf 792723703497785352) (lf 1728715) (lf 1728715)) (node (lf 3326247) (lf 1062939679261392932) (lf 3326247) (lf 3326247))) (node (node (lf 31337759301653) (lf 1008889885857480728) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056363) (lf 117660629778496) (lf 2056363) (lf 2056363)) (node (lf 7047258149) (lf 1044931879969292300) (lf 7047258149) (lf 7047258149)) (node (lf 3539291) (lf 140753864360052) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10134560903) (lf 89620666974236) (lf 10134560903) (lf 10134560903)) (node (lf 88858040197222780681601030) (lf 105563585773596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 126458200129670) (lf 13154607172) (lf 126458200129670) (lf 126458200129670)) (node (lf 16443662547) (lf 1153011674626949142) (lf 16443662547) (lf 16443662547))) (node (node (lf 25840603750411) (lf 1008905283517022260) (lf 25840603750411) (lf 25840603750411)) (node (lf 11142328850567594819598) (lf 1008900880973791272) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134705007206597) (lf 138001863344196) (lf 134705007206597) (lf 134705007206597)) (node (lf 3293443) (lf 130855037943876) (lf 3293443) (lf 3293443))) (node (node (lf 83418980840614172431630340) (lf 6641602564839673528336) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508503) (lf 963865983540707374) (lf 65424767508503) (lf 65424767508503)) (node (lf 123160135106716) (lf 828759097586679816) (lf 123160135106716) (lf 123160135106716)) (node (lf 3522869) (lf 828753596807315494) (lf 3522869) (lf 3522869))) (node (node (lf 828746454143238280) (lf 8264952076524132401176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559197) (lf 1130480481410842632) (lf 12953559197) (lf 12953559197)) (node (lf 15369543845) (lf 114358739402766) (lf 15369543845) (lf 15369543845)) (node (lf 3260777) (lf 1153035866970128452) (lf 3260777) (lf 3260777)))) (node (node (node (lf 79791760605869319544422404) (lf 86865915330590) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 810734797835272222) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638077641) (lf 16510050422) (lf 15638077641) (lf 15638077641)) (node (lf 16443416757) (lf 8707908120375079010326) (lf 16443416757) (lf 16443416757))) (node (node (lf 11745222795) (lf 13422362659) (lf 11745222795) (lf 11745222795)) (node (lf 97318524526737) (lf 123151745204264) (lf 97318524526737) (lf 97318524526737)) (node (lf 16577650899) (lf 140754334613612) (lf 16577650899) (lf 16577650899)) (node (lf 3211535) (lf 134155988795496) (lf 3211535) (lf 3211535))) (node (node (lf 7822122132367603810436) (lf 98965710602256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772715033) (lf 12080037940) (lf 31339772715033) (lf 31339772715033)) (node (lf 1585320401457348696) (lf 8707745983091911983112) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440961) (lf 101166881636408) (lf 3440961) (lf 3440961))) (node (node (lf 10478164998020038606860) (lf 8265105198911463276568) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 1130517864806744072) (lf 12953575599) (lf 12953575599)) (node (lf 2023655) (lf 1062927584633487374) (lf 2023655) (lf 2023655)) (node (lf 3342711) (lf 140753058463832) (lf 3342711) (lf 3342711)))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 140753863868504) (lf 155653)) (node (lf 990878240020267148) (lf 7084261378811794538524) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1441187619047702584) (lf 1071941932593037320) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047028777) (lf 1153052356020912142) (lf 7047028777) (lf 7047028777))) (node (node (lf 110511187370119) (lf 954849988058832926) (lf 110511187370119) (lf 110511187370119)) (node (lf 10920940896786378440712) (lf 954849988058611742) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1044949476249731208) (lf 1130494776941264932) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986798679) (lf 101166076067876) (lf 7986798679) (lf 7986798679))) (node (node (lf 6420178585566483398790) (lf 14227767331) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 864788446912544912) (lf 13422362664) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106603593) (lf 792710509358055432) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522833) (lf 134156391448686) (lf 3522833) (lf 3522833))) (node (node (lf 1237015) (lf 954842291477331984) (lf 1237015) (lf 1237015)) (node (lf 11511025036863824265240) (lf 109963242962996) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 141302345474257) (lf 1153035862943596552) (lf 141302345474257) (lf 141302345474257)) (node (lf 3178821) (lf 140749837828152) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 89619861667856) (lf 1409359877) (lf 1409359877)) (node (lf 999903581552459918) (lf 6420241642551826022428) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151792) (lf 16845537300) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 892973) (lf 738671708655091732) (lf 892973) (lf 892973))) (node (node (lf 13624254603) (lf 810742501865848876) (lf 13624254603) (lf 13624254603)) (node (lf 11068532857727317475340) (lf 98966650126366) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6510223433) (lf 1130511269750145062) (lf 6510223433) (lf 6510223433)) (node (lf 17248886969) (lf 129753513033766) (lf 17248886969) (lf 17248886969))) (node (node (lf 114910844559501) (lf 5829873768000938803216) (lf 114910844559501) (lf 114910844559501)) (node (lf 64325255864341) (lf 7896017206044386557996) (lf 64325255864341) (lf 64325255864341)) (node (lf 679963) (lf 101164197019656) (lf 679963) (lf 679963)) (node (lf 3490079) (lf 1044931881579905060) (lf 3490079) (lf 3490079))) (node (node (lf 118207768879239) (lf 7084252369413516525592) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548459) (lf 14227767350) (lf 1548459) (lf 1548459)) (node (lf 1925351) (lf 114358605185036) (lf 1925351) (lf 1925351)) (node (lf 3539285) (lf 17181311064) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074183301) (lf 83567380447256) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 7084360458003596869660) (lf 125906229502117) (lf 125906229502117)) (node (lf 125358554284229) (lf 1130538756467507222) (lf 125358554284229) (lf 125358554284229)) (node (lf 7449976913) (lf 11812388886) (lf 7449976913) (lf 7449976913))) (node (node (lf 95118293049477) (lf 11677491246) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 7896107270340352737310) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 138005085290612) (lf 1744981) (lf 1744981)) (node (lf 210014640521278) (lf 114361557975096) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14161207443) (lf 7822131135164449013776) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 123156845821996) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956932425629850) (lf 8707601867903835865096) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375405) (lf 1153052357497307172) (lf 3375405) (lf 3375405))) (node (node (lf 31337759285257) (lf 94568200896536) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575917) (lf 116561655005256) (lf 4362575917) (lf 4362575917)) (node (lf 7852564517) (lf 140746884317196) (lf 7852564517) (lf 7852564517)) (node (lf 3490145) (lf 1153035866164822072) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1171591) (lf 10940022812) (lf 1171591) (lf 1171591)) (node (lf 126455515504802) (lf 7822320292945868685340) (lf 126455515504802) (lf 126455515504802)) (node (lf 57730333745221) (lf 1269848) (lf 57730333745221) (lf 57730333745221)) (node (lf 9224480056519836713138) (lf 140749300744214) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87420906365067) (lf 116559171977270) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524477583) (lf 1008901980485435432) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098999269653364884) (lf 1130533262801600592) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3482023) (lf 127557308317776) (lf 3482023) (lf 3482023))) (node (node (lf 117108525670547) (lf 7822194185559232315408) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855654) (lf 8265006131814288850990) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778327) (lf 140749300629512) (lf 778327) (lf 778327)) (node (lf 3211577) (lf 1153029267886997542) (lf 3211577) (lf 3211577))) (node (node (lf 101165338624136) (lf 963853888912801816) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564735) (lf 10402988040) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 738668410120208398) (lf 7047274535) (lf 7047274535)) (node (lf 3408241) (lf 1153051260133146692) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1153055660595642472) (lf 1138821)) (node (lf 1302559) (lf 7895918118056491204636) (lf 1302559) (lf 1302559)) (node (lf 175926223028280) (lf 1107970729612066824) (lf 175926223028280) (lf 175926223028280)) (node (lf 128108541542600) (lf 91269397528596) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 110511187435657) (lf 95668450738216) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154468875) (lf 7084324430306089467934) (lf 3154468875) (lf 3154468875)) (node (lf 1663115) (lf 882795697320525860) (lf 1663115) (lf 1663115)) (node (lf 16577880279) (lf 127554355527716) (lf 16577880279) (lf 16577880279))) (node (node (lf 44531361898505) (lf 14362632278) (lf 44531361898505) (lf 44531361898505)) (node (lf 3691421747) (lf 14227767336) (lf 3691421747) (lf 3691421747)) (node (lf 48934106505241) (lf 792711608869699592) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326231) (lf 17181868148) (lf 3326231) (lf 3326231))) (node (node (lf 47832447000599) (lf 8265006115321614434320) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622745) (lf 117659824472116) (lf 12416622745) (lf 12416622745)) (node (lf 1153045214564942032) (lf 8707908112678497615880) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3342661) (lf 1062957276011003972) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 864780748316999696) (lf 2483134469) (lf 2483134469)) (node (lf 352291) (lf 7379472334386467536924) (lf 352291) (lf 352291)) (node (lf 614467) (lf 828747553519894548) (lf 614467) (lf 614467)) (node (lf 15906717868) (lf 1044931880506163220) (lf 15906717868) (lf 15906717868))) (node (node (lf 15944059559947) (lf 11544059948) (lf 15944059559947) (lf 15944059559947)) (node (lf 97318390292621) (lf 864777994169139230) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206729) (lf 1071947981182058534) (lf 15101206729) (lf 15101206729)) (node (lf 140753999036600) (lf 17181229094) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 7674638247921714299016) (lf 702640710331105296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93091568025198314593337364) (lf 11543167020) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810635) (lf 127552476479496) (lf 1810635) (lf 1810635)) (node (lf 3260709) (lf 7231952429390097743908) (lf 3260709) (lf 3260709))) (node (node (lf 7895918115861830975622) (lf 711652306692849688) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564843) (lf 1008922871206674486) (lf 1564843) (lf 1564843)) (node (lf 1925283) (lf 135249326424076) (lf 1925283) (lf 1925283)) (node (lf 3490135) (lf 1108013063494090856) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1006706695) (lf 10939990040) (lf 1006706695) (lf 1006706695)) (node (lf 1026919682161262724) (lf 7896017197248293535772) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125358554259588) (lf 16845668388) (lf 125358554259588) (lf 125358554259588)) (node (lf 202317522370640) (lf 10067050518) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 774704907479523466) (lf 864790095440904244) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1433647) (lf 123155906297886) (lf 1433647) (lf 1433647)) (node (lf 64327403610133) (lf 138001058037816) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248813248) (lf 130854232637496) (lf 17248813248) (lf 17248813248))) (node (node (lf 46731190509587) (lf 810727101253877776) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759956) (lf 810743594062610478) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510321693) (lf 6789149491433807593480) (lf 6510321693) (lf 6510321693)) (node (lf 3408175) (lf 96768164036646) (lf 3408175) (lf 3408175))) (node (node (lf 10330428896601853558792) (lf 7379481339386699038744) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094074909) (lf 8265096218100487585864) (lf 4094074909) (lf 4094074909)) (node (lf 15638241477) (lf 81373390077966) (lf 15638241477) (lf 15638241477)) (node (lf 3195235) (lf 8707908139066776682552) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1122313) (lf 963859940924637212) (lf 1122313) (lf 1122313)) (node (lf 31338833174565) (lf 117658213859356) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852041) (lf 15838961772) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852564533) (lf 1153022669743390742) (lf 7852564533) (lf 7852564533))) (node (node (lf 96216999387271) (lf 123151745310774) (lf 96216999387271) (lf 96216999387271)) (node (lf 7010555477762724118670) (lf 12080021544) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761367) (lf 138004682096728) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 15570108504) (lf 3211529) (lf 3211529))) (node (node (lf 99516071190661) (lf 7379481334988652527632) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730988573316399126) (lf 117659421818926) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1843423) (lf 8560117987306438590472) (lf 1843423) (lf 1843423)) (node (lf 3391803) (lf 140748629147686) (lf 3391803) (lf 3391803))) (node (node (lf 1302683) (lf 7896071238244798824472) (lf 1302683) (lf 1302683)) (node (lf 532543) (lf 747682759421771784) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 936845489046421518) (lf 16040927463) (lf 16040927463)) (node (lf 3277173) (lf 1062963868517204048) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 10551960965571011592206) (lf 810733698323644444) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197744817) (lf 10403020812) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449960491) (lf 114359142055956) (lf 7449960491) (lf 7449960491))) (node (node (lf 900803497552822404) (lf 105564055535656) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15772000427) (lf 783713200205316126) (lf 15772000427) (lf 15772000427)) (node (lf 1712271) (lf 1130533259848810532) (lf 1712271) (lf 1712271)) (node (lf 16577896681) (lf 135250937036836) (lf 16577896681) (lf 16577896681))) (node (node (lf 1225023080250834952) (lf 15033172035) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1089970077883973778) (lf 1008923970718318632) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 53332287234073) (lf 82472499068936) (lf 53332287234073) (lf 53332287234073)) (node (lf 3440925) (lf 7231871364596804927524) (lf 3440925) (lf 3440925))) (node (node (lf 30238650327047) (lf 116557896908816) (lf 30238650327047) (lf 30238650327047)) (node (lf 499763) (lf 8265105214304626065460) (lf 499763) (lf 499763)) (node (lf 827459) (lf 1153055654153191432) (lf 827459) (lf 827459)) (node (lf 3244363) (lf 1044949474571255888) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 963859940119330832) (lf 4630814725) (lf 4630814725)) (node (lf 1400995) (lf 8264916049926136627228) (lf 1400995) (lf 1400995)) (node (lf 11953940565910847266882) (lf 10403102742) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 909419) (lf 828743701202665492) (lf 909419) (lf 909419))) (node (node (lf 24740957888517) (lf 1008900880973791267) (lf 24740957888517) (lf 24740957888517)) (node (lf 130304007577765) (lf 1008893184392478750) (lf 130304007577765) (lf 130304007577765)) (node (lf 123159329702032) (lf 140754334040102) (lf 123159329702032) (lf 123159329702032)) (node (lf 7852630109) (lf 1441880) (lf 7852630109) (lf 7852630109))) (node (node (lf 1543675923) (lf 7822122127965194256400) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 105564659515436) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827019) (lf 135249057988616) (lf 1827019) (lf 1827019)) (node (lf 3211559) (lf 9002839860469435924516) (lf 3211559) (lf 3211559))) (node (node (lf 963857191810515078) (lf 783709901133512728) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466523) (lf 7896107289032050409536) (lf 1466523) (lf 1466523)) (node (lf 7315726437) (lf 792724803277864972) (lf 7315726437) (lf 7315726437)) (node (lf 3359067) (lf 140753327489132) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2617368583) (lf 963853888912908312) (lf 2617368583) (lf 2617368583)) (node (lf 56628003282983) (lf 954848888547098652) (lf 56628003282983) (lf 56628003282983)) (node (lf 14430052487) (lf 2056368) (lf 14430052487) (lf 14430052487)) (node (lf 7986896979) (lf 135249997512726) (lf 7986896979) (lf 7986896979))) (node (node (lf 17043571204107) (lf 12080144436) (lf 17043571204107) (lf 17043571204107)) (node (lf 11142328850567594852390) (lf 810742494416699432) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102762974726248130400632852) (lf 1130537659237564472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3219847) (lf 13154058308) (lf 3219847) (lf 3219847))) (node (node (lf 29139004465157) (lf 954842291477217296) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424767508531) (lf 900815587817996334) (lf 65424767508531) (lf 65424767508531)) (node (lf 15101305045) (lf 8707610875103090622472) (lf 15101305045) (lf 15101305045)) (node (lf 3424565) (lf 1107982276497424422) (lf 3424565) (lf 3424565))) (node (node (lf 101715094462613) (lf 7084360455804573614104) (lf 101715094462613) (lf 101715094462613)) (node (lf 499741) (lf 123159664394326) (lf 499741) (lf 499741)) (node (lf 15906676901) (lf 11812323342) (lf 15906676901) (lf 15906676901)) (node (lf 3342691) (lf 936856480538820676) (lf 3342691) (lf 3342691)))) (node (node (node (lf 40134926082057) (lf 783715955963707422) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999399) (lf 8265105201110486532124) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027399365) (lf 16375832692) (lf 14027399365) (lf 14027399365)) (node (lf 16443662517) (lf 1153035863883120662) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745239183) (lf 12885450816) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959783715618958) (lf 109955995058216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12617996333166656897046) (lf 1130533264412213352) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3195149) (lf 16509747288) (lf 3195149) (lf 3195149))) (node (node (lf 117108525670533) (lf 810727101388193808) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813337) (lf 8265105211006091182126) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826975) (lf 7674728314962298044424) (lf 1826975) (lf 1826975)) (node (lf 3350935) (lf 1153052357631524902) (lf 3350935) (lf 3350935))) (node (node (lf 10478020865789331144716) (lf 117657945423896) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228243487) (lf 1130504670667014152) (lf 4228243487) (lf 4228243487)) (node (lf 16577847527) (lf 1153022669206519822) (lf 16577847527) (lf 16577847527)) (node (lf 3252619) (lf 1153049061915164752) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 105014031999119) (lf 10469310492) (lf 105014031999119) (lf 105014031999119)) (node (lf 141300197695665) (lf 10403037198) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040943787) (lf 134150351650836) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885787659) (lf 123151745089571) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964941) (lf 7895990176750040891422) (lf 59926403964941) (lf 59926403964941)) (node (lf 1826959) (lf 140754334023716) (lf 1826959) (lf 1826959)) (node (lf 16577798329) (lf 107763280150566) (lf 16577798329) (lf 16577798329))) (node (node (lf 114908697059465) (lf 684626311821590544) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412517) (lf 8264925065921484406828) (lf 64324987412517) (lf 64324987412517)) (node (lf 12691792317210304249880) (lf 1153003977105915912) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3359007) (lf 9002758795676143108132) (lf 3359007) (lf 3359007))) (node (node (lf 87421443301523) (lf 8265105194513416765456) (lf 87421443301523) (lf 87421443301523)) (node (lf 417835) (lf 1008911876090232886) (lf 417835) (lf 417835)) (node (lf 1892581) (lf 81373255860236) (lf 1892581) (lf 1892581)) (node (lf 3375445) (lf 129754184122456) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221568645) (lf 774708756306296856) (lf 13221568645) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 95667980976156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940565910645915652) (lf 828747553654112278) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960495) (lf 140747421188116) (lf 7449960495) (lf 7449960495))) (node (node (lf 95118293049483) (lf 95668450803758) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739076749) (lf 7896071241543333707806) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 138002669371472) (lf 14430150867) (lf 14430150867)) (node (lf 208914994659388) (lf 16376004724) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 10134659219) (lf 711647909585862672) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 109962706092076) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056403) (lf 6789140484234552836104) (lf 2056403) (lf 2056403)) (node (lf 3457321) (lf 140748494929956) (lf 3457321) (lf 3457321))) (node (node (lf 48929945346069) (lf 6420241640352802766872) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056347) (lf 123158187999296) (lf 2056347) (lf 2056347)) (node (lf 7852630117) (lf 1062946278478807052) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 140753998577782) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 774708756574732316) (lf 11208302727) (lf 11208302727)) (node (lf 88859811120685952419553314) (lf 7822284264148849655836) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1646665) (lf 16845930564) (lf 1646665) (lf 1646665)) (node (lf 16443662515) (lf 792724803948953622) (lf 16443662515) (lf 16443662515))) (node (node (lf 25840603750407) (lf 105564055535670) (lf 25840603750407) (lf 25840603750407)) (node (lf 97318524510375) (lf 810743593928343592) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510330671253) (lf 1130533261996294212) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326211) (lf 134153572876356) (lf 3326211) (lf 3326211))) (node (node (lf 86321931657363) (lf 774698304369164304) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633258023) (lf 1008901980485500974) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826911) (lf 936845488643768328) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 8560118003799113007142) (lf 3359031) (lf 3359031))) (node (node (lf 84122707067016) (lf 864774695634255896) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685058221) (lf 698139315229851656) (lf 12685058221) (lf 12685058221)) (node (lf 9003074085041038983332) (lf 9530179598) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309929) (lf 1044942872669519940) (lf 3309929) (lf 3309929)))) (node (node (node (lf 79791760605869320014209030) (lf 864780749256523806) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112224777) (lf 86865042800670) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027399305) (lf 16846340214) (lf 14027399305) (lf 14027399305)) (node (lf 1103514964915290292) (lf 1153049058022850582) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 96217938911367) (lf 13422362691) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783057) (lf 900825483422728232) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430134423) (lf 1130537662861443182) (lf 14430134423) (lf 14430134423)) (node (lf 3244303) (lf 135255500439656) (lf 3244303) (lf 3244303))) (node (node (lf 7822230220957885309074) (lf 7822230214356251344912) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953542185) (lf 1008905279020384308) (lf 35737953542185) (lf 35737953542185)) (node (lf 1585320401457348688) (lf 1153029265873731592) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473729) (lf 1044936280431722552) (lf 3473729) (lf 3473729))) (node (node (lf 85837127663780156267462668) (lf 711654505716105244) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575583) (lf 85221278679048) (lf 12953575583) (lf 12953575583)) (node (lf 16577781927) (lf 1098956382189322254) (lf 16577781927) (lf 16577781927)) (node (lf 3449251) (lf 1071986461069115480) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286739) (lf 3416479) (lf 140753998102616) (lf 286739)) (node (lf 990895282651873428) (lf 7379409283991684235292) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1441187619047702584) (lf 1130534357481406472) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13282128667113555558440) (lf 82473304375316) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 84122371432581) (lf 963859941058854942) (lf 84122371432581) (lf 84122371432581)) (node (lf 10920940896786378424328) (lf 963857187447570462) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1663051) (lf 138000521789476) (lf 1663051) (lf 1663051)) (node (lf 7986798647) (lf 107763145932836) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 14228414548) (lf 1187857) (lf 1187857)) (node (lf 105564995960976) (lf 954873077803057192) (lf 105564995960976) (lf 105564995960976)) (node (lf 48934106603545) (lf 1152998479547695112) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178773) (lf 135255903092846) (lf 3178773) (lf 3178773))) (node (node (lf 17044108140563) (lf 1008885487811084304) (lf 17044108140563) (lf 17044108140563)) (node (lf 11511056563710483300376) (lf 7896107282434980642868) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1153045214564942032) (lf 1044909887320686600) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195205) (lf 936856486444400708) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 774698303698001936) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 6641602571436743295004) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231119024) (lf 1130493676355878932) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315693613) (lf 8560027921910960783380) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624270987) (lf 94568939175980) (lf 13624270987) (lf 13624270987)) (node (lf 11068532865973856059404) (lf 7822230222052832739358) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 53331750363153) (lf 137999850078246) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753999134952) (lf 130853024677926) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 114910844559497) (lf 6346382602065745772560) (lf 114910844559497) (lf 114910844559497)) (node (lf 64324987297813) (lf 8264952087519248678956) (lf 64324987297813) (lf 64324987297813)) (node (lf 12765570287955020955674) (lf 107761266884616) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3522847) (lf 1062946280089419812) (lf 3522847) (lf 3522847))) (node (node (lf 118208171532435) (lf 85772107743256) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548443) (lf 14362001462) (lf 1548443) (lf 1548443)) (node (lf 1990887) (lf 9395961868) (lf 1990887) (lf 1990887)) (node (lf 3359063) (lf 1062977067220303976) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221666949) (lf 864780748853870616) (lf 13221666949) (lf 13221666949)) (node (lf 810742502000967812) (lf 7379508363183486566428) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 116561655931012) (lf 140747891458070) (lf 116561655931012) (lf 116561655931012)) (node (lf 7449944145) (lf 101165136543766) (lf 7449944145) (lf 7449944145))) (node (node (lf 6346382602072256233604) (lf 963865988708352046) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486540) (lf 8265042151815214858270) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 64327135158293) (lf 138005219508342) (lf 64327135158293) (lf 64327135158293)) (node (lf 210014103650366) (lf 12348751928) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 7748434236364146507923) (lf 8264852992934283558928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 7896161321232462676012) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 9002749773083725561864) (lf 1810525) (lf 1810525)) (node (lf 3391789) (lf 1153055656032239652) (lf 3391789) (lf 3391789))) (node (node (lf 48929945329673) (lf 7822194189957278826520) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575901) (lf 117661166649416) (lf 4362575901) (lf 4362575901)) (node (lf 6778560549) (lf 8707908114877520871436) (lf 6778560549) (lf 6778560549)) (node (lf 3514795) (lf 1062950674377670712) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (node (lf 1035923583015338118) (lf 7896107269240841109532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166948361) (lf 2056280) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007157) (lf 7674674279463350894614) (lf 2007157) (lf 2007157))) (node (node (lf 96216999387275) (lf 117658683621430) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221927) (lf 98959670804520) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098995421161226388) (lf 1130537660848177232) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3514795) (lf 130855843250256) (lf 3514795) (lf 3514795))) (node (node (lf 86321931657349) (lf 8264916043329066860560) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 109962840309806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6376054815) (lf 7231952413996934955016) (lf 6376054815) (lf 6376054815)) (node (lf 3277113) (lf 936839987864404006) (lf 3277113) (lf 3277113))) (node (node (lf 237595) (lf 1008889885857595416) (lf 237595) (lf 237595)) (node (lf 4362592311) (lf 16845438984) (lf 4362592311) (lf 4362592311)) (node (lf 7986864231) (lf 1153011674090078222) (lf 7986864231) (lf 7986864231)) (node (lf 3457393) (lf 1153055658179723332) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1153056760107286632) (lf 1204357)) (node (lf 34636696838159) (lf 8264852999531353325596) (lf 34636696838159) (lf 34636696838159)) (node (lf 175926223011896) (lf 1130538755527983112) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925227) (lf 11812372500) (lf 1925227) (lf 1925227))) (node (node (lf 684626317392527492) (lf 98966985670696) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 94568603549726) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712331) (lf 1130511269615927332) (lf 1712331) (lf 1712331)) (node (lf 16577781975) (lf 129753378816036) (lf 16577781975) (lf 16577781975))) (node (node (lf 44531361882121) (lf 14362001475) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031301390908245950482) (lf 14362001448) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332287332425) (lf 81372987424776) (lf 53332287332425) (lf 53332287332425)) (node (lf 3424537) (lf 17181884534) (lf 3424537) (lf 3424537))) (node (node (lf 30238650327059) (lf 109960827043856) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526425) (lf 123157382692916) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668560) (lf 1153049057083326472) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375433) (lf 1071964475265761348) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4630618117) (lf 9663963152) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 94568469331996) (lf 417827) (lf 417827)) (node (lf 680003) (lf 1130504671472320532) (lf 680003) (lf 680003)) (node (lf 130307833233580) (lf 140749300727828) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 24740957888523) (lf 11543273516) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739125901) (lf 10603642910) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027399313) (lf 1130534359494672422) (lf 14027399313) (lf 14027399313)) (node (lf 140753864818872) (lf 12349472824) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 936845489248256140) (lf 7084252365015470014480) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93091568025196665124454420) (lf 954857684640120876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 2056413) (lf 129751499767816) (lf 2056413) (lf 2056413)) (node (lf 3309861) (lf 828752497295687716) (lf 3309861) (lf 3309861))) (node (node (lf 963857191877664914) (lf 6641539518842936737816) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564827) (lf 1008923970718318646) (lf 1564827) (lf 1564827)) (node (lf 1990819) (lf 17181016076) (lf 1990819) (lf 1990819)) (node (lf 3211609) (lf 140753059053672) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1543577607) (lf 10201096216) (lf 1543577607) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 8264952078723155656732) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1761481) (lf 11141341222) (lf 1761481) (lf 1761481)) (node (lf 202317522337872) (lf 127553416003606) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 774704907278172292) (lf 900818892459933748) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 25841409253391) (lf 7896161313535881281566) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 1130533261190987832) (lf 64327135043605) (lf 64327135043605)) (node (lf 3162371) (lf 135252279214136) (lf 3162371) (lf 3162371))) (node (node (lf 29139004497941) (lf 79168461406224) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 98967723868206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761941) (lf 7231871349203642138632) (lf 761941) (lf 761941)) (node (lf 3457327) (lf 1044931881714122790) (lf 3457327) (lf 3457327))) (node (node (lf 10330573011789929414664) (lf 95667712540696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 499765) (lf 8265105225299742343240) (lf 499765) (lf 499765)) (node (lf 15638241445) (lf 82472901722126) (lf 15638241445) (lf 15638241445)) (node (lf 3228003) (lf 1153051259327840312) (lf 3228003) (lf 3228003)))) (node (node (node (lf 22541666230281) (lf 1008895937198424092) (lf 22541666230281) (lf 22541666230281)) (node (lf 22542605918217) (lf 123155772080156) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 16846258284) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852433461) (lf 882787996242837526) (lf 7852433461) (lf 7852433461))) (node (node (lf 9731956871) (lf 900825483422752832) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959783715651750) (lf 954862082686615592) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426915254295) (lf 138005084799064) (lf 65426915254295) (lf 65426915254295)) (node (lf 3293449) (lf 15838576728) (lf 3293449) (lf 3293449))) (node (node (lf 117108257235077) (lf 95667175669776) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515577) (lf 123156980039726) (lf 1515577) (lf 1515577)) (node (lf 15101321375) (lf 8707691939896383438856) (lf 15101321375) (lf 15101321375)) (node (lf 3473723) (lf 8707908129171172032550) (lf 3473723) (lf 3473723))) (node (node (lf 1269907) (lf 8265006119719660945432) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 1130494775062216712) (lf 4228309039) (lf 4228309039)) (node (lf 16577798375) (lf 1044931880103510030) (lf 16577798375) (lf 16577798375)) (node (lf 3342709) (lf 1098992666073038928) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 10551960982613777399830) (lf 85765531172892) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557171377) (lf 138000521592844) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040960235) (lf 9932832788) (lf 16040960235) (lf 16040960235))) (node (node (lf 900803498022609030) (lf 109955995164712) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11745452171) (lf 7379481342685233922078) (lf 11745452171) (lf 11745452171)) (node (lf 16040730767) (lf 1071946881670430756) (lf 16040730767) (lf 16040730767)) (node (lf 16577896633) (lf 17181212708) (lf 16577896633) (lf 16577896633))) (node (node (lf 79724190736521) (lf 963886874261880899) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 783720896786710572) (lf 1482805) (lf 1482805)) (node (lf 12691792317210438565912) (lf 7674521149379438624776) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3473693) (lf 747687704002871332) (lf 3473693) (lf 3473693))) (node (node (lf 47830836371463) (lf 117657408552976) (lf 47830836371463) (lf 47830836371463)) (node (lf 499755) (lf 12885426230) (lf 499755) (lf 499755)) (node (lf 843843) (lf 1153056753664835592) (lf 843843) (lf 843843)) (node (lf 3293515) (lf 1062963873080770640) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9463472261) (lf 1008895936393117712) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 783712100693688348) (lf 1466531) (lf 1466531)) (node (lf 11953868501719538221060) (lf 16845553686) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 909415) (lf 8560117993903508357140) (lf 909415) (lf 909415))) (node (node (lf 9887652990688889487364) (lf 1008900885470511148) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915728511117) (lf 7379562407478526738462) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 101166882185272) (lf 1728595) (lf 1728595)) (node (lf 7852630077) (lf 15570698344) (lf 7852630077) (lf 7852630077))) (node (node (lf 3422724115) (lf 8264843985735028801552) (lf 3422724115) (lf 3422724115)) (node (lf 99517816152213) (lf 7822284272944942678060) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056415) (lf 17180983304) (lf 2056415) (lf 2056415)) (node (lf 3260711) (lf 1153022670682914852) (lf 3260711) (lf 3260711))) (node (node (lf 1253401) (lf 900803493189976088) (lf 1253401) (lf 1253401)) (node (lf 2056371) (lf 8265042170506912530496) (lf 2056371) (lf 2056371)) (node (lf 7852597349) (lf 936845488912203788) (lf 7852597349) (lf 7852597349)) (node (lf 3391835) (lf 1099009162774216814) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617434119) (lf 1008889885857439768) (lf 2617434119) (lf 2617434119)) (node (lf 30239321546759) (lf 963856087936057372) (lf 30239321546759) (lf 30239321546759)) (node (lf 1892567) (lf 12349300792) (lf 1892567) (lf 1892567)) (node (lf 7986896947) (lf 17181098006) (lf 7986896947) (lf 7986896947))) (node (node (lf 17043571204103) (lf 954862087988478004) (lf 17043571204103) (lf 17043571204103)) (node (lf 11142328842320922066958) (lf 11543085096) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 134704470319301) (lf 1130538758749208632) (lf 134704470319301) (lf 134704470319301)) (node (lf 3227907) (lf 127556503011396) (lf 3227907) (lf 3227907))) (node (node (lf 46731190509573) (lf 1008885487810969616) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339772698647) (lf 11677384750) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101304989) (lf 9002758780282980319240) (lf 15101304989) (lf 15101304989)) (node (lf 3473717) (lf 140749300875302) (lf 3473717) (lf 3473717))) (node (node (lf 101715094462601) (lf 98966247473176) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559221) (lf 8265105231896812109908) (lf 12953559221) (lf 12953559221)) (node (lf 16443547845) (lf 101164599672846) (lf 16443547845) (lf 16443547845)) (node (lf 3178857) (lf 8560226106682844512324) (lf 3178857) (lf 3178857)))) (node (node (node (lf 79790579942186610048679940) (lf 810737553727979550) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 774706000279437342) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638012101) (lf 16846323828) (lf 15638012101) (lf 15638012101)) (node (lf 16443547861) (lf 1062931982679998486) (lf 16443547861) (lf 16443547861))) (node (node (lf 96217938911371) (lf 954868679756480547) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 442408) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 140753058881640) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 2097240) (lf 3244301) (lf 3244301))) (node (node (lf 117110136348821) (lf 7084360451406527102992) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558569) (lf 864790088797044788) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843297) (lf 882780299661443080) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 1153055656166457382) (lf 3375425) (lf 3375425))) (node (node (lf 10478164980977407000588) (lf 123155503644696) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516143) (lf 882790748243132424) (lf 516143) (lf 516143)) (node (lf 1958119) (lf 9002947934765865107470) (lf 1958119) (lf 1958119)) (node (lf 3277175) (lf 1153055658985029712) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 729663413244969092) (lf 734170311808974864) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 855771350710796430) (lf 954848888546983964) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 869299194305118384) (lf 16845488142) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1941613) (lf 135249863294996) (lf 1941613) (lf 1941613))) (node (node (lf 5033287691) (lf 783720896249823267) (lf 5033287691) (lf 5033287691)) (node (lf 59926403915789) (lf 8264925058224903012382) (lf 59926403915789) (lf 59926403915789)) (node (lf 1958031) (lf 138000521805862) (lf 1958031) (lf 1958031)) (node (lf 17248985321) (lf 114360350015526) (lf 17248985321) (lf 17248985321))) (node (node (lf 114910844559503) (lf 7084234350616960499728) (lf 114910844559503) (lf 114910844559503)) (node (lf 64324987412501) (lf 7084360466799689891884) (lf 64324987412501) (lf 64324987412501)) (node (lf 778333) (lf 90169080578056) (lf 778333) (lf 778333)) (node (lf 3408159) (lf 1153012775078117412) (lf 3408159) (lf 3408159))) (node (node (lf 118207768879251) (lf 6420169582758764707864) (lf 118207768879251) (lf 118207768879251)) (node (lf 11584834534455200006170) (lf 13422362678) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1925349) (lf 90169349013516) (lf 1925349) (lf 1925349)) (node (lf 3391829) (lf 130853695766616) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000375941) (lf 783715955561054232) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 7822203199355556839452) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377215173) (lf 137998776336406) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911023) (lf 8707908119275567382548) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720901) (lf 864786790262095907) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304812884109) (lf 8265006123018195828766) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295916691) (lf 16845766744) (lf 14295916691) (lf 14295916691)) (node (lf 208914457788476) (lf 16510222454) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 12013707411) (lf 7084261372214724771856) (lf 12013707411) (lf 12013707411)) (node (lf 134702859493557) (lf 8265042159511796252716) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728667) (lf 7231862342004387381256) (lf 1728667) (lf 1728667)) (node (lf 3162411) (lf 8707908128071660404772) (lf 3162411) (lf 3162411))) (node (node (lf 31337759301641) (lf 6641602569237720039448) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150015983770) (lf 7896161332227578953792) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315693637) (lf 140749300662284) (lf 7315693637) (lf 7315693637)) (node (lf 3375457) (lf 1153029269094957112) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122439) (lf 810737553593761820) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 7896071240443822080028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852101) (lf 13959913552) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577880275) (lf 8707610882799672016918) (lf 16577880275) (lf 16577880275))) (node (node (lf 9961376916589078724614) (lf 109955995164726) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 97318524510351) (lf 864786790262095912) (lf 97318524510351) (lf 97318524510351)) (node (lf 134704470204565) (lf 1130537660042870852) (lf 134704470204565) (lf 134704470204565)) (node (lf 3350935) (lf 135253084520516) (lf 3350935) (lf 3350935))) (node (node (lf 99516071190675) (lf 7084324422609508073488) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633258007) (lf 105564793733166) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510338135) (lf 96766150770696) (lf 6510338135) (lf 6510338135)) (node (lf 3424567) (lf 8707691956389057855526) (lf 3424567) (lf 3424567))) (node (node (lf 101165338640532) (lf 900803493190090776) (lf 101165338640532) (lf 101165338640532)) (node (lf 12685058205) (lf 1130484879457419272) (lf 12685058205) (lf 12685058205)) (node (lf 1892455) (lf 127552879132686) (lf 1892455) (lf 1892455)) (node (lf 3342697) (lf 1062957271447437380) (lf 3342697) (lf 3342697)))) (node (node (node (lf 79791760605869320014209028) (lf 900806791725080606) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999369) (lf 864777994169024542) (lf 57728185999369) (lf 57728185999369)) (node (lf 15638012041) (lf 2097307) (lf 15638012041) (lf 15638012041)) (node (lf 2023543) (lf 9003074039953478221846) (lf 2023543) (lf 2023543))) (node (node (lf 10671480967) (lf 954873083104755784) (lf 10671480967) (lf 10671480967)) (node (lf 106114751766673) (lf 12885426216) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577650839) (lf 1130538762373087342) (lf 16577650839) (lf 16577650839)) (node (lf 3293455) (lf 17181769832) (lf 3293455) (lf 3293455))) (node (node (lf 7822230218758660702340) (lf 8264952072126085890064) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953542169) (lf 105565196386356) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585320401457315920) (lf 936823495189987336) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506497) (lf 1062950678941237304) (lf 3506497) (lf 3506497))) (node (node (lf 103914386137229) (lf 6420178592157042720796) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819226783) (lf 137997836812296) (lf 12819226783) (lf 12819226783)) (node (lf 1892519) (lf 1107963581578280974) (lf 1892519) (lf 1892519)) (node (lf 3187075) (lf 1099008059235991640) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 8781713156148537688168) (lf 77978150488493595035746308)) (node (lf 990895282651873420) (lf 86871887822876) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441187619047702584) (lf 1098963530357309448) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257865) (lf 8707538824106122330132) (lf 15638257865) (lf 15638257865))) (node (node (lf 110510650499205) (lf 1008895937332641822) (lf 110510650499205) (lf 110510650499205)) (node (lf 1400875) (lf 1008893184392364062) (lf 1400875) (lf 1400875)) (node (lf 1486246156182241290) (lf 828752501791981604) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 7986667575) (lf 114360215797796) (lf 7986667575) (lf 7986667575))) (node (node (lf 9346855575561) (lf 14227767363) (lf 9346855575561) (lf 9346855575561)) (node (lf 105564995944592) (lf 963880277192015912) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287348809) (lf 5534662808028219293704) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277077) (lf 17181818990) (lf 3277077) (lf 3277077))) (node (node (lf 30238650343447) (lf 105562780467216) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288703129) (lf 8265042163909842763828) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709958095056) (lf 1062924286098604040) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260741) (lf 107763951403076) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630585349) (lf 810737552788455440) (lf 4630585349) (lf 4630585349)) (node (lf 303139) (lf 774704901438930972) (lf 303139) (lf 303139)) (node (lf 1153027620096901296) (lf 1130494775867523092) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906717924) (lf 828759098391986196) (lf 15906717924) (lf 15906717924))) (node (node (lf 7453250302387237781643) (lf 864785690750451747) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068532865973856010252) (lf 7896017198347805163550) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5436416017) (lf 1044926383417786406) (lf 5436416017) (lf 5436416017)) (node (lf 140753999134904) (lf 134151559610406) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 792713258540826760) (lf 6420169578360718196752) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93089501971846011145191444) (lf 864785690750533676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827037) (lf 114358336749576) (lf 1827037) (lf 1827037)) (node (lf 3178789) (lf 1098975077108449316) (lf 3178789) (lf 3178789))) (node (node (lf 118208171532423) (lf 7895909108658213191704) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056381) (lf 15033172022) (lf 2056381) (lf 2056381)) (node (lf 1892515) (lf 127552744914956) (lf 1892515) (lf 1892515)) (node (lf 3408215) (lf 1071984266475061352) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221798021) (lf 900809545872900120) (lf 13221798021) (lf 13221798021)) (node (lf 1026919682631049378) (lf 98966515908636) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125357748953220) (lf 140754333909014) (lf 125357748953220) (lf 125357748953220)) (node (lf 7315726417) (lf 107762206408726) (lf 7315726417) (lf 7315726417))) (node (node (lf 702640716170477700) (lf 1008901984982138926) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8707709974640019669132) (lf 116558836432926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327403610181) (lf 1130511270958104632) (lf 64327403610181) (lf 64327403610181)) (node (lf 1720439936224313406) (lf 127555697705016) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1220629) (lf 774698303698042896) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 8265096202707324796972) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510321749) (lf 1153011673687425032) (lf 6510321749) (lf 6510321749)) (node (lf 3457325) (lf 828759099599945766) (lf 3457325) (lf 3457325))) (node (node (lf 48932092846101) (lf 8264916047727113371672) (lf 48932092846101) (lf 48932092846101)) (node (lf 532541) (lf 123158724870216) (lf 532541) (lf 532541)) (node (lf 15906709733) (lf 1153049057351761932) (lf 15906709733) (lf 15906709733)) (node (lf 3539297) (lf 1107986671322464312) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1237127) (lf 954852741669879836) (lf 1237127) (lf 1237127)) (node (lf 126455045701766) (lf 8265042150715703230492) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729259970569) (lf 15570526312) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852679253) (lf 828744800714293270) (lf 7852679253) (lf 7852679253))) (node (node (lf 9731956875) (lf 123151745204259) (lf 9731956875) (lf 9731956875)) (node (lf 131404458762415) (lf 864790088797028392) (lf 131404458762415) (lf 131404458762415)) (node (lf 9003002017000365523092) (lf 1130538760359821392) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3547567) (lf 135253889826896) (lf 3547567) (lf 3547567))) (node (node (lf 99516339658901) (lf 783705503623921680) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104703966975552176150) (lf 7896107279136445759534) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778271) (lf 7674674271766769500168) (lf 778271) (lf 778271)) (node (lf 3309881) (lf 1153035864956862502) (lf 3309881) (lf 3309881))) (node (node (lf 253979) (lf 105563317338136) (lf 253979) (lf 253979)) (node (lf 4362592303) (lf 738675560167014408) (lf 4362592303) (lf 4362592303)) (node (lf 7449927719) (lf 7674593210272011567118) (lf 7449927719) (lf 7449927719)) (node (lf 3482023) (lf 1153056757691367492) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1153055660864077932) (lf 1335429)) (node (lf 52228882882575) (lf 774704900767809564) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115691389105) (lf 140747891343368) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449976939) (lf 101165002326036) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379382255801213173892) (lf 98960543219752) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745468587) (lf 7822194193255813709854) (lf 11745468587) (lf 11745468587)) (node (lf 1827025) (lf 137999715860516) (lf 1827025) (lf 1827025)) (node (lf 135805928259798) (lf 130852890460196) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1225023080250851340) (lf 15033172003) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12148170899) (lf 15033172008) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332377) (lf 8707529810309797806088) (lf 53332287332377) (lf 53332287332377)) (node (lf 3375389) (lf 792724804888477732) (lf 3375389) (lf 3375389))) (node (node (lf 47830836371475) (lf 7822320286348798918672) (lf 47830836371475) (lf 47830836371475)) (node (lf 105565532881048) (lf 7896161325630509187124) (lf 105565532881048) (lf 105565532881048)) (node (lf 140752589652176) (lf 9003074032256896827400) (lf 140752589652176) (lf 140752589652176)) (node (lf 3457353) (lf 140750643134532) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483200005) (lf 10939924496) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 7822194192156302082076) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 137998642118676) (lf 1613893) (lf 1613893)) (node (lf 15906668716) (lf 7231952420594004721684) (lf 15906668716) (lf 15906668716))) (node (node (lf 15944059559941) (lf 954857684640038947) (lf 15944059559941) (lf 15944059559941)) (node (lf 103915728511141) (lf 954849988058726430) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101206673) (lf 1130537658029604902) (lf 15101206673) (lf 15101206673)) (node (lf 2056435) (lf 13154779204) (lf 2056435) (lf 2056435))) (node (node (lf 936845489248256136) (lf 7379400270195359711248) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 93091568025198314593222676) (lf 1008900880973873196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1810587) (lf 130851011411976) (lf 1810587) (lf 1810587)) (node (lf 3326245) (lf 8560118002699601379364) (lf 3326245) (lf 3326245))) (node (node (lf 963853893275631750) (lf 86871619387416) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2056383) (lf 109964048269376) (lf 2056383) (lf 2056383)) (node (lf 1089999768121016482) (lf 792723703766220812) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3277145) (lf 1071986465498316908) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2617319431) (lf 954852741401444376) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 864776894657511452) (lf 1368103) (lf 1368103)) (node (lf 1892553) (lf 16845684774) (lf 1892553) (lf 1892553)) (node (lf 202317388120144) (lf 129752439291926) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 774704907479523460) (lf 900818886352986164) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 61026049777679) (lf 8265096195010743402526) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632900) (lf 1071957876786708536) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3187075) (lf 17181376568) (lf 3187075) (lf 3187075))) (node (node (lf 46731190542357) (lf 900799095143464976) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 8264952088618760306734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241820701) (lf 747672310840082440) (lf 6241820701) (lf 6241820701)) (node (lf 3277107) (lf 1062946280223637542) (lf 3277107) (lf 3277107))) (node (node (lf 10330573028832560988168) (lf 7822203197156533583896) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4094009373) (lf 117661971955796) (lf 4094009373) (lf 4094009373)) (node (lf 16443613413) (lf 6789077437138304417806) (lf 16443613413) (lf 16443613413)) (node (lf 3260771) (lf 1153052358839484472) (lf 3260771) (lf 3260771)))) (node (node (node (lf 40133852274697) (lf 89620801191966) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241189) (lf 7896161312436369653788) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745161) (lf 15973179502) (lf 57730333745161) (lf 57730333745161)) (node (lf 13724904574675183108148) (lf 1153029266813255702) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 96217938927759) (lf 12885426211) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781442908838841073806) (lf 1008905279020367912) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65426781003799) (lf 138005219033176) (lf 65426781003799) (lf 65426781003799)) (node (lf 3326217) (lf 15972810840) (lf 3326217) (lf 3326217))) (node (node (lf 117110136316053) (lf 7822203192758487072784) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953558581) (lf 7896161322331974303790) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827031) (lf 9002839845076273135624) (lf 1827031) (lf 1827031)) (node (lf 3506491) (lf 1153049059096592422) (lf 3506491) (lf 3506491))) (node (node (lf 1269899) (lf 109961363914776) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 138000521560072) (lf 4228309023) (lf 4228309023)) (node (lf 1908967) (lf 7674674275065304383502) (lf 1908967) (lf 1908967)) (node (lf 3162487) (lf 140751447720016) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777399822) (lf 864776894657396764) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 141300197728441) (lf 85221547114508) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906726091) (lf 127553281785876) (lf 15906726091) (lf 15906726091))) (node (node (lf 900803498022609028) (lf 1335336) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1417261) (lf 95668115193886) (lf 1417261) (lf 1417261)) (node (lf 1958091) (lf 1130534359360454692) (lf 1958091) (lf 1958091)) (node (lf 17249001705) (lf 11812519974) (lf 17249001705) (lf 17249001705))) (node (node (lf 97316511015053) (lf 6420151563962208682000) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339638579237) (lf 95669054717996) (lf 31339638579237) (lf 31339638579237)) (node (lf 12691760790363645214744) (lf 675614716802023432) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3490077) (lf 8560036937906308562980) (lf 3490077) (lf 3490077))) (node (node (lf 47832447049751) (lf 123154966773776) (lf 47832447049751) (lf 47832447049751)) (node (lf 516147) (lf 954868679756480566) (lf 516147) (lf 516147)) (node (lf 942147) (lf 78074720927756) (lf 942147) (lf 942147)) (node (lf 3342667) (lf 1071971072335528016) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000343173) (lf 734172511369134104) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 7084333436405832597532) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 1130493676490096662) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927727) (lf 9002947938064399990804) (lf 7449927727) (lf 7449927727))) (node (node (lf 86321394720907) (lf 1008900880973979692) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304812916909) (lf 105563719991326) (lf 130304812916909) (lf 130304812916909)) (node (lf 5839167571) (lf 138001058758712) (lf 5839167571) (lf 5839167571)) (node (lf 208914994790492) (lf 15839133804) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 3422740499) (lf 711647908646338576) (lf 3422740499) (lf 3422740499)) (node (lf 134702322573477) (lf 7896071249239915102252) (lf 134702322573477) (lf 134702322573477)) (node (lf 1826971) (lf 6125057697579801018376) (lf 1826971) (lf 1826971)) (node (lf 3309863) (lf 1153029267752779812) (lf 3309863) (lf 3309863))) (node (node (lf 13745439023113) (lf 10200875032) (lf 13745439023113) (lf 13745439023113)) (node (lf 1400987) (lf 116561118134336) (lf 1400987) (lf 1400987)) (node (lf 7047258181) (lf 96766419206156) (lf 7047258181) (lf 7047258181)) (node (lf 3490139) (lf 140753461706862) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9597689991) (lf 1008889885857701912) (lf 9597689991) (lf 9597689991)) (node (lf 56628003266567) (lf 1008892084880850972) (lf 56628003266567) (lf 56628003266567)) (node (lf 1761415) (lf 16845832248) (lf 1761415) (lf 1761415)) (node (lf 16577896691) (lf 8707601875600417259542) (lf 16577896691) (lf 16577896691))) (node (node (lf 25840603766799) (lf 1008905279020367907) (lf 25840603766799) (lf 25840603766799)) (node (lf 11142328850567594852366) (lf 963864884028997672) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 117112149942421) (lf 1130517868833275972) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 129755526299716) (lf 3260675) (lf 3260675))) (node (node (lf 46732801187861) (lf 6420241635954756255760) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508519) (lf 954858784151748654) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832803997) (lf 1153012773199069192) (lf 14832803997) (lf 14832803997)) (node (lf 3506485) (lf 7231952430489609371686) (lf 3506485) (lf 3506485))) (node (node (lf 101715094446217) (lf 7822230218754297856024) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 16845766683) (lf 12953559213) (lf 12953559213)) (node (lf 16443547813) (lf 107761669537806) (lf 16443547813) (lf 16443547813)) (node (lf 3211625) (lf 8707800059272789360708) (lf 3211625) (lf 3211625)))) (node (node (node (lf 79791760605864921497911300) (lf 89620801306654) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 783713199668396062) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490495625) (lf 16509747227) (lf 13490495625) (lf 13490495625)) (node (lf 16443547829) (lf 140747555405846) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671480971) (lf 954868685058244672) (lf 10671480971) (lf 10671480971)) (node (lf 106114751783085) (lf 117653515976744) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248672278) (lf 1130537662727225452) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162383) (lf 130857453863016) (lf 3162383) (lf 3162383))) (node (node (lf 6641530511650192507012) (lf 7379508356586416799760) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558553) (lf 900818886352879668) (lf 35737953558553) (lf 35737953558553)) (node (lf 12986944728738600517712) (lf 8560172030501967134728) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408193) (lf 936849889374634040) (lf 3408193) (lf 3408193))) (node (node (lf 10478164998020038606868) (lf 8265096191712208519192) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516127) (lf 1130511267736879112) (lf 516127) (lf 516127)) (node (lf 16040911015) (lf 9076734911060837531662) (lf 16040911015) (lf 16040911015)) (node (lf 3309943) (lf 1062977062656868440) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1089541) (lf 734172510832263184) (lf 1089541) (lf 1089541)) (node (lf 999886538786652302) (lf 963856087935942684) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9445602264933595545776) (lf 137998239465486) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 893035) (lf 17181081620) (lf 893035) (lf 893035))) (node (node (lf 9597722763) (lf 783720904101576748) (lf 9597722763) (lf 9597722763)) (node (lf 11068316684945203691532) (lf 7084360459103108497438) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1071978771065159822) (lf 828753601303609382) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17248985273) (lf 11140792358) (lf 17248985273) (lf 17248985273))) (node (node (lf 97316510998665) (lf 83572547584016) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339638464533) (lf 98967589650476) (lf 31339638464533) (lf 31339638464533)) (node (lf 761883) (lf 91268592222216) (lf 761883) (lf 761883)) (node (lf 3440927) (lf 828759099465728036) (lf 3440927) (lf 3440927))) (node (node (lf 87421443301511) (lf 6641530511643681980440) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564861) (lf 954873077803057206) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 11812306956) (lf 1990885) (lf 1990885)) (node (lf 3424597) (lf 134152230699096) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074117765) (lf 810737553325326360) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 7895990175650529263644) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111478853765) (lf 1130533258909286422) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407344877742) (lf 1153049057888632852) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95117487743109) (lf 864786796906020910) (lf 95117487743109) (lf 95117487743109)) (node (lf 6936768500368374268044) (lf 109961766567966) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134419) (lf 138004279984232) (lf 14430134419) (lf 14430134419)) (node (lf 1711431637323710524) (lf 2097328) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14161191059) (lf 7379409277394614468624) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 116559775957036) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056395) (lf 738665111585325064) (lf 2056395) (lf 2056395)) (node (lf 3244331) (lf 1153049058962374692) (lf 3244331) (lf 3244331))) (node (node (lf 48929945346057) (lf 774702702415675416) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548349) (lf 8265096213702441074752) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 1153022669072302092) (lf 7315693605) (lf 7315693605)) (node (lf 3408225) (lf 936849883469054008) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10134610055) (lf 89620667088924) (lf 10134610055) (lf 10134610055)) (node (lf 88859811120682653817520134) (lf 8265006121918684200988) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 16846028880) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577880243) (lf 828759098526203926) (lf 16577880243) (lf 16577880243))) (node (node (lf 9961448974183116652550) (lf 1335350) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403519221931) (lf 11677319208) (lf 131403519221931) (lf 131403519221931)) (node (lf 1098999269653364932) (lf 1130538759554515012) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3416479) (lf 17181474884) (lf 3416479) (lf 3416479))) (node (node (lf 117108257235091) (lf 7379472327789397770256) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633159703) (lf 7822284274044454305838) (lf 65424633159703) (lf 65424633159703)) (node (lf 794719) (lf 1044931879700856840) (lf 794719) (lf 794719)) (node (lf 3473719) (lf 9002839861568947552294) (lf 3473719) (lf 3473719))) (node (node (lf 828746454143238280) (lf 10200989720) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12684992669) (lf 698140414741495816) (lf 12684992669) (lf 12684992669)) (node (lf 7449944167) (lf 135249460641806) (lf 7449944167) (lf 7449944167)) (node (lf 3285391) (lf 140750642413636) (lf 3285391) (lf 3285391)))) (node (node (node (lf 84122371432583) (lf 10940039198) (lf 84122371432583) (lf 84122371432583)) (node (lf 10920724715757726105608) (lf 900806791724859422) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 114912455598217) (lf 2097403) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986896983) (lf 91270471270436) (lf 7986896983) (lf 7986896983))) (node (node (lf 11745222791) (lf 954873077803057219) (lf 11745222791) (lf 11745222791)) (node (lf 105564995961004) (lf 954868679756480552) (lf 105564995961004) (lf 105564995961004)) (node (lf 1108007568553951382) (lf 1130538762775740532) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3457297) (lf 135255768875116) (lf 3457297) (lf 3457297))) (node (node (lf 7822230220957683957892) (lf 864770297587744784) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638497305) (lf 7822284277342989189172) (lf 31339638497305) (lf 31339638497305)) (node (lf 1585320401323098192) (lf 8560226073697495678984) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522881) (lf 1098979475960266808) (lf 3522881) (lf 3522881))) (node (node (lf 121506572181645) (lf 6641539521041959993372) (lf 121506572181645) (lf 121506572181645)) (node (lf 105565935485086) (lf 1044920334828765192) (lf 105565935485086) (lf 105565935485086)) (node (lf 1908841) (lf 140747018534926) (lf 1908841) (lf 1908841)) (node (lf 3219847) (lf 140753326932056) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p31116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24a272c4e50a5213a228bc4c90062145c3d687b10ffe1eec3c287f7087216443445181806e024a8bfc557040545f61ac8688a2f70d5412f51798082111a03ec22900f945de3c284c90ffe1eb428d51758b4e00728b9c4750c1545c63b987f8a2171ffc3e585988fd31fa43f7c7fd0fdd01f62f4910a80f701ec000807ca2df074c85c516d8e221c728b5c49d025d45a6013915ca2cf08a42f4835f04bd45962f88266a2c71f6c302514b8e62452a15ac2b505560ef28b0c5a90c7d457e15c80c88b6716cc302515d885217042638438a1fb11dc87e515b897613fa8acc4c90871455e1af914aa2ab1f6c03c86ed8f761bb28a9c059012545462fc914f80ba11628a6c035022a444a873c22721cd452e11491468df71fcc37d5149801a00240d441ab801206aa8a3c5e300aa097a8a2c7350e131f7c3844351895e43a21a6c35107420d328a1c553228315a42c3508780d2421a89fc1a10ae213fa89ec1690aae138a2c5c56b0b1544ee1e383d1163944e601a808d226f004406441b18362383c0e28ec48363070c0e48e14835b06c400981aca26b44d489b8e8b04ee3b1a89bc27b04fa3a0a89acd2b1a4609e468e51339a1a34c41928d1ca26308bc01f8244a25f0fa42b090daa25b44b470a8ec50372392a896d12d1c1e0704702512d838e06ec722512b827605da317c5530b0d18ae317859d0c5544a640487478fce1d1a893c5d90499449626b8542a247185431f4223874a0e7c2b68222a24303dc00e511f827606aa88ec59b0b3a18fa83dc6c90b1940ee81d82d68fbb1dcc3ee423b8ba241ea015c22700560a7411d511b8ade150a889c09f01913e567ca8f970c823e4a0b1c163222509a611885fb04d1109e1fc84268b1f154c225458d8b1e149c2c651198aaa43a288bc81b0ee30e743c0877086cb0d9488ac8150ebb1fec3ae51138aae102a847c3fd211d081e0f48206a2230fe431f510f8ada161a886c23305220072885c35704bd44261fc841ca20f0b9c31f51058e561fae3ef87ea84cb17dc02d82648e531ca43ff86eaa207410c3ea5101851e0baa618ccd3063e30c287fc8070f3f1fec3cf50fd8076112287dc227210208fa401c3e708091b7e40186df0f7e15e287cc3c5080d43de1e386b8886f10a421b50f59d023ad41378e96a1e70d5c57950f1844e08ea877c059011d43b61e686b88cb31abc32c50eb885216dc22f8436a1d315ac2c346598cb2150a873c31f0b7200bc11e47618b6e118c302473187061cc43fe8760a1cb04ec0bc40cf834215c411240cb8196002c06750dba1b615e2871c1e707de061c10a50e187ce42fa86fc3c70a92157486ec57b21b7102486cc7c30f8a1df2110c1eb0441109e14782f705e110962a3850d0aed06060f28579099607da0bdc17b001a060204bc427073e109204ac09700120252369c04508891b4600386d30da1435e05180c8a1ab15ec869c6c521a340943de50cf85ee41aa386c7fb0e1943362e58442a197173430550c98b7208ea133c23104cd431e26a84d90a85431611885f104c9430e23c90c18bde116285fc3c7081142f68558762a1770a5c18150a783d2429a85cc13b035d1d963ef8764a16f174422150b58ba2112a858d0b10c0942ce246848f09f6150a858d0ab0fad42be2ec8047088d1e263dd8788a15b1eb4855c7ff0e5142a627585168e5f04f41de46dd8dba1cba053c1ef014d0b6e17082db07791ebe3ef87aea14f150c1d382088dcf1c942bd86e70f8d42961d182f0a12f005c0d9471ba12e1c6a851c63105e142863de857aa13f17ec133509d846209a284dc13b0351406e2aa901aa1330f7c102509790221ef284ac17302c60072849c15f02da0072102c557040942463d5857aa11f15cc0f581010445423611885fd04d1422e1ec84228deb1fcc37a508383d2420a383c7df0e0d1d663738758a1131ffc3c250878bfa099a3d2c8110f49421638887be8e8b20143a247aba05e1efa3d4c7c50f551b8637087a8a1070f6410350818f121eec396507f8a2e1e143ff87aca0fb1e143ff87d6a0f71854314480f901e192a83cc7530ff6201a83bc28f05d941d6206880aa0e702a430e9066a0e3200c31186df0fc6193a837c64d101f203c40887e08fcb417431188090c961b8e37187e4a0bb0f3c82e506da04a2002835c3d7083940861c39020a0d308cc11a83bca0cf0a3c16250658e621ff43c1473d8eee1c4640287108e03415420246e58dca1c02367c6cf0e7a0a32831c0fb0445418625b84f4a06340c4327505f8c460a9282ec55120b7188c35e5059851e0f6c1de505783ca15440fb5055a05e1dda829c3dd20a3059c205504f860a0b12826c20704060f740be504b8aa21aea824c16f03c5411e2ea8448a08b1c9c821c7fd0e61410680e8390a07f206c81ec4050eff1b9c3bf47c98d9e1f242cc503b8d8a40e640b874d8fce1d323a4c8110e9140de09d801ca06b07ac11150338976138a818c7e3205f2014401502d83ce0fa4204821720571dd4814c8110e35409e40c87238f8a1c8a812c811101d408e05482c4a0430f5420e501f8812407640788110ee9406e1ef8206a0330f9c80bc3c503ca1024058877d03f210363728716840b07a40b48204881707a41024391881a0e44205501583ca152c1e281f68aff079c2b083e9042915f62bf851d0af9404e1bb83e50815) (ReplayFast.packedGroup 6 0xc2c1f682d70e9a1d028e7c4cd239d0ba603082e8a4a31f6c927c5e30c0949363b487430549492e01f8248a4931da440086b8a48f175c123524588260ef28b9c5cb22e548e62ec9238a48715c481a465b8cb60c4a920c0430bae0d14125523f8f4e13c291ec041088948ee2ec804708954656010804b23290d061a0824aa473011c22451d5a3aa08f28b1c6ed22c548ae167825ca08f0114823449b8b9648aa24cc499093548de19f824aa46b0c842e1823ca467171421b52318bde182a85ed0bd070547568ea8158a45f0d54579522d86620b6c846522b88ea111a914c2a90779489e36686f101694896018831f0479488e02a8355232d48862eb824aa43f47ec3eb521d8a4e13fa90dc3db20cd48660ce8144a42f016c8b252158b9a092288dc4bb2235466e25d919aa42714c42c352118066171421c831f0f161b7411e4439899210e2907c0590119483602c8090a4171764125520987ae1074903c3ab05891bd637a86d4a40b12043055203807611fc04852018bb209228ffc05903aa02328fec039048942c687385b9216147ee855823ca3f3017423e8090a3ef15cc11051d58e0e1caa3f3c5e323a909762f1827504b9008e0278275004510d6018843485d30ba43f351f58ca2457434487b30f0d47ce2bc876f0f7d47c640986c4a3df14c429c849e89bb137422551ed8b46189a8f5c3fb084547a629884e0a3cf0fec3e951e58aa643a28f1c2cb0601478618a838ea3bf106c18251dd8e6e09828edc711202941f602a907ca3b30ae43155177a2ee1e028a2c35f09da45128ebc5750d9547562db8604a3a716dc12f51d18b6a1812875c02d21d5473e2e08438a39b00b421b46fb8df6037a8e5c03b1e3d472602e8092a38f0f6420551c587f608728e1c30f028947065a9819716cd46fe01a8090a37b016c0484f1f8b96111a3fdc7fb1e3d1bee37d86d4a37714cc2c3426585ca09928dcc447088a175427151b78ada087a823c4dd208d46d602e90c0a36715cc10f51b18b8e182a8d3c059035d45ee00681aea24b40a410a50c98bea116232bc6ad0cae1aaa21ac4c90869418e2e88446a0bf02dc00e504d8d92025a408c813205e4172402c56d20691ffe2aa82028ffb14c427147fb9e4609cc78747f5a1d215ac8c447f385ca1f9e2fb909c8fbf1c1c00347d38ae640d23e8c69d012d17f62fe84588303152c0c047cf80ca42323e6c1e920991cc602787308f970f4482f47c5806a469a3e1c05722f51eee2f5860a8f730d5c3e547b7844e43220fbc1e503ed08460f38210842f079c10b423f844e08fa11ec227047907e60f281f883f707940fd41f383ca07ca0fac1e503e910ce2148432886b10a421a443b885210ea10cc1e7043108560f382148427079c10942618452098212cc22904b10976114825c84b708a412d47b587fa418a3c0c46322491c963c087248e331e0438c47038f021c0a3c8c7c50f211e863e287c28ee71f143d046db8ee61b6a377c7730ddd1d3e3dd874e8db31eec36c47b18f761ec237ec7bb0df91e3e3f3878e8e771f9c39d46ff8fce1bfa3a9c7fb0ea51dbe402876e8e7f201439f479390221e4a3adc8110eb50c363ef830c8f671f7c3fa476d8fe61db236bc7f30dad12e63ff84b88de71ffc379476b8ffa1daa366c7fd0d9916663e985988f331f442cc47978f9e16623cac7cd0b3114963dc85248f271ecc29247918f6e14923b7c7b50a4912e63cc84b8890f1e5c243476d8f26121a3b5c791090d1d3e3ca8486873b1dbc1ce47418eda0e7239fc76b07390c363a7830c851b1d0414646d78e7e0a32003c6d7000d1b5636a80068d9b1b3400346d98db2001a36dc6db000d45fe0f4917ea24f155488745bf845e449a132c23104c900ae2df802a819f07ac06750e784f2439a867c3f9219d46be0328266a03707a480d414583da0512331c6af0cc5098e1188262840307a4100420383d2080a104c1e904110936117824c849708bc1254247845e091a124c22f04910c4e11a8312848b08bc122421f83d6087a112c1eb044908760f5821ca0970f4c82551ad80ca427a86ac5f921a946ae034908ca353066c00e51a7823e02323b0c4630ec146962ff86a8a34701640ea80928593195c347425f8bc608a4881825e85870b0c1d182c8a31314ac24f517b823202328a3c525073a45ec3db514580aa08a48c49145228d44960189124a34317848819156a33f17448bc47178e2e0e748bdc7c50edd1ce63b98738a0fb09cc8bd476180621d8483e9124a33b016c0495103a20618128cdc56f09fd456611885fb04c5427e118909e8f3b20143ce5125885216dc8ac47dd809e18143ee80228cb31cf420141438cb2150c0a184c089b7136c892519984520b3c12e4439885210e28cbc22904bd45ee11485e322f5465608380768047008c0e28078a32703e400e51918146150a8c7c6170a8546362e7918b8c2a189a3eec7dd0ddd462609981bb033146060eb9180a30f1ce42cc87730fa5126e24d8542a1ab019c27e84588fef011422347cb84e2013c3fb470b8abe4352002c5e50c1e1a243f887f90ffe1dcc3e5870b0b3200140cc51858b821334337473184e20d5c398807c8def1ff437b476990221da41ce5183826606ec264803102b1145e21481c70a2d45c601b808ea10f08c484347f78bd201f432887858d1245c439c44e983a2)) (q (ReplayFast.packedGroup 6 0x46143e483250c1a31cc5f343b389ce0e941d98c5d06960acc9334bff88b64d7a21ccc6b09ce07b40f58c13046e174c10782b30086002400f8247062a421c6338c8b17fe2fec5ed85b708c610e426487870e0e1ebc8c18bdf035206cc0da90a898cf319c13a8c4c9827139c8438c1298bb31745f38beb04d62fc2640c2b30c5530860798128982730846098bfe98e70acc3144c5d98ba09dc1388c8098bb327c1368c8698433084653826d1921308613a827b1901304e5f5826f17cd275e2f891b089cf304c90b8c4d09ce315413589d683df07b40f788e50039304e2738c5518ce09e44ebcc490b463142273c5370a7a139c0ea805d13ae427c27f85fd011245d413349d789ce075429b853d13ae4d8c8da46958d2a13fa4ebcc51228e168c62444e789ce07b40f58c3300b206a22d1c039041d139e97e801f007600e401a803718a2139c2d4859d0b4618ac14b8c13189231642e289d718ba308411f872d0f1248cc875845b0c16319a610cc210a5e14f418a832518e6138433d49d7824a11ec04a44e7a5fa00dc01c803b1842316462483a50a5e0ecc29e86270b9e0d3c2738c73064a13344eb81bb18c54bf602e92fd0c4e4db60f681ef26d94bf60f681ef0b5600728a3cc4d04de319a107c2b325f90836106820f228d0d062eb8340a3ab170c19291d4a6f70d5492d5379a08a43c28dfc121237d4dde17191aaa6eb09b403b53738ace085a9b8c55107a61af29b7d02b080d4d863bb84028bd700542f593608fbf1f7c0ac536d8b4200729b5c5d1007611fc22346bf82a21afa9b4c03703b94d9e23e860aa6cb0afc31553638d3613fa9b0c5c7076614f430a85af0d421a6c33151738bde45ca9afc5c723da182a126c04304994d762e98626a6b701148955359895a04c29abc5e10c094d5613881c900f145d60f681ef22e918b62d1862ca6a70d5c5725351859e0d5c5aa534fa1f610da645cc8b008e00ec5f34c8b97ea00e4645534d8ac20e529a5c3e9080d4d260348266a68f17442e784dea68b152496840a58aae029404f8543074e081a9a1c54b25294d060d281a700394cfe2af81e50a961dba126c34504994cf62b881a1043d4cee2b881a104414ce62a59330a66f152c99890850af14cd62a59331210a15ea381c7030f8d4cce29c853309fd0e5610b82a78e3615e2151c2a7072a0a8a998c3cf016207e287fc0a901a204b235fc54d0cda1afc87f932f896e1414269532d8c723eba995c167069941e66a18f3d04ea3c62197d079065d4ca62e78629065b16a433d424d8bae0932179c39b06590bbe17983ab05dd4c9e2b7819d09fd4c960b4917ea5ff0f7497f5323815204a2990c16909c14c7e2aa9052a63b4074361531b897e051298cc3f906014c5e01b8090a62b1b2493b531387f20f64988c38d0d921082987c52909fd4bde2b383f70d0e4bda986c3d5070e1082985c06121194c26144825105a54b9e9738806a60f18e4982c3f70ace1b12981c48b014d4c061fc82fb08394bfe0b38200a5fb174c12452fb8aa2188c29186bca567051c95952ef87f24bba8b0c5a522c14be62aa8350a49b0a2492652f7832e1b1c8138218a147034485152f58ed21d0c150458b8aaa162a979c38908414bc67948fb30ee7174c1234757a0f20ca23a8c55324ed148e144880110121d243a386e305a60a84137864886570cac3a887570ed21dcc29184d2a5df0bec81052ed85120a92975c30b25d319b494952e78f3e134a96bc48b25ad4b9636c8798a5c70fac361504d871a4132970c3cd0cda1aea27ac7a909e94b7e1ef80c10402056c0b2926f0a5601fc00e910d257a046405352d9817e4b6296ec37b08094b6e31c86c4a5b302e400e52d781ce029a96ac79110154b4e38086baa5a31014967d0550d794b362aa901b081600f405d815b00394a4e1e692930d754b2e3ae871ea593175422352c78bee098a961c3df25851e8e1368f4c8eb31e8c3ac832ea58b1c643d152c38aaa49ba960c38d08394af60608201257a0b1295fd2bb057d40c62aa92a08d6f40c435b52bd857e059495dc5d304954ae61e985510c3a1af295bc16706954ad6371864c88470f5c17b8422a56719941a5436384a20d8a958c0c104014abe1c68096a55b12bc2c6458b895e162a955c14706994aa60b7834aa54f154c1a8480f8c72203a935c59f24d54a962aa92a38d924a862b585888ebf1d343af529f90161e842bb529d80ce426a407c80f0d894a6e311905d22520a823a0c30b04a21d043a682d2a5071a1c1859282a4eb0ff493a529987ee1b0c94bd027042d4a560a681f6a52741e4195529187620b02947c4bb09bd4a361d582c0a51741b4825528982ea102a943d06d0d754a163c88818a507445c363528185f6108e1fc8422a4ff0fe4178527d8aaa471a93dc6870d8549e63649272a4ef15a42c4527581de2012939c5530b1149c62f882628f531ea440c526f8182081a936c04520c549ae2d48626a4d3010c12252678b9a091a841c5552105499612382450b36002484e52638aaa081a28dc4c90a361ebc0188787087149860e8911ea4bf173492ec039049146d623e91b4a4b748d419090bca4b300cc91a908122b907fe01e817f03d207fc2a152578b961fda81bc05f206d495609e83128dd316e401286eb0dd242ac82187b7047a09741e4828924a7178c027825d232e) (ReplayFast.packedGroup 6 0x10243ba902514ae45745399121019d08262a28208a873151482942938d620a4c1de543787b6090c33b8348a8230f7497f90510a4e151435d8665256e4cac1d49410a76f159c9db543586b60b4a372c6e5022150ce400880d215240f28d4c19f235150c602b8090a85f2c6c9c58a40a85b188c14482a0a8572b2c06b8b6ca09f02a430e904ea8531c743889056a84f4fe482b537f87ce0b649bf90e0a84b0f6c1de834704824432a11c2430cee0d32a10d38d1691507e548938d1419500ea018b2ea24303f4890520d83c648340ee541d8cca506e25d913ca833154435e54178eee1dd40f2918306121da2a0ac3f3042d504e81786bca82340d401f9112a32703fc8c9540783da0c3c82c436b8aa20f4ca0381f685a30b441cd836a81f719dc35440f581f603d2a07c24102d60d327b3cf671ce60d547e1540d86f250229ccc0d707e64e62a05cdd526163a62a04c2511d31501e83a904aa80b035c55953b3868e199415893b2a8074e3452b54018cca1aea9ffc5590a854ff60b0817100394fee8158210a7f31cf420453f7a05610229fac34d240213929f9d02b042d4fc61f383e91539416e5a1905b17a14fbe0548bfaa7db27d41bb8ba6a7d73c1c77e86411e0127e64fc8197136103d607a801ca7d3057400e53e793ca2eb40c48ab2a7cb199433c93e48cc70c4433153e58d721aec311854d168d4f8e0218248a7c3188c5a153df8cca19e435d904b0a9a29c29eec55114d94f6e35e93d9901a1dfc20453d7861e00729ead2b50ef54f4e1ba8f82841302a410453d1878e4f2420387750eee40a481786bd0a3a15449e58a56a79f19941a746e58dca1df2030c2ed00c20bc29e6c04109054f1620593c5040d4f2e4d490e314194f261f483e51565485601f9214a78f0f9c9dd406180c2099a9e2c03d01914f0e103840b007a444a9e0c73d07214efe6e98b0116c62e6c98593bd84a23a5a9ddc3e516b54ee60868d9ea76f035c10b53b5832e08429d9c6bb0a8a08229d8d385069d4ebe1de9069052616ba9d6d36f21c548a61ed833124514eae00b81aea753411411e53a79a423a5c9d2c05b21194e8e1818ebea7430c1c75f539f8c463ada82dc54d20b5472e2ab91caa73b0f94380539b828e199427253998aca085a9cbc3e9042d4e561828ebea5130f749445393832e4e462b28214a71f05bc272538d8aa24cc29c5d05d0aa241d4998538987020e429c3c6231e014e161d882c6a7070cd4163538185860b1c1478304a6ff1d243ba537d87ba102a9bbc56f093d4d8e1fa880ea5370f4c94d52df98324b7a052c1e901494d161e39344a6ab013c9aa517788c645da5f5c46317d54c9e2ea8442a5b70fd496d4c9f8aae327a603c55d180d2f6e2e18bda8d7f0f3435f5321897e4c9a970c4bb26414a662b39298a56f0f7495b529587964a52011c46f004548ae027922aa2bf01048af44b9885a12e2186c22d06190a36115828c8d9f08ac36746d784561b5a3b6c42b0ed9121e21584868e9f10ac3a7476b88561daa8c2c567230945761f8915c97f70f4c5fd4bf580ba2fd2919c0332465473e2a692e0a2d311948b440318062473a930c05924c149be1ef926ea513155c94452fd87f62012876c70121d91ed60f587b4a59b0f6410252b38ae6427a26ec5d509b9480602392008bfb01a42fe45bf808e16fa94ec3f72052409493d529187f64cea93dc567244b461410a867d030613fa8fac56d0b11474e857919f057d472e2058207013e42528c2c3f70d85460e1e985510e2240bc0fb92b3209545d62a6814f07a607da8aec56324f5451e1e18402a153159c8149025042a0d64361509f87fa04041124ca78abe15e264fc1750cf2138a648c3df2599306606092fe982f15742a585788a43306460b854286b7409436286c10a420d6c3b44c8b87ba08123efc09900521f7a640c56503120852639c0f10251109e2b0857b0e161ef43189029084e034410b4c678ae630ce0789034982715e4605d0d10d85301e2809060980743642bd4bff87b64a441a44bfb8aa207e21b4c1f90e32203435e436786d20e5c1b3425d809e09725fac47b237d137602284dc97e311f48e54beb84e6474a5efc059027607440d74bdb864a08f24f1c35504bd10de2e2843693c3061c6194437806610da3c3c0330b8a43c2306c5c70c4d10de21b908121e117ae2e292248a831744313453d88e6418a29bc473215d145e84886bc88731eac35e41ef83de31421d9c38b035907be635843903de0ecc6408c4904da31321d9c5410a6e4ddc4eb83b30be20ede1728262876711e424f41efa10e139c5fd852f0a7a2fac1d98bdf03de2f6c0dd83b717e231740ef826b06aa083c28b8c8b09c213244f043b797be2f6c5fd81bb17d614dc29e869b09fe302c1af84ed03b6278a0f7c4e707662f7c5f58bfb076e14dc1d6853d17ce317434d84ff181617a41af84ed0c1a07bc2f58c030c722d6407f82f48c1b139c34d8c0b17f6007c0228bf517fe1e1a1d9c4e70766183462e8be78086083a306c1d30c191e1e35091f5180d18360f5929c8767139c1d9851718ba1a8c6074517808e083a1d9c4e717b62fec5fa8bff07661a8462e820f00121a4c5f88beb03da07ac60581b306ae17a4275851687672ffc2738bfb17b600c42148beb0452171c60385c122ba1e0c3c387eb07661a6c60585e90ca2))) (q (q (ReplayFast.packedGroup 6 0x1eb63d68ea7a8d22d6a3d6c1050f5a274454e806d1c170de40c38e451a46452490747ad8f5a0fb474c83790f871f0c4d8403190aa00c46e7485789961f7a390c56707ee39ac10a83570e4620648c24031a61a374401881dd028e059c3908b5b153a29041fb856707a6415c3879029204a42a410a918506be3a62390c3db28d21eb474c8c4f189a39041ac8ea90d2e518475040319ba250042758105030606740d180310f5a2d6c54e83f70ace085439087230e7620648c2867d06ae315462b942510ae078c691833504da3a0a42bc06b03a2215c1a68e830d3a09bc7634857846e0cdc8d282848f5b0944a34403187b63a646268e9f0062517ca334031989a215c74c81b503a20244a328e0b08b614643d6908900624f7c1a6403188b60cdc753803108ee3a6aa00d46d28d250041288c4ca8db2d6c5b98a9d28d715941fb915d032e4ecaa00c3db280251a41288e99189e39041ac8ea90d2e3a840ee946184f2518473f54699566518e1f987c2a8030f6ca31946502ba49840d9805f2802519e8d382a9077a2f941388c4ea8cb0f6c1a583470d3a0aa41de8c4f18ae09cc6345463861e06cc02c805f28be500674c94011ba9517e0f18335234f469c13b82711cfd469e68f826b1a393a8e751827304e234aa751cea104fa347a6e8cae315f22a1c1f687c290ab373c42a8b0f174e37449488b73118e4c343438ea31d9a1a44a0794109d47231ca08940f10ae1a7434882731df537461ed81eb04a2313c834930d2822215e74c824127be503a42ac10510aa27445718b5b00da0de4691809523ee511c187844d234d21560f58dcf07b637442108b0f10aa27940368d1f17ca348c1358d1d055234a41de81c7066a343242ac25128be347c74c885510ae01c413e82771d4239fc34b82b31d523a7c75186850d021a1c28c861f0c421ebc3cb546185520cd41de545f80da51526e8cdcf07b604146e8842123ee01640468241006e0d345d382511d324f7e73f82790d3a3a826e8c3db020a26e48fb8059011a1f14120803704020d3451083d30cf24f7c588880b081a45d26e7c1050609341e6838dcf04fa3742a23c3db00b2511c046545d828e077aa2dcf611aae09dc78e54118ae60884a089034a8b309e473f54478482511aa2bc6c32306204aa2ac25106f2352aa29c4a720dd0d9e3ae8366a8a300d415f542587b60ef4a12816b221951361218bfea72b016c1335027a11a4c2c032821c9f3b3e747cc86411f351f0e31c93b7204e4c12067c40107d60f1ca26836d080e1de43868777205e1dd48129029272a1f0c06789f528a651440368b0ea8a72e9c9e58acaa8a30db45d3915d25662f4c0c181cb039e327c5e8854d289f132c35d544d819e4fb43658ecea897131c7de544996da09445d3543f8ac64b6a9e8d14923fd41862829060a797159c8714c9f8976327a914cd4704de363282cc3e506ee101a3e1c0cf0d9631f49ca8ebf27da3b3c1f5943f0ef61cec3bb902f0e221dd48148105078e4f7c78589f5161e01b469a87c327a2416452b8a0d0ace4f2a82cc61d1d7e01b4767828f18fe0f6c5fd80a9058e08dc914828505ce17fc9f547c3812a116c63f8297062a0ff482c922906663a5470f85c3005e08fc396878900623b7c01d91ff0f8608729cac6cb27294f3e0a393cea88f00dc1a35445a88206baa21d1050cdd5106187813b068d50fe1c88409078a26a41bb8a56a87b0f1c35d543b812a34d2a19c3a9061e448481a542b83420772a10c56f0bf9507e33c834ca82f19e40b7834c8be717cc3475411833644820f9c14702de07dc0f9854f01622d1aa02c3ab058d033e1c580cea72b04149ca527b897649eaa01cc7f20d15006128940490db2b8c06b8a868413015c02f81da819f21b40b383dd019e0f1c08283eb0d9610243ba8777204a1d1481794112806188c35e82092801500e548918527ca19f4353504f95224e2c506486d819e413c1e383eb0d9610243ba8777204a1c44a01915d10da4f4c76790a9283d501e9c58a56a8031ae415182370cca4caa9d9d027042921b6a108a728f6b08d49eb40cfa09e1b2c43683eb078e10243bb902f0eea409481483db02ce0a3c0678acb26e64c140688631210e0bd417783a927664ada067c0cf0f6a3b3c1ba88e890db0fac1e384090eee1c443ba902520521b2c1ed8297209e0b2c4368ecf28020dd452b8ab311ce23ac2a8941717f607dc2b39373260a00a4055821501aa18cc14681330db1500657c90a9150d21b61e383eb08121ddc81793df281e0f6c1fe94010696460c0ae886d287550061e380cf07fa0fac2048777205e4f7ca07877b0e761c4414783db052e0b2c11a830f28761544a0b8bfb0d7a184405480ab0c3a0b1c14682370dfa082c16580f528020dd45d354019be6041c070805304fd033e1fe83eb08121dd48128af922ba2c4c08080cea0a30faca1947b587b60ff497f90510176030c293852d0f6a501c00e50a3a60a428c9b953d383424aca9bfd07517f5413e08286cb27462db41e383eb08121ddc81783db0d96413c97f90511d7e0ac42a294012655413e1f583c708121dd481493b70eee4094365810527a6413ca158ab30c723b3c9bf83570d814f4e1ed918314ae0c149e98a20a09f0f1c1f584090eee40bc9ef940f0e220f6c11a83a907620c3ca1d855117f6413c35e543b87d6) (ReplayFast.packedGroup 6 0x4bfa018c0ff00620414183945693631cf48a340ff871203fa488d14921dd07ce203902b279503fe07f81f30062041416e83071d590b769f68b9b291227b207fc1f3006203fc5598a91150e26c43118379049f18ac76440ff974e0fbc01881f31b6a0f446a892890ace03fc0c1821520b61c7207fc3d502ea0fe4210803103e610746da83d11aa24a249f28631049e05c40b082dd02c205c40ba93b301fe03e448853b38762382a16ec03102ea07a408293b305ba03e41de852d27894ece08293b3040e149c295849f1c1612cc14a845112214ece06482951c15093e0188175020a08049be91390a52149c16b83b11c16034488993b3049e522c01f869d22694f96982881320b740bc82d53b381a24a64827c67d09fd382e84382f49b6b36d45974d5183e600c4082904f1aa236d406594070c56188c6d44db5820a271c56c8db51c1507ce0f992ff20a614ac0b38031159607740c183f70ace08543918819260a4ecc5e9915d174d4ece31881e317ea45349bb5137806a44dc04841f38062413c6a883ef0ace4ecc0c182150e3a40a43918711205e20648c2867d292600c41e981f327ca0d340f1925f0d514ece018810529324574a4d81e103ba113402e93b2a93729cc9c58b48a93300c440990250e2207740f99493a92628ca0f9c03107a607caa4bc3e508054aae33292aaa92b17342e4834ca9271c3c9c68a6ca923062c0c38ad0a91f18c406882eea90f40fc3625303852a4c0aa42c4892235520e89486b8a5974b2c1b05297a60a0fdc2b3929684930d1ca478248a903174c314547f8d0e1b1aa3dc63d00ca0baa1aec3f10ace46141ae8214a8db00f401f834c8c7b18f41784d1d9a56347c1378d1ca86b51ec4e85407a80e2d0a0bac175020a00c4a3f4db5938e01b456c4d0b93ca01b457c4175871205d2681cd031a16041c0858db4a80f02c4536524b897e150a80cc3c3081105d680c948302ea1b2c1fd83dd29021072488c911003913d62b1868722ba141425b818b09e90b5ea47924b068d05d6018940702ea3a9c1fa83d10512188c31c942f286a200416b86bd0e9a14743e1c81725b505d6a418a9d0062501c31183f707a21b2c80c946d0ade52443e19485290e1c743328174a9234b34829905b0a524a744005485953a52144e8548f868e175c1a5548d8c563adaa19c5732865522e1ee8171069a00fc100548986f22c02a41c031290604149d14175a05e1af42a2854d16e205d4819548787a2188c35c8801205252169e58b5aa907025ca40c10500620c02a03d407163551d638f870d039551ce8129184a03340645365469a8e61af2a1ac6230e861f84a3a542f87ea1d24a1a50198aa251a4a179019290151c61f58408853f0a2414f542f806250baa37c571044951a6018946916c651bc59c5469820a00c4a17947107f60f54a34548180622d0aa3fc30328ad51f682a904aa8f701b4571547987f640d2a3bc4a7022551d63e581090c9551ce28e86c48fa703443e954718062518c827546f851202c49c687150e8e1f2aa03d46315213546a038b2e9a9709e47a64d379a9634dc13c8d50a8d30c0420e54518a7614b42704ea39d46348c74c82751d8d3c8e2598ee89e1f153ca284d39833e46ca3d1cd391e461e8c6af410f81a2043a69ccd3904ea09ec7875467a58e3d52a32c54f078a51460a781f6a88f09bc74c51a5846e469231ec63d04ce0baa19bc3b1066e0b023e1c7c313a14f46946841e9a7334e41378d488f5b0f6c12094508e430fec21042e18bee18fa067c639148100c617080310e420fe40678b9b07fa2af40828b010f5a27b403681870d9634d49e88e548f5b0e2c170c0310e420fe40678b9b07fa2af41d4810516020b844f6806d030e0de472294471a450b86390803107f21eb417094568a6714cca30c0bb014d1eb606780310e420fe45808b9b07fa2af41f183a907b61b2c7558d071d9e1eb41398f0d14be3bf434992b6a8af1b2c75f5401a24246ca914c3d320ad1c860678bbb071246ac39046d58dae1b523d6c56728ae460c1af92288e4300c41fd8dd11d4e1c8404b8ead1d2e0d5c1398ebd0d2e3ad2390d1ab00620fec753803107f6374420983a907b63aac3d68ecf1a0e09441aa827304e23c3454e87211dfa34d434981d106954efe1288eaaa76705ac048502787ee159c9d993049a0f3aac1ab8ece8063033c0188bba849f2a1c57c8b130d0e4a62018c389219e033c018824f07124efc8138d06a77f2d8c55e80d7277d341e067940116c600c468380cf28022c02a2fc1bb1a2150962b9940b8442017c81a54018712093a9efc3db02e2030c1004d99811a366401b8200a77b2004812915ca74f3a5c6e982cf1d71366601a808c9a17342c6cc810d1bd5090e1ed8242a4531c7410a4d039a16340c0848d5aa41f09441bc8f469b9f0ec415f424f819e00c46e783db083a2c04756824f04c64e9c2f8827d1d69373e1ed841d16c60f6c20e8b011a0f4ef45cd486da452355a018c0310712373a121c2430b920d22018c031049e4564985908d00ca483c43693a504c617c4846806526164564963824f03c2341c4e88b5b00da0de46914d07a8d2341c06b89b10c720de47654d079a0e4f7ca054dcd90264572436c86d15f2502c6e693df86b2377a907d027006146960a3834690ab015c048800b020500c642a80311ba2)) (q (ReplayFast.packedGroup 6 0x4dcc18b8404819f342c06783d905b22bbc4be8c3315524a041fb8567169e2dec17582fd116d0bae5778b4f16f62c94175874d0f850b6606783d91a160b6437a8423130a0c2c4aa837107e225c431c825106c6266c2b78741128a159c5198361030e415a3a0c3fb0ebd0b6606783d90e8230cc94094c707b24a044738acb16da271c16c908b86e22e9a16cc2d9174d271e9f3856703ce2e9c18588b304a2271c0c3836114671d7440a92da91d753243a148e7950e2be456c8ae303ce47c23a0c741019d22ce1f883c929f51d06685895512ca08e41ec95111a162594311862b1e811bd606082fd0402422c1d582bf064f0b1402192ba819f033c5c642eb8c724c22067c3270dea033c3a5874107f203cc147908705d51d065108a57116e290237ac327019e28cca4f8a20864f033c95788b30e82033c3a58c3327ce342c37a8423116e2a7419389d0916f18e4a3346f5852e239c4758ab30dea52cc5ad48b3819e4abc3a080cf0e9630cc9f388b3293e22dc54848b3965e188c11c92f08e83033c3a58c33255e2be454383cb13720534a1493ca819f1d2c61982fd05f6531ca8294751166295c5198a41019e0f243a048b38e9630cc17e82fb298e342c45994752a322d6c58d83710472492458d55198e9630cc17e82fb298e342c4599475298e4bec597837105b151d6a828a8715b22b8c57c91f18ace18e418594f123e122cea6393e71166283452b8a3305a62902459c8b32a3122de19389c6916751d445989d1064e2d6a459d2fb116622dc37a5519950e2b6457182d315f14bee31c83cf25f5539e84981e2a93f08e49f092f0a8eb2a1c5488a9d283308e494dc28925351d2e6858996864f0c2c0a683270e9609b4a3a5249871a4922193c30b079605349e5949f064d415e4908971130a255416cc38d05b11d2e1fb81870e951bd631c83cb260a204c40c87110e462fec82b81750132054c0a480b501b61bd2924c62324914b2e1e98711205e2feca0c80a929cd30ce2b983fb18651d2e96593ca8d8f40a43ad876904220b341b042d38c72159c0f3830b07e253c414488130e3a1d2c363821506be0b4aa8bd06d0d7954562e7832d865a189aa89c30b29e1544689892690401527631186bea7cf527457789b906e62be24fcc9f927cd543e1e3902ca5c3155c970550da9d216baa48c3551ca927e6a4889f8a937526c57c8aef06de2c02a85c0c32a13059410055079b3e34840838dd2a8ff09ac743511589ce0b1a32fc65f06250d8e1f8868728fe44541b1550583ca079c50654679f6e0944a3355038b9e19eaa76d03f22b951261e3836f239e4154401475f844240d40c180d106c21d7c16a5435a0720b52954c679255149ee1b882d984a20b649638f609d4f065c1b24dd1a11e0c02685cd0b00622e32685cd0b1ba22eec1f583c108121dd43bb9029204a40bc5d3915d239e2b2c5e98bd10ade49ea6e8c1051d7e423c1824d0ba9da0f5c6858423071a1c847678ea706e23742685d4ed08462c3c68594491a69342ea1a8d0b0c72094478392c71d5551269d294491d5554061fd91f6a9ff0fc4a3f53b787ea4edaa04c37128114c6698c8420a4933f343b98f3485330f2414c8321062e4922a3ac3f10ace061ca3a47558eaa0a1c3a382a0a8eb51d410a54fd84723a02a7dc6390e830a243a054f980860afaa7bc56f2539461e114918704b553d61e386bca9e701048894d39a24234e400e532f82a24cbaa78c28907921cfa8f5c3d923d553be87793768d7340bc35c831b8e8a1cfc18d82a0a9db18ac9f08f00a7830df49e09294a9d73a0ca54d4a920ad53a600c80150205539e30e82c2a9cb41cc3bb54e387420b12330c661097e0c4aa59c2f707f20f5ca5941f387ee07ca194c30b065146262939188a90f0faca4354e188f6023aa6fc6ab05921ab2a6ad4d50d89537600b800d018d428e814902521454a4e336854d02a24a4aa6dc373064d51fe2b1947ea98b415c8258147298952b6825867d29595366a539075239d53561e994d4a9af0df432c9294a9ab204c40d903da95640f2960c3fb2581534e01a80c6a9a3166c31f54cf83160d92a5bd4b70ee95336814902502ea4c14068863105e9532e2f785aea993409496d54c787ea0fc45ad54c58cca40caa55c3d329550d961f8868706ca4572a61c14902a61b6aa60c3e9081152fe15f94bd8ba652d2a5dc03f2973173412554b7a05205d2a5ac039049552ce147907310261c7485142d98c723f3a16ac2d907320b52a58c5cd058552be32186bca95b199435354ab8e2240bc82b8323209552a6192904aa94f0f2c2a7815703ed26c64d8938ca5d315440ab92e8a09f12ec827507387a61544388902f20e5428e1fb90a2a7270fbc9c9507397f641cc35e54a58bda1a3aa51c71103ed482e023920aa9431c4c3a98326a93f1d4c38f549da93a2dec1bf89e4a93b0de41b889d8a937526c5bd837b1735526e1b883751701107e1fc82f7083d526600680130119524e33a85aea9130dc47b05473858a0b0401f9220a8af159c10a54478032003c0635407a88e3b1a9f6c03f007a0d1a9f2c10b1a414ecea398774a6e70f0c150517ba0b645ec06450ef889a12ca152c3c3054942a60048178a0b7004400480c89b6b159c1fb82149aa30fdc854417587ee4dca018c175211e00c2124c24900720d1a07fc16705ae) (q (ReplayFast.packedGroup 6 0x4c7499589b515e60e044ee49b586ea0ddc4da532b9f7a3f3479a862300664d3a98ec34d028e4caca0b8b9d07ca4c749e8c3c7284d4da69fc9014a63b28645318375210342047e4527b8a02305a8dec3eb0ac64c74a3a50fba72a3daa868d0d5210e39dc1aa8f6aa103512c7e84d6f824a02426b2cd65098e35ba7bac14709c93c962b0857b21a24612219c4331af51c86390809707ae0c026abc6f5262d302e13b8f248e9700cc135874b1eea1cb4263878908751d2e11f826b06423dd22cec55f181510ce79b82771f7909a6134859d0b96171c2e686090b621a6c3498697237a188c93d874b26d20254aaf843327a20bdc6ab44338c4627bc4c6806d1af6351c6b88d930066131c219837f21f5355e04a9081123e01c46a38d7104d646ac6ab555f967642044e15369812e554c17e8b3f167614444e1474b8c461d2c9b484b32abe2cec28989c28e974f84aaf874aa6d34da4aae84a31676557e17e93d0a6d30254aac8d831d0e09dc7e1527b8c464da493d84b30e965564aaece871fb23fd4aaa8033098e556e87d843aaab3128c254898caaab3a1c7fa83211f8549ee31180972aaa0bf417d8b1f162e49ec5955369a0f6554caaa84af209a4a8429485270a5614b42aa955920f64134180936907ae078c0f0931102760eac0ff82c6aab30bdcaabcb3f163e53645165369a09a0c041eb931107562fd416351bd8d2e171c7804f719f9a3d041358f70961b049404b42698b3a1734304869b0d2e09a458691ad9f9246b479d42698b3a1a5c2e6869b1f923cec1358f6b1f4609a48d6c2771b1109a602d826905f6182434d91ad26d246f2586c0951e763f241358f6b1f46016c17d82688b3b172c2e385cd0c12167434d86930bda1a5c58650a9802642a2a93d1bf03c54f461eb93d0a10342040e484651f7942066b881c121aa346a808c1bd21aa39da5ffd08108752c36808955716062c3c585854909462ffc2898507136e2c3494884bb0abe2a04a9384de97ff2c0c58784a31ffe3cec8018fc91fde188c19084b315aa2bac17e8bfeaaaf555c336842115d5555e5818b0f0a1a400a808d5572aa655545758b0b0cda403c3118ad508462b7c31f86392021555eaab8b0288430f54a8e8420aaaf1634aa989b71616144425789b7012a25440378d88aaab547498655538aa6554aa93c5272a4d554e26f85310b1155461d1839f0926382a876c3c10c4643b2aa7c18707de0a9aaa6c55320654d1e00580090112539a8c7d3470c4e1ac48c7516da45245b410a554ba52a45b464054cf8616533aaa4c4ab21d152dea5b8390a59f0f1c31192cf2031445e144911725b54b9e8e7866d25cd551e1e581f6aa8b0fd46095543848a091c004859b04cd4ed61f793b4a7bb15249ee53438aa647d25edc02f17b54c0e1e5934281f303e4981525384ea494a374c2750dd1109e1fb8426841b079c106435b87e20d6a941c3f125054af61ef92bc8a2f152428b554194d614045344b5187e22d42a9bc3c52a6d51362e4944ca1a7151c6c24add87d60fd456e4d858abe434c2bc4a7d95e251ac53e4d759aea117c6c2553f87a21aeaa9ec3cf03f110e621c8578aa7705ac12083468093090402454178716505aa9cc01100120332a9bc65903f148660ae9218aa6b15242bc55338baa112aa98c3e9190154be3888bfb01520f6ca96c2c50762460a811d18317f60ec481150f987d243e2a0ac0d7282954ae29a853f093d54a60338458aa4f4a74850471b8e3615eaa92d37708b1548e9b98444aa43157c86e551f8b36116229cc5390a56138a605cc0b0af554761d4839f0691546e0b381e2802f005c00680c8a98f08bca63510987aa4422a8cc4a514c153ee6908eb504ea3a5a7e9c4671fa553ce1e281f8a98f08cc160549f8a8e2edaa49d0d50d5151d61e39470a8cf143c5e15219897e486292cc46524b150f685784430da617541a65429a85227a42848bbca853143c28089ea9f8f0fac6db4e6786ee399c7e3835f1eb1501e1fc91aaa7d3152c2a38a68a6e7011c9b9433787b60cda609c55f18254f9e1e3934aa7cb22ac0588862a4330c3c90c462d8b3618b29ecc1ad02894ee685793b8a7af501c74153b989c20d1426f53af87b64eba9d8c03502593d6e7758e9f04e63b12797c03d27d1368e01b93e9012501260b580489a1334246808da3020e349a680c1090216340278bc05d0072024238dc71b042934266ec8d97021a34226e9cdd327ca3ac2153c561054e0852788c0b1140d35ae1f493f29a8300e4a184d3b80aa278a69bcd411ad634ec137827b1a6d35ae6a0827d04e634da69dcd3b04ea3c426a0cd411ad609ac13b8d369ad73d6c1368d6a9a833cbc78b82711a814eae0b5815d22414dce1ed8041008a4ec26acceb1277234826a4cd591e8e3d3413e8d489ab34dcc6af82731ab14dce13a82711ef54bc618792f089f313e424c52f182ba0512976c26b1d014aee246911aa50353cc270524987ba07a48f8d06927ae0ef282bd055072136de1e393d9287928ce6db829d1e41271e2bd871b042d266e2948144872b15841f4839491d70e041bb894c91cf1e842be48b78a2601bc25284708dcb1b941c847c380224eaa3afc55724dd1d06078933c8deb004c004817e8d8f0fcc0f386c68ce319c4a4942eb91d64bb216cc3e70ace0f0414492db1026206c3a294f10efe) (ReplayFast.packedGroup 6 0x2efc5e0850513d94b9625684828067089c2e2803325c955f61e092dcaaf715247e350d98a96329c86c90d0a3b7476c3df557981de0ff4178c28f05f20bc2abbc3c106fa101a882c571220943461e290d0aaeb03449d355738abe4b6aab8c3f51b7941de1fc82f720ed55a606082be9ac30f3c7874c0b9efa302c6b0532b87ee32027b7c86d04da09ec7b74d4ba6563a523fdc7fb2ad209ac6a55319a632025a88bc3f5222d428685190a0aadf157c9b1556d8abe35c2ab5ccd5191e32342638c98aabf0ee4aaf55699e8e09bc7bd556787e21c2a882c0ef220955961eb92c0aa2f545c982556387d24062ab0c3e70811557e66a82c0aabb0fdc6c2555b811604ba0fac147015207d2880c2f7220155561ec841caaa30fa41e28408a9a30f04a4b54cbaa6240ac9a554818a960f146d8545ba1b2101a9c7c3f32a954b1633c938e89a7529c96284d2a89719b470d54278cda3a429e6cfcf1c294e569b8906d26094b4e1e392d2a6ff0f3438091cea6f741548e753758116078a9aec73d03ed4bce1fd92f2a69f0fd46c2532b9a6a09b475551a7895215ea7a2d1a71e89496e3df9243a05e473a91bc37b072148560c1857ea39b0fec92151ad870e4422880c3f92201463e293840a8ec700cc3b1471b8ac20fbc38d510587fa40d2840d081245143ee115822d0e7d2ffe1f98bfe8f3f051c91447138e261e7c26850d187d6101a840d07526e14196332814706d540469bf9370a01f131c264836a9feb00d49e6420d8b8600cc1068df29fdb05440a68a1c9fcb016c8c04075820e01d203bc04b021611b403b4fe387a2188c2a486bc8d670bdc3594fd18b7a47327e7cfc91c22131c70d4fc98996132476d4fc389c24b2427144d98b9e110c26c84d5231e189c31585810c3212cc36582fd07ae474a30ac61529a2189a7dec3d30e024dc265bcc9d04e632da7b3c5870d953d0e23b90ae99ab3d0c66a8f6718d10b8e171952a9ecf191c7a18c691ece317c2488c709ecf190466accd51ecd3ee623d81251e2d3d9e7b38cc099f7166c3474cf799ee190467d4f71989e09cc62b4b05960a19b457442e18d620b941704f678d624d727b2c043246d335666a8c6c9ec7049404a4f61845219441af85990e7209827a1c22f0b9a3cd279bc5fb0d1d2fe65fc846917f93cd635886af299500fe01f82b1022e444a67eccfd0c823bfa66ac6b105665202621c68719aa32c41aa8c429e673ccc66c845f19c13cce231846919ad39fe666936b199139ae2ea954c9cb30f641004df3898e17043374335866a49526f2cd1d04f609d473f4dbfa57617f2363c3e907820c2c20186c70ee936f631c870a97ff12a406b8bfe9b630fa42b090dc9ae30f44311851697ff15842a489c696ef158428b46b387ae41ca21bc4370d651e1e3bb877d0f071c4481787a103030604825476b8ada0fec11047638b8a556a3a5c02f0b8608fa274c059006e13a2359c5ed0c1510ee448889306de2232219c02526e909a6158921481c31a5c34d8ece805b10ec09b802d086e172c2e686090d361a4c2f6869721aa09a49ca843308ba3a1c01980e11ece39cc7fa81c124b510ce7378f6315ea0d547de4269886604dc1348125060a3ccc1834433805a172c2e385cd0d361a4c34b86b30ec642ac3a58fcd1e823f8c219900e8e9704dc34b86930d3616c42e685cb086e00b421d86b30ec642ac7c7845d1e5200cc015823d1b7a2fd4aaa46b38bda04dc9ca860921aa10ec01685cd0d361a4c34b8f551cc63e0c7948fb903820d54190838288771a5c7d18697005a04dc21b86b3024a163421d86b589462c3a359c5ed026e4e5430490d5005a10dc13485cd0d361a4c04a8305060e47e40da8f33003e1ad43598fbe8d6b129c4a846b39d0e3fb4738937b1ec910ee0928ee0886700cc91a41378b961a5c09b8fdf0d2e04dc6c486970d36182409b8fc9005a173434980271e76404480190d124b504de01684370b96171c2e686090b621a6c3498697026d0836882823c826f04dc09ccd9108ca3f8a09bc13708ca3ef40e48fe51e6e43540128e6f24b60d548438f62826f188c6a38d931af6131c3c3803317fd00b621b85cb0b9a1a6c2f6869701c200b421991ad08ca351c135934928b500b634b802d01c217342f68f3b04d643ea016c0e10b9617342f68697005a3cdc13593951ec500b609b862301c210dc2e585cd0c1216c434d86930bda1a5c22e955d272a1d2c78e90d517ea124c2488b771b62379472c80551e8600b41aa82cf0bce10ec8328260826f171c2e6869b0bda1a5c9ca8f7081c310dc2e5869b0d2e3f247de84651ae210dc34b86930d36171c7e485cb1f7a117421485cd0c1216c48408fc31e6a3f347e8849321aa2fd411380330c3e188c35a86b31be639ac2488dbf0876014404c8fcf210e1e0c3668f610dee1dac09c8137059e0384367820ca63b0c947184f459d063a641368d229e670a3c2e385cd17ea1244aa882c69e5700cc11f4b779e6e3d142638f3a936b3ccc79584c71e5910de13485cb0b8e173430485b10d361a4c34b89b5175e10dc574932b06ea2dda21bc6970d261a6c30485cd0b8e172c1348baf078e16c433e843706f63ef47e88fcd1e6a0fac21486690c3e089c96e92330eea1e0c81287c90c6a1b0221bcaf306de3ef47e68f350c4610da4eec6350f9126d65d783150b62))))) (q (q (q (ReplayFast.packedGroup 6 0x183403c8373243e493a306c5b922c515062f185b904ee440a290c04f0dd2097226cc03b08ee111a21cc5490abe10e2171c54d25cd0b8601d844480b7421c170805b18fe33541dc83bb074e0ed47b882e30a822fe436e872d0c1a14845f48bfd1812118c5fb85d5208e13648bc834717ba30045ec82c70ec1148666a83b90a7e0eec1d385350a5a0ed429d846f08ce323c6768cd90baa411c26c9179068e30bc67482c70a421d8618f829d15a51cb6665846f17e51b765f6846f1949183666a83b5074e19941a48f710dba2fa4190860d21aa2f841aa8ae48dbb33541da83a70cca0d247b8846f191e00943c492350e5a1c9c86a904320fa30f22f0c55f1002202c81287a10d8a19142bd454185c2016c62b8cd51ee2313c62590f30b7231ec86a87b885db0dbca4b42e380b631fc2a082e300760ebc1d3852d00ba024436e841d21d21b2a171c05b18fe0b842a082e3196e0bb434885e11972118c65e45e195e614d429d84ff18862c1a176c05b076a31fc170854105c6335465b83a70a5a14ec1a484df05da2bcc5828cd3195e0d5462042ed80b633541708541196e31fc1dc83a7075e3ccc02e8bf509220afc17685e1006e024436ec41d095e1b2a2f0c4a119aa0ed41d383490a7e14d4296853b0646429c5698adb0fca284a171ccd5196e0e9c29683b50a7613a41a3888f09c217841918aed21aa0b8a2f0c4e90a7614b444784e119aa0ed41d3834707721abc33d85cf0582178401a87ed15a917861d3852d00b214d41d78091083a1b2c25785868a830b8402d8c7f0a8237cc36e89dd09d231943488ac11962309c2f08761194600ec8dc4ac198ae27742748df318ca1b7461185e30b72439c0e3831f0ec21cac85587650fae0e0c927835708d21a446738cdf26d6124467e49dd98ca313c62b8c3506aa01545f58c5b0076411c8dc454185c2016c66a95910a8232246478c8304e6277419184e9186e0d5402a8beb13c632342348e8709224dac64b86411925277666a8c89190609cc64789dd186e07041aa914a8a83016c17089dd0a811f9631c87e493bb17fca49488f8076454c0e891b88a83016c1708c570a821b74ac887b9989e34ec61a45418a8212842488c6508c61ee46688cc70c8239fa3dcc6dd189e30d42f181c106aa488c39a876507062fbc190936b19ed150602e83b519aa0e9c1a486b11e6600ec2a085f50c7e223c4eb8f3320c617c43dc49d785f20242447c78908d230122a0cf33007617fc29f86a922a215049bb47b999d211a467146dd84f209bc65042e180b631fc634869d05c21b746f9478999960c8467646dd9582315a170cc6905c22fc46348c7f05c21a5c02d869d242e0b8c29d852d09be33541da83a706922e22171c3b519aa0e9c1a4956b0dba1cb42638cd3195e0b8c67f472d999632941718cee8dbb331c65182e319bd17c63118b1e85c331a463f805b19aa0e9c1da82e117e62fa45fe81370d3a30341a48c09064218342f889d70c1630042e586dd17ed18366068cd517d22fcc5f682e384d64d4a170cc6918a631fc02d869d0c1a128439682e108d611848b98cd885c32c0c13b826d19420b84171472d99aa323c235852d0a7645cc26f956b1785183666a8c4b22e61ac43c4860d0e591e2613b8c568e5b14ec34e852d09be33541da83a7069204dc5f28c1518ea009411383210b8648d4582888f15da1c9c39686670f1212444ee91690a06337c3dc9087194527766748ceb0c3e277260acce119ca496466b4c0599920c846724bef998e0c8466e4be58a7614b426f8cd3160a332c663846517e52f5e1bb81f295830c8463a432399aa2b046448c9906463092560cc3106420c9461647ed99aa321460a829d19811f56a6c8ac08a830464a18451b8c864dc2219d31703b9016e02d8c2884bb013c219405b98a631fc3f68df317ae106c34c805b04de09742a0851b1ec607540eb8c7b18ca30d48a28c228a8309bc2378025092233ac2a0922b0926307a2a0c733215643c432082970c5633a228dc6b117fa118c5fb8491180a19042a08c0084bb09bc2f186050fae1f543ed90ab20861bb412e8c7b17ca455c7b181d518690976137804f004a097421987b70596041485d405b98fe106c3f686cb0aea1a6434f8df3044e2f5c61c8c4f18f631d463282e10ca231c45f7827b17ca016c7f28f63024a308c0da92030a36316a5f7c5e126ae22545f787d6987330e48438ca49873118c237908719462fb402e803b1add2f5e34f95908fdb30a463f87ed2b1e2f5c62f864518e130a63f68c6897df18cc8854bd79ece32fc65d8bd708d232f25ebcf67197632fc66a8c850b72327413785e30c621a7c34c8605198633143eb87d52156410c5ed9157185230e427487db0dda1f5482187d7215632fc66a8c850b7232741378bd717de009412e80770f6e08f414483d124a53d9e29a852d08363d9aac8ccd50b7216d464c4bf997f211b42378ce0ab1f563c1708c52ab1f314c171c2e3235556362a89536a37314b429d91b8ab171684313536599aa0ee41d393649be7335462547ed8d4631fa36ec6510b8637cc3f686dd0c463caaac4c03700b20744047558787d20f142a593f9a7f207e2ac2c37d2995560e870902b276d560625490dcaaff0ec41d18346826f17b409b860a854708e4151505f817a417aa14d4292afd06ae00681aaaaff) (ReplayFast.packedGroup 6 0x232c2d0800f003616b433d817d109623da1adcc431c350b3616680c911f90b3621d85a1001e006c2d68177103e19ec166886b10ba23540a7835a90d721ac0a8814d10cd21ae70d866d10d5207e064843b254e209c40e8ac1103d0a96404880d0e8e1dfc1528399080923f62aa8351105d23361178d251a1a44cc69884cd11a9211e007801b02fa16842d6867b108e233447e884b82a2512a0f9c5552a9103260f9856d03d604144258587161a322402d884b25760322644c015161a169c22c4b0daa92212e2d0800f0b1e154c2aa8c88819310ec007801b003205f464c87cd08160f7c06441f38b42003c0f9858f2a9207cc2d0800f088d07ce6508105001e00640f980c70aaa5524647889283e710ec586884b194204140f985690876003c00a801b0032031c064855507be102c0be928f09761a4484d84fe994310ec007801b194207a42aa87cd24c643a41d392bb11e2212c0f9c1f311a132865868105087608c40078015003608bc0bb8c890aa61394aa4869d011e323444b4c89803610ec00781770b4216b433d82cd04363222586c105161a32762b5855524ee07a421d800f003616b4939817d0f9a130420583a707be435c2a14b0d961a326600d843b001e05dc2d085ad0cf60b34644844b0435322647b886b11a9086e10d93cc859b10ec166884e8877322444b843b020a12ac647c5a70b4208c40078015045e02443058c8c9913322488c88629913322436488f1078a0fac2048777205e412c64791e51885323e21d889719121c448178105046208bc914904b028e323c0f186a31919323e3328015240613946214c8d9bca3474750826d1d15322644b858d190f169c2d08231045e3a54755826f04da3bf49028d3489cf3a54767831f09cd3176388902f295653aa61dc5ab0b420f7c616c627298d30ae31c86231f5d2c362b59272920b188c43848858c46216a21dc90510462c3421d8905110a2fce1c68892961b241421d8bf311261b241c68b0d20f52fce4118905905e10ec482838d11e124162d385a1046208bc442808b0c161fec092907b11e122160f18351001e006c2a9855502fd10ee41792a707d60f1c2008885080a241496e843a920b23241ba888c910b1ddc8178905239e234243ac58f06a120ce308828c8d2b154c25d8695206505e60bc8840905320cc40f85512a960fbc414486b9582219a0f9c3c106fa21ac44281f311c921ae1e0837d2b0a533c43b485f86164ba23e2cbf3239d139e190836a86b70d6c2a794d911962c1c42f88c886b7217443083238a9a19b47e342cd907e536441b421b829e054442e417989ce08cc11781790f8a0c8c42e887511960f9410d9069191215447de95370c3a02a414e82c71145086e435832302f221d446583e510ba0f1441f87c50036003c0bb823107fa22e474c912d0436375416682cf08060d6c3ba486b82f20c8c41f87c500360054435487582f20c8c41f87c50036139c1198015046a315c1de83fb10d706a443a81871c890c8e1918c2a88eb1cfc9b0432390961f1400d800f02f205dc2738233046a0c8c1de8475029a383a23ac30b08ea4a4c4334475a99e21ac2d0800f185a1394223847509b22162616c4bb07c6168400a801b0cca1a4434e885909b213842938c2d09fe21841fd81a890b308c41178d3710b130b61e685450d762fce406877f2aed0c8e2d085ad185a0c8c02d83b5199651440e2847717e530ae3e28ece90bf217c1b9836f1089217e41f837711951f163e2837106e620e23e2c179107e0de444644e783d205e400d801503d606a400781e902ee3234273884110be23241bf814d1855139e0f584e7107e21d41bc81871875139e118822f18ba139c00d800f03d205dc119801506e2321c615823918ea32d43e282c6991b006c00781e902ee20e442c888d112205341b98c2a82f3003c00d8235045e0d241a3867902f1097e2dc924f04be1f5c00091fa990b0c7c87381c72179320e3ba851d224931d6451883b029a216a61ecc3d1d5931a6a66877498cb35ac1c84c5f9a2607046944c5b9d6e312e14e8e80988723443368904988308e4a134c3d846208bc9768e96987320dc058883a986f188c4b04703a10e41da088c1110e0615ea4c8c031132130d63fd88889863004400480c6985f4dbc10a4c29a58a42bca0b4bef802200245f74c27a4f219ea612c3e927ee5052611c3fd1009307e1f483c5203d30560c48509054d303607891b298130ff4077821c980b0ff44474bfda53a1dd2108c18304212fe606b93fa97ef18c48134bef8ada46a4074821e97db14242bc4be187b215549318be108152fae81a940b23952fa62ae860c97cb12fc0d284fe97c31dac3c492fc97bb0f1c9ed46df8abe151c36f91ce97b30e2c0ee4b07878a4d748684b058e2240bca624ae589c64d6c26f4ad3a05215fa560c3eb13bb0f042a894d6911f15b44029037044120d6255858c89a7153c0ab84d28ffb0094136804f26f2465a3f7d2350ca21c9c3f786888fdb0d641aa8f528fcb39841ab8e5a8fbf342c41a47b9856e18a2041c089010600723c4c09f007a40da3b0d0350e5b0e7c10340758096008403a410b9dce377c0858d328dd31d3c14646dd878e5302306c5470af117de91487df17f50ed61da83a719aa0d1c33d45418ffa49ca1dbc5f7076d01e62f1804f0b7209dc0128541232e)) (q (ReplayFast.packedGroup 6 0x3b6212fc315045e3a3c1188ea5046a3b2c1a4826b0d3a1a4477b8eef1e0a0d5c12f845b08c6411c76c4845873e16ac2d38019121623f4883863f0d960ff442280c9187615541a893c4908b01cc43d88db204e061c422838b263e2174430490b8b56169c88848fd8b56169c8838ebe91ef16ac2d08c2c91d30c2c75348df8c7209447b948d9a0824c1a46ac3c507d21584a40840902124fca466c3c526d1232e1e0958091930faca9048bf8c7222fa463d0e9118b124c99e48b9895236f245ac39f046608bc42d82c7023e22c64358896915708c41178ea51d1e09bc77b48a583aa13fa44fc639204d21ae118822f191a1a8c7a2485b8b56562a42cc3d30a924da41928db690770f5c36ac231046608d46268eab189e49121b4c88907a61524119822f07ae222c17b82bf298e02a430e8368867b19ac334859884ab094412a86d48193218c435889f10b2218c20080c906da20ec19e885a9077100441d80c88fcb19943f24585a61e161241dc36d10760db41f5885b21a2209c1ed833b0eee5534817905d116120ee2a8884107ca216c1ed883a9147415c82e489f880203241c5886b10c52266119823518de31c41de489187d24b3a41dd2cf10752166431885906da21aa446c0f1110f12bc3fa486b88020324117886b0cca0d340a3922910ff1c443bb947490d715447e3485d846a08bc1a49065068d2166431885d080203241c58401019208bc1f583c50aa2216242dc3eb10b5217600d8015035e218c1e2890b10ba0fac2038775204a457442094cb10ed219e1f289b090bb15b420080c910c608841f5839f10b70f1411a822f0aa220a49e78b0690b320a49558b06909f1dd481490251045212e118822f187a43d4423c6a31d7d20fe1b783c7273a1aea41ecd071e1920e6731835f1f7520de62d8da91896367a1cbc7c5072e4a4a415c30b252520a6a3e8406904f0f1432c9464904705d4a479304903f362473b81b71c751fb62b485848fcb051caa64757859e3d22306c55f0d8914c61448639285d0b4e287860c82ef05dc1fd82d3073e08d4117838906920d1c3ab853104621f4434880968eaf051c3328389002a006c0d4875702ce4abc34e836b10b11f463e887ed0fca397a3f6c35f0fda3d1a3e8cf810fda39823abc015003607440d4453182ee0b4c448839f046208d4117838906921f443fd42d382ee0fe441382d3113e207c44442d387a2209c039853102ee0fe416988b91116231c185823906e21d5c41142d3904e0b4c40fc25102ee08c47aa8411103d0b4e413817707f621bc169888c903f14c40bb83f90b56169c31f881e904f14c40bb8231045e2294464889104723ca479384110d3a1fea40fc5ab0b4218a4615881f0c723edc34e8fb490471524a9f481d8ac25052298c8230a6205dc40e92af07f222ec1fd8015003606a441e81871ca9207640e88230ac24b6c411853110321c8c41388c9255e4f2c41f482791be2064391881303ce05dc1f1830b29e24abc9e5883a904705dc1fd887e8a6305dc1fc83fb0b56169c2d091110c5214c44388c2b10e514c645585ab0b4218a42d38177222220741fc8531185622e2298c6650b56168431485a702ee44441fc85310c464cb445d45318ac2079c0bb841107f20f8c2d385a10a623f8c40090250d86457433e88c5089a182c354481d80e605dc1fc83fb116a221c47488c705a62362298c30b079a445a0bbcc5302ed105e31188aa859b0e2420e41778a62188c40e8233002a006c11a8177070e0f5441d88a5077a07ac43881a913c105de40e8233046a0b3420b83d9001e006c957817718ea387a40ec531083a0efc1ea83d9103a228c04b885b045e1b2445a88a507e2157c2a88c5d10261efc410c6c50c8615ea40fc231045e30d240ec6230a61162e31188888a6316ac2d086291d6d12561c6808c8877188c45a42cd98a20ef210dc4ab20f505e62b5927880e7032436481790b1603240bc835b059a10ec2d0800f003616b41178177043619ec039883f1076213c620883884370d6c2d0800f0aa649e4298844709c101ce00d800f02ee16842d6867b043601cc423435b896241ea039c5a1001e005422d807301261124466421b8b4216b433d8899111a3fb4a254179803610ec00780c902f20f640bb86c90b4216b424a856d184e49e42c4858f043620fc41b884f02ae0d6a10dc21b11aa219c0a6835a892b0b340078019019205e41ec80c5003610ec0bb8015045e06a424a8415225a20fc40e8c391b3a366c18f8da0892b006c00a843b03520324364858d059a003c00c817907b203141cf85a704660234410881f2a0e040c24a8060904303243648097003610ec00781770b4208c42d6822f0ad249dc3a88c270a52163c27f869b21ea226444688391fda4f320bcc2cd019210ec118800f0466005400d8235045e00644108177018a209c29485270a5a14bc1de83fb07f206a4a74882b09fe05e4207869b21ea20a44114179a25a05e2415c0c90466209c29782350a5a0ef41fd83f929d216b42d08527184e0b34007801910420314364843b0b4e005440f868f0d4e103c414c08d2a0d209e95180c8904303243648c9c859b032436482cd25863272166c0c907ae0b342d585a1046608bca238627058d207e21d8827103a20a441042cd81920f5c2d585a105fa30b2064c43b01920b3441592a7108a) (ReplayFast.packedGroup 6 0x1f6c37690eb232a01e4773407780ee377c24e8b0c80f3124c6ef4047808e1362034c03709d2007409f84fe808f011c74980691dfe168c75e4069808e3a4c0118efb0c8e2f9475e404780463bec137824d0fae00843f38edc8047011c69980791c3a008c1a0804708fa34ca011c0471a6611f40868e9300463aa4766826b00f2387403480471a6613a49178e5280f3008c754810d1d2601a40108edd00f23b341358c2c821b011c699807b8b9a17bc9b3406988b617bc03480471a66008476e8ef308ba3b9c5fa8dab08b617bc8d88eff053a3af4092920523f2172401b8f091f9e38741928762808f01ec08680471d26116c2f790ca821b008c75480211dba009c12e810d0f1509760238e9300423b7475e82691b563bcc7e884351dfe2f9c70e410d8dde16e2023c047021a1bac126d089004248cc76e410d80463aa40108edd008e009c2dc40478042011c76e410b88f2432a03dcecd00f31a8c7864069a1963a4a023c4651de5008e0349164804300846998bf108ee011c77d40218046008477d80450935008601085371d51008601086ed0fb609d4023845b0046137478485b5249d0086023845b00d60084749825d08e63b9c086810a804300841328022804309d4023845b00463b3403c8ebd1d2608bc2d980211b560ac42df824d1e1216d43e28e530f1201ec091923b2512032a03dc45b00d6042c03d81c91de516ce2f1804708b616cc01140218042116c2dcd3551de514de03485368b671bb426e87db23a23c2229bc04708e63b9c58687f31d79011e023836d0bfe008c82386a8808f008c766804704ca3a4a023cecd008e13668438ea8808f13646998025008e008c8238f090b6a013c29b81b51de611bc8aa924e8a6f3af426c8d33004a011c01190471e1216d42ff8ef308de493c3eb86a52156106c8f0823c89b3008c1a0c05d2301011e01180471d9a0994749827b04de34cc7f28ea884cb17647b240478046011413e827904e634cc7498ea913c2176491c816f0495008e75e91731df6387477982651a6611bc0118ecd076e136474980470682421c7848ea90b6a09d43ee44d9a2e63bec75e83b71de60994699846f1c3a16e413d90870fba3aa21dbc5e3076d008e8b98efb1de60994699846f1d7a387413e80231d2601e485883b79d52177c11dc3b71e09008e8b98efb1de60994699827d08de3af470e90871d52178c01186ed0fb616cc77f82b30a6e3b9c322823b1e0909967798f431d2638748b98efb1d7a00ec61a847717e609947668279063e2ba4354867709b1099602e8091023e36ac08c8ddf0132024c2dc802f044e468c729813300a21b441378ea904ca50842fe91ef11491b4644a86d1210e1f5c9278ea8986b00ec75e91731df6116c2348ee717e701746b74be59f723b9a290c13323a9043675e810d1b56027c08b915f17c904360688c7717e634cc236810d0c8a14825f9c03b1d7a046402b8bf2985700ec6154c2da4223bca615c05d17e711dc0484be58c8e3bfa586c6451e091cb610f821d0a4e1cb24f1c00d001206ba4f0c039233926c61f4901919064b3a47ec3eb0abe535247bc08b03c123961e393f691c70f143ba877720521c442bf81bb03ed236e1fa92fa8f8b01543e246af98324af21dac6af076922fe1e095848bf70f5497942c98bf60b2245dc373299d1fb62a987ec915715c45f2441f87ae107a42ec553251d1d2e192874a8427159c109485b8b9a52d2427c3a72abd211666a8c929083335464b483d99aa326a18dc3c906350a6614e829885a30fb416842d983ce0b623efc3cb29511f1613989e28f731f0c8bd47b38ac64a0a39ad0b72a451c261e8942c8cf7171ca26459187164aa2224c2352865097ea0b9201258908fea2d8578841b0e7c63341998c3a3ef20bbc3df2ad10476427934a8207060c185836480370f9c20082cb0036040c633823318fe31f411a83bd1d7e08bc74a84010b4e16842d68303275e0f7c03988d110c621643ef410398fa31fc2d585a7046608d400d83bd020618fc783410384623aac2d585a1002a00641678ebf1bc2040c08e8ee90c861ee4780401b82ee18e4001c2311d560664786800306be08fa001ce5508923b3c00d800304bd006e1178e9504623aac0bb8015003622fc1fe81a917e607541368d348007000c106444983323c341188eab06ae08fa0ccc2311d56169c2d6823f0d1e066427e9490847f236c12f88bb00070f1c1188eab07c60b2c1fe80031e1a13f472a819906aa21dc80f9184833305dc31885ab0b42038431393ea80070ff41e3822f1d2a08c475583e3002a006c33e8003107a0d5c1af84071caa1dd40d4902903aa34d41368db510dd000e1fe83c702ee08c475585e707c621dc00193f71b69000e2b7867d09d608bc74a82311d56060c02a82610e661cd485587090f661a242c886511e161134001884122b608bc74a85a1001e238c224854d0f8a3b7c9678f2a8007060c27585a10b5a06d48ad819911c619ec001854d062a4b3c11f425f84623aac2d38015003616b410683fd03661a3c72a8f0d06be23942768ef4841b222c0bb8c871dd2190c42d8f0082ef2114783839f041a104c47b8176841b21141cf86cb00e60834064886110ba1a8c4558892841b01cc18a822f1d1e1684007855508164a2412f86a30d321a7c4558f051e063bbc328820d0896))) (q (q (ReplayFast.packedGroup 6 0x24522cac8510a06214a2c9c3c7085610b40f3879110161aec1f5876f0e3a1df42cb8593190255dc2ca87e90cdd1b461ef901b0176102c06186d090b30414214806f1a52216476948718fe648fa437c1831819218e22284430012547a42cc03b00ba023a422c15b0b451c4e28887129083220442081e71089212e255884a8e2710a4216854f029e1c4ca32484b909621bc431855103ca2164440890729b220f446994750ac61ddc486871128ca48a44268147071650aa437c55310b2443c440472587d60f1c58387e5105113ce3f987a709e513de216868709ed14960f3842d08561494392821490431c7c37088208567243415992e290db15542c3486b89da46f242cc85910c712ac83d88f290c3022c0ed459587d2165c2ca88130e3a1ddc8c2821522fa4d2a42cc1e72a921514422484baa9215544324847811604a2422c567107921062a88864907b10b4215852510771dfca3a482f8aa65522410c42d031213ca3fec35f0ff911d61f58289078611d2001c4550aae07a4226845700b6446c244848b00051fce215842d0edd1f8e1e985168fc33b141ac8e4a8733018c860407d84d601f214dc39905364fe23eed0ff02e91f6e6b182711ea91f5e4c88b868f8b0a54053478b8f1635a41368f2c8f1709ac1388d3e8f13010ca5c476387be081a394c37125d51c9e14782f48df71df43d08775204a0fac2af854910420ce2377c7e10fc640948179468847b17b40169204821b0c94a21823c8007000c0864069800601a2375c0030f111b560018bee8107000c04146d180063012338c003111d18a60018bea8c0b000c5f045df8006417a2ecc003206d16fe00193468b73000c79a45b580064eaa2d9c00329cd16be0018f2e8b5b000c6d145ab80064ff22d3c0030ce1168e0018d388b43000c8d4458b8006500229bc00328211486001919289d3000c89040f5800603d2273c0032395136600193408937000c849449580064252220c00325b110ee00192de882f000c6484341800616ba00ec003003908d602a91668467432444640038006212c44b42318402080c1cf822f8a4e0882064c4cb005e1482039c72917b5006e1fa903a8033128c6b84015a0f200547b6826d1b15005613d826f1aa5003e871902b2025000e44b80030b561684118843b0036003c17e8419082618a420b8c6b09b241a2007c0030682047c00a822f001d005621d8341046a003e001834102320bfc21d8441003604942d585a70b4208c431486cb00e6105c26c800f220e1fd2007c231001e08cc00a801905ea492431880c910f64e5443042358006046409285ab0b4e16842d68235116a0be431f86cb2a564ebc039422f846608bc1d29114803710ec24a841b0035125620d800325f21b2a220c003211e319c45a82fe88770d04118822f088210ec74a44418b4e16849b3443b9dfa09bc75544359ed63cec1368d88881f341414e8d90876f3dbc4368f1d04ea3cfa15bc55f01190ad61fa88b884b70fd42a488b8818b404c0c393fa811b12a46b8402b86161cfa001c0c5000600ac00dc01b0d9500ae00180c50d96003c00a8073263e02344584003876e0314417840f0006006e06488f08007342c2548ee9190e224c7748c87045e3a5463f8c7d04623aac2d385a10b5a08d4431801b000641a415a93af056e36b44688f010056139c42c872706da0f94821839104b61dec2f185e72569103e06283b703d20f7c478801b0006500a1dbc0c5060d0da62548ee8818b0da41eb800f00320f640628419105e4f946d64369881e16ac2d3843b0c7e0da4445863911310da621d840f088241a41b484350b56169c31f8231092a0edc31c88c0892b106c24d443590e621bc21a841b0929110621d8369081e110420d8c7c888307ac437843510e510ee1b485ab0b420bdc314843b03d62414635443b8b4216ac17b862906d2103c11890690876110426c8623211e21c226cc845195209ac6664441a11e21ba21dc5a10b560bdc314841b092a162c67c4369881e16ac2d084d905960bdc31484e906d241a463f841b0daa37cc6368c570c4609ac4444369845e07a463588850c4610ec36a8c7d18920da420d844089d3103c27490690d9231f2274c6c918fd1366105840f105e16ac2d385a10b5a543446080d718363074834440f8b5a16842d583fb0b4e0fe4a86890b081e104c417931909b208c443b886f11be21ca26cc83b09b2035c31c8e0289b308bc4458ecf04d63a5224ac231001e0054659883d04da1254608449b8462003c0f590690a6a32cc41e822104da47fc608444184d6315221ac5ab0b4e08c4117863f0c720edc8348ccf195609ac64a43b7908233441358cac868308c4117886b1a950ce62a48bdc856715a48274269838206f4694410d8ce2043212ed20100861392126c4db08824db211dc84729f5083e1e38bd6821b155c84a903280f309043da40478b6a34ea011c05101321bea010c0211dba008c77d804708c63bca03bd18f0441011e0238d3300ee31ec63c80231df63af413e8ecd04ea3aa413d8e9300f23bfc320823a80f3174c159820f048e002419c922c80ef008476e80231df616dc03b8605076e3af203bc0211dba011c699802700463bec3ed86ed00f201dc773407980463bec03c8eff09221904782407980f236ac8ec8ebc80f3008c77d80211dba011c69987d72112) (ReplayFast.packedGroup 6 0x1e523ccc1790f31225e0bc910a8b3305e42cc479782f21e5a3e4c1790f911b660bc86d8844b0e74200886b044a224e3158303273e2d02112c893132a225c2b58551132a10045b593c107ce43845c58db717ba1ddc1ed86650c3a1c44a799465245202a45e781470aa61394271830527024dcc25e82c5215e13a41d5910d0956089402c8d0291632dacac18ac8912f2dac5d28ac907ce43840c38bf891272654535855507be081c1f580a92a920f1c204877b0dfe225c5e2439d93e6224c5dc899514d621ac45a88b1159205e41e981e529660fdc447870f0e3210348149025101a4f2c8c2930520964dc42f2860f0b76194434487f1221608ac116839c916b2654535886b16d6518c56488b18ada1b242fd927302f6387c0a6814f171d22b60a7916c912f01bca3b489391262ee4435889721061b2421191391dea06b469a88a5837e395244cc6c92875225e4ca8ac90d9206b472a818728c62d6244ad23d0da61ffa449c86b0c0a2ee228fc55125290c6e81794f521ee147c18d488b89165182435cbd31116423c435488fa71a2d02445c99509522dac444c5492ae122161fa9512910701b413f486b90d62f4a440c377275921f62b0808c90f70f94558486b8a9221ac4ca855f10fa21ec4ca886b10fa157c2a489eb095215ec3de902927962e6243ec55f0a922aec1e383eb2b0121ee1f483c72b0121de46a958690d72f4c4358ac9132a21dc2a488798952109a43bc561132a02345a04873a0e61efa435c99510e221ac3de9029276e2daa438c25b153521ae2a4855f234d21a6985908d00ca4712432c3fd184608840cd80f490b3417482a914690a74f7c82992ff02ce14a405d85a1045e0ea40a285a290a306b4721484d8e222fec05483db07160c14a96484ba15e0d3a421c8e7101521061f5901f25b51bee01480b48c931bec87045e18dde1784324483d87ce4372418c05101b21e9638887a490430fa43f9c549259d1e960bc83d30aa248a40fc81330052489a1aec3f703ce40a4812835d0ed10976122924704b91e6e90584e48f231beca3a451b87124422278c5df2a1110b61e2905888570e340ee417982f20fc44704179885a10ac2788179267e204c2af86c50a9607943df857b0f22202c28d4525897653da273c563290d07f60fe81730f36018c273417982f2244c29288648dcb4ccc9bb454f840a0e7c99d45258a92153c2af87a5121a142428087f30a4a1b9441087e911e5208648388811062083610682048fe714244264525885a10ac0f3928507ee14923f4c3c707d6157c3f2c5492b011e963d2855f0a9210b421587e5040a506c1cf83bf0cca4cec35d88010f26079c44047e58f4a153c483850d0fca4a443b5844d0a92233c47688dd0cda20fa104c09f03b6082401a801c8fcb14343f290530a4e14a4440855f0a9210b421581e707ee1dbc409871d24491f962af8549089a10b421588cf10fa473c0f392d48f4f059c90c92ff0bbe068c03f81da8f4b153c42685130a1e000c22688fe8f3715c425d855703d2087c81a876109b20ebc8c8454f8a9e13c23c6c3df2561153e2a4855f085a10ac2a7476b8342059c5ec472d897e06940b091c28e271cb4071c0e901c600722cac3fb0a6d08761fe80f50439153e63091f2892b12548bf44f78d96342a279c3d907f618a2278c179122511c602e951f21f910a602e90c885670fec11791c682f30acc0bc87130ac613c40f2854f085211c428187e509e6060c343876b10f111c62b187f30f4e0acc425887d0ed6060c27b88dc88531c4c2b1817909e2153c0f287f30e3a212c214939311b910a627883f70e26158c0bc854f03ca1fcc38e8c810b2a1e6c3c687a5056610a4216850308e21f94268806b0306065c0a38843071a0762278c7e90e26158c1598179109623ec43285030aaa181427847e98fd2151495047e98d920aca3d2c2b30d921fa2278c2b302f210a421691c7028e13443cd87a50b2a13c40f3868710f11fa6250858c8e271c4c4864595885a10ac2b1879289e710b4438417985661b2481884f302f221a2279c713056613cc2ad856324f22452279c595056613cc1c6817911060fdc36481e5085a10ac2a8876f0f22204c40594ad0d851656159856d24f2241a279c2b303ca1c4c4258179122a23fc42885950ac61fa4441876b0306154427947e98ac60fdc4108c808fcb158c27947138e260ace15988f28e271b2442584291dea3b7c3a884430da6241c2ea8e1f09963c2a372c907259a2132279c42d09e51b56817871124521f9482545938ad2456a159c2b30b264be4425884104671b543a082328b270acc42684af25f2212c47d88650b2622042b6862f0e26241a2c9d2f910ca159c0f3842d085615443c985930e1e5192292c525091313b48c242b38566122442688810ace003c470448990620acc426884b11f601bc25381eb0fd2142c288890d120e11542a984bb11c2016c1bb911b0dca122c24480d10b4e2174271804509b246da3f4c84d1096216447d472580b6150a159c2b307d6423c47088c30c721c9443283c508121dd481286c129fe19f4486913f0a52231a392c8e1224e4c7c46983c106de521c2b188c512190ace44081e707d2210498f88d30782159c204883d0eea15348149025120e36d484c8183115a18ac159862310d63bb22cbc5510e4916562ca85110a16)) (q (ReplayFast.packedGroup 6 0xc8498e4c41837a39c261ec5c7296130ee1d88145221930e674e947f1d85058e0b18532986b0a440534bef807600dc27044e38d22138a4e5c56f0442069427449b59e423d2c1378f988f173de47cc82731e9519861de86610cbe13fa263cf551f5a09bc79442778f1609dc61c89b504d635342638d54936b35142638d3c84ef09dc1388f1b1e2a131c789478b936a272c3c5826d1ac9272e7af8f59098e3d5a4d9c68d005a182a4d5d3d7135609cca2c49ab9d1609ac7504855807654ca381c44d0e062fba40ecee31d8609cc74e41b18362343469181c71a511c0e22687028f77166c8f6470397c21eec40e849d0e05207684391008f772f842ba87bb01a22074948838d10aa26acaac84b31365060638e90290e2240bc3de8180936746ac7618d2704e23a724d5c4a90a9230d41fb89c6903b1eec068881d2ab215d425989ab012a1a8c8d58ee329f62d24693846f160526ae3dd80d117c2106c40ec0950aea12ccaac8b491a4e3b0c0e489ab00e209c440e89ca93571524ab889b28f7726ac8d58be1071a4a443dd4c11a79a3bc42668ed28f7715d425995591d3a37647618c1104e63b8c34b87bb00424d447724c118a9230423ddd11d0f7526ae04a85750a9212cc6e995590aea12cc04a8be108362d248e68d091a4e3b0c15881c91d0e09dc4d5472f83da1cba30bc61726ed2b6e57091cf15b530e63c58d4e986b55c453b44539b32114c04a49ab93661b9c4d54c1198221b9c56f45d3858a174c15f46618a7619841de4c2d803a14cc0534c2389263562168c25105a1307e01b912a983b11bc2318d728f070f4c40987831031306e169908522e92fae1f283e712cd25ae4b5850d17d523b62a583c511d9304615a8a9693930f944e44c05895255ba5fcd4ab0f7d03d63df87c70efe03d25f9c44d17df15d4aac8f2297d755c44b7496baae225aa5f3c1ed24952f9601d804503b52f862268575096655648eb8ee8970f0254684487b970e21ec4a54b8786f60dd44b94b5180be426a5a4c5750966556477049c78ac2271a49fc93f0a1a250a41dd1851076206a568cad125c12c36294921c95a34b24a0d4ab187624e0a39ad3270e6927ae348869906952786a1b93ae93230fac1fa8b50929b069c26c910d014d182605d894c8c0f181c3048340929b030c26c49158b92182a489c4a5175d243629580a685db0f0417648cf8346233a299c0bb0a651e6634087989217473c2549090921323fc3df490780ba5382482c44d175d23fe81788fb976e473c5be48d584a25222467c19d003922c60ce815b03b9224e88683bc83fb07f4205482b86e620aa445c72d27be162c27481a709b24434445487b86de2532438d33b07524cf40d080f70b46211498d481d8c7250d4ab946e78ac21b9c40e484d86b21c6a0bec013001205f2390c6d90e6d14ce061801c843b307c8c240f5878e52ac9a5407787fa0a3c1ef88f300ee087407a85a10a6640d203bc19b02b601da1b3c367102910de1e581f8847b1a9c356823d026d089621b86ac821f043c390884d03e221c41128995071a1b2420f887a8e43043c43889950e42233c564487b819621ec31588b51b511c863648225071a1c82426c871021e4a94535410f844a21c40878bb9078e26544268551211e1b445ee8db708122b2448485bb0eea1ddc2b38c1f20521c448c286c5042e08545fd92290ca2179430780d501a602bc46a484d878e423c3688a6b0aaa4c7caa4884d08122e2c3ba87770ace40a48178215239e060c5e7816921324c9489b81da909b423c56447638aaa23cc1ef841708160044422410f9772043c4388225132a0faca3a8777205e1dd48128575036a29ac47d8b6b1212412c9b8856b0c721874310861f0d8219445d286850f3221343d88b8b29b252ac5e785151d8a49cc8ef8eb2821f21c41128893132a2ee4a3a877b0dfe22c42aa87630152105c887819f0942043c8db48fb90f629ac45a901090e32f4c43887e9132923ce1ef950a91e32a9c3368acc91db12a446448e7871a433a3e5d1290f952386ab9906d239d223e05d85290b4616840a2487190e2223c5dc48df85ee46b2447c225132a223c0188b9311be2d249c5862314e64b341ec8bd50cda2c4ca8882391d224ca474648df871a0fe41eb82f72582555456894b314e51d3e3a7879891ab04cc36c8798911f089446f8995044a235425485490abe15ec3df8711111e29aa46fc995095223541c692cd0abe15244ca857b0f7e1f0481786ff11be3f8c5a291cf1645237e0b392ff0152044c03581e291ab15241c683f907ae0bdc96095550abe235446ed0730f7e469a46ac8791415234e38890228daf0d7436b8794855f0aa415783bc91a3149c9e1487b968202c453548719772265443d8871119f518c5b548c582ce0772438c87115a121ee43d862b116a0c0475b48b58c462d0243dc3fb044a265429b87eb27ba2dac1fa863917a612a438547eb82ca030c72c40c587d20312112c22513e50cf645a833c8cdf1534a7a439d8cde1fac3cb4225873a089443d48c3828a007243dc3c715922f5c5d246d187d221ea112d08f044905e62aa86d0804705e4011433d82f20cf212ac17904a917de0bc85f6806705e401948c182f23d8245cc179230d22d60bc94c290af05e442b400782f2001a36dc1790db51b360bc86cc800b05e4002479582f2) (q (ReplayFast.packedGroup 6 0x15244f781a703722b240878ba5035a553c0c3871b0a1e409c3218bcf1c9e1d7c31541b98a9206e44f7c2d30f2e1ef4482d02522ba2ab20dcc549034e29ac56483d303722ee43b8929524522e2c0a38389035a44b23b8c55f0e1e1c4438c90250f7e203498294af0af51a0e1c08a1a861b0fd4aa287710cfe1a0c18648c18316062455548b783161a1c8304881847236723f8c66d265d1f06391881929fd1e5e2ae8bec81df0ff4077430d861a1e5a3c7c38106ee2bda383c0652189144e318918881df03bca3d8c08897303b464142d387ee30520d3c1a702ee1e444f3429b87d60b141e3905106ba0a6c9b842c58eea40620d3c1770aea1b2c0d3870302ee4e820d3c2d30a2644140d383eb078e15242af82c506ee4b3c59542c5880e1dd43bb9029205e3f8c64741a78a26069c169828f01820f7c17c82c50c3a0fac62b9344890b0ddc57a42d382ee0b4c3818b33056e261a169c1770a2612140bb81a70ac21c1c81487bd05a6000c5db4485a20a2ada0d3c4b9034e1e3c38184850a261f048478a068f8315841f4888114a11e3e0d384b90a2606e4847854b0e062504546865387d6405a25cc177034e1c0c2898987166629642a593310e22423c55b856118aa4cd20dcc3c50a9615841f488c10af208fc0dc82a6834f1e440bb851309720ff4077946f034e157c3298b33120a35c2329c2f90ca512e60bb8a59156e158460d8bb70ac2152c25c89050af5194e147863c897312ec3de87bf253a149c582448587860f145164185a05e3f8a0bbc1770abe0614381891f011a270a218c4a9266906160bb89ef02ee144c88289af0a92157c2138d71138505de289908f02ee1c0c2af8185151a02344a0418582ee2e1c5f985490952000c1fb81e70abe1c0c27585751e4a1c2c4e3857b0c6218d431980d1089a1efc3e094ef18ee1e3c242954f054e1dbc0c286530d121fc425c808d11522cec44b8431116d2e1e1fb81770e0615d42a480cb17e612a44e380d1089a12cc5c34bf397e6324e226955897e755b45f94c5589421b920bbc51305f60fe46499555071205dc3158c55273e2a3262ac3f905f655541c481770abe174c3de880105a63f8c62a4c938a2603cc6498c5b155a281c2a4855f07f215ecab387bd0f7e18c4814902f05e241746474c938a260fe40798c930942128c372902f192a18c4178844d167641746384c95a04e061c2268b9c992715242af857b084e1ef43df9029205e438c647905d14a132463d58fe2991f2a348718b2a9913270c48f93351349321e27e86a48b4f11542d34c83810204ba411c3eb2031174e8129029210e208a075c3df01820be4833862707be0a3c06085d281cb0394075801c91830f1464188c126961c3c0e08ad2990b0e7c8394c83a02a0f1446081c7269531feab18a2482ef0bec147817698fb0fb498448898152396238bc18322d90c9e0f28717266105de1ec80c102ee0c9c72c45139112144c4b68703056e2c5a289c5491112144c63dc2b5123d210e25488431fc5144e4448c610a260ad4226898c98ab000c59f48898a92222462a89cd18662a5c2268b650a26553c5aa4c558a9222246198c5518f355c462dc44d18e9315662a957113df11344f74c5587ea55cc31c95712aba204c81384a30e2206ec226922918b6000c6384c2da39e27523abcf970eae37aa5bfc0d128f1222662a8b7f11121134616854907d631e4289850f00062f0a63ccca71b0a1efc817864329e931de289946698eb128c55f41b98372476a62bc37707022bd262acb7f1112113462a8c5698e3128c5304c2d96fe19244e648e3a21a30b2278c00d09e121160b288449183152c47146958ad21a521cbc37d072d015602a88c082c70f7c0b148c5870e2312558c3db15612fa62808be8808f09cc0234c6f8e06043a238c47708e131761e98c5c84ab08ac12a4b0587a62c12363c36f0d8d0a961e182a490530f144144c2f87d230ba460c5e911811e1e1e9878698db09e464245418aa6150262dcbc30c72143c8694c5789462d9262ac55f09462984601c3c5108127be25189ee97e71c0c4b046e590261c748c293051b6a05d433e8631030603443724be189462eba5bfc889120b128c482496b8a9628ea383c9e721c62e52003c707000d22264b588890a9227345aa855f1806404a5a4c34f0c3a4e124b5c88916b9253e1ed881c873b19441ce472d829e2dfa26cc4d9044105c62b8872d02e202f405b80e309b2087a195c66d06e60c2c0a8832a82e315c439681710e261364071876082e30f740b88200921b475c9d148d38c7225b23b0d035075624343b0485b8d3213fa381cbe10e0611541fc82f7051e421c030849d2201207681788d28f5b00e401b957f0f591c0e4b5844d08aa2f845f9838d23561c0c2ba894f18aa30a4aac84b3103a216c61c496b889a1c0c2a48b492ab225aa40ec5752ab212cc40e47db8fb63e0a5f9cc5717e5312e6258e8691a74ae4469494f8a92253a62bc70318b611548438549089a02544a7823b18ad318631c934e98b72f84381841b0a921154843844d18af02544a78c559d46432c7a2494f929e2524251957091271e0cab9465f8cbe224a358c6b12909314e85791d305811ff62f487fc989f3a7c1378e88989b0fec4e54c4b9e9209bc7c94c499bda357c0838db88db3035406986d8814f029c03c82c69887) (ReplayFast.packedGroup 6 0x22d48c188130f7e457493d8b56998706e44e64cc1843e069a65fc25f197b0f6c65d4beba0ea3f8a14fc3c3053d2d2e1ed8c6707360ea4a9d49278abe300a074d05325fe02f405b80e8843f087c0b5821f034202140ed490d8abe1e1a3d4c68722ba1ea4603486b86ea323a41ed2b729161122329c54b0ca5145e4358517107a31bc4bc84a9121a437c1f28b4a921b12a41f390de907b21ac28b8b4d080244ecab08775204a55ca28bc38b121a214c28b8beb197a249c1e38409107a1dda65ec85321c21ddc498883d87b61004182881c8a2f0f1c2a48c6f0aba100425495810a2e15ec41e83e50c3a1efc51a83052a5d2436200890c99770e2c33c85910d5a1a9c18894a4997345744c14cb7a29a078a659c55f07ce0f0c87090db0eea14044e4d02522ba2e8a435c1b9123e06e4254886b196626ec63789c921bd32ce2a489c9259d21ae1f384a90aea069c86f886a99370f64a8848c3810a075c461432fa39e19b40ab832e8d730f3435c49d387d243843ba87772052085c41882148dd30fa418dc551259d0c5e1448623062d0c66311828906350c5e18c83170532493218cd2f506320d86a4182a085472c3c65982a305fa2d0a151cb8d19660a8c17c8b4285470a8c64d8bbb0782274c3ba86e907d62db41b08ba68dd32eec1e086e899670a5c31593e119660bec65b8b8d052e4f843158cb58472422c65a4cb7a3fa49940679267083609d265acf4108363cc2659c29727c218ac15186cb036a326c1c78fcc995330746544cb1801a00240d94caf995e32c413c826b1ed932c679e82731e3132be7e58f3104de3d7213ac275195e09cc13e8d52995f3db41388d8a983b32bc60e8722995f1174234846b1aed32b67768d2d038a386213acfcb1ada09d47ae4cab9c2a38140df8d0c995335d46be4ca79b0e3fdc13a8f689937329c64d8b008103021c040801c994f0dfc1c08b80916f22dc3d494fe994b278c89545afa482092c04281e280cb01940f045a181164d6210fd33d2432038a074c5a10a52149c110821f075203a407185af0289328e04285a0916f158c45b4c7da07231f2650d3b321a1326e1be8aee993322144094c838512006c068936305d6128499146e995961ba45b649d3880a200c9dd490f86ee323a3a2c39b010a320a363c23915f10a8e14d8bbb078e0a8c64d8aca85472eec1e382a30d96159c5d386c7171a30641ed8a6d10821d145b646c7974e1b1c5b682f91d7d1abe17c828f0d5d1d1617c8c9913a51b1e1858bbb06de0a5c1f481e7078e243c082944910062f443ba87770ed20a2c84c86c714da064c3d242a397762d0c14883e927c20a8c5d3429187d20a42151cb4305462e341e390530a8a326496842a3878e0dbc42c937f080a29b45e88777264a1d1405482a3161d32761e3836f06364d8264dcba70e822f4c6478c9986ea2c3a077c2f9051e03ba64bc0c101c61c4c0cf88e2992b03b400e475b895a04ba1c9cea70726323a2adc4ad2ab50e6e6338c0d0756066c0cf85a108824b5a1b0c75b0e92409431c92db04a250bc2ad82d5073603441b08183043d323e1f594ec99073034078819b033e31de22081268cb30f1432c4c578c723eda091c1170246462262ac07f003930b6614838b0116412225cc4ad09710846068821103b5306e0ae816b0039211e2568846982b060ca2e4291a7ba4b3a116c29125ad08ae115822d0ed130262aa93148f670a243d94bf3a0da4b6a5f6c3d32a2d2e963189516970f3034078806713eb43248c449e98c72545a26cc57109b1274ea7293e68f831f049c944d38cda134a14ac3a3052a4f1232cd4a706f6196223ac36f061611d23eed03f25c50cde19b94728f273acc75a84631d5d1c8e7ea8fe908ca35fa374c56710811b5e4d189e902ae274a174c5ef09050a6e4fa829b05d218ac364938713850ba636486d70dd226bc4db8423139a4bf431c8f0705d23aac12889de8dd31b2448f842328c6273236bd2c305fa269436b89cd0dd230cc4d746e9a60e204c40c84af0e221c8c3ee8bfa8daf4b0c4d29275296626ba015c3cd005517de09985f68c530f7c314429b93ce1b5c14d83c713ea247ca3a87750eee409481789df22ba043c37489af211e273431c942f0512000c4e189f1111630b2374d4750eea40941e3856b07d6079c2b3902d2b060d7498280d30c26000c4f8929d0a9a12d496786e90f251b5e4f3829b07d627d496189c3259e15342b584af0c5e27c22cbc1830b250a6e14d89f513ce26944ef855107d60f1c96789c3170e51d47e38bdd0eea1ddc30e90250e2245740fb81f913e602a42cb86d513aa27c41ed84cb099a1b5c9c04b87878e154493a89cd108243842b187771f8e27cc38886d50cca165c0788c6703ee27c44ea82230752051c26684cb069e1b5e91d8ed2853727d442489e7134a277c4d7855105360f4c1f5856728d6270c420905113e62734a7a861d0dae247c17c859713aa486c05489b706ea54da2cbd4d906de165c4f846d78aa20f4c82894f50c3e18842b3884105360874a8795510d021a1406986d70ee92c161e6873f16ba0a245994af79fc62c5a086c5c3021927be254896c8f2f188c7f1912905451c6e38d8a4702a229a238dc14d029e2e22287cfe3166506e62a481a70372143c3cb87bd204a4574ab9908f16a9143e0878c33177219248478b6a8373)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfbe2b085790f7e1ef40f383ef054e4d3487d8769031a1b6441948af95ee152461688af145e14042868a31089a28aa457c315116a06d42b083d3095215ec3de87bf20521c4481792292096132c4578c559b6a13c40ba484d8aea1b2c5938ecf095221347924c2d90fa2bda60ac56108612bde84782b715191e566da802302e9020e04180cb01f10a3636c828c8edb3c4454644ef832e30ba04ec1e70af21ef481487bf07ee361460981751b6a43ec30785e50cfe13bc3ca91f3013a1db245acaf7116a3012514c79114511896312922893b715241e989da913b15847f1879f8f3e35c21c3c1b9034e0e1c44e4c07a8d6294a602c1a711390966027826d275209625e2c54b13492ecea5187be8fe715d4a1485010a120fac3f949bfa2ba26fa5a5c3cf0a9607da58ac4a9123d2bde18a908f13e12a3e2d582009473167c67d49f1807e076445ac1b9070e26ba449cfe3151d1fce3f989c4870f51ac4ef4339837227c20ecc799007e0ce40ec8ac9147222741ea8c6f05fa40841d483870b2222d42a4856113e6224c5e74a39807e1e6419c81d9159228e41c383d5168215243e5870901524bfc5354a3983b22272384c3cf05120fcc0f3905d1002202440587690e8e10341848709234a07da4f4c56112af32442bc479f894240bc37241d98672069c4ab879913d20e1c0ec854913e618e498390270f3e204a4f9c6392ae2409c638818311ed1e7e38881830f3e2f620ecd21902ce4bfc05b80bd0bbe233c03f81d893d31e642a48c932ae1276e3b881f692af1e6401f895692e70fd463e860c92bb41c47f149578a9231e2486c08518a9239637581e08f970a243e58fe2916b3064637418187a6060240ac50d121a2812324c54b0a8e282219cc649021e1e6401f8ac906722ee444e838b102a29aa19cc3f3021e2ee444e8c19116a0ce240ac3f3078a520446684090946051c3ba8815178922760dc89f29023158408780191fc62ecc0458810902b022c814921503bd19263cc8649102920761e38840902b1e642a4844d17c255c2408c801101640a42068215182a48a23e9c62307a227a2373c4a90dcd1eae2a583f30ac20a9c9a6857900a203643df902f20ba1e923ccc51316991dae64686a31a951896292870e8a27330c01f876b0a260f541c585490abe2a5c1fb862518320bf451d881d0e3a1efc6da81750af6060c06884a103ba0784096871700fe02e42d64625952e144c637946b0c4a259a289ca970fa6144c3cc8b1707ee15841c587ab09462d9438bd3750116051c38b81e08f5715846b847998ac21e0c982879913de4cd446947998ac21e0c98291850bca0fdc1e98549113a255c25487710c66271c5bb8bfb24521884014814b0f561b643cc45138a261f4e12f8b688a2720542a4838b11ca414c0b387a707ee204425093750fa64d346c280d10a2523962b08a230032188c1e88a39087211342808a3e902b27bc408c5610a9215ec3df902f15ed1f4e280850d16cd1eae58a938b12cd1dae3c88b5c8ebb0fa447293928e9b0fbc2b085490af20a9c9a687bf03261c443d2809917f517de2a48fe309464a7a278c0510bee07da16ac54b0a8e28f2168c1c7038245b201fc4f1007e0b5401f84f105a22d74948810f12da18962a4855d095215ec3de902522ba2d5216acc3316b90b46661803f807e30cc408403f807e096c31284f112ea252c38189952ae6205440b875d0e9a0fec2b98221206a25cc0c180d10d0e0b4212bc25705a9189601f86250f5613c44ba9291132a15741fd8959051218e43e9801a8c4b1eac408803f124e1dac3128a24924f0e3418083ae902300fc2788b7c8f5700fc61646e1811a2892260d53f209628921dac7fb23fa35221d7c3fb2aa9066e5148a5b14ba3f8c3d58be8807f13c401f83b5186615d4365821f0abe0e2c07481eb0aea32fc078857318ce30345a583a9073e0ebc0cd86e1094231cc9f680cd0916127c8b084c127fd1b86a4f8bb92ae620643d08926876b13c401f83b50dc20e2c6028595281e199494595728dc300fc27888110e06043c1da876b12fe55cc34388150dc2204c8178703021e0f6c1c585750d9632ec82589890cca301ca0781830892276a408c3b50ed6257440895728ed7152c15a43b58ed6214c1fd9291070e07ac2ba8c050b2a15cc006816b281e40d4a1186730cf20ed426084998ab21262602c3fb06024082429c38720a6059c97f88530a4e32dca3c483d8cca20f23b5c76b14b1276e1a5815d0b151dae3b5855f07ba0814a4f810f10a615d443786cb060618ac7d98c370952249e2bb8501176d21be3de863ba04a0c368ae8b94807f0c34278803f02ef06e44f3403f871206e44d2817707f655541ea857328f20884a0580f70b56396401f94448c4b188c60245a39fc62492186c30d09e206e461989e68a2f45744ed430d8372152c63d413587ea0a241e7854b03ca305c6c2954508721ef43df87c70c761a1c31287690e2243ec186813503ed13c64378b4d0a2e33044378927148e067e078857318ce30341cf819b033e177c27887610b45292652585011491325e3c6926f11e6056c2958c9698e7319c1d58c0d18e64b5c6514cc190de30b60dc89d490df192428b8cc1198603a46168cc5147e28d451e868722ba2054370886f180d3316616838b080215d43658c6716960ea41cf862b1e02) (ReplayFast.packedGroup 6 0xc9c847820d14d62d042af81e5007e0f34185911716d50c9e847803f22ba204c193830b07e200fc056820d205e0d8c0f28c3316090d8e7f18a2c864f423c203803e864730cc5ca423186e20d8a056d08f064602b44938323015a08c4104810e846308c48478b69007e0c9c3738b34864f15246598bb684630c8c8478327021e02b4104d33d034221c40068165041208c2193c367007d0c8e0cf80ad864610341939291015a157c1b28b35266a12942268bb086cb194c59f40ad881a423c01f83272522079419180ad12de258c4c4847513050c9e2068323015a1784847803f09e20c9c08783fb0ae608840c186f7165a0c2c8ae83652956204a37bd33913921c3a193c03f0796152c5af8b3507ea0a24193830b172d13c6847803f081a079419180ad12de13c44ca45e1815a178408744f189e2258a2f0c40d064600142f0865316421b9e2038b2c8bc30c8c056800512f6101c4c1440d94d20c8e191908f29b200fa191c323211e151c056840d252228dc15a892c881b423c01f80ad081a1b7a1b3d25b17d10c8e8478323007d0a7e8ae8a4e815b0a7c84780ad18661d040f2803f06ce2ea45a28b6f08ea2ef21b3c1e506ce2e8c203d15d203a0bb214fd08f007e02b4529829f0e8229ba14fd15d10361dfc17685e0815b423c01f80ad294e0f2c3878711204a1ddc3df829f17d200fc373933b07c6068499e840706da157c971867d1156078404280e28dcf0bb48708b58815b30cc84785470e8202b45354367a11e2d7c5cb83671b9917866198a5a8ba70dbc647429f98660a7c3a08bb8853f30340c187a9172902b6056855d0a0230340c185d30e861ef42bb84a118e602a43d48a27146a293c50a8239053d174e812915d2ae628d2278c983193232e2206c501021d0d9e59a8885172d0a9631182a483bf32c4a9c90970199065e1b3915c826b1ef43df9025205e3f8c4df40ada11e00fa002c549032e02b418a800503b200fc28988b504be04d428088930c4618e41fa83d10bc1065e0568315000a00fc54640ad916a02b4a1c8315116a02b4002838b03b213c42838501032e322ca8d808b1785065e27881df032e22d4002825f062a076428983f3259e14043738988832f0c5445a80ad02ce00142898e5901521f2c0ef41358aba255a056c549062a00140ec851303be174c09a8501116a06d420683d304be0614870873d015904d61f9855d054e15e40cb87c70efe438409a8a4e8ba70c5400281d909e214040ef88b50716144c12f83d50e12301a278c315000a07642ae85790f7e40bc7f181df862a00140ec8513116a097c0ef8c60881b0c5400281d9116a097c6034185a8d62e5a07fc08d124502f6400880b2052103405e40ad8a920fa42b082c5015a2b4a05ec215015b40a40f38217045613c2002c8b504be423c05e8005030a2a32002c8b5000a041484780bd015900163c8908f017a22d4002838b02ce03fc72c905b0dee078c01a82d7889a024207fca8b056e24f205ec005017a03fc16b88b520a6151444842d796821d7459540ff817a100445a80050f4e15842a483070ba61ef4649857a817b22d4002838b02ce0f7416b92ff016e02f407f87b500fe078a16bc8b5000a423ca1c856105ae043c38286f719222fa42bd84a913111c16002810f211e22d437b946b164d1bde0b38e5920b6005c0d988c485af1bdc38288b5000a0e2c0b383dd05ad1c164c38561095232442bd46f78dee22d4002838b02ce0f7438282d79cb20fe446282d703c6060c84383b1229a2fdc17a4705966a14342268b308def00142b088b50a9215e43de90530a52149c94e41df8a0251ac596419b8ac215ec251844d167502b655b92ef1281020e43b854b07d2158480c88cd0eea1ddc81487110afe085ca9e8051026602cc056815901be1bdc3824005833600148478a8c800b066c00288b5010624949778a2881071e441e98561033600142a482cb116a020c97788a7166a1dc44ed818103f205544084083916a00140cd85490e9a0e2c2b08963030214042868db513b626544af8183028e486404181de8e9b0f4c2b082cb116a15e43de87bf20521c440fb81f900521d3497788a7166a20460a587948fc70f4c388902f289e07da3a6c8250e9a256a0cdc19b000a423c45a894125de2adc0c2c18506131ddc411419b833615244f4419b800a152484788b503360c2449192ef14061b661f592ce8613066c002908f116a0c244498943101a4bbc3bf882315710c268478005033622d4280850d06124bbc36c844d156a205441146d98abe2aec3c386d120310c2628083ef127d066e45a8309000a152436c92ef1122066a36cc5611266006428086d8833722740cd46d9821e113449743098a920c2418a88b5079e06d436c905d0dd2200440588f52052103462a46d9916a0e2c2b0850120ba1ba46b8902f09421b941fb88108613001445a92ef0ac20c24333c0191306263ca3583ef889a2652184c501113a2652002cc2d15ee15842a488af0af21ef481488b5071600141fb8c131b6a060c3f08a26800b2bdc2a488af020a001408785610af21efc81784a90fc6412c1e985bb0139001657b8877185a152445788b507160b2c275884d07aa15842bc87bf205e1c443de9029116a06d4825937107a62fec8c185bb015e02ac18483ef165a0fdc6098d8502ea36d433380d50009)) (q (ReplayFast.packedGroup 6 0x302a2a7c501159100f619780070036001401e889d000a006c003832f007a29241c6854f171e3f8c2bec40d1001153e2b0850d0a022e141fb8716807b27fc55283cf071a14342808aa1154e022c9ba88f7033a05fc2af803d0c4610e43cc82fb0b4112962b08bb30af10cbe003838d065e18ac252801b000a326c8d5857d0ac215fc2a78fe31002532456f457f8c5617c47e28f391ed209ac575457d95462a042a7c2390c463ce2197c549000e006c1c6854f0afa15842fb91ab065e15fc50d45f7800e0bec759457d8a922ab45038ac70afa2a02197c005065d17862fb8a188aff15e45fc8ec4865f08e47ad92671d110a96152832f11b62a4a197c1e504720f241b888b3065e2a62152c9fd054a28022bec1570e51153e002862b0be23bb2287c38d03c113c6318828709df03cc93f44a587b211d61c69300887f0f641c693010fa62daa21cc63919050e56311843886531f545024323871a4dd404586f503c204ec0d942a58c7225ca003c2a516660a9400d8ab70ac2001c046898686130fdc9a684ed2531001e00282a516fa001c1848bb906ce2edc0b4917f01521e5c57e4309972a0c8c5be8bb711f619b4403875315fa066e1e4823903350a96152839506120f1c1f485610fca2582184c43f000e0a940028b1f0a920c241948b3f0cda20fc5954309800a0a9458f83950ac2001c15a8b3b06122cfa21fc005078e0e542b082a5163e2d041628b2a865305a4970832922fe10fc05b88ce872b006c1528a8c865305a425d820522fe07740ed83a1016e01fc46142b582d212ec15a917e847f157c11f4309a39e1434184880a854b0a94002801b000e20842a48aa30652506c332883f15590ca65518ac70cda55ea191c16925c245fc02080b715a2233c43043098f4254d2152c821003600145518007061205a48bf8aad01520dbc1528fe28613208400d800515922a8c1b38ac6854f113481490250646043a11fc3eb047d066e1b8832881072a648e78798800f001c00d808303360c240798ab70ac203445ae83f3042e1c74817850e8337020c52c41598c062572041c083033605642b0800701a20fa410b90290eea43e443b82a7000a25641bd8946854f066c00382a70ac203441f48217078a0fa49fb42a780362a3400d8007000a2a8c07982a68337001c068801b140e15841f4821720521dd4ab18a2c81eb473c529400781ea2ccc00d800701ea066c0658005156e15844c380b1266a365c4898d0116fa022457e824511010c265998ab70ac210c44c3429190261c743df83230af1066e52c80f58336006c07a88770eda2a342a594f30e220c220cdc00712c2066c2ba82908337006c003894081eb006c0cd8a07095228b41e180f48337001c49840f58a9236c2003c0f5000e066c599800516fa2d74a0c8afc816715842a5857918c202ca07ac19b01ea001c599854b0596158408280b30af62f841b2c44d17720d8ea358b94863300a40a4820d100102ce3de90291b6a1efc388854b079e2d2ca9e80b30266083681481e707ee08ac3ca419b800e296207ac00700362ada003c00702b20c640418561020a22a44e98b16810705643748318800f0564003820d09860c6404183270986020c2a58363168203d40cd4363878a158456a837b185e13b46504327800a2c7a041c3c50a960b2c1f4856103ce04140da80832ac623343ba877702a6052481487110afe085ca7990fb00450c664108a2c854f0c9c3bb8a9707d60c620acc01b02b21b64028c01b1519001e106854900a2130c00341598a96281a028c369000a006c55180510efa1e8460b857d18b62b22028d2371501001e2b085790f8e1dfc3df871107d20a9c1ca81b52ac6001c1e0912e800f01440028c7f11424054a7980290266056404c8006841b08345db820d000a0d941b18719101a001447d4365841a29621b1c36306c910368149025064712246da42c586de13ba106c32327d20834162840d167e0fa40ab88cc881b0c8c9f4820d058a0f141f48561020a558c3ba87772902233481487110942128c0ab8153029215fc10b81f91786240c054802301160b2c23a42c5800a2c7c2b08005081a15e42bd84a317122e0c280844d171508369f484a5058a08349f485610af655042268c70894b0014523447585fe04aa206c3e90f8e1dfc80c420d8f8e1dfc91b820c8647006c191836929b22b1a1b4c01b140d0d96a538b1c86c72d2c5db815716f90c9e8708a968647001455142eb98c21e52162c3e90ac20f042bc823f0f8e0dec3bf820d87d2406450740ad8082139434f85b28037083400d82c500360834056810f0ae206842a7915b27a611341758323094a244ca8c865316750c8e2a4867d13221672175c0ad0036083408785710342456c9e9803f0cfa157c4c889810d86206c3bf82ed130d0b16948810e856b05a42ab913d09c219d48bc401b815a15d400d92cd0d960ad41b48205073e15cc2499034856b006c1068961041a02b461b9325015208141df92cd0aba0bac847803f12d2174c4b3401b858a1574847801b0a9610c415a8b168037423c2b9803f0aba28b451d8a510c720a24203801b16fe2962162c20d211e00fc49881e507962584469896d0f662602106c32706460c9c847820d007e0fac0f283cd0a922d545958289058a1da4466831d1b6d083619380ad041a2942193c0ad0e82) (ReplayFast.packedGroup 6 0x128438893ef02610bae1cd80bf18e50ade2af854b21410a96614873484bb097400383d705fa0a9421d80c104021fac157c12702b60a9e0598c94854b001c12e838d07ae0bf496082a5140e15244f942a59476001c12e83d708e9097600382a7192e3064357909904ba0a9455b425d854e001c06083df0402056c937854511e610ec12e83c7016600740768129094236c212ec2a7000e42643578c19192e097455142a78f222962152c8fb05432d74400828da04a4c1a12eca97158e51245564231861608c20cbc687032d09660128258845b15443f1420d87620cda0fcc54d25d5076658a829a8373335415741a58ada18a20cdc54d0fe106060538bc482b3152414d410d8f322d3a00cc297003103be18a89f0817b0c540ec40b9862a144a059c0b90459029e0da81b880c30f3419540518762029a01ec1a5129900be017810c805303bc01f40078032006c003803d259a00a45468561016600144b08a2d163e22a41e984a917fe2ddc2bd861f0f7a1efc388902f086e551c82580af0156052418e80fe805301442b0803d0052001c00c92cd145a0fdc1c6871680a300640284029820a0064003803d259a006c5468561016600145168b1f16760f2c251877113b607e42bd8029029201843de40b38a9628b2030d5710419006600c80bd00c215840ac80b326724cdc153870e816702f400c806102b211340878fe30afa02ca0acc0bd079e152c003838d00c24dd40a38beb03ed02f600c887d007a001c05e92cd0b4620048128061125645742ef40bd800e00f4966806101160e340f08549030600641e886231fc61f4ca8b88010c6240a410980d1108e02f405487990f2e284205ec3f905f6429423a4061803202f460a806102b2263205ec06100321584003803d259a0564046892e80c3041400c800500c2152c1e780bd054a0c6457440bd800a06d401e84c3003201840ac80bd000e097411c838d1d060dc4a7e82fb25362d4a05ec3cf0a9615847f183f701790566152801880c3001c00c803d259a00140c083c90336056427885490fa6141c3118a11143e545c1fc82fb08ea18c41d1845500c1066e7f18395113a20042068a648303284c52281598946056200cc01b003206049c589408303001c01e92cd06d10066003803d259a006c002838d087e006404585bf26ea07840af819b15460f242af81811e8a1c1c89a419b85f603943ad401983360a34a7e82fb0abe006450288db15290a362af801914fd066e550855f0031060653b8623087103fe81481e707ee05d41468768807b03fc01e8b3e82ff15842a585790f7a40a417540ff82fe00f407f83270ac2151c485896082ff00f40bf8007071a0f64980832711c22c5a0bfc0ff007a06040bf85610a8e242c0cd417f800e00f407f8181071a1584a6c91cf1002409496d930502fe288a0c0c561000a28940c083d31142079c2a382a112b212a42bd8b770f7e187c388902f0fc62fec0fb84c1015e02ac0a584c523e605d424380d50db50a8600288a1020a15843c1818107a6151c4ed92db0ee205d46da814b02aa008c5fd419b924a066c1e583ee833724944af83cb0a1a129207fc051007b0adc00d80ff000e066c01e8005128625ec2a483c907b2188c7f187d32a2e20244b786310e8e0fe44a982390f2e0a8405482870402056c0b285211c15066e07f803d00360bcc43e819a85e7250c2b08666833715fc50440ff81fe158401e808d05e6473c40387530cda25440cd898085e700144bc40ff800e03fc01e801b065e0adc33691cf0c46201c3a982f3126e051c4448796865f001c1c683d90036001449c84a90c4625742ff951114f218ac8438cae81ff00f42a780ff06c20cbc1b385df889a043a197c561000a10c41974361807a0d842a743ef894a14041f743619fc6202c3d08be907dd03fe01e801b000a0d842ef94d90abe03fa1b0c92329b224e2179c3d1126e08e417983608bbf27fc2bfc55f086112962a381570949153e01e801b0a9e14040878005056e143449f89770abe1e7c8e7454f807a001436f88430abe00644bb44f18abe1782277ca331f3510fe93491fd03c50cbe3708928865323940f14323811623949ba403d8036001c01e8329071a0c8c04581e103064dd40ad8ac71fc62004814821301a2211c22885de86530c8c226832f007a001c2a48501087e001c01e83d9071a4c04191801b1fc620048129573089a2a6a191c01b000e00f4002832f07b20e3498083230c5615241948ac70c461f4c1ec838d2602326c5708b5704720dc47984329800a2e22191c50d0a922afc3e98b648633188c7f189db0fa60c6480842a58ac200620bfc2fb260218c41d184ee807b00f444e8322807b00f41e480070036153c0f2817f112620048128aaf2ae60c2c1f88a990ed2183417d84f082ff006c0038323007a0cbc286832901160e349ba80050a1e06740bf80430a9e055c0f282a505f618ac3118c0b15010a9632483c9054a29ec53b92eb07e20c5a2a7c01b0c9200f41978007141214341c68a0526ea28040a392eb06e227ea191c54f007a0cbc003801b000a15fca6c8561064617dc00c8bc88bef141c7f1880120524e4c5cf457f8afe29bc283832314c515fe2868501064629922a7c01b007a0cbc7f18801204a188c003838d000a153c5668507287e0ca454c808b26ea0bec9348a830c56))) (q (q (ReplayFast.packedGroup 6 0xd9c5db408d8036301201fc0a7007d01dea35810e807f00fc08280190222040c088855f00ee00fc08284a90a9202342bd87bf026a40bc08791cf00062712088c03f020a31bc03b84a90abe05642bd87bd204a45744ef4103a11e0ada05cd08f003101de01f8103017200640038077003615241f584a90b3a1a1c55640b98032001c03b80b9156d040e01f85490f22006ca358007003212a42138b948173239c003403f809e247c00d8019000e01dc4738791017224f200dc007005231ba00cc0a70286330c00c82911866050c2af825b0206006c637803f07f615cc2ca903502da03441c681e30b7e01acaac896b0221006e00d89bb0862267201fc25b02860b5414881030abe006401f84a90af61ef4812915d16ae536451a4103803230cc1fd8573028600fc14289490442259c1b881028523096c148814312d6157c0a18019007e2d74184c3eb11950a460a1804f0f2225a2142c143050a245a12dc14300320c644e64143814e096c0a1801918660cbc0a18019186600fc2ca829102da00240058575071a16cc2df80392ab212cc7438ec3063e384a148c00718de00640a18869007e0e341b389832812254a0a1c25b0286006401f83cd0052157c42089868033013c00c40d998de157449189430f06457449d40bd8ac20a4205cd46b12fd006605c801904b62a5a05cc9410033006405c8bff017a51ac4c040198ac2069c00c8bff0f3227bc2a483cd021e15ec3de87bf205e1aec35e866b081a027200cc96d0ac215240d38995065e006419a897911a620b41b392db204e264c4098309032a4b3406c87a512610cd62b0881d130d0cbe053891e86574e4c4c0432794020f94ac04323834e043c1b3833886330a0400341a7834e1c0c00342f1800e270499b89a2856f001c00289bd123221f44d6428598de001a0a1c04f123d028e0ad81eb0ae6162c42288710146050a140c28102b6211412e80110a650a06479853707520f7c100888f081509762b9816502b621142748760842f0f2c18a823724163dd40c04203a26249a410141f587be07a415881b9049608042cf833483035284aa3417d8dae1cb4095c14d02a2296a077c4b709a5020e2938206809f00a41c38029014e26bc6198029014e26bc84780a70052279c01480a70106013c0778c050aea1b2c01480a702b20f040d3855d139a0f9c75f90db02561fca077c04f0ebe03ba027c029014e26bc01488b5014e013c4ea8029014e279c0be80a7005206044e188a306f626da0c0c0a7134905f601480a7134a55e431888fc809f029c01480830052029c4f380290302029c4d28c05078200a4053855d02fa27341f38409119a1ddc3bd873b109226dc6db804f17b905f605389cd0af60f9c17940ef805203bc0d3878d02fa42e4606412b8ebe0bfa041c0ef007e26b2014c00700520bf41eb838d083a0f8c23a825d03f6020c2b081f50942128c10b93a50256204c38e86e50d8a05d410a86312aea470210bc029000e0bf41eb81f504ba020c250838d083a0f8c10b812e83eb020c2b08029000e0bf41c6825d0a9615ec3df81f502571c441eb841d07524b2c5fd9183297a04aa0fac0830ac209742a58029000e0bf42bd87bf0e220f5c1c6841d07c6271c06881e303ea049a129c1dd03c201fc24d40838052001c17e81fb07ae4b0455f855f010507ee1c6817f8ab60c8c2d04083800e00a417e83d708ea4b040bf8c7504ba020c400880b204a1e8496d84251531020e2a5808318c21434563417f8abe00a41c6800705fa0f5c95792c108ea10741d580b318ea314c1d4832f02fe01fc9d2849b09ca19d42d7869d28e60afc3fd8615024204543ab8a7682ff00a400382fd07ae4b0463a80b3071a09742a581e103c616cc0a381a302fe1efc2bb8507159105fe817871107a64dc40fd861d025702a49044029800e05fc17c802904ba152c0798253011612b409580a907a61dc45fd4253800e05fc17c828f0f2200a42b0825d0a962f842bd87bf190a0ada0bfc17f0f220d94014417f8f2200a42b0825d0a9605fc12984eb017a2f84484857a82ff1e44014825d020a2f840bf4253820a0974014879116ba23bc18c87aa82ff15842a5857b0f7a40a42928db50ac2152c2bd87bf0e221ef481293071e4a1e6445e8b6109da551c21b818f02a605fa014c02905e22ada027c6470c3e0794a55831d064a1cfc14082850516013c129833c85e30974178800705f200a42af83368053001c17882f904ba152c01482eb0e82128425683270abe2d7496d88190f420c642bb419784a2065a193c3cb0a962322178c2f1000e1d1455b42f186560c9c178825d0a96022c07984ad025602a4a7987110f7e001c3a28ac717d2113456442f18abe001c193874518ea0974079854b0af61efc1f5870b0c623214178432b8abe15d4003832704ba03cc3a2854b0656022c256844d025602a4a7987110f7e15ec365901106c232f455143618c8623f2195c25d0a9631d42bd832b0f7d0c9e0038745156e001c3a2825d064e157c54b8ac70f0e4382193c25d000e1d1454b836121c22a8c193877686c30f9c2a58007062a43844668db70eee051c332879b25950cde6018a96865f0f6c2c8432b800e1c4481792cb202a412c857939a864f0e2c4a74319975e141c5dc421781a2085a179c3cb0f7e40f43e342178ac2152c10b89c70e3a) (ReplayFast.packedGroup 6 0x33e00b810f014e302400280a7019e005c08780a7071a22c43f583df03d2069c20981f5040a016c0ec823f03460174287423fa21a197c1de82c70cb608669af86a8840b005c2ef41a7814e005c087838d0fd60f7caaa83ab034e076645884570a65069e95f9208808f3ab474b8e431d6a1e4c0238eba82ef05dc3604165800a25f44b8898b130a51244cc40a7802e043c0538457082d029e00284f7017100c6002897d130a07e44cc401b82ca056c4714017800a005c98f8031000a005c98f8996802f006c0539313034e076400b801b211e2a8c2f8862b1dda10343ba947483b3029c00d8179002e2a8ca358b78834f2df400bc0a700364c4c0538017206106162a692ce802f029c2aa801b002e1a7c0d38295060e06140b48205264a13941cf905b0082444c31e4017814e006c27581a7211e005c0c2c1d90309005e0b4932520b61ffc0ee80170365085e2b68864834f42640d381d9880e0f04a38877724862e8a0d3d099030b23ec31d8800814719b4051417791fe204a0acc98310f64dfa0a1cc690811029e0028b8d0036029c1ec83f9259a050ca88838d2aaa0564002862b27c232d40564159800a0f345978b470cda153405141438036239c0534103800a08e49f0862b1d1902b60028b0e814f013c00d908f000a2b2c00283cd0aca0b145d3402986f6255200dc029263e006c5a68029263e006c2b180a70ec6449c25083f50be2203a053c029263e006c05394631545029e014931f003625e2014c005003600a40868971007f00140184029800a006c01492cd007e214c5bd8b91050215348ae8b2510260f443119412807f001401f8031000a2514a358984807f00144be8b7b1552035c31c92f6805300a401f838b20a61514027883d078e04d4051d3bd0d7500fe002801b171900a6002801b005200c405c4029800a25f45548b81078e526c014401b803600fc30287630aaa47d405180a716ba040c1028169264a0e7c111905b013e453405685368207101c5ab40a3807e155400d860502060c0c33684c303e6050c02d816504ba028c75d40a7807e006c08180a7224e12842aa91f503e605640b6856326c505b63118b3e82b308140b49325073e416c8df853703c6010434f84e482871554893840b0926088a01fc00516da00140a1840109ee00fa0a1c005028613dc966815922ba204c81791cf0139056600280a71755050e002898b287e4b344099243133104d60028ba682070a0400d403f800a101c4c2401b803600fc54b90e10eea0366812943e8037006c01f909908020c0c1e683e91d6610242068774817300144cb401b879a00fc05c801b07d210243bb902f239e2da205cc9930a9a19b401f83e91b6d00660028018807f00fc9528b5d007e4a9455b9463017102f63118b32817300fc9528986807f001401f8abd153a4b3456780a7a39e158c5f9403f807e02360028b6c807f00140f3803f01ae0fcc04692cd21322ce414486230d721c749da8b9a811b00fc027808d013b00145e8408d87e6035c2b284b7239e200481490250432060c215814709120b8a027c005177500fe00283cd131625c44a292cd0aca2664336854d250e4b6a014c3e726de4e6200dc565184900663638b2e800f033c002c019211e001c00288b50032237c01f857500521c0c1ed86cb009e023400d8cbb11da036200dc04f000e001445a801911be00a42a4801b127a02e4555408d809e001c00288b50032237c01f80290a92006c2ae8a0312460f1c193404f8aea001c00288b50032237c365803f0052152400d855d0e060f6ca3580bd205e1e4452783d326e232ec31081850a020272003c04f000e029c0a1808d27162c7a003c0a7000e04d4046810313a9029e003808d007e029a081cc6f0a12040a003c135011a006400383d705ee4b040ac94b3154505660468135000e0f5c00c82f72582152401f892910f227fa09ac135028602344768b7c828702344bc4135811a00fc49487e91485029e053899e811b013c04681350286029c0ac855f007e00640ec8c890af623b43df86b302ed050e046832e826b029c01f89a4811b02342a5801b0aba001c00c8143026a02340a188ed0a96006c2ae84a910de15ea0a1c08d000e00640a182f707ae52cc96089408287006c07a8986826b0bdc1eb88dc811b023400d855d000e00fc00c8549026a050c17b83d7258212a42bd87bd081a281a0a1c01b026a00fc2a4855d095215ec3de90250aba0c2414f4135807e24c2088c4bb15ca466a07ac407130102e61f8868709521672046c04f01ea04d42af80b90a9615e43de87bf204a1c449818111020602348ae89bf2672246a088c55f0a9615e43df871126061f1c3bf87bd204a00fc08894ab21b20bc428b8c6e8173023407a85490abe15e43de9025026a00fc8ae89a105a602e45004135826a152c00d8c170f7e1c44aa3902f29561f7c8258665063a085c74441358036157400c8007051e00fc09a83f905ee0f5c2a485790f7a4094851915d2582280209ac01b0aba00fc2a485790f7a1f1c812877f22ba0a7c1f5957d1429040e00c810318dd044648e82ed1235040e17b83d710e6305a07ac03f034e4fa4087855d0af203d41e083eb047e0dec179803f06ce287207ac019007e4fa40d3810f0aba15e43df8323000e1ef4812915d205e040c1eb82f720e603d2081c1a7021e)) (q (ReplayFast.packedGroup 6 0x11c05a82a5258a006c03f80b30b5a0f6c04287b5274a10c42ad834b0cca4f746db4047803602cc2b7815f11ee07d448692190546115402341f5803607840afc01b0166233c042815f054605ac0f1415f8166233c04280bf033a057a034c0690ade0bf41eb801b083a0eac05981fb03ea07740f0845500fe16b402341f5919e021405f94f903c501a66198289026a51ac254401b803601a41c5838d016a068e479843b01820f7c15782008037006c0d181d5033a1104034815f83ea04c200dc01b00d30e2c151401b82be01a42b780b3095a076c22b848d092607d424d801b0ab2016c5f341f588ae124c63b41a7891a150a0afc069016604c409780bf018203b400e8c51034e213c0ed84bf02be12620d3c069025e03cc09882bb017e02cc076801d089a467c8d585af03b207d2034c56f0166022c4869219097e0a8c84385af00d252f442d84c7015901a604580b3121a486403f9181010a12fc61d856f05464c6c1d08c53041a139442d8f8f1f46069c716404781660214467843b04a6156402380b3121a12345f383a707720a7c4274047a10e02cc04288cf04a6243425f80ad03ba10ec2ac85af00fe31443fd8cd50a8601a424b82ef0b2e02cc48685af09f2011c3fd85a7061116be4d993208b4f1ad475840478166021446794bb2416488402344f98166243425f8085119e01fc628843b025a13e466a94bd00d24c6c61d94e289f302cc4868085119e01fc628843b0586169c98d936500d3057c034855909f1169e1d08dce8a07075446144a5866a2fb425144318672133c21884a50a061e2a2d1c3c725a1167609a83750159165e03f909c8aaf071c2ab407d89961d2c856851480030d5c32887ef0d1200043fc873900f915fe231907f0f0115f62b28189115915ee1d594bf04ad001600293f085470014151429b800a0a6a2bcc0050fad15de00289f88aeb00146854561800a54122afc00527c10b7600282dc8abb00149e4455b800a4f1a2abc00522ed153e0028bac8a9700144c24549800a25c22a3c005163514de0028a9c8a4300144e84515800a145228cc0050a31145e0028bd48a2700145ad450d800a295a284c00516f5141e0028ba08a0300145cd44f7800a2f2a278c005133113a60028ace89a700144fb44d1800a2eaa267c005177d13060028b70896f00145e644b3800a29ca254c00517a512960028bc089470014562448b800a2832244c0051565121e0028aa888eb001455e4439800a251221bc00513d910c60028bb48857001446b4427800a2c92212c00512f9105e00289d8882700145c8440d800a2e4a1f7c00517010f3e00289e4879300144d443c3800a25921d8c00515210e8e0028b428737001459c4395800a226a1c3c00513710dbe0028b1286d300145774367800a2b8a1b2c00515b10d860028a86867b001457c4339800a2c0219bc00514bd0cd60028a66865f00145264327800a29c2191c00512690c760028b10863300145104317800a2552184c00516110c0e002892085e7001452042f1800a2dca176c00516c50b960028bc685c7001459e4205840a40ca16cc3f70ace1b54409871d230a085433e859685ab34d44528ef485a7027c08a94d2849b0facac6416d8aaa414c0b640118022122c12640a58ada20140528670858b134495584ce856f2ee4a358ab6856b286c0588ad484af0e7c903422b800a3b146918e4503c206fc14d40db8aaa4df205ac005050a2eea04dc551078e43e4a9b88291f7a1dd43bb86690cd6187c3a4822b0e2248a40a48153063a1da404d80b50de21b3436787c901b618dc12b4295800a29b2144c00515950a160ba8005078e2f4c5c685d3174d0a060028b8c82eb050c14081750dd20fac0f283c310b22e2c1bd831716d649d4542417582ea158c1f5905d10024094a1f86c50c62223444380f3152d05d6ab18775205240940ba930501a218c4443428187d60a1452586230502282c93a8a55147e0a2464e42818c460f0c16c8a3f095e0d440798545174a1fd20a1c28102860fac14a8b410ad612bc317825d11e22a9c825880d0efe55f454242958ad612bc31783c50ace210415a80f3052a1fd417c863115ae2c8c1bd9486856b2dbca6c8b4c853f0484a5f41438502050c93a80f1095e09741a88b8705230bfc2ad4143853e2a342b183eb078a0ad425780f305221fd417382df05ca050a15ac3c510822c5a14fc563056a4a9c14f83c5108253645b442b58ac60f144208b4d053f0be414ac4af052303cc3fa855b025e01fc864428185020a1412e8a30850b291c2038a508503281c1f48a4714360dec9bf92a714d1097625782ea82b3005c087802902da07cc15a897907d609741b7815884bb4dfc4c94029800a05b400b810f04122514067897d12ca0fa40028017021e00a49bf90ed283a2662014c005005105b600b810f03d205b42ab8205283505b600280cf0c5605b427b855521d212840f9889516662df45db8baf0cda15343118eed1dae118c35b416d847e07cc00b810f056a0824067816d04b72a341f58185158d05b606783c702da2c7c1f4840926f62cfa0b6c23f03e622541f48555019e18ac87484a12ac61dec3718185178605b4776864f08c63b5a11fc00509ed081635885a683eb00146468b0883b332a460e81d90e4611847ed41d988da3f4a050c0a10cc1069e00284c917a1) (q (ReplayFast.packedGroup 6 0x78c0f0821180ce306a024c13f158e0be454b80b3027a0bf422b83ff155a512455183db0e6a012490c910d23e105de1f494f303ee02a40a382110251057612e801a8287157417683f308e904fe09f8553003504fe1a8801a827b006c08c811f024a022c042807f04a630d4486813d0936154c25e8fc2827b0464092801b05f2084c042808b023e006c2228119024a094c61a890d049204ec8db813d027e05740f6858d08760be417e829707fe06e40bb814307d615a427f867d13661a44345868d0bb60d0444382930c620efc80f86c082ef047c08c81250036094c61a890d049204ec17c82fd011604fc0ae807f1322091c2b484ff0cfa221c31881768493046400d812500fe022c08f824903ba02141298c35119e091a129c52b237509262c6808b00fe1a640ea8245048f43244434245961a43a2109c6150fe9067e88e9423286e19ec0918ab082df0fac3ee416b8c46420209cc3d5059902d60c282331866319c00d8c0d033e1d041d4839f0d96157c31580b51ffe04e41c58212827305ac5ef816f088a04e2109c24903c5081e34e951c830b084c14d8247048a0b94103863907ce0f1c0c284050eea4094362851d25a2188c59d4185848e09141e382e5040e18e41f3856d06ee2ca431186ef0c9612843178185173d091e122824706ee0e04579424785ca4b0c530824505ca081c1f3882705ca15b4123862f1785091e25782e4848b30cc5d742138e820b942578212845f188c1e883e506ee4b42103cc33040e49d4117824504a6273c5af8b6f16ae0fac1bb915d10361dfc2169147048e28f2129c56d049f12bc3174247a5862c62122c22f24ea12bc8a18b68845f081c14d822f24ea4be451d94650e221ddc216927516a908be93a8b5c840f12bc3a0820704272e1c1a84207895e0bac0788c3324ea0a420facb3f029e0a6a0e1cb41237a1a1c59541638d9217ea081c08d038602b417b83a3007e0a040b182f7020507be1e886bd20ba153419341c3811a0bec0b181ef03860bdc1e183d1062e0fe42a5837106f21094181941709e20fc42a686bd100240a4812915d132a4f4c21c81e72a2e4614318835906a6084c3b480d1050e382a0e1c1ef03860bdc12741ef85f60bdc11741c388360e24003416385f60bdc0b1841b082a15d411783f907120f0c1e8831703de335411b8245048e5444212800d0b3e0c8c1c683130a960c0c1de875503e9058e17b855f040e15d417b81630832094c3b991fd24ce070c1b24253aa2247f493387732a8609d49c58318840f0bdc17d8207045f188c1e1420782c60bec18b82f723fa499c3b981c3aa8609d20b1c2fb028300fc05c404380863d148629134817702ec4678bd88203005c604810e81072b9c57f94d9142d01863118a2c80bf188c546403187f6319c02f803107b215c494883fb281636646e881628063018402f929105360fec2b8822109e618141ec86090402051c619854b062e0de4445803080c3017c8e6806102823132030c06100be4a4414d857107f6502c8e68605010608bc12982070abe18ac0e180f70b560404289882b0219094e20d8574845f020c0b1420780be15c42798605211e13020b1d1eb075e017c948829b0ae213cc30283d90abe18ac1c486a32a22421c00a8369067a20ac18e4083820a017c1fd857104421814304808321de3562041c06100be4a4414d857109e6181417b8513098220ac445810c80c3017c8e6929105360fec2b8822109e6181416589cb0282020c03080450086058c2ba87cf015a106c0368d3728aa1a7413b84d082c70fec02f8571044218248e689cb1846050601b80351cb1020e04186050187157ca464083820a478a02fcc33021e005ca8087c300be08bc1ec85730f720a94100405f9866043c00b83fb07b2017c4f180c30106088202fcc33021e005c14d908f0c0a017c43495010f8605042a58549281a0c5a0a0c3d900c204ec152825301050186302829f1cb1017e1fd91f707b20fec10380bb1866043c00b829b211e18148f386eb00be471c14f853302c615142a58549028213c41f682870a0a01841c48424845f30cc087801707f60f644f191c511a20882103c207045e149ca0541c39d9234b40e18e18845f0804103916f045d0a961fd94790bb2088214fc10501760fec06184d9021e005c8e382b30a4e502c0d78141055647ac1d78105021e005c351908d293253ec056414187f60f640f4829f28f208840a085d9077a14b48e3429f87f60f6429385350e5e471a129c3fb284a14ca0fac30b029a536a0d1c38703120d820afc285071d01a609a9013009d011e022844a803701a402381f5034602d412981f50e8a057c023806900360a7c07986cb0bfa0bbc3ed863106c20dbc3e0833c853f46ac12981f502be006c0568d490cf648c213ec3290261094e00d820d816608320fac01b01660a8c0fa820da6ea114460d41f580d21b2c151815f00360a940fa81fb9dfa3b3c69a8edf04fa119c18441f585460c5417c815f003606d409b8ecf1a6a008439891ab1d55012605f804882bf02cc48681ed010a10ec03f808b00d2006c0af82a307b616b43da8347069606e433293dd07c636dc027415f810a10ec03f808b008e01a400d80b302be02d42d687b507b60d2c34e8ebe82bf011c034801b02be03cc36586ad0d56195c16485f305dd057e21d808b00d2) (ReplayFast.packedGroup 6 0x53428f81810e1e08dc1f88769050e0684840855f0c3a0f5c16082f70206106c8d59409015906862ba8164833f53641e4882b0a190436086828082ef043414080f70536423c0bb804f0ab627720bbc0f7211e0434179850d071e0c640b8d1ab2811059607480b8821b03a40a040fd899215fa07bd33d021a06840f081dd01ee11342da80fd093608243a08d56821b06843a093d3252215c41c5817122b62c34463816525224f4c3a0836d071606842b8817122b62c344638209036e4c842c58be526760f8c226933d092646ac0f7804f037205dc0cf81ed04a204320f7c2f30a1a0cd412881ed9d3e3a7422e8e9a837319640bb819f2afa1304038877b04a21cec74f8e9d08d20a0a0dbc339067a0c641b4831d294e1cf4a68419f8af20cd432c84f682ef1434284865909a105c634c933d02e205d6249858c82e34cf434c874127a64a4424e8575060a315c2a44161a2ba18e483740e99866013c0bb83e701d20c6c0b88161038503a60b0817502ee0e8c3118171078e03a4259850d191e14c41bb88010792097c0f740e982ea4a24074854d013903a60ba80e9053605840bb83a30c4605c41e386bd045e200406c854e82ef423c046417182ea423c0b88177033e0bcc2ad831a833f067c0bb817502e20f9c18d850d27ba08ba0cfc17702ea087c0b883c7211e0f24290905d100214c41e7417782ea05840b88a2d0aa2423c2a383e70abe2f720bac1610abe18ac1518eb682c330cc36580051d7d01a62af93dd29ea20343bf8068827b00148354117940e54c453540ed87b636dc5ee86651691037631c9307204e4a5c4188812818b39946b381bf1f7d02d6294921280f30e7ca02405180a23a442e08e8480a317142e18eda808f17440234049823210a48c4403d807a0e041bc8b94807b121457e400580920be417e8079024a047c08c80050ad6094c443862f053618c402880b5181a319c111861507560b1c01c803d176e2e5445b8bb8816b00141a882fd00a2012414d8079024a4b0c17c85290ad618bc55b8bb716ba29641f9857d07a63c3c5dc929d0e1d014603c8005024a15ac31792c300920be402883c707d610243ba8777204a1c4405a8a07260e28ea05ac29b28ca2b1c9838b6880a301e408c8005110e04942c68049053615ac31782532586047c03582f9181a319c1118615223a0fac0c183a907560b1c01c824b007a43944f58021078e10243bb87790e221c3402880b528ca1a0a05ac1cb039e053c2828a6a80a32f3c3438ba2800b01e408c811f00d6012417c82fd052e041405a80050416303416e93a50d96060c0288dad1d5637841c8805301321de406e870d0df2072c37986fa80a34e941768339277e1402002c0ad05fa013c03c811f0546031405a93890eee1c4417c800507020a544139229028e0be400282950546046408f93dd013a4b4c332853900ba0f6c9698fbd0cca1874272805108ee212a062c3db0166080402e85aa816b012414d407980920a6c05a8351095e1634062807905f203b4351935f033e48c2076c2f9016a12bc1a880ed022e15ac31791ab0a5e14b403c80c50e6a051c05982fd03b204f444681611d460cfc6464161943229fc57d83e927a104f617e80490c5e42a41ed82f90bea127431f81290c3602fc8f890e5236e0ffa05ac11701da051c062807905f20bf409e836d067e0d0c36580b502c20edc8ac86a482c30ce418c813f8aa22c1a05ac6cb24e202d209ec6cb027a19dc823923103f504f635381370d59045e06080ed016603142d5816127be4b0c02482fd022e1c4c22b86cb0aee395208bc0ed0166031403385aa81db05740d880c507b60be417e80ed19aa0ac415482410662045c09480f1054e07b41ff83bc822f012417c84af022e12bc17e86ca81db012417c82fd01da12bc36581178f9e04f2076c04905f203b42c691ab027903b61ed80490d3e0d3c1d4830f18ce0ecc22b81a8818b012417e82a3258615ac257862f018901e602482fd095a01e415192c30ad618bc14d80c582f60e3c0d840798092031414d95490a5e14b429484ad0b1a02cc17c82fd2356045c09480f101da0ffc03c813f0362426c11582691a26050e0e48e4a827f048c22d82970d461a6434f844d0042198c227849d076604fc6558333275e16c40a18175037e3a243fe8e9e8287347c68991a11a55048e3b58f4480f301e40dc4117818a5524297852d095a16341ed80b305f20bf405f82ab0562045c091911d08a2163c22091f109060ffc3519441236503161ed80b300920be417e80c50152030415882dd23561b2c6a58339049a0c62062c4ad025203c40768a8f02ee051c8d580d105ba050c84d81b7067e08343b58339067a03141b0420d87924f4421b41b79c8a11342bb4177a3561b2c09e41759ca239243228e4c82bb32ac09fc13f036e0714725413f9a5206ec689413d9c3e34d477a8eab038a14841c38251079d02d60a3833f1a960ce418c8add27a1012602480b50092113417e801b25860a140ae82b7172902d61c5820c8093006c09f813d05f20bf40598049016a0a8412388fa816b01241a88545016612bc961813f027a0be41f480b5078a10243ba877720521c440bb40b5947629a498383c71026206c817877f239e200c523836d0425012617e80b5156e0d44297852d01664b0c09e82fd009205d4123c38b0427))))) (q (q (q (ReplayFast.packedGroup 6 0x17f478b8c4e81572fc42724033936a312c0b982691f1100a601480b900360e2c14080ad005202e41c582a323fa53f41d14029820a00a41c6804e805300a40198134805302e401f8028806700cc05c840106da00fc10f80d303ca02ac647820881a702e401f832f080e0832019c0b9015a10040ea836d00d6158401f8391043e1dd43bd9029204a1cec0a4832f0916101c1ae8db50ace46146329305021e0d7c0c681930cfa1a0434280d101a618c4309933304fe00cc22b9377210e480c74d4149817200fc14080ab815a0db405c806b06160e443bd873b0eee40bc388877507ca3ef4433922917f61f7c3b4861102a60524055825504fd02be23280ae8567180c05742b188ce02ba157c463015d01c603880ae8557129c05742a988c202ba153c45f015d0a9623580ae8543142c057429f88de02ba148c46d015d05ce23480ae824b1804057400184d60002024c125009102960b980a4850f0f74547428588020a120acc40102b100a62008028821717bc085417d80a605f2141d2ad021905b6082816c84ef15543ff80370f9909d646c8023296d06ee2b3855105a206ec58341ab835644aa134c45d015d05d6111855d0e02157c337809c818b05d40624249a7aa438211ec2ff000a0c12118c511015d08962ba80b8842b2b5457e89b1150107fe2e693e280df01bc05741718c5605c402f8da8836f3e540db8f950c8a191c7d741d98dd606c20e0caff142e055c573419783c606c414d415d83b60572009c00d0026024a07fc0ff1d6905d60ba81c9188106160ec8483015d05e675b8eb50c8e3ac20bacd7d038234520b3c05d091a05dc22c412b807e0a0208ec1b5025503ee51c80fa81ff3ac43228eb8815f03fc0ba8b8302ce02bc08e851f14c105d60ba80af023a29840b39175178505d617286c905ca1d44172855307aa19e41c486ad0d4e17b434783110cba4ee41a440af85ca1b245ce82e5015e0a6c0bc8abf02ea4bf20bcc70f20524f2a0b3c29b015f065c1c680af044a1a9a057c0af02f2065c0b385c90c1616949508527184d059e0578197255e0e3408e8185083e0bec9238167019618ac6d38da11b52367413c81a0830b065c1c681790cae02bc83d92af023a15ac25792790b12309c18095030a5214ac296859b0bae0f5c98894df00f2115ca6e81ff2a4d02be0bc907b032e0e3411e838d032e4abc0bc907b0ce602bc5ce8163261a0fe40c2868700423cdc34982151605061608e8a6112022b0c0878b67020a091a057c67707aa065c98683a90b222e741fc817920f64abc1c684eb235650f405792310d5502be18a81b50d2608540578ec51d8e3b0474c85190b6e1ec492840af815e06141c287670eca1ec43ec85191d3e1f9c769421593563a8c1a28125007248320c2cea106aa4354726417982f206120cbc1970d9205e608e8a6125222e740bc84b7277a41720cbc6c9030b0474530817920ba200431184a30aa22e74252838d0c7235440818eac82f3010c171411d823a0b920b0ceb305723bb208ed0310d9203fe0578bae81ab0facabb8775204a0df42b388bf230a092461740af87d605840bc811d14c20f1420488f910fe2afc3ba87770ace518c8149025046240bc36286c3205a085480b94f303ee18d431980d501a602bc09980ff26e21b6c32a86210b3104760bc8161023a0b94200816d05362afc1078b9c82f304744c64161823a26341058b03023a0b94200817914c221fc0b0417982da0a6c04a806d1a420c140bc830682c307c41188196823b09a40c2816104ea061413483c5000a2e745818375210e047213ac269078a06142b3884116c906160c28abe84d30b9497c8a6084bb20e47aa4249830619f42c9810e832f04141e281f129e607dc55f8167020a51d43bb877f0492206c0cb424985ca158c08786d501ee2f0c8ba829a832f40bc82592e304922f0c0cb822d099a1cd4769424985ca1b540878687173908c62a88a60832f2e0ca538bc2830315a42c241718eda25020aec15d0535059e0c08b3a82c31ba459d40a7a586029a0a0c4471cd6111205dc97f131224b442f89748087097400d80b9028202b402180bb0206106c17b816128c612220b0d46302e2121a05dc0bb0086065c00d80430172058424494630a25058604680ad003602e40a0804304a2518c1248639258e3ae2021d56505ee097420d80ad0b2a05840f180090085058600d8141015a55940819291021e02e42ca808902ce15e40b08508832f0a54a59828882cf0fec2b982210306006c948810f01720f5c9608103032e0dc4283860302cd065e0b38603032e141a0b3c639046250fca2985068283006c0a04161894e180c0b040bb80361fac067801702ce4bfc05d810e84bb15d400d80b88493121c1b8838d1e8d091e2a887d301b908ae0da8dd51bb6375c6ee81d701fa372a0ddc1bb185d088e1e383d10735087e10f83ef078a0cba10fc3c107960cda109c0f7021d006600c850881630414058420d821a043a058c0b107450826086840c83df07bc14d420180fe140a0fdc55323d249ca0f7c17b036107b68c294a3102506e63118426836f3e943218fa68343188c56a40b1817202c414a4181931a02c4530417d8bce4662095c17d0256290a0bbc553223500062f48000821b0434018823f02c9043614a80f70536043409a837306164f741e6817703ca) (ReplayFast.packedGroup 6 0x77ca328719101a03bc82e8a8883bf007c0fd8109000a2a2ca4e8a9e825304a4027411f80121162024cc6318b202bc0b8401f809e4be408f844d023e0124027829b003e1a8c956401f809e042411e801f095e077a0ffc56900ae1d4425d81d310b5077e8a18185247a308208fc049009e0a6c0ef84af023d07e69538862823f013c2c681fb0052047c3518185254e1112094c5530251077e024804f053612c4045858d0232077c04580052402172c21e85d1210e0db4084838b02be076400a814483bf07ec02784b10116163408f8875023104a61a8804e823f32c45f281198d460612072c2a9054a3f72024c29b009211340a08005009e042411e81f922864504296811903c2065c0728183210e07fc7a2800503f6042410a4119809e094c08480050232047c042807f0f8a221c48688cf05ce0b7c09481dc81cb065c369818480930a6c0fd80050092047c0f0814103bd012614d80e501160122094c5ad07c21cba024c04f00920d4207dd1fd24be03ec92e40e585360424027823d03f607840cb8cb102760394257812884032da45d18251161507ee084908f047907e6257804e83b3042400280bc83af3fe41488fee838307047ef8fef055236220e0c1c11fb20a946bd41c184d202bc6c141719a5605c469441bb83763b7a06bcbb701ae29a20ddcef5015e34d20cfd23d05c204c206bc3eb078a06ea05dc11503b1015602a858301ae02ea0cdc14d0255066616581030a3503a60748289030e04d20cac1950792134ca6c8416832b02740ca8509065e04ac8ba80b90e1e03a481493cb090d06560cf809c832716a492a8292831f01bc69a418d863e38da0bacd8d055e35ea0b0c49302c105c61578d2482cf09344fd4161a10e12441774153812e081c8104017802e043a0a8c03b088e0b842cd8166829308d41af878481773b5405d8eea82834be40274109809e12bc83d40e387a208e41bf81510cda1d640cd40578ad2154c2c484bb2a9a13842ea869f032e11dc02b40b79a463b140df8e4480cb4e94032908c80af111c8238bef032d01462aa801724ee043a027c057009e0144074847480a31674002804f00a21534074805f0aba168a027c057009e015c00280510416130c2ce817480af0144002810301d20a241d1854d0fa50146028809d05464a2408183f5000a015c034c3d307a228b202bc63901d202b42af93dd2a2e1af429183b080a3014404e810d05120fdc2928775217e013a028c06901d20a8c002822300a2097c26784d1063a0dd40ba405180d203a416e805705460014944805080d3040c15180e9000a0274944825f0aee227c1b083b111b6122a02bc4d3099e13a4a65851680a30a6c034804e806711ec1224029871a007e01481d503ae014405b801f0ada46dc071822100ae3504a18839f07560ff401a823d01ee124c15f84590c5a05e200fc0b7003e00ec222802903aa075c34a8032803f00a40eb801f09ca1a7c0fd401f816e014400f81d702120152090cb0d24ed042634f8ac701a73f3c60840b783aa00a404481d70292075c0ea8029003e0634045810f011202dc1b68391120a1dd205bc149156d020e065817080a300a40ea86a30d3615ac2c48b0d2369007e0848051003e00ce01d802900ba11c49538090803f014408480b7005200cc00f805d21922fd42b5825305a6127a019c0512369007e0288109016e00a40ea805d0bfa11642b5859b003e0214257835102420124142862f049600cc041401fa2a2008408781c101ae124c00f84ed055e391a00fc05d0122007c8a880210bfa392c6ed8e9f01a636940c78195013208a4390823481af035c15382af1dc1035e76981731da102ee1348ee280a3042405b802903aa075c1b6838b0d2a0174843814100a2035c34c82450042128425791bf0926124478b80bb11b225b4177830707220a3c3ba877b05ea40a437180791b6a260430e835f0c9e3a7c1578e9a81af4a8402a869b161901460eb8029021205040ea856900a214a4586885b0d36015677a8edf055e3bf2028c10903aa00a402e8105012200d478b81d70282421c34a838b09d602dc1b6806b21d249dc250849309221a64351869f0456008402880d702c20fa41c887770ef640bc37f86e30226015456d82b514360a3c705819900f1015615981531c9a3a8477c8ef70c1e01520b0c0830566385c7758fc9176d054e159864e828300ec0a041098116113408780b702a60424a358a4e821300a405b808b089a064c0ea84ab07d2043c2b2836d18ca0e443ba902902124e420a9c1f9078a00a405b808b089a064c087856503aa0db487c8c2f0eea40a49cb84ab0213043c0a984ed1d663b8423e8307021207046d2864702c107e6014808b089a043ca3581f882a7054c01041f983ae11ec23b858d07161a7c5ba84e529b22eda0e0ceeb09da39320c9c10f06da064c0e0838b12fe23a44ba41c1878a0fa41b684030eea40a4195419386da24b41c9892a831b06342b4885b08f602d20c6c47b0b19054e23d86990b1905160e08ae715e207e457f412180fe022c2578351016a4bc448680e713e902de014814503ae155420583a10ffe048405b80b50401051601481d70ffe00d4053905b012211ec88c411b8c5636cc6d78dbb1b7209bc0d040e38ada08841d491b7010a046c07180b5028905262b68221075255244cd858a81a7)) (q (ReplayFast.packedGroup 6 0x2e40028e81015a038407a80771f064abc3508389032a00640558c1f04b902b631580c324be00c405c80051d020db403b8101015a09ac7aa869d1ea20c840dc83d52a3a1072080c0c324be00c405c80051d0203d414a80431f663d3c34e869704d63ec477f836506c2170c32885e906ae0f4c2a895170fa618cc45c40f580ee030c92f8031017200142af862b01ea0db404b95550d3a1a5ca8e8eff1d023d3c1ab801881eb18ac2af8031017200147d986a31ef90366021803106c20e541238366818702b401880b9000a08ec74b8ead04e23482058c005025d02869058789030901de3658031017201b60028ebe80d743040048f1e8083001401d8040808700c40b2400b8016002401a8494807f421c646403180620a6c01f823f00860a5405080c2807f08fc021855f0c5604140f880b1019601dc6dd4031847e01ac018806d01b20a2401f81b5028238341fd8ca523ed0366081803102560a54082806b021e147c06c870e80db00fc018812b02820a54082806b021e06d4105818900da040c2a8938e80db390c0d58e0c806301ac0da803100da15dc428406b821a0a2411f803f036a01ac14a81410c4a0652035c10528c6040c0da83d900d6114c690406d81ea01b4050810500d6226207ac1f300d902860368105020101b608182cb006203d2035c105006201ac0a18017053601b405081ad016d01b60188143020a005c0d68e4300d604140a18017053601b408780310345050e0a1806b0086157c31580771d6d050e14d844d00dd028620d822480d7041493e814305360144035841103a6005c2aa90e900a2160493e815b263e033c84183d903d255249e2805b014101ae0a1829b020a01ac00b855521d207a40f0954900b642ca0a1d07b095601ba05bc06b016e06f40a140f58512518c04640d58ba243f2053c4ef2aad029614f81731ab5028e14f80af1fc1026e0ba8d8880ef00148f1810280cb01944bc89810136261c05c86c90712028c4a08077126251ac4ca82d91326052477a900f1dbd026e05189410ace026c49883c507d220b405c8551130251ac4ca82d9132602945839537185e05540a58274814b26041ba8950813701944bc83c701724c7c14d80a312822f5c4c04065814a0a6c03289870146250405c809b12c2056437489308137261c051894107ee079c05c8297014e24c404d837b12a1019605c86c9071a0354211896d12a2019446a898081ab02e402880a312820fdc18a81e712c2032c61b862b1b923f3414c843f1e8102961e680a3128202e40528987072e03544c940a58146250405c80a5132a302449882d929b2264a052c8bb1301028e4c080f512f2028c14d80a5130e02e42b692791056264a07ac0b9014a058c4c340a3817202944c380a302c625e2051c0b9130202944c39291132a00c4498855107a615b493c80a313250296052810f02de03d44bc40a582de25e44c080a5033505be05c816f05364c7c49883c513020694087886b12a106960b7819b81ee0a6a0b7c16f12624a244c089930a9a13d44ca822f111625820b7c8eb0aa22b041f583c5105a02e47de8b07104e20a42dd814713261994aa6810f0ac6139c0b7860f0bca0e72052c0b9158220ac49888bb132615544ca84bb014a0e7c0fe9262814b15540d28805014a4a043ff4159a63e0562020c041026105ae0b58269055e3e4a0b5cf8502e63e22067d31f019d05260a480b902d6066c0dbc34d10aa065a0b5c149017205ac0cdc4dd0d9210820b5d41f029342bc05c882f247501de05c80311282302403b89808283066c14a413f893a06da094c005026104768599528821337bc6f38df5000237da077c39f2519038e7628d23015e3b0206bc3570041017e2f48148809f1244800401f8b061c92007cabb030e2e62002c04f0ad612bc317800f01ae017c0848005003e050459b8bbd14ba358438c880d001e001402f810920ba2cda06bc00f00be05045e78a6b00be07ec00786d1003e1e3c4134069852203948668ff680bf013c1a880050c56013c97c801f03f604242a9805f089a3bb411880d7158d017e294804f25f215a40fd800500be01840ec83e907a62ff4204400f827e003c002862b1dda01a4002862b003e03bc0c484eb03f6393c1d992611d92071c70c400f803e038c03480ef03f60424002813f0c560c540c4856509d631ac08e8d19187e07240e28e691c0e0cfc1a1833b066608f472b8e7d05b60b2c2e18e5d04b209b40078a7c823b06d40d640e389d607ec03480ef003e062402780e3096204a408e413f81de13ac00f800503b254c40e190290eea208a08ec0050c5639c408e8e74825306d41d98067223e06c2071c01f01de062427582a101c50476321902681c7013c25780e3030a17bca948e6d1ce20aa468b40e383f2013a034c141000a042400f80ef00d204a409f811d145a290c50b80e314b50476084801f023a06242b283f722d904fea9894cb0e3a0e041be8711142645d457640ef827e03bc00f81fb000a013c0a08a2d13fe188c35f92a7158d04fe0fd8109156e03bc0fd801f000a04fc944825a827f0f1c4878a0081df03bc0ef813f04120db41f581fb000a154402f85a2827f04fc0fd800502d504fe00f8381027d05ae0b58a748413007c0fd8005028e053c563867927e9077e0fd8109156d03be0fd8129158e007c28281fb000a) (ReplayFast.packedGroup 6 0xde01b816b2391033e0b982691daa05ac14d80cf04d2071c70840cf84d23b04053c08d0355004e0688013005a029c1348e9a814f023474e402d816205ac046800527624672009c013011a3b82009c0cf054e3bac06880b102d6017404691b5005a1a6c3518013050606a40c0402d81a202c40b7808d0bde46d4016807b02d6001474f919d0c1646c401a8037187a525405340b1811a02c2067c0051f0d02de04680051f22023400280cf054e3e1a051c08d00ed00b601681548137026c0518ff905623f7a04ec18b030e282a024d0b3035d00c60338030808f011c02487bb229e024e00f8094809301240cb926d01264d7c0c240938092065c93687bb00b6022c0718093023a078414d80b718bd024e62c8be3015e318a024c6a30092061403b90b680931a8c3dd805b01160124936805782e2015c14f82b11da5015e77580af1da901260ae811d2a52012402b90b6808f023402340919dee3bbc14f8d2e808f011c07780d7024e015405a869709fe01fa023c7bb01ae54a409380550d46171c02380f30121011e3dd8005024e18548c4862b01de0274a948047053613f403380bb0262024ca8a821881fb0e7c2bd40d78082418a049c7ad01250246313918b0c2d01fe00291b5073204ba03bc0eb020500b634e8148803f113402e801f023203d405c807f01224c5c01c805501ea01fc84380c3021a00a434e834d00363a1c0168e311f7e01dc7e0402d9d0e0d340168c3915d500b6621818c803f046401480f500fe06d40dc8089006a00e401b81dd005a035c7178e33003e0abc71a40d789d6035c76080fd1d89035e763801f89f6007a016c029037200dc0ee8035011200e408c80f500fe13ac0da84fb210e13f400f802d037a035c0d681c28393036435541c3935617ac39587af1dd6132428a41ad863e03f413c90e70e561d9474f81ad0041035e0de8ed51da631b406b8e9a837b385c70a82af1c2100b60168e211c4a0abc711402d9d0a3a2c07e8e88803f03d42f7848d2362182c016801f01b20e946289381060d06e607a807f05ad043607a807f01d6043425d805d17de11ec048411981ea01fc61540d5805a48c2055cfc714b101de26583251711011e0868077008e03d4055818500fe01742269316815711349af4077818601dc34e810d0232035405541ad86ae0e0a055c103089a015203bc077023200a40ee834d00f613f43544077823202ac08c802903ba043427e86a900ee0cb208cc10d0232113485b41ab8d46030a08cc1e30232030a04fc5a1013e04ba0d2c005060d05ae077807e805b172401686a6819f05ac7cc4007819e001a00fc01f000d015602a8006834707fc003405780ae001a028c051000d00ce019800682430484003415182a2001a0cdc835000d066610d8006832b09dc003417782ee001a0c0c181000d064e122800682eb21b400340b5816a001a0b7d2f9000d05b6443800681b7036c003416585b2001a0b1c217000d056e0b6800682b3223400341558fda001a0a9c35b000d052e2a08006829321740034143aaa6001a0a0d07b000d04f69a1800682734c7c0034135a4e6001a095d04d000d049e1a88006821b450c0034103a1d2001a080c62f000d03d62b4800681df15ac00340eb8aa6001a074c56d000d0386255800681b31b2400340c38b1a001a060c589000d02e62c380068117160c00340858aaa001a03fc007017212bc95680b504a646d48a1808b046617bc0428f1f00fe16bc4d9869d121a13fc073818303a254940698631204e2b1a05cc00701160014046862f0b0e067c02a40ad854a3fda04ec24f000d025e00385350a5a162434f83bb0a7e14ec00f847309bd0236257800680ef171c2e786a88087207c021945f1a35010e0e281bf1c1100c685990b880370aac0324019aa92001e01880b90032001c03b83d700360fe402181e90182025c72c4043852a010c1448077003652cc00c401b811a006401880b9015a0a543af80c3003604d4415809c8187001c14040ad815a001c00c82970062030c21580dc818702b400d851f051a1c3a056c0430511025e0c980ea800f01dc1c48097006202e40028019027203d412b87bb04c603841d49437231603bc056801b000e0a1c06181870a26018c9d340c3806202e40028e42800f025c00d80310172001400c813901ea095c3dd826301c20f8c0778007052a03a406c80c3089a0acc72640f5806202e400c80c1052a03bc04b801b000e03d40748e451c82393413980d881eb00c405c8005280e04e2077c389006202e400280ef003606d402180f5024e2d440cb40f5803606d40219149035a11348a940ef806202e400c80c1052a00140c180970f9e0e24070894f0e3a36d2070c01b008600c405c80050a6e0d8490784888187159c04b8019003600c405c8005129e204c38e8c8125b60bc2056c019006202cc05c4097833201da00dc29b006202e400d8019806218ac2af80b9000a3ada003d087018601ec03b809700321a8c0034019803201dc06180310172001409e80ef015711f49af409780ee00c405c800502720e2410380968033030c92f80310172001403b80f5015a038474081010d461a747bc8f7f0206054c00c87d103a2389c19284cb0156104a081c0c324be030c01880b9000a040c72f87d101d20f3a081c04300b2426c1a680ab03290406061925f0062))) (q (q (ReplayFast.packedGroup 6 0x35ec0df8063813a0a6a02ec0631ce6038473b805d1cf6018c7398c45188e0abc14f8e6f02a2346a02ec0631ce6019c24080cf00b9019e0318e7301c2346c6228c471cee02bc73790cd00d603ac95d40638942030a02ec08d012a39dc68d80af053e39bc73d925700860a6a01ac00d006a0652024c0670091014e065803f847a0072019c0eb040900b68549170803f007c00e8d20803f007400f8491053e17fc7ce80471f45007e0528d5d05223e4200ec01f00260074044801a803b00a4067801d017600a4009801d08ee4832010d23b036d007e00e802d019e007c01480e1004100b600f847f1d61007e01480cf003a007c01680210076111c2cd914e805b00b400e806c805b1244249801f019e453c2ee85fd22a2004c087800703aa1eec0198f9d055e00b2019cf891f4e37b47d58f4d1ef63e941ab822900a60b3c13087330b7a183c33f8896805b3e247c68f8f0c82011c7c540219f223e147c98f770aae38a200ec1d1000d004e0658005011a05ac00085a1016e04bc061809f00263fd4031801d02de0e2c34c802102be06740c94021811a05ac0098185016e0e2c9058005210e1e8c06580b70716028c0b7836d02890046008800703c2076c010802d04ca00cc8b985fd191900ce003809d007d008600381e10716076c07080a1210e048a008c00703c200440cd844d0d32043c57a86870041004600381e103b603bc065802d17ca42bc369926d088e05a408080970346005400881a1018e0b0c03c85fd09261244025402d800e07841c581db00ae1a8c350809d218201440a186f4800f0174044816b23f200cc33e802902d6032c068802d010a04e40038203060e421c3fd402d805207740a3802d0196035c52c883b140d035e91483d30e1e1c44812877728e2461455b40d18cfa05ac01680cb01a2005c57e8a81043a286a068c44d00b900ce01481dd0d52490484389ab004205ac02e8033021e00a457a87e101a213b472240d186b20d5c720405d82d601740148432805b30348d980e904420e7c0168085000e4f0a016c0e9213e4e94065823d005207748d982d3044203dc2da80fd01f646d408d83b50059033e00f91b48197050407080cf01a2032c01491510391034609580cb01a2035c070819b030a106c22881e303c204ec02285950365035e068838d039243540f040d181a211e40a040d18bde032ca94850e8197032c067c19901b20e3406a40cb803e0e340f084fd039103160758019185102ee7598e0d1d5a3ad42ab8eae816f00140bf80008163023403240ad81d60062009c013011a00140d5817e814f0234002916b08fa004a03bc07710c501b600081e300764832016c2b512a1003e036800f0da23ef4016406d831623040c48a0107d6209c563406982de043a025c3070e4e08f200acd2d002a02bc7764015805e00546798cdb0b9616e200ac06d005e31ac034848d1dae01fc00a845502ee012c866807b023a022c352401598d601fc8578493092217f4431806b002a01d4056404b98d601fc8578493091a05dc91e86d3219a3fdc6e28e3d1e7a38048048e7902660714113804b064a215a04ec1e10d361a8c090406980d201b40728fd680d301b40178c6b013a029c0bb90cd1fe20a94034409d80da00bc04e80a780d6029a056cf3d1c02401c7b690091c7a05f48228bda813b14ac036802f18d60274053c0ad1fe102768669257040901b60178c6b1af2362c60085cb0886111c07580092182446c2468102805f31ac0368d791802361c0b98d81005e363c03fd32701de1234863402f9b0e05cc6c08001180217fc635802f1dfe123c86a8d19215e350c246807b0bfa218c00a84db021e343c15080c880f7123486a817700e71b4c0ae402f8ca2361c0b98d81180217fc63590af1a8601cc26180eb1b7e00540178d0f00eb03bc24684da80e742bc6a18d870da6343c26582b3005d01b676b806d05220a7c6358ce91fd601cc24681770da632b2039cce918d603bc246886309b632b2036c291053e17fc0008feb00da17f46538f69092612446fc829b215e3fec00b8f3924561ccc39b90ab004a1bb43db8075052e032c6e0406d853e0a447f58ce918d603d48578f3904f601b407584bb034d01b68578f39247a370424986d31bf24c9c71c807500e63ff202ac001012900de000810e805b269c04e8a54800303bc000808d000a04040cf401380262fc4000401380020234094812701d648f2000c08d000a00dc06180b5000204bc094807f01ea1a5c35184ff0dd6065a000c001022a023401680c3008e00dc0028105024e01ec04280f301e213bc1618b1711522a3406e8a2c800305ac04680c3005a00dc0098005025a01fc03d80350d3a13ac6f1919d0d2e1a8c6fd8de91bfa00046f8402d806e17bc04680c3014e0a6c150823100da00dc009869d0d2e1a8c05890cb1d0e015401681088163023406180a7053601b4058812901760312053c037011a00140b580b10d4609f2036c269054a033c6924055811a030c08a8047006e001403d80a3058620dc59f403780aa049a009c013006e02da009c0a7006e004c00285ef219646d4275806d0d3a1a5c3518fa11f3e3a040008f78814f0344058403781a20234002812f019e00dc06b816b0536038c0e3808d014e3b0a071c08d1c25035e06780d7011a3b4206bc08d019e0abc77140cf819e) (ReplayFast.packedGroup 6 0x400c800f0036008c0a38197053644b400689108047005431c83f5004629641e390e1108209243ba851d0bfe409405586c10cca19f4354402387ea18e42a883d3005248a2006c0ef00020a6c02d80b9032e44b402c808f001a008a014c70f0e2a1c6481286e3101a1b0432686bb0cfa17fc33286a8801703bc0008005005202e4015800b120d00ae0778005003202e4014829b00de016c0f4800f0362348c0188c5e8047124c011400b801600d2014c0cb02b5005600a8199001d005607780d9026a066406c80d50002032c04a80d9002a015a003c00703c10026000806514b200a40c192b308aa286c50386dd0a4a11343bb877b14d2006c038800f0012024c159902f0dfe19bc8e78113008e065c6958061148e02a455882430c1500a6814908f0049009e000806500de072c0e78147046200cc534402594b20faca2b8a06804300040c18a5907d60f1c9598a3b2ac21dd4812943f021e008433e86390d81008695980f7089a0a6c5288231001e46ac733401f8002007c5db8021021e327c0b28a5880430004010800f00ca005c14d806f03124cac150871f0e1a073404a8147032d008600f80ad176d007e00f844d0041007e00f8a59002e0a6c03484f5172900860008017053608c4032806f003e296406d8b951a52061cac48e4a803f00042618017053601940f8814f003e038403782311a5200b470a401f800203bc00b83f7053602d48ba857d0e1e4a740874017800201940ad8a59002e2adc00f816506c6043a00fc00100ca005c55b815b14b22edca6c8b7d071600041fb856707a6154400881831b6a45b438e8147205e008435d866501a5005e000806502b629642a883d3172a0fc400f8813205e1aec33286bd0c3e188440b86e301d207944778017211e2d7431c8025020203142508b7d0c9a19a4015828b000217fc07580f70032043c00781250ac61aa43a7876f147212d427187f709bd0096000806502b629642a883d3003e204c81786bb0cca1af405e88fb07b60e2ca0784492305005e000806502b629642a883d3003e204c81786bb0cca1af405e813d018623ec250838b002e503c31c816316b9007e000830d0425005e4098817205e1b8c35d88fb0c9a19941c585ff0d59005600790cd264e1ab2007c015002e01540078056802b003c0098015002e0004087842f01de124414d8863054203ac00f402383d601248d9401f80aa03040488eeb008e190401740178002004c0148017001e007c61884590b3645e402b401f802a004c014838b001e015c0008491091a03bc06584930bfa218c00f802501d61c9200fc00110c6482c24880cb092617f426a84d7003e05840d2804b00f214f43dd811e803f032c11e8023003e3122011c001019608f43d18e81003e252c71583251f5100560078013002a01dc0c2401580520152001c0030221004e00980150d32036400780010116016c04984550926124402b8023235e0474012c3ad00963142011d19b00e5005600080930002006c0078ee31dc20a7c6934013801e03d40098015026a4c9a00acc870011004e000809300ad003e00780290d461a8400481d3029643340dd400f800a0154351818f053500160328001811a03bc08080150002010485a4001804a02340028001025a127407f400181de023400a862b016600040128185010211343dd8175016a040400284b90046004c08a82ad02da448c007817b0c7a0ea49ec400f802a03bc0468025030a04540b6918d0f7618c431582bd057602a40008087089a02cc30e817502a6004c14d8101000a12e401187b504ce0d24013836d15fa059c0079026804b03bc04680150c5602cc9358001003214bc29681750186040400284b900261a7435186070c3211f409881ef05760af405f951d23e1005600080190a5e14b404680ef02ea02d406181530026040400284b90046009400a812f02620ba497280e701e61a5c34e86a303de51b43da8663019a0ffc4f04015800211f400a4027800a43d2012c00108ee023402080ef0202112c2e58005027e04ba011c159211e029c30a8015811a00140bc4009800200240038094801300240e08015004600947f982a51b19009614f81731b05008e0e0801503ae362200ac06b02aa4332004c05d0012026c01380151ff2008c678805b00fe1a92011cd8919e2000402d84930bf201ec6ff829b215e17f422c84911e763dac80080250bc60b3c0114015804e002402e80150086026c02d807b006e01fc85785fd00ea0edc022829f1a8e364c0648d10808b402c79f80c91c7d010e607829f19e900de03d8862802b009c004809b0002017402184ed021e03d48ad923b216e48f400a9327008613b404d86d3006d010e6ca829f201900de01b829f1b26351c688840f00f900de8058f3f1b8e38fc14e807c804f002404d800100b601740219047008a009c15081bf021e303c03d86a4804f026c7fc853d002a1904027400985aa009c00480632185009e000805d006e36242498dff1e3e3f7c013805f0bfa43047b5849120020b3c2f3802300ce0a6a011c229009a01440878c311b86041c04c80df00461bf40c891dc80bf01742f7891509d6017c4d9900480bf400c2f7865126923dac02f810b0869019e03780b0806f3c7c16a8067015e018c02e803709da04dc6ca406780020174033810f09da04dc7f3406780ba)) (q (ReplayFast.packedGroup 4 0x160028545078a1c440fb814729e602a480b80eb010a06d4a32871b03ea03b4585803d040208dc44140098002001c847800301d614bc0428a69078e28eca3a802110821de42b1870d021e294407b829b089a0ddc013400780060214004829b0016001c077800107d614a404290bf140e1dd494e8189021d002e14d80eb078a51c43bb871128ca2b1c1078ba28013000400180850022060c00380010022060c0758545078a51c43ba877720521c443ce902f1b6a48a48258ac7045a051c0ab84cd098a19940698aa324760e2c1624007804a0f1c8159470800700640078015001600340018a5914760f1ca38908f0eea281c8148009022e36d414d8183000d000e000800b002a003400e801716ba0a6c2a883d3211e2adc1fb801f16fa0534a6c954b06d607b45db810f0cca19f4001401d81de000400580190182011c00783c70052423ca3887750eee40a40158007030600746da8082803b003c00387112452051c0cb8059003a40bc8258665005a275c01c803b18ba13940698b88805b003c9f7800107b60a3c00380f9058e0904108920c80570014000800f002a0a6c0378095007a348a014c0010032003ca3a87770e2248a40a38197012a006400794750eee1c44914814700a6065a006c0010596006400d800f002a008c0a38197007e) (q (ReplayFast.packedGroup 1 0x7c8128ab7211e0c345ae810f089a004c00d8022800b000400183eb000e423c00483c528e21dd43bb877b204a1cec002829b01ee043c8ae943f16a9) (ReplayFast.packedGroup 0 0xa8001000a000c0758085002e2edc52c829b29b245d40a78b7d0e1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31116 : (runProg 6 (evenMask 217) (s31116,get4 s31116 0) p31116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h38 h56 h62 h63 h64 h80 h84 h91 h99 h102 h103 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s31116 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R (R Z7829 u64 64) u108 108),(R u1 Z3 1)⟩,⟨(R Z718 u80 80),(R Z5061 u91 91),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1606,Z6012,Z1606,Z1606⟩,⟨(R u56 Z2634 56),Z7158,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z174,(R (R Z4219 u38 38) u102 102),Z174,Z174⟩,⟨(R Z1011 u24 24),(R (R (R Z5199 u38 38) u84 84) u102 102),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1863,Z6350,Z1863,Z1863⟩,⟨(R u63 Z3012 63),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u103 Z346 103),Z4565,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5368 u84 84),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2243,(R (R Z6716 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3397,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3397,Z3397⟩⟩,⟨⟨Z511,(R (R (R Z4840 u38 38) u91 91) u102 102),Z511,Z511⟩,⟨Z1430,Z5603,Z1430,Z1430⟩,⟨Z2469,Z6858,Z2469,Z2469⟩,⟨Z3620,(R Z7641 u24 24),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3982,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z773 u80 80),(R Z5083 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z6174 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u62 (R u56 Z2745 56) 62),Z7205,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u65 Z226 65),Z4317,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1117 u24 24),Z5237,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2030,Z6408,Z2030,Z2030⟩,⟨(R u124 Z3093 124),(R (R Z7417 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z392,Z4746,Z392,Z392⟩,⟨Z1322,Z5436,Z1322,Z1322⟩,⟨(R u45 Z2305 45),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3464,(R (R Z7505 u24 24) u108 108),Z3464,Z3464⟩⟩,⟨⟨Z545,(R Z4909 u91 91),Z545,Z545⟩,⟨(R u93 Z1485 93),(R Z5667 u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2510 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3713,(R (R Z7671 u24 24) u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4074 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,Z5110,Z926,Z926⟩,⟨Z1758,Z6284,Z1758,Z1758⟩,⟨(R u56 Z2841 56),(R (R Z7294 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z287,(R (R Z4386 u38 38) u102 102),Z287,Z287⟩,⟨Z1143,Z5270,Z1143,Z1143⟩,⟨(R Z2133 u97 97),(R Z6476 u24 24),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7434 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4775 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1348,(R (R Z5475 u38 38) u102 102),Z1348,Z1348⟩,⟨(R u109 Z2326 109),Z6800,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3524,(R Z7560 u64 64),Z3524,Z3524⟩⟩,⟨⟨Z575,Z4955,Z575,Z575⟩,⟨(R u29 Z1501 29),Z5738,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2530 49),(R Z7017 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3761,Z7709,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4146,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z962,(R (R Z5148 u38 38) u102 102),Z962,Z962⟩,⟨Z1831,(R (R (R Z6321 u16 16) u80 80) u108 108),Z1831,Z1831⟩,⟨(R u113 Z2939 113),(R Z7341 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z326 u39 39),(R (R (R Z4479 u38 38) u91 91) u102 102),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1179,(R Z5333 u84 84),Z1179,Z1179⟩,⟨(R Z2184 u108 108),(R Z6604 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3333,(R (R (R Z7461 u16 16) u80 80) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z491,(R (R Z4804 u38 38) u102 102),Z491,Z491⟩,⟨Z1381,Z5536,Z1381,Z1381⟩,⟨(R u45 Z2386 45),(R Z6824 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3581,(R Z7587 u64 64),Z3581,Z3581⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4995 u91 91),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1552 u126 126),Z5968,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2577 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3826,(R Z7758 u64 64),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,Z7834,(R u65 Z19 65)⟩,⟨Z722,Z5066,Z722,Z722⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6020,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u124 Z2668 124),(R Z7187 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z182,(R Z4254 u84 84),Z182,Z182⟩,⟨(R u29 Z1044 29),Z5209,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6360,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z3023 u60 60),(R (R (R Z7404 u16 16) u80 80) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z357,(R (R Z4597 u38 38) u102 102),Z357,Z357⟩,⟨Z1254,(R Z5377 u84 84),Z1254,Z1254⟩,⟨Z2249,(R (R Z6733 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3427,(R (R Z7486 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z519,Z4852,Z519,Z519⟩,⟨(R u124 Z1452 124),(R (R Z5618 u38 38) u102 102),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6868 u64 64) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3639,(R Z7646 u24 24),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4002 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5091,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6188 u24 24),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7230 u24 24),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z247,(R (R Z4333 u38 38) u102 102),Z247,Z247⟩,⟨Z1122,Z5242,Z1122,Z1122⟩,⟨(R u56 Z2050 56),Z6432,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7421 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4755,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1329,(R Z5444 u91 91),Z1329,Z1329⟩,⟨(R u109 Z2314 109),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3489,(R (R Z7511 u24 24) u64 64),Z3489,Z3489⟩⟩,⟨⟨(R Z559 u91 91),Z4916,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1489 93),(R Z5687 u91 91),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3719,(R Z7675 u24 24),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4085 u38 38) u102 102),Z87,Z87⟩,⟨(R Z932 u84 84),Z5120,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1762 u97 97),(R (R Z6294 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7299 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4422 u91 91),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1147,(R (R Z5279 u38 38) u102 102),Z1147,Z1147⟩,⟨Z2151,Z6504,Z2151,Z2151⟩,⟨(R u124 Z3309 124),(R (R Z7439 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z465,(R Z4785 u84 84),Z465,Z465⟩,⟨Z1355,Z5494,Z1355,Z1355⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6806 u24 24),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3536,(R Z7570 u24 24),Z3536,Z3536⟩⟩,⟨⟨Z585,(R Z4967 u91 91),Z585,Z585⟩,⟨(R u29 Z1505 29),Z5768,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2550 113),(R Z7030 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3765,(R (R Z7717 u64 64) u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4163,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z988 u91 91),(R (R Z5158 u38 38) u102 102),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1835,(R (R Z6328 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u62 Z2953 62),Z7348,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z331,(R Z4494 u91 91),Z331,Z331⟩,⟨Z1193,(R Z5342 u84 84),Z1193,Z1193⟩,⟨(R Z2188 u108 108),(R Z6636 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3351,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z498,Z4815,Z498,Z498⟩,⟨Z1385,(R (R Z5552 u38 38) u102 102),Z1385,Z1385⟩,⟨(R u109 Z2409 109),(R Z6832 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3589,(R Z7613 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5005,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1556 29),Z5976,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2590 49),(R Z7100 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3842,(R Z7797 u108 108),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R Z7850 u64 64),(R u65 Z24 65)⟩,⟨(R Z745 u16 16),(R Z5074 u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1639,(R Z6028 u64 64),Z1639,Z1639⟩,⟨(R u49 Z2688 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4266 u84 84) u91 91),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1076 93),Z5217,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6378,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u124 Z3079 124),(R (R Z7408 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4602 u38 38) u102 102),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),(R Z5398 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2257,(R Z6763 u64 64),Z2257,Z2257⟩,⟨Z3452,Z7490,Z3452,Z3452⟩⟩,⟨⟨Z528,Z4863,Z528,Z528⟩,⟨(R u29 Z1468 29),Z5633,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2492 49),(R Z6877 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3661,(R (R Z7660 u24 24) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4015 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5096,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1726,Z6224,Z1726,Z1726⟩,⟨Z2787,Z7240,Z2787,Z2787⟩⟩,⟨⟨Z261,Z4342,Z261,Z261⟩,⟨Z1133,(R Z5252 u91 91),Z1133,Z1133⟩,⟨Z2074,Z6444,Z2074,Z2074⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4759 u38 38) u102 102),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1335,Z5454,Z1335,Z1335⟩,⟨(R u109 Z2318 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3498,Z7517,Z3498,Z3498⟩⟩,⟨⟨(R Z563 u91 91),Z4932,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1493 93),Z5710,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2522,(R Z6958 u64 64),Z2522,Z2522⟩,⟨Z3730,(R Z7679 u24 24),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4095,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z941,(R (R (R Z5129 u38 38) u91 91) u102 102),Z941,Z941⟩,⟨(R u103 (R u99 Z1798 99) 103),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u49 Z2895 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z300,(R (R Z4434 u38 38) u102 102),Z300,Z300⟩,⟨(R Z1169 u24 24),Z5298,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2158,Z6520,Z2158,Z2158⟩,⟨Z3319,(R (R Z7445 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z475,(R (R (R Z4790 u38 38) u84 84) u102 102),Z475,Z475⟩,⟨Z1359,(R Z5521 u91 91),Z1359,Z1359⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6812,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3563,(R Z7575 u24 24),Z3563,Z3563⟩⟩,⟨⟨Z593,Z4974,Z593,Z593⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5797 u38 38) u102 102),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2554 113),Z7062,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3773,(R Z7731 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z160,Z4194,Z160,Z160⟩,⟨Z997,Z5173,Z997,Z997⟩,⟨(R Z1840 u35 35),(R (R Z6336 u16 16) u80 80),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u124 Z2975 124),(R Z7370 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4518 u38 38) u102 102),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1198,(R (R Z5352 u84 84) u91 91),Z1198,Z1198⟩,⟨(R Z2210 u35 35),(R (R Z6650 u64 64) u108 108),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3372,(R (R (R Z7471 u16 16) u80 80) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z502,Z4821,Z502,Z502⟩,⟨Z1415,Z5567,Z1415,Z1415⟩,⟨(R u109 Z2421 109),(R Z6838 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3596,(R Z7626 u64 64),Z3596,Z3596⟩⟩,⟨⟨Z671,(R (R Z5022 u38 38) u102 102),Z671,Z671⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5986,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2605 113),(R Z7121 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3852,Z7803,Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z750,(R Z5078 u84 84),Z750,Z750⟩,⟨Z1647,(R Z6076 u108 108),Z1647,Z1647⟩,⟨(R u113 Z2714 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4286 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1101,Z5228,Z1101,Z1101⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6392,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u124 Z3085 124),(R (R Z7412 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z385,Z4738,Z385,Z385⟩,⟨Z1311,Z5424,Z1311,Z1311⟩,⟨(R Z2267 u60 60),Z6774,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3458,Z7496,Z3458,Z3458⟩⟩,⟨⟨Z536,Z4884,Z536,Z536⟩,⟨(R u29 Z1474 29),(R Z5657 u91 91),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2505 49),(R Z6889 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3699,(R (R Z7667 u24 24) u108 108),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4058 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z894,Z5105,Z894,Z894⟩,⟨Z1736,(R Z6248 u24 24),Z1736,Z1736⟩,⟨(R u63 (R u56 Z2796 56) 63),(R Z7273 u108 108),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z276,Z4370,Z276,Z276⟩,⟨Z1137,Z5261,Z1137,Z1137⟩,⟨Z2107,(R Z6456 u24 24),Z2107,Z2107⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R (R Z7430 u16 16) u24 24) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z421 1),Z4771,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1344,Z5459,Z1344,Z1344⟩,⟨(R u109 Z2322 109),(R Z6794 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3506,(R Z7547 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z568,(R Z4947 u84 84),Z568,Z568⟩,⟨(R u93 Z1497 93),(R (R Z5719 u38 38) u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2526 49),(R Z6976 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3741,(R (R Z7686 u24 24) u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4126 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z957,(R (R Z5139 u38 38) u102 102),Z957,Z957⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z6310 u16 16) u80 80),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2927 113),(R Z7319 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z314,Z4450,Z314,Z314⟩,⟨(R Z1173 u24 24),(R Z5322 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2179,(R Z6544 u108 108),Z2179,Z2179⟩,⟨Z3325,(R (R Z7449 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z483,Z4800,Z483,Z483⟩,⟨Z1370,(R Z5526 u91 91),Z1370,Z1370⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6818 u24 24),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3570,(R Z7581 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R Z612 u80 80),Z4986,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1529 93),Z5956,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2558 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3797,(R Z7747 u64 64),Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z165,(R Z4207 u91 91),Z165,Z165⟩,⟨Z1004,(R Z5195 u84 84),Z1004,Z1004⟩,⟨(R u99 Z1850 99),(R (R Z6342 u16 16) u80 80),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u124 Z2988 124),Z7383,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4553 u38 38) u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1230,(R (R Z5358 u84 84) u91 91),Z1230,Z1230⟩,⟨(R u99 Z2229 99),(R Z6688 u64 64),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3384,(R (R Z7476 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z507,(R (R Z4829 u38 38) u102 102),Z507,Z507⟩,⟨Z1421,(R (R (R Z5589 u38 38) u91 91) u102 102),Z1421,Z1421⟩,⟨(R (R Z2458 u16 16) u64 64),Z6843,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3616,(R (R Z7636 u24 24) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R Z695 u16 16),Z5042,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1581 93),Z6000,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z7153 u108 108),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3857,(R (R Z7822 u64 64) u108 108),Z3857,Z3857⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R (R Z7831 u64 64) u108 108),(R u1 Z5 1)⟩,⟨(R Z719 u80 80),Z5062,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6014,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u56 Z2647 56),(R Z7169 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z176,Z4227,Z176,Z176⟩,⟨(R Z1014 u24 24),(R Z5201 u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1870 u108 108),Z6352,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u63 Z3016 63),(R (R Z7400 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z347,(R (R Z4593 u38 38) u102 102),Z347,Z347⟩,⟨(R Z1251 u120 120),(R (R (R Z5373 u38 38) u84 84) u102 102),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2244,(R Z6719 u24 24),Z2244,Z2244⟩,⟨Z3399,(R (R Z7483 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨Z512,(R Z4842 u91 91),Z512,Z512⟩,⟨(R Z1437 u60 60),(R (R Z5608 u38 38) u102 102),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2475,(R Z6862 u64 64),Z2475,Z2475⟩,⟨Z3632,(R (R Z7642 u24 24) u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3986 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z774 u80 80),Z5088,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1656 u80 80),(R (R Z6176 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7208 u108 108),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u65 Z227 65),Z4318,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1118 u24 24),(R (R Z5238 u38 38) u102 102),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u56 Z2047 56),Z6412,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3096 124),(R (R Z7418 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z395,Z4751,Z395,Z395⟩,⟨Z1323,Z5437,Z1323,Z1323⟩,⟨(R u45 Z2308 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3465,(R Z7506 u24 24),Z3465,Z3465⟩⟩,⟨⟨Z547,Z4910,Z547,Z547⟩,⟨(R u93 Z1486 93),(R (R (R Z5673 u38 38) u91 91) u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2511 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3715,(R (R (R Z7672 u24 24) u64 64) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4075 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z927,Z5116,Z927,Z927⟩,⟨(R (R Z1759 u97 97) u102 102),Z6288,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u56 Z2843 56),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z290,(R (R Z4387 u38 38) u102 102),Z290,Z290⟩,⟨Z1144,Z5271,Z1144,Z1144⟩,⟨Z2136,(R Z6484 u24 24),Z2136,Z2136⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7436 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4777,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,(R (R Z5476 u38 38) u102 102),Z1349,Z1349⟩,⟨(R u109 Z2328 109),Z6801,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3527,(R Z7563 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z579,(R (R Z4957 u38 38) u102 102),Z579,Z579⟩,⟨(R u29 Z1502 29),(R (R Z5754 u38 38) u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2531 49),(R (R Z7021 u64 64) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3762,(R Z7711 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4154 u38 38) u102 102),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R (R Z984 u84 84) u91 91),Z5150,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1832,(R (R (R Z6322 u16 16) u80 80) u108 108),Z1832,Z1832⟩,⟨Z2942,(R (R Z7342 u24 24) u64 64),Z2942,Z2942⟩⟩,⟨⟨Z328,(R Z4486 u91 91),Z328,Z328⟩,⟨Z1180,(R Z5335 u84 84),Z1180,Z1180⟩,⟨(R Z2185 u108 108),Z6612,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3335,(R (R Z7462 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z492,Z4806,Z492,Z492⟩,⟨Z1382,Z5537,Z1382,Z1382⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6828 u24 24) u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3582,(R Z7596 u64 64),Z3582,Z3582⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4996 u91 91),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1553,(R (R Z5970 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u49 Z2579 49),(R Z7088 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3827,(R Z7762 u64 64),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R Z7841 u64 64),(R u65 Z20 65)⟩,⟨Z724,Z5067,Z724,Z724⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6022,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7189 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z185,(R Z4258 u84 84),Z185,Z185⟩,⟨(R u29 Z1056 29),Z5211,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6362,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z3028 124),(R (R Z7405 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z360,(R (R Z4598 u38 38) u102 102),Z360,Z360⟩,⟨(R u29 Z1255 29),(R (R (R Z5383 u38 38) u84 84) u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2251,(R Z6736 u24 24),Z2251,Z2251⟩,⟨Z3430,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3430,Z3430⟩⟩,⟨⟨Z522,Z4854,Z522,Z522⟩,⟨(R u124 Z1455 124),(R (R Z5619 u38 38) u102 102),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2485 u80 80),Z6869,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3641,(R Z7647 u24 24),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4006,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5092,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6190,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z7232 u24 24),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z249,(R (R Z4334 u38 38) u102 102),Z249,Z249⟩,⟨Z1124,(R Z5247 u91 91),Z1124,Z1124⟩,⟨(R u103 Z2061 103),Z6434,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z402,(R Z4756 u91 91),Z402,Z402⟩,⟨Z1330,(R (R (R Z5445 u38 38) u91 91) u102 102),Z1330,Z1330⟩,⟨(R u109 Z2315 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3493,Z7512,Z3493,Z3493⟩⟩,⟨⟨Z560,(R Z4921 u84 84),Z560,Z560⟩,⟨(R u93 Z1490 93),(R Z5688 u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2517 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3722,(R Z7676 u24 24),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4086 u38 38) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z933 u84 84),Z5121,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z6296 u16 16) u80 80),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R (R Z7300 u16 16) u80 80) u108 108),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z297 u102 102),Z4426,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1148,(R (R Z5280 u38 38) u102 102),Z1148,Z1148⟩,⟨Z2152,(R Z6508 u108 108),Z2152,Z2152⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R Z7440 u16 16) u80 80),(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨Z466,(R Z4786 u84 84),Z466,Z466⟩,⟨Z1356,(R Z5509 u91 91),Z1356,Z1356⟩,⟨(R u45 Z2333 45),Z6807,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3538,(R (R Z7571 u24 24) u108 108),Z3538,Z3538⟩⟩,⟨⟨(R Z586 u16 16),Z4969,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1506 29),Z5769,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2551 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3767,Z7718,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z141,Z4166,Z141,Z141⟩,⟨Z991,(R (R Z5159 u38 38) u102 102),Z991,Z991⟩,⟨Z1836,(R (R Z6330 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u62 Z2964 62),(R Z7352 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z332,(R Z4495 u91 91),Z332,Z332⟩,⟨Z1195,(R (R (R Z5343 u38 38) u84 84) u102 102),Z1195,Z1195⟩,⟨Z2189,(R Z6640 u108 108),Z2189,Z2189⟩,⟨Z3352,(R (R (R Z7468 u16 16) u80 80) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z499,Z4816,Z499,Z499⟩,⟨Z1386,(R (R Z5553 u38 38) u102 102),Z1386,Z1386⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6833,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3591,(R (R Z7617 u64 64) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5006,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5978,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2602 113),(R Z7110 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3847,(R Z7798 u108 108),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z746 u16 16),(R Z5075 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1641,(R (R Z6042 u16 16) u80 80),Z1641,Z1641⟩,⟨(R u49 Z2694 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4270 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1077 93),(R Z5223 u91 91),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6384,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u124 Z3080 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4603 u38 38) u102 102),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1304 u91 91),(R Z5403 u84 84),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2260,(R (R Z6764 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3454,Z7491,Z3454,Z3454⟩⟩,⟨⟨Z529,(R (R Z4869 u38 38) u102 102),Z529,Z529⟩,⟨(R u29 Z1469 29),Z5638,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2493 49),(R Z6882 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3665,(R Z7661 u24 24),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5097,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1733 u38 38),(R (R Z6234 u16 16) u80 80),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u63 (R u56 Z2789 56) 63),(R Z7241 u108 108),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z264,Z4349,Z264,Z264⟩,⟨Z1134,(R Z5253 u91 91),Z1134,Z1134⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z6448 u64 64),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u62 Z3175 62),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4761,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1336,(R (R Z5455 u38 38) u102 102),Z1336,Z1336⟩,⟨(R u109 Z2319 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3500,Z7519,Z3500,Z3500⟩⟩,⟨⟨(R Z564 u91 91),(R Z4938 u84 84),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1494 93),Z5711,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2523 49),(R Z6959 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3733,(R (R Z7681 u24 24) u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4099,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z943,(R Z5131 u91 91),Z943,Z943⟩,⟨(R u99 Z1800 99),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u49 Z2907 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z302,(R (R Z4435 u38 38) u102 102),Z302,Z302⟩,⟨(R Z1170 u24 24),(R Z5314 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2159,Z6524,Z2159,Z2159⟩,⟨Z3320,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z476,(R Z4792 u84 84),Z476,Z476⟩,⟨Z1364,(R Z5522 u91 91),Z1364,Z1364⟩,⟨(R u109 Z2356 109),Z6813,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3566,(R Z7576 u24 24),Z3566,Z3566⟩⟩,⟨⟨Z594,Z4980,Z594,Z594⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5802 u38 38) u102 102),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2555 113),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3774,(R Z7741 u108 108),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z161,Z4198,Z161,Z161⟩,⟨Z998,Z5178,Z998,Z998⟩,⟨(R u99 Z1845 99),(R (R Z6338 u16 16) u80 80),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u124 Z2976 124),(R Z7376 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4519 u38 38) u102 102),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1199,(R (R Z5353 u84 84) u91 91),Z1199,Z1199⟩,⟨(R Z2211 u35 35),Z6656,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3373,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z503,(R Z4826 u91 91),Z503,Z503⟩,⟨Z1416,Z5572,Z1416,Z1416⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6840,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3613,(R Z7629 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z5023 u38 38) u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1567 29),Z5988,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2612 113),(R Z7127 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3854,(R Z7807 u64 64),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z767,(R (R (R Z5079 u38 38) u84 84) u102 102),Z767,Z767⟩,⟨Z1650,(R (R Z6110 u16 16) u80 80),Z1650,Z1650⟩,⟨(R u113 Z2720 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4293 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1105,Z5229,Z1105,Z1105⟩,⟨(R u103 (R u99 Z2021 99) 103),(R Z6400 u64 64),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u124 Z3087 124),(R (R Z7413 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z386,(R Z4739 u91 91),Z386,Z386⟩,⟨Z1316,Z5426,Z1316,Z1316⟩,⟨(R Z2268 u60 60),(R Z6778 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3460,Z7498,Z3460,Z3460⟩⟩,⟨⟨Z539,Z4889,Z539,Z539⟩,⟨(R u29 Z1477 29),(R Z5658 u91 91),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3707,(R (R Z7668 u24 24) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4062,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z906,(R (R Z5106 u38 38) u102 102),Z906,Z906⟩,⟨(R Z1737 u38 38),Z6250,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z2802 63),(R (R Z7277 u64 64) u108 108),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z281,(R Z4374 u91 91),Z281,Z281⟩,⟨Z1140,Z5262,Z1140,Z1140⟩,⟨(R u109 Z2110 109),(R Z6464 u24 24),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R (R Z7431 u16 16) u24 24) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4772 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1345,(R (R Z5464 u38 38) u102 102),Z1345,Z1345⟩,⟨(R u109 Z2323 109),Z6795,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3512,(R (R Z7551 u64 64) u108 108),Z3512,Z3512⟩⟩,⟨⟨Z569,Z4952,Z569,Z569⟩,⟨(R u93 Z1498 93),(R (R Z5720 u38 38) u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2527 49),(R Z6977 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3756,(R (R Z7687 u24 24) u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4130,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z958,Z5141,Z958,Z958⟩,⟨Z1818,(R (R Z6312 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u113 Z2928 113),(R Z7320 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z317,(R Z4470 u91 91),Z317,Z317⟩,⟨Z1175,(R Z5327 u84 84),Z1175,Z1175⟩,⟨Z2180,Z6552,Z2180,Z2180⟩,⟨Z3327,(R (R Z7450 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z486,(R Z4801 u91 91),Z486,Z486⟩,⟨Z1375,(R Z5527 u91 91),Z1375,Z1375⟩,⟨Z2382,(R Z6821 u24 24),Z2382,Z2382⟩,⟨Z3572,Z7582,Z3572,Z3572⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4991 u91 91),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),Z5962,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2574,(R (R (R Z7075 u16 16) u80 80) u108 108),Z2574,Z2574⟩,⟨Z3799,(R Z7748 u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z166,Z4210,Z166,Z166⟩,⟨Z1005,(R (R Z5196 u84 84) u91 91),Z1005,Z1005⟩,⟨(R u99 Z1851 99),(R (R Z6344 u16 16) u80 80),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2997 u126 126),(R Z7387 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z343,(R (R Z4555 u38 38) u102 102),Z343,Z343⟩,⟨Z1235,(R Z5363 u84 84),Z1235,Z1235⟩,⟨(R u99 Z2230 99),Z6692,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3385,(R (R Z7477 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z508,Z4831,Z508,Z508⟩,⟨Z1424,(R Z5593 u91 91),Z1424,Z1424⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6847 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3617,(R Z7637 u24 24),Z3617,Z3617⟩⟩,⟨⟨Z696,(R Z5057 u84 84),Z696,Z696⟩,⟨(R u93 Z1582 93),(R Z6002 u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2616 113),(R Z7155 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3861,(R Z7823 u108 108),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R (R Z7832 u64 64) u108 108),(R u1 Z15 1)⟩,⟨(R Z720 u80 80),Z5063,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6016,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2652 u60 60),(R (R Z7173 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z178,Z4230,Z178,Z178⟩,⟨(R Z1015 u24 24),(R Z5202 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1871,(R Z6356 u24 24),Z1871,Z1871⟩,⟨(R u63 Z3017 63),(R (R Z7401 u16 16) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z353,(R (R Z4594 u38 38) u102 102),Z353,Z353⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5375 u84 84),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2246,(R Z6730 u64 64),Z2246,Z2246⟩,⟨Z3412,(R (R Z7484 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨Z513,(R Z4844 u91 91),Z513,Z513⟩,⟨(R Z1439 u60 60),Z5611,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R Z2482 u108 108),(R Z6863 u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3633,(R Z7644 u24 24),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3989,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z776,Z5089,Z776,Z776⟩,⟨(R Z1657 u80 80),Z6180,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u62 Z2752 62),Z7209,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4322 u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1119 u24 24),Z5240,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2048,(R Z6424 u108 108),Z2048,Z2048⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7419 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z398,Z4753,Z398,Z398⟩,⟨Z1327,Z5438,Z1327,Z1327⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6783 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3467,(R Z7507 u24 24),Z3467,Z3467⟩⟩,⟨⟨Z551,(R (R Z4912 u38 38) u102 102),Z551,Z551⟩,⟨(R u93 Z1487 93),(R (R (R Z5674 u38 38) u91 91) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3716,(R Z7673 u24 24),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4078,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z930 u84 84),Z5117,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1760 u97 97) u102 102),(R Z6290 u64 64),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u56 Z2846 56),(R (R Z7296 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z294,Z4398,Z294,Z294⟩,⟨Z1145,Z5272,Z1145,Z1145⟩,⟨Z2146,(R Z6488 u24 24),Z2146,Z2146⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7437 u16 16) u80 80) u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z455,Z4779,Z455,Z455⟩,⟨Z1353,Z5488,Z1353,Z1353⟩,⟨Z2329,Z6803,Z2329,Z2329⟩,⟨Z3528,(R Z7565 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z580,Z4959,Z580,Z580⟩,⟨(R u29 Z1503 29),(R (R Z5755 u38 38) u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2532 49),Z7022,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3763,(R Z7713 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4155 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z985 u84 84),Z5151,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1833,(R (R (R Z6324 u16 16) u80 80) u108 108),Z1833,Z1833⟩,⟨Z2946,Z7345,Z2946,Z2946⟩⟩,⟨⟨Z329,(R Z4490 u91 91),Z329,Z329⟩,⟨Z1181,(R (R Z5340 u84 84) u91 91),Z1181,Z1181⟩,⟨(R Z2186 u108 108),Z6620,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3337,(R (R Z7464 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z496,Z4808,Z496,Z496⟩,⟨Z1383,(R (R Z5542 u38 38) u102 102),Z1383,Z1383⟩,⟨(R u45 Z2395 45),Z6829,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3585,(R Z7605 u108 108),Z3585,Z3585⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4997 u91 91),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1554 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2586 49),(R Z7094 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3829,(R Z7767 u64 64),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R Z7842 u64 64),(R u65 Z21 65)⟩,⟨Z741,Z5068,Z741,Z741⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6024,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2681,(R (R (R Z7190 u16 16) u24 24) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R Z188 u84 84),(R Z4262 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1065,(R (R Z5213 u38 38) u102 102),Z1065,Z1065⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6364,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u124 Z3033 124),(R (R Z7406 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z366,(R (R Z4599 u38 38) u102 102),Z366,Z366⟩,⟨Z1278,(R (R (R Z5384 u38 38) u84 84) u102 102),Z1278,Z1278⟩,⟨Z2253,(R (R Z6749 u16 16) u80 80),Z2253,Z2253⟩,⟨Z3434,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z524,(R (R Z4859 u38 38) u102 102),Z524,Z524⟩,⟨(R u124 Z1458 124),(R (R Z5620 u38 38) u102 102),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6873 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3652,(R Z7648 u24 24),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4013 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5093 u38 38) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6192,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7237 u24 24) u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z255,(R (R Z4335 u38 38) u102 102),Z255,Z255⟩,⟨Z1131,(R (R (R Z5249 u38 38) u91 91) u102 102),Z1131,Z1131⟩,⟨(R u103 Z2063 103),Z6436,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R Z403 u80 80),Z4757,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1332,(R Z5447 u91 91),Z1332,Z1332⟩,⟨(R u109 Z2316 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3495,(R Z7515 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R Z561 u91 91),Z4924,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1491 93),(R Z5693 u91 91),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3726,(R (R Z7677 u24 24) u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4087 u38 38) u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z934,Z5122,Z934,Z934⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R Z6298 u16 16) u80 80),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7301 u16 16) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),Z4430,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1160,Z5292,Z1160,Z1160⟩,⟨Z2156,Z6516,Z2156,Z2156⟩,⟨Z3317,(R (R Z7442 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z471,(R (R Z4787 u84 84) u91 91),Z471,Z471⟩,⟨Z1357,(R (R Z5512 u38 38) u102 102),Z1357,Z1357⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6808,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3540,(R Z7572 u24 24),Z3540,Z3540⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4970 u38 38) u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5774,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2552 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3769,(R Z7726 u64 64),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z158,Z4170,Z158,Z158⟩,⟨Z992,(R (R Z5160 u38 38) u102 102),Z992,Z992⟩,⟨Z1837,(R (R Z6332 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u62 Z2965 62),(R Z7355 u108 108),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u103 Z333 103),Z4515,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1196,(R Z5345 u84 84),Z1196,Z1196⟩,⟨Z2199,(R Z6644 u108 108),Z2199,Z2199⟩,⟨Z3357,(R (R (R Z7469 u16 16) u80 80) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z500,(R (R Z4817 u38 38) u102 102),Z500,Z500⟩,⟨Z1413,(R (R Z5554 u38 38) u102 102),Z1413,Z1413⟩,⟨(R u109 Z2412 109),Z6834,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3594,Z7618,Z3594,Z3594⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5007,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z5980,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2603 113),(R Z7112 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3849,(R Z7800 u108 108),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z747 u16 16),(R (R Z5076 u84 84) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1643,(R Z6056 u24 24),Z1643,Z1643⟩,⟨(R u113 Z2708 113),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4275 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u93 Z1082 93),Z5225,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2013 103),Z6386,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z3082 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z380,Z4651,Z380,Z380⟩,⟨Z1307,(R Z5419 u91 91),Z1307,Z1307⟩,⟨(R Z2265 u60 60),Z6771,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3455,(R Z7494 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z530,(R (R Z4870 u38 38) u102 102),Z530,Z530⟩,⟨(R u29 Z1470 29),(R (R (R Z5654 u38 38) u91 91) u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2497 49),(R Z6883 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3668,(R Z7662 u24 24),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4030,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5103 u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1734 u38 38),(R (R Z6236 u16 16) u80 80),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u63 (R u56 Z2792 56) 63),Z7242,(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨(R Z270 u38 38),Z4350,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1135,Z5258,Z1135,Z1135⟩,⟨Z2083,(R Z6450 u24 24),Z2083,Z2083⟩,⟨(R u62 Z3176 62),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u1 Z414 1),Z4763,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,Z5457,Z1341,Z1341⟩,⟨(R u109 Z2320 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3503,(R Z7521 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z565,(R Z4942 u84 84),Z565,Z565⟩,⟨(R u93 Z1495 93),Z5712,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2524 49),(R Z6974 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3735,(R Z7682 u24 24),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4101,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z944,(R Z5132 u91 91),Z944,Z944⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R Z6306 u16 16) u80 80),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u49 Z2908 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z305,Z4442,Z305,Z305⟩,⟨(R Z1171 u24 24),(R (R (R Z5318 u38 38) u84 84) u102 102),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2170,Z6528,Z2170,Z2170⟩,⟨Z3321,(R (R Z7447 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z477,(R Z4794 u84 84),Z477,Z477⟩,⟨Z1368,(R (R (R Z5523 u38 38) u91 91) u102 102),Z1368,Z1368⟩,⟨(R u109 Z2359 109),Z6815,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3568,(R (R Z7577 u24 24) u64 64),Z3568,Z3568⟩⟩,⟨⟨Z599,(R (R Z4982 u38 38) u102 102),Z599,Z599⟩,⟨(R u93 Z1527 93),Z5838,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2556 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3793,Z7742,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z162,Z4202,Z162,Z162⟩,⟨Z999,(R Z5193 u84 84),Z999,Z999⟩,⟨(R u99 Z1847 99),(R (R Z6340 u16 16) u80 80),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u124 Z2986 124),(R Z7378 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z340,Z4525,Z340,Z340⟩,⟨Z1200,(R (R (R (R Z5354 u38 38) u84 84) u91 91) u102 102),Z1200,Z1200⟩,⟨Z2212,(R Z6670 u64 64),Z2212,Z2212⟩,⟨Z3375,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z504,Z4827,Z504,Z504⟩,⟨Z1418,(R Z5587 u91 91),Z1418,Z1418⟩,⟨Z2435,(R Z6841 u108 108),Z2435,Z2435⟩,⟨Z3614,(R Z7631 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5024 u38 38) u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5990,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7149,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3855,(R Z7816 u64 64),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3974,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z771 u80 80),(R Z5081 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1653 u80 80),(R (R Z6112 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2734,(R (R Z7200 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z207 1),Z4313,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1114,Z5230,Z1114,Z1114⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z6404 u24 24),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u124 Z3089 124),(R (R Z7415 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z389,Z4740,Z389,Z389⟩,⟨Z1317,Z5432,Z1317,Z1317⟩,⟨(R u45 Z2297 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3462,(R Z7500 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z542,Z4907,Z542,Z542⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5663 u38 38) u91 91) u102 102),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2507 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3708,(R (R Z7669 u24 24) u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4066,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,Z5108,Z907,Z907⟩,⟨Z1752,(R Z6268 u108 108),Z1752,Z1752⟩,⟨(R u103 Z2832 103),Z7278,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z284,Z4377,Z284,Z284⟩,⟨Z1141,Z5263,Z1141,Z1141⟩,⟨(R u109 Z2116 109),(R (R Z6468 u24 24) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R (R Z7432 u16 16) u24 24) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4773,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1346,Z5468,Z1346,Z1346⟩,⟨(R u109 Z2324 109),Z6796,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3517,Z7552,Z3517,Z3517⟩⟩,⟨⟨Z573,Z4953,Z573,Z573⟩,⟨(R u93 Z1499 93),Z5732,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2528 49),(R (R Z6981 u24 24) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3758,(R Z7696 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4138,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z959,Z5142,Z959,Z959⟩,⟨Z1829,(R (R Z6318 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u113 Z2933 113),Z7327,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4475 u91 91),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1177,(R Z5329 u84 84),Z1177,Z1177⟩,⟨Z2182,Z6560,Z2182,Z2182⟩,⟨Z3328,(R (R Z7451 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z488,Z4802,Z488,Z488⟩,⟨Z1376,(R (R Z5533 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u45 Z2383 45),(R (R Z6822 u24 24) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3575,Z7583,Z3575,Z3575⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4992 u91 91),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1532 93),Z5964,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2575,(R (R Z7076 u16 16) u80 80),Z2575,Z2575⟩,⟨Z3800,(R Z7749 u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z167,Z4215,Z167,Z167⟩,⟨Z1009,(R Z5197 u84 84),Z1009,Z1009⟩,⟨(R u99 Z1854 99),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2999,Z7389,Z2999,Z2999⟩⟩,⟨⟨(R u103 Z344 103),Z4562,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1241,(R (R (R Z5364 u38 38) u84 84) u102 102),Z1241,Z1241⟩,⟨(R u99 Z2235 99),Z6696,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3388,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3388,Z3388⟩⟩,⟨⟨Z509,Z4833,Z509,Z509⟩,⟨Z1425,(R (R Z5599 u38 38) u102 102),Z1425,Z1425⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6856 u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3618,(R Z7638 u24 24),Z3618,Z3618⟩⟩,⟨⟨Z714,Z5059,Z714,Z714⟩,⟨(R u93 Z1593 93),(R Z6004 u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z7156 u108 108),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3866,(R Z7824 u108 108),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3876,Z7833,(R u1 Z18 1)⟩,⟨(R Z721 u80 80),(R (R Z5064 u38 38) u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6018,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u124 Z2662 124),Z7183,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z180,Z4234,Z180,Z180⟩,⟨Z1042,(R Z5203 u84 84),Z1042,Z1042⟩,⟨(R (R Z1894 u38 38) u39 39),Z6358,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u63 Z3018 63),(R (R Z7403 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z354,(R (R Z4595 u38 38) u102 102),Z354,Z354⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5376 u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2247,Z6732,Z2247,Z2247⟩,⟨Z3417,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z518,(R (R Z4850 u38 38) u102 102),Z518,Z518⟩,⟨Z1451,Z5612,Z1451,Z1451⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6864 u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3637,(R (R Z7645 u24 24) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3998,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5090 u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1658 u80 80),Z6184,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z7227 u24 24),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z244,Z4325,Z244,Z244⟩,⟨(R Z1121 u24 24),Z5241,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u56 Z2049 56),Z6426,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7420 u16 16) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z400 u80 80),Z4754,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1328,(R Z5443 u91 91),Z1328,Z1328⟩,⟨(R u109 Z2313 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3488,(R Z7509 u24 24),Z3488,Z3488⟩⟩,⟨⟨Z556,Z4915,Z556,Z556⟩,⟨(R u93 Z1488 93),(R (R (R Z5675 u38 38) u91 91) u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2514 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3718,(R Z7674 u24 24),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4082,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z931 u84 84),(R (R Z5118 u38 38) u102 102),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1761 u97 97) u102 102),(R Z6292 u64 64),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u56 Z2852 56),(R (R Z7297 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z295 u102 102),Z4402,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1146,(R (R Z5278 u38 38) u102 102),Z1146,Z1146⟩,⟨Z2150,Z6496,Z2150,Z2150⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7438 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z459,(R Z4784 u84 84),Z459,Z459⟩,⟨Z1354,Z5489,Z1354,Z1354⟩,⟨(R u45 Z2330 45),(R Z6805 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3531,(R Z7567 u24 24),Z3531,Z3531⟩⟩,⟨⟨Z581,Z4961,Z581,Z581⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5756 u38 38) u102 102),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2549 113),(R Z7026 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3764,(R Z7716 u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4162,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R (R Z986 u84 84) u91 91),Z5152,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1834,(R (R Z6326 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u62 Z2952 62),(R Z7346 u108 108),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4493 u91 91),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1183,(R Z5341 u84 84),Z1183,Z1183⟩,⟨Z2187,Z6624,Z2187,Z2187⟩,⟨Z3339,(R (R Z7466 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z497,(R Z4814 u91 91),Z497,Z497⟩,⟨Z1384,Z5545,Z1384,Z1384⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6831,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3586,(R Z7611 u64 64),Z3586,Z3586⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5003 u38 38) u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1555 29),Z5974,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2588 49),Z7099,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3830,(R Z7768 u64 64),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R Z7847 u64 64),(R u65 Z22 65)⟩,⟨Z742,(R Z5073 u84 84),Z742,Z742⟩,⟨Z1637,(R Z6026 u64 64),Z1637,Z1637⟩,⟨(R u49 Z2682 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z189,(R Z4263 u84 84),Z189,Z189⟩,⟨(R u93 Z1070 93),Z5215,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 (R u99 Z2008 99) 103),(R Z6376 u108 108),(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z7407 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4601 u38 38) u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1286 93),(R (R (R Z5385 u38 38) u84 84) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2255,Z6759,Z2255,Z2255⟩,⟨Z3451,(R Z7489 u24 24),Z3451,Z3451⟩⟩,⟨⟨Z525,Z4861,Z525,Z525⟩,⟨(R (R Z1460 u84 84) u91 91),Z5632,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6875,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3656,(R (R Z7651 u24 24) u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4014 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5095,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,(R Z6208 u108 108),Z1712,Z1712⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z7238,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z258,Z4341,Z258,Z258⟩,⟨Z1132,(R Z5251 u91 91),Z1132,Z1132⟩,⟨(R u103 Z2065 103),Z6440,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z404 u80 80),Z4758,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1333,(R Z5449 u91 91),Z1333,Z1333⟩,⟨(R u109 Z2317 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3496,Z7516,Z3496,Z3496⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z4928 u38 38) u102 102),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1492 93),(R (R Z5708 u38 38) u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6947 u24 24),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3729,(R Z7678 u24 24),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4094,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,(R Z5127 u91 91),Z936,Z936⟩,⟨(R u103 (R u99 Z1797 99) 103),(R (R Z6300 u16 16) u80 80),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7302 u16 16) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z299 u102 102),Z4431,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1167,Z5293,Z1167,Z1167⟩,⟨Z2157,Z6518,Z2157,Z2157⟩,⟨Z3318,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z472,(R Z4789 u84 84),Z472,Z472⟩,⟨Z1358,Z5516,Z1358,Z1358⟩,⟨(R u45 Z2336 45),(R Z6811 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3559,(R Z7573 u24 24),Z3559,Z3559⟩⟩,⟨⟨(R Z590 u16 16),Z4972,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5796 u38 38) u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2553 113),Z7057,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3771,(R Z7729 u64 64),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z159,(R Z4190 u84 84),Z159,Z159⟩,⟨Z993,Z5172,Z993,Z993⟩,⟨Z1838,(R (R Z6334 u16 16) u80 80),Z1838,Z1838⟩,⟨(R Z2970 u60 60),(R Z7361 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z334,(R (R Z4517 u38 38) u102 102),Z334,Z334⟩,⟨Z1197,(R Z5347 u84 84),Z1197,Z1197⟩,⟨Z2205,(R Z6648 u108 108),Z2205,Z2205⟩,⟨Z3359,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z501,Z4819,Z501,Z501⟩,⟨Z1414,Z5566,Z1414,Z1414⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6836,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3595,(R Z7622 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5012 u38 38) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),(R Z5984 u24 24),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7120,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3850,(R (R Z7802 u64 64) u108 108),Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z748 u16 16),(R Z5077 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1645,(R Z6074 u108 108),Z1645,Z1645⟩,⟨(R u113 Z2713 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z193 u84 84),(R (R (R Z4278 u38 38) u84 84) u102 102),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1095,(R (R Z5226 u38 38) u102 102),Z1095,Z1095⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6388,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u124 Z3083 124),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z382,Z4737,Z382,Z382⟩,⟨Z1309,(R (R Z5422 u38 38) u102 102),Z1309,Z1309⟩,⟨(R Z2266 u60 60),(R Z6772 u108 108),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3456,Z7495,Z3456,Z3456⟩⟩,⟨⟨Z531,(R (R Z4871 u38 38) u102 102),Z531,Z531⟩,⟨(R u29 Z1473 29),(R Z5656 u91 91),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2502 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3670,(R Z7663 u24 24),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4050,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,Z5104,Z883,Z883⟩,⟨(R Z1735 u38 38),Z6240,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u56 Z2794 56),Z7269,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z275,Z4351,Z275,Z275⟩,⟨Z1136,(R (R Z5259 u38 38) u102 102),Z1136,Z1136⟩,⟨(R u45 Z2084 45),(R Z6452 u24 24),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R (R Z7429 u16 16) u24 24) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4768 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1342,Z5458,Z1342,Z1342⟩,⟨(R u109 Z2321 109),Z6793,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3505,(R Z7530 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z567,(R (R (R Z4943 u38 38) u84 84) u102 102),Z567,Z567⟩,⟨(R u93 Z1496 93),(R (R Z5718 u38 38) u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2525 49),(R (R Z6975 u24 24) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3739,(R (R Z7684 u24 24) u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4103,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z955,(R Z5133 u91 91),Z955,Z955⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z6308 u16 16) u80 80),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2921 113),Z7315,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z308,Z4449,Z308,Z308⟩,⟨(R Z1172 u24 24),(R Z5321 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2171,Z6540,Z2171,Z2171⟩,⟨Z3323,(R (R Z7448 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z478,Z4799,Z478,Z478⟩,⟨Z1369,(R Z5525 u91 91),Z1369,Z1369⟩,⟨(R u109 Z2362 109),(R Z6817 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3569,Z7578,Z3569,Z3569⟩⟩,⟨⟨Z605,Z4984,Z605,Z605⟩,⟨(R u93 Z1528 93),(R Z5906 u24 24),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2557 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3794,Z7743,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z164,(R Z4206 u91 91),Z164,Z164⟩,⟨Z1003,(R Z5194 u84 84),Z1003,Z1003⟩,⟨(R u99 Z1848 99),(R (R Z6341 u16 16) u80 80),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u124 Z2987 124),(R (R Z7382 u64 64) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u103 Z341 103),Z4526,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1229,(R (R Z5357 u84 84) u91 91),Z1229,Z1229⟩,⟨(R Z2215 u35 35),Z6680,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3382,(R (R Z7475 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z506,Z4828,Z506,Z506⟩,⟨Z1419,(R Z5588 u91 91),Z1419,Z1419⟩,⟨(R Z2456 u64 64),Z6842,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3615,(R Z7635 u24 24),Z3615,Z3615⟩⟩,⟨⟨(R Z694 u16 16),Z5037,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5992,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2614 113),Z7150,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3856,(R Z7818 u108 108),Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3978,Z35,Z35⟩,⟨(R Z772 u80 80),(R Z5082 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1654,(R Z6144 u108 108),Z1654,Z1654⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u65 Z221 65),Z4314,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1116 u24 24),Z5236,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2027 103),Z6406,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 Z3091 124),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z391,(R (R Z4742 u38 38) u102 102),Z391,Z391⟩,⟨Z1321,(R (R Z5434 u38 38) u102 102),Z1321,Z1321⟩,⟨(R u45 Z2301 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3463,(R Z7501 u24 24),Z3463,Z3463⟩⟩,⟨⟨Z543,Z4908,Z543,Z543⟩,⟨(R u93 Z1484 93),(R Z5665 u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3710,(R (R Z7670 u24 24) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4070,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,Z5109,Z908,Z908⟩,⟨Z1753,Z6276,Z1753,Z1753⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7282 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z285,Z4378,Z285,Z285⟩,⟨Z1142,(R (R Z5268 u38 38) u102 102),Z1142,Z1142⟩,⟨(R u109 Z2122 109),(R Z6472 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4774,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,(R (R Z5474 u38 38) u102 102),Z1347,Z1347⟩,⟨(R u109 Z2325 109),(R Z6799 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3521,(R Z7556 u64 64),Z3521,Z3521⟩⟩,⟨⟨Z574,(R Z4954 u91 91),Z574,Z574⟩,⟨Z1500,Z5733,Z1500,Z1500⟩,⟨(R u49 Z2529 49),(R Z6991 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3759,(R Z7705 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4142 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z960,Z5143,Z960,Z960⟩,⟨Z1830,(R (R Z6320 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u113 Z2934 113),(R Z7332 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z323 u39 39),(R (R (R Z4478 u38 38) u91 91) u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1178,(R (R (R Z5331 u38 38) u84 84) u102 102),Z1178,Z1178⟩,⟨(R Z2183 u108 108),Z6564,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3331,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z489,Z4803,Z489,Z489⟩,⟨Z1380,Z5535,Z1380,Z1380⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6823 u24 24),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3577,Z7585,Z3577,Z3577⟩⟩,⟨⟨(R Z615 u108 108),(R (R (R Z4993 u38 38) u91 91) u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1534 93),Z5966,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2576 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3823,(R (R Z7753 u64 64) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z172,(R (R Z4218 u38 38) u102 102),Z172,Z172⟩,⟨(R Z1010 u24 24),(R Z5198 u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1857,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1857,Z1857⟩,⟨(R u63 Z3011 63),(R (R Z7398 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u103 Z345 103),Z4563,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5366 u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R Z2238 u108 108),Z6704,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3395,(R (R Z7481 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z510,(R Z4838 u91 91),Z510,Z510⟩,⟨Z1427,Z5601,Z1427,Z1427⟩,⟨(R (R Z2461 u16 16) u64 64),Z6857,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3619,(R Z7640 u24 24),Z3619,Z3619⟩⟩,⟨⟨Z715,Z5060,Z715,Z715⟩,⟨(R (R Z1604 u91 91) u127 127),Z6006,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2628,(R (R Z7157 u64 64) u108 108),Z2628,Z2628⟩,⟨Z3868,(R (R Z7826 u64 64) u108 108),Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31116 ok31116)
