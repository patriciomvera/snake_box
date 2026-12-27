import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s33665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 7969786163542802956324) (lf 57349)) (node (lf 26941055082509) (lf 954848888546983964) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023044231) (lf 9297978763947629002798) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 1071947981182058534) (lf 7986815079) (lf 7986815079))) (node (node (lf 13422895238) (lf 3219847) (lf 1071984267011932264) (lf 13422895238)) (node (lf 62126769446953) (lf 963857187447570462) (lf 62126769446953) (lf 62126769446953)) (node (lf 794701) (lf 112162400469046) (lf 794701) (lf 794701)) (node (lf 132507057627309) (lf 1130537662727225452) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 954862087519248516) (lf 112163272884264) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135801968418983) (lf 9298122870339612098590) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 123159530176596) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852433461) (lf 8781695088973470040072) (lf 7852433461) (lf 7852433461))) (node (node (lf 1335331) (lf 1135012667535679552) (lf 1335331) (lf 1335331)) (node (lf 532543) (lf 1135023662652096552) (lf 532543) (lf 532543)) (node (lf 15101304989) (lf 138005084798988) (lf 15101304989) (lf 15101304989)) (node (lf 16107962560) (lf 6494001589552452780046) (lf 16107962560) (lf 16107962560)))) (node (node (node (lf 1089541) (lf 3342663) (lf 8560262117887677497380) (lf 1089541)) (node (lf 8707709976289488486564) (lf 8264925057125391384604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259986953) (lf 7896125293534955274286) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 1062946279485440048) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 711654507528044572) (lf 9076861042636729712710) (lf 42334217805837)) (node (lf 12148170899) (lf 7527055295275178770462) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 9298239977124063477814) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7449927727) (lf 828740405888663560) (lf 7449927727) (lf 7449927727))) (node (node (lf 963857191810515078) (lf 954857689941966892) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499755) (lf 918829986595848232) (lf 499755) (lf 499755)) (node (lf 6510288981) (lf 137997836189704) (lf 6510288981) (lf 6510288981)) (node (lf 974963) (lf 972859988789870604) (lf 974963) (lf 974963))) (node (node (lf 99517413499013) (lf 963882476215304259) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702576) (lf 98967589650476) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14967038111) (lf 1130537656418992142) (lf 14967038111) (lf 14967038111)) (node (lf 3408153) (lf 8707908115977032499214) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1105927) (lf 3318163) (lf 972878686393663536) (lf 1105927)) (node (lf 97318524477583) (lf 7822284264148849655836) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147913) (lf 9298239972726016966702) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957033566408) (lf 138005085356148) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 3288457225) (lf 954870333855924252) (lf 3288457225) (lf 3288457225)) (node (lf 134702322573461) (lf 100066161770526) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771141) (lf 8855401031261475225664) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584194665) (lf 7969732104954111623176) (lf 7584194665) (lf 7584194665))) (node (node (lf 1286299) (lf 1008913530592428078) (lf 1286299) (lf 1286299)) (node (lf 1466539) (lf 12214255656) (lf 1466539) (lf 1466539)) (node (lf 778267) (lf 1044920334828765192) (lf 778267) (lf 778267)) (node (lf 7986913385) (lf 972874282441244684) (lf 7986913385) (lf 7986913385))) (node (node (lf 127005338427527) (lf 15033983072) (lf 127005338427527) (lf 127005338427527)) (node (lf 614467) (lf 109962706092076) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1130538756467507222) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 8707908119275567382548) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3195245) (lf 9003056039848619868208) (lf 11208417415)) (node (lf 26941189365801) (lf 138548935098396) (lf 26941189365801) (lf 26941189365801)) (node (lf 1679437) (lf 7896125296833490157620) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 1062958374113345606) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1946329107) (lf 10603749406) (lf 1946329107) (lf 1946329107)) (node (lf 1499191) (lf 112160789856286) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 8855401035659521736776) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852679251) (lf 972878683709308936) (lf 7852679251) (lf 7852679251))) (node (node (lf 10671546511) (lf 1135007172595253302) (lf 10671546511) (lf 10671546511)) (node (lf 8389107757) (lf 1008916274136809512) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 138000520839180) (lf 1663131) (lf 1663131)) (node (lf 16980549869) (lf 6051207674188580175886) (lf 16980549869) (lf 16980549869))) (node (node (lf 10920940892388331929636) (lf 1135039055815114819) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 117111478853765) (lf 8855392013067104190508) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 1071946881670430756) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 1107986673470193686) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 9002803831672416895012) (lf 1204357)) (node (lf 59926403915789) (lf 1134992876326158364) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 7896071250339426730030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 101166881308699) (lf 7449927751) (lf 7449927751))) (node (node (lf 80396297311661228071944203) (lf 3441021) (lf 1108016362565845102) (lf 80396297311661228071944203)) (node (lf 106114751783085) (lf 6420241643651337650206) (lf 106114751783085) (lf 106114751783085)) (node (lf 925793) (lf 9298077847537477845046) (lf 925793) (lf 925793)) (node (lf 139104127393965) (lf 639585914816921608) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3691241495) (lf 123156241842216) (lf 3691241495) (lf 3691241495)) (node (lf 7010591510958326464662) (lf 783720896249823272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 131955757547606) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134706483601589) (lf 675618010907656204) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 417827) (lf 13423108168) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 1080987063388209192) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 1130494775464869902) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 7969786151448175050766) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 828759099599880230) (lf 1409392645)) (node (lf 1062952877965025444) (lf 7527082315773431414812) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 57730333745221) (lf 116559910174766) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 1130537658700693552) (lf 1908841) (lf 1908841))) (node (node (lf 3154370575) (lf 810737553593761820) (lf 8781713147352444665944) (lf 3154370575)) (node (lf 16308920467) (lf 8855220868584682405918) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 7896125303430559924288) (lf 48933972254741) (lf 48933972254741)) (node (lf 131957436268774) (lf 6493920521460625080328) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 7896026205551422750854) (lf 1135001675037114412) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516123) (lf 1008901980485435432) (lf 516123) (lf 516123)) (node (lf 729161) (lf 738675560167014408) (lf 729161) (lf 729161)) (node (lf 7986667575) (lf 101166075904012) (lf 7986667575) (lf 7986667575))) (node (node (lf 1026919682631049378) (lf 1080976073842098252) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 175926223011888) (lf 9297969755648862617644) (lf 175926223011888) (lf 175926223011888)) (node (lf 1843423) (lf 792718756500865044) (lf 1843423) (lf 1843423)) (node (lf 3375389) (lf 7969669061156398088212) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3490145) (lf 1098979475960266800) (lf 2617368583)) (node (lf 96218744414351) (lf 109961632350236) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906121) (lf 105565196386356) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 972885282054144068) (lf 15906726091) (lf 15906726091))) (node (node (lf 106505) (lf 1080949679992627228) (lf 106505) (lf 106505)) (node (lf 101716973625493) (lf 9297978755151535980574) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 7822338331533634011208) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107241) (lf 828753600028393480) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1286173) (lf 900818886352863267) (lf 1286173) (lf 1286173)) (node (lf 2056363) (lf 900825483422728232) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 1071941932593037320) (lf 1810643) (lf 1810643)) (node (lf 206716105818216) (lf 118759604551692) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1035923583015338118) (lf 16912769148) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663171) (lf 112161729380396) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1130500274499485732) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 7231862349700968775702) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3211631) (lf 9076870037741356564528) (lf 1122313)) (node (lf 3288719401) (lf 8265105201110486532124) (lf 3288719401) (lf 3288719401)) (node (lf 5167947789) (lf 117659824472116) (lf 5167947789) (lf 5167947789)) (node (lf 110016824881924623630630988) (lf 1130538759688732742) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 46732801187861) (lf 1008893184392585246) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437260579116744491030) (lf 8855355976573503766558) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511405016791359471638) (lf 116561923440716) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443662515) (lf 1107986672530669576) (lf 16443662515) (lf 16443662515))) (node (node (lf 14966579343) (lf 12885426211) (lf 14966579343) (lf 14966579343)) (node (lf 12953559197) (lf 954875276826345512) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 107762541953036) (lf 6510321741) (lf 6510321741)) (node (lf 210014640652382) (lf 7969669057857863204878) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 3154485291) (lf 7526983236581629083676) (lf 3154485291) (lf 3154485291)) (node (lf 7822338331541218279556) (lf 9298167914032467279916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 792724804284579878) (lf 16443580645) (lf 16443580645)) (node (lf 3277107) (lf 8560181045397803286550) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 972878685588357156) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 8264916049926136627228) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933166964805) (lf 7527172397661583638574) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 1130511270421233712) (lf 6912794663) (lf 6912794663))) (node (node (lf 909820593553129611) (lf 3359103) (lf 9076689904751377694788) (lf 909820593553129611)) (node (lf 105564995961004) (lf 7527046288075924013086) (lf 105564995961004) (lf 105564995961004)) (node (lf 5704933395) (lf 131953610063926) (lf 5704933395) (lf 5704933395)) (node (lf 9298240007368015970476) (lf 101164196659208) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 100615985488019) (lf 138551552344104) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 11543085096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 138554572243056) (lf 53332287348821) (lf 53332287348821)) (node (lf 134705544077493) (lf 891790796242665484) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1466531) (lf 963880277192015939) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 7084333445201925619756) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 138001058480142) (lf 6510338135) (lf 6510338135)) (node (lf 3416479) (lf 972878684111962126) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 891813892429758502) (lf 4630814725)) (node (lf 61026184060943) (lf 9297969746852769595420) (lf 61026184060943) (lf 61026184060943)) (node (lf 5973286921) (lf 138550143057966) (lf 5973286921) (lf 5973286921)) (node (lf 7047028777) (lf 108864000450630) (lf 7047028777) (lf 7047028777))) (node (node (lf 86871016292486) (lf 918823944650850332) (lf 9076870070726705397868) (lf 86871016292486)) (node (lf 64324987297813) (lf 7527082316872943042590) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 116561118134336) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 131407344877742) (lf 828744803935240200) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5972860937) (lf 918829992434565166) (lf 5972860937) (lf 5972860937)) (node (lf 1548467) (lf 900818886352863272) (lf 1548467) (lf 1548467)) (node (lf 123709622493385) (lf 792718755695558664) (lf 123709622493385) (lf 123709622493385)) (node (lf 135805995245751) (lf 1044925280483049484) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1368103) (lf 14227767363) (lf 1368103) (lf 1368103)) (node (lf 1581247) (lf 8264961094718503436332) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 1130512368053829652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 8781388850795878055956) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 7969885249331675054128) (lf 4765048839)) (node (lf 131403384938639) (lf 7896125283639350624284) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262138234951729288) (lf 109963242962996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 1062957274601717828) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 810737553727979550) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460757) (lf 8855301933377975222302) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406036) (lf 116561655005256) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074417) (lf 8707610875103090622472) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10478164998020038606860) (lf 1008913530995081268) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 963875879145439272) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 85221680726028) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 134152767569932) (lf 2072827) (lf 2072827))) (node (node (lf 57727112241189) (lf 1008922875703066708) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926090784102505085681668) (lf 8855355984270085161004) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1130511269615927332) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 9076536757075279380502) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40134925950981) (lf 3482023) (lf 972886383511928902) (lf 40134925950981)) (node (lf 7583703087) (lf 774706000279437342) (lf 7583703087) (lf 7583703087)) (node (lf 130306960629957) (lf 8265096207105371308084) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873069) (lf 1130537661385048152) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339626117) (lf 1134996726899245086) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437512784544503480342) (lf 123155906297886) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804250415303) (lf 138552156323916) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 8707745983091911983112) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15101075615) (lf 954868685058244672) (lf 15101075615) (lf 15101075615)) (node (lf 16980091061) (lf 1135019264605519912) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 138003205521420) (lf 8389369941) (lf 8389369941)) (node (lf 16980517089) (lf 828752500919402510) (lf 16980517089) (lf 16980517089))) (node (node (lf 11611234443) (lf 9297870667660967264284) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 7896017207143898185774) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 882796796832153638) (lf 15906676933) (lf 15906676933)) (node (lf 3506485) (lf 6494001601647080685604) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335435) (lf 3162439) (lf 1098979475154960420) (lf 1335435)) (node (lf 103915728511141) (lf 7379481341585722294300) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028807) (lf 8265042160611307880494) (lf 7047028807) (lf 7047028807)) (node (lf 15638257831) (lf 972874286937866288) (lf 15638257831) (lf 15638257831))) (node (node (lf 1946263557) (lf 3473791) (lf 9076861041537218084932) (lf 1946263557)) (node (lf 1466419) (lf 8264916051025648255006) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 8855401025763917086774) (lf 14295916691) (lf 14295916691)) (node (lf 7584211051) (lf 5460875831733246869512) (lf 7584211051) (lf 7584211051))) (node (node (lf 118208171532423) (lf 918828892922937388) (lf 118208171532423) (lf 118208171532423)) (node (lf 105565532897460) (lf 1080958476085461032) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288983) (lf 8855446078252865290324) (lf 6510288983) (lf 6510288983)) (node (lf 1103514964915290292) (lf 101165002031116) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 55528894341157) (lf 13691543628) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 8264925065921484406828) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 1062934733740933134) (lf 6376054815) (lf 6376054815)) (node (lf 3358987) (lf 8707745986390446866446) (lf 3358987) (lf 3358987)))) (node (node (node (lf 11074183301) (lf 3539287) (lf 1107986674543935526) (lf 11074183301)) (node (lf 91277957943850287122169894) (lf 8264961085922410414108) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147973) (lf 8265105211006091182126) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 127555698122856) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 783713206178758790) (lf 10469531676) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11363716799950764670996) (lf 8264952079822667284510) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 134704738771155) (lf 138551351017536) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856946225) (lf 6125057697579801018376) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 153937533632520) (lf 963865983540641827) (lf 153937533632520) (lf 153937533632520)) (node (lf 1564851) (lf 963869282075574312) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 882790748243132424) (lf 778333) (lf 778333)) (node (lf 135805928128694) (lf 792724797103849484) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 88859811120682653817520134) (lf 14362001475) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581241) (lf 8265006130714777223212) (lf 1581241) (lf 1581241)) (node (lf 1876163) (lf 1130538756333289492) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 972878684514615316) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 9002983982254581809200) (lf 13355786375)) (node (lf 8781505959783715651726) (lf 116558702215196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12175328511995280900106) (lf 8855337974269622157364) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68726792478765) (lf 1130537660042870852) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12013723795) (lf 900806791725080606) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 7896107270340352737310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 138551887888456) (lf 1761367) (lf 1761367)) (node (lf 16175177905) (lf 8560081958509419560968) (lf 16175177905) (lf 16175177905))) (node (node (lf 1302559) (lf 12215148598) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 918844280247222312) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 137999715434508) (lf 1728715) (lf 1728715)) (node (lf 1711436585663037532) (lf 6051198666989325418510) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 26940786647049) (lf 1008923977362178134) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747322053) (lf 123156845821996) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 1044925283906158628) (lf 7047258149) (lf 7047258149)) (node (lf 3309867) (lf 9076590800270807924758) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9195012228) (lf 3424633) (lf 1071975470918910040) (lf 9195012228)) (node (lf 4362477613) (lf 864777994169024542) (lf 4362477613) (lf 4362477613)) (node (lf 129757137707210) (lf 7527136373262611120182) (lf 129757137707210) (lf 129757137707210)) (node (lf 132507057823949) (lf 1130534363923857512) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 810733704834072708) (lf 105564055535656) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107859607) (lf 8265096195010743402526) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 9298122895628379537484) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329415253) (lf 8707836055084459556872) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 123158188507292) (lf 1008911876090257472) (lf 123158188507292) (lf 123158188507292)) (node (lf 1564735) (lf 16107044904) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 138004547862540) (lf 8389369885) (lf 8389369885)) (node (lf 16913400032) (lf 8560027918612425900046) (lf 16913400032) (lf 16913400032))) (node (node (lf 8633859947400709554314) (lf 864776894657396764) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736550504384708614) (lf 7822239238048180518958) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369543845) (lf 1044926383417786406) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 8707610890496253411364) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 8560081973902582349860) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 963856087935942684) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575462789314) (lf 7527136368864564609070) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 1130534359494672422) (lf 7047274567) (lf 7047274567))) (node (node (lf 13422895236) (lf 3375485) (lf 1099005864776204392) (lf 13422895236)) (node (lf 7583703081) (lf 1008893184392364062) (lf 7583703081) (lf 7583703081)) (node (lf 925773) (lf 7896125297933001785398) (lf 925773) (lf 925773)) (node (lf 139104127590605) (lf 1130537662861443182) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 1335336) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 8855446048566051340318) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571270) (lf 131955623329876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329169461) (lf 9076842994153359736840) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 303139) (lf 918844280247222307) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 1008923970718318632) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 138005219033100) (lf 14832804045) (lf 14832804045)) (node (lf 138554573062336) (lf 8560036925811680657422) (lf 138554573062336) (lf 138554573062336)))) (node (node (node (lf 872488965) (lf 3293515) (lf 8707908128071660404772) (lf 872488965)) (node (lf 1062946280693907620) (lf 8855220867485170778140) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5973286981) (lf 8265060175009817395246) (lf 5973286981) (lf 5973286981)) (node (lf 16577781927) (lf 1130533260654116912) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 89620666974236) (lf 8707908156658962727000) (lf 1171471)) (node (lf 16308936883) (lf 95668115193886) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 109964048269376) (lf 1744981) (lf 1744981)) (node (lf 13503521126143666995246) (lf 7969633025762309292040) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 963870386419851410) (lf 963864889196724268) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 499739) (lf 11677319208) (lf 499739) (lf 499739)) (node (lf 729173) (lf 698136016694919176) (lf 729173) (lf 729173)) (node (lf 974951) (lf 1107967979624251404) (lf 974951) (lf 974951))) (node (node (lf 125906229502117) (lf 1008918477656555596) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028284) (lf 7822230229749414133804) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843297) (lf 1130538755930636302) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 9076861011850404134926) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 1044936280431722544) (lf 1543577607)) (node (lf 131403519221927) (lf 8265006121918684200988) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668906181) (lf 100067638165556) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 135252279517302) (lf 7449976939) (lf 7449976939))) (node (node (lf 122889) (lf 963856087936163868) (lf 122889) (lf 122889)) (node (lf 103916265447589) (lf 7896026205547059920926) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 8855446067257749012544) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722695729) (lf 8560027915313891016712) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1302683) (lf 1080959579020197934) (lf 1302683) (lf 1302683)) (node (lf 1466523) (lf 963870381587218472) (lf 1466523) (lf 1466523)) (node (lf 680011) (lf 1130531058946473992) (lf 680011) (lf 680011)) (node (lf 7986913369) (lf 1071953475719790604) (lf 7986913369) (lf 7986913369))) (node (node (lf 127005875298439) (lf 16107462768) (lf 127005875298439) (lf 127005875298439)) (node (lf 680003) (lf 7822320301741961707564) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 747687708499165220) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 9076861015148939018260) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 8781713125362212110384) (lf 13355901063)) (node (lf 35737416622125) (lf 8265096193911231774748) (lf 35737416622125) (lf 35737416622125)) (node (lf 5167996997) (lf 8855355988668131672116) (lf 5167996997) (lf 5167996997)) (node (lf 68726792429645) (lf 1130533262130511942) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3557007381) (lf 954849988058832926) (lf 3557007381) (lf 3557007381)) (node (lf 30239992635415) (lf 7822338308443889827870) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 9298122893429356281928) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986896947) (lf 1044936277747367944) (lf 7986896947) (lf 7986896947))) (node (node (lf 12819095703) (lf 900825483422752832) (lf 12819095703) (lf 12819095703)) (node (lf 8389107741) (lf 1080973869248479272) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956932425629850) (lf 12348252172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980484317) (lf 6493929531958414721038) (lf 16980484317) (lf 16980484317))) (node (node (lf 10920940892388331929608) (lf 711654505716105244) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 125908377247941) (lf 8855401020266358947884) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 1130534359360454692) (lf 7852564517) (lf 7852564517)) (node (lf 3457327) (lf 7305793441184017317910) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 9076590807967389319204) (lf 1335429)) (node (lf 90671650296583557193433100) (lf 6420241642551826022428) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035945575395639430) (lf 8265006131814288850990) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 101166882185264) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 3473789) (lf 1108019661100728436) (lf 11476787339)) (node (lf 132503030849709) (lf 6641602572536254922782) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513271053890715720) (lf 116560447045686) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 9298240007368016167116) (lf 666607512983797768) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5838725143) (lf 123158389325864) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361651925158) (lf 864785690750451752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 138552827412566) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664461525) (lf 738668406630367244) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1351843) (lf 13422362691) (lf 1351843) (lf 1351843)) (node (lf 516143) (lf 1135030259721961512) (lf 516143) (lf 516143)) (node (lf 14832738461) (lf 792718756098211854) (lf 14832738461) (lf 14832738461)) (node (lf 3219847) (lf 8560081961807954444302) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 7969786164642314584102) (lf 2483134469)) (node (lf 1433647) (lf 98966515908636) (lf 1433647) (lf 1433647)) (node (lf 48933166948361) (lf 117659421818926) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258153) (lf 1107982275759226928) (lf 7047258153) (lf 7047258153))) (node (node (lf 96217938911371) (lf 819740898585133084) (lf 9076861052532334362712) (lf 96217938911371)) (node (lf 8929043885775664726162) (lf 6715425577628246376478) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 8265060184905422045248) (lf 64327403610133) (lf 64327403610133)) (node (lf 1080995317913796782) (lf 828743704423596040) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1543675913) (lf 1135014320024813612) (lf 1543675913) (lf 1543675913)) (node (lf 417835) (lf 1080959575597105192) (lf 417835) (lf 417835)) (node (lf 123709622509781) (lf 1130493675550572552) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986896983) (lf 882795691481792524) (lf 7986896983) (lf 7986896983))) (node (node (lf 1026915284114751620) (lf 1135019267223158860) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575609) (lf 7527091331768779194412) (lf 12953575609) (lf 12953575609)) (node (lf 1843421) (lf 1130500273425743892) (lf 1843421) (lf 1843421)) (node (lf 3391773) (lf 6493992585651732906004) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 1107986675215024176) (lf 4764852231)) (node (lf 131403384971431) (lf 9298059818845317169180) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044953874296258756) (lf 7822284277342989189172) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726059) (lf 1130522266879852612) (lf 15906726059) (lf 15906726059))) (node (node (lf 401421) (lf 1134996726765027356) (lf 401421) (lf 401421)) (node (lf 134702591025317) (lf 7527136360068471586846) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 8265060189303468556360) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194349) (lf 7231871349203642138632) (lf 16175194349) (lf 16175194349))) (node (node (lf 10478020865789331144716) (lf 954862087988478004) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056347) (lf 918839882200645672) (lf 2056347) (lf 2056347)) (node (lf 1810635) (lf 1130534357481406472) (lf 1810635) (lf 1810635)) (node (lf 206716105818200) (lf 127555697704972) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 1035927981061849222) (lf 16912449603) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728707) (lf 7822338316140471222316) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 101166076878884) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 7305649325995941199894) (lf 3162407) (lf 3162407)))) (node (node (node (lf 73735) (lf 3244399) (lf 891820490707484740) (lf 73735)) (node (lf 62125695688745) (lf 8855401011470265925660) (lf 62125695688745) (lf 62125695688745)) (node (lf 7315496973) (lf 123157382692916) (lf 7315496973) (lf 7315496973)) (node (lf 110016382146554406048989228) (lf 1130531064315183192) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339626131) (lf 1008913529518686238) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512784544503578662) (lf 9298077834343338311710) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215052822) (lf 117661435084876) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880275) (lf 7305793433487435923464) (lf 16577880275) (lf 16577880275))) (node (node (lf 8191210140077751713934) (lf 12886237248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980123837) (lf 963882476215304232) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 138001863180300) (lf 8389402717) (lf 8389402717)) (node (lf 210014640652350) (lf 9076473702282449567758) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 3020251147) (lf 86871887822876) (lf 3020251147) (lf 3020251147)) (node (lf 8412634141899923931268) (lf 7379508373079091216430) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 1130500274633703462) (lf 15638241477) (lf 15638241477)) (node (lf 3375413) (lf 8560262110191096102934) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1044936279626416164) (lf 1335431)) (node (lf 90673421238059478307602444) (lf 8855211860285916020764) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259987013) (lf 109962840309806) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 891809493645049904) (lf 16040927463) (lf 16040927463))) (node (node (lf 1946263563) (lf 3383707) (lf 8560262135479863541828) (lf 1946263563)) (node (lf 1080969475564880044) (lf 94568603549726) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7718232147) (lf 138550679928886) (lf 7718232147) (lf 7718232147)) (node (lf 9298226494919463764140) (lf 972852292208394248) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118208171532435) (lf 783720904101576748) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 954857684640038952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401685) (lf 8265105231896812109908) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513980628) (lf 972855590743293964) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1351717) (lf 1080973869248479299) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 7527055302971760164908) (lf 12953575583) (lf 12953575583)) (node (lf 794719) (lf 882790748645785614) (lf 794719) (lf 794719)) (node (lf 3449251) (lf 1044936278150021134) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 972878685722574886) (lf 10000343173)) (node (lf 61026049810471) (lf 7527091322972686172188) (lf 61026049810471) (lf 61026049810471)) (node (lf 7047028745) (lf 8265096203806836424750) (lf 7047028745) (lf 7047028745)) (node (lf 108807456308923179341512744) (lf 138001998348358) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 95667109314694) (lf 918841536836894748) (lf 95667109314694) (lf 95667109314694)) (node (lf 11363464594523139899412) (lf 98966650126366) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 102762974726248130400632852) (lf 117660629778496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 7969669054559328321544) (lf 1974385) (lf 1974385))) (node (node (lf 153933104447496) (lf 11678277678) (lf 153933104447496) (lf 153933104447496)) (node (lf 1548459) (lf 918833285130780712) (lf 1548459) (lf 1548459)) (node (lf 123159866687700) (lf 1130500272620437512) (lf 123159866687700) (lf 123159866687700)) (node (lf 135805189939383) (lf 1062939679260966924) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30239724216359) (lf 14228676692) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581245) (lf 7527136367765052981292) (lf 1581245) (lf 1581245)) (node (lf 1892581) (lf 1130531059751780372) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 9076536755975767752724) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3228003) (lf 8560262124484747264048) (lf 9597689991)) (node (lf 7010555477762724118670) (lf 8265060165114212745244) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1044953874296258696) (lf 7822320306140008218676) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1941613) (lf 1130533261996294212) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 810734798842003486) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 7527172388865490616350) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 117661166649416) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175194289) (lf 828759097586614280) (lf 16175194289) (lf 16175194289))) (node (node (lf 12684861589) (lf 1080962877555081268) (lf 12684861589) (lf 12684861589)) (node (lf 4362575917) (lf 1008911876090232872) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 85222083428364) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 135252279214092) (lf 2056435) (lf 2056435))) (node (node (lf 26940786663433) (lf 1008922877850550356) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 9298077842039919706156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 891802896575283236) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 828753600967917590) (lf 3326247) (lf 3326247)))) (node (node (node (lf 335881) (lf 3252619) (lf 1044943977549987910) (lf 335881)) (node (lf 35737416605737) (lf 783713199668396062) (lf 35737416605737) (lf 35737416605737)) (node (lf 1062970472097464516) (lf 8265105214304626065460) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127639757) (lf 1130538760896692312) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117108525670533) (lf 1134993975838007326) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 131951999451166) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 8855392030659290234956) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 7969885227341442498568) (lf 2007157) (lf 2007157))) (node (node (lf 15101075613) (lf 954868679756505152) (lf 15101075613) (lf 15101075613)) (node (lf 12684992669) (lf 14227767336) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 127553751547916) (lf 6241820701) (lf 6241820701)) (node (lf 16980517057) (lf 7231862345302922264590) (lf 16980517057) (lf 16980517057))) (node (node (lf 15772000427) (lf 774704900767809564) (lf 15772000427) (lf 15772000427)) (node (lf 12027736550504451858498) (lf 8264952088618760306734) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676901) (lf 1130511269750145062) (lf 15906676901) (lf 15906676901)) (node (lf 3359031) (lf 828753601907441700) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335443) (lf 3211591) (lf 1107986674409717796) (lf 1335443)) (node (lf 130304007577765) (lf 7527055294175667142684) (lf 130304007577765) (lf 130304007577765)) (node (lf 4899528713) (lf 9298059828740921819182) (lf 4899528713) (lf 4899528713)) (node (lf 16577847527) (lf 1130522265537675312) (lf 16577847527) (lf 16577847527))) (node (node (lf 3020136461) (lf 3506559) (lf 8560262136579375169606) (lf 3020136461)) (node (lf 3691421747) (lf 9297933719155262193694) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 9298122883533751631926) (lf 16309215443) (lf 16309215443)) (node (lf 7584211047) (lf 6051171642093026263048) (lf 7584211047) (lf 7584211047))) (node (node (lf 118209782210711) (lf 918841537910636588) (lf 118209782210711) (lf 118209782210711)) (node (lf 12886417590) (lf 1135001672419213352) (lf 12886417590) (lf 12886417590)) (node (lf 5973401673) (lf 9298167936022699835476) (lf 5973401673) (lf 5973401673)) (node (lf 9298262528114529304756) (lf 972858889278226444) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 88255274378863047984037892) (lf 13690830915) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 864796144030826654) (lf 9297942734051098345516) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 778271) (lf 1130533258372415502) (lf 778271) (lf 778271)) (node (lf 3408145) (lf 7969885230639977381902) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 8560262118987189125158) (lf 13221666949)) (node (lf 97318524510375) (lf 9297978754052024352796) (lf 97318524510375) (lf 97318524510375)) (node (lf 110514274869385) (lf 8855401021365870575662) (lf 110514274869385) (lf 110514274869385)) (node (lf 131957033582820) (lf 138004280049768) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1006739465) (lf 13087506460) (lf 1006739465) (lf 1006739465)) (node (lf 101716973740197) (lf 9297969747952281223198) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470319301) (lf 8265096213702441074752) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584211049) (lf 6493992579054663139336) (lf 7584211049) (lf 7584211049))) (node (node (lf 237595) (lf 1008901980485435427) (lf 237595) (lf 237595)) (node (lf 1564843) (lf 1008905279020367912) (lf 1564843) (lf 1564843)) (node (lf 761939) (lf 1130511267736879112) (lf 761939) (lf 761939)) (node (lf 1112522164304265398) (lf 101166210138124) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 88859811120685952352403462) (lf 14362894422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581233) (lf 8855301941074556616748) (lf 1581233) (lf 1581233)) (node (lf 1876131) (lf 792718756635082774) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 1071957876316946452) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134610055) (lf 3178857) (lf 9076770958549554233392) (lf 10134610055)) (node (lf 8781505959783715618958) (lf 117658213859356) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15772262603) (lf 9298059832039456702516) (lf 15772262603) (lf 15772262603)) (node (lf 62129722662957) (lf 1130538759554515012) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14161207443) (lf 918823944785068062) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 8265042151815214858270) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 8265096218100487585864) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175145137) (lf 8781442887394336833544) (lf 16175145137) (lf 16175145137))) (node (node (lf 10551816850382935736334) (lf 963870381587218467) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074909) (lf 13422362664) (lf 4094074909) (lf 4094074909)) (node (lf 2056403) (lf 91269867290636) (lf 2056403) (lf 2056403)) (node (lf 1711436585663037500) (lf 6493920524759159963662) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 57727649128485) (lf 1135024764781297750) (lf 57727649128485) (lf 57727649128485)) (node (lf 125907840344261) (lf 131952938975276) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 1130531060825522212) (lf 7852630117) (lf 7852630117)) (node (lf 3375405) (lf 891813891356016662) (lf 3375405) (lf 3375405)))) (node (node (node (lf 109960357789828) (lf 3449251) (lf 1098997068683182168) (lf 109960357789828)) (node (lf 62126769446957) (lf 900806791724859422) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062970472097464516) (lf 105565330604086) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057823917) (lf 1130537662458789992) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 954848892909928580) (lf 109962102112296) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 8855392005370522796062) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 8855446073854818779212) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566565) (lf 8781623031379431981064) (lf 8389566565) (lf 8389566565))) (node (node (lf 123158188507292) (lf 1008913531800387648) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592311) (lf 16912449576) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 130852286480396) (lf 15101305045) (lf 15101305045)) (node (lf 16913400000) (lf 8781388847497343172622) (lf 16913400000) (lf 16913400000))) (node (node (lf 1417261) (lf 900805692213231644) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 7896026214343152943150) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041038983332) (lf 1130531060959739942) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506491) (lf 828759099465662500) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 1106053) (lf 3440961) (lf 8707655926492527198244) (lf 1106053)) (node (lf 59926672416781) (lf 1008892084880736284) (lf 59926672416781) (lf 59926672416781)) (node (lf 963880284776317062) (lf 105564793733166) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 1130537658029604902) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 3391869) (lf 1108013064030961768) (lf 1006739467)) (node (lf 7583834161) (lf 1080950779504033822) (lf 7583834161) (lf 7583834161)) (node (lf 794697) (lf 8265060179407863906358) (lf 794697) (lf 794697)) (node (lf 139104127590573) (lf 1130538762373087342) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080563219) (lf 1597480) (lf 2080563219) (lf 2080563219)) (node (lf 135802505322663) (lf 9298167906335885885470) (lf 135802505322663) (lf 135802505322663)) (node (lf 8191327264458147414166) (lf 138552693194836) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664576213) (lf 9003074032256896827400) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 319523) (lf 918844286085726280) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 1080981565829988392) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 1130485979371716622) (lf 16980353237) (lf 16980353237)) (node (lf 3162371) (lf 828759097989267470) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 9076861023945032040484) (lf 2483101701)) (node (lf 1062952877965025450) (lf 9297942725255005323292) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 7047028805) (lf 8855355985369596788782) (lf 7047028805) (lf 7047028805)) (node (lf 15503777959) (lf 1130534360165761072) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080497675) (lf 774708756574732316) (lf 8781695132953935151192) (lf 2080497675)) (node (lf 12282388627) (lf 7895990176750040891422) (lf 12282388627) (lf 12282388627)) (node (lf 51133264076821) (lf 112163071557696) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507192090799) (lf 8559928836122088685576) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870385950048390) (lf 1008900885470511148) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516147) (lf 954858784151683112) (lf 516147) (lf 516147)) (node (lf 6510288969) (lf 1130481580922486792) (lf 6510288969) (lf 6510288969)) (node (lf 974935) (lf 747687700647411724) (lf 974935) (lf 974935))) (node (node (lf 125906229436549) (lf 1008918479804039244) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702576) (lf 7896017206044386557996) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510338137) (lf 1130493676355878932) (lf 6510338137) (lf 6510338137)) (node (lf 3490073) (lf 6493929535256949604372) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 1062950678941237296) (lf 2617319431)) (node (lf 131404458762415) (lf 8855301932278463594524) (lf 131404458762415) (lf 131404458762415)) (node (lf 119310502109321) (lf 8264961099116549947444) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960523) (lf 138005219573878) (lf 7449960523) (lf 7449960523))) (node (node (lf 401423) (lf 1008895937198424092) (lf 401423) (lf 401423)) (node (lf 103916265447573) (lf 8264961087021922041886) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771093) (lf 9298239982621621616704) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584194609) (lf 8707601867903835865096) (lf 7584194609) (lf 7584194609))) (node (node (lf 1269907) (lf 1135002774548742190) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 1008906378532012072) (lf 2056371) (lf 2056371)) (node (lf 12765570287955020955674) (lf 1062934733338279944) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 7986815065) (lf 107764488110092) (lf 7986815065) (lf 7986815065))) (node (node (lf 819750800901554310) (lf 16107044931) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1614019) (lf 8265042159511796252716) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1130494776941264932) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 6493992586751244533782) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 9076861030542101807152) (lf 13356032135)) (node (lf 3288719405) (lf 8855392004271011168284) (lf 3288719405) (lf 3288719405)) (node (lf 7315497035) (lf 9298077846437966217268) (lf 7315497035) (lf 7315497035)) (node (lf 68726792429613) (lf 1130534361642156102) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5704491029) (lf 963857187447791646) (lf 5704491029) (lf 5704491029)) (node (lf 65424633258007) (lf 7896125284738862252062) (lf 65424633258007) (lf 65424633258007)) (node (lf 103366625961301253300994070) (lf 9298167929425630068808) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896691) (lf 1062950676256882696) (lf 16577896691) (lf 16577896691))) (node (node (lf 14966579351) (lf 918839888039215168) (lf 14966579351) (lf 14966579351)) (node (lf 12953559221) (lf 1135017065582231592) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 12349300748) (lf 1810525) (lf 1810525)) (node (lf 16980484285) (lf 828744804337893390) (lf 16980484285) (lf 16980484285))) (node (node (lf 10920940892388331913224) (lf 6641539521041959993372) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 117111747289221) (lf 9298122878036193493036) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 1130537657895387172) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 7969876227838769135638) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 882806693040783396) (lf 1597573)) (node (lf 90673421238059478307651620) (lf 7527046286976412385308) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 8855301942174068244526) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 138001058758704) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 3506557) (lf 7969885260326791331908) (lf 13624270987)) (node (lf 132504104607919) (lf 7084324430306089467934) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728595) (lf 117659958689846) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167084) (lf 675614712372756488) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5838921751) (lf 131954482479144) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 900814488306286632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 131956428636256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 792711602964119564) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1368227) (lf 13423370312) (lf 1368227) (lf 1368227)) (node (lf 516127) (lf 1135039055815114792) (lf 516127) (lf 516127)) (node (lf 16980353181) (lf 1130500273023090702) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 8781442890692871716878) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 8560081975002093977638) (lf 4630618117)) (node (lf 26941189316623) (lf 8264952078723155656732) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259970569) (lf 123156980039726) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161865) (lf 1130538758212337712) (lf 7584161865) (lf 7584161865))) (node (node (lf 96217938911367) (lf 864780749122306076) (lf 8781713156148537688168) (lf 96217938911367)) (node (lf 1482805) (lf 7084360459103108497438) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 8855355995265201438784) (lf 64327135043605) (lf 64327135043605)) (node (lf 131957436268718) (lf 8559955857719852957704) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 5972877333) (lf 810743601377476654) (lf 5972877333) (lf 5972877333)) (node (lf 11584834534455200006170) (lf 1135002771930857512) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 119311441764553) (lf 747682759421771784) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986896951) (lf 891802890870751244) (lf 7986896951) (lf 7986896951))) (node (node (lf 1026919682161262724) (lf 1135019264605519939) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575609) (lf 100067101294636) (lf 12953575609) (lf 12953575609)) (node (lf 1843417) (lf 138001058529300) (lf 1843417) (lf 1843417)) (node (lf 3440925) (lf 7231862348601457147924) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617434119) (lf 3539297) (lf 7969876242132420296752) (lf 2617434119)) (node (lf 131403384971407) (lf 112160655638556) (lf 131403384971407) (lf 131403384971407)) (node (lf 972888033719779464) (lf 8265006135112823734324) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943819) (lf 1044942876092203076) (lf 16040943819) (lf 16040943819))) (node (node (lf 401417) (lf 1135014318951071772) (lf 401417) (lf 401417)) (node (lf 134702591025301) (lf 105563719991326) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 8855355999663247949896) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107185) (lf 7969741112153366380552) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10478164980977407000588) (lf 963869287243235380) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150015983770) (lf 12885426216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056413) (lf 1130537656016338952) (lf 2056413) (lf 2056413)) (node (lf 206716105719896) (lf 129754720993292) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 26940786663461) (lf 16913031292) (lf 26940786663461) (lf 26940786663461)) (node (lf 1613893) (lf 7896125292435443646508) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 138001058660388) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 8781388851895389683734) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2751537159) (lf 3285391) (lf 972885284000301124) (lf 2751537159)) (node (lf 4362477615) (lf 8855446047466539712540) (lf 4362477615) (lf 4362477615)) (node (lf 59928551661581) (lf 131953475846196) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091627) (lf 1130533263338471512) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108525670547) (lf 1080953531370700830) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 116558836432926) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441748167) (lf 123158993305676) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880243) (lf 7969876220142187741192) (lf 16577880243) (lf 16577880243))) (node (node (lf 12953313437) (lf 12885450816) (lf 12953313437) (lf 12953313437)) (node (lf 12685058221) (lf 1008918473160097832) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 138001997414412) (lf 6510321693) (lf 6510321693)) (node (lf 210014640521278) (lf 6125057700878335901710) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 90068884478223274941366282) (lf 8264852999531353325596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412670170696942895236) (lf 7527082325669036064814) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 101166211096614) (lf 15638241445) (lf 15638241445)) (node (lf 3391797) (lf 8707908120375079010326) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 1062950678135930916) (lf 1597575)) (node (lf 97318390292645) (lf 6715398554930970476572) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 7822320302841473335342) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1130512369932877872) (lf 16577798375) (lf 16577798375))) (node (node (lf 3020005387) (lf 3408255) (lf 9076770969544670511172) (lf 3020005387)) (node (lf 131954281685166) (lf 7822194193255813709854) (lf 131954281685166) (lf 131954281685166)) (node (lf 14430150867) (lf 8855392018564662329398) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007367613317292) (lf 1044909887320064008) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118209782145171) (lf 810742501865848876) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 963864884028997672) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401685) (lf 8855401042256591503444) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513980596) (lf 675621309442588684) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 29140078370853) (lf 1135017065582231619) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 95669054717996) (lf 12819292335) (lf 12819292335)) (node (lf 6510338079) (lf 1130512367651176462) (lf 6510338079) (lf 6510338079)) (node (lf 3514795) (lf 1071957875914293262) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 1044936279760633894) (lf 11074084997)) (node (lf 61026049777679) (lf 100066027552796) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333745161) (lf 8855392014166615818286) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789404873) (lf 118759605100632) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95668115988618) (lf 10469269532) (lf 95668115988618) (lf 95668115988618)) (node (lf 11363716799950764785700) (lf 7822230222052832739358) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 102762974708232082422267924) (lf 123158187999296) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856946281) (lf 8559964864919107715080) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 153937533648916) (lf 11677491246) (lf 153937533648916) (lf 153937533648916)) (node (lf 1548443) (lf 12080021544) (lf 1548443) (lf 1548443)) (node (lf 123159866687688) (lf 101165472743432) (lf 123159866687688) (lf 123159866687688)) (node (lf 135805928259798) (lf 1071946878649925644) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 88859811120685952419553314) (lf 14362001443) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953526449) (lf 105564659515436) (lf 12953526449) (lf 12953526449)) (node (lf 1925349) (lf 1130533258775068692) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 828759098391920660) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3260771) (lf 8707836077074692112432) (lf 10134560903)) (node (lf 8781505959783715651750) (lf 8855355975473992138780) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044953874296242312) (lf 7896107282434980642868) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68727060930667) (lf 1071964473856475204) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12013707411) (lf 864780749256523806) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 109961766567966) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 123158724870216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175177961) (lf 7231916385199915925512) (lf 16175177961) (lf 16175177961))) (node (node (lf 14832345237) (lf 1135006073083625524) (lf 14832345237) (lf 14832345237)) (node (lf 4362575901) (lf 1080969471201902632) (lf 4362575901) (lf 4362575901)) (node (lf 2056415) (lf 137998641561612) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 1062977062656868364) (lf 2056427) (lf 2056427))) (node (node (lf 57727649128487) (lf 1135023665269669972) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 116559775957036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 1130512369127571492) (lf 7852597349) (lf 7852597349)) (node (lf 3408169) (lf 828759098526138390) (lf 3408169) (lf 3408169)))) (node (node (node (lf 598025) (lf 3375481) (lf 1107994372333289542) (lf 598025)) (node (lf 3288703017) (lf 810734797835272222) (lf 3288703017) (lf 3288703017)) (node (lf 120960038027460) (lf 8855446060660679245876) (lf 120960038027460) (lf 120960038027460)) (node (lf 139104127639725) (lf 1130533264412213352) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136348821) (lf 94568939094056) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091751) (lf 138549069316126) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164807) (lf 9298113888429124780108) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389566579) (lf 8560181037701221892104) (lf 8389566579) (lf 8389566579))) (node (node (lf 12886196380) (lf 963875879145463872) (lf 12886196380) (lf 12886196380)) (node (lf 16980091053) (lf 14362001448) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 138004279394316) (lf 8389369933) (lf 8389369933)) (node (lf 16980385985) (lf 7305649321597894688782) (lf 16980385985) (lf 16980385985))) (node (node (lf 11745452171) (lf 783712100156768284) (lf 11745452171) (lf 11745452171)) (node (lf 12027736542807803314182) (lf 7527091332868290822190) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547845) (lf 1130512369261789222) (lf 16443547845) (lf 16443547845)) (node (lf 3424567) (lf 7969741127546529169444) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597587) (lf 3227975) (lf 9002902910864219226148) (lf 1597587)) (node (lf 130304812884133) (lf 95667980976156) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745223) (lf 112161863598126) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 1044931880975925296) (lf 16040911047) (lf 16040911047))) (node (node (lf 5167620109) (lf 3539327) (lf 8781695123058330501190) (lf 5167620109)) (node (lf 92487031301390908245950482) (lf 7084333437505344225310) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134419) (lf 8855446061760190873654) (lf 14430134419) (lf 14430134419)) (node (lf 7584210991) (lf 6124958618387998687240) (lf 7584210991) (lf 7584210991))) (node (node (lf 118209782145159) (lf 11544059948) (lf 118209782145159) (lf 118209782145159)) (node (lf 12886417588) (lf 864786790262095912) (lf 12886417588) (lf 12886417588)) (node (lf 729175) (lf 9298167937122211463254) (lf 729175) (lf 729175)) (node (lf 1135041811574325428) (lf 792716001010696204) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 88255274414891845003001860) (lf 13691805772) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 7379508371979579588652) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 1071941932995690510) (lf 15101321431) (lf 15101321431)) (node (lf 3457297) (lf 9076689875064563744782) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 8707908129171172032550) (lf 13221798021)) (node (lf 97318524510351) (lf 7527136358968959959068) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668906183) (lf 9298122879135705120814) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108541542600) (lf 138004548485228) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3288457229) (lf 954852741669879836) (lf 3288457229) (lf 3288457229)) (node (lf 99517816152213) (lf 7379517371482252951582) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 8855392024062220468288) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856913457) (lf 828752500516749320) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 253979) (lf 1008901984982138926) (lf 253979) (lf 253979)) (node (lf 1564827) (lf 1135006070465789992) (lf 1564827) (lf 1564827)) (node (lf 761883) (lf 1130512367248523272) (lf 761883) (lf 761883)) (node (lf 135805122822326) (lf 101166881308684) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 100617059360903) (lf 15033720928) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 9298023798844391161900) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1130531059885998102) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 1098979474081218580) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 8707908134668730171440) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 123155772080156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 112162266251316) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 1130522267014070342) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7748434236364146507923) (lf 918821190502998046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 8855337962174994251806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 9298113886230101524552) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919587504) (lf 882806691161735176) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10551960982613777399830) (lf 1008906383028650038) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107765) (lf 954873077803057192) (lf 8389107765) (lf 8389107765)) (node (lf 1728667) (lf 137999849668620) (lf 1728667) (lf 1728667)) (node (lf 1711436585662906428) (lf 828743704826249230) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 57727112224777) (lf 1135030262339436640) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 138550008840236) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 1062939682415673380) (lf 7315693637) (lf 7315693637)) (node (lf 3391789) (lf 972878684648833046) (lf 3391789) (lf 3391789)))) (node (node (node (lf 109960357789828) (lf 3539321) (lf 1108004267937939544) (lf 109960357789828)) (node (lf 7583703085) (lf 10603528222) (lf 7583703085) (lf 7583703085)) (node (lf 129757137707204) (lf 109963377180726) (lf 129757137707204) (lf 129757137707204)) (node (lf 139104396091597) (lf 1130538761970434152) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 954862087519248530) (lf 112155286634531) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802102669463) (lf 9298113863140357341214) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 9298239989218691383372) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566549) (lf 9076770936559321677832) (lf 8389566549) (lf 8389566549))) (node (node (lf 15033958558) (lf 1080969474624847936) (lf 15033958558) (lf 15033958558)) (node (lf 4362592303) (lf 1008922871206674472) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 138004682096652) (lf 15101305037) (lf 15101305037)) (node (lf 16913268928) (lf 9002749776382260445198) (lf 16913268928) (lf 16913268928))) (node (node (lf 59926672416811) (lf 918820090991149084) (lf 59926672416811) (lf 59926672416811)) (node (lf 118210990497927) (lf 8264961095818015064110) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 1062940781927301158) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 7231916400593078714404) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 1138821) (lf 3473729) (lf 8781442902787499622436) (lf 1138821)) (node (lf 33538124849165) (lf 1080949679992406044) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035937878814244998) (lf 7822284274044454305838) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 1130538757541249062) (lf 7986864231) (lf 7986864231))) (node (node (lf 5033287691) (lf 3416479) (lf 1108015263054217324) (lf 5033287691)) (node (lf 91882494649641645491191848) (lf 1134993975837786142) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 925769) (lf 8855355989767643299894) (lf 925769) (lf 925769)) (node (lf 130307497500845) (lf 1130538762775740532) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080563207) (lf 116561319460904) (lf 2080563207) (lf 2080563207)) (node (lf 135801968320663) (lf 9298239963929923944478) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 123159664394326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664576181) (lf 9076861008551869251592) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 352291) (lf 918844288233209928) (lf 352291) (lf 352291)) (node (lf 516151) (lf 1135024762163740712) (lf 516151) (lf 516151)) (node (lf 14832803997) (lf 738675560569667598) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 7305703364793423233038) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 9003083054849314373668) (lf 4630585349)) (node (lf 1062952877763674276) (lf 7084360458003596869660) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 4899512329) (lf 9298077843139431333934) (lf 4899512329) (lf 4899512329)) (node (lf 9076870068535266164902) (lf 1098975076504469552) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080497671) (lf 878296495806578716) (lf 9076843038133824847960) (lf 2080497671)) (node (lf 16308953267) (lf 8264925058224903012382) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 7822338327135587500096) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192058031) (lf 8707502788712033533960) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963870386419851398) (lf 1080958479508570156) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 516139) (lf 963865983540641832) (lf 516139) (lf 516139)) (node (lf 794713) (lf 1130484879457419272) (lf 794713) (lf 794713)) (node (lf 974903) (lf 792723697592205324) (lf 974903) (lf 974903))) (node (node (lf 810742502000967812) (lf 1080976071694614604) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 175926223028272) (lf 8264952087519248678956) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348696) (lf 1130494775867523092) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522841) (lf 828744804740546580) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 1071957878195994672) (lf 4764803079)) (node (lf 131403519221903) (lf 7527172387765978988572) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595131529) (lf 7527136372163099492404) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 1130512371275055172) (lf 16040960235) (lf 16040960235))) (node (node (lf 3288440841) (lf 1008892084880957468) (lf 3288440841) (lf 3288440841)) (node (lf 134702859493557) (lf 8855256897381701435422) (lf 134702859493557) (lf 134702859493557)) (node (lf 134705007206597) (lf 112163608428616) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584161841) (lf 6494001586253917896712) (lf 7584161841) (lf 7584161841))) (node (node (lf 1269899) (lf 864790095440904244) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 1080963973643681832) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 1130533257969762312) (lf 1827037) (lf 1827037)) (node (lf 7852597337) (lf 108863999754252) (lf 7852597337) (lf 7852597337))) (node (node (lf 1035927981531652258) (lf 16107724912) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1630403) (lf 9298059827641410191404) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 792723704772952100) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 828752501456273430) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3162479) (lf 9003083061446384140336) (lf 7305658333200028598407)) (node (lf 35737416622121) (lf 9298113862040845713436) (lf 35737416622121) (lf 35737416622121)) (node (lf 7315497029) (lf 116560312827956) (lf 7315497029) (lf 7315497029)) (node (lf 68726792233005) (lf 1130537660177088582) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5704687637) (lf 1008895937332641822) (lf 5704687637) (lf 5704687637)) (node (lf 65424633159703) (lf 8265060166213724373022) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 9298239987019668127816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662547) (lf 1071957875511640072) (lf 16443662547) (lf 16443662547))) (node (node (lf 12819095695) (lf 918839882200670272) (lf 12819095695) (lf 12819095695)) (node (lf 12953559213) (lf 13690830888) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 16845832204) (lf 6510321749) (lf 6510321749)) (node (lf 9335178535360133824700) (lf 7305586271203111387150) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1400875) (lf 6715326497336932417564) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 8855446056262632734764) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 1130538757407031332) (lf 15906709733) (lf 15906709733)) (node (lf 3195187) (lf 9076680872263355498518) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 891813892295540772) (lf 1138823)) (node (lf 90673421184014633310388236) (lf 94568469331996) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 4899528773) (lf 9298023799943902789678) (lf 4899528773) (lf 4899528773)) (node (lf 7986798631) (lf 882802294390292528) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624500363) (lf 3539325) (lf 8560181070686570725444) (lf 13624500363)) (node (lf 132504104607917) (lf 7379472335485979164702) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 123157516910646) (lf 5839167571) (lf 5839167571)) (node (lf 8855504637150434525356) (lf 792708304429219848) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 47832447049751) (lf 138549404860456) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 918828887084204072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 138553498501216) (lf 1777753) (lf 1777753)) (node (lf 139104664330421) (lf 101164599328780) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1400995) (lf 954873077803057219) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 6715398563727063498796) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 101165472792590) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 9076590795872761413646) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 9076590809066900946982) (lf 4630683653)) (node (lf 61026184060967) (lf 8855247889082935050268) (lf 61026184060967) (lf 61026184060967)) (node (lf 7047159881) (lf 131953073193006) (lf 7047159881) (lf 7047159881)) (node (lf 7584161833) (lf 138001864130628) (lf 7584161833) (lf 7584161833))) (node (node (lf 783713206178758790) (lf 900805692213452828) (lf 9076861061328427384936) (lf 783713206178758790)) (node (lf 64324987412517) (lf 7379508364282998194206) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 9298077853035035983936) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131957436235950) (lf 6493929528659879837704) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5972877321) (lf 864786796906020910) (lf 5972877321) (lf 5972877321)) (node (lf 1564861) (lf 864790088797028392) (lf 1564861) (lf 1564861)) (node (lf 123709622509769) (lf 1130494775062216712) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986667575) (lf 972867685371379724) (lf 7986667575) (lf 7986667575))) (node (node (lf 8412526040113556504708) (lf 14228414548) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575601) (lf 7896026213243641315372) (lf 12953575601) (lf 12953575601)) (node (lf 876645) (lf 1130511268542185492) (lf 876645) (lf 876645)) (node (lf 3473693) (lf 7305649324896429572116) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764917767) (lf 3162467) (lf 9002893910262034235440) (lf 4764917767)) (node (lf 131404458746023) (lf 7822338307344378200092) (lf 131404458746023) (lf 131404458746023)) (node (lf 1044945627757707400) (lf 7527172400960118521908) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15772246187) (lf 1130531062973005892) (lf 15772246187) (lf 15772246187))) (node (node (lf 1225005487863463944) (lf 783715955963707422) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 103915996881045) (lf 8265006123018195828766) (lf 103915996881045) (lf 103915996881045)) (node (lf 8117540287063797563540) (lf 9298077857433082495048) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175194345) (lf 8560036922513145774088) (lf 16175194345) (lf 16175194345))) (node (node (lf 10478164998020038606868) (lf 1008905283517022260) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548349) (lf 954868679756480552) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 1130538755527983112) (lf 1810587) (lf 1810587)) (node (lf 206715971502168) (lf 130854232637452) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 22542605918217) (lf 963886874261880899) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943860034904130) (lf 8265060173910305767468) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8929278100447367282850) (lf 882795697320525860) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227943) (lf 9002749780780306956310) (lf 3227943) (lf 3227943)))) (node (node (node (lf 73733) (lf 3309935) (lf 1044942878038360132) (lf 73733)) (node (lf 62126769446959) (lf 9298167905236374257692) (lf 62126769446959) (lf 62126769446959)) (node (lf 130305886871749) (lf 138550545711156) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 1130534362850115672) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117110136283283) (lf 1080950779504255006) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512780695877238806) (lf 117658348077086) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610110881991) (lf 131955086458956) (lf 122610110881991) (lf 122610110881991)) (node (lf 16309182643) (lf 8560172030501967134728) (lf 16309182643) (lf 16309182643))) (node (node (lf 15100797085) (lf 13087801408) (lf 15100797085) (lf 15100797085)) (node (lf 12685058205) (lf 1080976068271767592) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 118757658394636) (lf 6241820749) (lf 6241820749)) (node (lf 210014103650366) (lf 6493992582353198022670) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 11745468587) (lf 8855148809891132719132) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172895966150788) (lf 98967723868206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 138001058676774) (lf 16443613413) (lf 16443613413)) (node (lf 3424565) (lf 9076843001849941131286) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 1071957877390688292) (lf 1204363)) (node (lf 130303739125925) (lf 7084333436405832597532) (lf 130303739125925) (lf 130303739125925)) (node (lf 5973286983) (lf 7896107279136445759534) (lf 5973286983) (lf 5973286983)) (node (lf 15638257863) (lf 972874282441244699) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957888523) (lf 3441023) (lf 8707908145663846449220) (lf 24740957888523)) (node (lf 131954281685164) (lf 7895981169550786134046) (lf 131954281685164) (lf 131954281685164)) (node (lf 16309199059) (lf 8265105215404137693238) (lf 16309199059) (lf 16309199059)) (node (lf 1957999) (lf 1062924286097981448) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488007) (lf 864785697394393132) (lf 100615985488007) (lf 100615985488007)) (node (lf 105565532897460) (lf 1008900880973791272) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288983) (lf 9298122900026426048596) (lf 6510288983) (lf 6510288983)) (node (lf 1135041812513849524) (lf 738671705165299724) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 29140078338053) (lf 13690830883) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819292319) (lf 7895990184446622285868) (lf 12819292319) (lf 12819292319)) (node (lf 778327) (lf 1130531059349127182) (lf 778327) (lf 778327)) (node (lf 3547567) (lf 1098979473678565390) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 1062950678270148646) (lf 13221568645)) (node (lf 91276186993368266130636814) (lf 7896026204447548293148) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119310502125765) (lf 9298113871936450363438) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789388489) (lf 138003206307928) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95668115988614) (lf 10940022812) (lf 95668115988614) (lf 95668115988614)) (node (lf 11363716799950764785684) (lf 7896017198347805163550) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 102762974726248130400518164) (lf 131954281152576) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584211053) (lf 8707538817509052563464) (lf 7584211053) (lf 7584211053))) (node (node (lf 153937533648904) (lf 13087653934) (lf 153937533648904) (lf 153937533648904)) (node (lf 2056381) (lf 954862082686615592) (lf 2056381) (lf 2056381)) (node (lf 123159866671304) (lf 138001058430984) (lf 123159866671304) (lf 123159866671304)) (node (lf 135805928259766) (lf 1107975676205760524) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 88859811084653856798556166) (lf 14362632278) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953526449) (lf 7822284272944942678060) (lf 12953526449) (lf 12953526449)) (node (lf 1990885) (lf 1130537656821645332) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 7969786154746709934100) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 8781623053369664536624) (lf 11208302727)) (node (lf 8781442908838841073806) (lf 9298077833243826683932) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1663051) (lf 8265042163909842763828) (lf 1663051) (lf 1663051)) (node (lf 68726792478797) (lf 1130534361507938372) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161191059) (lf 864777994370547742) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 7822320294045380313118) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834291348) (lf 131954818023496) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507057856689) (lf 7969786148149640167432) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 990895282651873428) (lf 864791194952532022) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389140541) (lf 1135012667535654952) (lf 8389140541) (lf 8389140541)) (node (lf 1826971) (lf 90170355646476) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 1108015258624950284) (lf 2072701) (lf 2072701))) (node (node (lf 57727112241161) (lf 1135023667417153620) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 117659287601196) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 1130522264732368932) (lf 7047258181) (lf 7047258181)) (node (lf 3457321) (lf 7969786155846221561878) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4899282953) (lf 3408249) (lf 1044953873154637912) (lf 4899282953)) (node (lf 62125695672361) (lf 819741997224230942) (lf 62125695672361) (lf 62125695672361)) (node (lf 129756131049668) (lf 9298167918430513791028) (lf 129756131049668) (lf 129756131049668)) (node (lf 130307900154029) (lf 1071984265065775208) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136283269) (lf 100066497314856) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505339063) (lf 7896161313535881281566) (lf 135802505339063) (lf 135802505339063)) (node (lf 118211661586583) (lf 8855401037858544992332) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852679221) (lf 8560262102494514708488) (lf 7852679221) (lf 7852679221))) (node (node (lf 15033680028) (lf 1008911880586788928) (lf 15033680028) (lf 15033680028)) (node (lf 16980091037) (lf 15033172008) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 129752774836236) (lf 6241755165) (lf 6241755165)) (node (lf 16175079617) (lf 7969732108252646506510) (lf 16175079617) (lf 16175079617))) (node (node (lf 15772016811) (lf 810733698323644444) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 100067235512366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 1130522264866586662) (lf 16443547813) (lf 16443547813)) (node (lf 3359035) (lf 8560036937906308562980) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 9076689887159191650340) (lf 7158066364012550996100)) (node (lf 846773498580123812) (lf 7822203199355556839452) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 48933166964745) (lf 7822338317239982850094) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 1130531061630828592) (lf 16040911015) (lf 16040911015))) (node (node (lf 5167751181) (lf 112161125400643) (lf 9076843028238220197958) (lf 5167751181)) (node (lf 12282405043) (lf 7379481342685233922078) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 9298167919530025418806) (lf 16309182611) (lf 16309182611)) (node (lf 7449960495) (lf 6493893499862860808200) (lf 7449960495) (lf 7449960495))) (node (node (lf 819742003734659206) (lf 13087637548) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516157) (lf 900815587817930792) (lf 516157) (lf 516157)) (node (lf 6510288981) (lf 85221278056456) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 101165136265228) (lf 2023543) (lf 2023543))) (node (node (lf 88255274414894044026257412) (lf 954875284275494988) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702576) (lf 7527082324569524437036) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101321375) (lf 1130534357884059662) (lf 15101321375) (lf 15101321375)) (node (lf 3375385) (lf 9076770939857856561166) (lf 3375385) (lf 3375385)))) (node (node (node (lf 882795696851320965) (lf 3539291) (lf 9076861025044543668262) (lf 882795696851320965)) (node (lf 105015240155303) (lf 105563585773596) (lf 105015240155303) (lf 105015240155303)) (node (lf 119310502125705) (lf 8855446057362144362542) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957033582792) (lf 138004682702958) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 122893) (lf 954848888547205148) (lf 122893) (lf 122893)) (node (lf 134702322573477) (lf 7527091324072197799966) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007239381) (lf 9298113881832055013440) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584210993) (lf 7231862342004387381256) (lf 7584210993) (lf 7584210993))) (node (node (lf 221195) (lf 1008901980485607470) (lf 221195) (lf 221195)) (node (lf 2056383) (lf 900819985864507432) (lf 2056383) (lf 2056383)) (node (lf 778323) (lf 1130522262853320712) (lf 778323) (lf 778323)) (node (lf 1112522164304265398) (lf 891809487940616204) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 127005875364007) (lf 15033172035) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 7527172396562072010796) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1130533258909286422) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 9002983966861419020308) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 8781695110963702595632) (lf 13355835527)) (node (lf 1450033) (lf 131951865233436) (lf 1450033) (lf 1450033)) (node (lf 1053954476615417994) (lf 7822338320538517733428) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930605) (lf 1130531063107223622) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1220629) (lf 10940039198) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 9298059819944828796958) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 8265105225299742343240) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913395) (lf 891813890416492552) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960982613777399822) (lf 1008913531129298998) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094009373) (lf 963880277192015912) (lf 4094009373) (lf 4094009373)) (node (lf 2056395) (lf 96767425511436) (lf 2056395) (lf 2056395)) (node (lf 1711436585126035516) (lf 7969660050658608447502) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 57727649128457) (lf 1135039058432458864) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377215173) (lf 8265096202707324796972) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 1130533259848810532) (lf 7315693605) (lf 7315693605)) (node (lf 3457325) (lf 1044936278686892054) (lf 3457325) (lf 3457325)))) (node (node (node (lf 109960357789828) (lf 3187075) (lf 1062977067757174888) (lf 109960357789828)) (node (lf 4362477609) (lf 954849988058611742) (lf 4362477609) (lf 4362477609)) (node (lf 630857) (lf 8265042165009354391606) (lf 630857) (lf 630857)) (node (lf 139104396091565) (lf 1130534364192292972) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 954862087049461892) (lf 112161125400616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 100617327796375) (lf 8855401012569777553438) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068439) (lf 117661971955796) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389566517) (lf 8707908112678497615880) (lf 8389566517) (lf 8389566517))) (node (node (lf 15033958556) (lf 1135012670153392192) (lf 15033958556) (lf 15033958556)) (node (lf 4362592287) (lf 1080980466318344232) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 134150821412876) (lf 16980386013) (lf 16980386013)) (node (lf 138554573062336) (lf 9076536752677232869390) (lf 138554573062336) (lf 138554573062336))) (node (node (lf 24741897609229) (lf 10469310492) (lf 24741897609229) (lf 24741897609229)) (node (lf 127007083520135) (lf 8855256906177794457646) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449944167) (lf 1130533259983028262) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 7305703376888051138596) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p33665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x185c21c92418bd618f291fc6db0c7d48f626582cd0e3148ee1dd817ca47310e431c523785f6072a91ac3bd004e0f52914c3c5245148ce36a863aa4631b943b08712a45f07dc1a6460f830a183c17381b8a45300ec914522d830a18440dc522b8c32131a914c44307d9489e11580b8a44b207c90681b6a4470efc30684db07ed48862068080a43f1114040521d800a00542fa84c107d9486e1da921985fa0c6a90bc5ad0a6548562d68534a427204440d5211859a03fa907c3b50635483642087d0a417186c88492098b8a1aaa903c81910b546be34685c50e2515461de85e1094e0f52285c3c7087646ba284c5090aa2142a902c065227d480e24a8506a4031b942fa85cea3ff12a41ea51fd8bea13048d8484f878a213a8fdc3b502e947e630684e107ed0c46310805908110c3e1878339062147de2f4863ca3eb0024002811ea3e700140904403878e100a8f8c44901010b7e02f840685b70b7c19882daa2570194895471d89e2100a093c35706a20d4c5d44123824e0044091471781a603e234ac71d0b6e1c5a348c6950b6a1a428f7c57d08f947b62ba809f231e199c108888b91161f7e43887dea3d712f42b151e98dca17d438a51e7872a0c228f2c5cd003d3e5e06981209ea33d247a587471ea13e4e7c88f930e8e3e5a8f1c489090633b28f0c09f14a5066e0c1802b0412066a8efc6e52211477606980fea3b703d416c473d8ea21df239cc7390b7e1cf28c4c3912311476605981f1044d1ff644e832d101a1ff28ebc2ed112e1fd643d87f4a3ab125c3785181a302410a8e9c18f03e2007a8e8c0130b9d473e30883f5877e0fd2845d08b0e8e41f28e6c3bf00a20fda8e5c29f069947263a19076a38f00ec07d51c5831a187c2e751c38c3e015c0e447e590e61f928e0c633036e46fe357885a904b206441248919122224c4145175802245d28dec433083234f28ddc1ef04a546e607491b78dfa36da8dac4af23672224416c87b105946c61e28445235f00dc1f646eb8b9e1d4c3758562a35b184c31d51ab865a200444987f6910b0df41d04791910a1e448d4c8450b4d469e44488798e961e4e3c98878a34b0d5c3ad43d3877a0f4a1f9c3bf07e5206643f8818a347153c2b08474a343060c0cd519f80aa01ea8cdc753233546761de85d7084a0f4a8cdc6e70ac546660f7808b015d465e06980faa31b46342d351958b060f6423a5193827a0e14084815ca2d70df48b551918e161c142e747698e4a1da28c7c3610cce1d7a8c6c3a5231721244258808a31307bc1448258a30f139c080c8350f7103f607e80090201020e0c580350bee0b2c0d6408181060014040478b80760fa23c4c0030f161e228c2c76f230742fc42147a390f61e8a8c0d0410e8a412a8bfc5d90335131e0c682f9039512ee25d84c70ac545f60c68619039145ee0458249015d45e62f4863aa2ef05840909175802e02c28b9c2a7069945c62c18478a2df0a7c185516982c245a4057516d807603fa8b5c357074945a600b8120a2cf0f140c5803d003d459624a85629b3f07bc10f486790fe219a6cecd9f1b3a158a8b1c7c310b945862fc803d07d5205642088148f8722043e1515f82c202d239dc6e50e7545761568318a2b7185c8a9515981aa0d328a7c03905a603fa3e4c161229d1e3e3c787c88123051c0485157847e08ec1a65155811a02c2202c3c70809454e1e38406a28f18743128254a27f0f1c8a347b5a27e1ed28a8c69704b1453e058914d802e047a8a5c6470d5145261dc8fd4a28f189420351458c46072a8a1c0d9023d4506069811ea27f224c421513d81e603b400f513b8b06133a89cc62108170f1c2055137878e189420551358d0211da899c16f15d1218e4398862a26305c4574512f8dca1c4a896c57d08e920464408810a25718940e551298f5621123eec8870fb9449e8658844906f212c41b48358f2620d2892c81510821f1a891c58908f544861b390fea23f1fbc43d87aca23b2044440885ca237050c0a380b0a17716c485d885ea2331bfc1ae875ca22f01cc75d51158c361aa2889c1ef04a919062d987368c7f18fc2d98640a22316fc2e286a8a21f16cc2da86a8a21b1e54446510b8ca643fa884c61b0e6d441e07b83e509ad436e1af90daa20b42fc44150f386b643ca881c31306820972880c18f03220d3287ed0fd074543fe0f78224a1fb1e6c3b750fb88ba158a87cc75106ea1a243b350f7800e02c287ac05b016143ce2bc86ff0eb943461bd90d0a1e3434c1d150ef90061eae44387aaa1db434c1d050eb86da087a874c35706a62f1a873c8030fdb221c3f650e587920f2c2b150e38a26123c25950e18342089a86fc2850749437606f86f309a1436e2bc865f0ebd436614f90d694970d5c1aa8a4aa1af07bc1b6834ca1ab04ec2bc814ea1a7432c40150d185360bb2867c5790eb9213e2fa83ec8f971f04357c87f0f951ab63cd83a6816f1ab42de86ae816b02d400780b690170e843cbc79710151e1e3c3884f0b611f8e43887e28fc3224c3f050cd892a1342865c8871109432602980b0a18f04f4142837f074a057c862c8012187224c3da50c191361ef642587bca17f224c44850bd86da088285dc87f109d42e61d2879b9122224c40047958f2a1ec21d4c7ab110e1e6a1d3c3a9063e0e9a85bc13d0b2a0dfc0ae50b588b611ca859c37b074d) (ReplayFast.packedGroup 6 0x2fc7974fad817e3cbc21f8f2c9e6f3cc40408f370e8e1d1428792dd1f5a3f2c2258faf203d3eb61da831b05c218140248059087601e40198fad25c2203c35792ed837602fc11582351f9e3cd279bc74500aa4aa4004812525ba0bf405f8f36a5bb4aec3a3900f25ba4062908c46723393df601684690aa20f449088f7ca5d74aa47858021006611a47ac84a907a24ba64078819239d4b9e3d8831aa5cb168c0bb52e387760a5a7e7c3b70da60a527e6cfcd23923f3a792c0bf1e494b8640692e09f930b342664f31817e3cc27d6cfc9025a3eb2970d1c11e2d4b7e2bd84cea03b143c3a3844b1efa48f40968f589f5f407491e812d1f5d4b763109262a42f0ee40bf521387aa128c90b500da0263ca4909900ca5b703bc06e51c1805a470296cc5e107a92af6086810b15794b5e26183eca5ab08b40db52d3865e0c4a968c6150c794b3e02c807aa59b0a8406e52cb80ae01f2964c61524c54b1e8098ff303aa3fea962c5832587133c2ac8474a42700b48e0860324254b0602b8886a57f132c42752bd80b2101295dd01b0e8a404a95cc45d0121374e6e98dd50ac5440e1ca9102a4e311a41e95249818a02fc7935225817e3cb2900d11d23d947fe8f685d7005e217440883d4a3f3180c1fa51ed8bae18ca8f5d20d24594726372929aa38311a48ce48939126473a8bfc5f107d545a6367863e860f0c1c7bf5107a2224a6a449c8210fa606da443c2431103187c0e444098c4a102243fc05322a521ee30291c090e7186c8f548718c124892436c6090d45215e1b091ec90ab016c8b447c980b61f22429c05300f1212e35c92709093179c9244841878a480241fc05123f120f63a091c89077060c8bf47698b2e1da2417c583220d053e09d814e82b704f40ad415f827a057a0cfc183033d06760c1819c82a304ec0a8414b8276052a0a6c13b02990f3e1de83ce87a30ef41e843d7877a0f5a0aec13d02b906ee0c281ba87ef0efc1fb41b7830a06da0dac18503690fe61df83f8901b10a48ff47bf901a1efa3d9c80d0f651e9e40687a6904f212c4244823909620ba3d2c84b0f49116642084588f1b21043c6481f9082207a3ebc8710fad1e76438879c8fdf21ec3f747d9910e1f623ccc8870f311f9e44987e68113224c04447f391261fca3c2c86d0f091fee4398826853b220414e400390fe000a2d8c8570b611fe642a85b08fd3214c2d84545907e15123f3c83b0a891f6641e854488b3208c22c432d8ff60cb23ccc7f906590a763f3829c8f0b1fa414e41ed8fb207b2044c7990111000e3c280028f1b1e3400151af8ec217bc8d752b78c3a100a930c04b24c148b6028922c85bf0f1c16f51d58ea647520cdc5df0335473e02891ce8f170f143c544c780c2131a8bdc05d22f503760a280dc8de31d4c37841f9831e07e20e4c18d0391071e0c681c688bf0f2422f41578282055a0d7c18b035d06b60c581ac8353062c0d441ab831606aa0e2c18d03890fa61e283e887df0f141f746518eaa1942204c3c708110aae0c882aa89430f2c25041a78316069a0b5c14302d51d9e3a88766a19f0d8c86743eb878a0faa1f3c3c507cd0c1e0308306a4570184915525180ba49428b0c3c522c143e62c490f8a56b012c0288f6ca5671254281473b8b5e1a8a280c5010c420bf439d521189464842958c2c1069908a602b818d04820722111c223066608a2957c05922a547fe01791fea38307548e052ad8c3a454a188c43f078e13c41885213a4260fd2955c05700f14aa602a8078a3870a5414b87b1872a4362127c7b1065a212c3fd41cb80ae06348e1861f0496093c0e552a7806e01e23ffc057246d1f4e3ff87d2a54b0edc18e52a3873205f2950c45d08f1072e0e582f385e60d3294fc3b902f94a7603c800701654a6e30d8734a383061411786bd238146fe8df8632a28b04940048078860f06341839144a2ef01548bb50f7a1ee01e2903d2070c654a6622a9152a52f0bec18d5295811602ca949c18d039607241799156a46f063491b521589e6485238ec6210e394a46422882b910e20aa8ffc3bd0bae47fa944d0ef073d48261df9288a3d7482439a44c9899247aa1eac3bd07a906e60c281b8a51f0dc41a6528d85f20c6a912c18524c208d491252318bde48c2945c6e50e6d44ae0c6912aa51313741fb5287a40a0c3a942c2cd25070ee418e512b85f244aa940c05f081549fe2eb85ff0d7a18ca90cc3b9243148f637285f5247948de3119236a4fb19242b1527b87b214ca27dc065226d13d627d84f490b31f4c2d887ff10b1214635185b110d2220442852798b06134293bc15924eb0524939c39d02e92186440886090d721cc4355271840a17742369252a45317ac914526f82c20482936c03700f548a626192288fef224c3fb832ca4d70ed414b52398c2e48e2934c3b90635499e2de863aa4cb0db416e52638dca1cd2930c60907e9497e019807a880f0f1c30b8441080d49760c6912a89af131429b44d389a6152426b43ed878a0fb292dc03300f1496630a863aa4af15642a98502a4ab0d041295241888e4902929c6430cd54946120917ca49f17042e1801ea3f30efc17391f9245a4836906881ea47317ac91c44f589ea158a926c22b0165483e170920ea4971d843bd430586020c141a652498dae18ea923c88110a216c2919c5e7246549160c681caa487)) (q (ReplayFast.packedGroup 6 0x166c3b7534da08a1d8482442b986b2065415c534b8be606aa984c0df26114d262ba875e8ffb1c9c14d87fd0ed9450617c80612281469e39291a7219d4d1e3a592ef0ed945460519150a68b17cc0d453438d3a1daa9a0c29b05694cfe0d4933d8bee17cc3b352e18b264b8299dc62f20a521e63928879108d463e2ba918ea6730c9415b53378a7e12ca99ac82d09654cce0de91e68ce319ec33885cea6630e04988c59726214cbe1c0876ca65b223c979532b86ba1c0c3ae44e7906e139a448c48f0a261c9425988910ed94ca634e876ea64f0a7c16c53258aa611e2991c62f20854c8623184aea63f17c41f650eda1da1d7298ec59b25d14b662b8874b25b21d7298dc3a12633434c3af53178ab211e298ac1b105d540b60e7902c90631ecc41853138f2e21f2988c7250ed94c3e10f85f303594c3624a8504a6171c043a553098de60b62983c1b305d54c1606f82daa6071bf437f8c52a6030e343b692ffa182057a97ec62108054bee85f876ca5f3038c0a752f7a196446297ac5710dfa1d72979c6fd219d4bc63a592ef8f26225a976c39104b112e625c8562a5d71cbc3b652e9870e4b86393876ca5bb06c412a52d98f26222241bc83711354b5e2fb81a8a57f22243c9874ea577117c2b152b58072069a949c103251f1c7c18652718bda06a2937c06308093f0e2f28fc2a4c317b401a81aaa4a31c64389829f251d493602d926ea49318142ec86c70c65489602f92aca43712b496c488180ba2202909c5ed235945768ae819ca15f17e485750a180724282907c6e9055548262fc803d1e69481e01c85f705a606b2900c43725ad47262ec8fc2a38717e401e83eea27317142da8718a26f17642ff86bd1eea3f0a858c2cb035942be01e83ec89df13bc2768562a04b17fc35d9024a15700ec95f50a18bda426616481ac9eaf17941e94f078bca49c203ec07d1e0e03247ab465188b61942843c29f061941960329292887b185c21e863ca07f18940e450278d8e10643195025a40e0fd27e7c3d3223a18ca7e1c02b040246827d1c449006a467a7bdc36d21fd3dde2f681aa9eeb1f0c42e863280fb01f47ab4f7389ba105c1fb4f71806a01ea7b0c035044501f603e80cb20c93d6630c85ed1e6b49140e481ad0f6206aa796c5f9035901f603e8f2d1f453cc62fc81aa9e5f01642034f17806a069a406c05922b501f60298f3100a601e4406903f0102103403e8021006a00cc8128fc30bca07448578449088242ac85084a925d20f52406c05304824a7203ec053101a3c5c84c8037088a01f278bc80d0102103421f8449214242bc3018f2e901b014c8558f351f8620348579251207e3d6484c802f0952214c0038035204a17940408053081a11041ea8f1721413d6601b844700f920368558053210e2034798d2a72131203679a8fc31eae00a479884290952175c406885323fe205c01a86b30f1e40948d083b703f60a5a79ac05324b53cc62fe8605045240fa78bcf17101d3cbe7ab886d0d761b1c8589065048e3f3c8434f2d817e3d5a23ec03500f111de23b854b08f9224e3088051045e224a78bc61100a21abc92681b69e171a0436e488184a22202436d20123811cee1cb830c860f21b402b873b060e44dc7ba417b877605ea183c73b10da015c040840d00f20024010803700663dcc7858f5908d2032c7b788871ef6182478b8f7908923ddc25483d1101e20641f98f2b09b60c1c7b04f178c124704407881907ea013c7b08f1702493cae02792089e2f0be47b8473b90da015c040840d1e6211242208619088e072411580bf2492496c03c8f2d1e563cbc79a8f170042182493084a910362074408886b07a20f54241873a9f6313747e34f319e6221b402b8fb100960fc4040840d0c060fd440d8811017e01e4010803708963cac2eb9212a03f169c3ec8844a03b034c8b650078d8e1aec8035019853e0b5280bc44b201b00dc9554fcb8c4607227d8c0811f9621b402b80811f6201e27e8c2a723a93f360fb85ce9f6300dc89b844a9f5f08c43514f7f89960fba79bc5bd0d153cd602b88871e6921b64368f371ede032c7854f7d8b4605f279bc86d24913cce88791ac8d93184c2f386c90c753c962f3863a90db0204206886d1eda3cdc7ba92b50c223c947bb8449088a3de47b98f3308d23c2a792c0811e6e3dd4308840d1ee23c942238f7325d63d8426e83f7103620440968f59006601e478580111ef93c967b88f790e8a3c947bf901d1ec13cde21f844100b23ddc7bc874522723dfa799cf710bae473c4108fcd0fa618bc90781b89e4b3dc43a2921b1efd21b6792808110da11247d78081088e103479b91cf103a1fec05f8f2b1f621acc36b85270916119c7994fb19ab2355c79483b50636470c18e4f3781021104912486d9e6e21b47924fad894600bc1ea486d810221b42068fb11f593f3640e87fb103620441e7848b0946168c2994fb3872e05f27d8c3b50096473c41087d30c220c6c17092ec9f5b10340259011088a4032436c081081a473c41087d3103a21ac1f8850f089600dc9548f310c22012c3a2874710da0ed418d831d05c20a7c0dd822b046a0a441b68fad025a3ec41668fcf204d3ec67d882dd23923eca7d6cfcd1fa121b63a392bb1f8e406426e91c9202e08d435d886d1a12190c36c90149e6f3c940408f371f593f2e21f92249f5f) (ReplayFast.packedGroup 6 0x1dc7078d5f068e0cf406086130c32185c12a8e130fca34c422491a308d2103c5ac40c19abe030401981a88183357c06080350351030603b806d0bce00fc22486390daa01b203bc06d0bce00f401b803b1b8e34c46d480c100ee110c1fc86d50c711f1e69880c91abd0fe66d48d31028617f430c86171bd2384c022812b1b761f1c26c91f505c248b43e8881f07f11f960a381430176246a3e3c14502860482060c1cf1c1637a491586191b7603040968e188183110c31e406d916603046af806d1c1e00dc0d4c0c91a61025e0958dba80ef00dc698803b012e36a2036c0c11abe38844598335068e08942b0854f079a1774236847b00ee08246e38035007234c46d4806d012f04c470c406d807236a41e681410a9e157403681a90bee389c26a84ad18be038c527406d806a34c40d2806d085a105470e843d1c2501b601c8da9006a34c41de802102820f4c40787c713062d64523806d012e34e23e3c0391b5200d469881450282050c0958dbb1c1647d409083150a5e05e203bc54f0ac20f3423d80c11abe388423688b3066a0d1c11280770072382c3e38da90596247c5cf47c79b520f342a7855d1c4e135442540778a9e15841e6847b0182357c710846d0bba22cc0108335068e08946e382871a6200fc705807701ee0b345e587671726389a03bc46d02862a442ee814101fa128c1eb88170f1e066c03b81cf177e37a48a08dbb021604bc5e6852d1c310a1e6e38141141a00840198da901c605040cf87c7102a0a1c1eb40c1818235dc05e911b1b310a1e0728a0c81830cd41a3822511660a1c06080cb004215842a78d1f006e00d4019847b1ad237746ab8d491ae6184c3f293a11aa611248fb4d539aa635a42a7855d1ade133c2548bca8fcb354c6ab8d69066a153c1a1855d1afe0b7426a87e49a93076c41d87c7102a4842060c0c7223603046a84d3981c2000a5c9c6fd17a5247e0a080e31419212e2568bca8fcb12b41588ba2850f0d1c19e8287223609623e7c2f923e91f162b583218b2a0c82143c7c5050e051c0a180bd0f9e02bc69147cf818e1f161438335068e089445987cf1a7237746ab8d1f03b20cd41a38225028e050c96a8b08850f0cd41a3822511661f3c69c8ddd1096355c14381db039a35cc8be8d5a850f177c35c80210282050c8d087c50fca247c6a8823124e60a1a425c54f0ac222cc01b847b066a0d1c11287cf1a7237740a381431a922e4c0cd87c510c6212c05e80af1b252e4e01b81470286373c2368b93046202bc6c34d49806e35249cd8dce9a9300dc0ed81cd179211b4726917d1be134e66ee85610a9e35ec6f08e011a9200dc23d8e5508da2c3c0ed81cd1a7138060638d7a8f9f22cc19a8347044a15840a2854f028e459c01a847b0f9e39546bd8d4908da081458781d303be34e6700917d1ced1f3e2a78561028e05148b3847b116600d419a8347044a190c35c8d391a3e1f3c6ad81c90bfa18646b981df272d1f3e0e987ce9a73081469c939b88da2f223e7c22f0c1601140db87cf10d61a8a96ac231017235426eecddd273635da6eec201040a37726fec22f1b39247e0a381430171246e05c8d8a91670cd41a382250ac2153c48f8e211abe22cc23c8dc7041211ac96a48b39abe388419a8347044a15840a281410a9e051c0c59167003e11ec707846d1236026c459491f9bfa15840a2854f028e247c10182051aae062c8b3801f08f64e844ce491f866a0d1c112891ea73b0dfc1d152d5828a051c48c891b003d247e0a28147123e247400f4e519ca2111c96a81cd03b234b296acdc303a634a2728ce5103b607546e14e519bb207346fc4dfd866a0d1c112939d028a051c6bb8dfd1ca2007c0c58ddd0402489e0e688f49cc3027448c4e51866a0d1c112939d1bfa35dc0a38143078a0f1c7288e61005a184402892d51bba08042f281cd2342489c3e052d58b7206aa913c6af25aa06dc9138d98a73b15840a2854f028e063400f83c50b7211ec9ce8d77273e06ac6ee539f828208049cf539d8a9e15841e2847b27464e727bac1db1eea20ea9d1c54f0ac20f1423d820312364e8623584671ad134e60638d38a73b16e40a0939d040a4e7e48d809d114d4e760d58d56a737080c6ab5397828e05148b38d69006a00e468f8d53085a47fc2568d7f0bee4e5c6b253998c4a01949045397859606a2050c0a102a119e633786790b9d4e561e583c70a094e4e2f885ef09994e46878875ea71f1fd4402538d8eaa19342b1538b8ada4be29c4c1130232007a9c3c67d0b12125429683d926e2133485a9190a70b142428684950a6d4e0e24a852d099d096e169825aa70307d412c537f8e0e1c342e7537d8b264b848c185a6a6f716fc2d98718a6f31154226861708154dde2b6936ca5c30e1c97053758ada4db489485a6a6e7055c8558476a6e318d49b7c3fb08951ed62ac85530a0d0c860af82138f6a169a107c2130642083a9b6c35f013605429b5c3930f014da620784271dbd3fe6762902303ae3fe29b3c05f0a19096e2fb81ae84af096c19d8256a6cb19f423953638e3e0c2a985c76d25de4c2a9b0c56f0fb14d7e1d0935d8f361db296ec7f705d6079c96e535b8dfe1c0466e52d7a0924b5c7fd53598d2e06c41c88254838f188c0e353578ad644629aac1e904ca215a9a9c49d01b94d4602e81c4a66b4cd4444534f871a))) (q (q (ReplayFast.packedGroup 6 0x10648124f738c06409a436c42510d93da61c593289eaf166c9804f3186b64be2795c1db226d04fe0278f72811304fc044478583121e1214ec189053907b60c381ec88b30f0422c40a186be0282707c59b1c1d37c61c38df09b530d8c6d44f0780623d5a73bc57126553956017921a9c9b00ec9004e398bda06b238ec3c70e3938ae84587410e8a41ea06ac2c101a9363e2fa8d8e9a3f0f1c68f4e27807a3cc2204c065081138863a8814106ee1d9c34186730ac6126c2e74e1d871a430c85f859b1c1e057438f81030a0d02862bb80a09c3315b41ad85270b4e44a49c54e1381e6055a707c38d0ed938061b185790f56432c0a79309219d37e62b880e506c6053a6f8c59725d537b62cb83810e4a4d741d34de986a609e41cf4de18ae64db2238c57708e137762c985a69ae316442b685a69adf35c46b785629bb3461c0ae4dcf8b32042c0ae4dcb8b4e460c3b64dc389ce1db26ddc35725e936a62bc81509b33136c7b44d938076132498f4471813a0542192c37b073d0bc623784710ac50bbe178832505dd035606a920e9b1f00ec7bf4d8b9d3a073474d4d879ede3e040e78e9e9aff14a4293851d19bd35ee30e86a89aef014481241b7a37e06da438c05110e135ce01885e52341359600a91d09abf011443d4d5b800a446a6a9c61b1aa5355e2eb83d29aa7191c36586aa817302e40d44d499c72077c7054d458ec2207e1db877a8daf00f469c40b98172317a2a7cd571a6902e66a885610a9e35146a985f31a72086c01e84750dae34b405c881e8daf1b5c9338d489a5b34b469a481f9aa2207a6a9cd451aa234d46a88d451aa621246ab4d539ab634d26a0c6d924d534a66a98d291a81356e6f681cf1b95355e71c81dd1b95354e6a98df9039e37626a9c1d703ba370a696ce3903ae37b2694cd2d03a234a2424c6191091354621e8d65123e02fc6c74d498dae179c3474d458282050c8fd4d3984364d2a698c03301f5348e2fb90b08f971f2c8d04d1f828a051c0c68065003d317e6bb8c5f0192351205cc2410171317e05f891f1b312e4e85881ad05921342523c59b02bd261e2e981d70c6502e60a3814300ba02e248fc0532235246e2bc83630ebd23ee86283a29167019481f484b8fbe201a40fc81f017e030c68f481f9a4603246a847e58282050c0ba47d18f66223c3af47cf8b364c7486091928f8f08b458441a98f8e06a43e780cd1a3d1f3e06581a88f8f06a40368053018a032c6a8443d8282050c21e41a980da357c0d480bf1b1506a602981a8880f00c42f284071f8510f61dc8174880f44941e9406d80da446c20380c51aa1101e065806c87f3186431d41798282050c0bc43f7843e1a421a1c141028605da12dc03904b50cf630986a8866b1b2c30d914a8623076c8e44097828a050401c80fa80ef191c8e2406d9c1601b403b8e1d028a050c04b811f05fa1d14715409780da36ec04b83350a1e0c440a281410a9e157407d8fc901f10cd66dd80771c3a01b43a28e2b025a36a491e87471c4d025e0368dbb012e00cc188c12d1b51025e6dd812f1a6101b603b8e1d1abe050c0368311066a384c30180971a6200dc01a8e0f1b8e104c0e88e0b1bd21ffc8e087cf1c56203c6dd8819009e13841fb409783ba075c6e38e0b1bd200e46d481430f9e025a19ac31100da01dc70e833d1a62077419a8dc7007236a219ec31100da386403b8e1d006a10fc6e381d1227e37a219ac1d71c1637a48958096862301dc70e806d062200846af85610282153c3e38037006a00cc7078dc71b5211d48e08469102e1e3c0ce80e313f90c462eb85d91c1e00f46e3406d80da3862158c145028e172c8f2406d80ee38746af806d068e051419a8147067a007c0c5818d0b76172410f8dc71bd200ac2ec860503a20d0c1fc83110c6621743e1819d056246c40d442b1898613046d482b11c4d0c462dd840d086610641f68d311c2613041888e270e8238aa1fcc06d00ee38740a38145067a007c2dd85c9066a0d1c0c5821f031a37a43028dc703a20d0c3168d5f035238740c58dc7031a37a40e8844511f50d0e6af85610a9e383c23a842510da1acc347433d80ee38746af85610a9e0f141e38e0f08ea10942348987025301e422740779abe01b42b081450a9e051c03b8129003e0f141e38e0f1c2611d4234840f130e0cf470c844903510cf61e28e0f0b8e179c2a7855d0a1e1b5434587611c4e1334253899e825304a470c8335068e062c10f85c900ee01b42f38d5f0ac2153c19e84750daa1a3a19ec18b1b8e0cd40a083432452110c6d483ed0982389c16e82b11152026c48a4129867a34c409484071c2504a620b833d1a62357c0c58dc7005601dc094880f07f23c1c70743f9850e4902094c18d1bd20144308814502862064795922307ee36ec71584d902520bf4705433d9abe062c6e3818d1bd20cd41a3821f0282073c47a809b11450a1e0a28147249d01de03b87c6818308d460e407780da01dc060833d1c32112470780351b8e17940198da9066a0d1c10f85e71abe05048d18469050e065421e8e13081e291c07285e70a9e15746648c4f09aa1c3c8fb85bd0d250cf670780351b8e17940198da9066a0d1c10f8d5f0282153c2ae850f0952133c8d18469050e026c52740c19abe06a403b8e0f018238640198da9095215742a784cf1abe468c2348b688183) (ReplayFast.packedGroup 6 0x172c4af890b22121c9c0398ee8a83b2a0c3e78b44a7db01d42948136817b02f43be522986c6507205ec3b9017946ce1b1857927d93c3610b834c970742fc6f840bd817a1df20e3d1b30eb1055674f80c91e1902f61b681c7286205540bb814128b2071414f8b83165201cc69b834d22f63b4c75080bd1d212e0e0bb836d28b2071414f814116ee09a4706834d22f62e0a0e2c1c500c248a45948bfd154e01cc0848eb0a8ab18ec1b6945497074ca47c241c7838e30b2195ce9f017e3a3a0e3d43102aa0db468781c7053e05b4195830d0c46072400a805d02d616845c18269287301cca1c432ba8620554687836d038e0a7c0b6814300c2044408d81c90b7e17042d98b8304d23834195834d23a6068407b945d8e260b5aa2dc27104d22e22a2cc05728ad071e0e392d5038a4d44030816b0b4248a45948bfd187201cc3978ee8a45351648ccd45f16ed13fe02a811e82ab50c4687945b053e0c2c184941b09fe2ca48cc817700e63b4c69b81551d22016c05e8ea0a333040c14f836d02da046c5108c3900e638043d0922889ff516c14f830928360db4a188d0f28ba2ddc1348e0d1da6518c8cc415586da0a7c0a093e9288a44041a6942728ce1cc4399811509fe474c2dc8154a8cf0db40908f9728320b640d1912ea8bb0a7c184816d02c2046ca0d945d04d251967698f8528c702ec79e545d86da0a7c5c1ca051706380444a944aa8b750c4a2e945b28b22ca403980cb1d21516ea2d8b2928bf01cc769545da862343ca2e945700aa014ca2f8bfd154e04247b280c51fa9517ea2c945f1f0951863938f56a8bf2ddc05493bd158951760b6945700aa014c0b585a128ba2ff461c8a21021a37c47b28fd5112a02f43d58da8a8bb5164a2dcc8f277a2ddaa2cc26916ed515e1b6925b00f2068416a8341043d468e2c391a2a8ab068c2f482d6a8a7185439b532d86c643543d9932ca8a351445fe43a99b520ea406753f583665142087c599071a37c408793f4a8a33274562944f871250caa26c83121c5512e1c59310a89316dc31d5447857a0d32a18c3bb2861506e1b6805500f20684a0d544586da068407882d4a86350c465a529d80a64a72a21c05502d551063fa82eea87f06a43d84e0b9c163e148bd834ca333382c7c2834d00b64662860c1ef04a6444c05186972182291a8a2c055228950f60df8254a8730a7c7698e0d28720c2418680571f9550e614f8143022e0444a1c543b80ae4912a1bc29921ad1a9683286a50d4e50dc8135439a4b60caaa1bc753275d50d67a08ed701763e2282ad05720a61ad482a54338d3a4d2c860d0c1269d50c61ce877ca85f165c7b4542da3ea4aa2a15c39921ad419633d9064a5274a4c09b542980ea14a409c54278b0e4682a12cef70db63b5aa11c59b232550862ba846b0ebd507e1bd83a2a83b435486793a981be4ea2a0dc03305a9506615080d305a9505e1ab875ca82b15043b654138e4e2ff2a08c1b1061d503e54c8de115f150360df91e6a8171c9c9a1423384661daaa04c61b0e7d501e3408222a80b4a24238540383260b5aa00c761044d34665f38de11a314ffe19d8226a7fb0d5423853fb8366078a9fcd21b11394fde1fe8508a7eb43040ae53f39c1e4a4c0ae51bf8a9246fa9f1c7ab04f24f8a9f8c19305b54fbe0c893b0a2a34d3c8a88a46a7db1d7c8868da8a7d7432c2bc875f0ca63dea992c54726494fa63aa81f306994f9e9948a46a697166c9a553e58d2e1b729e1d3c3187d4f8e40183a486570db41a682d50342474a119c32b04660baa9f0c38902bd4f7e0a282a121ad4f762bc836327b2053a9dcc0ad27714b6637e852325b14f6e0788156a7b3443486753d78fbe1eba9eac6f30eb94f4e1ec938282ab05542e787130b0e43929e8c2270db2087a9e7c0eb01e2007a933c58324cd4f361bf88fb1b9d4f2e1ec8476a3b70dbc8ed53c9a18a057a9e3c4ad23fd4f161b68341057a087a0aac36d05ae0b640d1815521ca173a9e1c0a91605025e16c82d7012e0d329e0c10d02694efe0f3834ca77b06cc81453bb86820ccc1a38fcca77302ac00f53b785461bc29dac2d705b200e40d553b38f4a20229d8c2a1003d4ebe1b690d722020a8c2e753ad8b060f648df84cc8fa30d842bc87d122814eae2c58156a7531bcc16e53a78f4604da9d2c27f04f22c5a9d1c255272e09629d0c45b08ba07e27e6d1011f9a0d329cfc26d04f22e629cdc1b103c54e5e02e9244a6e743bc1d3480b84f2202a9aec2a306994d2e054815ea693446c16e532b869a44040f985cea4930db49245329985a02a45785309a1ca474a980d0c5073d4be613f826d16514bae22a844b00b2102a96ac057038949ae1958238a4cf0f64239524f811607e2924c22124830aec1a6523d84da45aa914c51d026d125e24b84cca44707cc328521b8f2e0e8a900d0cf01be1bcc26951fb86fe057a8f2c3730449202e1ab918f10ae223c193880aa3a30e5c1a651c9820604da8dfc55908e5468e1b691a181ea055a8c3c65d2691460e13f83a6a28315e49b6513f83de42f289bd0db0af244349b6511b8682089a858c2bd044d1be637c9246a117088c11381ef052941ee0c9820e8e770a7c39d506586da0a2c0d1903f83de0882813c6a50d4e173a812c58b26e535de20c8d769a8b1b646a249878c0a261a7e4c1db24913f0e31290649eff)) (q (ReplayFast.packedGroup 6 0x502c2b980e51bc21ea43d690bf105a4cdc3b7406ba7ce08e41c981430e1a1c1c38787510de602f4156893b127e2e64619857301ca378429187a90f5a42fc3d1882d1db612cc2d0853f233205ac0518773187e09f403581e7064e4944a09876c8113160c239406b81360d7c2b980e51bc2148c3d787ad0f3a1f7c41680cf0422082c259802500e601ac32d819d0a8612443e080890005518e14f8c9ea81f039499653e7a7ce29729b1d36314714fd62d0811b02d54f9e58186f327b2343a9b1c727209634663108736960702f45ec4239a8da4f9c0f482650e1e02f41c5877327ea0a7c1c78d1913da503c58187a90d3a42fc3f082390ed606c49b153f5871634644f6940f16062b143d490bf1e853466a3193f50f52513c68c53e7a8da1c3c6198a211bc21ea48618aa7071a4f9aa36c0bd15322e643b9944f17cd51ae3118736a8d306c411b5463a89e29b2a2dc27104ca2f9a9ecd3d9228151669eb820aa49f493c1a6545797d2026c53754558ab61534267545181923a82a24c7a907164fd6861934aa5cf4b9c1328269162d4b9e5948275173146660818134a05b43bc1d14dd98b3237620e2c57327e902f68cc81c5017a1d441a192e7017a07140bf858d23320db481682950cfe1d9c9e1c2cd02ad40b605e81c527863b6633f87809d8f3b1c801902d1db14f0e0e280bd02fe16341b693c30ecd3b1e76381d703ba3fc2984c059089505960b2811702224c22a22c74909561d32a1cc57306aa4fd6072814ea5ab4fd45fe5199a5aa07148cc828b0f01466605e875106da0d0ca1c9101038a05fc2c6817d25aa0a5433f87670e1e1c1c3869449053e49448cc93e9288a07c407581c3002a170487281c902ca519a0e1d37f003e070c08b9466a89302f41b681c502fe163496a82950cfe1d9c387825f196a323c1d39431900a1e4ca185439838a05f41cb8c8f017a07140bf858d06da4b540be8399052a19fc12f8cb5074e20143c987670e1e50c6379941b8e4e1d2ca05c5231a014fd6619852324154be6029805704a54b5696a81c5017a0d0c0bf858d25f21d849e1c36d04460b4c0ab52f98b1a1d441b6876725f20d0410f836d057a055a97cc36d069a085c16b52d5867607140be936b017a0db433f8224a4171c9c3a550e383ae410a7c6d2f916a609a460541c5877207127a1c38328153c361b682bb1e193b1e75d81d11d8d3b6e6198a211872247e07290e2838b02f43a8836d038a0e440f782890ee60d0c86b91010f620a8c48f8b89168a1c9ca0e92d51e86442484286c72095247e05e836d038a0e44144877303de1d4476d819105463e3490592d504a2187c922801500c2247c0b580770a8e4f0c11052d586da0e44144875127be07bc8c493a30b8251aa905c1c507220a2405e836d0ee63e3490587511db60a8c0f781770b1a4b5430f9245002a4f0c110868500ed4f0e151836d03460afc03b8766a74f0db4a314f8d817a1d4476d819127be07bc1b6911304a63e34a3585c10b8e1aa296ac289286246240518f570e4e323a905c1ef0c323d0c9d14f8d83de444c7a190c128613d0e1b691ad0d92068c1104edb83de0db4439c1a906990076006801d01f5071605e81c516520e2c3b98b8928662a0c1c983bb16520e2c5c494331506050c34e945b06da482c14f93e925aa21cc64e904690e70a7c185946702c2046c4398edb1f1a02ec7a152d5853e5164a0d9466a4172ca45c4869d168a1c9c825920b208d07161dd81c4a3330db41a6821505a9250692d8033002203ea0e2c0bd038a0e4c3b993a712825164a2f4c9d8c3e1aaa4a0d3a7193a250414f830b28ce058408d8f8510e645ee8148235208d25064a09438993b4e9c8bd8c9d277a4b548cc4c9da74e45ec64e869d264702dc823517b97fa1c9c039904b1da61ce4a2b94690d4b168408c816a838b02f43a8836d07621dcc0bb93a70282071414f834d0d4a45eca248f8526464f0a352c29f28ce506ca2f41c5a74e514435293f520524b540e254498c325152a1fc61528921cdaa1bc09d02994e9e1348283187d43562b887589a930d8c238495f83be074c81a490b8d2e4d3a475d3a70f71239e1b190d4817b02f43be46a58f9e2a9a05ec3b10efa0ee44af80bd0512239c0c6817728b2050435281bf0f621de4832890b1a911a9605e895f02ee050414488e728b20db40d8925d11d61a942d986230c3e070430c918901461f24058800721fe509c3bc8681283a0fbc22785370a123d5ca1b8c978e4a325a352c141031a07bc92293a3002a1a943bc48eb82ee05041449459031a07bc4758a83158a01cc769828316061a949d187270c463ba2a1bc385148e1ee43fa838d021201cc1748d37286d3526a1f87530eaa173a69acd491a6950c6a188b0292bf02f40a1836d0512239c0c694590ef241944af829f037e1ec49f487530b9e242e48580731a6d257e05e828911ce51640a181ef28da257c12c546d96ee51640c693970b8207bc1b680731a6e4f7ca35d3b928c7068410f48e7877202f4144946311cd247e1b681a3043d239e0f78253222643043bc88e711d62a0c36786a5123e34b2860c38d218151a60299456a8c70ee4a3153eb86c64faaa31c0bd03de0a24129816128c6519e14f8308a8c702f414481ef04a602b4a2b814312be444aa18c2832645257e0f7836d0ef21b2c110818b0d4a) (q (ReplayFast.packedGroup 6 0x343c195885704960dbc14f82d901d603c48ed806b072205b40a080bd245e284404b836116fa09d4126925b25524cca126c1551c1a09341a64097853e0b5c0c592d9003e07d497f8096942302f4508808a84971de4035832b02820dbc1c88857273e092c0b686cf277e1bcc045829f06de516c2fb871101e20d8414f806b16fa09d494981bd04a201e40aa5293a8ce4aa4763424b853e1b9412591e096fb2df49499462a73f01ac1c893f306564f6c9cf53f3831e063412a53db8b9616e49dfc90b0e254e7e195816d00d60e441b788570de6022c14f92d9017a4e7c00380f101620b545bb803504ea05529cfc36f0282477c075801f03ea0d3497fcb7704ea3832949c88b1505022e14f80bd1532222c3cf88750116242c5ef852325261d2a96cc1bd2666016c12b522f853e16e49da48579a1e215c3bc4be9a092411482586c9245d2ec68228ffb04123cf2485c36f284d196e54c8bb10212358c045865a90af0cac0b680bd17b2215c9cf86cf12160a8c884941d04ea4b62485c16d06de01ac1c880bd17b2242c5f48c3925fd4e7e0b680bd17b201ac1c8939f06824efa485c361231e220c647890b15e14efe12a941d274609d430c862325b14e7e0b6836f05b203c497fc2d7017a2f649da941d1eee16dc2d982750e6e4b66824929fa09648be3a09042a2cb4d3c1c6859b25fd215e195816d06de02f45ec885705824594a0e82751e79485e0ee8ed290af215c1954e0b8bea11ea42bc0bd02da0dbc5ec806b07220504a0e82751c1a0d340f3885717d230e48ef825b1e7a3fec10490450daa410c05f81d11c1640a28efc2d528b606aa8b2c09f02ae162c5f44edb8be61a3232dced3285a3f52195c17f065602f490b865a96071d54917424b84960c2a195c17702860cac14f8b0300d60e441b292171db6297404d8e0d277d3b6e37993d914b9212e12491e68cb7515c79e432b9a1e0d94035839102ee2c0c90b832b00d6050c32d929f273e3b6c825465b8de6477c8b2904a86572c0c1b0806b02ee485c05e865b273e0cac76d92d91da6412c79e8a6301021ce44259363892a14b42c183d90999196e1b086f322ca4f6432d807325b23b4c8258a6301021ce43728737092a14b42d093630c4614140b08256921742fc4858385027a430c85f8a4705ca028c3fb81e704b14e7e04d8f3ca6bb045c088801ea69b308c0308252a5ab38ac84142e5870e166c70782e502b94a7e39c91090b42172c15191e105b20b5c0fa80390b9a09349cf5217960609d45bb51e18ea64d728b2cedb27b21c9c64f4edb8e4e28e232dc65b1715358e6b18b1704fa2e226b1c27505062f9a611c25904a6187c9224bcf8b064592508c6fd17bd212e6b18a11013a2f3a195c0731409022e0398b1680d73b6c0be8c23109616340a080bd127e0dc43a891e1053e0e5c148834d00d61d9c325815703f2003c045925b02ab0cac061815480d701ac611884b06e216349e14d138a46344a8f0c06b06363b6e1dc806a9ac7026c8f04cbb8dea1e1a61cc58b06de4f6a611c84b2652308a619d25b02ad308e94f806a9097485c035465ba7b22812320c6e50c821c4a035d46d0f0202f449f865b00d64fcc2c6875106de05046118b0318720a7c1cb9473069a30cc3b3893b0ca61b6433681f901164fd42998cbb06fa0d4ca3a884b1db532ee65d8cab0a46027c7a04c3380d64fcca3680bd127e2c0c1488c32906f20dc2714c39984601ac1b793f30b1a51b405e893f160607a43c0838b196a0d4ca3a8803100a1e8c61c87671ac61b6436a90492086055c0648747251f037c09c4c39991e51b405e93f3127e308c581838b196a51d4387943098671bcc2c6836f269a055c79e825b04123fea611c06b0cb651b43c080bd127e4fcc5cc8c0b070251d46f6880518721e4c61186f30e1e30cc96a8523053e0e5c08d928f0e95308e2c6836f0ece24ec36c8c23013e3cf276dc29f1db551b6a36865aa8eb0d4c1d254738e1e476aa38c9a3134a007aa37c5970e5e37c428a848f021a139aa36c16d00d54fce32d806b265305b43be465b82fa196c99480b507763e12445c59b071a4fca107d18f1116083aa31c88325e94fce86190bf27e5516e16a85f705b1504e23f8cd49db70e5ca094d6386de358c76d545980c604928e8c29f23a14e7e9c4816a9db71f7476d8798927f4e7c49f8c0aa8270b5c1a6819303ce0832196c7bd0659502e16b85f327694f9e1b092f4841f027c333820ea4a34e841a64be9990a1f3c573406b80d6297249dc589127524fe1368265177101ae035817e927719f43b3406b82762fa41b8806b017a4f9c616945b16060d7c04d81e91276494449f53bfa77e24faa01c89b0f7a373a9f8d0bf1c1d4f9e3b98be8a7af4f5c1084be997d2297299bc39d02fd4b9e1c083a497d305fc6168365027601ac05e92e717d2515c1af826503d224fc14c893b28c62fa40f483830fed24ee1af87a90fb6052c49d820a927f0d7c16b82d90326037c49f52e7985a0d9409d806b06c62c0c04d826503d245043d487af0fbe082c0c982d724a30a641c587f6a33301cc09c4233870642fc3f982330fed3b6e14c9403041524fea2c814a9277037c9f8465b817a4b9a2a1c5a102d501ae035817e8473434c867406b94ba4f9c38786f3047201aa248c4671e0d08e605e8bd90ee63434680869d0716) (ReplayFast.packedGroup 6 0x1654109815ca4830dfc9e442c385864902a6fc16101b95376a6e94df03a2077476454df9d7a075c7f954dda02640d40e78ee2a9b7175c6bb54d9a9b2536c0e881dd1d99536e76081d71fe953668108ef7039e40ea9a4c36d00764d22546c5ff0c652a265448a8ca1c740a48718ed2a9af168c0bf546780b60174a3354d584f229c27c8c35306ae24a25c8cf9117214ec61b78141153b44049d8834c951b2a341328a9c97232e44134826516152e465c882751639534e2df85b30e2551760c5819128b943b61ab90ec94e709b413f8a72a8bb17342dd945ca9a336ec1ab90f0a99f432c8c74a8984f209b454454cd94f209d454654cb87120c8267ac56b0ad2159c67a54c982ae007c2a480dca98f3f5c76b812b1f6d3e4613c826d04fe2c2205dcf911dc202ec7a454c5870242e498853459c4e4d1423b465b8e02196aa61c5771e61500e24a8e1ca18f1bcca014d1b86ae431a63bc5f70e2908461088d1b18ed084637f8210a98313747c346ed86061bb2868c37b21a143de02990f6a8f7001ca3d5307800e001405846ed81b21bb4155526b832a2d4a0d9c1b324d64c1aa5fc13b027a27b2977d2ef0e994eae1b993aa82b704240ad54bda5f201e2a5dc58706e6384aa5cc35b0ff9450e0309142a6970e2c9a54a6381c6298aa5bc5a1240550361ca940ca96b2e240ca8be684231bf463841eb86a20ada04ac1eb012a0842a59c39d02f9505601c821e90b30d441a98ba6836b061442c81b4846742fca0a8232a9630d5c3af5489a17e52242a092e88dd7188437554af8aea4462a56c35d0dfe1d6aa55c68123c9500e06f82b6855f0e34a019310841b1f743cc82af041952a69b98f30a94f0dd41a654a58bea1c62a51c5f30d15196e1ad865b253d02be00c8013015d5286046845ea93f005c00880b29a371c0468d53c18a3a4f02a4ec6e90e29447e1b1911e8ddf1bbc24e82aaa7e30a241c8836727e14efe1c693bea9370e5488950fd870243f224fc49f0de152663a982a90699525e2e185c90d51454686190bf22a152561a89486a9130a6ca44549384da50161aa940492f70a6c4bd4a6381ce298aa48d02d1e61523e1dc90468cb703a432d532384e24c8aa46cc2d0d3a34329f2c62927c9475e08691d6a9170a9418654898e4e08caa31d4631001521e1c083a2a90b2004a41d0bf26211ff639387fca62b430c85f8a47269e028c34b825c8ffb0e1c14d813d0b36383c7ab87fd112e028c0f387f5262a094aa40c6530de61d9aa3fc3b91e7951f630b85ce856b1bcc15a547b800a02ca9fac39727e90ba6372937b0e6d056e1c287f321860ba40ad81b10146094aa3cc279074d51de9c793a2a3af0e1c39791d71be1518e8618a46a8370774821540da18642fc445834122a14fc60f78d63112a1edc8a8487d8f4e21f43a642b583260ad29c7c7b3111e43ca868d38f21a132166428fb4a74715e4798538fa71e0e7a94fc35b0ae603a40a75293892a4a4a6b1c3630af2432c6b15151871a4542949c71f0a0d0bb614d8895112e1fb43fa8793056e0bb4096874aa23f35248869186a2171bfc9ec4f2d8b661c526b1d10b0ebd325e01e8f2c990b496c019801101f125ee1cf90e70569196e88f82b6849700240088078840f076c0ec8ee283ff0f2c1e284cc83871c9c64b406ba7e2200200ec01d00d61e0205ec647012f187c354406b817a007494981ff0282025c1b8875100d605f41cc91010b1a092c0e187670db21b2c0ab80f101d6081c12b8155037a496a0e1c06b003a05f41cc81ff0282025c1b8875104960a7c1a681f5160602f494991010b1a055c16680f101d6070c103865b12f5092e04b80bd003a01ac0be839903fe16341b8831b138232143b3825b0db21b2c1a093a30496055a642c0bd012e007494986f30e1e32d41d388050f26506c6474be986a6084232dd3f51bda27620ffc17f003b0ee400e408b800a03ea00ec1ff012e02f40359463003a05b46b183bb012e02f414f858d04b601ac1c8808a84b70dc4a0587668117025c1b8858d02ae02f4379876104b62ec4045401d8776007215ed19723bd007614f817706e20e441a18b030ea2440415e801d06e200349bf832d85b200e416b42bd853e06fca33830b02c2186c12b401d86e20a7c8ef801d28161d9c2c49478803b0a7c1b887510e1e1c1c386801d232e50347e6420782d243949dc41ff8776025c035839106e2518c05e8d631c1251dc2c6816d0cb651ec82487670ca6502c14c83410546055c79e82bd013e3fec10381ff065a1a0c642910917d1321612a93a307f2188c94f432d95ce32141c2832d284551ee05e809728c60eeca3b816d0cb616346b183710ec2055c12d8bb0a8ef02f4a318d63077651dc79e5479a3c63432a3bcbd901362972a39c59b071a0572a36c3710e1e16143b34a47871a291aa31c773012d515e1f280f7227550c601b8476a84f477c01a82d4a83b10347834cdb8a52148c66d53338c5e4ccc97a53db8b7e18ea9dfc3a3273f4314a1153338a461bf495f4097812e1df2982c3fb08a54bfe0fa92b8a5b31bcc98240978776025c3be5293a74a09361268bb8812f0ee404b522f81be055a5bec6970146095a508c52d092a215e1ec913a822f045c999432b8bde1a32126c27516a506960d282da812f025c3be424ba7e603c407593b92702095c0e0801e812f))))) (q (q (q (ReplayFast.packedGroup 6 0x36dc85085ed1ee2155419f83450ab611247d1925f25a21434029830d16be05ac59f8abd0e5e3702ab4c5ed1ee21d543a987510316119c5ac89010a62173c31a8778a8b717b43aa8751236d36b601695689a4f1c0cad387550ea2349c23384691b5a17b46bc91b78daa1a2a6dbcd211af234e40668d609b5b11a42338d67240e0fc47b8875121320b242f98e811b5a56ca693c7032b4e0fc47b88b5916d2349c8508dadab62113a693d5a70ea22dc437e8703240e3902381d5a71666349c3818b690ea22dc463b91b69a4f15342ad84d518ee36b2599c4691aa91c0ead387030ea61d443898337068a0b640d680351a4e03246aa4703866e15343a883450ab617cc2fb945b1b6a36dc26a846716d22dc43818b32ab73351c0ef8e22ab6f136c70352218bee4882adac7530c460bec39b55b396ca2d743818b30ab6300d4164824b01fd56beacd8e4e993b1d541218c9ca13300e484c55ad9b56481c71452218ea61d449039220ab5708bc58f55a38e86353a910d4550e253dc620692212b4645847b895a98836103c69d4f71a4421034ad191611ee234f42138e46ab4f157c2a68474ab47568c206863f0abe1534ad38e2708e9569e2af854d0d0211e2ad1d5a324423dc4ad2cd430836397aad1cf71244246f2ad0d59d22c1566672f840f1c9d565621784171cbd3976aca8423081e3972acace47082e392a7b8c40d2b2a3dc4acc41a786920cdc0d381ad0be60892acad5952b2610342198e4f22c25674acfd5932aed56762af854d0dae11e2abfc7531c96566cabf8e5aab371d047178c771cb15666aca8d3b0aaa0f1c0c5854d0eaa157c1a585f90dd6353c20690af2b26350c2178d3f0982565e3a08d4cab2b1094ac984271a8610347b85593831617b4a3e473f8ea6188439f53c79c7638bc7208dad0d824f1aac8c027242154063aa8753078e540237cc8610df219a2ac7c6c72ab156363a9958b8c461cd2ac3d5871bee31dc70295890e82381aac4c7532afd561e1e387550abe0d2c2aa854d03161d1470386eb0bee1d1c70255858ea63462ac1cc771a9956062178d3eaaff18842788734aafb39643a38e4a98ef1d4c3a882cb18ed55ee1dc873caaf3187472f5577819a387a76dc0c71c3d1b363668edaaaeb1d4c39a873709b20b848f5557382e2048a8f5d1eb239951f63aa8753078e51f2ab8c7550abe0d2c2aa854d1cb6391c1e386eaaadf16b439e556d8192359aab5ce3d0db23b6aab4c46d07a5559e26087129db71d543a8821b1db51cfe278873eaacb1d442d68778a8a71d4ca295563885e109472555618a0a1ce2aafc419084a391aaaec7550c3a1ac2aadc7451c6d556635d8e24aaaf186c35855558eaa1d4c0c583c50bf2173a71fc7551bde38bc302927f23da38fc3598d7a9c8b1d1472255538bea4332000c40f08ce17741fa800107a519ae35b8643041219aa0dbc605036d4c661c0856b2631554628f85671bb9553e22d8478a39b18448e6554d8062067aa5ac05724bd31d6a5a8c74aa9715ec2665549832a3feaaa3c5590a961332aa2c59d2619022e008808aaa8704241c28212aa8316040ab50cd8af614ac866527da7261a2c3aa927ca3af0a6c8eb5463a8c60e9a98cc3571bba486e90d884c84f70d5c13d865f263251d2a9fc39d29ad53dea7b94868ca319cc328553d8d061c2c3b3553b871a4c42a9cc351074554de2c885170b4d4cd673b8703266954d602e917caa670e2c6e554138902504aa1bc577286d54461aa9510a7170d6c9c5449f8552127a710c58d1c4122462cb8890a6170e04985552b87c2126400f54e786aa54aaa4cc14529313b0676094e6a30b164c8c285a6aa0b0f1c0c69504aa633bb42128ef694774df451d552f86c21d72a96c35f02a154461af9510aa5740b40a8552989860222a93c7ab1bf1532e05494caaa4b01843135523a21a463aa90c37f1b9d547e0308f96aa3b0db411283411c014f8605493e0aa3703140aa4e89819a032c74455018c4a173aa1ad4351d4703140668ea2a9f354048204413882a3bb42098ef69d9b53e477b81d51d9954661b88766aa2f164c997433986720cbc16b551581ae03ea216c18b0859544e2c6876685873b1c1618e1f1a66075c6f550e3a1c638329a8c05d26a154461b18bbca5b7002415080ef23bd3cae2198f2a8933126496d51d5854647528e8c14323a1543e33f946ca1c734dc0ef8e3a92bf257c871442186aa054220ac4212126105484d442d831e0882209c4131de51086210842d211954362b48567194d5336a6694d584fe5352973c35725cd542e2f98692aa13040c28454c986de4f3c9f794c8aa0f47b488e8d56aa0b189433c5351a6a23f2c8435503871a0c82a80cee103be41daa7fc5e90bda0b5aa7ec0cb1d2553ee2b3937ca9f3074c0ef903aa9ef1e6c99754f5870243b2a79d1270eb9208e4118808a9e315b42b48567149d4d2601e9348946f1c9c51b54ef9d22032c76954ed8ad24df2a75c8f504f223e2a74c37126fe1d9a6e5c5931b95539e800902b039e3b5a4afc95f29ce075476454e792be3b8a760d4e71d9a073476054e783b2074c7fa54e58b1611ca489c27904da244a96dc2a125b5538e2b5856d0ad2295a8eac70923a912fe07b8078897312fc25c532b86da4caa533c56b0ada159c53354e184ce3b1a9e4c03305b93dc602c8f708427) (ReplayFast.packedGroup 6 0x2404ad383f11ee21cac02086f91cea21843968e1f0d8a3334366844e90c3010473a8c9d1bf617747b891cf103635d44088dac8df30fc47b8872b2b4e2184666844f006a000437c8751016e443c0d582890ef5218639586f92b4e01043a886c1103e38f237cc72b00021be4396c75506920cfc35480b70c3e094a395c0010caa1b4c3958e1f018a365c4408dfb03a61b346a1472b80021b4c48086552b4e3dc43a885d70df21cac3968cf1103620446ab83cf005e031437e95ac8e5716bc6c681df1a4a36443ff80831b461d046d046f98caa220437c8deb03be1b3469746f98caa075c0ea86cd1a651ac6121861f0d6116be6cb8d8d03aa3622000c0011afa16bc0648d4a8b5f35f42af85550a9a156c36680bf1b39000648095a70b5e00044fe80411cea1aec67795a7120200044fe80410bc311a46bc40418eaa1d44a514001ab4e24041f885af1ee21d543a9854d0ea2156c0c580010be61a4c0208671131a267422784691ace426404184d51666360425689b280832404ad389070926195402084691ac2077c0ea8d671a4235740418623045336043a08d8280832404ad389070926175c1f88f71198e113c11483d310220102249cd750196387a114c5f3005e00b46aa90991acd01063048f7110360fd4020847c80031accad3890107e216bc7b887510dba08a42d980011cea35e423491c1198e204c22787fb006a122c0d585a3051e1df2000c9012b4e0fc47b885dd08ce331c4cb844b089e143c01a80010356206c0fd886124a508a635986091202569c1f883bf1ee21d543a98751031608a42ee84670c86331c4cb8cf1133a112c2e7850f0bee1784000881b10220f3c37c8d808003190c2ee8609077e00041fa83f3101e013c2cb88670f0e1a8c39584930716370a2f0c64308ce177430483bf1b5a203c409881910ce1e1c3fd83f30d461cac245838b0ad6372a114c9012b4e0fc47b88e751af211a48e08cc7101e113c40c872d239e366c1148dfe8b5f18247b887550ea6062c2f685e10b9e35944ce846708d2244435986d50db624dc0e4822b0b5e0fcc26c87252b1a01f22d7c467001a06b47b887530ea2206c40e881110d61a8c2d78b5d1d02481c3898fad16652d762338751139a3dc472a86fd166648d44d984bf1a8d24de7118349067e37fc12a822f126d24463aa87510d1635e22f0c5ed1ee21d543a987510c32244434589fd1bfe473c40d88111af200b423483d107a6128c2f087131d0127f623386b719dd24462f68f710eaa1d4c0c586b3121a119c23486d51af12406ad387550ea2240472785ed122246dc72949119202393c3aa89110d661adc19e8e569223240472785ed2b4e3dc43aa875303161c0c486ccef198e267431a85ce920b184c36786a8920319544808e112b36396c71789052b6a34ec0eb8df2920f1d543a885f304361a4a482c0832afa0edcab7490183be07547178d3b1be6015c91b88fc8d9b00d442946558caa1b346b5472d809647e2366c6550d9a36bc01c95a70e5a384469c8e5308d62d9a396c6550d9a36bc01c825f034e0b2471746cd8caa569c3aa87510d9a394c2f986931ad6086c0658e108d9b1954ad38f710d9a1c0c5ac46cd8caa1b3472786031ee20fc4227872d0b6617dc4808e5b120a55d46f9490581be1ffc9e349018caa1b34ad7472d8d9a1954727872d11fb566c72d472d8caa1b3472785d30eaa1d4c0c5872d0b9e188c30d8df31aee395a396c6552b4e2404381c46b1ad51b3632a95a71ee21d543a98751031617b45ad86cd0e06396c30a85cf1222240432e890c8e07062c7b886550bda1b341fc87270e4a47ac6f946cd8eaa1d4c31a89050b9d1956ad383bf1ee21d543a9875103161c0c01786cd0bba1cb42f6846716b22dc448088fd07a6173c40785fd0c26185431a8b6f0d6e195474287210f0d1cb63668703005e037cad38f710a9a156c39685f709aa241c908911d1b81241e73d8467095a2da2396c6cd0bba1c0c01795a7077e3dc43aa87530ea2062c48389fd08ce2dc448088fd07a62dbc32a85cf101e1adc2fe86af1cf21e1c8e2861b1bf639f4396922c93fb241c36695a708ce1b045b749078d9a1774381802f1ee21acc48386030c6621744089210920f1acc36685dd0ca61c0c01795a707e23dc41a4833708ce2d641e9844f102600d443181ab03f6494c73c86d304491b3636692210e06037c366945507e23dc4483862908962d7425484ad1ce1241e38180df0d9a5154ad38f71120d1b3638195a71ee22d7c69386cd120f27f46c084ad16ba241c6bc8e838eaa1d4c3a8818b0be635d42e786350d1527f606f83370a9a11a40ab8b6901ca27f2366d5a716be349c38186031f4611a44368b690d8e1aec2568e291d061b347404fa38e06569c5af8d270c063dc46c084ad16d2120c8ff4d278ea61d442fb871296bf1c0c06f95a71ee215342ad84d50bee2d7c693852d16b5349e6938db78e4a2dd2693c5f71ee21d543a88d270d26086c6db8d83019638b26dbc7532592563439a8e1f1bf6186c4498e789a4f39d4964807c96bf128c3aa87510c0647fc35986c70d16388c55ec3bb0ef51c0ead3870308d22d9a381c703240e156c2a68d27099a128cad38f71157a2d7c6db8467079e204442e8d751b83180c36091ec9b6f359c84c85f31af12d7e2eb85e11cf52af601c83f12ad2)) (q (ReplayFast.packedGroup 6 0x10ec69f82c31c8a350a020c6530002010416480c12b3a470c161956c81830004aaa80c12b26187436e40c1800255547b885550ab6030430a86350a06334c39280cd1c59030600080692aaa325c7b884530dba187cabb80c116b50b2602080690ca60004aaa833d07a6567c28a85af08a60b222d7c5550ab6185428180cd1c36385471684db1a11145636286b71c3e184c71243d38ea22af219ec04100d2194c0008c970bf21d440c586290d820b242299501157a18a40608b78859300042af854d08f24582161c0010bf200f42a6855b17250306034834906960cfc87181df058501062d680010182010493d8001192e0cdc1a291c30982130cabd82d8834f1d443bc40c18b5a14d4020c6530002157c2a6847922c214b48e140019ee2062cad3833d00d21454ac980010082189403295010ba217dc0608887240a102c22a84f10a1e069cabf846700e62d9a0d3ce4f1cf639e473e83bd004e119c1e986430c0e1b7c40a89970b61030628a804124ba01943129593067a01a419f834501824814205845509e613c46de830d025636cc01c82c9034d03060c58515008254042fb925d0002564c19e80692b4e3dc40608467019a38a42d790e305f61d0471645af96b21d0422a95891c59091e2939318818338bc28a804124ba0bec47e404180021454ac9833d1ee20104abb86c10ba603047088df3008a240443d822b2aba395a060c0011ee20cf428a9593008255dc3609591102221744c38deb03be561c71f404180021454ac9833d00d2569c7b8818b0082393c6fd80270bba119c0c283d3101e38ec63b8e7b0b5e39e4060860b048d16be1e387550ea6187432a85ce8183365c6fd8349067e030473c42479c9e17741de805f048e39e432187870dbe39f431095892531091e123955c8083000419e80411be6075c38185152b260cf403495a71ee22d6422a850f2afd010600086c10a2a0cf47b89591102221744c395871bdd00062d780010bc2394a000c5af0a2a564c1e3833d2b4e3dc43a9818b0be6241c02086cd0ce2540430e800108d235d46be8d611aba175c6af4001831614542f9959300021be472745af8a2a569c1a4833f03161ac47298b330be6241c34b95011c2216bc12a8df3045e2c82358c6b10a2a564c1e3833d2b4e1cb473a89071db63a0a396c33d004e01a428a95930d621154ad38f710bae467440788110d5e2174409872d00822d743598a8c8e5b204c28a833d0e5a37fc302804503720b84393873f00f91cb628a818b2a0217dc39648138a2a569c2d789071c7a31dc396d5890e591b463a0807c8d631454ac9833d2b4e3dc45ac85af120e39d40eb92051bfd16be2d785152b260cf40c58e1f1c46075c2f995011bd516be28a9593078e0cf4ad387530316077c0e98e751bf6010436686250ce1145619e80692b4e00047b88e470a2a397c22785af1cc6241c6b68e1508d2077c5ac45af8002391c28a8e5f0bae0cf4034844f077a569c7b887550ea2119cac88ccf13062d6440781df03ae38547198df518ee1ac47338e650c8617fc65d4515867a000472380272b4e3dc40c585ed0b5e398c2ee846707a6204c431851503f621b473286d10d6646b2436c6b724a514560008e470b5e398c233833d004e3dc42ee83d3101e17b41de87550ea6062c9388f77001a173c4828e67059638ca19ed5a700023dc43aa8753031614542f695931c8e0cf42d78e6308ce2432368c7550ea6184c2e786cf135116bead3945a867b000428a9593067a3854ad386b30d8a0104731433d8a2a0004ac98d3d24c207ec72385ed2b4e3dc43aa818b120e398c6b685dd08ce36b440988630b5e1acc35b833c8b5f1d543a992531cca184c36889a90b9d145600085151a7a00d46b680790002014c05f8d948a2b569c0c585af0a2a27f46a38d3b0be6241c0208b5d1a42540469986b30bfe21b46974b5d878e569c3aa8753031617cc48380412a02173c35985fd0c3a35f47128e0310db07544364b33878e1d543a9818b1ca6395c2f9861d0b9d27f64fe83c72b4e1d4c0c5922116661d1c3a28e811d0e010436686210ce12cce1e387550abe0d2c2aa854d031639b473885f30e821bac73949fd80b200d44fe45158b5e0f1cad38f710eaa0d243a9833f0a9a156c0c58e751c9e350c2f989071aea54042e78e1f08d237ec30e8e7904aa08bc608843f07f639ac6108e3b0a2a31dc2668c1e8b5f24442d749fd887e01fa2d7c5af078e1d543a9818b1a86352c30e85cf0bee24de6a688618e821d1c6a795891a7d16be32186b71222350c69d85d30bfe119c2d78d331a424704407881310c619a405f8d2510c234bc12088b290c334ec1de81850f0e34dc37a95828183097406045af922234ec2338d430d6e1a5c32995a706920cfc12f88610dba30945b785af04aa438c02f923718ee565c6a745af96de097c34b8349067e09644598c25046216ba488c05908f924162fe86130c2a18647328e691bea190c36f81850f0d24060eb8045036d219e3a38e4090c308ac11788b31a5d0cf619e8e648e571d0c73646f9ab3655c2366c7550ea2542a32ac6d3221d00063aa8001120a240436684691aea000448086cd08ce11a437c86cb0e56240436684670caa388cadc81d51c7a37fc3ff80830e5b01f43a08e808e57000448086cd08ce11a436986f9ab4e01046bc46cd8002) (q (ReplayFast.packedGroup 6 0x17860ed81cd20750bd617a9050886b1674282442b872246ea20fc5e10d99107694884b0882b105420f84350856423a208c411083a3bba366c6cd078e0f1437c8eed081e3bca37cc3c7078a106c213908c8dd70f241e281c506be44d449546cd88620f1c1e286f883ff0b8439b407f83fe103400a800d00fe07fc36686ea8df3108c20b8eea8dd710342e085b9078e1bac20784250c7a3bd2375c40d0b8216e41e383c51dd6106431e8eee8d9b07fc20685c10b720f1c1e28427083610cc31e908e8d631b3447345e1881a1782050d5230141195614283a68bc30054006807a8b97061c0c487988b5f0a2c7bd4547878e005400683c500f21132285c29f062a3802255d52710890f2e1dc951c83ff26340ff83cb281e151a1e5c4ab03fe503c28541ff8956503c0ff83cb13a507fe0ff84ab06c614c42d7888d0f2a11c22d7c57922321be22d2c7ad105a12c2255c1ff0a1e15e42d2880f108a12ac296940f136516960ff85790b5e2114a0785a48b5f432c48d83c50ca611dc4ce45a58a1e12ac29689b28a8f07fc2988655133d142e4e989a50b0616ba255c8130b4d07fe0ff83c7078a112c39f85e10796172c3ab85b90e260d8c1e286fd25ea22343ca8da9019612ac28586db20b112ae36d904e879719541e2899f013a1bac6b485a90d6107fe1e283c70896169425588770f4218a42268069281e274c1e580df11ce04cc09c87b30206147444789d9219e4e54379854703fd0f2e1e383c50796134c26786f30a8e1d243a7871f0a3a140c4ec473f878a0f1c22585c10b7218ea37cc01d12a11ac61e28d6b0e7d12ae1e287ab21961be440788e7219e246c3298477133e269435884ab1c9639242d4873f8b5643922d2c3c50b4a1cfc42287ab21961be4407891b0ca611dc6fc899e8b4b0f141e3844b0c5211341e5858f0b4a204c9ca850302061c7c034887d026d204e2c889ba901f0d8c3d590cb284236a239fc5790e5b149c2d346f98f56432c90088e68dd711a423391b28d9b443448d46b18f56432c47384ad219d17861e283cb0af6178430584ce8cab15f42d7460b8de6037c9ee45e1878a0f2caa545af87920f1423a450b894e12a49ee43d7895a0f5a17ad05b09c23f5a179c2f505e5129607380e31401124e59b80e513ed101e2ec863287a70d8432f856b0ebd0d2e2348406867b17640ed8f72858700c41ea40478c422102020c03d0002347c9cc40018002011c90f80410002555416186230c42011c01e833c8597556c7228e7285930d8c878891a85870b2c0208e451c6e010616182cb0c52000471385f9078a1d543a991c32b3a01048e2958f1e162de416580010bf2011c28591b123865674aaa80410c461d541e28753238a15542ad85032b1e389c3148f0b1a12020c68182c9037e324439785131ce50b261348c2e8107385471684db1c35010600091c32b3a17e402391b1059618a471380412b1e3c2c5bc82c91c3638346818083213238a42558daa8593000471382cb0c52470cace80411e16563c2fc8047236207542d78df70106426470282c91b4d010600091c32b3a17e402391b10a160b2c02095551c4e15542ad861b0a060d2c7368e1b1bee39cc34086c703aa1c945c2434b8aaa00042fc80470a1646c42ad95550c36140c8e1959d05960104713834b09260f4c903909910cd0d2e2aa80010bf2011c28591b10ab6555430d85032386567416580411c4e1d4c3a887130695124e2aa80010bf2011c28591b10ab6140c8e1959d05960104713833f068a1294255849301060c2c70685e10d0238f22f0c7510d8e16bc5c28b47171a37c488287588b5f07546f743d39b6236ac6da8db907a6369a249ce671d0238a47438e0507a71a0436384db03aa2e121a5c7471d0238a434086c716fe34540ea95b71be90b2e023804100020b2c2238e750dae124a165c081008f0b2c000804700820d2c73186d707a50d2e1a580010b5e5684ace84370586470a2d7c3d30597000464b834b0596011c69e8d4d2b2621846a1434b9a6e0d2c6b380c71c190d2e020956a808f0104000834b0dae351c71e804100021b5cace91c32b42555401e8d2305863a042218e75008e39fc30d86d0808f000436b80412b4256748e182c3088639d42fc90991b6a00f4691804703ae04ac6ff8dbf076a4a321a5c3d30695011e02380c91efe17546c0434b87e21d5400083c50ea617e41a591c52aaa18640208c971c4e3dc419b8751068a351c6a1958f0b5e1a048b091c308a614c426084c30efa0ee416c45af96f2335c87184530a2b16b4abd434b800255541a583d31a661b1c35f8d430c26352a1a5c0012aaa3dc41a583d306920cfc6998d2f1a86184c12a8d4b045e304c31a8c2e86973dc41a583d31a6634bc6a581d511250d2e1a583d3819a03246b0434b8002555430d8c971a9e34dc165959680830004713865306920cdc0208224859312ac681410f888e0202060ccd318fa043c56a404180820004aaa85f91ee21d543a9818b2b42567406084470c2634846a5846b0d6e2432060c3d30002325cace91c312165684713828f018214c40bf40c180020304ad0803d08a64aac00095a10182114cace91c3058600f4164833d8aaa0cfc1a2855b25520c24ab042c980020304aaa86d30c4d0306000959d2386568402085f9078a1d542af834b0aaa15340c586eb086e) (ReplayFast.packedGroup 6 0x1b2c12a8b1f045e03346a543d7800237441eb82011ad50f5e1a4825f066e000410f80011ba2076c1eb8b0c805f097c130800106920cdc110802f1ba2393c729820303b62c3472783d78a2a558a017c54d0abe11cc130800107ae00bc2fd84d5001a1774361825f00021d543a98467084a333424889850dba37942e7861b0e82379a2eec00d00020d2412f833704421d543a98ddb0406119c3628bbf17a2246420786dd2af2173a26ac00d0a9a157c23980010692097c19b82210eaa1d4c2fe85cf09aa376c1018467123113562128467130900be13083d70a9a157c23980010692097c19b822109aa00bc3008605084a119c5df82031bce56d46e244d580020d2412f8337044209846ed820308ce2efc1e7c4230a2a39aa017c54d0abe11cc000834904be0cdc11084250d8617742488467177e09d400087510c663f3c42e802f102236941e782cd09461a52248c6c30bba00c41018f7487af00043a88ddf1cea1b1c01885e503b610941eb849123da217440887c30586067425182ad0d291246300860500fa56d46ff43d7801a39d400087550ea617ec74083d70bfa18142e7818d1bfd0f5e0008ddf0bca00c48f6885d10221f0c16187010339098600680010eaa0d242af8753066e1534130818d0c3256d42e7863f246647dc2e885eb0d9e1b6c1108473101a0f5c24884d50e063a0403e85150e551c0e00087031bca379c28a87431bad1c0e1018467177d135672d8e590a2a1d0c725449180ba15342af847309aa394c43f8703092121fead492051c8d13562a6855f08e6103c213842309aa351c43f8e6289ab017423384910a2a34fa248c001066e15342ad925f09aa055c2488203102b08146ac449180020d1419b82dd0ea228345e58bd323722e7a1ebc0011b9238947118e111c5238b40c180310c86119c1de86070dbe16c440a849107ae109c6d594b51a65203600682610c3248cc31f854d0abe1d4c3aa818d0b9e17ac23986db240a203470a8c1f1c4638442338cc6901b003413086190c7e1b6c1a486cf067e09648be8057240a1d4c3aa818d0b9e17ac8fb95b50a2a39747518b5b101a0764ad18d4c901b39742ad854d099a2da4668426184c245a430b855f0a9a156c28a92430c7e48cc8fb84cd08e61b6c4068e1b1c46384471484670846129c664480da48620341a4833f04aa000419b82211a7a241460a8423084e34fa60acc17182a080c65d95ab1bfd30562ad854d099a00046e28b69045e305260bc55b0a9a13345868bc319762da2482c00106920cdc1108de3120a352c7378c1708622c3269ec0cd1a75098628a8260997707340ec8d2e96e300046f58dc9039e34ca130cb7104c232ea693cc2b0d3a3422130c55b0aaa140c0008349066e0cfc31f86cf0daa1b6c12a82211a3e09846fb8e07082e136c6694d1f8ab615542818e1b0106105c66942619a3e098460b822f1645305e0008de3040639fa130c001039a09846eb8de709b6105c60b4d1f80022c440e68dd71bc6379c26d822f172d32ee0008349066e0cfc6ea8df50c7e1b3c36a86db04aa39941108e631c2a08bc10181cd161131de1dc877a96e315542ad945316e20bf428a8504983f103c7084b718ea6185439a49cd892a14ac266414d81ca0532348d23d218a4d2a199c34106660b52252c6910be211d2249c4a5092509ce139828117a126ee00685f300ed25be00491f2853b0a743fb45b98e4a4cba006c5b90a4e00323a4c5a30ef90036006874912dd26762d187808e934c644e689bb0e9226724e9c3810b2615ac4e949c18ada37748c5898d86aa521a482ce2503b2352a453c38f114d233618a916e802b164c7b4400d802a003220fc3910512444a03fcf8f205e08d483440158ee601fc20f89c1002a24144ce48a7862a421a3e2c38d1b9d1e562b5952e8dd70eec2e3c3b920850f2696385c703b6073481a43c581521f1200ac98d16e2107c4e083c9078a11d423b9195002a15942c585890ca6164c3ca851f0b4e21143d590cb114e1bac466400d801a263200ac3c9078a11d400a8476914f1d7c48d8361114d26364c6841f090a27025c9c59326e92dc620f899d13812da60008dd71ba2129c6f24b5f8f221d7a590c34916412d7620c84331dd52d6675a841b1fd12cce0ec81cd03b63b3a4ecc001043d1a3e7f98ffb03a63af22e3d02903a2410a2e0c38129cd16e64e0841f8b5a107a1e3c275032a3c9a094c5d70062076c7e740158b8e16e44ec868e801b17042dc83c7002a00341e281289643000411041298c7604a255ec0e5286d2a361af820502a128060008349066e0a2411049fd851210aa4ecc5890d19275e1bf835521bd274e1ab918c938f0d44a0f49bb8912271a4d9c5a3296522ee28c810b04251cb63968357243501fe45d807f139926a697b8844934b44a49c5499d890226724cfc0e30269260e262815692a3000479a492b8db21d9a3a4c5890e91243694f88310965241e09c87a3100a0e8a482c3c9078a1a04a7249018cfe40fa47ed0d327392306989874e90f70e0443d489386ee055a443c357279921861b2886090fb1bf4876487b86a221b6a42948690cf43bc0a74861853e0c5416c482d853e0c541c7830890270e2c8c2479593ae01fc46045478702372a20fc547083d1d261e483c526c91cfe1a993cc8df30a2489046cd8b3a140a20fc41f1319)))) (q (q (ReplayFast.packedGroup 6 0x1c0e00693b08d5f00349e74693801a4d7233cc00d277119c600693ae8c6700347e64601801a4eea03bc00d00ed17fe00686708bf7003471045dd801a409a2eac00d2711173e00693868aa3003433c4515801a4dfa26ac00d2279133600691d2895300348e244a7801a4642252c00d0b9d007e006801e8923454c2de845e8813130c80e4407898645b21ebc56b0b26372c2d3831f29e50f3e2b5859316bd0b0e2b89334805f00bc040956d1a6d09860008dcd03a237ba117cd37000207646e6422d8bce020a0ffc001045e37246b082091c45066e30c943a825307346f740838daa1a32018c00103b607546e2402f800200bc0ff80310bb2174c1168dc91a8a377a018c2c3005e00c41308083025207fc114819b07ae0b8400083cf080e217442d87c310320ee424884091bcd124600095850e7213648e68dd5081300948ae44078c0a1d4431986b30ef60edcaac43f7a3560e821e7c03103fe0b0c1148727033508a600081d703ba37120cdc2c303fe04a4130802f0062020c0008751033638946f18e03076e181402281b90d5e1dec42d86b3080d066e16181ff025200bc00087510bfe066c02281b9079e1abc6e4885b076e1aec4c3877b0db2377a0cdc1ff0bfe0b0c0948031005e00043aa855f0a9a1d446e28deb004a1aec203885d0f8620ec0fd8d5d033608a46ff43d7819235721e7c5ff03721abc42d86bb080d0b0e04081ff025209840178031010600046998d2f1a9634ac30286bb03a2101c42e87c3000234ac3aa855f0a9a1d44690802b033620ec6a381fb04531b64252868c836f08d402481b683ff09840ff80811a8507fe130802f1c3e00c40008ddb1bf6073c09480c3076e1cf43a88b4916ca4b9ca3180c9100629ec3d5816f1b5227ea094c2610252145473582292b2904a60948081058607fc21984251a750b0e8de8433126d04a6040812883ff1d4c3a885f52acd020e1618e1f010610bc1e740838586387c0008dc91bd607443a981ff1c2a0f5c8f584d92536145404143d78586387c3a982e1221238b43a283cf8a2a386a0ffc0011b9237ac0e886050eaa0d243a9833f244a18741298d8d0d5601243598515080e386c42d87450d5e38b40ff81b885871d441db86d30ef508b600085d90baa3792114c2291cd6108c2188e4f012e350a114d563012e04a62199580812f01649534031805e098401880970da6327204bce1f0a2a386c3a295b51c5900c601782610062025c063d5591c3d025e01886b30ea2207a018c261005e025c1db803100020d242af83370a9a1d4466c8cd719461b649e890e9070211e45e083a1198e533c40140978062000470f8dc9012e38545ad81dd1a661ffc28a8d1e812f019420485550ab644ac91b83ce806300c4902955f2b3100c6902900d237a5692017c261005e025c018855f0aaa15342ad80cb1aea031c2178d6f2b1247f411440c79aea10646b64031818e1d5412f802f00621d442f8868d0d96025c01b826106920cfc9658255045a0b0c029812918250c462bc94e6825308c40948d88845b000473c8de31afa380c18891631f91031e017809724da08b4130802f012e031c12f80310692155419f805700b20154029816b04a60d2c1eb80c51b2a36141dc883f1eae2a221ebc0c51b110d2e0ed81cd1bf508b613080970586016402980c5045a365a161c02f24da025a116c4191b2904a62af85550a9a156c1168dfc818f00dc12f80310ab6157c00085550a9a376c06392cf1ba5031e20c822f0002377c2af854d08f235642358bbe812f097c0188261000204a406380971bb60b0c6954097812e46f40ed8b0c818f00040634129805e0984094834b019a000469582031a8d0f3e28a85068697025c000825f006204a41618d2b03b61b1c1a592250dba2c621a5c0970002097c01882c31a56076c9028d2504be0d2419f82530f8e34ba161c43303be2c32117c001045e20546ef422f840608046bc412984be00c43aa87530ea217c434686930d96541404b825f06920cfc12a822f03aa04a2117c0011a5e37147018f2b1ab904a60008129018f08bc69580c71ab108be10080cd1a4104a65868b09086608bc6a5403180020d2419b821e805f00c40174097819a350a018c34904be0cdc4ec402f84c2025c72783cf04c2025c01785150002376c0ec8d43039a37eca5a8db31c9e15342ad8e6b099e12a45e182011ae900be13080971c9e00046ed85e5006200bc3aa87530a9a1d442ad85151cd604a434984611e0e205c3c7819d055a1c5473d84cd094e0ab43a987510e36337437f8e7a8253098473580011bb61794018854d0ea2156c2f793931cf6154440b878f26b6067204bc02f04be00041a4855f066e15343a883d7012e04a4365847507ed04a621280010252378c0ed84908253000409482c303aa37143ff8de70e8a14546eb42c38bfe109436380010586379428a87471bad0b0e00087530ea217bc389871509460b348ff8da4825317fc21286c70eaa1d440ed834b0252101c230885d0f8635cc0fd86930bde175c01887c3033a204416187011b0112460008de3069635f204bc02f07ae109436387550922033426a8d4b0d96025a26ac0011a56076c01885d70eaa1d442ff927f0252217423088110f860b0c6b9819d03f61a4c2f787011a99124624880cd1a5d124621286c704be0d2419f81d516c6) (ReplayFast.packedGroup 6 0x20e1d882d50cce020c09485bb0b9a1d4438a820103fe194c3e888a9119638a40658d808403199c01782d50596020c2aa87510ab605b4100895513ba15ac37f88d10a4e164c15785a7129a210c2968e1c840304a404185bb0b9a199c3a887150316379471482011b010b56333875113910b2e09480830b76173433387510e2a157c2a685c90eee00bc34682d50cc20b2c4ef847307b21b144aa8e2885ab16ec2e687510e2a15342ad8e8112aa14c450984d0859716ec2e687510e2a062c32f89531bca080c71441298316020c2dd85cd0cce1d4438a842b1bca38a40c692271c09020e16586670abe0cdc2a687510b9216ec0c6819103160ee416b82d528ba020c265834b114611cc09481ff1ab224646ef846d1ba123de3938960914706345b28b708597199c19b875100620d2c18a82ca8697243c0c8818b05ae0b54a2e86f301be03d49ee88a285970cdc3a885c30b9a06440c5873711ee1c9c1dc8e7d05ae0b54a2e84c5059500c60c6818b0062387c6e481d11bd500c60c6818b00620d2c6ed49a78d6e1dba333c3b316b1198633389df0cc226aa333c6670cbe269a6a2c18d03163ce474781cf1e4d2d660c7819116b20d324aacd3f12aa1c044ea4d3f8dfe1bf44a541d583aa3b0a69ecff503aa4082465c6ff119534ee80a904504023d32699c68f16d33b4c0e7902896cb002c009807896b3004c0364873831e06441b3887292a7254c37f89de93bb253c37f89dc967f0e4c1b59100961f0d9c0c7818b051e087a45ec0e31179249e13c8285124d02c60c6818f00260064a4b80b104ba0e544ac4a138016006c0b980f893f702a44a149f382b205d24ddc06902651f261c087c91ced24a607280e711512406452809f116123d61ad94908f93223c3cb95388dd70a2c480468b82821d441bb91008ce32da41d344a98b363272215c9150dfe24a220ad241074d104e1ca81ef04b205041b9834d054e261a0aac1552a363a22195c48917b502260d4808880ef096403b825281831f3c649408981121ec41c881ef06ca440425493df1ef6087c0d084151846028c33c832b0182143c2d684130ee61a0400e842b2a0615940ab94e2885710ac57594ed159110ae2b5937d1581104e04487b103de0e4420a8c2308264e5c2de8f7b06ca087c2f99101065603042d681a127be19e4254842b02ed191e344877888574eac0ab858d0d15104e1c8836503de087c20a81a101121ec461191011ef60cac06093df0cf2107c32386cb13e50cae0d085f307223d6420f86470c2619c215fc48915e503061b281ef043e105423e808907220d9488081ef043e06849ef87b1082a308c33c90d7057e3dec2f991e109520cac03b939724ba188c229841329f2114c3e485090a520302209c0a30856104c1f5841088572cfca308a7a88271a0434493ab08261f24284842b1c56460435f8b59150a042c5c2442b885610bc20b909c885742942198efa865702241c88365220207bc10f81a127be1ec420a8c230cf20caa20ac36503de087c0d0839101123dec2f991e122024f7c97c841511ea261c32386cb137619e4338861312be27cc215845321821bac2088a7a93e70d942548f7b03de087c2f985ad13e61a2c3b1815702ed27ce2d693ab02ed23d68c4805d083d1bae1c881ef082a4be47bd8365043e17cc8b084530daa0fe48d6841e88570e440f792f906ca087c0d080891ef617cc88093df0cee19c40e0842b083e19e4309832b92be0caa254c1ef01120d941c893c510e5105602f806504a5104e2548a7a88231054209842308223baa103c2070dd6485c7fd4207840e404c0ef8ebc89532d949f889fa86570e448608a7c81130d940008349043e0d941a2800105aa037c16b86f30eaa0d242af87530ea20e44254817302e21ddc19588f50e26132c04481ff13e6284c2418a0c93e74f7454d8bd322a21ea4a1b48f5868a0d9400082d709521ddc0b982d50bea53fc3888d3289531d443bc8365068a000416a80df05ae1d4c3a884a901e200cc07b871329fe17bc87189f289530d941a2800105aa037c16b87530ea212a400880eb01de1c4ca7f85ef03fe1d4403c90e311e912a61c88365068a000416b83490ea61d445878713121605dc69b86cb03fe12a269bc25927e619e2587c39106ca0d1400082d70692157c2a685f529fe17bc0ff847b297a438c5878481162d27ce0ff88f596362c4c99689f2895300043aa87530952177436783c911e934ce01795651282115247dc8fb02b934962bd83d9225a14c42ac84ce9a4315dc04e94e69a3f1a248f24ccd8ae21f6264ec37f04da4c049f0465183ee1942442c2631109307e2b793210fcd305e2c8881e982b12740898506977f14646b84b69a316169a5b1c38116bf4c443cd898c969316549f04b1f81364f5c9bb4b0986ae4c6a54ec35501364f8ca964a8986ee163470944b3a52212ca4c3c1ef04a643fc4dd821e90cf0d54433898c930b09e4973493786a215e4a48490d8f56432c47390dd0eb91f2e1aa902d038906e62b980e91219009601281cf008a1f2c0dc421d842e08741a6490588ba02ca412c419091620948fc487f84f24dcc9b6485b81c64dcc0a5483f80be101241dc6470c3a129240fc5670b4d20661ee8474902f1674959400d801a54aa40ac00d2655203600694e88f8f00349f7472b801a532238dc00d1539)) (q (ReplayFast.packedGroup 6 0xcc95448178a56205a484c5a1182923361c788cc920315ec4e648ff8b1254f22f2c5e52a99180619d860091f30cdc59048f7831a5402476c677244523560008dc4918b000469548b78002376a162c0011b91054e162815301f908361ac820c83670e0c0d94165868e0592458c37b12f522961a890d090e7000478646ebaaaa4822300c3490c011ad615386f08d570ddc87c86892756481c845468d89122de22ddc37f1bd111b62b58b7a873707bca554129a436169a058c39b01620d9c12f818f0316087a058c39b0316097c1118129073611b42dd826d0162250a345c751294d16ee329867f0d0216ec13689308b9b02748d945bb870209b44a2847386ae15d49c8446d825224bc13488f8825311cc1cd818f0316097c23681290b7625fc2e687b3111e246c32990bd28ee251a2e6c579031e062c79890eb128d16ee0c6841f161e525a236c39b031e062c12f846d06ce087a236c4730736063c0c5825f08da22b2239c473073504a60c5812888e7062c239812986ea1bac094447388e605241ce82c702fd11ce0c7818b04be22dc236c373043d0e6e12f808307350ebe4d5939c8463291c118934e84671c9c119434f8d7a1ad4584434b8b8616ec31d42d5831a062c0c8c68f039a07647644179853607aa057c3750dd501fe49980a911bd006e03f875100360dd4057910102f20eec43940af87621aac1cb80af00fe1e02057c19100360dd433f842d04be02bc44e8797074e25aa0c8c07f137902c61428271125d02be97089588037006c1d7807f26d602c403f8912803701fc4de80b100fe0d2c058801b0cfa02bc197837912760d3c0ff84cb08ed02be00d85890cfa0ebc03f80b10ea2063c16a801d06e2474405789570a4e11ca057c01b0cfa162405882d500fe00740c7875102f206441b8834d06f20ebc1cc834f03fe059c8e8868d052202ba1a7c96b116e15b450942d580fe16ec2e687190ece0d3c1bb896b05aa1a2c1c083a510061eac45b937708da2482345c94f13a22314074c57301d2219a1d7c6ab016301fc4a689c3075e1a2c0bb401b81620eec00d46ab80fe05f22e4c3770b1a24aa00dc01b0b921aac4528919122e224e1c08d208d5712044b288b10ada21fa2e4c0b1052201fc951868a803702c403f800b0026006c00c892528e2027c12f807f0ea20d0c2e4836b075e44022e4c07f003a253c0bf897702fa1634345837703fe0e5c1cc837901be37a44ae893d10060a6c0f487dd0fda07aca408be88163002c009807901060e6c03f80b10b1a1722058c083073601fc05888930b9324046a28909090223fa058c083073601fc058817f02fa1a2c0b380ae873753ac13f8275122d02c6041807f02fe020c03f8fb30d1501fe3b8807e815f004c92d89b680ff248c345807f073202c43e788de80ff248c0b788d512461a2c1bc85c9050a0e9c40090bf00fe1c7c7079343119d01fe46a839d12461a2c2e4839b031a01fc057830e8b9323b44a1859b13f608061368414815f0a141d388012186040ca3988de80ff248c03f83770afe4f0c46a839d063901fe46a839d052a17242e189230d5623541bb868b031a06440c588f7072e02bc03f871f05ee0b5c59f88cf125a383c1a88200967f09b48bd8f8480ff248c34588f7072e02bc46a85c90b861aac0c685ad126609b403f8b3f11da27eca314b3f8d3a419c3a1905691ef248c46a839d0d1605bc1cd48d58eea1dc4491868b02de0de446a87cf11ee0e544ab490196b224024efc37123a126de18d946492fb0e5418949238eea25ac3b881290eea22dc1aa8381074a200485f931110061eac4be8175028616b42d4857f0ea226644db9439135e12542b189df124626224efc00b003634941ec80f90e1e551a4bec9df090625f24efd37327f927561aa885a8253063c0c5825f138604a41ba821e9387063c0c5836b043e020a4a6c1430ea22cfa491c487138523de497897d2866235238ac0a9082910ae2b58b08858f16b445b82c713921c540c5894c858f248c45b85bb0016006c2e6842b24e622dc49189df070226343e588030f560b1c38f88f713aa276e08d94b6858f276c8a0836d058a0b1c866892091971bcc4654b5f873a1dea4efc8b70e2a277c16389db1391277e49188b713be433406f8381131a219c400853925f5277e38a88b70016006c07d89df16be200485f8381265e14e4509ca9d12391c5649188b70b76002c00d85cd08571c5407c90cd142610ac4ea8b658ae6219a5afc98d116d2d6604d8e60942734fc21593dc93bf06440c5926493bb026c6a2494d87020d542bc894c93b70e041aa8191031615e411c93a910cd253611c92d910cd248e45b838112462d7c4ed492387020d540c8818b0af22d8c11c88670de61bfc06f894d05ba0db443f89229357200486190bf122925c60e88d2e92c3432c9ea48fd86ae23f488c4955a24e54da4a9c5952325252e2b594169253500c400423984720e8a493c52726f91ca628e87290e9524565238b7d269d244e345817e921f165429388d18ad6169a465c0df219922f62c9876e9153026c0a548a38a42207a346c91302520e643b8817c8cc30dbcaa045558ad643b2239d4fb12e111b694f8de1122910ae49488bd12950d2e0bf868b0ef90b5613c891c85970df48c642018f36521a0ffc58d112501ae035898c8253249c4be827d122d) (q (ReplayFast.packedGroup 6 0x266c1de83bf07b24d8c22d908d07f600c245fc9a7115626c2450c9a70a1e14bc29888a1070220dc45589ce83731c040dc48ab877a0f0c2b980e50b4a50e2450c9a7070214bc2878545106e23940b788c2906f0f0c1df85970e4a20dc98847d99142143c29887d9134e26242a288aa8fb314c4297850f134e1f644e189ce8d5f0f6435786f32a8e46523ecc579070204ec1e183c10b2e1f6444a9310914322844d3886d87020d5c43648a1934e0e042a288a111ca05bc4618d2129a20b244d089cf0ca64f2a450c9a70702228445f940f136122fe4d3854529a222ae45f816f11c522862ce89a707020d5c45085390af215d41d18801100642fc86592e9265e1c7c90188d302de22aa469c9a706ae15144de88dc9143269c1c083570a8a27741d1880321961d7437990cd223227ec45080f511a527ee0b788b893bb0e041ab8867119608e24ebd4390f66223c6dd49c98de61d7c32993ac906320c40e249a792da05c44d349c38af20ef41e192f30dfa46d24d3c54511c122ae08d88aa92eb1c3c8664935a16a007a41dc159029205d22a2c83b0ee22714a2789350eea25b414285450b360e342d685a912ea22e415783a71372200420a8e1d218642fc0518559093a057470792ff1032040c38f93f7003525d62cd838d027a0f0c1e089d71002430c85f87e702ba383c988857302061c7c4dc9203136115164cd883b0ee2151241dc9cb0b3620ea47dc0f5219920ee4ba896d06fe0d5c47d813d138620ec2ba83c10786333486581030216268c40090bf0b5a26c41ab89a7137a26e24e1c803134526f61ec89010de61d6c32991ee935f20044d149ab86fe23ea4bac97502e622e24d3c9a113564cba4d1c357273925d62d6813d07860f042bc83630fce1f643d4880111061edc47381c50eba037c37989a328e6042c9ce8973219a25d24d1d473025a04ac1dc83bd077e41c4836843b1dc1060614281809333266c2a2c4831389057e09e83c3078215143df87b302be02fc0a84989877a0f0c37e8571236a36ea4bfc6f326c512be37e8571095d25ae1e183bf021613924acc5a1261912de1b291ca896b12d429d84b6929730bc0548af2928f505407f45e18bc234f2499c6f32a5d24c630c801e922f0eb40b549038de61d3a456c281074d0fde1c081e906a60fda446c33112ad210617c82fb0f6908c686190bf046120ee1e083c30fb1203629d85390e4a138a395d02d02951abe2c193dd01be4b0a339c673003d0b0e2908e770586223429f882711451a4e2bf87668cf310dc2864667929a467a32ec4df09b63f6a307c01d18ad17fe77081cf202117ee01c8e388bbb07bc12e45d5900242fc1c08593134e10aa0c0c65d0301173e7ed8fe109b63f722e1c5ef0c92007a2a8c1db0339002e005883a808f002c0234515801651f2006c00b00191356005880c894f002c39544a580161aba216c00b0d250eb600586788697002c2ff42d5801617ea163c00b0bb9063e00585d4831b002c2e7418b80161542058c00b0a29020e00584d480ff002c42040318016129a00fc00b0949006e005801e803301343074013807a348a005c903031602c40c6801b0016004c03c8ec7069610b43b8842d0032170c48182d5031602c40c6801b0016004c03c8ec72466063c018831d217a0b1c04140198016004c4818079085a170c16a818b0162063400d8ec72466063c018831d217a2dc41d6801902de1c0c1ca807e885b0b5448180310162063400d800b002601e418e8b71075a063c0be817f06de47421d6c2d500620c6a16ac00b0026240c00d807905a9020e481801b122e22b413a89dc8063240c00d85c301060d9c1d6842d246600c21d6c01b075a199a497d2670ab2215a48ecd8b03a607647b648f1825a3f5246fc12d02623aba46dcff911b640f40e78efe91b707740e88ed0913f464c86290b2830315d4584401b9312227c00d825f030224cc4de852713a5060644f898906ae060412f818d031e0e041d2880111be4c541ca89fb12b1233e3328850913f006c4e444a981be13420c0c3bb00361dec2548181051e25aa0c0c01b1392006c254838104be060449982c7113e233c46d869112610606254828f02fe12a41c08181113f1a044e1418184be4b9c40190cb100242fc1ab84a90d6607ec0c088f11262268c44f856b2a2e252c4a38b090c0e1b7c2ed869f2176494a478c25f119f15d45848653138512a61dd891d0036097c03fc4a9125e233c2cd807f082912a64cc897f11e23e44254499992d61a4446f491d923a26261dd896a923b247400d89bd126705bc163491d8036272412f83bb05261b642b58933123a0df49aa90ed133212144c493cb0dfa26ba587c5951939284e37f90ec93f74efc46f49d1900a0e9a4e6c65d0aea0e0458449c3831e062c1b98226936f1254295850693571674949468f87321a2a16ac18d03161a3c16a8b6892f711c49bb8bd292ef16243b349658e4a4c4428e92ee92a3015c01a85f712a125762fc909892af0a2c87f494f86ee544a4a6c009000a04924a3c59321f925161118c9708ed250e1aa88011006430c3d590b7025a053a49ecfb902563b82496c39506820a9c03b492b82b226ca458c35111610b5612f82d4843b000410e48198b162062492c351279905362b9814c8b73164c2dc4923828650aa490c22f1c1924660008f589227) (ReplayFast.packedGroup 6 0x2114350869f21961d742ed86df24a6217c4da878692ab296c49cc59317ae23ce2939374919f164c46741fd83fa05f2428c9c90eb91d7e08083611086211485f90cb269e383ca97875f0dbe181c2ed865910a123866b191a8919f122453593d90fa202849ba84850de6194c67b850f0a4233849d68d1490d31f5c0f147bb853e38021e2c31511c10c8605483890a4e0c820fecd0703fa08c62448d0883fb07f40bb828f04620e6c14ec48119d508c66858aef04620a748618954853b4d2ca118bfa846315ac4878843108a430c85f90cb269651cc707911902061c7c4538bf083fb341c3bc83bb020205dc0fe822b0d6608c41e2838d053a048c49c89630ad60d848a4810912b6149c8c28dcb079e1c843918659119d0a761c6813d072208ac35982e10f76342c2b583610a4e243c10991851b960f3c4218845020a1c84391865922a2432c35181e722320a7443447bb97ca23cc48783150f2b503442143c58b262c0454b83c50a4e15ac1b085a726fa23944228ac315ee432c18a879484631acc11887bb1272258c3e7810106c215ac1c6895b0a4e0c848c28dcb079e181c39086590cca491c4348fae92c71f3c64d49398f9e2eba3ddc5930f760c54a06890b1086149c45185a70ad6345a3ddc8f304ea2e1c59c846d0f7523ce5f28ba510ab15ac3ddc9a9121d1e5614f91db0de61e52118ca9704ea2a020fec1fd154a30f429387cf071a15ac48782131b962fec42281030e3e432c453911917e107f60fe823102461ce41dc8fd5209608dc9a581092186255464d42378e4e2b0a118c38b046207a40fe8343077223cc9a580a90f763d5c7c287e30e3e2154a08823691e707f4706838f071608c42c98b01078a149c9aa8361096e410457283cf274214cc29a865324cd0f165808ab70a4e15ac3c8423197ca149c1e28a9683fb0404479813d071a08c449c8c3d172e243c293856b06c2210c4228213230a372c1e790cb020a181c390865903fa199488c87f90fee1f3c3c2423184ca08c45f289559086243a479ca9704ca2a92471c8a72a3e2332446c34b111909be1c0826f21723da206cc0d911c523be18e830e91d3149c09447918f224462472d2f5224e228a471c06102491ba637482c704b123861b2829f1c02228246ec35725d21e6ca0f48d983de0e543d890c123c223e40df834a91af15e43d48883151a246a0f0c19503c21d0491782b88bab175497348d38676222a450c7b7112a383ca3983c38e3e040c45343c187ba4de2080c8a10b2604042b683c3078204ec293901e9197126c9db48c78536196a0afc37d29250406080815f137d22e626f9090907316840c7816a903f07cc0f892ba8fb3439c0bc47bf8c2a0efe31d83bd8bd2179c4a74329aa8e11d2191c5870232063c04187d882bf149c1df88b911420ca4463856b0b260f0c1e087bf103e407c2b583230b4e2114865875d0de620ac1de816d090a236441b815f11c520de2c3849510710ef606f83bd02da121447188d926c6120446e481f903e15ac2c988370b4d207e40f931912e5207e2b588c70b260f0c1e0901f0b4e0c8c42290cb0eba1bcc98c848112ce4d8c40f48c78eae231c47281012651231e2b587be914b1dcc0be4329877e0ca44dc441d84f24632194c8a10652272c3b988c68653272c4508593083a037c4b68329077a26c44638485031a262a194c99b0ad20ca240fc48512c510760ff88b88653164c19443bd877a0f0c2b3841d103d228608089be90470d443808823074520e629684d08f7f0f0c1e0813d0b2a407a3d3c49d022603ac96644e39012209c6ee43bf91720efc27188a112d913962b5895522310ca62d3884d0f2e0f0c1e0901f06520c8c1d144e3821605b447043bf89c622e43df83bf078616442728835108e169c2b587a7114a20e40b6896c91931c943a548c78912271241cc8d70ee6122447747a789c616441df83c309ca20e43d38797026e03341d347bf877e0f0c2c884e510721efca3944e38202231c2cb810107860efc39288a109c625e441c816d0f7e1f1447443ef83fe00ec6c783ef0be2253a455c35111a52296479816d130120de422882b02bd12be073883682bf0ef41e184ae820304040af896c8a8b116c00f415f8a8a1ddc3ba89e102e205cc47788c90b360e342bc836302bd208e41184b4906f1c0425a4101820215162a289ce8b33432c3d588e71196433a080c5ad0a8a04044c981010a8a0e0445289910b3a1dc44ca835729a20e8c4c78801092a270c70e859882030404470816f117214a445589b1090e27143b889cb070220dc4e189b8820316b429481011372167424389c50ee2272c4c489a3125226c24dbc59d136d27ee38790f893bb00bc2b149cf890e262a4e1c57913b926f620184050b6600141f549ad87d624024d3c57711e920de28d88369343188416f4999813a17024b5c6ff0aea43b2457c075120d166645788d8820316644b581012a4125d61d393b327d922be0b788ae91a7039c48348bf81be25d2452c51d11411cae08688a48a8b1514470872b13f51f661f093828e571cac3ec8771117e2664461851d1371230e1ec93630ec211da45fc52313611f663ec89ca91430e0441b472b934e0e0441b89b9134e0e0469087d9114222fc2bd835502920e740ba88c3135a4f4c06f872b0192241a461c143092a16742bd87510ac6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeb24e5c03303fd26fe4e58527137e211c3d18c49169a46640738cb09397164c4e5838123060e8c1a88b34951b143c38f85469503005c535c49d2575272e4048827139529a63cb918294070e6c35549e1870254e49708c42939f19fc4ab49cd854a1a2a4e5c4810b4e147c67449c988be17142de8736938b3b644a749c183de0a2c10f49bf8b2612042d38521194d26d62408ca49363159c2b48ae283671c9c0d9497d8b461f740bb423182be000c3b987750461218e1dd947e8fbb000c3ee877302bd216e008800501fd1f760af817304610a762938d12846308c4683415f80060a743b8815e836b06fc4be415f9a12057c65989b1053a000c4df8a5b036a2f5c04d8355050a0e041d28a9d1002200c29c90bf0f561f74997814b0e4e037c646885b10c631a20dac355050a43e4344870f07020e9463488050f46038c4da81b4937f0a1452d8cff11c34dcca1c486b87b214c4226486386e251b414f88e083c31c043a7415f9966000c14e828510d626c41bb857f137e0e9c4008803100e430c85f886302be1fb43eb8bd715de1a5c693946328e6383c05181030e3e4bfc88181b1037a36dc4c881e118d126fe355800293730ddc87c868920492386329876111c126d61ec91ee936334242418cea935f06f48814991894a07fa06cc0d904a521ae0b7829d853a341a411c52301ce208a14ec78119660a744c8800310d619f4aa88cff090a4f2c669499180061e04659829d132205fa4d4c3750cfa255a4c8d0f90cfa0e6c9d5899109c6159c23b84cb19fd138e29384e3074d21ae426879710d60e9a38ac527138106661368714832f065c0cc85b0933715b42b48a50932b01cc09b49938d0a19d400f41eb8e02039c0f5499193222d441368b26932309fc1348c089317262c58a827d1709262e141827517c526263938b429303176c0264975a882225a026c04d24a516c63c685b0925f1d1c9fd48d1842a08641a647e9a8923522001c0031a15060604094dc8127166c1bf81810aea0d5c58490ed074a198c32b8801217e4cbc9a786070dbe1f02001c7e90126000c467835703fa23441c08bd704f251d44008803100e430c85f87ab21961f5c8a08a5b02be1a5c97a8aef0b36057452389811c1e33fc08180a30e3e4bfc8818b75036206f403981e301061d0431891a519a6194c298892e91c341ec16e48d183fa024c4678bd702de51e440187ab2282296a3f4c0930fd2233a435c27904fe2c523f4cbd7101633aa3e0c6a310d61fa20afd0bf269e2bba049c1fd0006024c467838102be1f044b68a5b0af223d463447c196be233a1a7c75322e5057e0b7838106ae0e6c0af83a5100e1f5c40090bf11a20e549d581ef1a122bbc3e08b75262a4d3c03981b1048206f497f808303c633fc2b8834e91a305bc1c0839b06ae057c1d2880110c7430c4c08aee81c300e40d64093919e024c00180e1051607bc431827f15021f044d7486385160e040f78357074a200457787c1a18626041ca915081c30e04070815f850a09fc5c240e186ae0e9440190cb1a12461c67540938006233c0fe809302de038413f8a0316d615e44cc40e18516296c2bc94a907020d5ca0283a518c24fac401409383fa05bc46780e101260e04a028cea81c30a1467b889314d5024e52889cd14d5000e46781fd000630ac470923d10061eac5eb914111a1000e0af88cf03fa30ac47080031855013643187e8800709b41be816f247a200c40387ab21961f5c52d857911ea1084a1c88e7219e246c049809901c2176c67f895b03f626d4669897500ea2dd431881e503c6067c02680030f8106d6a148cd282bf233c0af81fc820304040da40038202000a3f4c1010fd116c608085b08ff304043fc478782021e1a3c6c1010f191e26080878882bf262467593fd0f56200c0af9183164d26264688c2b11c348f440090c326962bba468c16f14b5233e0fe88d119661ddc0fe8a5b11c2233a4bcc5290c5a1d32470c17111c24fc457748cf92f2296c0fe8171016a02dc693898b12b6233c4c4498b9a4e02dc4c588cf919e263e1dc8f9493172bfc2438ad89313503c57b497983fa1ddc4bc4981a84632324bcca5b03fa26040b8897927e223824c0ca5b03fa26044c4817112f126269a5944f0f6e203c67b49819876447c610497995fe447c5724973873205aa4b6c6810b5d256e29886ae91a307f40b98cb2919f02a461544b18d024c920fec1fd1a0d10ae34093ca83fb342c2b588cf03fa08c42408485096233ac669839b17ae09e42c9838125ce53d421588090de6194c41388d087370a2c1cd44b1890a12042b584b104f230ac6758cd306fa48f4876842b10121bcc32988270b26234646888a30a1e4eb467f44b1890a12042b58bd7185633ac669923d0d024eac4018809279611dc06f882b104e33fc1e68521114614fc2584955854a0eb20fec1fd19650a8614581ef06e60e640a1906523c24e9c16382591a6e03ac9ef82a10ab6537a467c17f03fb233c68e81fd02da29a400e947718e524e69c78f3091c3256c52d48cf92aa342c0fe893902da233c14488e0919f233c2448be29273255468581fd02da0a34470c56b14b624e42c9852706ce23824b3c59311e5258e13a954892b7342489b8bd692ab342c0fe877902da12044aa8a5b1856149c080838b06c607ec2c986b30ad654cc2d39185079e) (ReplayFast.packedGroup 6 0x16840f89189083e058415580ad16ea002448b42ab872207bc1b3868b069a1de43a98a010cf651ac47b850c83e303c42d0836703420a240d481ef07220ee404486ef0b460aac0f8861f068a158c32386cb0df1191e3bc87630df1187e1c881ef0d16191c3538778855703c40b685a103420a240d48391077202244fe816b0c3e044c32382ab22221dcc5c34647872207bc1b38b03069a1aa43658a0086171a0432342d9854e06fc44641f38e022bf20d0c30b01e202d494e839328f6527c5a8836707760ee48af816d188622cc4af8921182a18dc31a86d50b42050c1128223068207cc5d284cd035a20540d0928b00be126c16c85050a5a03ea60ac489182a30ba459c3b9116654d49a88c3c98870c2c05a80f102da2d44240868d13fe2d9c3b98b7b281e182c5b94c0f87f61854284430b861603c464d877307720eec5a8836719c233ac3408c4308ee111421d8447181e1422675c481183a33c4134856b0a4e4df47c28c8101524fd45704ce181e20eec0aa4b4181be4662185cc9b09022d9c3408b2301e20e2c3b9846d07620ee41dd83670a4e0554112822326fa372c23e834116821c7c02b830a99371a3407883b9077612246178269191b3e1405f8f3c98e71a2487c9207044531a692d847d05b5315e229844d0bd646b2621cf61255130f61dc83bb089e325c1034b5181e202045a883b9090a2fec6098c1584d2517a607c2250dba07ccaab4bf7a6fa2fda604c7a323312fee2428b5a97e31ccc1874be989361cda5f2c9930ef12f8e24a8bd7175e01ea5ebc0370066133a5d7c05500b24c325d2c34103e60c34398801e8d6b126c39886b4972f120457087cf19012e1e2408c5d149a51dc67845e18bc2400481581d120a52df63a9867711f117fe2ff903296eb0a240f78367261e1be25b5c5b31e6d2da60b0817696b305148ac41d580e63b1c59981d51d712d461dd80f096870d3c33b46ef8ab61bbc1a64b3f8122006a15bc29b01c60ada59cc485194512ae25588a2954b2a945664b35889600dc2294b2b86da43822b4c11d022a15a2593c6210c2a114a590c4950a06018c9014b15850a09b413f8b2a95ef4b846454aefaaa233a256cc26d14452b0e2c484d48a3f147c52c4ab781be2842305d3630c162842552c0a918092a361f28476895b3edc256904c8d1f07bc34740f181e2535a535c68908ed26a60548c28923312242428cd685530aa49a941f18c9a52820d1c11d022a006a0d0c225044607c40d181a1003e063c266883909364d9a48bc2ab0b7e491241bc341216119e614f83128cef1a1c33b801e8ad319e400d453788ba020a160ce39192e1142078c3730b4605f42d085690f4e14dc9d591a3187220dc078816b06761df4113c68921f2453c11340f18ad214dc61c85a302fa1e9c2d083730282059c078805f122e13348f040f18b4605f42b487a702ce0b04078877c8583168c0be85690f4e14dc61c81670b4220dc2de91a327560dcc0a0805300ba1d2434490f90f020b048a787070e1a0b34a0386db27d2359436994dd204a189c229871f0a1e2dcc59185672a65110e2218476922f30e49d5858b06e6050402f84a5099a11744c182270d0e19dc00f83fb005e11d623a8d9308f114de29b81ff0e9114de48b85a3123214dc0be85690f4e26a43a4817d02ce05043a883ef138a03c416087070e1a2054029805f089e18d43c049bf8912120467749198b4605f448c85690f4e245c4d481670e9205042d1875107de271407882c10e0e1c3402f8053102a142430a845113c126a63a485a302fa168448c816b067615a43d3891706e627148a7940093070004a2349198b4605f42b487a70232058c3a480f1828207fc07889c5099a0b043454917921615a22dec399122d0b0e07382c28ad315a42d185bd0ef924169c688ec906f04640b0818f0cf3133495c45bda756162c0be85a10d1243e42de885b106e1e044d48905123214dc23c85590cf211da482d37b22720ba403f93f5120a448a48cc5a11212141c8b691be906f4eac0be85bd0d12044c33ad16d08ed16f687c87512756162c2d08141092a52ec262856308ba116c0c78083006210044ac45698b7a15a42b58cf10b4605f441b85bd0ad215ac67885a302fa19d49fa89bf0b0e16f42b48373138a246494586211306256248cca6b296d19d60a089bf0b0e168c0be85a1092a1d442b185bd0ad252ec0b3808d08be19d40f9938d0f022464059805f12b229ae2968485198d16f62de874893c312142408cc68b7b168c0be85bd106f044c08d8141137e52ec08c84cd02c60dcc0b0818f0122157c1a6920f138916f63a489bf0b4605f42d085bd27ea271438289b5092a2a3441b8d190a0d20de2c9850f0b4e210c42690bf0f2e27822dec5a302fa059c4df84950b26168455285bd106e25642868a8d0a1e1c7c62485a72a66211497b8c0e906f161c24a83730282017c059808d0ac61d4c000802f23b214b41fd834b24f916f6a5d8587092a16841b9814103de02b405583ad0106526406e8345054a29ac2da85bd0282161c24a83450ac6020c39b949d0a1a20dc2484aa58b4605f40b389bf2976161c24a85a102821d442b1808d08be19d40f9938d0f022464059805f151a26d248cc0ad051602bc12a89190db926fe4df85670ad233a2546c50d151a141254bc761044929ae2d080ab14d6)) (q (ReplayFast.packedGroup 6 0x25ec150854712061f7428c85670b4605b43a583ef0a6654342dc8381112e259441a8629101a0fc420c844b19911d2e4bd8547120605b4240875f0fba14642d1890b13621c942dc8ded10f6225c3c982790e9633fc5cf49b182da26d2481c97b0a8e0a843af84810fba26c43b9890312160abc43d8ab093630abc4d84903855e2b2a3fcc6290daa240a2a3c75f09020a842b58cf919ea25ec2a387f9195d139e6f8810d09cd1fe643d890b18c9151e150856b090225ec29d8c170ebe120467c851902160e343928dd8854325ec15087f90a8e13944bd47f989021d7c3ee87f902da32923fcc8bb0ee62b2a150c7f9054113963af87dc854325ec27284810ebe1f7428c95371176210c42290bf219628a40b68caf194e512c5d982a1180528a65658aeb26221c9418f8c1507ad13963af84810fba22ec2728c4702da2ac2272c4810ebe1f7445d8a2909ca05b46574a2989ca2baa506c5270f2125ee240875f12f62f4c2b6899b29c653c41c08a292a1e28349fc85b8945321ec5144bd392f612043af8bd30a8e29425e9c71512f712044bd856d29c61dcc51e4a4fa6da2f4a4bdc48125ca357c6b0897b0ea254dc4218845217e1eac3b98a3d1a56512c14f8c0312464db45d9497b9ac254dc4218845217e1eac865897b147a32bca25891b1806194c2d79141176525eea9b8843217e14640a1839306ca25ec52b8df10e4a512c1eb8a3314361bcc37e829f062a218452782d7022e0cb407782cf1acb07d400d497baa6e211442190bf0a32432c3d58df12622512c18f814f01be35946448c27187a25ea6b2c3cf219e194c379886117ea16bc8a08baa9ac33584a9b88450f561dcc697cd2f14793586a9b8843108a42fc3d590cb1ac63cc4a258d61188d358e52b84e5145135867988c6517da246c32986f922822fc26afc4810ebe32a43af848114a2164c293937d1c32169c6418c61108a0a7c18a83651c021dcc67c49e9855e27a21e1c8bb13d1084e1c6852726fa38646e5821319060f0c6304d5d86a20e7a6acc4a502ad355e37982b69a3b0a2c1cb8373028607bc68e4d55885a16f2592c27f16490ad611082b50ecd353e1b691d09a9b001c00289909a970c5480c4d478ebe25f26a2c3b9011134fe86587ab245134f60fa8cea93b30db40f789d912451fe61ce87488f0b1e143fc45478a321c942a34d1d9a3a0d3c33d834b058e50f269bcb5901fd34761b9895699ff1bcc4e244e78e5e139a5e5d311063e0f3c32986f897071bcc99380df233227d2577cb83108522ee1c688ba93c314743cdc7252a651d7e29384810ebe1e6c0788d1d13c20d4c69e8bab12162f2c9be49e1a90e200485f92e119011e6e69b85a101e21d7c68e84810f36046c69f89e119fe34f24f0d4871002202485f88272a2e1c7c4f0892115dd34fe3af84810a4e4c646784d3d86a60d445cf4bcb8ace2f2a3afc75f1369329e1b0935725ea311c4858ca69a6f168c3af817c92870d542b6859506fe250c0944d2f9e62311a506c35306aa2832695c92718f12d465a88aca9a4f4db45e84d2594aa23cc5e849bf89122ba23afc75f137d2b8e5488de106be053c57180df0e1e21823afcd1d02da1dcc3cd848101e21acc115875e9a3b03c42c98481179223cc5264d1993d23cc45584bf197e228323ddd0cb17a628349ab87bb173d30563798c148ebf33c45708997179215ac3af890e9a2f0e744ce4d13891a1f9a685c14327ea046c683c4b7049220b267fd3f5015a02ac4c84cef8b260e044744ceb872a472a670d25b284d240e481894e834300040d04c9b99720b0c6584c438ea205041bb8395053e0d340fa81bd1321250e1aa8943273930f618a8088974b039c15c4b978e024022127c13b049e4db23cdc481183a26fc3cd8481174a15ac5cb4c1782da2baa60ac59326fa23949ab8abf15c62ac407a886097e33cc45cf4be98e3e2f9608d88a697af0d844724ba5864212043cd8ae10a4e164c0788bc926ea05b45264b978ee633c259fc92719011c4690295088c9f193c22f41a58e2203dc0d2464f8c9e0d324c1c4cd167d250e2b68942840f0ee4103491d923a361a15bc35b056d0b3e1678982906f0db441b4b878a22305a257c523095d233e3ab88ce8aa317642a844b7871e12da335c46b0cd50bfe17f9142939f0dd44e7438381e208c2044c289011108ce1c1823284730d5411c42078776081a2a5c54b02ad05961a4816496fb23e49244b1f86be2c7a335c5df0cd52dd61ba867f0ecd2d4638a89e88f371e6c4f0472d8ad61cb2500c56b06ae04a23cdcf7d090203c42d089b5183a2f241be8de91002202485f882715de1e6ca8b852d19021c7c08d9202910b0b74329911a8f374b843cd83531109261e4e592ce835f06bc01c81fe82a354440a841a183de0682490c52d240523de5d78bd700f1204e34e8812916747742864639877a18e2446c1ef037e2df4179478d87ba113a3b1d1e92705191e1a588f88c3f2fa428442d9981e18ea0f8cf6f1f1607447c040a7814e02943c641a1837a0b64036834c81e303c40d085a303e20c2c37c41f181e2068414481a903de0d9c1c881f1069e168c1dc80890c3e191c377d30716e9191e1c8828906ce261c8c444138512104a30fc3b902361be4155834b17c90aae0df8bf083e32e5c078836703420a240d481ef07220ee404486ef0b46) (q (ReplayFast.packedGroup 6 0x205651387df8ada0f0a3cdc1890f36164c3ef47e194624dd45d447df945623cc5d047af891231b23cdc18901d61e1e0b68c488dc70f2478b895e8d5b121462845258ca62caa195c32b26ea0cea28bcd03281e34421e1c517078507a62c988e483130624075852503d21ab43b9833a8d5b05b40f4c5250b46084c123852703d2057c1c58cb10e4a159c6e541e98b46084c12380f10a4e0e2c2c98bb5196207a41328567114654cc49388430e3e31ec3f08397053e4fd408d80a328d20c4a292c525147e1ab40788cb90b262ed41b0890b11ca32c2356c0030a4e1e6c2b58567121632fa292c16d0d5a149400146df8e4a19a4a9946ad8a4e29842b589272a662fa451a469fa5d228d2292c38b0a4a54dc334c56b14c11496a418842802b005452f424f8abe4942105c92717590626109856d01d61ab42c981890ee6149c9ba9533176a1c941c1418988c2168c36f8519070607f429281e906be0e2c2c986b30ada4ddc04d8265049e1ea43d78b1f031242fc3ef876d117a082c30386e30d3e177c3c3885f0cd21d0c9ec452597ba1484292881517a91b7e1c586b30ada4614a99869f0d4221f41c185930ada169c42290cb0f5605249ba89d306c61d7436f883690fb15b43cd48378b2615b42d388452196461409d8363079e1d742e589808d5b149c1c585930ada46142d38b930d5920563058bc08d5b1a744218bdb217e512c1c144e38b2612aa123c371048d089e088849881d7089c0758bee848f1c3c49d878081d7089c12380eb172a138c2aac489185d138e1a982130cfa51b4614856719dd091e1138247186113361a0836d1c022cb2113c39d044e057c1368dec844f089c266875f04da0e9c2448485101231b46288827031a554463344cd844e09b4266884d0f2e45ac63744cd844e09b41be839d18de15aca9b815f0ebe31bc2aa887d090a1bcc633936318a10f0e3928dca8677122452f422789c60f0c075c39d0b461e04a9f80f10b46543c29982130b1a2dd438687072a1e19fc6a683710ea2050c9d580eb18e620dc11386db067613342589025102a0ffc229929d2885138e1098d17078654fc485858d04da0dc43a8867d09c6159c3568af723a24e8423c44e384da138a4e9cbdd26ee29821e1d53f0b2609b4485852713a634142b383c2809b190c0264a578fda4d020ebc1d71ed909ee2bc827a94a3194c8b8454588ee45c41f18544949f28f4a98433186624b4a51ec423085e10c47774a33a0fe3b940eb9036945300ec1f54a1b80c604824f4c0d3238d237ea6388df1f4a04bc754429d8a3a0a72135c6850e16253a0d9cf4304d606ca29dc53b115927360728573289926fe018893a936b2cec14d8b4493630c5414f94ff0c760fe430a88cc83c3148c0f043bd877a46b2176c2ed0ed9266e34e8c2c92f71c3c9b1496583ee445223dc4bb08f5232e38388ca92871a0c561490da4aa0c4a0d7c3770b1a4cf40d742b58fda1e640f382b491a71c94978944a80ef0d04151807691331d84a0542d985b218fa406c3551019144e1a088d2856b0dd415a41b9891e144c0dc4187830e06243fb41b38d3a06ca3f1c52b261906ce44c87e3112e1fd40d949038b3604f46898e1c874309fc1d044d18af6134246cc36d11b1099e1be8267074120d61b1890c8a8f151c201480da5124a7a3ddc26305360fda3a5d39f29291c561ba82248ce30dd434285e90ecd175618e8ceb0635151e41f85468b7307bc1ca89cc8a8f187490282568a7718bc460450b88aa185c22644e7820626da1e9c10d02162afa1e1c5270ce10a8628c8593070e1cbc273853b1b95084e10982a11339084e109816d0ebe120410983c307a614642c9850b0a7615b42738a328a17120459f43d382da320c4cd892687870f0c10982a102da120424483d289cb1c3c12d43d394aa15b45df88450f563cc46318a55177e210c85f85931a4a30f4a258c2487871d7c150848119ee084c0b68a511336164c2938e190b4e318442190bf002a308461e93751799084e240875f04260f0c24085190b260f4c29d82af09ce2afa1e9c8bb2a6e2bbc55f43c395ca1f3c64142138542084c2408489055e2ba2109c4e504260a842408d4707a60f0c2b689e887870f0c45d95371086211485f87ab002a34645508c3d15c50f4e5748a550ada22ea109c4810542084c2b5848919f9084e15085a30efe0f4c0b6821287a71d7c24082a10426000ca9b8843217e37c442290cb0a32142c2dc83d318f2151c64345b994ae1c5465743d3a1961eac0a185b9002a0f4c2a38a3d1a5e300c5d9829f0f620db40008d3e8b7332b438a8a548a171d7c24082a1000654dc42190bf1be22114865850b1466322464390db123600545d586530df22fd2285c48105421d7c0019537108a1eac42190bf0a16295c67e8f31149e00546328c3d184d142e2409537108a432c42190bf0a1600541e99537108a16e41b28315053e1eec0448e01143516e6a9b88450f56210c85f85190b262fc46b18e1917962fb2285c7ab14aa349c79883670a16318a109c481042615ac678421389020a8410988bb137d151e1c085d529621ae48c242138ebe1f74a7182a10902084c1e188bb2a6e2ba45758843108a42fc3d590cb1be2005468c90db157e2a845488c3d16a1084ea71859309021d7c5288ae51286084c65443f187764522150c75f0902) (ReplayFast.packedGroup 6 0x4de425f92c483ef02c448585a302fe02c42c180f1055a06244b680ef09b20e641b283b90e724b6c8ea81f7015a0eb407b83e5034a4b1426c85a30a6a0af436a820a857b13642d185350a1e0ab40c482c707721dcc2c886dd0ca6062c15e84fb089e31a437988791ae219a42d342bd8a1e136439c83b906ca16443138255087e0d042af93b508da1bcc2d3884521961d6415e8a3a83ef1ce48ea83b9055a06242d183330a6a02040fb8527099907de1b286cf25da095c1a081f70c3253fc00f44cda9f22fea199c58307b2036427d8125089e1b5431b820b8c6a24d2092c05708fa308c92d833281b3095c36593ca816303c415681890732168c05880ab015a0364146823d0e7a147c0bf40d9855a062405880ad015603bc26c85a301e20e640a1816101b20dbc61c816d0f8e1cf458187030a9a092409286790efa19f449d92c90db904961568189016202b405580d9187205b4078836f0f8e12944b684cc81b302c40b082ad031203bc26c81430b4605fc1dc80d9053e341c8f3958d0e750366156818901de03c44b6820a8163036407782ad031203c42d1861f0db24bfc61c836f09b20e64058932502d502c636986db051a25b4216831b0efa1ce449d86510e1a02c40d59419024a5164a92461f855a06242d180f125fe30e41b7896d073205b43be893b0e1a1c1c163825904ae0d043008c4303820c6c25291de8a9b1a9c3658ac30ef903662d180f1055a062406c828d02fd036607882ad031225b407784d90b4605fc1b283b901b2082c14f854d23cd082e2c885a302fe1dcc2938a670416169a2a6c73b037e1cd493185b72769036607885a302fe0ee4156818912da03bc26c85270b4605fc1b28533055a06241cc80d88a3f30e43814517a20e095a272c4fb09ca095a078c5a301e21e02195d05506561ae435e90a2865742a436190a485b742542708fe4857b1eac41b40f187720ab40c4816d01120caa06cc0d9053e045c30f40d9929a0af41a080d881df0b6c28f85170ebe15341568189102602ac05680ef05b603c40b6816109320eb41e1850f090a2f045c98a48906f4ddc7008b1a8a9b0ab40c482db01e205b428f875f0a9a149c3b98a67041637722afc3b912be081c92e8e27089d153618a8be50236342c15587310a9a157c40ac18b08f1204e156818905b603c41b2851f051a0e642a193f507720464611834119c20552077c52d14220f0c07747a78776257a30fcce12869147e16d838302da0cae293832a81df03bc00d432b8b260caa271c61f0a09082e42287ab108642fc57b856709c6378410544e584a64444887861d0c01133618d91de85b70ab40c485a302be1d7c16d817e87871254a2b42db87321e9c61c83ad25fe20e20c4c3cb031207a407582da85430a8456442db855e0b6c3b984cd12160f0c4f042db899a168c28f82db099a084c2d18779062a0a7c2c184e485b7168c40a8779099a084c4fd82db102520561508ac69027146415088130ada279a16dcc3901ea0d9438788ff05b5147e8d18176899b13343b9824f13c113362668b87108642fca2545178ee6000a1e5c0eb079625f2271ca350a3e4df21e5c4e30795144e28b8a5e89c706240f480eb0a2603ac0f488150ebe1dcc078859527c21edc3d584e30ad612144e98cd901ea2842271c59527c21edc865875f0ee603c42d194cb090a143c2718495142249e466c8933178120560f487730fbf07f419045138b4605dc48583210ace513c68143cb831207a407583cb01d6144a3cdcb4123bd144e3af877315ea03c454983610ad6164c29385a7108a432ca9788e50de62bb49b1848515a9138e07a817687974b9448584cd0ace0f2a266c48915f50f2e293881315e50f0e2b5856d13e1093e2b5856715f907f62b585671a09079631781e483d32fbc075818903d22a8c0fe890f1086093c1c7829f062a222a127c1fd0a4e15ac5fb41fd8ee630c20f4c213049e07f43e783c3071e0a7c18a888b1086243c0f443c389122ffa127c5a302ee093c9d583bb18e5093e61c8365049e1c3c47f80f505b70ee4147c1ab05b5093e0fe8595049e228c2448c34849f07f40a087511086430c4a9824f0ace2fe418a8513096d093e42181fd0a4e093c18a8bf6849f2fdc1c7829f111507f62448aa883133df4075c0eb031215520f4c489188103ae0c480eb03d206245f741e98426050c2d1877309c607f42c881e90a320a84600831502da28942b68bbf26ea0f0c422884717360c7c3d587a30d020a3c0e2814f11f230dc06f84b72796133429a8081127a26520f4c56b0b461dcc27181fd02da54dc42281e90d020a3c1e5856b2a6e211c3d1851906ca0a843928a1507ae0c545c141e98ad654dc42290cb0f5614642c881e911ce433c06f86f310c24dd43ef41e98ad654dc42387a3108a432c28c83650726050c50581e906c254bc15083cf0de62854329829f10c2093c06f926728522862271c7730726050c2d080f102da138c5128967173507a65058a1f06c207a2271c56b01e20d943cd84e30c16149c0178bcf274212dc5fb47df924e2e3a3cdc56b0b26282c1b08527124e23941e78a15143e194c14f8583092a093c2b19267005d138e50e84e3185103ae0c480eb18091b7e2df8f2c83130624075879b0f0e0e0c36f838b09121f7c51746df8f0e0e0c1c58815071614643b987df0dbd)))) (q (q (ReplayFast.packedGroup 6 0x2892013c015004e1dcc2aa4127818205b4013c027018203ac00a82651861009e2c98127133a084c00a80c101d6057c01394951012209c4518485185206346094127818203ac43d8027980a00560938027002a1dcc06080eb0b2638641328a60802b164c06080eb024e005429385a70ada0cea00ac843108a42fc3d5938b0029049e060816d004f084c2c980c101d6267401382c305a2121429385a70ada15ac51f8a4914c2063443d8a5a804f149c013838b0b26030407581e104c61f741c185a103d25254136837d024e20045ee853d217e1eec3b6848519261c7c66c811b1241098e43d81e984ca32e20f0c027133a084c1bb867d127607843ee818d20490786109899d06ee24ec37988d2804f149c2c980c101d6009c0fe81e90b4d009e4ce82130b26030407582ad02861d441bb893b0de644e40c487dd0706009c45185a7051e32c429e87bb1916098c1cb93f50532493a013c0c101d606241c1899d0d6612041c5859310862114423884d217e1fb441587a30f261e5c3b794950d4232c45da80e7095e0784a1482b9004e04e20c4c18910f632c2168c5930586228c1c582d1196223d452c42d18b260b0c451856d14b10b0e422884d0f561e5c9c59495147d07a64268797292a326a0c4c0e709650306060818903d22acc132c56b0b2628320f4c32101823df43b98af481834b94060826503d22154618426587120b441c187dd1692430c42180b501820b0c4878485015233645ee8c6f08b214b4293826519720eec7c442c38182147c61481e9058630c228fc0c10fbd145e30387c081830304190c2bf0aaa0e24a2783210152145c29383830b4602d45ed8d0912320994296923b1f110e265a487bd11360e2498845178ace340a288c72d18dd12ce2b38b87091e14442594027804e541a272c2a51aa913664b792a8899b07bc14483670df206a45a144b7a24e243a1e3c09b078d129e3928a36894b4ad40ab446d98121eb2090c055024111661a88af5161e30c2221c28b22250df61be8a0087ef19fc38a426786a2099a0e0c72f03810f5e1b289b0879715cc48f433380022342196c52719b50c960a285b885af050c34742d383d22fca0c4c2ad03110b4615683ca85970514540426384c60fda053d0c3027a0e3452380a70fed04a62c98128857b1f6419242a18c8a1a8c22c886e851f228c5ea425ba5ea2aea094c3810251093e8ca84770ec2551a0f6c6212501049e01f8127059507064ba8df0834f383ca3989150e3e1c42053c0a703d903d60a38d3c80ef0b44958403f807e168c0be8077055a35140c4407780ee084a060c5a3114902c60df867880ef069c29380c100ee0ab40c480b101ea0a3418a856b0b2a1e542d340f5818202c403b82ad031215acaa1828d07222eb42b585950b4e210c85f8e0f0e422114865954306c254bc1e786fb0cb203d2058c0b1121603042b585930b4e211c3d181c1049e00fc54a86fd07ae1c7c4538103132a29c2127c8470f46211486581c1062a0a7c0588c3901820d9401f836125ea1e6c53f41c1818215ac2c985a7108642fc970803f158103d685f90c3027a0e348a89473269e383c0f381050c0e172c3c287f68183149c058890b00ee03d406085950ee60ab40c481c103fa169a0e0c315051a1e52060c773018103d6058890b007e01dc3b980b101ea0c5414f85931872149c1b2824f0b4e211c3d1879b150d03d60e08ac9124e093c07a8a11090a2b7a0e0c2a11601069e2d1803f02f901de03b8212824b0d7c9eb952c81df16cc2da894281b342d4354407780ee168c01f817702fa0d941dc8779187203d438788ff051d01de01f85a302fa0eec1568189024a168c0d38343096e07d414f839106ca2c0c01f817718721de42c4831500ee477c06c80ef0a2e238a092c3bb0772168c03b82310e7200fc09185270a660ab40c4839102ee30e407784e505ea07040928ea283830ab40c482571e66443c0d585e10d1901de1dd8077016203be15681890b46069c0a08c39007e45d40e0852701dd07061c88365062a519c6b28cea81df30e442980ef272e16cc30c81ab057903be61c88530b461de42c482ad03120e441b283b901de09541a0889904b6477c169868d29ba17fc221863e81df3ccc4af868c81b322648ef84d503821292058c03f25c901de2d18779055a06241c88365016225dc34180770772502a058c5a30ef2069c156818907220d9401f870d0e0e02c414f831502ee0d0c97f86331322047415540b18772168c3bc87070e1a1d841568189072200fc0bb8c390356036405880ef221246b415e808100b21424222847681df4bb412b81c10c0103662d187790e1a00fc1568189072205dc61c81ab0e0e0d949a6942d2832180406c81c101de0af6103868c848f0a7c675800105ad082e20d909a83ef3bf475984e11de506962a49316822f09e458c40f1806a4f22077c25704a6184c30040d99aca308a01fc03f042502c661181f5094d00fe2d180b101e20ab40c4803f051a091a01fc0b11216168c0bf80b103ee089c14f80f1055a06244b680ef09b20e640a185a306ca0ee4581811719c2069429a80d907b205841d68d0701ee000401f41a5855a0624105802f096e07d400d80f707ca4b1206cc29f0a6a03648ef801b08ba4e04365952881b30a7c0d2832d0e12007c0df80d8848f091c3be420b87b2) (ReplayFast.packedGroup 6 0x1dd42ab855d0b5a1ddc2828003220e38c471a84db1c851e4630f879112c60b4a404c9cb25551fe695f87588fdf478c2af44d382ee007436181ef07220a241b381412756347c37c821f01be134c329821d03260d7414c82b30fde2224a5646c58d8a1afc36390ac8fc33fdc0e98ec281630e5439980b0802b005453147df802a52323ecc01513351eee00a89b484230054108460f802a183a3dbc01510491ebe00a8c748f370054a5f4795802a3e323c8c01517311e1e00a8aa68f0b0054537475f802a33b23aac01517f91d2600a8a388e5f0054622472d802a31fa388c015193d1c3600a8af88e13005466f4703802a2b6a37dc01513d91b7600a8ae68d9f005456246c3802a2ae235ec015159d1ae600a8caa8d5b005466146a9802a2e9a351c01518e11a8600a8c4c8d1f005454c468d802a2ee2334c01517cd194600a8bde8c67005459d461f802a2ca2300c015162d17fe00a8a828b9700545a945b9802a2e2a2d3c0151485168e00a8a528b2b00545164593802a28122c8c01516d915b600a8b888ad700545b0448b802a122a2b3c0151a1d157e00a8d0c8aab005452e454d802a34022a4c01516ed14f600a8a208a4f005461f4521802a302a28fc01519f5146600a8a6c8a23005457844e7802a31aa269c015160912de00a8ce48967005466a44af802a332a255c0151831122600a8bc4890b0d7c454441d871a166c2cc88950f6e383c0ae871f09cd0e261c483cf083a07447ef84dd20e512066de8e6b09ba397a22cc53109a5107681884dd1fa50f3e83b81d120650e268088fb1201d0e0e526847f14910c461c0831086fb19ec0d480ea84b3180412c433b8ea61d5400f4323816a3a7a102c0151859080e12f8d3b040608147944321802a2f620f9c1f3156a1bf455d41f38dfe07ca168d2d50de620f47159084858700549d242bf949e28f4219842721250af676980c91e790ae600a8bb924d63132147c015127d099600a8858849b0054126426397220a44824425b818a0334750422184422e0437f8b3684431bf43808b3c8427005465a41fda0861d1c82041c386a20af200ec0150039068600a8c8e831300540e141298b1a2dd468e80d505ad00fe464887510ee42fc3f693390ed9005601f8593044223cc0948189073a096c46782210b2612ac109801503422e8c30581fc84b708842c981290956084c1b18015034214649ba83cf1746194c9e581fd890a2e72094c593002a06240fe81a102521dcc29387e0844306840948a2a802b06240fe801504261a0437c41fd8f5e068629381a0806300c47e841a183fa15b42c981a083fb07f42b585930f2107f60fe812914c107f62c981fd03121dcc094833a83fb15b40d0c9a50b4d0626a6b8129834200fc0c483810b2604a42884189842606240fe8129007e08843ee818d0d5908861098189034200541cd8129007e37b413c8ba083fb06841c08593025200fc0fe835311d2159c63341fd8426062401f8015073604a45d041a1834204a401f8786834300fc0948ab303fa00541098189073604a401f81a10ad622ec3ee8ba106c21ab429684b710a107f600a821303120e6c094803f044207f455a8a8b0b260e042b3852106a61072110c015042606241cd8129007e07f45568ab515161dcc2c988a3157621141b090cb04b507f600a821303120e6c094803f0b2a06846338bd7174106860c48129007e3df43b98c6e831304a401f87ae8253084c00a81a1025209941478593070252544008803101242fc8658827265e1c7c0c4856b1402505ca9b850f0de61f74a5b84950232020c93c4189834252542428593100242fc997871f002a084c132828f0252062443d87dd05723362094c1a103120d4429381fd0251062600a821304c60e6c0d08351073a00fc2d181af0b26525487e88010d2e42fc328932f0e3e06245448221057e1f740c6826507320a3c2d08839031e07a40569385063201ec902915b29ba2fea15fc87b034107a61cc842d037e440c4aa83128313149c0f48189002a084c13181a10b26525440090bf265e1c7c4048827114620143c9835121fa1a5c01f867d073a2bdc3fc93f502361b7412088ee8313098c10981a106ee24ec379839d03121f720f4c593034252544048827114607a457642b98b420c8c490428f81564bfa132c9b30341098e68b81a084430ddc4df41e99256068613281a1044200540f4828d0ee6084c1cd858b007e05b454d8369094a2a1c1dc8962844307a4110821303420da415787dd002a0a343b9839b0b1600fc25284850a4e2f745bd8cd904ea06541314221802a084c0f481a106d20a343b9839b0b1600fc252869517ba34145bd8275032a2e5a0f4c527034212240f48c9102da1f3c15f41e983d206840b68489051e0afc1098369002a08843cf8b792332121406f8a1119ad0a3e3ee82af034205b415f42638a5a4002110d0bf2186162c5239473269e383c05181030d2e1c7c97f89af0106055a0f4c5270b26122468180e71146211c3d1919916f1078650890c726c506863a481a10426267433e93cb167106862d1877d002a084c4ce839b0b260ddc49d86f3034221143f68cb1176a2e945a641a1914632c2093ca030d121be2075c1ef072a0d3c16380c1851607bc1ca834f088606fc0d0834b0441009e14588d8802b164c0138127002a03040758e1904ca)) (q (ReplayFast.packedGroup 6 0x16340a08751092a158c0c486f3025205e20dbd413095d06264a785c90cda52847c2418186ee24ec37981c30253037c0ff40bb878e05fa057c567078e157c0bf824d02fa02bc4e7801d05a502be2c688790b1a2dd4379867f04be04a4290822303261a8c10940498ace0f1c117855f0146012433f817f129e02ec00e818102fa097c33f894f0b1a028c0578521042654e41a8826d1002200c3aa90bf05361c9c99785410569060612f82d30d8602be05781ef07320b5c2fb86e8817702ec08cc01d09cd02ee0bf867f129e1bcc10981a1070235744008351053622c40c980af017503560af81890e5502ee11982048093159c1e3817f023205f42af86d3003a06bc36d83190176062439c901b210a17640618ee913964aac81c804903a242240db8f7f081a261c83a40bb8abe07fc00e8319035e172436d83770b1a1d4406a80bb0a1e0b0c19690ab0e0a0ba4884928b28d6188405f818110f50b0e06a85a106ee16343a882c3139620e4165937125160ba48ee8506859720e4265809723ba1412161d30508aa4a2c265890922d902ee2e480d5003a168418c81af0db60ddc2c680a30ea20b0c38f82e9227202ec26b839f059600ec1e7854309e6113a1e7c39905210b2e3a8883923ba03fc28682cb086e19f423b439f939610fc41c88b2817702ec48489cb01fd0ba62d08141092a131459085630a0e020c0b1808f811e0d32161c0a305861c14262907d202202ec884928b28d618845d7925f20f20f3c8199071081a21c2161c2e9017e3d4a132c51d20f904660be8119018a00740c487390632412a08cc0a302fe16341bb85190732150c08c934d1866079c00e81af04ca0936161824c84cb007418b8e091ff63b4c15c8073070209941cf87bb235514660bf828f0a9201cc00e81af062e1e447698809277a06821e3c55f0ee6159a1c2c6c302da1652184c0a9040908be0ac817d0abe1dcc3e7871082b70e1409e87f703ce056a04fc09f040705b43c0409f8ada146400e8c6d01c601cc0bb809f003a31b428c93370d5a0eec1d98203000a0c2492d847d1f6a0f1c134822e86133b4c755826904ea00e4117c5271b3e19a2101c3970286027c101871701f2005c00882a5049620dc1848ed3045e3f2c182827503de19a2101c397013e3aac7da92ab10a64aa4134830f04a6149a04fc3b90f01016e1b5877300b60eec1ca8b690772196c1a7809f0df2264c15581bf10ee095204fc3950ea20dac02d8b690772196c1a6829919d61dcc328877316d20ee41b5805b0ea2196c67585890776027c128830f0dc60cd410186008cb70d04425409f86d61d441dd839519d60d3c12a81bf013d16261b5933f0b121fba04fc77307720c841dd809f0b26080a04fc321013e3ca47a78f4b0d761eba328c3bb072a3ccc9388255037e0fe48bc85e70ece16141018a0f0d52196c328487784a2107e883830e88330fe420f420b90ee082c20c8ef2903f451c8a943d3903e0f4c64146df8dbe498a129c25312ca095a0e9c8d5058a074c46248afa0ba1adc82f420384062ec2456c395121922a642c816a8b4734740bf409f813e026c2d148a3914604c40968e8c91473c540978e8a911322244d64899a08223c47da4889920200ec866484798da038c42348859d6a04b4756487da0223f1c0978ebc90f73d1c79d8f451e9e536c7a546ed8a56205c376930c8a430e041c5852090f30dcc0ab46a384da0d44a9c875514ae200a350c7270e590b4e169826d0d411a0e07286a28ce7027404f8a0e8b271a0c33945918b2602742c8468786da43b458486f31109142e31d850b0c7d0776343887883af075c7528f83039e3de20ebc1d71d3a074474d41d783ba075a20cc87708323bda43cc3db23dd21a66518cd7115a18bc4344877841610bc20b8ef4841710cc218820a90d321a4403486f85ba0a7c18d465d8cba41d242fc4db09ba3fba42cc32f27fd21362bf86708a3f147c2128b5c903f0f4c0848ae48d2717d4349451f8a3e109c2078ef48a3f3bbc20d908e806300c400f4347868e207a139d31f07d2213c4bb406f80de32b428f913104e61f3c64342738a3e01bc656817115d2216467e8273078a213242cc51f00de1dd4656427380de32b4636851f0eea33f40b9947714a901be28f885514aa44cc0378cf72a42430c139406f90aa295428f913300de125428f852b0b3a3874139c80123062dba037c85514aa147c679852310b2321c1c094d119fa05bc574859b00de09cc636406f8702148c0738351292a1c049858823115e241c402872300e601bc3c995070e9d09ce42a8a550a3e05bc574859b033230943a88141073a1ec45b7829717a201cc13983530b5a0ebc4048ed690b3147c42a8a550f9e44ca42ac85f19fa147c42c859d070226343e5880119e642fc295885515d221bc997853911ea219c45f8c6c90df147c38f8727136e046c643485f90b2147ca0789c319e521665b18cf690ab2d8c4c6892919ed21360b98a54908f31b40738a64908b1c94a7b4843a87220f63d58803131920e624a849d01fd20de216948b0035209e9888cb289f313e44e48562904b05bc507446d81c611b447345578a56276a21ec59b071a23ac0ae41459d623f740988fa681b3452c06c405b87220d1c1dd8147028a356c00d805d04aa017c02d8141028605dc21e85569027042c0868ac68aaf) (q (ReplayFast.packedGroup 6 0x2f0204cc10715aa07845e0406b80d62b54259871f0362029c08390e901320e0409e859b0d2209bc40589851002200c60990c3217e0bbc9df8a4728e61dbc2ce8c7d0146029408186970c0e440c15089b7240a3344286848d199909be0838bc080d706c4053810721d20e0425981e1065a292458683a110061f2c5e1859900d5078625981b1070237a440187ab22820b2a0d8c0a719b1041e0538cd903c212cc0838a4904de05bc1ab81b101323164557839b0b3632745f5426f8966041c5248357036207844a48b31189e09fc0b78aaf0b36327404941e18966041c524816f0611041e0838c7d0af20e04259839d11ba08e443394d10b2e1bcc06f815f219a3342083c579070212cc1ce81e106da0a7c4c68801100642fc3d590cb2622239c48d90cf02be037c32986f30b320b7408390af08ed07861ab81b107022cc413f83a5070212cc1ce8801100642fc8659311219e057c2cc93028363029c66c81e10f922b541a884b3036233420f0c4b303c20b2c1c095391002029c04c8ce709660d441ce814911ea269c3e585650a720b0c66e94f70d021c7c9508a8d045e057c0c789b683c312cc1c0816f126e29220d8c3812a72200485f839d0b36249470782d313550606117815e82bb455c881414f9a422152053c4b30ee2029a09dcb6302bd029e66b809996b60a041c081810132029c1968a4906aa0e9440187ed0f56200485f8159073a0adc87c86890de6531429d815f04e62a340f040a78132029c1968a4a814f026425982cb16b60a041c083a5100242fc4018cd90132050c017839d0af209ec053815f1be250bc63e8c130f6252a462840a78f5612cc2cc8df919a1026656a8099149204ec1ce8b5b05021acc2cd944f182633641ab83931a3601cc87e8c7d014626aca7b869702061c7c0539102827706044dc839f289e1acc5ad839d052e0a045e08c1300e60d4c1d780a7836221a204ccb5b05020e0409d8355074a200440190c3217e061c3d58ad50b36513c13791fb02ba4d3c0528699064e33446f08573101a2f04210814f18a2026406882b505ca029a193c4b3073a0ba20c0c32716b60a041c0918300e6200440390c3217e1f5c2418ad30b36513c0c0946302ba383c9a78c1118fa028c081871f0d2e440c0d8862f03c50c9e5ad8281070212cc0b78a4906aa0e9441e832710010ade1aa802f070212cc1ce8ad5178237849b6809b19a214e40a5876d01be1c7c15b872502bd0ade2cf8143179e125429589b708ba44ec1f2818e84f70e0466c827b178109ce259868906ea29240178ad5056e09cc23b42b78286167487c86f306ea2f3c47f89fb0e0a117422d8c51003e063c15b89b70e6631f2137c59b04de304a1cfc32d15a90e4e1ab832d277e2b52196c16f09650c9e1c08149280a0b0c0834309855a183c1c0835707462004a68858106de0c248d08ad686130e741748cd085df1f1466942eb8f9e31f2174c59b071a430c85f94730eda54ec169c1030e3e26dc0af42cb82de292215acc7d005e1ec40a08a4903de353c93a410787020d540a493fd084212bc1658771020e0ad41d242cba7fa26344018797113a333c1658df919910b2e66784af07020e742cc931102bd0b0e25790bf14920e7429c857319924cbc38f87250e4e057c63e859d092a14ac4db8e1d02362b4a15ac8030f5629249fe8cc6820f0a1404e885480d70e7415a815e80530d5c1c083a3100242fc9a7859b218647ec4d5880321961eac473891b219e36a42ed86f5005201ac0838105010a1c8c32185b0856b0e049888a6911390a6e4518f1a84673c4478484dd1e25005600a86830b2908be2cb8844824b0c9c092411f85f2018408f924483830facaa983e8823f08bc0e0922b05f201840d893050c4a188c105811f0b42140c24a83b9096605bc6518a4907021f2c668411f8206047c06d85030b1e1674381872d23261ee43fa86a105dd08be040912b2456405a0f0c52319a1070627d922b05f206c408181e1045e114c119870903821cb2119c2f92ae64a32117c2f92289078691582f9081a199c10541d180f24c24040407f909e17d403f84bb08b60faa0c5c5830676007c0c584bb216905ee144836721fe1b242f38418817706840bf8119017615540bd91d7046105ee463829b06b61c9c1c3813b0726038ca3b80490a9a05ec7a1876b0eda08141dd86970a72053c3d487f325b905ee071835b112a225c3d587ed0f46530ca14875f03c212ca05dc01d02f61bec3a4859501760e343a5829b1c1e3d5c2d3889701521fd429e83bb05d60e443fe81b106b24304507417b8f3600740e886c30d9e0d6c393823300921acc11787810e7207ac0bd83b90f52412ca61827104fa1b743c384d30d1d08ce1c3835b21e624dc44181eb0d7908be0e886cf003a1b0c463870d0e4e0a6c1ad879b0d661e040f587a90fd621d4a6186dd03c225e438141eb8e4e0e1c14d90bf0fe652243fb876b05d61e1c1dd81e726b107460d09461015208140e880490d661e041dd801d072252e427341d1803a074444190bf2639074687984e683870d946a5405b80b64fd20c4c54909ce065419041818b36227a0bcc59b135503561ab83610d1902ee3938748815f0c2428840498ace0f1c02480af0176084c08c817d003a157c1c08d5d10061fb418c81a10536060406a81eb0a9a16846ae88030fda) (ReplayFast.packedGroup 6 0x41f2207c4dd0cb900ee110803b028907460e88220881b023405942dd87420b74a1243f585ba1d321f9c6b50b250d861b18361141d0fae1ba899321150fa652c94d114c108961b6822487cb3d0478e84dd1e7d01fe2ce807f26190b6e16d908c84e30f94147827116390f961478b5487ab301c1348b4e87a310341ea43cf881a0f421e3c40d07e90f0620683f287671034245406b885201aa038c07100d50ebe23f806a874314a4035439f890e01aa1c9c42700d50d26212806a868f10c4035432d8a3601aa193c41b00d50c8e20b806a862b103c0354313886601aa184c42f00d50b76318806a85a718b4035428185ba0b4a0abc14102ad087610e828085eb0d241a342ef87221332176c59d0dd909be2c2826e841b083426a4197841a54620c1c183032d0bae00283c081271a44049407f8af616744db8495219a18842679153000a01fa172cf8929823d8a0f5c42300d5029605285390a821d740f5888285bb217c7f584e1214d0b4e7f4909b09be427a167cad914890b2e3278562815329f40548b2280eb01d403542c3822a12620d1c6b50e62466c3da845d03450afe7ef9077025e3b8a15bc6c5056e22ba15ec4f709fa0bc20abc36f059e055a15bc6bb0d82418a12dc25b28c90ad615e80cd29dd06ce0d994511e1d0ace75480c51d310a964609494851f09fc14741b180d60c7404081b085333d740968f64851f0a0c1348c0c851b44e422f4281a1021afc821427ba6f6454a139cc0f26dd05160a2893d025a04bc755426f8e0a125a131c50b04430afc22a806a843b1b1c35d9046841f45fc34983ea841b15fc00e420b84fa0a0c30041fd8ee60464a3b856683ef01cc2a441e58732451c40f854705be1a920f0c37f120d06de34a849304423ef20d9c0c3017e3a42018c16f02da00c43be41b1a6d23b7420d906a832703140658f0e817705b405d418d8daa11da0b4c453041601aa048c20f0d71020e28e82f480cf019c01883ef0eae1acc024839703fe020c26580ed097a130c01d894f0b921b2c048811b249a4aa40aa4091929e194c4e281ff01be163400e8751011a05a49c08521051e0242046c1430ac602340b540918aa616840b480910fba05540f3851d00d204e470b905909ce0c8410687a080cf00c41f7858d028600743a8800f03fe132c25e84c3138a253c2e4866d0daa1b2c22f856302d2055402b82570f2a0c740fe826280630074018806710b607fa03dc44f0a3e01aa033c01d06ee24ec018937b0eae1acc02483970ea2019c2a9845d031a498c0ff807b16b2034c152816b06260924059418d8062019c22e87570d6601241cb801d27ea046c05983770eae1acc024875103fe01ec5ac831d0cb501ee0ff867d0ce9019e33e8377127616340a1801d00ce16848cd8e0b0e31019e1bb893b0b1a050c3a880670ac6466c25080d703fd019e33e9324806319f43ab86b3009216345448031254210b2018c18d15120ddc49d87050cfa1d5c35980490ea200c439a92c90c42019c03d80530cfa0ddc49d81ff099613149e5818b882201aa03dc14302d2062c2ac808d0166020c00d84e501b9019e1bb893b0e0a063439a862125922a2433e87570d6601241cb816b0aa6499c035853500ce01ec10540678c42188c0408066806306343ee867d0eae1acc0248397003a00c40b5855324ce01ac6bf853500ea064c95e831d1dc1064e04081f680630ddc49d870b15121c1433e858d02861d440c98169006206c4046847a836302cc16381e88317499c25c84bb00d6101403d841080631c2c382803108b6062a0c9c05d11dd06361bb893b0eae1acc024818d0132135c0ff415b89d614fc274410786de3562053c3b107660d32044c5830af2432c41a891b0ab22942035c06b0112328a052c38705d9026608d93f512b22684a5b403f8a3a1c942cb803e8113029c0b880a70eea06c40448099014e029452481b706b64e8c798929f01c615dc66e8ccf090a2f1c1b381b318360e4414481ef0df206a410f8193043a0a6415987eb0fe2056c3d28c7d020e13342ce91470dd906ce04c80a5149206dc9d180890366029a0dbc0a5149202640d88c5b1b520224053809b173a1ddc62c944f27e22faa0d9c777289e339a0d8c0890362029452483c5014e1dd466c41b185d6022605380890eee2b72044c1b715be02640528a4927462abc1b281b1153e0e4489b8a8f051202240f786f9035221cc10f41b184e206c463e81b314f506c60db8adf014a292404c93a3155e0d9447380df053e0c540e18e0114f6064c3ea807303c90266053877503c209bc1398ad503621ea486187ab014e029452487c5083a026462a427383c206c43d580a5149209bca078ad70132314a137c1e103621eac62d809915bd07860b880a6836f1dd40534107814e02945248ce30a3a267c085810683631ecc44780a7014a29243ba90f319b1041e0b88ade814f041c0528a490ee612dca3b860e81331f3c04c40a5814e05cc05380a5020f157c0d883bb020d06c61dc80a6814b029c052801d0c1e0da42c5856b03620a341cd8489094a065413a8081222d06c60d880a70ad612ac134816d0e0602a40408073076a0c8a0d8c56b010201cc053816d0e0612ac05480b51d41041e2b580810506517a053c06b194502960358ca302e606da04cc8a118f901ae03581070132383c44e87970b76))))) (q (q (q (ReplayFast.packedGroup 6 0x15d427382b904250df60b7816d0db61e020fbc1f71da50d2e1be816d06961f721bec16f02da084a1a5c00d1bd90ae61d390d32231080e0b782030d6605b400681a109ce084c024875f06f625aa101c16f0405024634682b90121038e0718554869315f49504337a41a0f1a196c39f075e01ba123ca29099216cc123800f22a50b5e11082d708ed0ca62918cb085fb21bc18e42ed85da0e4c1a48ee285db3b74189906e85af44b4324822c85872dcca1c89fe84ef16b4110408f811e158a138c72726bd09363928988848f16d41f1845e83cb0d541a98a0e81cf039407389e480d701ac82683931dad038e071811883a70e841fa41b7914a05f40db801d0776139c2af8321003a06bc0758548815b02b439741b782fa08141dd81ef05fa253a052c7270dfe0d74052419587721a5400a80fd04223ef20a8c1d319762dc20a7c45b045904fe0f783950f6234da075c27701d504c62c1832881ef07f43c240eb832a00b2060c373018102b63e786c28157036c27f409f813e02ac13a8bb481572d3404fc09f001a5334126827904fe0dfc4d194d110020ba4589409f822e093404f827904fe03da04fc117049a02b408b824d04ea03aa006c0ab04fe027c0b78a3f001a027c055827f02621dc465c4131815609fc20b400da81e0032055c0ab169902b63b88b568157027c00682790156210c41240ab84e2008412f80ab053e2762055c09f02de0a1400684a3092602ac5b28a06815705bc3b8884314121f244fb409f849a09c404f8020801b09c4010800d049a027e2d18780801b027c13f82710042050c12f80ab029e05bc00681311482091c2bc87b1127204fa006c271029e07bc055859f013e008412f800d03ca02b408d87e2815b008413880ad02de09fc0af832d147e11b462440ad828600bc3d8400d84e202ac3ab802104be05449fa811b136e003405681b7063a0b0a0a8c0ab029e027c0a8815e848f0cdc1a5415184be0084138853102de07bc13f8397028628fc3578ca528ee14748d385cd18921bcc329836d16fa091a0a7c09f04ea09fc5da40ab813e09d413f80ab022e03ae3b88bbc8157027c13f8cb904e207bc01083970286097c3a883cf0ee20b5c1ba87150f620a9c2ea8685132624b40df914702c2444c176841e813f03ac04f80ab16ae1dc420b40f78ee22c6a055c0eb013e05bc07b877114120d54055818081ef0a1404f80eb04e2097c08b8b8d03de05bc38a8a070d120e040a7409f81d609c4010825f049a172c2dc81ef050a0fdc04f40eb8eae09c4010815102be03dc142840d015709e4138802127ea02b408d85a104be05bc055831d055603ac295930d136e0b7c0db82c3a4b60ad20dbc57b0ec64332075c0fd036d02ae13880210286003409880eb1625003608d80b127ea02ac05685a10af614ac98682c3001a0b7a07bd3f5015602b408d85a10b962d3c0b7857b0a564c344db89f90e6651dc16f8b2f0586003600683ad01ee4e0a0a8c2710286008443685cb169e054408b842116aa51dc88f8b2f084e1ec44ad802e82a3172c0a8816f13f1054612f802104e20df458587250eae147404d87d10af2054446b86530f5a42fc3c984290ed10df62e5814302de27e4a3b837d165d103612685a3013d0df63d8836d06970df447c42718f2a05bc212826d04fe27d41aa8181084a09fc3ca8b9104e21dc41368b2d004205bc4fa825f0696275c162434b82364fd42cf83970af614ac98689b7092a017c3108731069623e42064425884a2d32214d3e50e9910961348c0481d70db483280ea884305bc4fc828314890f46062833d867a0f4426f84e11f350f466cc8f6680430c6c010433d9f3a3e7c26e8f6a825b248c0ba402184be008415a80cb0326214c0198f19025a3c7c0b0942c8043032c21084251e92032c2248445087e064c7a28f471e96214c029847d0bae00840198f291e320cf442e88110f860f440738550884f01bc1418b4a884b097c15a44238b5a05a2210c25f01020c6c15a41cb83960a1413f8a8488333a4c1848e948397072c5684417969a0a0c65b43d593f209a450b43cf8ee204c217ec375152d0b161ea826d164909c658a8270822f045c13f828304ea2eea08bc11704fa0a145854117822e2d520e5c28314f104fe625827f166d04c6098828504fe2dfa098ccbd05062d3a097c12f1e3901ae1a381eb1da900b60168ebb082e40040988fab1ff601ac8058743250a4022035c417200200b475d812f1f8a48647fd402d827e0f3c7fd806b005a111c801841720021d1c3a290092016363c17e8fab025a3f1209fc3cf1ff601ac01684472006105c800813f05fa1d14805413f80d600b41ec8461079e0b847fd843b1ffe111c8018603082e40041628dc71f8a013c09f812d083220847d587d302a6072c7f881bb04561edc20b806b005a111c801843b08421b048028d530a1208c21e7d2691ff50f060b7801c805b105c800806b005a1104801874720121d148058ffb0a023f1409692851f5500b67ff802d0c1a18448058ff10ffe3fea016cfff1ffa3c9c234802d00d6105c80083c11036204429183ce878310841e0806b882e400403583231ffd01ae9578059082e400430b900300d649b47fe4421882e1474800441b82e202d220cd0070f6d105e2d6801d25063fea1f6c00507d910461748800881f173c207907109c2) (ReplayFast.packedGroup 6 0x5040048011093a03b40698025248a04fc192803b800227043bd4025802a167431186250a19007600a803b015a0c6408080bb06e607bc0b78025051600748fa80c0803b0dcc0a2801d27a1009605680250ef5017e00a859d0b02050421a805f0ac502ee0808015015a02ec01d837302de160418b8c3300b2038205dc015007602ec1b985810b3a041401988390a0a016461940bb802a05bca164025802a00ec0b78127004a02ec00a859d13960204a1680790a5e01642718baf181e0fbc0e840bb802a272c056831902de01e402c85ad01c100960808015004a00ec0568319024e05bc05d80e182be048c39c840e817700543b88581017619c4a1f816c817700542ce87510b02050407583ef102e551427c800f2299009600a803b015a0c6409387710ea205bc0fd8581028202ec07083ef247210dc1ef8c9729ba00942ce83fd092a158c8aa81b2804b0c640af81230e72093401282bf0c0a40e2070c015017600ec056831902de07ec09785fd0b66185c31083fb02be048c2d68025828a038415f887d0e4a17647f08ee920720434012412f802a1dc41df8277002902ee00a803b015a0c640938771017604bc31c82ec825f02ec18c861705d902ee00a837307de52ec107403b802a0dccaa08015072a05040f780bb0d1600ec1818325024e1dc42c08913025e0efc33883bd0c2e097492685ad02db205c1f78262825f005401d89130176049c056831d064a05040f7839506e60d3c0b7812f297609ac0d6801512261dc41f5816d081214c4176416d802a08840b4820f260a286a097c01507de09da01dc015015a0c7405d8771061e1efc09789cb0b5a00ea097c01501761dc4056831d061e1efc1b98751028207bc1ca834f05c205bc0fd8105027e09ac0d683eb0bfa186c155825d02be214ca6e8a7d02163f4c7ef8eb11f8e17640124105802a0dccaa041018b5a0052075c4510315035646289711a8502ee0a081ef072a0dcc1a780ad01761dea066c423002903060f7930f21fd02f643580148177110c163867b12ad02b60b9801481230644699405386ae05e2024c2211c4e3b1a00ecc970bf6088200ac01d009202ec2aa80d50eae00541dd81890122014a024c0ad0092159a05dc0150642007488584e6815b033406a404981aa010c0bb4015817a0354024801502ee0eec1a180bb01820ee4056854881830e3c1b380c103de104c353834f0c8d02ee06a8049002a007437780b4815f064c64640ad81aa0eec10280b5015e09a47c240a581963c8a024c1a1003a02ec05680bd0d66012406a87cf014902ee05d80d4817b02f43c080cd802a02ea05ec17702fa010c3bc40a78442179c131405f80be455204ac0c9019a04bc7a0408d818603347ad403f94ea2a1c1ae86ff007d014e1b4802d0772129496b85870421010e0b687750ee602f411581b700861a243f740438eea00740d7816d07761dcc2af814900860e1434780eb0bfd010e3ba87730abe082c046804300a6272c03c404382da1dd405e822b036e1d841dd83b9209200740d7802d0ca60e4404680a30ee6157c3a881411da604041288249291e029c17f83f1008601cc0828f570d32454434d86010c661c843ed8359012a060a080c02d0bc640a4699863322ca518434c86f70d36040205ec16d016a02363ba87730abe00740b681d304560eec0db80bd035e0c8413e808c817b462405e89fc83a71dd43b9816d016e157c3ec80af131d00c6018876c839b0d1c0f58ebf039a3b2a0cad1af07e505fe1a3832303d63baa023c479034a11dc3da845b008e10d209bc52307021c0441188ab054a0f34034862904410466208949481ef19cc5e4809b1499038e0958f2081230c8413a854880b704241d081368063225c3c981d2802b00c400e809102da155400a80f70ef20dac2c287670de60464071835b032a02442af877902da016c1dd83b902fe1f7c99140f7812205b40fe8554806302440b685550ca600c43b980f701c61ac2018c1f70abe082c00e809102da1554101809b0c0201cc1dc80e30061080e2af820b10c507de048816d0aaa07f42af830b03ee218c141854883ef157c048816d01c600742c8807305060ee4018c3bb006105fe071861f050601cc018cc851da5005600a80310f0100560b68555003a04641ad801503ee05fc0cac03f046105fe018816d01fa00540bf819483ef00c400e821102da03f400a817f053a14cc1dc8fb882ff05b402d87df016e0ee47dd403182fe00c42aa801d002a1d5c10893dc82ff03543b980d502da03da06ac17f00ce05f2048c06702fd023e04782ca80cf05bc018c01d00ce02449a2816d02de00340188297011900c60188066812305bc033816d012211dc53586810f05024603380d52756325c1ee83d923ba45b4048839b0d0212c4a4f88a88123019c0b7816d012103560b7816d00ce03549d580df00ea0e7c2af821309ce15241cd820504ce20143d183a1027103560338075010205b49a280d5063a3af206ac16f031102463558782811b06240164067878205bc3af820306964fd4051816f02da00340338069253a214c4e585670efe347406a8091074e200c40390cb0f3a5084067406782de05b43c0816d02de080c1a583af063a00340fb837d0e7a046c2d0839702820ae42c680670b9201ec11084ed0a5a13bc046828c857305b40b7800d0ace)) (q (ReplayFast.packedGroup 6 0x60e07588f90232125417a82248233057c4138df128960de463d90d9180900a604786b30232265c652802919e104661c681191a4232e208cc577071a166c09e83631a921fa42e6880f0f521ecc32b84650cc622540c3888f0fce1dbc3b690cf0dc2145a01dc183011e046405680e10b3604f40828185194a32e41d7857501da07441948cb10dfa00ec70e8903091a11940e38c1e8077023c05680e1030a32e40c18ca503a232c437e83290aea00ec4148883231e1d645da8467096a037c43c41d18316220ca57890b189106160c1808f023202b407087cf0b3605040cc818519e2324c61881d11a0a00540c58c6f1002009c2dd8bdc83a30ebc07687cf1926166c0cc8c31072a0e3409e80ad020a0504291813718de0dbc013829f17ba027c5bd83531bd2105403989ab29ee43f4400880301460784081871f0d2e3874445882b2206037c284848d0ab6307c7e184ad0876237a0c2c183015a0e3409e83571346534440090c3030e062c5238ce9018a024a0c1c08f023202b4070806702f32b345708af507020d5c2ba94d107462bb440190cb2232505c55986f302f1046605687dd02320abc0338acc82331f7404781192a421ef444d933082331f7443680e100ce2bd2047c18503ee297c0478d09055e019c579408f830a04640fb8a5f008607441bb8141065a01bc01c8751020a03b40338af3027a166c3e78199192230bc1ca82471a060fbc291813718da0a7c3d88183022e0a5c0479183209a1234401846326c1091e0218015121631b20fbc185023201bc2bb809d018217040e84185890604640fb8ae101760744142832d070237b40af80ed00ce06141aa88e119d212541238c8104e214e447a886718ba037c3878188848f050c01c80d90ea212542b1835507024fd40db94a10e3e1924a7b946d0a7223d462e41f7823207ac526804303a20a142cd944f113e3074640859b06fe0a141d384151002201c05180c3218642fc3eb9473265e1dbc081871f0d2e1aec881939b030507ae0a48159033b03040ba41858906293208cc185090604640fb81851a222bcc52f836308e21ea4861819d0f8a000a0cecd110232297c0fb8af302e2067208cc1f7030a07ac6888af30aea02b40e8835706fe091c00188fd13460464636880312c205e2123c1f703d62bcc05681d1110e34420fbc06703d602ec0e8818514be4ff43d588032306060a0f5c483030906760c284830a2506160378b5f03a202ec6788ae1030a02b45264185a26e2f24a2793f11839060e5b3848316f105f606c816a8257123c072814d0ae61692084c8131932042457f40d188b6117400f8401003502164d48aec80fb0d9c05a828903de4c1c10f8d451c7101c6a0e91250bc9011614b85dd0529008e6a7817480330ab418e401387b611da002c25d04ce4814002817d207a0614022801900e2236c51990af0026257409f8fc11eaa100c937883f256e4bf42fe8fed1f4207dc03e82e701a202140f54019a40a40f40c192150e3a3fb403e80190f9a1f0c12380ff025642bc7e08f552046393401185d10b6606748a982ad10b5091e0c192151fda0944261812b1f81060e1a390a282fb001430b82df24721b6c0aa400588ee0974135826718be001484b861705be030c7cc4005937a04141238183000e00148a984910b660f9c25d817c84d739d472985eb0a29099e12e8eff0c2e0b7c75380bf1d2d097603a8ef104ba0c2477c425d84ba03fc8578ec50bb213cc75b84f100fa18a474b920500563b4446d80190f9a1f0c0ce82ad0e823c1490e827a84bb09442608f050e3a1b42123c2470f15094620284030b660fb2126c309068e3c0a109c39504a5084618e86790635083e5c28cc129c230ea105c309068e2212102c82d192d080e16d820309b613747f3420391723f8a0fec10501d62f8a0bfc17f03fa3bb418a8ef283fb0c9c1c9908c83ef40f47d08235215907ae3c487cd0375077608285590c9a35ec28241cd9776026c522406b80d6073476041d382de200a0a3c025028e43ea0e8cca5090632da0e0cc0f260904662418cb71a2253446814015823200520dbc5570029011e023801483630d2400a41af909a00520d6c2d70029068621a801483274b7c00a41918836005203fc07f0029062e17480148313134400a4183838200520bec889002905e647d801482ef077400a417388b200520b8c41d002905be2cc801482db26dc00a41458cc2005209fd0cd002904be8968014820b167400a40ff8a560052079c531002903b6297801481d715ec00a40e18ee2005206cc59f0029034e3bb801481831dd400a40bb82e20052032c5ab002901862d480148077160400a40398afe0052012c57d0029007600a857d0c260362008c6cd0029002600a83732a820054004801d015a05bc18e8101002249740704011802a0dcc0f780250022050400e8305020202b418e816f00123e5c0af84fb081d0096056837302820d1419f803a80230054082885b015a00740de831700ca0044004816f01c2101c29881b0801300541b99541002a0074004800500ca018442d88390a5610d2004c01500120074056837302de050405d828b047e0054012803b122e0a9c17f81bf136e03fc01c83eb0ef502ee1b981ef018203cc4a3403b83de1a2c01d834c804b07bc3119245072a0c14180868b0075002600e80ad06e6) (q (ReplayFast.packedGroup 6 0x25c04694dd076e040404b920529b20c241a38f01012e0f34002920529b20d1c1848ec329ba177c1a38309012e3a54104802b0cd621943c78019033d02360808097240a1b5ca6e865301725364046883f030902361a380970612350c049846f004a13d46a086890119024e15e926e811b0d1c1848d43004a0624001810508ea082a026c097240a0754902809712be00f48578d2312ba040409f804d25fa49bc0c48230801717c4005404d9d9a013482940899d8e2ccc36387e0810f0984240402d810e3af401681df2025021e0438ee303b63b4a043c1d9283501fe226817e80cb237c06580e280a70234159404d86120c4c76b403b8942051a018c5b727b5009e52f869d1439005607080d30d6604040308015004e050c0338231006225a465c8a3f03221c9428e94771892027404486af112a20cc0178769289637c408c8c0518f62ed411387d127b2196433286f30dea1f0441786090b7a040c0ad4031802a034c07080270462019c1178b6306ae2982013c15f004e00a61578acc804f0abc117835715e9005608080d30062009c01d802902ea05041d08075070201341ab8014809b00bc1d18907100a037c3d191c900fd00a60148030807700c4014810100ce0194013803100c20384069838102861254017809903ae0e8401d8a6100ea34841aa89071dc233c406f8319028e01fc1e1818e80770e841c0849506ae0e8c401880502de1e4c51a920b00ea1bcc2548906804f00c4013802901a60384080806707020fa43e58d0528ee15e403a8a9d1a42319c5ea8ce912da020416282dd16e5009e018802901a605d40a080310202038401d8d0515ea01d409b87cf0b3606646378c931862009c0408b7b013e0b7201dc03106ae0404069838129a22bb43e7859b00a6322ca7b810300761c7c284831d250d00ee0a0836f053e0d5c017838129a20e8c57688010b36014c34890c3217e43f4a7b81031852291c34b871f034e028c0ae403181c2034c01d80d301c232e40308101092a00c40a18067147e51dc0b78c490f42027430583c3074200bc03a8147031e4a3c03f403181a601840808acd0b360e340438e0f11361ef4a398103261a00c41fe804c8063034c0188b4c810f0184080871f24062c84081804d074201d421e404d81a6038465c8171147e125408081d1194a215c29b919480770ca4658819100ce2b343e78c7b01a604040338acd071a166c0a080e119721bf42b8896900c21acc9a387210e46021c43a88830e9e39dc86a93e71892174c5da8027154a459401d84610099021e566859b071a4d1c391872112d2430c85f8903148e4d2c9a78645010e1f041508663169a18ac3fc40298202038401483810126341429187cb026e0fa4637814100ce2bd43e7859b19260664618802716f62f740398353120e037c0a2409381c200a41c08101092a0054530898d10061eac6908cf110ae037c242842b17b9005624a806102020384069814100ce2bd43e7859b1c3a00546498199100231bc61883a7004e027a014c0290126019c1ab83810746200c09e816f01a60034067413d8202024c033806506ae0e041d188030f56534403080e101a60fa48a08d2128ee15e4473823905922f546748c6701be1bcc329896d02ee4a8423b934908f206940c782c508b6141434383fd07f6459c154801e81270d5c1c083a3100242fca68806500c204040d6810302f204f470e8e0f030e156424a849b0e3e14241fd8b7304fe024c40a8ce882f30e04a6881ad02060d5c1d188032196200485f8061020203840698aed02de480c4f5871f265e14e44288178835b0d5c1c083a3100a1e8c401810101c2034c0298aed092a05bc4f5817907b2215c21580df137606b20c8ccb11972503c51f404f9fba41dc8389079009e1aec3db40ab820a03b40c884410a06142405d80aa832306440aa41e39e4a11da0ebc0ff03f9074e56687cf18f502a604280a90a4617820e3c0ed09f506de0aa81b70876032c0628232836f055421d83e5017e0b92071c8a30536038c7494189868e093418484df1d6906160eb80bf01861062067c3a7100a1e8c40190cb100242fc1c0875707d203fc24a80cf0a721a7c3b6871f036d033e87688510de60e8403a928f031100a6047803b01c200a45268a61019e202c50740cf8076023c0708029030a29841ab8a4d0aea0e040e38a131456033ca628a5a838f00ec04780e1005206141ce800c830b298452688b513d6024c07bc27f13fd00a604780e1073a00a40c28ae1030a0e0404780e119e224dc62e803b073a060c07b80cf0275061604780e10306266207bc0f70b81060e2bc857719e1033e04e80cf0076023c0708653070206143e58182830b023c06980e100760e043298183001a06120c1ca4d08e62982067c09d0702023c070803b030616bc0e38383149a298450e8a5901da15d41ab826d092a0e9458494f51002201c402846b0de642fc3ce87d70f4606244ff80df00e6466406787470e86078c11a876a838f0e040c2826d01960c44618418586aa50141d28ce903a633c20c1c4a3013a0e0404780e100761f2c1f4409d811e034c070803b147e00a456680d90286329404e8cb928ee503c6a480a1101e17346248cb10f662ed444a87a10faa194c44790cf0de6060c12f828b180a2d341c58073104e0ea409f80a301be4fd48cc892f18f5) (ReplayFast.packedGroup 6 0x11dc489805508fa058c05d80010202112c0158065051e1dec925876505fa3232008c015002202040058001002604042258b3507b200bc12592ab024212840228175016e018411883bb07720adc0438d5105e101160a080ad052a0a3c05b82b700c2031c178403d86c63312017c01104960484005894b002602040008101166a4aac94e844b07b20f3401e802f052a0ed40608003067a0e241028738807b0a3c1348c3b186a032c28e80ad0256288a017cf891ec63e1c0f8810909ba325c416815e8027020400580110026112426c9259000200bc1dc8035852a00f4118402f8022004c22484d924b2000400fc40f046100460008011021e007c040802b005e004e2f38012805f496492b812e805718d431b802e803f47c4008c01101da0202008c00b00021184040844b166a00441ec83b901a602b41dd80b712824a74954821d009e252c14c40118016000459a8011052a0a449548681034a0682008c001166a05d495481a1034a004434086ab0ef500460008b352556002c94e844b07b2389c5c880a903e1002e000802500220204005801f020a03b41dd802b02ea43dc01a92ab00f24aa45d7850903421564035844b08f21b5c36c833524620a5c0228339001101ae087812e806b00cc1ee8b351032272c9d5814f08ed00ae04083bb01da0414015885302c250c459a86d90bce005a015c39902d64aa41ee80651669007e00880810002007c06c8399006a02ec0b592a907ba00ac032c477031a1b244248044806b0044040885307ba50c401a818d01a900d6040885307ba0004015401f8202004400f810f006a06340688476806b0eec008401f8022092c090800b010200042258b352556007c1448e27071208c200fc0010022002c12581210102112c59a92ab003e00940af8297071207bc64b817502ae0914230851d009d007e14583bb1c4e0e240af400b80220ed4005801d802a0a5a005c01102020ed404080010516002c06c8399003e00d40b592a9023e007201ac08110a6058459a817705b1007e1cc828b076a092c040801f10a649341208b3502ee4964108401f8732036414583b5010205ac8a292a905f200760bb8b3507ba0074022400b80220ed487b801f010205d400493ab122605dc00580b10635007e008824b024204041da8001003e0914960929b0421007e1da815f051607ec040846111da007c087801906360c741838395055a01c402287ff0405007e1da808108962cd41ed92ab003e011431383950e7100460088035006e000404092ab00f2214c22283db04ae0154163808d02be01ac0328082811b095c1ed82c7000214241298395221101ae12b815f07a201961099408802300d401b800100220e440328081255601e4429844507b6034c4fe80550356094c284830703b60a044c54065872200d401b800101024aac03c8853088a034c02a82530a12020c118403581020004008802b8202112a008c10f0056019400e801104ae066c30c839504b1004623b812f0ab2116c00f86150102112431a8011045a08c48bb80c1006901962f38476806b045c041402b805600d42f3913f128900d6015801d11da24c401a401d858e007201ac1ef22260cbc10f402b806a17b4015801f0c2618644298256807b0a3c0414017a4b21422002c257072a09541a081f521ea06d2000c005013a0f6c00a80930002009400b801f0016116c23c864b012e0f6421b8207052e00b401284790ca602e41ed833b007a497417984c702a6019201ec09700d5005e002809d012e005404980010c4a537401e8005013a0054049809700021894a6e801707fe0f7414383fb0c42187405f80dd00c20f641788761011a128206ec0252542037400d806b29ba005c1118859052a05d40f493df062d037603583732115036e03082f0817f00543bd409d800a0054049800108ee027431283ff020202fc1e480d58776034697180cf8d121dea05fc221077211dc3bd87650ec2496c17e409d800a04bc23b8015012600042c986770b8602749718c770791027627d925d025e03b4420822108ba1dec05d90c91ea202fc7c940938c2e10e40f1408d8636036c06b833105f901ae14b809f1d8d00f61da81d4805f009400f90b50cde18ea011c3b90776024200bc0d5045222dc0e78dfa800300f4713800507b6002c1fd83ff0001002e012801f0cee553a000c03d000a00bc00583dd086e025c205828712ba389c9d58c9705760f740128001034a4a8400d83b901ba05d40b1816106660552000ce2712ba325c15d83dd07b2000436b846f10e6085c3408023002e1284026c061028d008e9d5801b009a0e3c011404d804a013406d812301b2158a026d3ab075605d4491828f11bd00f6002802f007a0ffc080847d044100f6015801f0be611da017c617087217b400f802b88b604ba005c9110202002c0008005004a088402083db07ba325c7138d2d12be34e40d292a1264a241400f83ff020e1f1c015812d052900ae14580b30365002e080800a8033086c23b400b9222088402087a6800b0404005800501020882005c6170c7a17b4002923f1e5e4814080806a800b490c02680050016009423c92ad00c64adc369810103b900160268097004a023401780050bf200f464b81ab215e085448581010a8a11e431083bb003220fc1dd81751a9e0c6c0d9401981a224240ba4005a40a)))) (q (q (ReplayFast.packedGroup 6 0x440c07681bf005e2c44035933a80131d4405481270012242c6a6802902b2166c3e781d3191632041428655073e15bc20a880101da03d405190c3217e038422b9473265e12744c181030e3e4fda014c7cf0079003e4f981590b36003c00980e3040200ea007c59b289e301432a8801218642fca39932f02061c7c1cf80ed01c214243da849b07f60374047400b80b60284007800b006200a408bc39f006900a6007800b00ea0e84014835302520782014c00f00160e7c009400f8062056402e873f0051002e076803102b2045c51f8141011e074c5a68001001e272c00540dd81da03742c98024822f03b404785bb100242fc861859b01c251cc997849b02061c7c28483fb0217164c0d240a1817e016e01880c1015a2982018c117006203cc08581eb00b62f7404d835f055e000c24a80e10f52052c55b808e806307ac02d8031023a045a02dc1171076042ca3b811f008202e48a080a10f5a01bc3d1809700ea016c1e2803c823f042c0f58117226e447c5e48097023b00541578002823301d409c4117821607ac08b81191bc21eb43d987a3111e4bcc072852323322dea08cd40f17b9045e0228bd5226e3412088c3b905a1042e93b81eb0216060c08b8111072207bc14493f10f9e454464987a9187a3cc46374111823204440184119822201bc3f4803a822f004c652911f1971042e41d80c1022e00c4157940f021608c208bc0c107760ec408880c10f9e4fc48608c93037e0bba088d44f18620abca078c2b02e230a2085c171008901861ea8285021500be01780a90039007e030801e803301844ee4015802a006200bc015002d003e00a800e821f00540e6410b802a0b3a084c015108d009e00a8026820f01842714105802a2daa07ac0611205038e00a894a81c3018470e40dd80c20b5206cc0610a0d035600a910e81a7005465040d1802a32f2067c01517c1033600a8c948197005453240c7802a345205ec015160d02e600a8c6c816f01842b140b5802a27ba058c015052501be00a806e8157005466240a982821ec4004408f802a023a053c5b30bd24baa052c75121f20dd43d881ef069e4deca528719035e4baa04ec371053e1d4405887b11606011c106409981da04749fb409781e61aba049c75113bd02460308972811b53f476b404781c20652012c025008d02261c38270810f00540534085802a098a041c01502f501fe07681c080fb0054a1f407b802a072a039c0ff013101c6076827280d700541df4065802a4b8a031c01515e501763ee8a5a80ab00545a34051802a2e32027c015140d012e00a8b54809300545bf4045802a340a020c01517b500f600a8c90807700546174035802a297a018c0151a2100be00a8294805b1a24933402b84621ce401580c1015a043408589e71592503ca3b8aed1556475401680d3021100b688f83d3000229da015c3bb0e72048c0528fd8804737b40af402182be1ce42538264803f03ac24a88f680374fd405d80ed005d006607f807507420b4c0eb863f1ded005e1aa803c8027005465b401190620f2a007c001006216dc0088019001e005c02083dd1c4e325c01a800105460db42df801b1a6a004c02e825a80370c6c6919297111a1574378401780f6071c131400f803200440008031005a0c7418d82fb002e003c3bd81bd23aa1d4c2e285bf0e0e08340ca8371093e13ec07a878d0035003e00b8001006200b43a985c50b7e0724007877b03f20dc40d482f2802f005c0004019802200040188295052e08fc11d801900420db48f080b90a4a0ac42a781bd0635006601280190dae086464b84790ac24782008c00100621d4c2e285bf00220a5414b801f00321b5c64b820d0ef5007e0f78d2929ba05d41b985d480230404000803112be0c6c2db816904c6007c0248e2700223b34044873105ee14740f68253041d007e000803112be0c7400bc5c50b7e1dec344820c802300042db826307ba00c40b4895f063616fc0248e271d9a3944044851d00164a04205820f00c622b2005c025000b04140d140018002002c0808017002a008c05e807f02d217ac1ee8c570c760fe4008802b164e007c0a8831b008a389c760803b000a02d448e8523010900ee18d80d9072e08442168111023600ea022c31b004a526c01a83971a9e05941084035816a0552011c00b020200040b480150c7d007e18e8e390121005e05d80d3002e01140058101000201fc1ee803500fe17ac92c80230772007a011c07f0bd60fe409183d70582008a00bc04500160404000807f07ba00d42f5801701760ee41dd925918ae0fe40488e2700fa46242b480aa808b00d4069863e806b002c00080cc8057004418d831d0fca0a5414b81ef072a0a7c345877a804300240ba401380f61bac016401180e60044170800b00023b7c0098ee700423b4c35f827f196d004e76f80130056220412d402b92be484c0484013852a090c11580131d92184419b81ba8023002c00080110202315a008c00b000200440398ede80230044005807300430a5c14a84611dce182400983c7103a1fec1d986b7019e3b92009c05100963b241208ea080230084a2f800b8202005400880d90102002c94e801302d60e5c197824b0176019c0008295051e00ac22583d9238e00be18d8898805700ac2f485e712ee1dea015c01724b200d2009c0810022002c94e92a907ba) (ReplayFast.packedGroup 6 0x1a54a6988a7119a045400880ad1a6201b44a881c280230eec002400f81821a52006c0c10009002e01580030e4a08da004c003000e02d4a0780bc800f02ec002c08f000e001401780be800b002403380070742002403a800b002a057c00280f71bd9002e0048067000a28fa004c003159a05d4003800b050a02fc011837700120e7a005c003000a02d40a0800701d602fc1bb800b01720d4400683a100ea0e0411789070fba037c24a854b003100360018007017e002c05c8351000a02d41bb822f0fba0026004808e8017000c00280b51216001e05f808f001e001451f800f000a045c007800b000e126c000800d0caa200c3d582c2801b003c002804e800f1f9400787510072001405b8007230619540274007801e001401a800b000e04040078175000a0e0452c800d0e3e1c9c3da811b146900364028793100242fc3b586bb2889002e0af800b00362002005c15f02021f940078175000a19541d380cb001651bc51a400782021f940078175000e057c28e800d011603f40088013002e01a409c879f003742fc99840178ea200e405b845b000a4de406d820d032e2c9c166873b0041004e06b95151a620baa008c08b232e27a40199378801b001c0af851d0202003c0ba800d0206058409a8f5f0f4603144e8400d800e057c28e81010fca003c0ba80051f52043451a8ded00170e5c0308279014a283a003c101001e0014003800b001a1a2401290f8801b283c03282791f6e148c52c400b82ea0014081811b02c228d4005806902661e8c402800d2165002e029800b0039001e08087e5001e05d400280fd01de001c008811313d234c40424011800a040400781750fca022c07e8011146a0dec0488061004e0e9c40090bf00260f740198a6b01620552009c00f2a2a036438f876a800f1d44003808b01fa004451a81670025001e00395150099004e07e8371011604043a880b3002601dc38d819707ba00cc043401386f604040f38249047a07bc50781e504f237a40448803100a15043cc87a314b2148c09a82e3205500461cb809302364fd404e9294801f000c3a8800f00ce2bb40088523074e20143d18ded0fba040400981ff01be04d409c810300d201fc00b805f0936042a009c003073e018a008c00329aa049c539400f80ce000c56640058052023c009800f02be02fc0028c49037200bc65840058026023c00780bf000a006c01780110062065c3298cb10ae605343d490bf176a209c0168124806302fc007808f0026057c017801b0061004605f800f02be004c047802f002100c665886f3139a053200dc0bf0026023c017809b176a023c007815f017e004687c8cb10de6006c0084029801e04ea00dc0bf21f21bcc0098355063e003c0af802f196215cc0728890802f030c0648f12801b000c006807a801f023c0078065017e004c00b8031029203b400780290036027c4a0885311320f74a18831b00e2011a00dc029017e004c00b80310292067400780911722250400d4029817e05240ce8161023600a2018c0ed003d00a618d80ae802f004c05f8149033a03b4007802f0052005c0b08154805b0a1413e8bb4802f001404a808d0a46005c5ea809b1d1d00a60078064802f0a1413e8bb680270e7c002400f800a0e7c05f814900170674076868921f229ac1ee80250362063a004c0ed00110016005800500260344a0780aa8017002c0028013008a50e429180e50f6646644478dbb00a1002e002801700261e843d187ab100a07144c680d0800b004c014800501a215cc00587a10f562af4798806f017243e4383800e8017001400980d101ca148c00540058052004c01880b901d2000c0a4810900722bb40a18b63131a0e0443380c7100220146908539217e1e8c037932f005a43e434481770e4e03b423b8719019a0f7400240318052004c42183811a4201bc87c8707007500a6009803106aa00a405c8843019e21fc29c857716c653dc03780c70e3e232c01dc001009100a601480e9019d00c6009814901a2043c29180e5029a1eb43d1800a805b0e8408c4013802602fa014c09b04f22752009c029002600b4017806f0aee21fc020402f87b203cc127402d805e05240ba8031072e00a4079803b00de0f643448a8d005a46fc22e8193085a03e40be8325293d00ee0a48175005e02e40098577001a52a2017c029002602fc017870f01e60f640984031802600bc014801306aa0f64018941f100a1e8c3c9803b0462230c05f403ba7821ca406f86f302e500c601480970062004c069897b027500c601480f3002602e4a3b803107b200ec069826f0002015201dc9c710061fb46ab81308063004c017c89300dd00a60098355074201d40a48175030200560eb80ff00e60c6c770400f8002012a005d199009500261ec88ff003e0212001c0310016000c05680348007002c0078009006202b41b0800314b24ccc4ff4003801200c4007800b015a283c32f83610eae0abc0148003110600548c7875b12fe2932014d0bf21860abca398e0f0006040c38f816c801f003c0ac81750062003c01a8029289e2872014c2890062003c01a89ff010618bc14185c6801f02b4005c0090eae02fa004c0a1001603040188009055e0172004c75113e6003c0048041176a0a1432a87cf0b3610544008bad0146430c85f818b28e64cbc9a78bd502061c7c34b839f0a46)) (q (ReplayFast.packedGroup 4 0x40018861001613fc076850908820442001c00f02020042000c003000e2bb4002800d0182003c0568009000200548f8801703e60064317828321064a9483040198006001400380ad0182000400b8231092600fa00bc00f0002003400288610e7100560068005000e0044009c861001500460018005015a001c5768523001a030400840018006001400780ad000e2bb4291800d018202040768001002307cc0738fbe8003092c0038005001e003443084ff06ca0204000803701e20a8c03887368003000c03e8007000a030412584ff010203b40568aed00f201640d081070936186c008800113c6503c54340118006001c5768523000a03040568009020a0eec195400f8496003c002400d8102001400980ed0496007c006800f806602b407d400d80260204076801f0022003c002800d225e17dc0e18640801f004c04080ed000a007c00740138022004c00686de8027001400887390dca001cac584d910590046003801109b2004c00280070022002c453800e8027001400380110016004c453808101e60e3c1dc80c1061a52741ef80a68027001c26c4011810203b400f8007000a0044021819c8023000c008800715da148c04080ed000a004c28480d908821b9c38980ad077603542f7832b0011004e003942c802302040028099001a) (q (ReplayFast.packedGroup 1 0x2401980ad01f100260038081000203cc00f84d9001a08c4002817307c2214c1dd81b68007002c009882d00ae12fa000c24b000a00340408007001e) (ReplayFast.packedGroup 0 0x507720eec15a8005001a0204003824b000203cc00f84d90006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33665 : (runProg 6 (evenMask 217) (s33665,get4 s33665 0) p33665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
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
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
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
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h39 h40 h60 h63 h64 h70 h72 h76 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s33665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,Z7505,(R u1 Z3 1)⟩,⟨Z1107,(R Z5081 u84 84),Z1107,Z1107⟩,⟨Z1811,Z5530,Z1811,Z1811⟩,⟨(R u49 Z2577 49),Z6434,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3868,(R Z7719 u28 28),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1219,(R Z5202 u84 84),Z1219,Z1219⟩,⟨(R u40 (R u8 Z2045 8) 40),(R (R Z5672 u39 39) u103 103),(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,⟨Z2776,Z6680,Z2776,Z2776⟩⟩,⟨⟨(R Z511 u76 76),(R Z4280 u84 84),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1401,Z5301,Z1401,Z1401⟩,⟨Z2235,(R (R Z5818 u39 39) u103 103),Z2235,Z2235⟩,⟨(R u60 Z2962 60),Z6870,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z830,Z4547,Z830,Z830⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5401 u84 84),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2359 109),(R Z6092 u70 70),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 (R (R Z3315 u124 124) u127 127) 128),Z7095,(R u128 (R (R Z3315 u124 124) u127 127) 128),(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z7546,Z35⟩,⟨Z1143,Z5110,Z1143,Z1143⟩,⟨Z1828,Z5553,Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z6474,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z267,Z4123,Z7789,Z267⟩,⟨(R u93 Z1286 93),Z5226,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,Z5703,Z2133,Z2133⟩,⟨(R u63 Z2805 63),(R Z6737 u28 28),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z560 u76 76),Z4342,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1470 29),(R Z5331 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2255 12),(R Z5956 u70 70),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6925 u70 70),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z926,Z4599,Z926,Z926⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5435 u39 39) u103 103),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u109 Z2421 109),Z6160,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3433,Z7158,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7636 u28 28),Z88⟩,⟨Z1180,Z5141,Z1180,Z1180⟩,⟨Z1854,Z5582,Z1854,Z1854⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6524 u28 28),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u8 Z359 8),Z4164,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1343,(R (R Z5250 u39 39) u103 103),Z1343,Z1343⟩,⟨Z2176,Z5739,Z2176,Z2176⟩,⟨(R u40 Z2852 40),Z6799,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4404,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),(R (R (R Z5355 u39 39) u84 84) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2305 45),Z6006,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3054 60),(R Z6975 u70 70),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z981,(R (R Z4632 u39 39) u103 103),Z981,Z981⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5465 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),Z6288,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3488,Z7278,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,Z7675,(R u65 Z128 65)⟩,⟨Z1202,(R (R Z5170 u39 39) u103 103),Z1202,Z1202⟩,⟨Z1924,Z5619,Z1924,Z1924⟩,⟨Z2750,Z6582,Z2750,Z2750⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4223 u39 39) u103 103),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1360,(R (R Z5277 u39 39) u103 103),Z1360,Z1360⟩,⟨Z2209,Z5775,Z2209,Z2209⟩,⟨(R u49 Z2901 49),(R Z6832 u28 28),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u80 Z755 80),Z4506,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1509 29),(R Z5377 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2326 109),(R Z6056 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3195 128),Z7054,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R Z1011 u28 28),Z4715,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1753,Z5490,Z1753,Z1753⟩,⟨(R u49 Z2530 49),Z6386,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3536,(R Z7351 u28 28),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,Z7509,(R u65 Z21 65)⟩,⟨Z1114,(R Z5086 u84 84),Z1114,Z1114⟩,⟨Z1815,Z5536,Z1815,Z1815⟩,⟨(R u49 Z2587 49),(R Z6449 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z218,Z3876,(R Z7728 u28 28),Z218⟩,⟨Z1229,Z5208,Z1229,Z1229⟩,⟨(R u40 (R u8 Z2050 8) 40),Z5678,(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,⟨Z2780,(R Z6713 u70 70),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z518 12),(R Z4294 u84 84),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1407,(R Z5313 u84 84),Z1407,Z1407⟩,⟨Z2239,(R (R Z5824 u39 39) u103 103),Z2239,Z2239⟩,⟨Z2982,(R Z6885 u70 70),Z2982,Z2982⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4558 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5408 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2363 109),Z6120,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3319,Z7111,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R Z7567 u28 28),(R u1 Z40 1)⟩,⟨(R Z1147 u70 70),Z5118,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1832,(R (R Z5559 u39 39) u103 103),Z1832,Z1832⟩,⟨Z2628,Z6484,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z308 8),Z4138,Z7823,(R u8 Z308 8)⟩,⟨(R u93 Z1299 93),Z5231,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,Z5719,Z2151,Z2151⟩,⟨(R (R Z2834 u103 103) u127 127),Z6752,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z564,Z4362,Z564,Z564⟩,⟨(R u29 Z1475 29),(R Z5335 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z5974,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 Z3009 60),(R (R Z6948 u28 28) u70 70),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z931 u84 84),Z4608,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5441,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6186,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3451,Z7181,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R Z7640 u28 28),(R u1 Z100 1)⟩,⟨Z1186,(R (R Z5149 u39 39) u103 103),Z1186,Z1186⟩,⟨Z1864,(R (R Z5600 u39 39) u103 103),Z1864,Z1864⟩,⟨(R u113 Z2713 113),Z6542,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z4175,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1347,Z5256,Z1347,Z1347⟩,⟨Z2180,Z5754,Z2180,Z2180⟩,⟨Z2867,(R Z6807 u28 28),Z2867,Z2867⟩⟩,⟨⟨Z671,Z4429,Z671,Z671⟩,⟨(R u93 Z1497 93),(R Z5363 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),Z6014,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z6985 u28 28) u70 70),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4642 u39 39) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5473 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),Z6356,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3496,Z7310,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3820,Z7683,Z141⟩,⟨(R u8 Z1207 8),Z5178,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u40 Z1937 40),(R (R Z5626 u39 39) u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2755,Z6596,Z2755,Z2755⟩⟩,⟨⟨Z478,Z4235,Z478,Z478⟩,⟨(R Z1381 u28 28),Z5281,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2213,(R (R Z5789 u39 39) u103 103),Z2213,Z2213⟩,⟨(R u113 Z2928 113),(R Z6837 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4521 u39 39) u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1529 93),(R Z5383 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),(R Z6062 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7061,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),Z5064,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1760,Z5501,Z1760,Z1760⟩,⟨(R u113 Z2550 113),Z6402,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3559,Z7364,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7515 u28 28),(R u65 Z25 65)⟩,⟨Z1119,Z5097,Z1119,Z1119⟩,⟨Z1820,Z5542,Z1820,Z1820⟩,⟨(R u49 Z2591 49),Z6456,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3880,Z7739,(R Z244 u70 70)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5213,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u45 Z2090 45),(R (R Z5683 u39 39) u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2784,(R (R Z6720 u28 28) u70 70),Z2784,Z2784⟩⟩,⟨⟨Z550,(R Z4308 u84 84),Z550,Z550⟩,⟨Z1411,(R (R (R Z5319 u39 39) u84 84) u103 103),Z1411,Z1411⟩,⟨Z2243,(R (R Z5833 u39 39) u103 103),Z2243,Z2243⟩,⟨Z2992,(R Z6892 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4567,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),Z5420,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),(R Z6128 u28 28),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3331,(R Z7121 u28 28),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R Z7579 u28 28),(R u1 Z45 1)⟩,⟨Z1158,Z5125,Z1158,Z1158⟩,⟨(R u40 Z1836 40),(R (R Z5564 u39 39) u103 103),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u60 Z2648 60),(R Z6498 u28 28),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4154,Z7844,(R (R Z348 u72 72) u103 103)⟩,⟨Z1327,Z5238,Z1327,Z1327⟩,⟨Z2158,(R (R Z5725 u39 39) u103 103),Z2158,Z2158⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6768 u28 28),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z580 12),Z4386,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1485 93),(R Z5342 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2279,Z5982,Z2279,Z2279⟩,⟨Z3041,(R Z6953 u70 70),Z3041,Z3041⟩⟩,⟨⟨Z936,(R (R Z4623 u39 39) u103 103),Z936,Z936⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5449,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2505 49),Z6200,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3456,Z7211,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,Z7653,(R u1 Z104 1)⟩,⟨Z1193,Z5159,Z1193,Z1193⟩,⟨Z1868,(R (R Z5609 u39 39) u103 103),Z1868,Z1868⟩,⟨Z2731,Z6550,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z408 1),Z4202,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1352,Z5264,Z1352,Z1352⟩,⟨Z2185,(R (R Z5761 u39 39) u103 103),Z2185,Z2185⟩,⟨Z2873,Z6813,Z2873,Z2873⟩⟩,⟨⟨(R Z695 u16 16),Z4452,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5367 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),(R Z6030 u70 70),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6989 u28 28) u70 70),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z993,Z4654,Z993,Z993⟩,⟨Z1734,Z5477,Z1734,Z1734⟩,⟨Z2522,Z6364,Z2522,Z2522⟩,⟨Z3505,Z7318,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z157,Z3830,(R Z7698 u28 28),Z157⟩,⟨(R u8 Z1211 8),(R Z5193 u84 84),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1967,Z5633,Z1967,Z1967⟩,⟨Z2764,Z6644,Z2764,Z2764⟩⟩,⟨⟨Z502,Z4246,Z502,Z502⟩,⟨(R Z1385 u28 28),(R (R Z5287 u39 39) u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2223,(R (R Z5794 u39 39) u103 103),Z2223,Z2223⟩,⟨Z2942,Z6843,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z813 80),Z4526,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1533 93),(R Z5388 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2335 45),(R Z6076 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3304 128),(R Z7084 u28 28),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u93 Z1076 93),Z5071,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1765,Z5515,Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z6410,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3569,Z7489,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3642,(R Z7519 u28 28),(R u65 Z29 65)⟩,⟨Z1132,Z5105,Z1132,Z1132⟩,⟨(R u40 Z1824 40),Z5546,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2605 113),Z6466,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3884,Z7761,(R u8 Z258 8)⟩,⟨Z1254,Z5217,Z1254,Z1254⟩,⟨(R u109 Z2116 109),Z5694,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 Z2789 63),Z6731,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z556,Z4334,Z556,Z556⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5323 u84 84),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u12 Z2249 12),Z5843,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2996 u124 124),(R (R Z6906 u28 28) u70 70),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z901,(R (R Z4590 u39 39) u103 103),Z901,Z901⟩,⟨(R u93 Z1593 93),Z5426,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),Z6150,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3361,Z7132,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3724,(R Z7586 u28 28),(R u65 Z69 65)⟩,⟨Z1170,Z5133,Z1170,Z1170⟩,⟨Z1847,Z5572,Z1847,Z1847⟩,⟨(R Z2675 u124 124),(R Z6510 u28 28),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4159 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1333 u28 28),Z5242,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2165,(R (R Z5730 u39 39) u103 103),Z2165,Z2165⟩,⟨Z2844,Z6793,Z2844,Z2844⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4397,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1489 93),(R Z5346 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z5990,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6959 u70 70),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z960,(R (R Z4627 u39 39) u103 103),Z960,Z960⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5459,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2509 113),Z6228,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3463,(R Z7241 u28 28),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,Z7670,(R u65 Z118 65)⟩,⟨Z1198,(R (R Z5165 u39 39) u103 103),Z1198,Z1198⟩,⟨(R Z1894 u39 39),Z5613,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2743,Z6560,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z446 65),Z4215,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,Z5271,Z1356,Z1356⟩,⟨Z2189,(R (R Z5766 u39 39) u103 103),Z2189,Z2189⟩,⟨(R u128 Z2881 128),Z6823,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z724,(R (R Z4482 u39 39) u103 103),Z724,Z724⟩,⟨(R u29 Z1505 29),(R Z5373 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),(R Z6048 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7039,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z1001,Z4676,Z1001,Z1001⟩,⟨Z1749,(R (R Z5483 u39 39) u103 103),Z1749,Z1749⟩,⟨(R u49 Z2526 49),Z6378,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3524,Z7341,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3860,(R Z7714 u28 28),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u8 Z1215 8),(R Z5197 u84 84),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5654,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2772,Z6660,Z2772,Z2772⟩⟩,⟨⟨(R Z506 u76 76),(R Z4270 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1394,Z5293,Z1394,Z1394⟩,⟨Z2231,Z5805,Z2231,Z2231⟩,⟨Z2952,Z6864,Z2952,Z2952⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4535,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1553,(R (R (R Z5393 u39 39) u84 84) u103 103),Z1553,Z1553⟩,⟨(R u45 Z2339 45),(R Z6084 u70 70),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 (R (R Z3311 u124 124) u127 127) 128),Z7089,(R u128 (R (R Z3311 u124 124) u127 127) 128),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩,⟨⟨Z1091,(R Z5077 u84 84),Z1091,Z1091⟩,⟨(R Z1791 u39 39),Z5525,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2558 113),Z6426,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3591,Z7496,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3615,Z7506,(R u1 Z18 1)⟩,⟨Z1108,(R Z5082 u84 84),Z1108,Z1108⟩,⟨(R Z1812 u103 103),Z5533,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),Z6436,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3873,(R Z7720 u28 28),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u8 Z1220 8),(R Z5203 u84 84),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u40 (R u8 Z2046 8) 40),Z5674,(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,⟨Z2777,Z6692,Z2777,Z2777⟩⟩,⟨⟨Z512,(R (R (R Z4282 u39 39) u84 84) u103 103),Z512,Z512⟩,⟨Z1402,Z5303,Z1402,Z1402⟩,⟨Z2236,(R (R Z5819 u39 39) u103 103),Z2236,Z2236⟩,⟨Z2965,Z6872,Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4553,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5403 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),(R Z6096 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 (R Z3316 u124 124) 128),Z7101,(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,Z7552,(R u1 Z36 1)⟩,⟨(R Z1144 u70 70),Z5111,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R u40 Z1829 40),Z5554,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2616 113),Z6476,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,(R Z4126 u84 84),Z7818,Z300⟩,⟨(R u93 Z1287 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,(R (R Z5709 u39 39) u103 103),Z2136,Z2136⟩,⟨(R Z2810 u39 39),Z6741,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z561 u76 76),Z4346,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1471 29),(R (R (R Z5332 u39 39) u84 84) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z5958,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z6930 u70 70),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z927,Z4602,Z927,Z927⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5436,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2435,Z6164,Z2435,Z2435⟩,⟨Z3434,Z7165,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R Z7637 u28 28),(R u1 Z90 1)⟩,⟨Z1181,Z5143,Z1181,Z1181⟩,⟨Z1858,(R (R Z5590 u39 39) u103 103),Z1858,Z1858⟩,⟨(R u49 Z2682 49),(R Z6526 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z4167,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1344,Z5252,Z1344,Z1344⟩,⟨Z2177,Z5743,Z2177,Z2177⟩,⟨Z2853,Z6800,Z2853,Z2853⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4406,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5357 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2306 45),Z6008,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3055 60),(R Z6978 u70 70),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z982,(R (R Z4634 u39 39) u103 103),Z982,Z982⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5466,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),Z6350,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3489,Z7285,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,Z7678,(R u65 Z129 65)⟩,⟨Z1203,Z5173,Z1203,Z1203⟩,⟨(R u40 Z1925 40),Z5621,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2751,Z6584,Z2751,Z2751⟩⟩,⟨⟨(R u12 Z471 12),Z4227,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1374,Z5278,Z1374,Z1374⟩,⟨Z2210,Z5777,Z2210,Z2210⟩,⟨(R u49 Z2908 49),(R Z6833 u28 28),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u80 Z756 80),Z4515,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1510 29),(R Z5378 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2328 109),(R (R Z6057 u28 28) u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3198 128),Z7056,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R Z1014 u28 28),(R Z5057 u84 84),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1755,Z5495,Z1755,Z1755⟩,⟨(R u49 Z2531 49),Z6388,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3540,Z7353,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,Z7510,(R u65 Z22 65)⟩,⟨Z1116,Z5088,Z1116,Z1116⟩,⟨(R Z1817 u103 103),Z5537,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),(R Z6450 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3877,(R Z7730 u28 28),(R u65 Z232 65)⟩,⟨Z1231,Z5209,Z1231,Z1231⟩,⟨(R u40 (R Z2051 u39 39) 40),(R (R Z5680 u39 39) u103 103),(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,⟨Z2781,(R Z6714 u70 70),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z519 12),(R Z4296 u84 84),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1408,(R Z5316 u84 84),Z1408,Z1408⟩,⟨Z2240,(R (R Z5826 u39 39) u103 103),Z2240,Z2240⟩,⟨Z2989,(R Z6887 u70 70),Z2989,Z2989⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4559 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5410 u84 84),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2364 109),Z6122,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3320,Z7112,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,Z7571,(R u1 Z41 1)⟩,⟨Z1148,(R (R Z5119 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1833,(R (R Z5560 u39 39) u103 103),Z1833,Z1833⟩,⟨(R u60 Z2643 60),Z6486,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z340,Z4143,Z7825,Z340⟩,⟨Z1304,Z5235,Z1304,Z1304⟩,⟨Z2152,Z5720,Z2152,Z2152⟩,⟨(R Z2835 u127 127),(R Z6753 u28 28),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u12 Z567 12),Z4364,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1477 29),(R Z5336 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2269,Z5976,Z2269,Z2269⟩,⟨(R u63 Z3011 63),(R Z6949 u70 70),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z932 u84 84),Z4614,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u80 Z1638 80),Z5445,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6188,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3452,Z7203,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R Z7641 u28 28),(R u1 Z101 1)⟩,⟨Z1187,Z5155,Z1187,Z1187⟩,⟨(R Z1865 u104 104),Z5601,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2714 113),Z6544,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z4182,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1348,Z5259,Z1348,Z1348⟩,⟨Z2182,Z5756,Z2182,Z2182⟩,⟨(R u128 Z2868 128),Z6808,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4442,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1498 93),(R Z5364 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2315 109),Z6016,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R Z6986 u28 28) u70 70),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4643 u39 39) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5474,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6358 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3498,Z7311,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3821,(R Z7688 u28 28),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1208,Z5179,Z1208,Z1208⟩,⟨(R u40 Z1940 40),(R (R Z5627 u39 39) u103 103),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2757,Z6632,Z2757,Z2757⟩⟩,⟨⟨Z491,Z4236,Z491,Z491⟩,⟨(R Z1382 u28 28),Z5283,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2214,(R (R Z5790 u39 39) u103 103),Z2214,Z2214⟩,⟨(R u113 Z2933 113),Z6839,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z776,(R (R Z4522 u39 39) u103 103),Z776,Z776⟩,⟨(R u93 Z1530 93),(R Z5384 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),(R Z6064 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7066,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z5065 u39 39) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1761,Z5511,Z1761,Z1761⟩,⟨(R u113 Z2551 113),Z6404,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3563,Z7377,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R Z7516 u28 28),(R u65 Z26 65)⟩,⟨Z1121,Z5098,Z1121,Z1121⟩,⟨Z1821,(R (R Z5543 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z6458,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3881,Z7748,(R u8 Z249 8)⟩,⟨(R Z1251 u72 72),(R (R Z5214 u39 39) u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u45 Z2095 45),(R (R Z5685 u39 39) u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2785,(R Z6724 u70 70),Z2785,Z2785⟩⟩,⟨⟨Z551,Z4314,Z551,Z551⟩,⟨Z1412,(R Z5320 u84 84),Z1412,Z1412⟩,⟨(R u60 Z2245 60),Z5838,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z2993 u124 124),(R Z6894 u70 70),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z883,Z4575,Z883,Z883⟩,⟨(R u93 Z1582 93),Z5422,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6130,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3333,(R Z7122 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R Z7581 u28 28),(R u65 Z63 65)⟩,⟨Z1161,Z5129,Z1161,Z1161⟩,⟨(R u40 Z1837 40),Z5567,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2651,(R Z6500 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4156,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1328 u28 28),(R (R Z5239 u39 39) u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2159,(R (R Z5726 u39 39) u103 103),Z2159,Z2159⟩,⟨Z2840,Z6772,Z2840,Z2840⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4390 u39 39) u103 103),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1486 93),(R Z5343 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5984,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3045,(R Z6954 u70 70),Z3045,Z3045⟩⟩,⟨⟨Z941,(R (R Z4624 u39 39) u103 103),Z941,Z941⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5455,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2506 113),Z6212,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3458,Z7213,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,Z7667,(R u65 Z115 65)⟩,⟨Z1195,Z5160,Z1195,Z1195⟩,⟨(R Z1869 u104 104),Z5610,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2734,Z6552,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z4203,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z5268,Z1353,Z1353⟩,⟨Z2186,(R (R Z5762 u39 39) u103 103),Z2186,Z2186⟩,⟨(R u128 Z2875 128),(R Z6818 u28 28),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u80 Z709 80),Z4454,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1502 29),(R Z5368 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),(R Z6034 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6990 u28 28) u70 70),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z995,Z4656,Z995,Z995⟩,⟨Z1735,Z5479,Z1735,Z1735⟩,⟨(R u49 Z2523 49),Z6366,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3506,(R Z7321 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3854,(R Z7699 u28 28),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1212,(R Z5194 u84 84),Z1212,Z1212⟩,⟨(R Z1971 u104 104),Z5638,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2768,Z6648,Z2768,Z2768⟩⟩,⟨⟨Z503,Z4247,Z503,Z503⟩,⟨Z1388,(R (R Z5288 u39 39) u103 103),Z1388,Z1388⟩,⟨Z2224,Z5798,Z2224,Z2224⟩,⟨Z2946,Z6849,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z819 80),Z4527,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1534 93),(R (R (R Z5390 u39 39) u84 84) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2336 45),(R Z6078 u70 70),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 Z3305 128),Z7085,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5073 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1786 u39 39),Z5516,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2555 113),Z6412,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3572,(R Z7490 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3644,(R Z7520 u28 28),(R u65 Z31 65)⟩,⟨Z1134,Z5106,Z1134,Z1134⟩,⟨(R u40 Z1825 40),Z5549,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2612 113),Z6468,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3885,Z7776,(R u8 Z261 8)⟩,⟨(R u29 Z1255 29),Z5220,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z5696,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 Z2792 63),Z6734,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z557,Z4336,Z557,Z557⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5325 u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u60 Z2250 60),Z5845,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2997,(R Z6910 u70 70),Z2997,Z2997⟩⟩,⟨⟨Z906,(R (R Z4591 u39 39) u103 103),Z906,Z906⟩,⟨(R Z1604 u127 127),Z5429,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6152,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3393,Z7138,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,Z7612,(R u65 Z70 65)⟩,⟨Z1175,Z5136,Z1175,Z1175⟩,⟨Z1848,Z5573,Z1848,Z1848⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6512 u28 28),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4160 u39 39) u103 103),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1335,Z5245,Z1335,Z1335⟩,⟨Z2170,Z5733,Z2170,Z2170⟩,⟨(R u40 Z2846 40),Z6794,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4401,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),(R Z5347 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2298 45),Z5992,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3049 u124 124),(R (R Z6960 u28 28) u70 70),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z962,(R (R Z4628 u39 39) u103 103),Z962,Z962⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5460,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2510 113),Z6246,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3464,(R Z7244 u28 28),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3793,Z7671,(R u65 Z125 65)⟩,⟨Z1199,(R (R Z5166 u39 39) u103 103),Z1199,Z1199⟩,⟨(R u109 Z1905 109),Z5615,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2747,Z6564,Z2747,Z2747⟩⟩,⟨⟨(R u65 Z447 65),Z4218,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,Z5272,Z1357,Z1357⟩,⟨Z2197,Z5769,Z2197,Z2197⟩,⟨(R u128 Z2884 128),Z6825,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R Z745 u16 16),Z4489,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1506 29),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2323 109),(R Z6050 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7041,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z1002,Z4686,Z1002,Z1002⟩,⟨Z1750,(R (R Z5484 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u49 Z2527 49),Z6380,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3527,(R Z7344 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3861,(R Z7715 u28 28),(R (R Z189 u72 72) u76 76)⟩,⟨Z1216,(R Z5198 u84 84),Z1216,Z1216⟩,⟨(R Z1975 u70 70),(R (R Z5655 u39 39) u103 103),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2773,Z6664,Z2773,Z2773⟩⟩,⟨⟨(R Z507 u76 76),(R Z4274 u84 84),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1395,Z5294,Z1395,Z1395⟩,⟨Z2232,Z5807,Z2232,Z2232⟩,⟨(R u60 Z2957 60),Z6865,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4536,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1554 29),(R (R (R Z5395 u39 39) u84 84) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),(R Z6086 u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 (R (R Z3312 u124 124) u127 127) 128),Z7091,(R u128 (R (R Z3312 u124 124) u127 127) 128),(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩⟩,⟨⟨Z1095,(R Z5078 u84 84),Z1095,Z1095⟩,⟨Z1799,Z5526,Z1799,Z1799⟩,⟨Z2574,Z6428,Z2574,Z2574⟩,⟨Z3595,(R Z7501 u28 28),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z7507,(R u65 Z19 65)⟩,⟨Z1111,(R Z5083 u84 84),Z1111,Z1111⟩,⟨(R Z1813 u103 103),(R (R Z5534 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),Z6440,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3874,(R Z7721 u28 28),(R u1 Z195 1)⟩,⟨(R u8 Z1221 8),(R Z5204 u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u40 (R u8 Z2048 8) 40),Z5675,(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,⟨Z2778,Z6696,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z513 12),(R (R (R Z4284 u39 39) u84 84) u103 103),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1404,Z5305,Z1404,Z1404⟩,⟨Z2237,(R (R Z5821 u39 39) u103 103),Z2237,Z2237⟩,⟨Z2978,Z6875,Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4554,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5404 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2361 109),Z6108,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3317,(R Z7107 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,Z7559,(R u1 Z38 1)⟩,⟨(R Z1145 u70 70),Z5113,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u40 Z1830 40),Z5555,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2617 113),Z6480,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z302 8),Z4130,Z7819,(R u8 Z302 8)⟩,⟨(R u93 Z1292 93),Z5229,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2149,(R (R Z5717 u39 39) u103 103),Z2149,Z2149⟩,⟨Z2817,Z6742,Z2817,Z2817⟩⟩,⟨⟨(R Z562 u76 76),Z4350,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1473 29),(R Z5333 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2260 12),Z5960,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6946 u70 70),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z929,Z4604,Z929,Z929⟩,⟨(R (R Z1630 u16 16) u64 64),Z5437,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u40 Z2440 40),Z6180,(R u40 Z2440 40),(R u40 Z2440 40)⟩,⟨Z3437,Z7176,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R Z7638 u28 28),(R u1 Z91 1)⟩,⟨Z1183,Z5144,Z1183,Z1183⟩,⟨Z1859,Z5593,Z1859,Z1859⟩,⟨(R u49 Z2693 49),(R Z6528 u28 28),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z4170,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1345,Z5253,Z1345,Z1345⟩,⟨Z2178,Z5748,Z2178,Z2178⟩,⟨(R u40 Z2856 40),Z6801,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4414,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5358 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6010,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u60 Z3060 60),(R (R Z6982 u28 28) u70 70),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4635 u39 39) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5468,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),Z6352,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,Z7308,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,Z7680,(R u65 Z130 65)⟩,⟨(R u8 Z1204 8),Z5174,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u40 Z1927 40),Z5623,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2752,Z6588,Z2752,Z2752⟩⟩,⟨⟨(R u12 Z472 12),Z4231,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1376,Z5279,Z1376,Z1376⟩,⟨Z2211,Z5781,Z2211,Z2211⟩,⟨(R u113 Z2921 113),(R Z6834 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z757 80),Z4518,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1527 93),(R Z5380 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,(R (R Z6058 u28 28) u70 70),Z2329,Z2329⟩,⟨(R u128 Z3199 128),(R Z7057 u28 28),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R Z1015 u28 28),Z5060,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1756,Z5497,Z1756,Z1756⟩,⟨(R u49 Z2532 49),Z6392,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3547,Z7355,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R Z7512 u28 28),(R u65 Z23 65)⟩,⟨Z1117,Z5093,Z1117,Z1117⟩,⟨Z1818,Z5538,Z1818,Z1818⟩,⟨(R u49 Z2589 49),(R Z6452 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,Z7734,(R u65 Z233 65)⟩,⟨Z1236,Z5211,Z1236,Z1236⟩,⟨Z2083,(R (R Z5681 u39 39) u103 103),Z2083,Z2083⟩,⟨Z2782,(R Z6715 u70 70),Z2782,Z2782⟩⟩,⟨⟨(R u12 Z522 12),(R Z4300 u84 84),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1409,(R Z5317 u84 84),Z1409,Z1409⟩,⟨Z2241,(R (R Z5828 u39 39) u103 103),Z2241,Z2241⟩,⟨Z2990,(R Z6889 u70 70),Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4560 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5413 u84 84),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2365 109),Z6124,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3325,Z7114,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,Z7572,(R u1 Z42 1)⟩,⟨Z1154,Z5122,Z1154,Z1154⟩,⟨Z1834,(R (R Z5561 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u60 Z2645 60),Z6488,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z343,Z4146,Z7833,Z343⟩,⟨Z1307,Z5236,Z1307,Z1307⟩,⟨Z2156,Z5721,Z2156,Z2156⟩,⟨(R (R Z2837 u103 103) u127 127),Z6758,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z569 12),Z4370,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5338 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2270,Z5978,Z2270,Z2270⟩,⟨(R u63 Z3012 63),(R Z6950 u70 70),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R Z933 u84 84),Z4615,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u128 Z1639 128),(R (R Z5446 u39 39) u103 103),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6192 u28 28),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3454,Z7205,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3764,Z7645,(R u1 Z102 1)⟩,⟨Z1190,(R (R Z5157 u39 39) u103 103),Z1190,Z1190⟩,⟨(R Z1866 u104 104),Z5603,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2719 113),Z6546,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z4184,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1349,(R (R Z5260 u39 39) u103 103),Z1349,Z1349⟩,⟨Z2183,Z5757,Z2183,Z2183⟩,⟨Z2870,Z6811,Z2870,Z2870⟩⟩,⟨⟨(R Z693 u16 16),Z4446,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1499 93),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2316 109),Z6020,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R Z6987 u28 28) u70 70),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨Z990,(R (R Z4644 u39 39) u103 103),Z990,Z990⟩,⟨Z1712,Z5475,Z1712,Z1712⟩,⟨(R u113 Z2519 113),(R Z6360 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3500,Z7316,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3823,(R Z7690 u28 28),(R u12 Z149 12)⟩,⟨(R u8 Z1209 8),Z5183,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1943,(R (R Z5628 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2762,Z6636,Z2762,Z2762⟩⟩,⟨⟨Z492,Z4238,Z492,Z492⟩,⟨(R Z1383 u28 28),(R (R Z5285 u39 39) u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2217,(R (R Z5791 u39 39) u103 103),Z2217,Z2217⟩,⟨(R u113 Z2934 113),Z6841,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4523 u39 39) u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1531 93),(R Z5385 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),(R Z6068 u70 70),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7082,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z1065,Z5068,Z1065,Z1065⟩,⟨Z1762,Z5512,Z1762,Z1762⟩,⟨(R u113 Z2552 113),(R Z6406 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3564,Z7383,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R Z7517 u28 28),(R u65 Z27 65)⟩,⟨Z1122,Z5103,Z1122,Z1122⟩,⟨Z1822,Z5544,Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z6460,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3882,Z7752,(R u8 Z250 8)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5215,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u109 Z2110 109),Z5689,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2786,(R Z6725 u70 70),Z2786,Z2786⟩⟩,⟨⟨Z554,Z4318,Z554,Z554⟩,⟨Z1440,(R Z5321 u84 84),Z1440,Z1440⟩,⟨(R u12 Z2246 12),Z5839,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2994 u124 124),(R Z6901 u70 70),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z894,Z4583,Z894,Z894⟩,⟨(R u93 Z1590 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2386 45),Z6136,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3337,(R Z7124 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R Z7582 u28 28),(R u65 Z64 65)⟩,⟨Z1167,(R (R Z5130 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1838,Z5568,Z1838,Z1838⟩,⟨Z2660,(R Z6506 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4157 u39 39) u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1329 u28 28),Z5240,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2160,(R (R Z5727 u39 39) u103 103),Z2160,Z2160⟩,⟨Z2841,Z6773,Z2841,Z2841⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4391 u39 39) u103 103),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1487 93),(R (R (R Z5344 u39 39) u84 84) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5986 u28 28),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6955 u70 70),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z958,(R (R Z4625 u39 39) u103 103),Z958,Z958⟩,⟨(R u80 Z1649 80),(R (R Z5456 u39 39) u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2507 113),Z6216,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3460,(R Z7227 u28 28),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3771,Z7668,(R u65 Z116 65)⟩,⟨Z1196,Z5161,Z1196,Z1196⟩,⟨(R Z1870 u104 104),Z5611,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2736,Z6554,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z440 65),Z4210,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,(R (R Z5269 u39 39) u103 103),Z1354,Z1354⟩,⟨Z2187,(R (R Z5763 u39 39) u103 103),Z2187,Z2187⟩,⟨(R u128 Z2877 128),Z6819,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u80 Z710 80),Z4462,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1503 29),(R Z5369 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2320 109),(R Z6036 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7022 u70 70),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z996,Z4666,Z996,Z996⟩,⟨Z1736,(R (R Z5481 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u49 Z2524 49),Z6368,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3509,(R Z7332 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3858,(R Z7703 u28 28),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u8 Z1213 8),(R Z5195 u84 84),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5643,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2769,Z6656,Z2769,Z2769⟩⟩,⟨⟨Z504,(R Z4254 u84 84),Z504,Z504⟩,⟨Z1391,(R (R Z5290 u39 39) u103 103),Z1391,Z1391⟩,⟨Z2229,Z5800,Z2229,Z2229⟩,⟨(R u60 Z2947 60),Z6850,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4531,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1535 93),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),(R Z6080 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3306 128),Z7086,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5074 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1788 u39 39),Z5523,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2556 113),Z6416,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3575,Z7494,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3645,Z7536,(R u65 Z32 65)⟩,⟨Z1139,(R (R Z5107 u39 39) u103 103),Z1139,Z1139⟩,⟨Z1826,(R (R Z5551 u39 39) u103 103),Z1826,Z1826⟩,⟨(R u113 Z2613 113),Z6470,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3886,Z7783,(R u8 Z262 8)⟩,⟨Z1278,Z5224,Z1278,Z1278⟩,⟨(R u109 Z2122 109),Z5698,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 Z2796 63),Z6735,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z558,(R (R Z4338 u39 39) u103 103),Z558,Z558⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5329 u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5855,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R Z2998 u124 124),(R Z6920 u70 70),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z907,(R (R Z4592 u39 39) u103 103),Z907,Z907⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R u109 Z2409 109),Z6154,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3395,Z7143,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,Z7618,(R u65 Z71 65)⟩,⟨Z1177,Z5139,Z1177,Z1177⟩,⟨Z1852,Z5575,Z1852,Z1852⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6516 u28 28),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u8 Z356 8),Z4162,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1341,Z5248,Z1341,Z1341⟩,⟨Z2171,Z5734,Z2171,Z2171⟩,⟨Z2847,(R Z6795 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4402,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),(R Z5350 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2301 45),Z5996,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6971 u28 28) u70 70),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z979,(R (R Z4630 u39 39) u103 103),Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5462,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z6272,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3465,(R Z7245 u28 28),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,Z7673,(R u65 Z126 65)⟩,⟨Z1200,(R (R Z5167 u39 39) u103 103),Z1200,Z1200⟩,⟨(R u109 Z1906 109),(R (R Z5617 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2748,Z6576,Z2748,Z2748⟩⟩,⟨⟨Z455,Z4219,Z455,Z455⟩,⟨Z1358,Z5273,Z1358,Z1358⟩,⟨Z2198,Z5772,Z2198,Z2198⟩,⟨(R Z2889 u104 104),(R Z6829 u28 28),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z747 u16 16),Z4494,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1507 29),(R Z5375 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2324 109),(R Z6052 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7042 u28 28),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z1005,Z4702,Z1005,Z1005⟩,⟨Z1751,(R (R Z5486 u39 39) u103 103),Z1751,Z1751⟩,⟨(R u49 Z2528 49),Z6382,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3528,(R Z7346 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3864,(R Z7716 u28 28),(R (R Z190 u72 72) u84 84)⟩,⟨(R u8 Z1217 8),(R (R (R Z5200 u39 39) u84 84) u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R (R Z1976 u70 70) u104 104),(R (R Z5664 u39 39) u103 103),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2774,Z6668,Z2774,Z2774⟩⟩,⟨⟨(R Z508 u76 76),(R Z4277 u84 84),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1396,Z5296,Z1396,Z1396⟩,⟨Z2233,Z5812,Z2233,Z2233⟩,⟨(R u60 Z2958 60),Z6867,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4538,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1555 29),(R Z5398 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),(R Z6088 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),Z7092,(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩,⟨⟨Z1099,(R Z5079 u84 84),Z1099,Z1099⟩,⟨Z1800,Z5527,Z1800,Z1800⟩,⟨Z2575,Z6430,Z2575,Z2575⟩,⟨Z3596,Z7502,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3617,Z7508,(R u65 Z20 65)⟩,⟨Z1112,(R Z5084 u84 84),Z1112,Z1112⟩,⟨(R Z1814 u103 103),Z5535,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),Z6444,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3875,(R Z7725 u28 28),(R u1 Z207 1)⟩,⟨Z1223,(R Z5206 u84 84),Z1223,Z1223⟩,⟨(R u40 (R u8 Z2049 8) 40),Z5676,(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,⟨Z2779,Z6704,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z517 12),(R Z4288 u84 84),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1406,Z5308,Z1406,Z1406⟩,⟨Z2238,(R (R Z5823 u39 39) u103 103),Z2238,Z2238⟩,⟨Z2979,Z6876,Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4556,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5406 u84 84),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2362 109),Z6114,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3318,Z7109,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,Z7561,(R u1 Z39 1)⟩,⟨(R Z1146 u70 70),Z5116,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u40 Z1831 40),Z5557,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2626,Z6482,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z305 8),Z4132,Z7821,(R u8 Z305 8)⟩,⟨(R u93 Z1293 93),Z5230,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,Z5718,Z2150,Z2150⟩,⟨Z2820,Z6743,Z2820,Z2820⟩⟩,⟨⟨(R Z563 u76 76),Z4354,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1474 29),(R Z5334 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z5964,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6947 u70 70),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z930 u84 84),Z4606,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5438,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6184,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3439,(R Z7177 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R Z7639 u28 28),(R u1 Z92 1)⟩,⟨Z1184,Z5148,Z1184,Z1184⟩,⟨Z1860,Z5599,Z1860,Z1860⟩,⟨(R u113 Z2708 113),Z6536,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z365 8),Z4171,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1346,Z5254,Z1346,Z1346⟩,⟨Z2179,(R (R Z5753 u39 39) u103 103),Z2179,Z2179⟩,⟨(R u40 Z2859 40),Z6806,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4426,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),(R Z5359 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),Z6012,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3066 60),(R (R Z6983 u28 28) u70 70),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4636 u39 39) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5471,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z6354,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3495,(R Z7309 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3818,Z7682,Z139⟩,⟨Z1206,Z5176,Z1206,Z1206⟩,⟨(R u40 Z1936 40),(R (R Z5625 u39 39) u103 103),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2754,Z6592,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z475 12),Z4234,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1380,Z5280,Z1380,Z1380⟩,⟨Z2212,Z5784,Z2212,Z2212⟩,⟨(R u113 Z2927 113),(R Z6835 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z758 80),Z4519,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1528 93),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),(R (R Z6060 u28 28) u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3209,Z7059,Z3209,Z3209⟩⟩,⟨⟨Z1042,Z5061,Z1042,Z1042⟩,⟨Z1759,Z5499,Z1759,Z1759⟩,⟨(R u113 Z2549 113),Z6396,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3555,Z7360,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R Z7513 u28 28),(R u65 Z24 65)⟩,⟨Z1118,(R (R Z5094 u39 39) u103 103),Z1118,Z1118⟩,⟨(R u40 Z1819 40),Z5540,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2590 49),Z6454,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,Z7735,(R u65 Z239 65)⟩,⟨Z1242,Z5212,Z1242,Z1242⟩,⟨(R u45 Z2084 45),(R (R Z5682 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2783,(R Z6719 u70 70),Z2783,Z2783⟩⟩,⟨⟨Z531,(R Z4306 u84 84),Z531,Z531⟩,⟨Z1410,(R Z5318 u84 84),Z1410,Z1410⟩,⟨Z2242,(R (R Z5830 u39 39) u103 103),Z2242,Z2242⟩,⟨Z2991,(R (R Z6890 u28 28) u70 70),Z2991,Z2991⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4563,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),Z5419,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2382,(R Z6126 u28 28),Z2382,Z2382⟩,⟨Z3328,Z7116,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,Z7576,(R u1 Z44 1)⟩,⟨Z1155,Z5123,Z1155,Z1155⟩,⟨(R u40 Z1835 40),(R (R Z5562 u39 39) u103 103),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u60 Z2646 60),(R Z6496 u28 28),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R Z347 u72 72),Z4151,Z7835,(R Z347 u72 72)⟩,⟨Z1316,Z5237,Z1316,Z1316⟩,⟨Z2157,Z5723,Z2157,Z2157⟩,⟨(R (R Z2838 u103 103) u127 127),Z6767,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z574 12),Z4378,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1484 93),(R Z5341 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2273,Z5980,Z2273,Z2273⟩,⟨(R u63 Z3018 63),(R Z6952 u70 70),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z934,(R (R Z4622 u39 39) u103 103),Z934,Z934⟩,⟨(R u80 Z1640 80),Z5448,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2491 49),Z6196,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3455,Z7206,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3765,Z7649,(R u1 Z103 1)⟩,⟨Z1192,Z5158,Z1192,Z1192⟩,⟨(R Z1867 u104 104),Z5608,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2726 113),Z6548,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4198,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1350,Z5263,Z1350,Z1350⟩,⟨Z2184,Z5759,Z2184,Z2184⟩,⟨(R u128 Z2871 128),Z6812,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4450,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1500,(R Z5366 u84 84),Z1500,Z1500⟩,⟨(R u109 Z2317 109),Z6024,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R Z6988 u28 28) u70 70),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨Z992,Z4651,Z992,Z992⟩,⟨Z1733,Z5476,Z1733,Z1733⟩,⟨(R u113 Z2521 113),Z6362,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3501,Z7317,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3824,(R Z7691 u28 28),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1210,Z5185,Z1210,Z1210⟩,⟨Z1956,(R (R Z5630 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2763,Z6640,Z2763,Z2763⟩⟩,⟨⟨Z495,Z4239,Z495,Z495⟩,⟨(R Z1384 u28 28),(R (R Z5286 u39 39) u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2220,(R (R Z5792 u39 39) u103 103),Z2220,Z2220⟩,⟨(R u113 Z2939 113),Z6842,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4524 u39 39) u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1532 93),(R Z5386 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2334 45),(R Z6074 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7083,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),Z5069,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1763,(R (R Z5513 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2553 113),(R Z6408 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3566,Z7386,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R Z7518 u28 28),(R u65 Z28 65)⟩,⟨Z1128,Z5104,Z1128,Z1128⟩,⟨(R u40 Z1823 40),Z5545,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2604 113),Z6465,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z255,Z3883,Z7754,Z255⟩,⟨(R (R Z1253 u72 72) u84 84),Z5216,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 Z2115 109),Z5693,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2787,(R Z6726 u70 70),Z2787,Z2787⟩⟩,⟨⟨Z555,Z4326,Z555,Z555⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5322 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u60 Z2248 60),Z5841,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z2995 u124 124),(R Z6903 u70 70),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z900,(R (R Z4589 u39 39) u103 103),Z900,Z900⟩,⟨(R u93 Z1591 93),Z5425,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6148,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3339,(R Z7125 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R Z7583 u28 28),(R u65 Z65 65)⟩,⟨Z1169,Z5132,Z1169,Z1169⟩,⟨Z1846,Z5570,Z1846,Z1846⟩,⟨Z2666,(R Z6508 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4158 u39 39) u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1330 u28 28),Z5241,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2162,(R (R Z5728 u39 39) u103 103),Z2162,Z2162⟩,⟨(R u40 Z2843 40),Z6774,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z4392 u39 39) u103 103),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1488 93),(R Z5345 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5988 u28 28),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6957 u70 70),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z959,(R (R Z4626 u39 39) u103 103),Z959,Z959⟩,⟨(R u128 Z1650 128),Z5457,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2508 113),Z6224,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3462,Z7231,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,Z7669,(R u65 Z117 65)⟩,⟨Z1197,Z5163,Z1197,Z1197⟩,⟨Z1871,Z5612,Z1871,Z1871⟩,⟨Z2742,Z6556,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z441 65),Z4211,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,Z5270,Z1355,Z1355⟩,⟨Z2188,(R (R Z5764 u39 39) u103 103),Z2188,Z2188⟩,⟨Z2879,Z6822,Z2879,Z2879⟩⟩,⟨⟨(R Z722 u70 70),Z4470,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u29 Z1504 29),(R Z5371 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2321 109),(R Z6046 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,(R Z7029 u70 70),Z3158,Z3158⟩⟩,⟨⟨Z999,Z4668,Z999,Z999⟩,⟨Z1737,(R (R Z5482 u39 39) u103 103),Z1737,Z1737⟩,⟨(R u49 Z2525 49),Z6376,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3512,Z7336,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3859,(R Z7712 u28 28),(R u12 Z161 12)⟩,⟨Z1214,(R Z5196 u84 84),Z1214,Z1214⟩,⟨(R (R Z1973 u70 70) u104 104),Z5645,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2770,Z6658,Z2770,Z2770⟩⟩,⟨⟨Z505,(R Z4266 u84 84),Z505,Z505⟩,⟨Z1393,Z5292,Z1393,Z1393⟩,⟨Z2230,Z5803,Z2230,Z2230⟩,⟨(R u60 Z2950 60),Z6863,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4534,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1536 93),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2338 45),(R Z6082 u70 70),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 Z3310 128),Z7088,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5075 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,(R (R Z5524 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u113 Z2557 113),Z6424,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3589,Z7495,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3649,Z7537,(R u65 Z34 65)⟩,⟨(R Z1142 u70 70),Z5108,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1827,Z5552,Z1827,Z1827⟩,⟨(R u113 Z2614 113),Z6472,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3939,Z7785,(R u8 Z263 8)⟩,⟨(R u93 Z1281 93),Z5225,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),Z5700,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 Z2802 63),Z6736,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4340 u39 39) u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1468 29),(R Z5330 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2254 60),(R Z5954 u70 70),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2999,(R (R Z6921 u28 28) u70 70),Z2999,Z2999⟩⟩,⟨⟨Z908,Z4596,Z908,Z908⟩,⟨(R (R Z1627 u16 16) u28 28),Z5434,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u109 Z2412 109),Z6156,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3432,Z7156,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3741,Z7625,(R Z87 u70 70)⟩,⟨Z1179,(R (R Z5140 u39 39) u103 103),Z1179,Z1179⟩,⟨Z1853,Z5577,Z1853,Z1853⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6520 u28 28),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z4163,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1342,Z5249,Z1342,Z1342⟩,⟨Z2174,Z5736,Z2174,Z2174⟩,⟨(R u40 Z2850 40),Z6796,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4403,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1492 93),(R Z5353 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2302 45),Z6004,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3051 u127 127),(R Z6973 u70 70),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z980,(R (R Z4631 u39 39) u103 103),Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5464,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),Z6276,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3467,Z7275,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,Z7674,(R u65 Z127 65)⟩,⟨Z1201,(R (R Z5168 u39 39) u103 103),Z1201,Z1201⟩,⟨(R Z1920 u103 103),Z5618,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2749,Z6580,Z2749,Z2749⟩⟩,⟨⟨Z459,(R (R Z4222 u39 39) u103 103),Z459,Z459⟩,⟨Z1359,Z5275,Z1359,Z1359⟩,⟨Z2199,Z5774,Z2199,Z2199⟩,⟨(R u49 Z2895 49),(R Z6830 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z748 u16 16),Z4496,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5376 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2325 109),(R Z6054 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7046,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z1008,Z4714,Z1008,Z1008⟩,⟨Z1752,Z5489,Z1752,Z1752⟩,⟨(R u49 Z2529 49),Z6384,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3531,(R Z7347 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3866,(R Z7718 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R u8 Z1218 8),(R Z5201 u84 84),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u40 (R u8 Z2043 8) 40),Z5667,(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,⟨Z2775,Z6676,Z2775,Z2775⟩⟩,⟨⟨(R Z509 u76 76),(R Z4278 u84 84),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1400,Z5299,Z1400,Z1400⟩,⟨Z2234,(R (R Z5817 u39 39) u103 103),Z2234,Z2234⟩,⟨(R u60 Z2959 60),Z6869,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4546,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1556 29),(R Z5399 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2358 109),(R Z6090 u70 70),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 (R Z3314 u127 127) 128),Z7093,(R u128 (R Z3314 u127 127) 128),(R u128 (R Z3314 u127 127) 128)⟩⟩,⟨⟨Z1101,(R (R (R Z5080 u39 39) u84 84) u103 103),Z1101,Z1101⟩,⟨Z1801,Z5528,Z1801,Z1801⟩,⟨(R u49 Z2576 49),Z6432,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3613,Z7503,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33665 ok33665)
