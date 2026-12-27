import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s26996 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156845584428) (lf 57349) (lf 57349)) (node (lf 130304007577741) (lf 105558351282216) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124504285601153092) (lf 1130534357481406472) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16577880275) (lf 828744804337893390) (lf 16577880275) (lf 16577880275))) (node (node (lf 109960357789828) (lf 1135019267223158860) (lf 109960357789828) (lf 109960357789828)) (node (lf 12148170899) (lf 1080958476085739564) (lf 12148170899) (lf 12148170899)) (node (lf 12765570287955020955674) (lf 101165472858134) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3219847) (lf 9076861025044543668262) (lf 3219847) (lf 3219847))) (node (node (lf 116560313360530) (lf 116559909863452) (lf 116560313360530) (lf 116560313360530)) (node (lf 499755) (lf 123157382545460) (lf 499755) (lf 499755)) (node (lf 16443580645) (lf 1107982275759226928) (lf 16443580645) (lf 16443580645)) (lf 3293509)) (node (node (lf 125905692565637) (lf 963865988372480030) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575601) (lf 14363033800) (lf 12953575601) (lf 12953575601)) (node (lf 132507057823949) (lf 828739306377019400) (lf 132507057823949) (lf 132507057823949)) (lf 98966985670684))) (node (node (node (lf 7158066364012550996100) (lf 116560313475124) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 14361935912) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 138001058463756) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135041812513849524) (lf 936838892378947604) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5167620109) (lf 131955623329859) (lf 5167620109) (lf 5167620109)) (node (lf 103916265447589) (lf 1008906383766503470) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 114360216412196) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 130855843856494) (lf 3440925) (lf 3440925))) (node (node (lf 963857191810515078) (lf 918839882200645660) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056371) (lf 1080973873946427446) (lf 2056371) (lf 2056371)) (node (lf 7449927719) (lf 1130512371275055172) (lf 7449927719) (lf 7449927719)) (lf 3473755)) (node (node (lf 819750800901554310) (lf 918844285750181918) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1459221259950268482) (lf 1135023668021133388) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 62129856929839) (lf 936838891573641224) (lf 62129856929839) (lf 62129856929839)) (lf 14361845788))) (node (node (node (lf 10000375941) (lf 105564055650368) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959783715651750) (lf 954858790057263148) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131955422757064) (lf 698140415144149006) (lf 131955422757064) (lf 131955422757064)) (node (lf 974953) (lf 1044936278686892054) (lf 974953) (lf 974953))) (node (node (lf 43433863667727) (lf 1135039055815114819) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633159703) (lf 963882482120884270) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967038111) (lf 882796796832153638) (lf 14967038111) (lf 14967038111)) (lf 3309863)) (node (node (lf 10478164998020038606868) (lf 1080976068271767580) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559213) (lf 109964048318528) (lf 12953559213) (lf 12953559213)) (node (lf 7584161833) (lf 1071965573368102982) (lf 7584161833) (lf 7584161833)) (lf 3342701)) (node (node (lf 10920940892388331913224) (lf 1080981568917209118) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1468229558381068294) (lf 131955758366832) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1974385) (lf 1107986672530669576) (lf 1974385) (lf 1974385)) (lf 86866653634590))) (node (node (node (lf 4765048839) (lf 14362935363) (lf 4765048839) (lf 4765048839)) (node (lf 4362477609) (lf 1008911881190506540) (lf 4362477609) (lf 4362477609)) (node (lf 1098995421161226388) (lf 1130494775867523092) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 210014640652382) (lf 936856485638996004) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 149536802717704) (lf 14361624604) (lf 149536802717704) (lf 149536802717704)) (node (lf 135801968418967) (lf 864790089736650804) (lf 135801968418967) (lf 135801968418967)) (node (lf 1925283) (lf 101166881308699) (lf 1925283) (lf 1925283)) (lf 3424567)) (node (node (lf 1835200) (lf 783713199668396062) (lf 1835200) (lf 1835200)) (node (lf 516127) (lf 1080980471687282752) (lf 516127) (lf 516127)) (node (lf 9224444023324234301610) (lf 1130537662458789992) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539325)) (node (node (lf 59926672416805) (lf 918829986595848232) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 747682759421771784) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507191877809) (lf 828759097855049740) (lf 132507191877809) (lf 132507191877809)) (lf 15033983016)))) (node (node (node (node (lf 1204357) (lf 1135001675037114412) (lf 1204357) (lf 1204357)) (node (lf 6936768500368374268044) (lf 1080969471201902632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 1130538755527983112) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007157) (lf 6494001589552452780046) (lf 2007157) (lf 2007157))) (node (node (lf 1006739467) (lf 14362632270) (lf 1006739467) (lf 1006739467)) (node (lf 16308920467) (lf 123159665016876) (lf 16308920467) (lf 16308920467)) (node (lf 2056413) (lf 1062934734277804054) (lf 2056413) (lf 2056413)) (node (lf 3482023) (lf 1071957878195994672) (lf 3482023) (lf 3482023))) (node (node (lf 2080563219) (lf 109963242799132) (lf 2080563219) (lf 2080563219)) (node (lf 11584834534455200006170) (lf 1080980470881976372) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15906676933) (lf 138001998348358) (lf 15906676933) (lf 15906676933)) (lf 3293511)) (node (node (lf 1026919682161262724) (lf 954862087652671518) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953526449) (lf 15034138824) (lf 12953526449) (lf 12953526449)) (node (lf 132507057627309) (lf 6493893499862860808200) (lf 132507057627309) (lf 132507057627309)) (lf 105564055535644))) (node (node (node (lf 2483101701) (lf 123158390014004) (lf 2483101701) (lf 2483101701)) (node (lf 91277957943850287122169870) (lf 14363033640) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 114359612309516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974963) (lf 114361558532116) (lf 974963) (lf 974963))) (node (node (lf 112711552835723) (lf 138552693776508) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025317) (lf 864786791201767470) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101305045) (lf 1062939682415673380) (lf 15101305045) (lf 15101305045)) (node (lf 3359007) (lf 1108013064030961768) (lf 3359007) (lf 3359007))) (node (node (lf 1543675913) (lf 1080969471201902620) (lf 1543675913) (lf 1543675913)) (node (lf 9224227824150015983770) (lf 117659958624310) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16040927463) (lf 1130531062973005892) (lf 16040927463) (lf 16040927463)) (lf 3162467)) (node (node (lf 8486322024707295297670) (lf 123158725378078) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747322053) (lf 1080987069562355788) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129856700463) (lf 828753600028393480) (lf 62129856700463) (lf 62129856700463)) (lf 131952334995484))) (node (node (node (lf 13221666949) (lf 117660629622848) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 900818893063749676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430150867) (lf 792718756098211854) (lf 14430150867) (lf 14430150867)) (node (lf 2056435) (lf 9076861016248450646038) (lf 2056435) (lf 2056435))) (node (node (lf 86871016292486) (lf 86866653331484) (lf 86871016292486) (lf 86871016292486)) (node (lf 11437512780695877238806) (lf 123156979892270) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 106994141370981130044981282) (lf 114360350629926) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375405)) (node (node (lf 10551960982613777399830) (lf 131948912164892) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091053) (lf 1080973874617516096) (lf 16980091053) (lf 16980091053)) (node (lf 1080992019110461640) (lf 127557308735592) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3482023)) (node (node (lf 7181033515) (lf 9298239963929923944478) (lf 7181033515) (lf 7181033515)) (node (lf 1035945575462789314) (lf 1135039061720793200) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 62129722695729) (lf 1107999866670202888) (lf 62129722695729) (lf 62129722695729)) (lf 123158389833758))) (node (node (node (lf 13355786375) (lf 131954818703472) (lf 13355786375) (lf 13355786375)) (node (lf 91882494649641645491191848) (lf 109962706141228) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 118211661586583) (lf 882790749048438804) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980517089) (lf 1071971071530221604) (lf 16980517089) (lf 16980517089))) (node (node (lf 14161191059) (lf 819749693805658140) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 9298023803242437673012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 891809493645049904) (lf 1876069) (lf 1876069)) (lf 3522875)) (node (node (lf 417827) (lf 86866653413406) (lf 417827) (lf 417827)) (node (lf 12819292335) (lf 1080987068757049408) (lf 12819292335) (lf 12819292335)) (node (lf 68727060930661) (lf 1099008061853302892) (lf 68727060930661) (lf 68727060930661)) (lf 3441023)) (node (node (lf 90671650296583557193433100) (lf 123156979630120) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8560226109437932765320) (lf 101165472743432) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175177937) (lf 114361558466572) (lf 16175177937) (lf 16175177937)) (lf 878297596391964716)))) (node (node (node (node (lf 1204359) (lf 95668451000366) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 15034023976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 1130485979237498892) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104664576213) (lf 114361558482958) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11476787339) (lf 131952334995534) (lf 11476787339) (lf 11476787339)) (node (lf 11363464594523139899412) (lf 1135030262943416364) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 2056415) (lf 792723704772952100) (lf 2056415) (lf 2056415)) (node (lf 3375377) (lf 1044949474571255856) (lf 3375377) (lf 3375377))) (node (node (lf 100615985488019) (lf 1080962874132037660) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548443) (lf 1135030263480287284) (lf 1548443) (lf 1548443)) (node (lf 15369543845) (lf 129754721378412) (lf 15369543845) (lf 15369543845)) (lf 3457357)) (node (node (lf 30239321546759) (lf 900819991635869726) (lf 30239321546759) (lf 30239321546759)) (node (lf 581699) (lf 138553499123836) (lf 581699) (lf 581699)) (node (lf 139104127393965) (lf 828743704423596040) (lf 139104127393965) (lf 139104127393965)) (lf 112155286855708))) (node (node (node (lf 4630618117) (lf 123158390030390) (lf 4630618117) (lf 4630618117)) (node (lf 105015240155303) (lf 15034138664) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322848423038629232654) (lf 1062934733606715404) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 135805189939383) (lf 1107986673335975956) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 918828891447050372) (lf 138552827412547) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322458773) (lf 8855301942174068244526) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980353237) (lf 1098968479434702884) (lf 16980353237) (lf 16980353237)) (node (lf 3490079) (lf 1062977069367787624) (lf 3490079) (lf 3490079))) (node (node (lf 153933104447496) (lf 14362935324) (lf 153933104447496) (lf 153933104447496)) (node (lf 8389140541) (lf 1080980471016194102) (lf 8389140541) (lf 8389140541)) (node (lf 16577847527) (lf 1130534361507938372) (lf 16577847527) (lf 16577847527)) (lf 3178857)) (node (node (lf 26940786663433) (lf 8855355976573503766558) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111478853765) (lf 15034122318) (lf 117111478853765) (lf 117111478853765)) (node (lf 132507192090799) (lf 936845488643506184) (lf 132507192090799) (lf 132507192090799)) (lf 89620801191966))) (node (node (node (lf 1006706695) (lf 1135012670153392192) (lf 1006706695) (lf 1006706695)) (node (lf 3288719401) (lf 900819992575393836) (lf 3288719401) (lf 3288719401)) (node (lf 14430134419) (lf 114359612325902) (lf 14430134419) (lf 14430134419)) (node (lf 1711436585663037500) (lf 9002758795676143108132) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 783713206178758790) (lf 1080950779503951900) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669491) (lf 1135023666007867438) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876163) (lf 1062940781927301158) (lf 1876163) (lf 1876163)) (lf 3457327)) (node (node (lf 14966579351) (lf 131955623329820) (lf 14966579351) (lf 14966579351)) (node (lf 4362592303) (lf 963882483328843840) (lf 4362592303) (lf 4362592303)) (node (lf 131957033582792) (lf 130855843618926) (lf 131957033582792) (lf 131957033582792)) (lf 3449251)) (node (node (lf 11745452171) (lf 918828887084204072) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614661) (lf 1135039062526099568) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507192107241) (lf 6493920523659648335884) (lf 132507192107241) (lf 132507192107241)) (lf 94568939094056))) (node (node (node (lf 11208417415) (lf 112161125417036) (lf 11208417415) (lf 11208417415)) (node (lf 132504104607917) (lf 918828887218683948) (lf 132504104607917) (lf 132504104607917)) (node (lf 999917328870719638) (lf 138002669142036) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16913400032) (lf 828759099599880230) (lf 16913400032) (lf 16913400032))) (node (node (lf 7748434236364146507923) (lf 116559775629340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 123158725558324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047258149) (lf 1044931880975925296) (lf 7047258149) (lf 7047258149)) (lf 3440961)) (node (node (lf 1466531) (lf 1134993975837786142) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702576) (lf 116561924390988) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 68726792233005) (lf 1099009161364930670) (lf 68726792233005) (lf 68726792233005)) (lf 14228676643)) (node (node (lf 97318390292645) (lf 109963242799144) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 1130512367248523272) (lf 1663051) (lf 1663051)) (node (lf 16175145137) (lf 1062963870664851468) (lf 16175145137) (lf 16175145137)) (lf 918841537910636588)))) (node (node (node (node (lf 1335435) (lf 123158389964846) (lf 1335435) (lf 1335435)) (node (lf 26941189316623) (lf 117661435002920) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 1130494775330652172) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104664330421) (lf 9076861011850404134926) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1155085) (lf 14363033667) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 7084369475098456277038) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728667) (lf 882795697320525860) (lf 1728667) (lf 1728667)) (node (lf 3408153) (lf 114362364133444) (lf 3408153) (lf 3408153))) (node (node (lf 118208171532423) (lf 117659958427676) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564827) (lf 109963377229878) (lf 1564827) (lf 1564827)) (node (lf 7047274567) (lf 138005085356148) (lf 7047274567) (lf 7047274567)) (lf 3457359)) (node (node (lf 88859811120685952352403462) (lf 900825489194090526) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 123158993158220) (lf 1630403) (lf 1630403)) (node (lf 9298240007368015970476) (lf 936831194992132104) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 14228414492))) (node (node (node (lf 9463472261) (lf 109964049014848) (lf 9463472261) (lf 9463472261)) (node (lf 96218744414351) (lf 138553498501160) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178579145) (lf 1098963530625744908) (lf 132505178579145) (lf 132505178579145)) (node (lf 1112522164304265398) (lf 828753600967917590) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1171471) (lf 138553498820732) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 117661167370286) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6375989279) (lf 792724804284579878) (lf 6375989279) (lf 6375989279)) (node (lf 3309861) (lf 1108015264664830060) (lf 3309861) (lf 3309861))) (node (node (lf 1269907) (lf 112155421147164) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 1080987068085960758) (lf 4094009373) (lf 4094009373)) (node (lf 16577781927) (lf 138002669551686) (lf 16577781927) (lf 16577781927)) (lf 3342697)) (node (node (lf 57727649128485) (lf 117661972545566) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670170696942895236) (lf 138552827412558) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1080995317913796782) (lf 891813890416492552) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 864777994370547742))) (node (node (node (lf 2617368583) (lf 13422411843) (lf 2617368583) (lf 2617368583)) (node (lf 7583703087) (lf 7527136367765052981292) (lf 7583703087) (lf 7583703087)) (node (lf 134704470204565) (lf 1071941932995690510) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549869) (lf 9002803831672416895012) (lf 16980549869) (lf 16980549869))) (node (node (lf 3288440841) (lf 13422100508) (lf 3288440841) (lf 3288440841)) (node (lf 101717107859607) (lf 1080987067549089838) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892547) (lf 1098969578946330662) (lf 1892547) (lf 1892547)) (lf 3391797)) (node (node (lf 15101075615) (lf 131956428636188) (lf 15101075615) (lf 15101075615)) (node (lf 4228309023) (lf 117660629712960) (lf 4228309023) (lf 4228309023)) (node (lf 15906726091) (lf 1062977065811017832) (lf 15906726091) (lf 15906726091)) (lf 3391869)) (node (node (lf 1417261) (lf 1080958476085461032) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 1130484879457419272) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192074449) (lf 6493992581253686394892) (lf 132507192074449) (lf 132507192074449)) (lf 112163272884264))) (node (node (node (lf 73735) (lf 116561924350028) (lf 73735) (lf 73735)) (node (lf 131954281685164) (lf 9298077842039919706156) (lf 131954281685164) (lf 131954281685164)) (node (lf 9076798001593970114710) (lf 1130533258775068692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16107962560) (lf 114361558679590) (lf 16107962560) (lf 16107962560))) (node (node (lf 117110136283283) (lf 1135001672419213340) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416630964) (lf 1008918478797242420) (lf 12416630964) (lf 12416630964)) (node (lf 7852564549) (lf 1071953478740197424) (lf 7852564549) (lf 7852564549)) (lf 3547567)) (node (node (lf 88255274414891845003001860) (lf 963864888860835870) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028272) (lf 14362935374) (lf 175926223028272) (lf 175926223028272)) (node (lf 132507057873069) (lf 1130538762775740532) (lf 132507057873069) (lf 132507057873069)) (lf 94568939094044)) (node (node (lf 103915728511141) (lf 1080962874132037672) (lf 103915728511141) (lf 103915728511141)) (node (lf 15772246155) (lf 1130531058946473992) (lf 15772246155) (lf 15772246155)) (node (lf 7986913395) (lf 9076861010750892507148) (lf 7986913395) (lf 7986913395)) (lf 117659287257123))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123158389948460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460010125) (lf 116561117970472) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249052438445024641036) (lf 1098963530357309448) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577880243) (lf 6125057700878335901710) (lf 16577880243) (lf 16577880243))) (node (node (lf 109960357789828) (lf 1135019264605519939) (lf 109960357789828) (lf 109960357789828)) (node (lf 16308936883) (lf 1135001672419491884) (lf 16308936883) (lf 16308936883)) (node (lf 1827037) (lf 882790749182656534) (lf 1827037) (lf 1827037)) (node (lf 3293443) (lf 114361558761520) (lf 3293443) (lf 3293443))) (node (node (lf 954862087049461892) (lf 117659421491228) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516147) (lf 1080962874132250676) (lf 516147) (lf 516147)) (node (lf 15638241477) (lf 1130538758212337712) (lf 15638241477) (lf 15638241477)) (lf 3342661)) (node (node (lf 810742502000967812) (lf 1008901984646184990) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1581247) (lf 15034122440) (lf 1581247) (lf 1581247)) (node (lf 132507057823917) (lf 936825697433911304) (lf 132507057823917) (lf 132507057823917)) (lf 98960543219740))) (node (node (node (lf 1089541) (lf 117659825102900) (lf 1089541) (lf 1089541)) (node (lf 91276186993368266130636814) (lf 15033024552) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8117504253868195217548) (lf 882790748511567884) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1103514964915290292) (lf 828759098391920660) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5167751181) (lf 131955624009840) (lf 5167751181) (lf 5167751181)) (node (lf 103916265447573) (lf 9297978763947629002798) (lf 103916265447573) (lf 103916265447573)) (node (lf 8389369933) (lf 138002669273124) (lf 8389369933) (lf 8389369933)) (node (lf 3473693) (lf 134154378739828) (lf 3473693) (lf 3473693))) (node (node (lf 963870386419851410) (lf 105558351282204) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1400987) (lf 1135017069474971702) (lf 1400987) (lf 1400987)) (node (lf 7986798663) (lf 114362363895876) (lf 7986798663) (lf 7986798663)) (lf 3539291)) (node (node (lf 1035927981531652258) (lf 109961766617118) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1459208065340948484) (lf 123159665279052) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 62129856897071) (lf 8560027915313891016712) (lf 62129856897071) (lf 62129856897071)) (lf 15033720860))) (node (node (node (lf 11074117765) (lf 105558351306816) (lf 11074117765) (lf 11074117765)) (node (lf 8781442908838841073806) (lf 963865989312004140) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131956429430988) (lf 738675560569667598) (lf 131956429430988) (lf 131956429430988)) (node (lf 958569) (lf 1044949472826425366) (lf 958569) (lf 958569))) (node (node (lf 96217938911371) (lf 774706000279355420) (lf 96217938911371) (lf 96217938911371)) (node (lf 11437260579116744491030) (lf 1008918478394589230) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843423) (lf 1130511269750145062) (lf 1843423) (lf 1843423)) (lf 3326247)) (node (node (lf 10478164998020038606860) (lf 14227718172) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980123837) (lf 116561655889984) (lf 16980123837) (lf 16980123837)) (node (lf 13282160193960349040680) (lf 1130534361642156102) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375473)) (node (node (lf 1400875) (lf 1135024764445753374) (lf 1400875) (lf 1400875)) (node (lf 127008023060679) (lf 138552828133500) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856946281) (lf 1044949471886901256) (lf 62129856946281) (lf 62129856946281)) (lf 116558836293662))) (node (node (node (lf 9597689991) (lf 15034024003) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446953) (lf 8855301941074556616748) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002017000365523092) (lf 792718756500865044) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 210014640652350) (lf 936857585150640164) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 149536802701320) (lf 15032713244) (lf 149536802701320) (lf 149536802701320)) (node (lf 135802505322663) (lf 954868686198931508) (lf 135802505322663) (lf 135802505322663)) (node (lf 1990851) (lf 101166882185264) (lf 1990851) (lf 1990851)) (lf 3522871)) (node (node (lf 303139) (lf 819741997224230942) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 1135023667215827008) (lf 12953575607) (lf 12953575607)) (node (lf 1941613) (lf 1130538761970434152) (lf 1941613) (lf 1941613)) (lf 3359103)) (node (node (lf 59926672416781) (lf 95662746484776) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035209) (lf 1130494775062216712) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175177961) (lf 936845488911941644) (lf 16175177961) (lf 16175177961)) (lf 131948912074792)))) (node (node (node (node (lf 1335429) (lf 1135014320024813612) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486564) (lf 1135012667535654952) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871749) (lf 698136016963354636) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389566579) (lf 828759097989267470) (lf 8389566579) (lf 8389566579))) (node (node (lf 9597722763) (lf 14361935939) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 1080981569856733228) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810587) (lf 1130537656955863062) (lf 1810587) (lf 1810587)) (node (lf 3514795) (lf 1098979475960266800) (lf 3514795) (lf 3514795))) (node (node (lf 3691175955) (lf 98961281417244) (lf 3691175955) (lf 3691175955)) (node (lf 1564861) (lf 123159665082420) (lf 1564861) (lf 1564861)) (node (lf 15906676901) (lf 16846028984) (lf 15906676901) (lf 15906676901)) (lf 3342663)) (node (node (lf 1368103) (lf 963869286907412510) (lf 1368103) (lf 1368103)) (node (lf 1581241) (lf 131955758268528) (lf 1581241) (lf 1581241)) (node (lf 139104127590605) (lf 828740405888663560) (lf 139104127590605) (lf 139104127590605)) (lf 105557613084700))) (node (node (node (lf 4630585349) (lf 1135006073083625524) (lf 4630585349) (lf 4630585349)) (node (lf 91277957943850287122137102) (lf 15034122280) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898083468) (lf 138002669076492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974951) (lf 1044936278552674324) (lf 974951) (lf 974951))) (node (node (lf 112711552835717) (lf 15034138691) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025301) (lf 954868685796278318) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101305037) (lf 1130533259848810532) (lf 15101305037) (lf 15101305037)) (node (lf 3408159) (lf 1108015263054217324) (lf 3408159) (lf 3408159))) (node (node (lf 188437) (lf 1135012667535654940) (lf 188437) (lf 188437)) (node (lf 4362575925) (lf 123157516763190) (lf 4362575925) (lf 4362575925)) (node (lf 16577798375) (lf 1062957274601717828) (lf 16577798375) (lf 16577798375)) (lf 3195235)) (node (node (lf 26940786663461) (lf 1080973872335814686) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907840344261) (lf 1135030265090900044) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449960527) (lf 8560036922513145774088) (lf 7449960527) (lf 7449960527)) (lf 131948912074780))) (node (node (node (lf 13221798021) (lf 123158187761728) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 7527082324569524437036) (lf 1450033) (lf 1450033)) (node (lf 16309199059) (lf 882790748645785614) (lf 16309199059) (lf 16309199059)) (node (lf 2056427) (lf 6494001601647080685604) (lf 2056427) (lf 2056427))) (node (node (lf 95667109314694) (lf 116558835990556) (lf 95667109314694) (lf 95667109314694)) (node (lf 11437512784544503480342) (lf 1080959575597367342) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1892581) (lf 138002669289510) (lf 1892581) (lf 1892581)) (lf 3391789)) (node (node (lf 10551960982613777399822) (lf 138546787237916) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1135012671898681516) (lf 1135017070146060352) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 131957033582820) (lf 138004280246376) (lf 131957033582820) (lf 131957033582820)) (lf 3506545)) (node (node (lf 11745468587) (lf 783720896249823272) (lf 11745468587) (lf 11745468587)) (node (lf 963880284776317062) (lf 131956429471856) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1657386792662171696) (lf 9076861008551869251592) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 1080950779504255006))) (node (node (node (lf 10134610055) (lf 138551888207996) (lf 10134610055) (lf 10134610055)) (node (lf 106114751783085) (lf 116561655726124) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804653068487) (lf 1130511268542185492) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980517057) (lf 1098992669294493732) (lf 16980517057) (lf 16980517057))) (node (node (lf 12013723795) (lf 864785690750451740) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 109963243012148) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315726437) (lf 1130512369932877872) (lf 7315726437) (lf 7315726437)) (lf 3350935)) (node (node (lf 1351843) (lf 116558836072478) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 1135030264285593664) (lf 12819292319) (lf 12819292319)) (node (lf 68727060930637) (lf 1130537662727225452) (lf 68727060930637) (lf 68727060930637)) (lf 3473791)) (node (node (lf 90673421184014633310388236) (lf 1080959575597105192) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1044945627757707400) (lf 138001058430984) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175177905) (lf 1044936278015803404) (lf 16175177905) (lf 16175177905)) (lf 810742501865848876)))) (node (node (node (node (lf 1335431) (lf 117659421491235) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488437388) (lf 131954818023464) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 738675560435449868) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104664576181) (lf 1071957875914293262) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13624270987) (lf 131948912164931) (lf 13624270987) (lf 13624270987)) (node (lf 11363716799950764785684) (lf 900818893197967406) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1826971) (lf 1130500274499485732) (lf 1826971) (lf 1826971)) (node (lf 3408145) (lf 1062963873080770608) (lf 3408145) (lf 3408145))) (node (node (lf 118208171532435) (lf 864791188308672540) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056381) (lf 9298239976024551850036) (lf 2056381) (lf 2056381)) (node (lf 1892455) (lf 138004548485228) (lf 1892455) (lf 1892455)) (lf 3490125)) (node (node (lf 56628540203047) (lf 954863187164315678) (lf 56628540203047) (lf 56628540203047)) (node (lf 614467) (lf 1135039060915486832) (lf 614467) (lf 614467)) (node (lf 9298240007368016167116) (lf 936830095480487944) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 112163272884252))) (node (node (node (lf 2483200005) (lf 1080963977066709046) (lf 2483200005) (lf 2483200005)) (node (lf 97318524477583) (lf 131955757547560) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920488879339945998) (lf 1130533258238197772) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 135805928259798) (lf 9076861015148939018260) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 112161729912970) (lf 131956429054064) (lf 112161729912970) (lf 112161729912970)) (node (lf 6936804533563976614036) (lf 9298023799943902789678) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16980353229) (lf 1130537657895387172) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 1071984268622545000) (lf 3178789) (lf 3178789))) (node (node (lf 237595) (lf 15034023964) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 123159665098806) (lf 4094074925) (lf 4094074925)) (node (lf 16040911047) (lf 1130537660042870852) (lf 16040911047) (lf 16040911047)) (lf 3211625)) (node (node (lf 57727649128487) (lf 116558836383774) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377247941) (lf 131955623329870) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507192058031) (lf 8560081958509419560968) (lf 132507192058031) (lf 132507192058031)) (lf 774708756708950046))) (node (node (node (lf 2617319431) (lf 1135012667535679552) (lf 2617319431) (lf 2617319431)) (node (lf 62125695688745) (lf 963870387358580780) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929188018558074372242) (lf 138002669092878) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1711436585662906428) (lf 828759099465662500) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1006739465) (lf 94560953106460) (lf 1006739465) (lf 1006739465)) (node (lf 105015777091751) (lf 123159665033262) (lf 105015777091751) (lf 105015777091751)) (node (lf 1876131) (lf 1130533259983028262) (lf 1876131) (lf 1876131)) (lf 3522863)) (node (node (lf 12819095695) (lf 15034138652) (lf 12819095695) (lf 12819095695)) (node (lf 4362592287) (lf 8855355995265201438784) (lf 4362592287) (lf 4362592287)) (node (lf 131957033566408) (lf 138004682899566) (lf 131957033566408) (lf 131957033566408)) (lf 3187075)) (node (node (lf 15772016811) (lf 116559775629352) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 698134917183275016) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194349) (lf 936830095748923404) (lf 16175194349) (lf 16175194349)) (lf 100066497314856))) (node (node (node (lf 13355901063) (lf 112155421147203) (lf 13355901063) (lf 13355901063)) (node (lf 105564995961004) (lf 954875282731925548) (lf 105564995961004) (lf 105564995961004)) (node (lf 1108007568553951382) (lf 1044920335634071572) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16913400000) (lf 936845490656772134) (lf 16913400000) (lf 16913400000))) (node (node (lf 1220629) (lf 117659287257116) (lf 1220629) (lf 1220629)) (node (lf 106115288719541) (lf 1080973873812209716) (lf 106115288719541) (lf 106115288719541)) (node (lf 7852630117) (lf 1130531061630828592) (lf 7852630117) (lf 7852630117)) (lf 3473729)) (node (node (lf 1351717) (lf 7084324430306089467934) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702576) (lf 123158994157644) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 110016382146554406048989228) (lf 1130537662861443182) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 89620801110044)) (node (node (lf 97318390292621) (lf 116560312565800) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302231115) (lf 114359612276744) (lf 5302231115) (lf 5302231115)) (node (lf 132506789224625) (lf 1071971069919608844) (lf 132506789224625) (lf 132506789224625)) (lf 94568939372588)))) (node (node (node (node (lf 1597579) (lf 1080959579020197934) (lf 1597579) (lf 1597579)) (node (lf 61026184060967) (lf 123158993141800) (lf 61026184060967) (lf 61026184060967)) (node (lf 121509793800333) (lf 792718755963994124) (lf 121509793800333) (lf 121509793800333)) (node (lf 134705544077493) (lf 6493929535256949604372) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1946263563) (lf 15034122307) (lf 1946263563) (lf 1946263563)) (node (lf 99517816152213) (lf 900819992709611566) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056395) (lf 1130511269615927332) (lf 2056395) (lf 2056395)) (node (lf 3424537) (lf 114362498351174) (lf 3424537) (lf 3424537))) (node (node (lf 118209782210711) (lf 123157516566556) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056383) (lf 116561655808054) (lf 2056383) (lf 2056383)) (node (lf 7047274535) (lf 135252279517302) (lf 7047274535) (lf 7047274535)) (lf 3539279)) (node (node (lf 100617059360903) (lf 864777995108745246) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 1135019264605536332) (lf 1663171) (lf 1663171)) (node (lf 9298226494919463764140) (lf 6125057697579801018376) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 14227628060))) (node (node (node (lf 10000343173) (lf 109964048228416) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971407) (lf 1135039055815114792) (lf 131403384971407) (lf 131403384971407)) (node (lf 132506252353741) (lf 1130537656284774412) (lf 132506252353741) (lf 132506252353741)) (node (lf 135805122822326) (lf 828759098526138390) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 3154370575) (lf 138553498501187) (lf 3154370575) (lf 3154370575)) (node (lf 9002857884217955877012) (lf 123158725509166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778271) (lf 1130500274633703462) (lf 778271) (lf 778271)) (node (lf 3326245) (lf 9076861061328427384936) (lf 3326245) (lf 3326245))) (node (node (lf 1269899) (lf 116561923375132) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 1135030263614505014) (lf 8389107757) (lf 8389107757)) (node (lf 15503777959) (lf 1130531063107223622) (lf 15503777959) (lf 15503777959)) (lf 3178861)) (node (node (lf 57727112224777) (lf 123159530684446) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172895966150788) (lf 131956428636238) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131957436268718) (lf 114361558433800) (lf 131957436268718) (lf 131957436268718)) (lf 109961766527006))) (node (node (node (lf 4764852231) (lf 13423370318) (lf 4764852231) (lf 4764852231)) (node (lf 3288703017) (lf 864785691690139692) (lf 3288703017) (lf 3288703017)) (node (lf 1098999269653364932) (lf 1130534357884059662) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549821) (lf 114361558663204) (lf 16980549821) (lf 16980549821))) (node (node (lf 1225005487863463944) (lf 112155286634524) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 135802102669479) (lf 1135030263077634094) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892515) (lf 1130537658029604902) (lf 1892515) (lf 1892515)) (lf 3424565)) (node (node (lf 1573022) (lf 138553498501148) (lf 1573022) (lf 1573022)) (node (lf 516151) (lf 1080969471202017344) (lf 516151) (lf 516151)) (node (lf 15906726059) (lf 1130533264412213352) (lf 15906726059) (lf 15906726059)) (lf 3416479)) (node (node (lf 26941055131685) (lf 1135001672419213352) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 698140414741495816) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192074417) (lf 828752500785184780) (lf 132507192074417) (lf 132507192074417)) (lf 10939383848))) (node (node (node (lf 73733) (lf 117661435002947) (lf 73733) (lf 73733)) (node (lf 1466419) (lf 116559775907884) (lf 1466419) (lf 1466419)) (node (lf 778333) (lf 1130534358286712852) (lf 778333) (lf 778333)) (node (lf 3162371) (lf 1044936279760633894) (lf 3162371) (lf 3162371))) (node (node (lf 117110136283269) (lf 864786790262095900) (lf 117110136283269) (lf 117110136283269)) (node (lf 12886417590) (lf 8855355988668131672116) (lf 12886417590) (lf 12886417590)) (node (lf 7852564517) (lf 1130534360165761072) (lf 7852564517) (lf 7852564517)) (lf 3178821)) (node (node (lf 88255274414894044026257412) (lf 1008900885134540830) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223011888) (lf 15034024014) (lf 175926223011888) (lf 175926223011888)) (node (lf 139104127639757) (lf 5460866824533992112136) (lf 139104127639757) (lf 139104127639757)) (lf 107213926793244)) (node (node (lf 97318390243469) (lf 123157516566568) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053954476615417994) (lf 1062934733338279944) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577896691) (lf 828743704826249230) (lf 16577896691) (lf 16577896691)) (lf 117659288231980))))) (node (node (node (node (node (lf 1106053) (lf 1080958479508570156) (lf 1106053) (lf 1106053)) (node (lf 130304812884133) (lf 117660629598248) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124504285601153036) (lf 1130537656016338952) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16309182643) (lf 6493992582353198022670) (lf 16309182643) (lf 16309182643))) (node (node (lf 13422895238) (lf 14228414542) (lf 13422895238) (lf 13422895238)) (node (lf 12282388627) (lf 123159530799148) (lf 12282388627) (lf 12282388627)) (node (lf 1810643) (lf 1044920335768289302) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 1044936280431722544) (lf 3350935) (lf 3350935))) (node (node (lf 116560313360516) (lf 123156979630108) (lf 116560313360516) (lf 116560313360516)) (node (lf 516139) (lf 1135006070466002996) (lf 516139) (lf 516139)) (node (lf 15638241445) (lf 107764488822852) (lf 15638241445) (lf 15638241445)) (lf 3162439)) (node (node (lf 1026919682631049378) (lf 8855220868584682405918) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1581245) (lf 131955624050800) (lf 1581245) (lf 1581245)) (node (lf 139104396091597) (lf 6051171642093026263048) (lf 139104396091597) (lf 139104396091597)) (lf 100066497314844))) (node (node (node (lf 872488965) (lf 123157383241780) (lf 872488965) (lf 872488965)) (node (lf 91277957943850287122169894) (lf 131948912164904) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707800064226900869260) (lf 891797947766325260) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135041811574325428) (lf 936845489448812564) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 42334217805837) (lf 138552693514364) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702859493557) (lf 900825490267832366) (lf 134702859493557) (lf 134702859493557)) (node (lf 6241755165) (lf 1044925283906158628) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 135253890367606) (lf 3490077) (lf 3490077))) (node (node (lf 963870385950048390) (lf 116561117970460) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056363) (lf 1008918478931460150) (lf 2056363) (lf 2056363)) (node (lf 7986798631) (lf 138002669535300) (lf 7986798631) (lf 7986798631)) (lf 3318163)) (node (node (lf 1035923583015338118) (lf 116561655611422) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11953940561512599404548) (lf 1080981572004216908) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584211023) (lf 9002749773083725561864) (lf 7584211023) (lf 7584211023)) (lf 15032934428))) (node (node (node (lf 13221601413) (lf 116561118781504) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959783715651726) (lf 1008901985585709100) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131956429430984) (lf 747682759824424974) (lf 131956429430984) (lf 131956429430984)) (node (lf 206716105818216) (lf 1062963871335940118) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 96217938911367) (lf 864777994168942620) (lf 96217938911367) (lf 96217938911367)) (node (lf 11437512784544503578662) (lf 116559910125614) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843421) (lf 891803996086911014) (lf 1843421) (lf 1843421)) (lf 3408169)) (node (node (lf 1302559) (lf 14361935900) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 117661167517760) (lf 12685058221) (lf 12685058221)) (node (lf 132506789404873) (lf 1130537660177088582) (lf 132506789404873) (lf 132506789404873)) (lf 3408241)) (node (node (lf 3154485291) (lf 1080987066475347998) (lf 3154485291) (lf 3154485291)) (node (lf 118210990497927) (lf 131956429455472) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129856946225) (lf 1062963870396416008) (lf 62129856946225) (lf 62129856946225)) (lf 117658347921438))) (node (node (node (lf 10134560903) (lf 15034024131) (lf 10134560903) (lf 10134560903)) (node (lf 7583703081) (lf 9298023798844391161900) (lf 7583703081) (lf 7583703081)) (node (lf 1098999269653250196) (lf 101165472841748) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 210014640521278) (lf 1044949473765949476) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10134659219) (lf 131948911853596) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 963875885453672500) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990819) (lf 138001058758704) (lf 1990819) (lf 1990819)) (lf 3359035)) (node (node (lf 319523) (lf 864777994169024542) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 1080981571198910528) (lf 12953575599) (lf 12953575599)) (node (lf 68727060930667) (lf 1071986464089030764) (lf 68727060930667) (lf 68727060930667)) (lf 3383707)) (node (node (lf 59927477723173) (lf 116559909863464) (lf 59927477723173) (lf 59927477723173)) (node (lf 1044949476249747652) (lf 792718755695558664) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507057856721) (lf 8707655913298387664908) (lf 132507057856721) (lf 132507057856721)) (lf 138549404860456)))) (node (node (node (node (lf 1597573) (lf 864786796906020910) (lf 1597573) (lf 1597573)) (node (lf 8707655931444491223180) (lf 13422411816) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 698139315498287116) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389566565) (lf 936845489046159374) (lf 8389566565) (lf 8389566565))) (node (node (lf 11476770955) (lf 15033720910) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 1135024765385277484) (lf 1482805) (lf 1482805)) (node (lf 1827027) (lf 747687708499165220) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 1107986675215024176) (lf 3547567) (lf 3547567))) (node (node (lf 2080563207) (lf 117659824193564) (lf 2080563207) (lf 2080563207)) (node (lf 1548467) (lf 1080981570393604148) (lf 1548467) (lf 1548467)) (node (lf 16443547845) (lf 127555698122856) (lf 16443547845) (lf 16443547845)) (lf 3375437)) (node (node (lf 30239724216359) (lf 1008905283181117470) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581233) (lf 138552828035196) (lf 1581233) (lf 1581233)) (node (lf 139104127590573) (lf 936826796945555464) (lf 139104127590573) (lf 139104127590573)) (lf 13422321692))) (node (node (node (lf 1409392645) (lf 864791188510081078) (lf 1409392645) (lf 1409392645)) (node (lf 97318524510375) (lf 131955623329832) (lf 97318524510375) (lf 97318524510375)) (node (lf 61028197523471) (lf 1044920335097200652) (lf 61028197523471) (lf 61028197523471)) (node (lf 974903) (lf 1071957876316946452) (lf 974903) (lf 974903))) (node (node (lf 94567463469188) (lf 131955757547587) (lf 94567463469188) (lf 94567463469188)) (node (lf 103915996881045) (lf 963875885051019310) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980386013) (lf 1071946881670430756) (lf 16980386013) (lf 16980386013)) (node (lf 3440927) (lf 9076861041537218084932) (lf 3440927) (lf 3440927))) (node (node (lf 188425) (lf 13422411804) (lf 188425) (lf 188425)) (node (lf 4362575917) (lf 1135007169977630774) (lf 4362575917) (lf 4362575917)) (node (lf 15638257863) (lf 1130533261996294212) (lf 15638257863) (lf 15638257863)) (lf 3228003)) (node (node (lf 22542605918217) (lf 1135017067864358942) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713432342661) (lf 9298239989218691383372) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927759) (lf 9002758780282980319240) (lf 7449927759) (lf 7449927759)) (lf 138549404860444))) (node (node (node (lf 7231862348606289805445) (lf 1080969474624847936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719405) (lf 954862088592195628) (lf 3288719405) (lf 3288719405)) (node (lf 14295916691) (lf 891797947900542990) (lf 14295916691) (lf 14295916691)) (node (lf 2072701) (lf 828753601907441700) (lf 2072701) (lf 2072701))) (node (node (lf 95668115988618) (lf 117658347618332) (lf 95668115988618) (lf 95668115988618)) (node (lf 101717107957927) (lf 1135002771931119662) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925349) (lf 1044926383417786406) (lf 1925349) (lf 1925349)) (lf 3457325)) (node (node (lf 10671546511) (lf 14363033628) (lf 10671546511) (lf 10671546511)) (node (lf 1564735) (lf 918839882334961728) (lf 1564735) (lf 1564735)) (node (lf 1080992019110461640) (lf 129756331991148) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3252619)) (node (node (lf 11611234443) (lf 864785690750451752) (lf 11611234443) (lf 11611234443)) (node (lf 1035937878814244998) (lf 138553499238524) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1657386792662138928) (lf 936826797213990924) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1134996726899245086))) (node (node (node (lf 11208351879) (lf 138551887888451) (lf 11208351879) (lf 11208351879)) (node (lf 132503030849709) (lf 123158725492780) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804116066455) (lf 1130512368053829652) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980385985) (lf 1107999868549251108) (lf 16980385985) (lf 16980385985))) (node (node (lf 14161207443) (lf 918828887084204060) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 116561655791668) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7852597349) (lf 114361021718576) (lf 7852597349) (lf 7852597349)) (lf 3375425)) (node (node (lf 1368227) (lf 123155905839134) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 9298239982621621616704) (lf 12819226783) (lf 12819226783)) (node (lf 68727060930605) (lf 1108015261108060268) (lf 68727060930605) (lf 68727060930605)) (lf 3506559)) (node (node (lf 90673421238059478307651596) (lf 1135002771930857512) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044949476249747592) (lf 882790748243132424) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507057660081) (lf 1062950676525318156) (lf 132507057660081) (lf 132507057660081)) (lf 864785697394393132)))) (node (node (node (node (lf 1597575) (lf 123156980588590) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 138551887888424) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 1130493675819008012) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104664461525) (lf 1071971070053826574) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13624500363) (lf 138549404860494) (lf 13624500363) (lf 13624500363)) (node (lf 11363716799950764670996) (lf 954862088726413358) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1728715) (lf 101166076878884) (lf 1728715) (lf 1728715)) (node (lf 3457297) (lf 1071971072335527984) (lf 3457297) (lf 3457297))) (node (node (lf 118209782145171) (lf 109963377033244) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564851) (lf 900825490804703286) (lf 1564851) (lf 1564851)) (node (lf 7449944167) (lf 130854233006190) (lf 7449944167) (lf 7449944167)) (lf 3359055)) (node (node (lf 88859811084653856798556166) (lf 963870386419056670) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 116561923391564) (lf 680003) (lf 680003)) (node (lf 9298240007368016167084) (lf 6493929528659879837704) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 10939383836))) (node (node (node (lf 4630683653) (lf 1135007172595253302) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221927) (lf 138552827412520) (lf 131403519221927) (lf 131403519221927)) (node (lf 12322920488879339913230) (lf 1071941932861472780) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 135805928259766) (lf 828752501456273430) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 918828891447050372) (lf 131956428636227) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759972) (lf 109962840358958) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826911) (lf 1107975678689460260) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 1099005866386817128) (lf 3195173) (lf 3195173))) (node (node (lf 253979) (lf 131954818023452) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 1080981570527821878) (lf 4094074909) (lf 4094074909)) (node (lf 16040911015) (lf 1130538759554515012) (lf 16040911015) (lf 16040911015)) (lf 3228009)) (node (node (lf 57727112241161) (lf 117658348011550) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747289221) (lf 138552693194830) (lf 117111747289221) (lf 117111747289221)) (node (lf 131957436268774) (lf 8781442887394336833544) (lf 131957436268774) (lf 131957436268774)) (lf 878296495940796446))) (node (node (node (lf 4764803079) (lf 112163609403468) (lf 4764803079) (lf 4764803079)) (node (lf 4362477615) (lf 1008906383632285740) (lf 4362477615) (lf 4362477615)) (node (lf 134704470319301) (lf 1044920335231418382) (lf 134704470319301) (lf 134704470319301)) (node (lf 1711436585126035516) (lf 936845490522554404) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 3288457229) (lf 95660598951964) (lf 3288457229) (lf 3288457229)) (node (lf 105015777091735) (lf 1080981569990950958) (lf 105015777091735) (lf 105015777091735)) (node (lf 1925351) (lf 1071947981182058534) (lf 1925351) (lf 1925351)) (lf 3244337)) (node (node (lf 14966579343) (lf 131955757547548) (lf 14966579343) (lf 14966579343)) (node (lf 532543) (lf 9298077853035035983936) (lf 532543) (lf 532543)) (node (lf 7449976939) (lf 138005085552756) (lf 7449976939) (lf 7449976939)) (lf 3219847)) (node (node (lf 15771984011) (lf 117659287257128) (lf 15771984011) (lf 15771984011)) (node (lf 110514274869385) (lf 1130480481410842632) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192107217) (lf 6493929530858903093260) (lf 132507192107217) (lf 132507192107217)) (lf 105564055535656))) (node (node (node (lf 13356032135) (lf 112163272900684) (lf 13356032135) (lf 13356032135)) (node (lf 131953275027628) (lf 963882481986666540) (lf 131953275027628) (lf 131953275027628)) (node (lf 1108003719927611542) (lf 1130531059751780372) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16913268928) (lf 8560081975002093977638) (lf 16913268928) (lf 16913268928))) (node (node (lf 1946329107) (lf 123156845395996) (lf 1946329107) (lf 1946329107)) (node (lf 105565532897460) (lf 1135017069340753972) (lf 105565532897460) (lf 105565532897460)) (node (lf 7315693637) (lf 1062946279485440048) (lf 7315693637) (lf 7315693637)) (lf 3506497)) (node (node (lf 29140078370853) (lf 900814494077648926) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028284) (lf 1135019269706186828) (lf 175926223028284) (lf 175926223028284)) (node (lf 110016824868412175078228012) (lf 1108016360619688046) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 86865915133980)) (node (node (lf 95119232770189) (lf 117659824193576) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 138002669043720) (lf 15772262603) (lf 15772262603)) (node (lf 16174948529) (lf 1098992667683880972) (lf 16174948529) (lf 16174948529)) (lf 107213927071788)))) (node (node (node (node (lf 1335443) (lf 1135002774548742190) (lf 1335443) (lf 1335443)) (node (lf 61026184060943) (lf 1135019264605519912) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886822541) (lf 1130500272888872972) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135041812513980628) (lf 828744804740546580) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1946263557) (lf 15034122435) (lf 1946263557) (lf 1946263557)) (node (lf 134702322573477) (lf 954863188238057518) (lf 134702322573477) (lf 134702322573477)) (node (lf 1663131) (lf 891802896575283236) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 127557308973160) (lf 3375389) (lf 3375389))) (node (node (lf 118209782145159) (lf 1080963973643681820) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 117661167435830) (lf 1466539) (lf 1466539)) (node (lf 7986864231) (lf 138005219573878) (lf 7986864231) (lf 7986864231)) (lf 3359067)) (node (node (lf 127005875364007) (lf 963875883977277470) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 123159531061324) (lf 1728707) (lf 1728707)) (node (lf 9298240007367613317292) (lf 6493992579054663139336) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 14361583644))) (node (node (node (lf 11074084997) (lf 918839888039215168) (lf 11074084997) (lf 11074084997)) (node (lf 131403384938639) (lf 7084333445201925619756) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353737) (lf 1130538755796418572) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986913385) (lf 936845489583030294) (lf 7986913385) (lf 7986913385))) (node (node (lf 5301854223) (lf 138553499082876) (lf 5301854223) (lf 5301854223)) (node (lf 9002857885867424645268) (lf 1135017068938100782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101321431) (lf 101166211096614) (lf 15101321431) (lf 15101321431)) (node (lf 3162407) (lf 9076870070726705397868) (lf 3162407) (lf 3162407))) (node (node (lf 10478020865789331144716) (lf 117661435002908) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107741) (lf 9298239977124063477814) (lf 8389107741) (lf 8389107741)) (node (lf 1908841) (lf 1062958374113345606) (lf 1908841) (lf 1908841)) (lf 3244397)) (node (node (lf 57727649128457) (lf 1080980469405581342) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 138553498501198) (lf 1630279) (lf 1630279)) (node (lf 131957436235950) (lf 1044936277747367944) (lf 131957436235950) (lf 131957436235950)) (lf 918821190502998046))) (node (node (node (lf 2617434119) (lf 14228717635) (lf 2617434119) (lf 2617434119)) (node (lf 4362477613) (lf 954868685662060588) (lf 4362477613) (lf 4362477613)) (node (lf 990909030104334484) (lf 1130537656418992142) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980484285) (lf 1044936279626416164) (lf 16980484285) (lf 16980484285))) (node (node (lf 149534520999944) (lf 5234819100) (lf 149534520999944) (lf 149534520999944)) (node (lf 135802102669463) (lf 1008906384169156660) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990891) (lf 1107976778201088038) (lf 1990891) (lf 1990891)) (lf 3506485)) (node (node (lf 1835166) (lf 1135039055815114780) (lf 1835166) (lf 1835166)) (node (lf 4228243487) (lf 1135012667535769664) (lf 4228243487) (lf 4228243487)) (node (lf 16040943819) (lf 1071984265065775208) (lf 16040943819) (lf 16040943819)) (lf 3473789)) (node (node (lf 59926403964965) (lf 864786790262095912) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 738675560167014408) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175194321) (lf 936838891842076684) (lf 16175194321) (lf 16175194321)) (lf 14228676648))) (node (node (node (lf 335881) (lf 123158993141827) (lf 335881) (lf 335881)) (node (lf 3691421747) (lf 117659287535660) (lf 3691421747) (lf 3691421747)) (node (lf 761931) (lf 1130537656821645332) (lf 761931) (lf 761931)) (node (lf 3187075) (lf 1107986674543935526) (lf 3187075) (lf 3187075))) (node (node (lf 98966046916740) (lf 109962840096796) (lf 98966046916740) (lf 98966046916740)) (node (lf 12886417588) (lf 116560312778804) (lf 12886417588) (lf 12886417588)) (node (lf 6778560549) (lf 1098975076504469552) (lf 6778560549) (lf 6778560549)) (lf 3195205)) (node (node (lf 99517413499013) (lf 900815593589293086) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575609) (lf 131954818023502) (lf 12953575609) (lf 12953575609)) (node (lf 139104127639725) (lf 5534653800828964536328) (lf 139104127639725) (lf 139104127639725)) (lf 95668450738204)) (node (node (lf 130304007577765) (lf 1080963973643681832) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 1130533257969762312) (lf 1679437) (lf 1679437)) (node (lf 16443662547) (lf 936830095883141134) (lf 16443662547) (lf 16443662547)) (lf 123156845396003))))) (node (node (node (node (node (lf 1138821) (lf 1080971124496269356) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 123158187737128) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 1107970729612066824) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224480056519836713138) (lf 936838891976294414) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13422895236) (lf 14227718211) (lf 13422895236) (lf 13422895236)) (node (lf 16308953267) (lf 1080980470345105452) (lf 16308953267) (lf 16308953267)) (node (lf 1810635) (lf 1130531059885998102) (lf 1810635) (lf 1810635)) (node (lf 3449251) (lf 1062950678941237296) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 1080959575597105180) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 123159530864692) (lf 417835) (lf 417835)) (node (lf 16443613413) (lf 138001864130628) (lf 16443613413) (lf 16443613413)) (lf 3211591)) (node (node (lf 1026915284114751620) (lf 900818892124225566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953526449) (lf 138552693817468) (lf 12953526449) (lf 12953526449)) (node (lf 139104396091565) (lf 6124958618387998687240) (lf 139104396091565) (lf 139104396091565)) (lf 100060054863900))) (node (node (node (lf 1409359877) (lf 123157382455348) (lf 1409359877) (lf 1409359877)) (node (lf 91277957880799342247591950) (lf 138546787237928) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132620) (lf 1130512367516958732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023543) (lf 9002803822876323872788) (lf 2023543) (lf 2023543))) (node (node (lf 81000834017453136196747268) (lf 138552693194819) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 101716973625493) (lf 7527136368864564609070) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389369885) (lf 1130531060825522212) (lf 8389369885) (lf 8389369885)) (node (lf 3522845) (lf 1071984267011932264) (lf 3522845) (lf 3522845))) (node (node (lf 963870386419851398) (lf 117660629598236) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056347) (lf 8855355989767643299894) (lf 2056347) (lf 2056347)) (node (lf 6912794663) (lf 1044942876092203076) (lf 6912794663) (lf 6912794663)) (lf 3514795)) (node (node (lf 1035927981061849222) (lf 117661167239198) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1459221259480481796) (lf 1135024767532761164) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584210991) (lf 6494001586253917896712) (lf 7584210991) (lf 7584210991)) (lf 15033983004))) (node (node (node (lf 11074183301) (lf 116561117995072) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959783715618958) (lf 7084360466799689891884) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 1130494775464869902) (lf 1728595) (lf 1728595)) (node (lf 2072827) (lf 1071971070590697494) (lf 2072827) (lf 2072827))) (node (node (lf 783713206178758790) (lf 109961766223900) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11437512784544503578646) (lf 117659421753390) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843409) (lf 1130512369261789222) (lf 1843409) (lf 1843409)) (lf 3457321)) (node (node (lf 10551816850382935736334) (lf 15033024540) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091061) (lf 123158725656640) (lf 16980091061) (lf 16980091061)) (node (lf 132506789388489) (lf 1130538759688732742) (lf 132506789388489) (lf 132506789388489)) (lf 3457393)) (node (node (lf 3154468875) (lf 1135030262003892254) (lf 3154468875) (lf 3154468875)) (node (lf 127007083520135) (lf 138553499222140) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129856913457) (lf 1071971069651173384) (lf 62129856913457) (lf 62129856913457)) (lf 123156242350110))) (node (node (node (lf 11208302727) (lf 131954818023491) (lf 11208302727) (lf 11208302727)) (node (lf 7583834161) (lf 918844286689706028) (lf 7583834161) (lf 7583834161)) (node (lf 135804116164807) (lf 138001058529300) (lf 135804116164807) (lf 135804116164807)) (node (lf 210014103650366) (lf 1062963872275464228) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12013707411) (lf 138546786926620) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 8855301945472603127860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929278100447367282850) (lf 882802294390292528) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391803)) (node (node (lf 352291) (lf 109961766305822) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 1135024766727454784) (lf 12953575583) (lf 12953575583)) (node (lf 68726792478765) (lf 1130534364192292972) (lf 68726792478765) (lf 68726792478765)) (lf 3408255)) (node (node (lf 59926403915789) (lf 117659421491240) (lf 59926403915789) (lf 59926403915789)) (node (lf 936859236700815496) (lf 1130500272620437512) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507057856689) (lf 8781442889593360089100) (lf 132507057856689) (lf 132507057856689)) (lf 783720904101576748)))) (node (node (node (node (lf 1138823) (lf 918829992434565166) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486540) (lf 14228717608) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 698140415009931276) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389566517) (lf 8781442890692871716878) (lf 8389566517) (lf 8389566517))) (node (node (lf 13624254603) (lf 15033024579) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 1080987067414872108) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827019) (lf 1130494776941264932) (lf 1827019) (lf 1827019)) (node (lf 3178765) (lf 936856486444302384) (lf 3178765) (lf 3178765))) (node (node (lf 3691241495) (lf 123157382332444) (lf 3691241495) (lf 3691241495)) (node (lf 1548459) (lf 1080987067951743028) (lf 1548459) (lf 1548459)) (node (lf 16443547813) (lf 138004280049768) (lf 16443547813) (lf 16443547813)) (lf 3391821)) (node (node (lf 25841275035655) (lf 8855247890182446678046) (lf 25841275035655) (lf 25841275035655)) (node (lf 565315) (lf 131956429357168) (lf 565315) (lf 565315)) (node (lf 130307497500845) (lf 6493920521460625080328) (lf 130307497500845) (lf 130307497500845)) (lf 13423370268))) (node (node (node (lf 2483134469) (lf 100066497511478) (lf 2483134469) (lf 2483134469)) (node (lf 97318524510351) (lf 138552693194792) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920488879339946054) (lf 1130531059214909452) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 135805995245751) (lf 1098979474081218580) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 112159649513604) (lf 138552827732092) (lf 112159649513604) (lf 112159649513604)) (node (lf 134702859460757) (lf 1008911881324724270) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832804045) (lf 1130534359360454692) (lf 14832804045) (lf 14832804045)) (node (lf 3473695) (lf 9076861042636729712710) (lf 3473695) (lf 3473695))) (node (node (lf 172041) (lf 14228717596) (lf 172041) (lf 172041)) (node (lf 4362575901) (lf 123159530881078) (lf 4362575901) (lf 4362575901)) (node (lf 15638257831) (lf 1071964473856475204) (lf 15638257831) (lf 15638257831)) (lf 3309923)) (node (node (lf 57727112241189) (lf 963882481047142430) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377215173) (lf 14363033678) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449731119) (lf 828759097586614280) (lf 7449731119) (lf 7449731119)) (lf 138546787147804))) (node (node (node (lf 1105927) (lf 1080969471201927232) (lf 1105927) (lf 1105927)) (node (lf 62125695688749) (lf 1008905284120641580) (lf 62125695688749) (lf 62125695688749)) (node (lf 16309215443) (lf 1130512367651176462) (lf 16309215443) (lf 16309215443)) (node (lf 1711436585663037532) (lf 936839992964333604) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 95668115988614) (lf 123155905757212) (lf 95668115988614) (lf 95668115988614)) (node (lf 101717107957911) (lf 123159530815534) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990885) (lf 1130531060959739942) (lf 1990885) (lf 1990885)) (lf 3359023)) (node (node (lf 12819095703) (lf 15034122268) (lf 12819095703) (lf 12819095703)) (node (lf 4362592311) (lf 954875284074102848) (lf 4362592311) (lf 4362592311)) (node (lf 128108541542600) (lf 138004548681836) (lf 128108541542600) (lf 128108541542600)) (lf 3424633)) (node (node (lf 15772000427) (lf 109962705862696) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575395639430) (lf 1135039061855010928) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1657386792527921200) (lf 5534689831825006821388) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 1134993975838007326))) (node (node (node (lf 13355835527) (lf 138551888470140) (lf 13355835527) (lf 13355835527)) (node (lf 132504104607919) (lf 1135017068803883052) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553951430) (lf 114359612375060) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16175079617) (lf 9076861023945032040484) (lf 16175079617) (lf 16175079617))) (node (node (lf 14161436819) (lf 94563234840604) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 117661167419444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258181) (lf 138002669371440) (lf 7047258181) (lf 7047258181)) (lf 3408193)) (node (node (lf 1400995) (lf 1080950779504033822) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 112163608445004) (lf 1581121) (lf 1581121)) (node (lf 62129722466349) (lf 1130538762238869612) (lf 62129722466349) (lf 62129722466349)) (lf 3539327)) (node (node (lf 90673421238059478307602444) (lf 864790088797028392) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044949476249731208) (lf 1130511267736879112) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175145169) (lf 1107986672799105036) (lf 16175145169) (lf 16175145169)) (lf 918828892922937388)))) (node (node (node (node (lf 1204363) (lf 123156979802158) (lf 1204363) (lf 1204363)) (node (lf 26941189349415) (lf 116561923375144) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323533) (lf 747682759690207244) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104664461493) (lf 1107999867072856078) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7453250302387237781643) (lf 138546787237955) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740197) (lf 1008905284254859310) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056403) (lf 138001058660388) (lf 2056403) (lf 2056403)) (node (lf 3490065) (lf 9076861030542101807152) (lf 3490065) (lf 3490065))) (node (node (lf 100615985488007) (lf 100060793061404) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564843) (lf 963875885587890230) (lf 1564843) (lf 1564843)) (node (lf 7986815079) (lf 138004682702958) (lf 7986815079) (lf 7986815079)) (lf 3408207)) (node (node (lf 88859811120682653817520134) (lf 1008906382692761630) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 117661435019340) (lf 1614019) (lf 1614019)) (node (lf 8855504637150434525356) (lf 828744803935240200) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 5235040284))) (node (node (node (lf 4630814725) (lf 1135007169977540662) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221903) (lf 131956428636200) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085556937) (lf 1130534357749841932) (lf 123709085556937) (lf 123709085556937)) (node (lf 135805928128694) (lf 936838892513165334) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 112161729912964) (lf 131956429316208) (lf 112161729912964) (lf 112161729912964)) (node (lf 9002857885867424759956) (lf 116561655742510) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778319) (lf 1130538757407031332) (lf 778319) (lf 778319)) (node (lf 3227941) (lf 1071986467645800556) (lf 3227941) (lf 3227941))) (node (node (lf 1302683) (lf 138551887888412) (lf 1302683) (lf 1302683)) (node (lf 8389107765) (lf 1135024766056366134) (lf 8389107765) (lf 8389107765)) (node (lf 16577781959) (lf 114362498113606) (lf 16577781959) (lf 16577781959)) (lf 3309929)) (node (node (lf 26940786647049) (lf 1080950779504345118) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412634141899923931268) (lf 131955757547598) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080995317913796782) (lf 9002803816279254106120) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 864780749256523806))) (node (node (node (lf 1543626759) (lf 13423108174) (lf 1543626759) (lf 1543626759)) (node (lf 62126769446959) (lf 900825490133614636) (lf 62126769446959) (lf 62126769446959)) (node (lf 134705007206597) (lf 1062934733740933134) (lf 134705007206597) (lf 134705007206597)) (node (lf 14020088509751603462204) (lf 8560081973902582349860) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 3288457225) (lf 105557411561500) (lf 3288457225) (lf 3288457225)) (node (lf 135802505339063) (lf 1135024765519495214) (lf 135802505339063) (lf 135802505339063)) (node (lf 1990887) (lf 1130534359494672422) (lf 1990887) (lf 1990887)) (lf 3375413)) (node (node (lf 8191210140077751713934) (lf 138552827412508) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 116561118085184) (lf 4228309039) (lf 4228309039)) (node (lf 16040960235) (lf 138005219770486) (lf 16040960235) (lf 16040960235)) (lf 3375485)) (node (node (lf 8633859947400709554314) (lf 123156845396008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 698136016694919176) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175194345) (lf 828744804203675660) (lf 16175194345) (lf 16175194345)) (lf 112155286634531))) (node (node (node (lf 1122313) (lf 116561923375139) (lf 1122313) (lf 1122313)) (node (lf 131954281685166) (lf 1008918478260371500) (lf 131954281685166) (lf 131954281685166)) (node (lf 1108007568553853078) (lf 1062934734143586324) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 138554573062336) (lf 9002803832771928522790) (lf 138554573062336) (lf 138554573062336))) (node (node (lf 3557007381) (lf 1080958476085461020) (lf 3557007381) (lf 3557007381)) (node (lf 105565532897460) (lf 963882482523537460) (lf 105565532897460) (lf 105565532897460)) (node (lf 7315693605) (lf 1130533260654116912) (lf 7315693605) (lf 7315693605)) (lf 3522881)) (node (node (lf 88255274378863047984037892) (lf 954857689606094878) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702576) (lf 14228717646) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 132507057873101) (lf 1130538762373087342) (lf 132507057873101) (lf 132507057873101)) (lf 10939072540)) (node (node (lf 130303739125925) (lf 123157382332456) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 1044920334828765192) (lf 13758980235) (lf 13758980235)) (node (lf 8892402629997261095088) (lf 1107999866938638348) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 116559776604204)))) (node (node (node (node (lf 1597587) (lf 864790095440904244) (lf 1597587) (lf 1597587)) (node (lf 61026049810471) (lf 14227718184) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629901) (lf 101165472776204) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135041812513980596) (lf 936831195797438484) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3020136461) (lf 131955623329827) (lf 3020136461) (lf 3020136461)) (node (lf 134702322573461) (lf 963870387492798510) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956932425629850) (lf 1130512369127571492) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 129756332228716) (lf 3391773) (lf 3391773))) (node (node (lf 819742003734659206) (lf 109964048203804) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466523) (lf 123158725574710) (lf 1466523) (lf 1466523)) (node (lf 7449927751) (lf 891820488761327684) (lf 7449927751) (lf 7449927751)) (lf 3391835)) (node (node (lf 127005338427527) (lf 8855301933377975222302) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613893) (lf 1080980472492589132) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 828752500516749320) (lf 1957999) (lf 1957999)) (lf 14362632220))) (node (node (node (lf 13221568645) (lf 918839882200670272) (lf 13221568645) (lf 13221568645)) (node (lf 7010555477762724118670) (lf 7527055302971760164908) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123159329734856) (lf 698139315632504846) (lf 123159329734856) (lf 123159329734856)) (node (lf 974965) (lf 114361558548502) (lf 974965) (lf 974965))) (node (node (lf 5301985295) (lf 1135039058432458864) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 918829986730311726) (lf 1499191) (lf 1499191)) (node (lf 15101321375) (lf 138001058676774) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 9076897092324469669996) (lf 3211559) (lf 3211559))) (node (node (lf 10478164980977407000588) (lf 123158993141788) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559221) (lf 918844288031883328) (lf 12953559221) (lf 12953559221)) (node (lf 7584161895) (lf 1130533262130511942) (lf 7584161895) (lf 7584161895)) (lf 3309933)) (node (node (lf 10920940892388331929608) (lf 1135023664934125598) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12027736546106338197510) (lf 1135039055815114830) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407344877742) (lf 1098979473275912200) (lf 131407344877742) (lf 131407344877742)) (lf 89620801503262))) (node (node (node (lf 4764917767) (lf 14228717763) (lf 4764917767) (lf 4764917767)) (node (lf 7583703085) (lf 963875884916801580) (lf 7583703085) (lf 7583703085)) (node (lf 1098999269653364884) (lf 1130538755930636302) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9335178535360133824700) (lf 1062950678135930916) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 149536802717708) (lf 14227406876) (lf 149536802717708) (lf 149536802717708)) (node (lf 135801968418983) (lf 900825490670485556) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925315) (lf 1130538757541249062) (lf 1925315) (lf 1925315)) (lf 3359031)) (node (node (lf 15033958558) (lf 774706000279437342) (lf 15033958558) (lf 15033958558)) (node (lf 516143) (lf 117661972824128) (lf 516143) (lf 516143)) (node (lf 15772246187) (lf 1130534363923857512) (lf 15772246187) (lf 15772246187)) (lf 3506557)) (node (node (lf 26941055082509) (lf 109962840096808) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455598217) (lf 1130493675550572552) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175194289) (lf 6494001588452941152268) (lf 16175194289) (lf 16175194289)) (lf 15033720872))) (node (node (node (lf 9195012228) (lf 1080976068271767619) (lf 9195012228) (lf 9195012228)) (node (lf 12282405043) (lf 123156845674540) (lf 12282405043) (lf 12282405043)) (node (lf 778315) (lf 792718756635082774) (lf 778315) (lf 778315)) (node (lf 3195139) (lf 1044949473900167206) (lf 3195139) (lf 3195139))) (node (node (lf 116558232961156) (lf 95662746484764) (lf 116558232961156) (lf 116558232961156)) (node (lf 516157) (lf 117659824406580) (lf 516157) (lf 516157)) (node (lf 15906709733) (lf 1130537658700693552) (lf 15906709733) (lf 15906709733)) (lf 3227973)) (node (node (lf 125906229502117) (lf 954858789117739038) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575609) (lf 138551887888462) (lf 12953575609) (lf 12953575609)) (node (lf 130307900154029) (lf 6493884492663606050824) (lf 130307900154029) (lf 130307900154029)) (lf 95662008287260)) (node (node (lf 103915728511117) (lf 918839882200645672) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551661581) (lf 1071941932593037320) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662515) (lf 9002677718788222386190) (lf 16443662515) (lf 16443662515)) (lf 123156846370860))))))
set_option maxRecDepth 524288 in
private def p26996 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40b631f8e6aa057022c06541f3808202340f980aca053396c813c2db034d409601583a6a04713fc29790218bc6152a80fc6590c3940368068e5aa03b1a7c355501b83a60ca280cc02b0919405e29785f10a9540560b28527032d404e2978456a0230854068500f8e123fe40ca500d88ae402e0968e36a0130e447f05007857e0bea802c38720070b7417d500183fe07cc1944fff825e38827fecf470e0d3fee72a838705f53fe639286c09fef123c2104f4582ca065c7a28195057e39b410a8ff58a623ca47f9c4dd0b6d3fc610d81949fdf165426e861c891b0e3c27c83a688ef0534091447588ea123423b4f6180ea3d827f6c44908e53fae2fd850d09cd3b8e1cb8ee29fd301047e14f4585823d127f3c38702b53f963218e5b055639aa7f1c029004a37727f0c52307810bbe0208017011a3ef419442ed85da0c541774fdf807202c27eec5010a9d3d160b28f449fb70024002811e9e8b146c02e819687930e641e442bd80de0f3215cc2bd061a0ae2093c0751e89048e0938011024518960b580430305188605e80bf12c1167607280fc899f189426786208b33167426685989fb310dc255842a8ebb128c0518f990ae207b43ae86cd8e921b327ebc60f16c53f560e282289fa7022c0564fd18bf6187a7e7c5fb0a1a187a7e6c36905cd3f267e48e9c9f971c3c3ad87169c2b02fc2d48e149dbb3b741144177814624fa017c163005e079c0bb4fc98c863a8a7e3c5fb1e5102c604580b08c77191c33a46378c6e135c31d4e959d263a542e18e909f2f0d947cb46e98ede0c2437c86e89f8b1da4370c7510dc10b9631a863305ca11c27e1c08b015d3f0609d80ae9f7f022c0644fbd853203f27cacf951d093eee0b781cd0041300e31f8c02877f0e441df4fb9872201841e04fb784fe0ca27dac04901fd1d360b6853509cd1b563a686d49f67150c0ca8fb19daa1cc27d7c63d1aad3eb60e5823e9f57139c3248601093d3ea6294854a8e9f0d441b946878d0e1d3a7d3c3310ca13e961c783a48e0b1d4c3824fa382c605da7d0c5290a9117f632485fd093d02de07280fe816702cc00380b69f3f12bc1d484229f3b04d41ac810f02913e6e09a835d0182052a7c4c3511f113e6619d85710ca93e5e0e5826b04890416251856b1db10406080800902091a060b5803d0a1e0aa40c44087810e0014042467f80061a0433f43cf80e60f3a34dc7510d350f3e1cc846d0a6e0f3a7cac6411d193e4e278817688af05b416c81a688ab115422b849e9f2305b429781a49f1f14042a54f8d850e0ca27c5c27f05d13e2619883769f0f3a743208ea49f0b03940924f83871a131c0af4f81872e05ac02580209eff112424f4f7d8396082262ccc5b18b2127a7bdc6b50e653de6288804b076d1c0639287009eef053408f8017018d3dd62f982768d6b1d5435a4f73829a033231cc5fb0c713dc614682f69dc30f5c35dc52d1ed91a160a68ee084631a1435d40978276025a116c231045a0ca27b7c09301910f2e1cc83ca9edb0e641e64f6b8a6614ec1204f6187323d827b4c4a715213d9e2cf82449ecb1a243574ee18192005c08f47199dc21c627b1c5570b693d8629d83cc9ebf03ac08f4f5d81ca047a7adc1cb04893d66257845c9eaf14dc7aac399079d3d4e1cc853b079d06a60b6853b03513d46255843708451c563b287148e7b1d3439e4f4f82b226c27a6c5fb0c393d2e7a58bd10b122a427a5c5850b222a3a7a4c4ab08453d1e3aa86fc9e8b14ec0d34f438e7a1d3437f46898d121c62365c75b0d953d0638087250d713cfe1a08f129e7b1b6c3a886a09e7704dc09d80c89d9b1324766873a9e73183c19b86529e6f155c2ca4f278c5a3c9a3a1c7430b953cd629885b49e67072c1204553899618d22a8c5510996154a793c5411e4d3cc626b84dd0b693cbe26584cd0b693cb6352875e9e5702642b18f129e5314c431a4f278b4a3c743b1c5cd0e871d8c3b287429e4b0d844c84f2381f60ed42324f219de215b43ae85cb0e8f1a243a34ef186723bc278fced10ead3c7625b85a50cc13c1e19a8f069e370bc478cc31d04913c5e0b7817106513c5625b83550b4a3c4678883749e27072c1074f119d92199a765c5a51d951af635e87530df53c3e1fb849e9e1b191c1a485910cbd3c2e2a085cc9e1301ac0644f07894e183c3294f059dce0dd2781c6890d2a037a37ac6ef0d3f1d6c34f46979dce0dca345c6f501be1a2c34b4f01868a082277fc331065a29ba36cc75b0db13bf61cd839d093d3bee204849e9df30a5c7754ef784ce0dda77ac6430b9d3bce079860908bd3bc6253856d0ca93bbe13f8eea9ddb0cc419789369dd7072c1a283289dd304cc25381409dcf1d643774ee5894e194a771c50d07713b563a986bc8b7b3b241bc45bb8b7613542de40cf817a3b52066c0cd001e033a37bc3730d1b1a3437b46d38d1a1b4a394c4b70ccd19f633e872909913b7676e86669dc31d243b54edf84523b763b586d18e921b42367c7650d9d3b6e224845e9db3172c32a87450eb31d6c3ac4ed78dda1aa63b286a89dab12e409a85a506c2199c0a58ed38eda1ac639386b09da31d943b14ecf868a082a766c7530e513b2e1aa84b70cce0ddc764c7630eca1bb2352c68b0d493b1e06f837b8d3e1d6c349437986f60bfc1bc4ec587ea1082761c34f06f13b062b08323093d) (q (ReplayFast.packedGroup 6 0x1cb426444818e46120238ec72109011b9e38e84808cf71c7c24043098dce0c22001c67b00051a0e3418002810b19642838fee80b7016c0424e6380ca3f8a15ec399057900be27b802e9cb712e47cd445780e2115a078c13901e1181e324860683af05bc0eb41a582da06920d1c16d03450fee1cd83fa831305ac0c4418582d606120c3c16b030d06860b681a087770e5c1dd45618c961582145c1710515114e1ce8452830705ac0c14157826e055a32fc6470cbd393e19e8ee4876f0e5c1db4e0780e2404a6d0c06d208d06a603a81a889f30e5c7bc43c189663c3203cc413076d017603c8e630782368402e806500b6381c27c807e8c731124237407980ba01e432086431cb639b4735846d0a6e0b7431c421380ce05b411981a4841b0834187821280bb368402e8067209938de1ea8f6c80bb38dc6d08e4f00ba0f0403490329f6700d41d34e6181fa005c0564e5583663eca710c5331ed90f061e08e631b4201e472d86410c8639b4735873905ba17ec7fd8e4e878338dc1e0812b1c410f061e08e5500f23f948328e5a8dd7019c03f43c19c6e398c03c90531c9e06cc7f08e6d078213a427684ef1cd6398422c85fb1fca188a1e0ce6300f206cc7f08e6d0a320e441e087090e4a1cdc37550539cb6368439c9052a0cf01fc01f83e48a4b14242924f4580ca01fa777c27704f239a61b48eee8eab00fc03f473980ce1d52375c0790a3206cc7d985431cd217042988f450e721b0e37586c2a0cb0e2417e506387ee109a820c2cd06510e9601880a307493fee03c8f291cd23fec0b28519072206cc10d9040a0ab018c040502580fe402e00380ca9ccf14c4319473980f2146439c8e669f67059410d85c71f653ec67d885429f0b0494004807e9ccf399c2a14da19b4201f437e41a782da069c0d282cd04591d560b6900a8dfb1bf47c290551b410e9e1c784ef074d1bf672d8da100f2398c1c8851900aa0f0438387550dfa190c735812f1c4201e43208e6d204e398427790249fff1bd41b84f859cb6368403c86410c8639b473585fb20c6393c28d8053025a38dc16e86391e5214dc7348e63201e381c0358f851ffd418e29c82db0c7141861c681609fe73fcc319505f871e0e9a82ec2a30201065e0b28196a0b70b6417d500f82ca0214110900ea03f135c80f505580f204b471b846d20a941662fd8634a0af010407e50558c8239b2817c16d205d3fc60b28ff0824f05b416d8126a0a739b403c863d1cd60aac828c38b05f940be16c8126a05b01bc7aa502989de14542e38542a04f17ec286902ea01714e48134e6780f217042e485c71cce3d8c7344f5380ea3d4a235c46b2051400e257845e9ccb05146eec36f02b532860f184f507fe148a372c14d024113e6003904888cb1d94372830880f301e423280691b4201cc8054477870e09e2232c079009e399473183911cb6119403380631c9e381c29384f907821c2439286c102ca0e1c17d82bf03320854110847704ed13e60338e4f00c6381c72a8219009e019471b852702ca0e44002800f07821c1c38487550e4a1bf43608199057e0b0417c8e6d0a563284730812b1c420aac735848d09f200c41d08ddd1ff30ff4057446580f2368472d84651ff239540978e21070e0bf480182ab205a39b2827c34505753fe603580d71c0d119671b812d1b41021628f842d077d01e673280791b420f3403c8da11cca398c1c88e5b010a01fc1f08023007239846ee904f2026393c03085271ff20f0472a87070eaa1bf423283a3074e39ac1fe83ff09d2399c2f3854b09aa19642c9504f80f23684826c07f007638840958e369ff3149c0308165000e002401c8ddd01aa381c0a680c7023e402410a82bf1ff21c221e6c3990a5a0f6c1e6504b82da049a232c023007e1234730446188c21214232504386820822819c12b20650ee61cb83b8a067388480ac03b00fd3fe67fc8198a01b14ac2a55005892a123c2374fe3807201fa651c039010132861f0903480f301e47324525872e0114802429985460a6419445238aaa15ca23bc5db1cd101e603e80790a46398c23b8e6d201a393c6508ddd1fc603640698e551c0e04b471b85250d7e1d5437e812f1cb638841c3903705fa398415590328a4b14940b28195202a065a650cca31942410c70380d71caa402c0978e5b1c420e1c02080e503e60bec17e8fbd05aa0a8c194500d8a46398c296900ca087410c8055049829a0322823c2331f21411626c84db0041148e82285231c9d405615f82151eed40261c883c09fc30e441608fe1202a3fe4384452388ee39b42918e5500aa40243848e5b0e4a0e1c36082fb057e4052291c1650a46015406b8e0720121c2439286c1202a065415f82c1042a3ddc71b50458a5e4032821c14d1f7d401620e83b688ef401423b441b8836103424f5005a00a396a814c467093d11de72a80d71c0e40a47318e5b025a38dc23682dd08ed40a68148e4f208a39540298e5b070e410c17d504581ae03647038ddd0a4e0e44029816520560854820d0410329410e2938391057e4054820c6c30dd61c2c1e0503f842a032a814c16d0a5640a281ec05520110b8e32c867285bf0b7c1718328a077179c2a5472b8eaa1cac264502189fe408281cc16d034d401609690051c6d40de29683d3206b140c2a75033891a39aa818c5f10aa140be22c82ab0c45) (ReplayFast.packedGroup 6 0x22c3858f939d5a3ae420980ae8e17022c1d28ebb09de3af428a80571b961c2c7fc8fa48e1701547c946c18e0a40221d2c0571b960e9474b8eb901b237e485b8ead005642c43918eaf21461b040218e6f09fa417c0218e6f000a022c37d8703207e08c43858e808d83015c6e583a51d2e3ae406c8df921621c8c7578ebd0a3e015485190b91d02086c0ca86c10e12402285dc4fd1f4a3e8c1fe81d9016142e602b8dcb216e3ab40158d6f1ada01b48498e6f09fa1c2c35c87011f4a0ff47e1470b89fa015c6e5802b02f23e8c14681d91caa38cc094870b1c9142de28183dd00f142d602590929dc701247714079808a01e2859c4050e221c727f8c5211fe142c61d28e9700ae372c06b8e18a15b010405650a58a0a40c615381889eeb14042a44da189fa3e92391c52d21490e968188eb9215a39bc02b8dcb0e4637e40128f7521463af41ee83d71d5a3abc27e851f01a638646d08e811ee61acc37d83a51f4542b602b8dcb0e4637e40128f7521463af428290ad1d5a42c4289852d0a5e3abc740875d1c323dcc37d812f091a38cc75f8eab008e0aac0c450b18a0a3ae42f9854a9ee73b54382819520ee08547b98e48a15f0f742a650ad9d720f742f98550a1570fd42b050a984fe0baa391c7231d713dd602b8dcb00a601447408da11c311c8e2f980571b9635bc6b68eab025e38cc1c380411eea09e40ad872306da4002853c06b1f7d42961eb82bca147015c03e8dca845b015c6e581291d560a9c71941a78a76069202fc05f03f6061c31284cb099a0a5c0d3822d001e068c0eb82d30651017e150805ea14317bc2a8509f8a1e062284cc3451e25401e282818683331ad4399854280b31c0c118817880af016474b8057200e42647378199004600fc01c8ead1bf2077c84d5099a10e015a803c0591d2e401c7379087807a3d12803c1b903563aec740870b9c0e3aaa101c1b9213506667a2805680bf080c0c1405780ae3abc034805f200d015e0cc80871c92386402b80591d2e421c75d851920121c2c36190991d0206cc7f250999c92386402b90871d76146480487071e8e019c75c83df1d5a3ecc80a8e328333017c8408df880bf392484c8e1900be066284ec03d010106660318198a13713f47d18f4120bd017e84c8e1900c6392475c83d921360f8c7578ead1d76017c01885191f260e9a84cc05901aa3a5a849c52f0a0a420e81c81a5031239a40c34e6b8a2206220ccc081007604ac71940599d720164740806721363ab40cc8e33213237e401690831c3239ac75e90931d5e016c3838f47074e417c75d84e90a5e0f8c2f9854ca13700fc1ef8082a1330164740909780ce3f8a84ac511030d424e75c83d9010d016602c8ebb210e021a848c1fb030d0f3603483cc80b306647198059035e39bc01e8f450256392202cceab210638640cc8e3300b239bc340908d8c863afa02cc51b00b200cc278908d0e423aac0ec908f0e623b540ca8215070e09ca847c5430b8211da846c51b0d661ad476a8733032a150c10a85c104ee422e1c48eaaa10b00f40c146bb80d21aea803cfe31bf1066601d81991e8a39220ccc03b03323abc034808107b23ae20ccc03b0dd63a042938eab20ee1c2c36183872106386402b90070332085411082770bbe3af2841c06300fe42147408087210600f473781af1d76421e1f18eb8a10b018c1199024a107018c8438e33210a3aec6d08e8121123ab401a872f000e00f473784fd010e018c1ed905f21063aba844c03f07c2020a842c0631d5642143aa8eaca10b421c71990811bf200b484284ef1f661cbc7918703007a17041188e6f1f460e240ec8278a10f018c80a50858a26146c1098e80a10740fc37d508180721cba83fc4c7088941f601e807e8857146c0da8194884b1094243842aa07f149c0308ed5207e065283dc5890bed398611e8e60a0f30dac175507780be402283ac27f056541ce1f2803f0dd541c629c81a4a0df074c273506d88b20eea835c08d03ad41a67978fa8a0cb14a4829c4ff0ba2152a826c4ff0a953bbe17d8eef05f9411e1c68276a0770e3413c50338a120eea809c5331ea9403e155845a9ffb12a422e4ffb871605827f9c4ab08413fbe07c80f09fd7269c0878b1c9fcb08640ca4fe186160bc27dec06701053e6e72e8e4d0366394a7c9cffd20113de622e8495084539ae0338e6a9dc711647714f7787ee025a78dc3691e353cc634186c09e473b9427780350e663d1c82f4f0d80b2086428d81949dcb13bc2a14ec18a120eda736c5d70aa1399e7988e669cd708d4730c53503490bbe09d82ee85cb14e41724e5580823982650c51b1ca90e961c783a48ecb14c47f9475d8a3e403a3adc33b0eb91d4e0358f768d0b01ac34247518c963b0203cc39700f11d2603680828e5f018c03f472d8b8a3282393c4ff20751c961cb8fea8e47039c7de472182c63e4a37cc4af1e4505060998140828f04d40a3414b826a052a0bdc16302f505e60b18178828704cc0a1413d826604f209fc133027d0e861c783a087470e3c1d14149826a05220ccc165033106560b281948dc71be437146a78df21a9a389c7270e251a0e39286828e131c9438447118e921c42363c7490d8d1a563a486948db71d4436d467b8eb619ea184c75b06111c3e3ad870e8dcf1d9437346df8eca1b7a001c7530005132639784c88e3f))) (q (q (ReplayFast.packedGroup 6 0x44862ee85b8a0233cec11f4c2586220c8c1078737027204ec6188cd1184a00840b58ca903be3f960d587d0984b0c44191820f0e6e3344618813b026e0e5c1cc8d2b1a7a00c429380611fca32a40ef84fd03563e8c61286b29fcb13440c34c259daa3f940ca901118ad1cde24e8139091604ec0b68021072e13442148737186230940c38ca8984b077c8914737891612741cb8429073244840f084f70fe244946118c25006e1cdc61685c90a3244a60dc880b83321c8239bc48b093a0e5c21481e10fe2449461483110bb2201c2b5880b0e6e197a892c4d1072e0ffc69191251ff2349a893c0d917d944960f085c90bba201a890c4d12242078c891c7f1223f02843bd511986220c8c1078c31183604e409d8c35223e05b488c802103721344890c1871825447e61a8c3109d60c44191820f183604e418c813b182e090410d87e703c2304c0b58021073230943f4c06119411f9e09c813b0fd21f9c01051198a2a13ac2e08139027605b401085430e621c1488c511d83c2304a88dc13b02723e0461180471e46303288cc399184a016c79d8c0a8e1314ec03a8708a22f0aa40c25115814a050a889c5770b02139a888c5090a0e116a887cf050ca94436325855d093d442e0b7816d047d442608981190041441e224845ca20b07441225103872e0e6c21051018c26185c27350ff84b601f407150fb838a02fc87d50fd87de0f9c2968f54a1f709341af85af1db943e62a2848f87860f920f7c495091e11ca0f5c1ef060207aa87bc339013e050a123c55907f5090e1238317048543d63168b14a1e716bc11450f19d921992757c465058a070c75750ef8c1e2e1a876ce8b1d56394a875c45101e143a603681a0a1cf0d8425d8666a1cb3a1c32c8e8aa1c7142c0c346d384521b4c21950bb81e642ea870c4a30ca9076e0ed8290a1bf0b640388f5c9ecf02e47b350dd8b4e198a86dc1850a1e142c32f4f9989463e62202c3f308091d0e2d284b70e8543662b1865ea1af160c2bc84e6a1870d54332470f896e430a23fc7430b9611fc3878744a1ab12e41b090c2a1a70e7c22d50d18a5e1522867c5a70ccd43362478426a197150474246978d2e194a864c4bb1d75431e1b98ee70ca9431624a84268e271c4c2004e75835a39d2861c5a50ccd43063ac8652a17f082428581888b9f150413285cea17b11242384fc59f8a0b1285dc609056d42e60c682c4a16f0fcc21950b181e60ae2852c06d0041428e2d38742a11f183c57647438e86199a387c70f080942361af836112f9422e1b0866521073b4c0a5507f8b5e199a824ced10cc9411e07b8140a07f199c38c84329f270c741054f83896e3aea7b9c0f308b93dc6223867a9d7f0d941224ebb86b618b43324eb99d5a100a757c18b0481068e29781a28da71b4c38d4e819d0204c2756c7110d451c4e389875e9d57143c0c24e9787f6127a740c69f0d31017e023805e9cdf011c0c14e338a0a061270cc6950d5d37e62828dcb807a061a11bc5011ff108b6293819480bf03a407e405780be38647558f7100ae372c1168e6f00523984740805321463ae439183d11d763ab40978e331d5e085411b842b1d2e1afc06c8f470d6a37e402090ba9d5f017c70c8e611d023aac75c87231d76146c7c1806f00ae372c065808b1bf203648238e969d573abc75c8ebf1d7640fc02f8e191cc23a0429380571b9608b4737802921463dcc35987310e42150c0ec825f1d56423c74b4ebf80be3e4c02b8dcb045a39bc01485290bb20f747568f730df612347c78ebe9ee7017c70c8e611d02149c02b8dcb00a6428c7b9503f845a39bc2788ebb00be13a47fcc5290bae152a7c9cf931d7639b402f4f9380be38647308e810a4e3ae483f8f83845a39bc27880571b9600a402f8e191cc23a0402990a30b8217842a18e970e661cc435a8ed51f4609342154f7180de388277dc5d90a9908b675580571b964144153822c8e3b1a2438e4e6180da398270cceb9098e015c6e58e1901ae3a5c84581609d7b009c82f4e498086061a0bccf7102f10ab628882ac9adf011c85247378a023ea22ffc5ff05151c26288804b210510560d28e6920710e96023850f056206221c0c51100960eea02fc3811c92015c6e5805f1bf2034c06c8eb91c323a5c0a68f82855b012c1dc41f38d821cc202fc05f1d5e015c6e581f31d2e035c70c808b00de41240968e4883e73ae41d28ebb03e639bc278870900be3abc85180571b960e0472482ad08ee3ab4116805980821674146805920bd0e0602b812d1b950bbe1c38160855b134c1cc80571b9635bc039812f1c663aac02080e5070e03f4010815b0546053c17741f380ae372c0f9822d825e38ca0f9c05f1d5e07cc70c8043073205ac037808b004203a46b78d6d1d723efc04580af02aa105477d41f3845a07cc74b422d80ae035c6e541f39ade35b40fd81f31caa0ab414d822d065239241c0814f02b51c2e110842a8e13017c75780571b9600a40158e6f1d5a144475c847787a201e202fc05f008238cc02b812f1b95017e02b8dcb00aa3af41d28ebb0a2a428c3858e190eba016c74087070e121ad439b8f9301ae3a5c02f8e6f09e21c842a181d90b8211dc755405f9ade35b402f8eaa9f273ae41d28ebb00ae372c014802b004e39bc7568e330a22104c1dd845921191c2e04580571b961c2c0158f928e17) (ReplayFast.packedGroup 6 0xe4404480bd01760efc48187070212027433f43b780c601ac1db40c1818204dc27b4a3f8716056a476c0a113a11e4e19183190f25030661480c101aa3cec62848078ba23e823fac52f0a951f9e79d8c588f6b04a464247b3841216623c9c2410f251dee09b815c8e4700a40128c128dcb14a42da46b99e76310a35bc5d30a623d8a2a6c2dd023d14862ab874c8183030467144f7898e0572060c0c119e204e409b84f7023e0b743208d0089ef31fc290854d09ee176609c848b093203fc80780fc8a9b31fc0608cf10c8234040958c63204e190c67e452198fe0edc01d84f78256318a1dbcc7f025a2f92101c1bb19c640c464840c199da0304063802f09fe17942a540c7827204ec82240c1876e00bc27f849d06460c4424580c10ba2155c29480c717ca00f4104859708460f8c2a640c7983633b4097820318c5030667680c117ca306c06382038272124c24c813701a63124096872319c631fc3728f5d05ba11ba063c20301830edc01784ff18360c8c188848b093200f401d820908ba33b42f283e321a233e41918319197209043c98c490442290404f8900805f0304063802f19ce0ede01f8be500920132017c0c7183633d4060802f03ce324401e804704072f94026c12f18c500be245849d073e10a40638c1b19ea0ffc06083110646083c017804719c6013463182a90ef6292a026c39f091612642318a72805f122c24e839f0852031c60d8cf507fe13d4060802306220c8c1078c9104062f940268ce307fe04dc27a8fa50e0608c401781ad1972437c0968c7e8407324447680230076318c07b817b0d6e1ae2063c0c71862035479d8c568333034c62b40c781820c44191820f093a122c24c80c70fce080c290803f007610a422e84f70bb20edc69183e307b2349c0cc8d1e8bb3078c2ec44f78932122c01f803b08ba1274214820303c613dc2ecc3ff14e513de01f81e3076e13dc3d98a6689ef388468f81991a4e1764220419989ee17240dc8519033200ba290c0c1018e1f9c1888323041e080c79d80d517ad080e011849d09162f4c01f803d007610a46118c251826080c61685210f6a1ecc245849908ba29ca3dac52907c61ed2290cc0d18260c44245831f093230e415d84630a411f9e06c8f3b01ae302a39fcc4d0e7e33123dac5d91ee91dee07b88ec8ef304ec09b873f847a034239bc73f0d6f1c047d24521851e29321dbc3b7009600fc5ee43b797da00f464c40c786460c640638f3b048908766418d0505b23f6a063c3b7043a04ec09b80d50a42031c5eb452181b20ede10e83110646083c06083b70ef230946098bd3036e0c44191820f027604dc85789ca843b0c44191820f01820edc3bc8c250a42304c10e81b9035630b47c88c16843b13dc2e28023026e3e8c35b86d50f26302c10e8ddd04d11486245849d018200fc21483110646083c1db8779184a04ec09b85210e6e00bc35b873d0e5a03540638c4a8e6f00fc09d813719320ffc51f821d018e310a290c03f0a421cdc64c4521807e06e40d5852107fe349c7c88cc08ef3309424e848b186a32b43bd8bff007e10a469783ff13a206e40d587788ef7036461a43b781820c44191820f093a04e4245813b1f0200f421483b71a5e30d45ff83ff03c627440d881bd0ef333547c88d5c876f122c24e813b02723e0421480c1008e00f41888323041e17143bc8c2317a6303427a83b7182e0694289852f185a06f488d43b783620eda3bcc1e3224e1cde1ff8521947e16bc53843b78436148402981950d7e3d1c75e40c186220c8c107873701820c44191820f02720c6409d83b70ef230943fa87b5048205b401083970ef61ecc88f8c350b8a201c88c85ef18591dee612877b014230c23dacc25027604dc3f387b51aca08740638c568f6b1f9c09d813701a204e409d87f102da00841cb87b4a15f08740688c0a984b309488e8c308ef30edc06083110646083c24e81390632122c09d8429072e00840b682410f261fc43f38c250ef230c2612c1df03c632a23f8c7f1043a086466a47f1893a124c2458499188a086c62c4793827604dc06843b781820c44191820f093a04e418c848b027604dc67a8c1b19f232441db81e708520e5c010816d048232e43f3822101a23122060c3110646083c24e8139091604ec0608cf518361e4c64881e7076e109c2148397004205b465c84db09a61f440d78cf10bb242ba1dbcc9103ce04e409d87f507fe33b46738397004205b42698cb9076e0f7c5f281ad0fa11e4e60d8cf506220c8c107849d0272122c09d816b1f0200842148ce707fe1fc404f87928ef3305c6058c13043207843f34737827204ec3bc40c1984a0c44191820f0e6e04e409d80c103c2078c609816b004230a479d84df09b20c8c18c823f22411de60c3816b09a20082060c3110646083c39b8c250ef2122c24e84291e760302885c35306e91fd609c813b0fde1fc401047b398520ffc69140c1864604e418c813b026e08fc3f387b500421fcc3d980c10fdd1ed609b87f50fe21ed4060c0c118960ffc605477986220c8c1078737093a04e4245813b072e3e0401087792216448c21387ef014230a2892d125035606dc5f05125991a06c45ee512387ba1f4489181b903663232891cca503563332885c13b02720e5c01084d3093a122c1db8427027604e41cb802109c2136c18c8f3b2216)) (q (ReplayFast.packedGroup 6 0x7ce7e0804e80a3013c0f986c100a2008c0158bf7005d014603b8199005e04ec02880af0a9a02b439f81d9040e1c0c11886fc8e7f0ff439f46b9840e02b2028c02f000a1ae405983fd00a23d1c39fc4f917c91ae602180050332076402886b50e42035c35c405180a21c1c06b873f0a32402239fcf3b1899014609d813700aa014c028873e8d8333a402a802f02762f8401786c1101508c6118872083e7013c01781f319d2015440580230d81202e2a68cec8d8314640cc802f0086324467684170166076439086c10d6507ce017849d0926122c24c80d717f607cc62c8d510fe215320f9c519033200bc2e381f317ca3f040598023008a010c0ec8c9909e2202a0f9c51900aa06640f9902897f706640178d411a6e105c2a68c2d0166008c0218d1f03b232748148f7b0e412fde7e08be5882e10746914be1804600ac0148ce71922107410380b48fe3001479d42c18a620b023dac3fd09f313bc7d242c18aae174c2db42758aae14cc2ea85b88407104427c4199805e09d4160819917c2142c1db80c1000a179c0c482a70fe201c410181bd0f6a31ca101c2c103321fc45f083b7018201c41014be197c233c40dd8c9097c306f40db8ca483330b040cc804f17ca2fdc1db81b917b9080e1608c7f19e206ec648850b076e030400282030252318a2f3cd0d037a338a160c2c1009e0ede02183b6858306648119125197232440d68be484eb00bc0cc8bfb0bce1c9c13a8c0f05822f4e32c85d9871219ca160cbd305821c9c13a85d9035a336431f8cdc8bb332d431f8cb084eb2f4c2ec859f0e4e07f404080050bce0c8c18c8f3b04e92f4e2f384ff201917668328727058213fc5e98d7503fa345488b863f1ae10b062f384ff0fea06642ec8bdb17c2179c27f849306320c7c24c900d08e60bc460382c1166a41945ff85a5165117660cc8c030bb2303c60dc047010117662f384ff0272124c24c8137201a306c2ec8005024211bc296854a9807179c6018c1b833215441ee8bf2982f012c0404c038bce122c24c845d180613fc80f854a980706642f384ff201a300c6034bfb805e02940cc8c1717f62fa260bc1990102011c5f4812f18c92ae655c8be8981f303c5f44bd399aa06b4656444197a611045fb4c0f997a06b464a4bfb9a1a06ec64a4bd397a633340d68ca497a706d40dd8c8c957334340da8cbc88832f840d78bdc876f142c10381868333066403281371cc6303c0604199876e2f4c01d819917a6305c2208087027200ec07f83b7091612641f183e108b62ae45fd805c982f04dc607c38d02b52fee67181ab19791c9e297872697a70edc640812b18c9066668683b70332110467181b319791106033844083330edc0cc8c95035e1bac65e454d882e3f02220cfe30181066601e8080814b04dc7f3408183fa438a017c0811a9a00bc5fd83d91a7a0f8c6ac8519027204dc05286fb0e0a41dc3208c891ada01942a68d10814b02946958199195213f410cc03720bd016601d80fe805f2f4c0178c5700d63cea017c08100ee00bc05283eb0432034c02c8c308433066465481ad19a2381c6884059814a34ac0cc8ca909fa00dc02c8c34805f02946958199195213f401b80811a9a04dc1eb8d59037604bc63b812d191234440ad807300b20e1c0174199843200f45fd80050086066210cc2191ab211046b78d108883020410c8d591a9a0f8c61c4219888208645fd86811a212ae609c82b101f908660b581390276086469e8399004201cc5e94219810201dc29e80a5077a0faa052c0a518ee01246a6808107ba356410c84418c8635a210cc0a518ee04e422c80fe814b353404083df025e2fea040c081014a019c5fd8c0f19ea01b460b40a5981e02040528cf517f604b4644806b182d02966688c0f19ea0204191849306321264031806900ca315c11f847104322ae2040c44118623cec62b808101a62fea040c0811836122c24e8441085230c41918311093200ec01e845d042224bc5b880a514d5020679d8c57088230c4069808117f5306e60d8bfb010200fc5fd8c1b833211062208d591a9a30b469584ef0276306c62183fd188202b40ec81fb195200dc6d0870304623e8c0dd8c24988704ec0578c418072010461ccbfb186b04bc63b4c2d808a104c7e04c1b99ea306c612cca317f5308e1918311027602bc0598043041506666188f3b033111066a684411dc234f479d8c57085a39b46b24c1b9e76305e06b8c56888335342208bfb00fa283213ac24904e9110624e848b194600bc2f9908908521102609c139027605b403a8020981f04dc7f38d109817082c5ebc49d091604ec05980ad008a10825e9c12d19112a7e25d814a94cf13ac0da854281a301b40684a4d80c63cea525c4a7067a195251fced706e9069e03a81a6930304dc0ad47f18fe232e40de8ccc8fe306c40da8cf08cff1a9c3b08654877f12ec8648ed31f39013e02783bf0cfe035406b8bd28cff0efc060867f17a6302c035812d181d19fe1df804f026e036427b8bf2877f013c060806500c60efc60780d518810efe02780c100c60194249849900d211c409b815d02b60c641918067047e0c7c1db82e70cde16ec3f88981021e2a7a1dbc137147d013e060804f0646124c18c8499026e306c1db8c4901a62f94032806700d231fc65c823f19d211c40b28527077e260405f89b4877f) (ReplayFast.packedGroup 6 0xcbc2dc4da19472063456d4d89896e41fa6c3cf83159136164fd8f83144535d61a98c549ae30f1423a4d6d9da60522697c69f04ba34ba6b4c173057135960b88cc49abb439c7b38a9e9ab30ffc74c4d4d8caa3cb435c4d498eb21a7c25386b90caa02642b190989a83120c8664d3d8b123fa269bc64b039e0ca2642c4bb190934be37783769a570d1419482b302fa3eea693cf030d5d0c1e5228c251209087e183821f0589052e1ae814a9a4704e41408eea9a3f129c19e8d05028133460628cd09a2b17c41214d119c1643a47384d0d9cc6055a682cf2d1c9d340636686a299fb10e483d4cf982fa3f0a67ac3a9220d33c610885eb041133b630e82b699d33d0c2b94c57895e315a673c3a90849338e76b814a988b128c2b88c4499bb0d1418e829b041133660c68e7099ab0c741878323195133460618020999b0a0c30348b7856a0adc0238186916722cc45b84e69993128c253893e998b0a040104cc1868a3bac78b828309cd32f625783a9186a116a33fc33b094e19fc6124cb98c120aea65ac26104ba275a658c241192209125ebc48b093a2f5c2134cad808a0fba654cf1720de0ca2652c043200d32760218fd299332cac05f8aa0992b062c0df4c9180da40e2646c6f506f11d6e12e875a99130a0c1944c858176052a641cc1b057531461a28c5099033bf47dd46218c42288a63fced706e131de02283ba98e7005c0924c6f84c209544f446018c02139a634c417088531961f783e500d23d52631c067034131660e58345004a3be41044225860e089262bc3a90841315605e84b90295314610582970651313612a8f88989702fc0704c4581461012225c44b08b5310e0e790aa98830d4c0a5475b86623e643ad8761060a1bda61fc36b065130e60219090986b12542104c318ad64382616c26106f1309625390f6983f3bc42538f2d21ed306e18e82109827083410881cb04ed07ae0b981ea981f09fc83c4c0d868a09b40bf8c078396082a601c5b10b66139a5e9c5eb17a5299e28d8a6697ff0d7c8674bfb896e43ea5fbc4bb21152fce19a90468e17014c3854035806a417a3f3c3390fcd1de625d87788d730cf435c447780d211da5f6c0371b4108b6030822c97cb143c88b4be1806a12320c4c505031115360d98f0c853f0a7c2a643d78a1a0f5a5eec3991825202e0259094900f0d843548ed109761de40a48627020e11ca3f3c4a522291e4e25283750dea44523bcc3610cc91d7619e84a70d3e1d640a090bb1c9d1cfe196825d06e116e625285b88e4704b47234703825a38f237ec14b1c320382360c35b1e491af612082450116429235cc4a70285174648f80a1167d16e605081428833102c20c849e8597141c29042c985960c0c164454d81ce17fa215c053085511de1ec8ca287af012483643199b0e06ac6c2421d9c0a38240d68d8883e704e409d821c832b155c0c2c5330b6900be017802503fa142c188831f18360adc0c240519f620652012c02503e62fcc01281f3005e013c2a6804500a109d601b909a846313bc65041f383e600bc02783d71f820c6420e805d027602b40ec8fc107fa0664691805589fa01520f9c0050072030202ac03708ed01465f6802f082e06642a680b30046010c0ec909b17b9013601b84fd1f45009e2c480ae804b09d40128be1009d00960128d37009e009c118873f03e5009e0f9806f0e7d00960268055004a009c0288723181a35bc60f4051805e09d402a8029005616e40288c988b7300bc13a831982761ae202ac275005e013c2a68055009e07cc18c873f026e15260368fbe86330c8c18c81370482033439f4055809e07cc017804d09fe06642ab85d10a92164c2ca8417040e1b0401784170a5217442ab85b9042a015411e873e80ab00bc20b83fd00aa06646648be5045a1af46d046c180ee1bf22a4c02f009e09d409d80af0b2202b20f9c1f319d911de7d28f411f450f5e2a6804e83e700bc0f98417009d07ce0f9827587ae11dc674804d005e09d46764477800a0f5c017804d033201548119065197233e43c9875d18910f5e002804d06460c641eb852f08ee152412281a48a93001411880c088ef01341eb852f20a600ba1ebc3d7005e013483280050f26035c62243d7800a0134017818b07ae11dc3c980050182010438144778bca15221ebc005018201141eb802f009a13fc03b847707ce201a2a4c5291ec511de0c580050f261cfa1ebc005018201340178275008204bc63742758a5a13fc2f283d70a9108760b5804300410136026804f19e204dc10e800501ae3efc62a421d805e15346a44051883a3f02026c051009e0134360847704ea0e6410e4477809e0144026839908ee087660980450082087223bc04f00a20134360802f027204ec3bc8f8108ee01746a88ced199213c440547799e76339c06b8c4a88ef142423b46c1805e2f940028fc0809b0144027802f009a0014037854d0fcd01363bc8051009a09d636082751e761cfa13ac02f06460c6413a46c1805e0c8c18c8ced04eb404413a404d8ef213bc02786c119da2f84020804c97c3153401746c19e76035c62286c11017014c650477980a2013c3bc807506460c6479d8245034d1de61cc8c13008201d43bc8703825e1c0a3f3cced0e7f035c628470398c6035c61f46c1893a124c24584990fcd087609b8c6902520872118c1371f7d)))) (q (q (ReplayFast.packedGroup 6 0xd7c51b901d12da04dc2d389970fc2034432383451ada09fc69b89830eca20647444765868a04dc13f832905d241840a681110236045c69587651f7636d4707804101a6379a4c1c27f1306271c8304d6d93d228dc2d389fb0c5a3a347fa8e888ea70e343a94d11a02a00ec00880fe8ea703440ae83670cd635b43a9898320fd206629a85b68ea735b43a9881904fe0ba4830814d0236382c3b28e7104423a2240cc81920891d4e6b6906f2116063466c8d1118c61d4a845cd6d20de2ce42d390798b763a22837caa10c5a01f47468daf0c6e41bc8459027898204640ab41a58a5e069271cc9590b4e24126e0c0a1027d35b6128826515b134f619e85b897d306f40d88e7a938b0cf477440d18cea0e0c068867490630d8425d8d6d21cd1f261f1808681a30e2c068815c8c9f179c5f445b19b8227120d0ce3f1b7604a471440d1834204dc1a2826b0b6205b44c18671181a034413f819d1cd234dc32484e70fc201f45f540d1834209ac2d88671130604dc0e580d10c9e20c4122464fa0f2412c4c1816d00da324426c8539029a030c0e5834500fa2fac6918cd102fa082c1048d3d0ac6162404c8e391992182423a864f0ebe1a9435c89528b630e2c0d0826b204e16c23e3c005001e0d140bf820b0412163c05745b1839608fc79990110ce21f1c3e4896d0bae16c45268ab8a0230d84808508b80c641ba813c38b204d41e66c288e30ece352619e8d48a04f06840e5826b047e0534813906184fe0b9a813c1a104d6072c11f80c520de04dc4188f329b830994865483183960d1433885d3041605ac2d884e310621f84794862d00fa3702720c96d077e27ea0d0c675071606825b5c09916d5353619e84a71a9934f61058d3d041136e668286b88caf1d8432b4d8b83ee0ca2013c0270411085e05f8946834306840ae41a58a960d1481341a1842e069c1a2906101a2068413f89831c8220644f4890500fa1d743b38beb1b7241e417586270a72069403681571b1612d4564842d0cc141e613f8137020e01c40888c4901e634aa720d061042e068413f8e4105d614e40d2801500da055c2608a3104a2411603e90449c83418410b8345034209fc09b80710222046c0d284d709b2132c518825119ca34ac1948fbb02fa03ec64cc61d0569265e12c8251146d260e033906e8343062c63181a121d201c40ab84c115a641e46888753817e41fc511462180ca047a10bc21704fe0b9c310815d02362b4a310c21720c2057413f82e7026e053408d89c71462094413f83451b5e33947388e0b035a034c1948e5303ea378210bd06101a2188410b8753211627a4550898304ca2b643168bf701ae36ec6d485ef036636f23a9cc992122085c4cb8cd912da043c70587531c75326683f89e8842f085c4f4807d1b5236bc0d982651b7a2b642f78dba842f0d1464c825113f6238c1ab862d042e36a406c86b90d3a3b446c24217867a04cc10b821b0cc61d9c3ae827b061132667208c988e971a943a54e41829a3902848c9fb20ff01f46d74e419b5e04b471d4e39868a0ae415b817d19891886830907f010e41bc03280630c4227a45508983021e38ec71c81b31c7e0f8c7204621a12209444fd862112da043c7005091932e382a845c25113f618844b690898c5a2fda4cbc621017633644cb507fa0de0194031815709822b4c83c8c999c16326405f8cd9144541e61288a30a0df0d1480a8fe300fe05f4159831d0411411e39e8572a04f05fc28082b4a04b14ac31a502387c615427bdc453093d3a0635c837b01b50d761ae901c9b4316bc5dd4c49867a3a0477449c7868a01944e3807e96d71a9435c49c782fa3dea357c0632049088e0c68da881a3403c5b5838b1b4228e445e88b9201e2dac1a2902304fe0d8c813904701a2066c0ce82230c92192c2738c0d0ce1088e7348d230276009402780210ac602ac61140d186c6271c56d80bb04a203441ae818b190a1abc36882230386339419440d1827603446245047a01e2dac8118363204e09fc6d089c705d241bc8238adaa0df189c0e5823f01722fda823d02304fe403c5b5836305d2189c6d089c701762fda808c1cb047e3ccc05c859f20222a7a811cda120453e160328f849b43403c5b58367026e22f445c83451b4209fc69b9027208e072c73486490ce230342d884e7033a0902823ca3916d60d9c03e88bd15b60944822c27f1b5e339482282e705d6019c838504584fe04dc08b81112089409e80790469b43403c5b583671472411c03e90271b4141b6122823f0a6a414e0339038a04f2cec1ad81cb026e22f445c86710c5a2ef425b86650ed21b842d88cb1048214e40c58d1d058a09ec77545b1981a16c42d990271805368651c8adb04a236846d75047871a2daa822d0151a55408e4e390231675409e3248cc0a04718b45fb80bd1779407e00780aea03b169c64290119da6439a807c36f0ce936866d08c631ce1402603e8a229fff3f6c7a24fc186da3baa606c58318193ec608d82ea9f4712ec7ce4fa1869e0dd265cc0f319713dee01d82b29b43368459d4f758662194a7b3c5b921ee29da7a1c4b714fd3d0647a8f2597f6251a786c19d1f9900be24590d9005d3c0e31690dc843f087c3314ef9896e2b22770c4b70cc93af67ff85b89d3340742dc4e21a03a31522d0c1c90b4208a270cc6590571382618b82109c0b) (q (ReplayFast.packedGroup 6 0x8ee0688a55152223d419e8f690ffe200c0488365067e29b4316897b026e08ec7468609150a18dc0e484491dce1a740a08f6701e612bc15c82b708c60c74140804b050525ee068897a94db05845368de504b622de19f809106ca09fc0ae88b7056e0ad4023816b0fc228ac07c8cd11e0628c245bc609116d37960488365067e36160ae80d104fe1ffc4018091150a08ec30482b7056a011c07c8cd11bc908ee47a8f6915223a2411d8de694db3614338428399a2091211dc33d150a12bc727875f0d4a2a24536814108920ea47b941c98c6e3ca426084e30506322415b82b503a2011c272823b03913616774825b1472096c4718d851c1e3092774c33f01a22a4452a88f506b618b4774859f0bba198c3b3875d05063ca47524ee981a20cfc048836515222954316835b11ea0cf47b48ee91dce1a740a080f3056e09ec18e8a7f048212dc0c58fc51d753b9e7738a549dd31824774825b116d3ba60688a9114aa23d472787571dcf3b447a18eba9ceb3b9c7254c898c9232224bdc97b14fe02f473a4ee78082010c15c4edf9d9a34143168b3a9d9b18b448d4e89952236e447a48b7916e28e273ad08914a9395e72b89d704be28da72bc25b04ca2a3a724ce490489392e7e980ad001e07448828e49847e14d481c4e0d895e3dfa6f3c17711ea028453b4d6d80fa238a695cfe30072003c0564d0180fa275a4fdc07d13f530fe6d88e0d01a6378a561cd2b0de505de04f8176948b182c33e40919ff6024245bcd0511c5154e2fd85530c391ff6228849e88ff0cb41bb421f842e392415942178566143c15b41e986be02fc2d784b707e61b4a0ebc27f187d07268848156838b0ad428588b683271ab434d813081231ff40b0813303260d1c10b80d11a0229146f380910672027c0e281e90392087a048c19301a234045228de7068e191c10b8a8f06ba25ec561865f0ac611fc53b857b071a0d9c09b85a71ada295413f832903ae02446f2cf03151135b63168e8d05823a2223fc4a508fd2b0e25980b314ee02841c68de088ff028423f4a45832603445228d0115b2085c1a3809f071a291412f8ac31ada37946f084171d053796522825f016637826c3ced10ef135b632f84b3016635a61c68de49587158c2b7865f09662b0a680c66b0327064c3fec0d111ea3c9448246cd86de0582364c35506ed064e0b081930ce10c1e035811e83270c1c19f8133042e03440c98a911b4e0ce412681c5043e09ec0f48e75152207141ab846483d30ce434e86c9027a35a40f4421f86720ad415b817301e634020c9c307067e04cc10b833d0326027c12681c5184a1a7435186cd03d205cc15a81c984f60d7c2324193860e0cfc10b819304fe0adc19e80f31dd21a7476880d106be392a0c9c0d10b820c1c19f821714aa0d5c06887fd1002129c19e81330c5a35b47748d3d01e60adc13d821f0eae393c32a860d0c16392c3b3876906121b840e482c50ae6064c766421f86ae3b4436f821f08c935b61ab8e570d393406680813c9ad303cc6b44307867e085c0688adb148a0c1c19d809f0d3a1a8c76886cd02ba0d9c6c38aa104fe0ad40b98d6d03d20c1477c8ede9adb03446b64edf8cca2b4c3138fb09c8301147e94e398982055a6d9c07d0261085e10b816097ff30945e34bc59dce393a567c35f017e43ca10bcdb301a239041b38acf11ea241412681c506be085c3358e3912b208a4368876b0ea6198c48d89530c4e09fc7d84217842e2412567cdb30c3203445678ff5150a09340e2866b203a43dc5e2847b0b4e0d7c76f8bfea03b027c1268ec69feb02fc5d84acf959e36ca7a0c4af084139d613f8b3a9b6736cc73a8f409d533aa448d4f4181a23d02781c4c10236055a73acdb31cea18246828bfb17793aa63168e8d1d0314dc31a4e7581a22a441af80d10c12393c3ab8e579da2392e6c48a7e9c832b3c30c866b13760d745e24acf8c322b3a707c6a50ed9379e12c824d151d34166828c249a0334040f44db38c1203446d946578d4e195a6dac09f1d0136ce56d89051a0a0c1a6d3ca91013e256a6cec497091211726c5c69d06be1aa46424d6d9ada093412889d69adb27a412d8a449a571a540714c818dea0dd223fc25906be169c23f4c6f86f6038a557cfe30072407a0d2c1a51cae39d46d941a5834a06d40dd8e4a82a3054408b8111190129362a285f6938f12dc81f499780c6019c11f4983863a0a7410540d181a205824b6c1b51d091f1e6378a0704a22aba068c38b01a11d4e1ab8f028b630d1414b8d8a834b36740d78da681a3034432383450ea60d940e5826b0cd61dec7758f171cd20a0c0d28a3713f618b4720899712da3ca47548e8d0b923a9402b85910885069606883450ea60d94135866b0396191c0d28171050616c40ae8997047a14d481c801500e21f1c0ab85210906260c1054997868a0d9413586471a46072c7cb8cb109b2265a4c1c283068a05fc14e85210cbd16c60688647034a05c469181cb068a3ccc11f85b11306265e668817d0412082c0558fe91c31260e26c84df0b6916c60e58f3312da40442d8496d868a3ea4832817f041506960e583450652009402785631846082c055817f12da260c0d2864e93073ccc7d48ab892db25b403380c7207125b60e58a4d047d1d96006801f01fd1d4e068875313d20d7c3358a37203a25b41b3838d13d2) (ReplayFast.packedGroup 6 0x1141dc512f865e050a4b9c16f0415257e4b9826112bd1b2619886c8a25b142c2cd512b8ac60092893c53b222544960f081df1be1448e28085050569448676490c29907012c6414983868a260a880c7d104ba1f527f7c3472202197a5f4cbe91fde06cc6d44fef97d236f2140c2811fdd447e26984e10b35372e2858dca9d3f44442cd4d599ab23a7a63bc50918ed4476197832d066223e288dc0692139338e1a98ce2a23300f482a5117a22e44640d781bb1b5144666cf81b51c99445e72e8e7b035a36f288ac50d0c39320e1a280450092320a830c31d061e0aea4b6ce7112da36ba662c06b00da41824afc25d12bd272e05088ea849b272c1264a3d9e2e3314194424d947a094412689cc947b28f412d89dc993305ac0b88c988d2f0cc434b4c9989ca134c64c4ced8eb23e624b9c96504b625ca10bc21719d9272e12e825504c2272a381c7031b6144166d7812f1c4531ce0078c72a1f712945f950d98892201a868c60921a142e619482cd047d2f1e287861e85c32f1c3078b0681d70b840754dd39b0604bc6e94f0380723f0a3a2c0071e05180e00380050191180677e8601093d03ae07586030515089625b80bf21b107260c682252171051e0e48744821f043c0a34c8586be3212879c0f7129d3d967b290b6a1e318c423a50e984f60a4a872c4c11fd9064e0c98148a1c30cac149415f86de057a86fc44f093d3eae29b8faaa1bb128c79c50d98b5e42da868c0f305253cde79b85570b6d433e6468bf29d333a6462a444586920ca2214c4af0852111421345a38a16164a29fc5a30a7e1732866c09307f51d0600b801101951b0e3618740888b0ea42224f3d9e7a2fca865c32902e609ec6b6c33501ee35b45f94c31867a30c2864c1291b5d42ee1a4859112f60f02624c26b06ca0d046244ed786c23b5a788c3551e2105560aa849ea163136c27085b4a15f005c00480aea15b005c0574d5d8d523b446ae50a58656422a84dc2551d7b0cbc75e509599022fca83cc25920f136866d08ad90b4a2b226d0c5a71b4116de26585b6a1230a141754ffb9ff61bb2845c35506e908b61c8822ca0df1aa47688a9f21ce02e4837468b8d160de2841c6f5027941be2cf8248a08b158c304865e9ecf0e2c7b34de187163782202c4a508093cc629684e69e07001406542c386d63c0a116c0611e6208b20a3c3590dbe1aa41618147031602e411f503f84ba0de27b3c0f7071a3d9a80fcf7f1e4d40760cd823ea037072c789820b2013010c0c44ffb8d522a7a7fac1bb1d0931260e58e570ece1aac6ae422b81ee3122113c22b060a089a26bc5010a96135c30f4fcd8872339a7d1cedf092a3e7a7bfc6a70ec23c1a7b3cde11e5739547114d019a02388a793c4a717e532462978c909caf0cf4253869f0eb2395a6aec3611ab93c3613e87670ed21b64370829302560b1a774c03b01f930c669e8f2d186139d63ab8f389caf1ae479586549c970d6c3874d87809639aa6b6c6a10db60a42680d0150076004407e4ce18a02187a654c0990849195e050865693f70024008807e8caf129c19e86570d7125ee107820b0ecb010c84f46e9837206dc6de42e980860104159421f8c5a2cca0f6cd870dd907966f48dbb01a638420eec3550e1d072636581ec812305841c5809081a33efc037806307d102de00280fe812307740e480d101223e8c05b41c5868e071432f40b7871a09fc0ae834706ca1dec11d86471e2e079405b8347001a440415b80470569079613f819d20c20ba40a68531048502de1a3827f0c8e0ca40e8821f1cae25ec05b81c50cbe12cc6f381e4816f09fc1a386470c32184c30b8765016e3c34654421fa15a087a0f2c4431bc507760688fa31cae0e34048836503ba39d47938de083bb0e340688fa31cae0724670809106ca0d1c30486190cb24394680827b053a394c7bf81e503ba36146958daf13f63ba4804835b0dd21c3a680cf671b5e34046b6809f1bc2392c020821e9e4f3dfc04f891b12b2238c79389469ecf34447b34fc589760d840a44fbd868e1864258865e9f6300e47de4a9f86c22a7a7d1c66b03913dfe72b8a8f14fe295479389d69ee70ed407d8f589ed300fc2124f6792f600f41594ed786ea3b5c7d141c9839219d27a1c3c307d93c9630490b083930e340e44ef9817238e2774c07d146d101e1cf84068393072433a4ec3869e3b0c31684b721e13a261aa84b706ea3b2475d4a619d1229820e4c38b03913b9e2248edf87523d62754c5070b293a2612d8a069b4f05bc0b682409b0b3a1c72981e71bc12ffe87383610976420a2a4c2450a920902536c1bb1b5d25ee1598217030d22de2858594839307240b0423b8c96406a0e4c6710476072445b8a6d01a201f46d78d2b010e37846f384391d05102611c8fcc8393057409b823b14da03440e48b3b1b4e256c316835b19ca378474680b30c6e13045de84b70cca1d9c34f8bff089212bc24f84091d05072619f809106ca057411d8a6d1b0a024409b80d11d1239d40e4897b1d9a3a32744c6091f8e3b7c7464d85847602441b2815d14da03446c28e7512f635b47668daf1d1a37844a780870c6e379c707c4491bcb12bc1d4845a9b0b182476f8d051d1a253c31b85fb0c6a11242608ea90a7211c40a6824292f7027c6f04803822e0444010423b81220d9419f8d8504750a0e7248071047d))) (q (q (ReplayFast.packedGroup 6 0x18a211ac1d90b3600d41f58d4b09de353c11a8d530aaa170c3728c2b07fe33a440c46e5806a0fac6a58057008607ec67781bd03662fd43758cca846b00d48c180570b360fac6a5851f1aaa08d461581fb0c5333bc0de81b317ea342c298cccb0e723eba11ac03507d6352c02b864b064a0c4c248831b0132083c11a8ccb036a2fd4685803d0a623d140ab8fe68a3f13bc325850f0c5233bc0fe8c391a9e30ac1ff88190dfe1cf437281d922fa354c11a8ccb036a147a372cbe51a1518a60de851f97ea1a0468543eb806a460c28283eb0a0a166c02b80350c960c94324831b0912125c0b58d4f0c52354c28f84e70a5e332c3728c2b194a07ec6778241043606c45fa8d0b0a621a046b78c5308c610b456246e589ea337c40c451f806a353c3148d530aaa166c27a85052306003480381d90a3e30e461583ff103221d437f85a5208d147e0069007006a353c3148d530aaa147c2cd84f507220c9418984890c8e125c1078d0b1ade1d9463884631aaa2f844548771148918a62eb864b0dc914d63258325063616d42dd8535047d08d611a85350b7d168e32586470b45166e01a8d2483fb192c323850b03fa166a298c03d0e5d015e01a8d250a62141463a8057006a460c0b586290faf2f1c685462981e6192c32484890c8e125c2318a0f142e28bc3ee856b09ce1514516453198ea015c07980352306122432384970a62143c2318d4b0a3228bc50b856b1e4514c601a8d4b0a3231d427a803523060e4432586490c8e05ac6438c3918fa30ac2e183ff1032354c50e87d90fae1bec2b284e70cfa14c43148d56990f146463a8057006a33bc2e48f2298fb13d428c85430e663d1c40c8c2a98eb015c01a91830c96191c6a7850b0b2617042f18d4b0a323c8a081c38d0ce5015e02b83a5092e122422d810318e90fae325864707d531d601a83bd07ce283a081c057008e040c01a8d0a903300c48b143eb8bc6164a02bcc71006b367424b848908b600d402b83bd141e0fac84383bd0922125c2388a28806b015c40c83bd006a0fac2448647092e367422d8d6121de18fc5768d0f1ac60a9c8188c74903300d41de86490922125c32186411b3a30146bc81b505ca336a383cbfd037a33da01acd9d00ae122424b845b006a343c40c8c75210e04ac6434035892e122422d803d0a3245643218d33006a41dc7a28c8a806b1c1c7a3803518fa206468c4d9d8a1e3672818cd2918d6333c5f08cdf8df61c142934c6b8c9214e416d8634903300f4081c2a713f6040a33bc6470716131c33b47c98c9608d440c45f397fa17b45f343a3808e40c202bc0570f9240f43838f47074640640978d071ade31aa1d1c7c900ae189c2828d9d207a1c1c7a38d33005605ec1d1918d07fa461202bc5f30f92141466f90a11a06015c1db80d91879337e28285f319be4286295918e99bf158c8508497091214146ce845b0f92340c8c7852919be17148c5518f8bde152a66fc5450a5e28b40d88cde948b291437d518d9ad618fc02b45f38be6191c62d518b9a62359c6bb802b09ea40f43838f47091a00d463dcd73074a31ea63ccc79074a35aa8c3c21b13bd1f263e485050bde461c602854b0a56462631f8c08a30f14146cec6490c8e0e946ce861ca30b192c32385e50b253bee2948efaa307126c2448423076e1082116c1650459460631e8d07178e34ca8bfc63d1ae545f62aa85c30ae545ee0b585051e6117862f085b4a2f3192c2e085c30b6a33ea8bbcd0f22eb190c68c513b8c9619241cc913aa2e717742da48b78c96191c45b8593040e0ff45ea803109f145c61cc864b09360c9c248848902d6190466f8fab0a1e190c66d4e818c923a028b7c6431a8945b66a2863d1a8d45ae5e3864319fd2f1e3248647178d45a632486471a8e18f46a28bc785522f1a8b3c15902453cc6325864907323cc28afc3fd0163010c0fd80b08bdb17b48af51658c96126c1938491091234d469083991f55458e1ff8fa4a2bf192c323915ea2c3192c0c2515f83fa22da8aecf47203140963249024a2b7192c324816b072e14442734ee58c9632fc683851b20523b9468b85c1030934766b390291a59316e26386708fd3190468e454d8a9a313c62387e918b515363828ed50a9a335c02d8cc6a2b313bc2768d32a2af0ab421b8380a13b019c84e505f854e1892028c51b00a113ee1a08e5682f700ac27a905e806700cc27d817a8ecb0aa43b24fb987ea109a293c5271f711cde1ff80310e6e1cb28aac4a908b5121e24a848708b5454e25e90bca2a312bc22d40b7802202da76dc4a91db53fee7fd8378a2434484845514f8af642aa30ac58b0c2a197a8a6c32b06e9452e0368f909b8312946e04d8986be36228a4c323004a158c188820e8d7b369c35e514787620a040104a9986b62a628a0c32f228139fe0dc81ab1cfd45161aa835f13b9449e1cc816d224d450e00b80fe82870ce40a142eb86160baa8a0cc81028544c62819130a27f14341dd4f2d9e5a3e620a5c0bb0295360e61f80d701aa360a89ec00f000a02b289dc53b09cd31de20e8c7683ab07542b05139892a121c22f5137868e197a89ac0e901fd25ce0b5897299f30d141058cf9041d44ce0da8cba97d32fa46724f93863a09fc658444d815e05f47c982e88503113414041d7826e075a3c9c3390f252fa65f581bd1a1d25b65f4896ca263) (ReplayFast.packedGroup 6 0x8861cb839d22a9080e1cd83972206108c2b181fd813235320fdc03919590606169904082f703dc46f412789e2150a081c26b09f502c60dc8e828107155c2db859280f328442a08b8e80b714dc3924057809600045ee87088003015c000915b1b0e342c1548d550c8618fc6ab852b1a95015e0008d8700ae0aa41d28c6700b600041ef808680b704bc5f540578002202c02b85110746122424b845f22ae0e042098411064a0c4c177820e80af000402b83dd22ed015e00083130a22202c192820300f2083c32385f518b500d619e8f05149500c61f080868057191c081402380d241f2000c03500ae0004011802b046a34ea015c50522f62fc41f18efb0062350a011c00100ae008c01a802b1a4234ec1c784f50a0a05ec6b78bc718da35145f086fb231e144c294852b0a5e350c6a38cc70aaa17e40b2867c805700048bd8d0f0056015c2fa8676805745ec0008d0f0002016c8bd8cf30056357c6948bc70162358466780531fe2457435f405ba2f633cc03b8be9036202c4667402b80b6015a000c057006a00040158d211a62016e2ee91608057000402b802b006a020c684864b00b5020e325808300b7016c0fe8c00805700ac093417b806a3422093c0351a12020e01a8bc722dd00ae0008057004613ac0158bc70106190c6b94051836a0142041c64b0a6616fc2da8083042a17040588127037a44ca093d17100a3014c028402b8002015c0158d170107192c29985e080570e6402b864b0c9205ac015851303f6139a015c53d00ee2fa401184eb00563d1c39985430b9245e429b8f9480574064093400180ae00040c08ce500ae00040c0817b0106008c5f582211e8e00aa093cd071a323ecc1d28c668057008c2758d070056206427c8127184108862e1816b0e66299c65f913b03f7143c8ba418182f6020c01185c309d6060439987311e8e3b548b58bc7016208845f78c0510322f845ea81fb17b108865e38f47004613ac110870b1986336c40c8be1183231840fdc1fb20bd0886011859f1e8e0a9c5e3851509d609a41938165036a014c2158197057e0882193ccc3188e2064037902b18310a9e275832506360854124842b198620640158c1922be13e2134c4eb19b609a410a842a84d334cc62e881900de40ac61d4221842a14542e185551d023d1c27582210bf21cac2fa87e2844334d462f881900de40ac61e4181978e008c3208643180a35e45338c6b19b505ee04180230b8613ac01a8d2119d62fc4684817b1e8e1ccc5338cc718d645a20bdc819184e07ec3b286251a8a0a9c5f08c6c824f0ff40fd80b2810700d402d8d09006a1a048b74031807a167c19284910636427482a8083198e313c124806504422ad40ab80bd12f9000602b803100b6015c01885150046170c275800117de06f42a187311daa049c66180b11a0d049e10d842a8163124424b853b209601d481782db08e63d52000c0570062008c2758737030205ec5ea8765180a00047a38733205202c431e8c6b18110006246863d00023024650812717c505ee0de90290e663d1c0bd4181849614f45f490290e6a1b543998f4700ae00c428a80230b8613ac2448647092e0e840bd8f2303022f641d2845b145e283c5168571087a403c1344181842a086c0d38be28063008c2cf80351a4200c481487330e623d1c0c0817b17e1060601a8d21004613ac0c083271f660e9463643279a4235145f0901518d9060603180670a9900c601a802309d6348439b8c27036606f4663909717e1008e01a80231a4234fc2f68ceb064e34ec1d38bf1006206cc6848cc70e721a048b64031876e309c01883271a7617b467583eb1a8640a43998f4703010fae1d38bf1076e309c2f68ceb0c8e17542d180d5189e446421b8670874f0edc61385ed01b233aa193c5ed19d60edc61385e5204603645f84023a2f6008c6ad83b70bda30bc67980d9046b016c5fc40238c96008c0fec53322e5008e01185ed0c8636746b5402382d6008c0fe913b0a163d841ec870683fb02c465d81b500b617ca058c1b3037a2f8c02dc3d92235008e11a80b103fa008c6b383b71b9630dc06c8c00804740a43998f4700460e9c015803117fa11dc6194023a1c6016c01187b4846b00d40b58d2d0a1646048b240b18732192c24d8327092212240b580b103fa3474814850b22763eac7728d77178e45fa0fec3990c96126c1938491091205ac67b850b1f56190468140b18e663d1c0588cf7076e3074018818189f20ff42f485a281631ccc7a380b11ace0edc61b80311f66123463d40b18e663d1c27785c70162284c1ec81810a16168c45b83fd00563e920c0cfb30c8631e2058c3990c96126c3248327092212240b580b10a6e3eac86b850f0c8635aa058c7311daa02c41cc83250c920c4c248831b092e05ac0d3853b209601d489d90d703023d5410786bd022a11ca058c325062617a41078cd308ee086c2158bfc80af00d469c917b1a961f5c02b405b8c96191c89640578c86355201ac0352306015c2cd83eb1a96147c6aa81fd046a146461580430c4a061c68582a718e22f8437d870500b633bc0de81b30a622fd202dc0b118a6016c6a985df1e5d146601a918300ae166c1f58d4b0a3e35540fe82351a9e14641c885671cde0a9c685456789de206438083ff1aaa1224323849708c629cc43b8ba10ace182c26441fd83fa)) (q (ReplayFast.packedGroup 6 0x140c27f85510bae17bc672842b1ec2086a215c001064a0c4c10586490922125c21582e519de125c244845b0002463464b864703c229248778d188857086c677431b801a192c324831a87130034325864906260c84891831b86363cc4273852f0a56189218dc4db0a9d0b7627f8126810700040418c93183a079c67b41bb8a5e414a0bcc1ab197d049e2f18594806f343c014c0370051013600081b90366323a01bc38b098e18ea014c001006e0c6c01484f109d60b746498bd3195500a626f8037009a0c6c0da812719960afc00081bb07121ccc39886b50e0a0e2c0bc8029196d05e60008e810a4e327c014c02902f10e2628d864709c6150a0ddc04d0636137c0da862d024d06d600081b50376323a093c4df063600dc026842b0002191c2748cfb195e335c1c4851b00a6065c76a86730e62170409344e989be0c6c01b800109da014c274805c89db013466544e98a2a065c76a87310c8e049c271c5c10bb233ba26fc08717e910ae67786470712177c33942dd800213c42768cb2843301a43aa404d806e013410c82dd0bbe1f2216eccf30c8231ac6814219806e33bc10c85c10c8e176210cc04d1a9600dc6778f610712000402e8d391aa610ac0dd8bf51f620b7426f8218885728342d7842d13be08cc62942dd80ce1d24119900a84330004192849b062612243238b7f16fa2d042f58cf11dfe0d542138a6906e62dbc67686ee80ab06e40d58cce806f092c01b8055009a000410c805d09ea352a10cc0010432149402e81df1855086612584e31a9d020e00080830cee32aa041c1e103be30ca02ac001064a0c4c104852507bd00de0268d4b05ba092c000805d1a4a13f40dc80371aa640a43998f47043100de692800100ba192c32385d30a2e2fd401b81d90b323cdc75483fd042a35545f686fb1daa10ac27440378ba6000402e80370c96191c02a872107fa1acc04185931daa0854283842b1aaa13a631e84e88a2f145c000832509360c4c244864708461eca28bcca300c614d216ec24b009a0004192831304160b7464d8d291a5a078427ac1b9139d0b766a7831b05ba145c28d84e99aae31ac665431b809a352a16ec00100ba058e2e484f5006e0784894404d801a000432583250c920c4c16e816d0a5e139c2a890211fba140c2eb85ef0be2082c18d8cef1a4a0034244849b08421924325816d09ce13a46358d4f1aaa355c2fc8d53000201740b1838f0aaa147433e873b0d661cb40268c2b036e3f7c5fa467783c6305218dc5510bde17c467782dd0a5e15442f883250bae0c6c1228f9100ce17bc703849102ae3f7463583250636091433b86bb036e462460246bb8002017233bc96713be16fc50642dd85ba39b433b852d0aa240847ee85f119de40dc35d821b864a0c6c12080010626082c6a986d50436078435f918719a5086e24b848908b60004647821b156d1b5624b848908b629aa35fc1ab036e2f8a340c0011976324c0d68be68cef17bc33b42dd85ba1892314c6290b5e169456a4629958e169c5db4625892e12442378001064a0c4c18d85510bae178c2f785f10482082c6778ccb0c4a18a48c38001195e07846b34629800206ac02e46258002273c0d58caf0436290a2f9c38b0ce50b762488497204a17cc16e84708be7192429586328bdb112422d45e9801a0da40e5827f1cd2348c09d914905d20084662901c8bcb0c7418782b28097012c40590991cd505ee0bd89f28bc3003428585208bab00340f980c08b7f36247698e5a8b6f0cbc7d045a3865e422a2cdc25906be428a298c3630a6115c61798f8a8acf0d941358f328a9b03cc0a0453185e642a228fc07d04b61bf228cc38d0a270e2c742448d9f3612340dc81ab1cf5143e0f381df1d2513ee11c818089f30fcc277c35f0b5e02fc4e344e3800201740f08cee87bf0c941ef44df885a314a26cc1b7035606e46d544d19c9a394c0d88d9e891b39c40d78e84802b0d548a0400d802a003223bc25b02ea3762231c6671d921b221efc00104150e760008325062609ac105439784d60f8a154c353065e3bda146c32b1f4102c60588e9c801b1e9c006816084431504753401f8b0e301a006c28d072e137c26c84d1003e003427187e10716088445e866b1166152c2a080fd1c550a3614682a8872f03cc3d3889d01ee20a41ef8397073a18642588462831b063473e42d39cb239440d88da4854f1bd40a0401ba16e1c5434e40158036005426c82d3054d104e1978eca873309ac79f42a7872e0e6400d84c707c9006e26382a710d21e3c00d866910dd104625e846e854f170442d84df09b216942da8d511aa60a9a1f5c4bd08e10f8e1b28fac87bf088445e404d83c201321eecf2d0fcd0e9e1338378874b059c0b4830885df09b484c425784ae3e2211ac4a70e26292a110c2ef0037131400d4203817a2a7a00dc00d003608d410180af044221e41d280a1087a30a461584c31df90e9661888a2802b0e6400a800d072e10f403f83e68443088417743a184fe0bcc3ae439b81423ae2193c2591e150bbe253864d09a2138c1cb82a901223ce430f889d0ebe118435280f31389080e21b820285a713442a542038956080a154c09110510a9e26184c51df908d611a886484430e5c1ce84a9044209a422e4235846a215425584c7040509a630480f31a3d08d619e85b90d4e1d84727860910be) (ReplayFast.packedGroup 6 0xf8a248c16d02d6377c6bf81ad1bb10f8e0b7817107c60ca2245c8a505d3183c41041b38366368a169c2d305d239dc0d68db688f3183c3d6444d9cbe3a1c0ef8dec8857134420bcdaf035a39c21f4c00b002601fa1f1c00b0026006405680c0877305bc0b8834112e644ac19443218b220d244b9431f86ce0d0c78b42e9836e06ac6d640278682002c0b7816b003209c40138972859703dc3cc42b79b123b243a742b184ba099c402429d828a056a14dc2631d9508de19a9094803f09b400f42158fd6183c4044207887610920f9cce306f105fe1b4824882fb14b481640b5987e360c6c680d91b9901b602080b501fe108422c880b056900be036914905960d9469181cb067e0c7c1748491005e0adc159823703e6265c158816b0bd23f1c68d864f1f8e04dc0be862d12c505f62cf8493093220c487381070eda11e4358820314410346122842b047d01b6036802f01a205f41038e1882fb0d94068806d059639a477581cb1d9e260c02183c1042903460be81cb053a3b3c0bf829b053a0344048806d03963b3c0218365059639a419f84c7042a02a4274899705620fb210acfc30207003c72440d183960a74767806d05960d9469180430922167c19f817d1cd2322406882ad012205647948103042a27244b882651f2908568738ed304060efc5964103859639a41b281cb00da348c767804309223bac4c1802f1db6167c04c815902062334873876d0d62080c1df89168207312408186b90ece1a9c3b08e4f1382268c31f8f1c81a30d9419f81cb19120b2c734806d053a3b3c0bf8d230086124404881cb06ca056426284c701a208fc72482151d8a003a068c087047a034214ec06d06ca072c19f8c8905963c5c0178d23040e0ae4283829d015202ac20e84170afe13a424884df132e0ac4215852907d20f8c24684e30ced0a76017806d040e0ae4283817d06ca0b2c775859309aa155c7c9417d8cde0242036c33f0396082403682cb21320a740be850b06ca424c2b385570a52137a14ec2cb06ca0cfc78b81cb041205f46918e6900da39242718eeb053a13dc7e4406d867e072c104817d06ca0b2c84c850b19123c5c6918997056201b42a185570bc2138c26f852912da13dc1f6832080db3e5c036856685371fd47d4856681a325b428a402f83960b2c19f8365005e33748a48328805f0b2c1b28d230396010424880d11d9e05fc7fc836503960344767833f05960a6c19481f3056204dc27b802e856301bc03a823e805f072c0688ecf067e0d94165829b065207cc245844d093a10844cb82b1005e25cc2f4817f00820fb41dc83650396265c24981370cee25b42f3807117b642f47f5444d86ca072c0688ecf067e0b2c14d83290276113233bc67712cd034602082cb06ca348c0e58491067e158c2ab80251912034420e85091fd21ad2068c3650596072c0208d230922174c06884c718d103460688365039601041658d230922174c79745198d7614645368e528d771ba472e81bd1b3d19de50a8c4911b103461b282cb0ac600940e5833f19123c5c0208d230922081c2ab84df042a14a41f1848d09c6034428ac365064340444b342cb867e0c84323864900020ad416583df0a0e187419f832100020acc1b283250596082417482b507be141c07986090052192c324864708b203e42488677042a19c40ac84c70a2a1aec68f90110f991aee80887728a2b058c28a852907c90b2e16584c71a150b2e19f832100020acc15a864b064a126c32484890c8e0d9435d80370166091411f82150596143421085dd0ce11aee3238671067e0c8400082b3056a192432386bb007603ec30e91230a0e2fa435e46bb867e0c8400082b3056a192432386bb002203e430e91230a0e020c03f8be913a51aee1b283250daa057437285d301061aea372c2451b4e138a36ac33f0642000415982b50c3603fa35ec08313a51aee000864b0c92085417285d7091a1f4235ac215047d19de000832507be08242e98490801f003c00280ae8c7728fc0a4463989520ea47a8849508b9189625280a12281052e1a9825518fe052a00dc01b0b7117d60e9914e8bb3114408984728a9f0cc48634143865e027c69781428a87072c11f8f130bc20822153c32f054e168a29ac3550a4f0cac25390948a4b1a7c3ac89c51de6194a102c1f7040a0ca2290c80b1b96109228ec25d191a43da28bc0f7191a04f21e5c06f079514562ab853302c513f625e863889eb011463b83bb0a1a197a047c559011e0fea006c00d228d13c60068fee89db00346b244e9801a28f2273c00d1005138e0068cd089bf00346604497801a3352248c00d0d7907ce00681f28857003429042cb801a0b2a1c4c00d21ad0b960068c02858300348844231801a444a10dc00d1f750856006874c82c700342734021801a0082029c0691c6d01460239092806f01047e9402b9da23622014c02b006e00a402886490922125c17287e880a33d84015c02b006e00a400080870436191c50a831306421fa432091750c12014c02886730ce2056446c89671c9e3c7c3bc40539dc60acc7e740518b821fa40008c9719ca2fac65f8d0709e2014428d80530462058c10a8d170582344a015c029005617d4685421b8002325c0d78cbe806f00dc10d85f10055086e01b808704350c6e5f58001036e325a10dc0290c8e19241c48ce10636))))) (q (q (q (ReplayFast.packedGroup 6 0x1b544068271003a21443c484a70dd21d9c34f8759138a393c07986090a9a3ce440f46e99b12210236ac01d01fe0c7c13881608da705b40b585f1222d0c7e18f838d0fda20345fd8840863f007407f831e8d77183c34b46b59dae1efa27bc56b09460d542a744d186da111220bc16d02d6134427b84168d63202c02384608cef12cc32f4511850a43aa1d1c5110745193e25183f3090118561368f128c0f10dc7a045ef8012001409245ed841a361c21240b1816201722f4c369063a0a1c068450f8a1e378a27bc24b09ed0816000820480a3000402845e7826e3f022f0c0012169176601d8f448b6313042ec457186c615c22cac4a90bd9155e2598614851f14047e84033851e00ca0bcc31702f1023e207808e87bf0c4c1ef454382da44ea270c57f188513560008c8e892f00045ef44598002329a219c00119250d5e1b490b883930d5c0e4415186460542190c0010b6105e6192849680db0a1c303402786a211ec23e84330da61c6c18086f6803f0c840b781710496007c036834112e6158c012802707061112013c179103a009c12c88be82f3092c0b7816b0682082404c89730ac635343be802704b21ea2036c01f064205bc0b5824b00da25cc1068ecf069202640bc845910a213543c4445982f2026412a8459103a135625386b90d4e1d8479c406d803e0c8403684e104aa135440d44458c8e1112270c5630b0e16242708255101d14560508d4c89c30d5412a881d09bf0cc4251910e80db007c40682510fa9007e036832102de05ac12584e1003e137c42885150d4e1d8452585631d9e407c40f4515894e05bc0b586b917e60264780881e89bf05b42b380272161007e32384df003d138619084e109b605b428a8567004e16d228ac78900db01b4190401f82d6007a036c36f02d6145400fc349003e01b228ac36f01fe0582190c24b00aa0c82269c4db09a6152a27bc16d02d6139626881ab036e36a21dcc3b900a9137e1b2826b07711356133825910190c7e3ff888d17f6205200ec31f003a0abc0ae448b86aa1892190d10104c2096c3f6431f803a0582158c34703ad01b6005801904960ac40368321015d054e1b482f0803b131c33686690c8e002c0b781710032056c09b90b1003a02b4057834906420ca4125834d06da0dac0a9831f091622444208811105e0cbc1bb8ec90ea5122e245832f06ee1bb476885148917213470a880c803b19a4263866d05620c7c24584d5107a20e4422801d1f3d135633482b10cda0c7c197835506ee1bb476890b102b605b40b7817109aa12dc0ee85150cca0db412486270c5a0534178883289ab19a4158866d063e131c245815b026e130c256864710e222244428449093e215c00ec00b003a18e41d480fd0c32121a245c0a1091242c4420884d0b4a37ca244cc8d1c090c7e3c487a90f2a16f40ee42b3865e145a0bfc16d02de05fa158c16f02d6092c158806d06920822158c16f02d60d0c1048054855f04dc323831e854703fc45c4179903e209407fc45901fe05e42ab816b09a905e607f848908b205c40b58355054605e415980f3055e0cbc0b7816b06ea1bbc34f8543027a026410882090b12092c44a8ecb117d0abe1aa832f10120ac41ba417988b2122407f82a3068a05e440442a389a6002c00e84e50c3e03f44158edb01ee122c717417986260c442448355097a11643c98881114a12ac224849f055e21aa07fc48908b2134c005801d09ca05e46ee8459091203fc2d186ef0d3e0a8c31384df114a0a9608d90e4854713dc612834505460a9476d87f68b2712dc86142cb8c120b2a174c36f0ce503fe22c855701fe0a9427b85a30dda3b4486184b7112903fe244845901fe3b6c07983550b460a9c376847b209103fe2ab84590016007407f854d05d21bb47688355218611ec25b81430fe5155e244845909a6002c00e84e502f3187c07e8edb02f22292174c5a308b105e617481791a3d15360b8816b209d124604f84908a873814440451583ba362440d44d586aa0cbc25384d489ef0d54197817102d6129c1f18cb9054d13561f18f25054d122622c88af06aa0cbc0b8816b094e0f8c15386090c1e03cc41182bb068a14743fd4479894e147222cc79f06aa1e8c3d68331097a1e6422483750dda3b44403877308b2046c87286270cca12dc3ca44598f5a0cc41aa83750dda3b443c28f830f290abe005801d07523b7c24382af01f910860d78be287d3436437643e3978a0dd2165c0f31db50ad623d854c8563027c8414215813e04f20bcc2cb1041049e25b8f10810707b42d1406d8562213412f87ec80ab0e0c09383e300aa01b426984e50c8e187c270800b003200a405680830ac6165488f867f08721e0423c8d54824f0f8c02a806d0052134c27286470c3e126c270800b003202b43d68083013e165488f8c3b08723e7c245406d82d6015426984e507c6191c30f8215196633fc0b68fe519b5015602a83e309360c4c244864709c2136c269816d003a05c40b580190a960e2c15a82b31932049c2f7845909aa0fa4036842102f2020c60a87ef19560ffc64d44df8c5a20d21f4c16d07d21a0202ac3e30626191c02684d505e6015226ac7e502e205ac15a82b30c1203cc68f877680ab136c27286350fa618b41c587e91ac501360b6816b009a33cc64981af197501360b6816b009a015465343e3870a) (q (ReplayFast.packedGroup 6 0xd4484d46ffa1322002154cbf305511bf6260801f02ad073e0e781cd1d2d1bee24384228def22d437ac1dd111d1ba625b888e8dab08943d242a9904e0244112c2a90daa089441d46d58daa19bc11288668dab056411287bb019e2162154c6d5044a0aa442c42cb8eb21a7c4e282cb1c9d1b561128867044a2184334886d10ba10c43c646d3897a3fb230ac619078110c625384308923129411b439b8a6e0af200ac0a100290e2634683a6856b03cc248423584ce3af2112c225087a0ad411a843710fe0e6c3d542b5844a10dc11a82b510e60e6c3cb42b5846a0aa61aa857a844b089415487af046a19a43d583550af61e5a154c22505520ad43e78235065e0aa41c442b5846a0ad425686690c2a1b4c197839b10fe3c5443946d3865e1b4c2d186d511591b4e13386d28dab1bbc34f86b48da70cbc1aa8ecb06ee1bbc34f888b0d6b0ea467a8e0f01e61964654813c8c2b08d41978614856b08d4112848b110612ac11a832f0d6a20dc2d1862d0dda1bbc45888a71da21a7c67a82b521851ad611a85a30dda22c44538ed1023643943138593112d0e2633483888c2b22841338ecb110d15ee387871907210e263e582671d961f020fec3a90712182465e84870ac607f47cf456b84aa1d3a112c23506aa08943d08625006a129c00a887b1132158c04c8ce6844b08d4112856b0f3604cc1ca83930b461bb437384b7110d15ae253879a844b12f411a83550662089423d84a706ea1bb47688ebb2186189c7f6856b05521dd2112c23506aa0cc4154843106ea1bb43778ed10e2a1d6432986091e721dd42ca83b11db6112430a878301f2089416187871f061e5a112c0550f2e08943bf443186aa0cc415382cb07c5100630486550ac632f21c7c69f1a7908d611a82a908020e3c21881590f9d10c6218815905521f0c33787cb0af61ef41d483890c1216543e2456b82361e1a1c7c40110a6210c3c584b7071e0e541c98133094e1b9c38686b50ad620fa35ac4a7072a0e4c09986e70d3a0ff419e84a70d72050404c80f30da50e4625b839107261694217457b871e0e4c2bd44018cda1004421456b8142100a248c6191db51006154866d0f7212fc1c88393096e19a442785a5085e1a243b58f1d1c96189c416884902361ad211ac2a9086e10f411a866d07220e4c41f8843109e12dc2d2842f0e2e1004252878a88031244099878a846b0e3c1c88393046a214c41f88430802213a11ac39507220e4c11a856b110621fc25b85a50f2210bc09984a70e3915ae0ac838f07220e4c3e787cb0803128c2b585a5096e10047e5842e846b0e3c1c9889710e6224c2b582350f2d10c615481590ee90e6e1c783931c0a12941cd42a9886219a4336836107260aa405e8633109e315435486ed185a1f8a319c5a5138d0aa62188669112619b442184c30f2e12ec1b082a90dda1aa476881490ef2041c313888b1fda221a218c431116210c444b84310c66214c33780cf118118ce25e84310f5e168c1f488a6886312ec14e866f0c661e6c3d586d5020e1e8425e8fed0c4e10c43bc463b86a618ea36ac8310b4a1e5a369c8470c7220fa35acfed108d19ee198910a8c6704d41ca8393094e1b9c33d869d0d5627140958fc482d7099c0b54431826a1d9c3b584910d12129c21887968c2b1e446f2879a88630e441c980bd086118062b58a4a8af715ac11a454d8c12383a287c4c1217913c627880bf017626da278cacb017a2612029c53700a5139e161863289c701540ab44db83960c34142820b0c2a010c00944d385b20b6c0f7449187260e5433d4417865603dc1dccc8102790e262578d1f1c9e03cc3af8b6b1ef10dfe2bd801885cb12b432f42c1a24a143a118c09115e105c60e5824882df0c5478c416d9da207720b5c56b02e1016e3b1870e8017002c02d400d801600320b1c00b09e103fe00586008193002c27340558016138a026c00b0711008600582e4803f002c160401d801608c200cc00b02c5004e010800b803a05ac00f816d0192002c009807f034a134c1bf866906fe136c00e805502d6007c0b680c90016004c03f81a5204205bc02682fd1d9e03fc00c437f80aa01340b040558016004c00e80c900fe105a00cc00b003202b400e80c90fda1e2412d8490809b007406484db00aa0d041bf8973204201321bfc0c906fe0ee218cc319036206dc701431f825638ea157c12b025e3652151c4bd1ea905fe1af8edc803b05fc3ea801d01fe1f7a0bfc16b019201541a0816f0416158c18f82af0fca05fc04c82a2863f00743f287b1063e1f541a98331003e0ddc37686a918aa1f6a18fc7e5019205bc0b5805502fe0d0404c820b0ac60a8e6a6877682ff03240b7816b208601520b8c4a30a9d032636a801d019203fc446800b00260c7c2a6807f003a03fc1b682a304de092c0b6816f02e21b241aa84b70dda3b4486186670c4e167c3ef80910492053436982f105e9032615186d506620c7c125816d02de004c00c835501920ddc376817f0f7e41bc1b486b5105d05fe151833104960d541bb86ed1da21aa418f854d04de002c00984b718aa199c3d8859f02fe01fc17d86d28dab0c7c2a6826f108209b43f687d50546092c0b6816f0f12309434e86a904061edc1b6807d1b6a02e42ef824885470c7c2a6826f003a0a8c428454d871a0074339431f871a0074339831f04e2) (ReplayFast.packedGroup 6 0x17040158a8d016616642b78d6880571c6405c8365039609ac7cb8d5d0b3e1a4434e883101c604a409f401580560e3c00a8355024e097423f86ed0dde1aa434f8c25044907ae0f582ba824f0a6c37686a9024d009e21b8cbc802b1c1c00a84ab0056009c1c784bf05d2097481f86ed0dde1bcc3788ed10d3e1d6434a869b184a0e4421d894d06a2031449883a921fa01dc07180991f9a108c2b184870c123e9a1a8c36d02ae041c470807d1262038c09883a9013203cc7bc42e987fa1fe41aa88f30b461bb43778ed10eb2292c7278a7d09e612dc3878667218616ac2d685230bf2038200ac02b002a0e3a14dc6c904ba09844ea4127874225e200ac3550ca6129c0a1801514e900ae383838f004e00ac1b782e902b60cc414d859f09ee0d44130812714410d462538137219e0d441778aff06aa12dc23144f78662146a14dc13706d20cc41b7829b09ee10ec13682ef05fa3a0c130853513e913de0b6835186aa129c867833106ee1a5c37786090d3e27140798351161a0d14734827f0e150d46198807b0e4200a47348ecb15fd0a6e4a288e104c201f414d8c2d12aa1bcc21d826d20f61b1c799853d19290ba61c7836f02b60d442cf838f004e00ac1aa833105d2099c27b82ef0a36129c11b812715fd146e093894485d3009c01583510b3e0e3c1aa833106ee1bb476882e905de146c25382370e522bfa28dc729128913de0938bb68723095c4aa4351871e0dbc0ad8707004e00ac1b681cb05d210ec136907b1e66324412242e985d20e3a12bc1dd128908a63248f8c844b233462a894480570e3c0158ddc82db099c1308a3281bf2edc62a89c08057009c1c7802b026e037c13088e114320056253801481bf09b40b684a7219e0d5406f416d927a251425183551d861aec2a78919121a158c1ef8e6881bf0cc475e837715ee3524377402b871e037c01583550d923af43768ba502da2e5a06fc267014f2e942458954805724f427b8954804f0e3c013802b148611e4481402b989a1bb43778ed10d3e0e4461280a6804f00ac1c78707004e17040ec83fd0662037c4098ac712060d5425b8f1107c600d42d585ad0c1a182c0e3c57301c31cf437a40df989a1bb476880a701be1c846c48b7881bf36245d740a79b122512013c02b071e1c1c198802715aa3c54563407b9d962eba013c1d9004e095462686f30e8e01ec3908baf178216a47858a2880f707640138c4d0dde1a7c4e280f3094e44bc04c825506a21a5c304854f0ac612ac263842722722e02013c25506a20ff419889450f3a255405f85a904ae009c76c86ed0de61a5c2b285690d9e1a543a382270452038406f85cd038e01ec28d80a70d1e182c33e402b80560e3a001c22500051bd6112871e89930894264467d844a19f2341c2250d05194e49e875b11e500ae32983310dea2b040158b968deb381434f86ef0e0230b44f34653920624f427c89448c9f01f4519438f8e0e193c337838e8743080c53e43919b1229f21c7c7070e5a0e3c0ac839113821bd419f83bf166a0e841c9439182b2307c1c8865312f10e46624834104d6395c3b389b50dee3e0c1c846f7a03e262a329c0cf0ca50e3e1c7872d0e0e056406685bb0c521c6c39086f713711c6e31485bb134e1bde38d838b1c250e3e383866f071d0e461c88994871f1cb4383838f02b21cc462483610dee3884329438f8e5a1c1c399838f02b21cc21c7cc8506ba1aac1c78ba48e672b546188ac08e63270461889ae8e5b1c1c33789550e12233406789448e130564383464f8e0e193c33946e586da055a1bdc37b01b9193e0ad89270c9e12ac21d870916b21cb455682ef14be309404f86a30d2a43fc50242ef86da04dc2c48345039609b460682ef19120f7c05580211a461b92396cd8917f61d9c52f869f0b121ae404c84270e570fc4277464f924e2d445ac8d3d0d4e1d84727860901421a8c38884a7026612dc1f9864f0806111c1cf915516bd1c9631e85cc8e4310dc0fe471d9d8e1ae238dc0bb017a2b1a38ccd27153d0dc64ce80cf16b100ae1a8825506e200ac37647138b123f32386c28500a91c2e00082ba824b348c73481248e13407c5724707979a254c048901f16151c167bf8bf28ca7194c4a246f7984a34f453a46f5a03e2c32329cbb7183e29f21d0c95507422cd2200c4010ca51ba605e8bb88af70bcc2bd46e79aba39d236ac9c315ae16fc5dc46b1819e2ee232ac9c315ae0d745e744db809a136a2c2c2fd05d915ee19f827f0eba0e4a0c1c1831d561ac2298c3311d763b247d04395828a05721c9c6ab0ece1de47e28627020e14c2154c3ad21f90896112889b044a0aa442586d502660e541c9857b1176129c29a88270e0a19522bdc2250552212c36a85a3044a15ec43e82a910961b541aa86ed1da21b9c413841701321ba445a85851f9a218a374c22505521bd442546e7844a15ec43e82a910963ef42c286f68af71b54252822502660e541c9857b0e0a1bb22bdc2250daa0aa42d1884a87230bcc01742a9844a226c36a82a9094e129445d887d0cd622d40488827066a03dc44783910af61c5c18186d9052618244318e0f11550aa61c983950daa04cc37486e70d3a1b5411282a88dd3089437447058dd21b9a37fc44f1999195636a833d094e089434e86ed0eae44bc1ba83790caa02641a8824b03c6158c37f88168e03))) (q (q (ReplayFast.packedGroup 6 0xba2e7c47f0025157e1fd855f06510cb6196833114f1146602485ce86330e2c28c421d863208722b2c3350ac9181e1d486068ad30cac2b4402f84d600ba1f1c32f07c514661c6851882a30c940a846cb87be314235dc2bb0ac6306a1fcc5a716b507561fc81d4859b072c16641af835e017201dc5c9007601fa358cfcf220d15be31786310add17e62fc8474835f39fc73981af1d21136e1b18228859b066c26d85d5065108ee7cb8397059a08ea30dc19d0c3516667cb85490c061662352c6c10e1d132613581cb0682132211dc3650396111411d85b30ce108ee1b281cb068208ec19485b50ba60e72347c025009e158c61144db850e067426d468383360e5a33ec0bf12d115be168856e8cab0f0c29584748907120c7fb46539d06035670880d51bd1193e1f683e70a063ea2322c325041118f622784188c53024c12340d79c223a0c06b8dba8c3718c417645f9889e18d22f6c53720b1173e7608ee30cbd00ee01f803b08b91726032806921791716317801880db113c0364511822a1442036c62f00d916f67ed800f0b7913261cc84c90415002600b80090e821bf22ded0ad023d16de324825707bd16a61f283ed007e44fa2cdc05d1d3a06bc73c459984d6072c1a090bf073115fe0a6815c8afb3a542be8eb10b8e3ada2bec5c50b923aca0d9c07d0365136605f89b28367069426c81b31b3515ce11482568adf34dc00c4569866e0cd4495456584fa03dc149453d87ca00fc1f64535890a30d2291c11d022a054a28dc5370a560fb20b6c61b02d9145e133825504c227aa27bc4b302c509a670782691dcd138e1da80ab084913460e584d08993010c7e14489815617b223fc1390ff9054e0a980a90025118e0358f5c88c302ec05e8ac4882737dc6e480d31c2d0ece6e18dc70b863712144c28921d50e862ae90cc86e3047408a801286a73f5c571429f84fe0bc212bc58f0afe00620a9c1530025086e1aa835f153107e61b684e283d7361c84f845a83934434270416d876645420a9c21b1eed050e14282e6824f0a1422241258c5a0722073c06f0025038e03d80150cda19ac5e580e31512097c4a9809f01223d9c58540e380f60e341c580e3005e072c1c180150cd619b41a186470ef60ca45e58b0b12a603dc07382851462099403e8e231dd236ba073cb0b12a603dc31b8b330c5a38c414f80e7078203f45d18041014237ba071c07b07160e3400a866b0cda2f2c56985a720f1037e1c68de080f700540b0866900f5029e0ce815280f7049403d80a713820d4c06f86a90dda255419789c106a605b41bb40a780f60494053801506aa049c0fc8a8b12aa027c23f86f30d2a193c0714127976e12dc09b864706920f043048955065e2f0430c8b0d214a3c4437786290db20db40e5832904f603dc870407b824a099c0538161002a01ec12b832f024e0dc404f832f04ce0d54765837702861bb4377847b1da21a7c36590c3027a18b40798b290a2e07ac57f4127865e099c1e085910c323b2c57f832f0a2e2de404c812680f7099c12b832f00f50dc67658a7c83e310dc1d483e683d70d1c7de827f0ac619640f54125814e058400a8b65124e0dc45b28b5902da169409b8125155a0db40f88a5f013e0ce45af8b4507520e8457280f7027a1a7435186a11da21d1c36d870f1e3a1734181863d05250e8630c8fbd08c2158c07985cb0e9604f20f8c64706920f042c881f103960ca43048e6904f62b9419a80f705261b745af86a5027a02645a2812787523f62092c4b709de166c1f88563168a10dc09340a7824a029c0928267074224f42098b968743099c24482578b7a095a0f9c0bd03e504965b28b51024a26745ac81e9817a12e410185a51ec904965b28b51124e2d642d2812503f2297c2b787e70e96172a092cb6503d22d640b681248723111c859412582c200545a8836d124e12dc2d284bf026e191c0f88e6915ca0cd400d80b9024a055a0f8cb170c6e18b426382fb1d49049600a816116a2249c05084c7024a02cc52f856f0fce37c435186590e8e3bd46fa412596a20db449380a1026e049457290fb0d461a54071807d140904965a88927014200543238e69024a2c5c31b800f0c5a37da0f4caad03e22d445b285a716b212dc05f81e90602006c493438f8a82173c822864486a316a47ea42e98b1a15f400c429b8b5242da0f6c1ed0b6d08963168b1683f308940fc416d82da28141328b6481c316b42d580e0844b097412f8b6483f3297c1338a8a83e307c4556826715a907c612a825916c905fe0fd8fc281c30384291413f8d061322094c62d14a5049e62b8b5e822f07c40fc83288057362c69e40158e0e00540158127027e2d9a015c015044a2d9c0948015171a00541128b670e0e05fc1a88bcf06aa00ac174837708762ee47618b3712ae2f0c3798695097e0ea408b80c521fa01dc0718099013e0a6c212411787520db40ab811721fa3f8c80a8fa286a300541128b6717723b2c174c32f12ad0896383866f002a1c1c5e781590d62270a0bfc225002a2b5c5dc80bf0b5e12dc0bf83011e21089600a822516cd0a6e2c48a8c844b005438387090cde195209fc261146904a64e180150dd23fea015c01500562d9c5d3848b12ad00ae00a87070056049e0938265146900ae00a87070056049e3378bce805700545d3870913861b544ab84a50142) (ReplayFast.packedGroup 6 0x2a3a221c36b0442364471186eb0e5e3d1412882ed03a62b62110c38b0cf105de1a1866b00d60e341b4857f0716102411481770e1a1324174861b033a1df412041778c8e0d0c035857f07161024374866b0cbe19ac2bf838b068601ac32384090dd208841c68177047a0bb439686b711c627dc51b89d703c203dc12f8f2a88130c74204417786860e341b48229048206740bb42218686421486d8e6f0966110c0d041778cd60e2c1108343071a05dc2fa837f003207842ab8d2b063228aa0bbc0b3088608840bb8de8844329fc547822113ad197e1c6836920d238cc120819d0fea3e3c27f86770cbe02cc25881e115091df611e877b9cce0bb22b3c26d1eb5100e1f9840289ab1fd42b344339ed63db20e9c23f03a6090a0d8c4d5086606c424b41e183c236123b9ca3913ae238c1ee8a1a8ee33f8c83f47659bae04b46c0474b8e9604bc0958d7c8e97373c0968d7a8e3f18b4489431f863e388a383cdd102563752361c0a30eca027c49046bb83e603dc4a846979c6a04b46cf40eb89fa03ac85e408d811a004a325c62d163d187e26787708147028405183048b172d3c050892486ff162c1bf4147828e1d0a2a7c3450d2e153c30486ba8c03152c38585508bab38fc0968dba8b1f163c1d58fd886470c8c2184585853e16122e6c3450e3d172e15d827f05f514261858e08877712b438c438187020aec28483ba8b6b40dc03990fc8647169c2d28abe839f0c8c0e7443187d22d4c5d48f4f08620efc593443197520fa45a98159136216d45d684310af625022dacba907d219b45a9443187d22d4c0f98ba90cda2eb480f894087d3250415ac431175a2ea45d284bd06aa168c3768b9f1da20fa44d885b5218611ec11b82a7056a07ca2dacba90c4e18b4369811b164d10c65d28ba908622e7a1f4c5a307d22e922d0c69f0dde168a298c0c92122004a24ccb4b167e180448f4305860a230c24c88eb06aa23bc25b85a111f2447429888e906ea1bb44788ed1218615d447945a191ea19a447b88ef093223ac1aa83898e1e0e243b745758c4e0a9224cc3051186056447a4305860a23dc06788ee860b05140ad866f11e9051e2e58305028d124e80f8091152d0c4614d849e8273365c0978e1c81833d8c2da406b827604e43f8801300de01ac09b815d0cda124c24c84710029009606085d506460c44012856318150eee02483ba8a7f0da4318874a83e72c3c0f9898f0aea2c3c488832f0a7e2c4c26383550b461bbc586862516121a7c57d86b515e515d60ac8ae68a7f19340f9898f161e056433941f383e62444586853f0cda2c3a10ac339042914fe5898b0f161205261b084bb05961d9c35587790292189c38341f395ce07cc13089f883e712ec57381f3160513ae48d8669123619b44898355123a099c1bc86ed1da21c3c48b444d925602845aa443598ca0f141f243278ac6160c012877482f305e4122429b8c92192c00c41e383c6234c05188da83c7027c47641e1849611340f081e31bb5093e517860f13e5089e5a08aa509f22cfa0cbc61f0b0625ea030c24f0536172c11383270b9a168421a853f09d615d403086c3032d0fe61fc87728d070e74341470d8c8e16440ae8683826e0da40e5834107320ca405580a9050a0154341801285e30db4064819d1e361c3417847779dce4344707477583960da41148021059b09b40e5836904520c340ce82cd009a082a3b9cab10b4a2aa21dec3bd08dd15ce0e5826b06820e648a485728b33072c13585988ee30e2c717476d803a10e421347659396296228cc09f08ed136626c897e861b09b479942eb861a0baa22dc4b108be146422d45718b0e0c22268c33f0ae1045e0008116824f04e4093428b826e1342077c0ef05151ad625886b48adf0b5c2b7405b8b4a016a160c2c100b91d8e6168a128ebf3e7c2128659090d1d6e5a48b411c962c523aac1790ac11d3e1ad83fa8e9b412c81c852f07d9176e2ed82488e97067414f44cba096414c29c847482d3132c26681688b6b3b142da4485890a43123a4d0811ed11cee12e89d88e031c04724419f8b66067a07ccee70e7603e239ec38d12d903e607c80128bf317e423842218b4a088239dc4491ee51ce633580148e6f16fc4a44735938a276a399c08b00251cc60798ede8c0b15040e0435183ee07d4212424f849e0d42145c60505151cb6246908512d90fe62d783f88e533aec48b41c789e6071a390c28101f203b4801471b80723f4a157c30d1fc10486039812084a70abc70d812d1b1d04963a9825302490c26258871a83b70ccc36c81db061115c6179827f2246152c3fa852b0ae11b5625b86d48dff3c3433245258c32383a0e9c1d31e6913de30986fe82d3162c27b416782ce05a423241258b4e04921fdc3f30c6508ee0e58341026e08ec26d83fb099104963b586d10ed21b84092437384c20dca1e5c33d0a490f261e583c88e3f09fc15d41ed8c5a07b238dc3490cbe3ef44bd471986921634280865e8e2b0bf437482fa87970f2c38a412783960da409347158a663d84121470b87de14b41f347098c1e3a2a383c1070da51c060e880128dfb18242b246f7819207e237ac26113c9075e1a281d68dbb0bcc83a42ff85fe16e21fdc583009a00840ce856687430e8436e83fa8dd30da47db419f833e090a36ec1d304810b3600082cc8dab1c5485b46cf85e6)) (q (ReplayFast.packedGroup 6 0x57c1b783890b22131c03d834309c62dda1f4ceed05260ef4131835506ee1bbc78a8b7f06de01ec0af82cb16ed08b614983bd04c60d541978f1506ee1bb41168b7702be0dbc164422d865e08b2180c3bd04c60d54149832f06ee168418086ec877b283478a838f865e0a4a1c4c32f00520d540af836f134629a487b809f16ee11ec09e866501e6189c03d8367897e04dc70684490da60fdc7ac83b5003d0d0e0af82930052268c5bb8137097a0f0430483491c1a155c30a861107ee0fd45758019003e1594369863103150cce0678b7e86030d5475e81090105057e1aa836f04620cac8a686ed1da2057c1808b8916f611946c484b702360b0c55d86650c360af4313847486030dbc04882fc85b30efc0c542c989760d843548ed11f8a199408386270da601ea09fcb8b170a0b2c5c94089831600a40e581d71bb9020e1aa832f1c0a44bc5b9813f0cd2020c0448376827f38142d186ef16e22dd45b9810d86de0b2c03d410996e63b441b7847b16e2430c313862d00f6062c25e84490da6201c08d89a081131bbc34f82931c0a44bc33483e901060cbc7658b6e8107099c05082b4805b0cc41aa83750dda3b4487384bb0d52310431d86ef0eb21a7c4e28a4b1c9e1ae4279860b005a020c0868109011218ac2aa813e858f028c49d809f14e50b168798b06852724c41498937126619b416488c7058e24d4162891f06f21bb476890d512590b16149893712660b14336891e85930a4c49b893302b2247c16482670cd224d2164c293126e0b241a3893302b2247c1aa81370c8e0de43768ed1125a12dc7618d890cca062c47e862706d6046c1618c0f09f60a7a164c93302b2247c1aa8909229a1bb476882c7126a077449642c792660a4c334893685270b1c14988c7126a033c496429392660a4c337891e858f24cc1498159123d0a4e149864d1dda448425b892c85270a4c316818a85271934776892d096e448431389330526231c498811b0da624ba149c293058b098446c42938d921bb43548d75125908b678a89a28317062c58a8b1f045a19b4591422d922a08b44c884a703162c543608b1918aa16fc3558a9b0d3e312487b8a50845b062c58a8159163d062e1aa818b16460cc41ba8b1b0dde2c740c58b23163e0b2c48a418b963e19a4590826706aa0de43768ed10e1e2c62038c2d900e240e4149822d1c0e0b64038818b1e8614ec29c82c5098211bc224838b17062d0c1aa82c7122a24b4164838912690b263348eed1d110b1e1978b1b1d122dda162c107023e03b423784b5097a26a458f8f9d0d5a1b8432582c88527021c8178e0720e509f602080b4845b3d4c703822d07da2e2416c916720b508b616c8f84844301fc043806907c9087e80f890482830e340ed89f7152e09942a08513021709ac1a0901b20ca13fc26a40ef82ba0244077891b15ba407c07b82df1676191c0858303165e12c40a087670e2e088410f8f1d1655088609b84c108922cac24f84b70b4a0fc478e842f0c4e0ef20a0c09115ba0cd434f86d921f604f41498b25013e18241e08a548217024456e901f16760b7c07b833516662cac38787670d3e1b6487d8bf3027a2c94597847d013e2c7c3bb84ef14aa09ec1458aa081df05840ae80ef021605020aac4c11fda383c2f6850e828304dc048814103b60b7c19e8b0702aa13042248b011f061d9c34f87590b72309435c8a4b15f2293c04c8563095e09c41cc83df093e1cac249415581222c2a0a0c5c10ce20d0c31680911602392c3b4876b0d0e1d1c58384b1071e27da085c15d01de038c13e83350c5a0d6c099836701ee407c16f82210686042c5d881550ea6198c3328ac9071a167c23d81410d3a1b7c7574155866a1d9c34f86d921f62e643bb8b7a821703dc13e83350c5a0d6c72584b70b4a1d9c3b4876b0d3e1b8434386890e8e2fcc09e82c5058e11f4250809d0136042c277842f071e08b2077c3670122243c766835b04fa03bc4a98947096e19943b3876f1e1a183c36c86e305be0b1c0aa81071df105564a3827d06b60fec49f89330eee253a077c091121e0c0419b82df02aa1da43b586e10da203bc4828259159e251a0aace4b128d03be048890f06660c1419b895b051603bc16f864704fa0d6c7668137058a062c1cb80b9128e1d3c319893f07e212cc0aa459d867e1b720bbc177058515fe03790128a33238c128890488cb2dec5a38e89163d110e705814d1c750b7e16f8160886b087c31b8ea486b30fbc21a8fe2812b0254194431b996a298216fc1db0cd62cec110c95b0c5a0d6c0488b1101ee0cd413e8bcd177a12dc33287671e1a1a7c36c82211b822eaa110cb1105c21ddc5c841c39e7a1592087c359026a11940e1810e83b708840028b39177612dc1ad867912b20cd407b81db0c4e19943b3869f0db23c9c87d813d0aca2f44218809f0c120d0c7a5867683b719e4110800516720e345dd84b706b6256419a80f7026609f431686710cca0e2c3b38f0d1d1a1a7c0ed860921f62a3c1e08430844302440f94005800a28da0a1c0c90286004a002c959012207cc07b807d02ba088404881f312b21b345b4838d070a0b7c0028443202a3f8c83e8e230a32094418d44439b5e3644128825b008e010418dcad91efa2a3a16fc36b026e0884221859d01fa005c008828513f614c41738daf063641c416f825b0396) (ReplayFast.packedGroup 6 0x14d423985f10d0a049201bc04f02260f147f1904b0786130421c836d026e3a04233846d20b2106c71c815507de17c40d081590cd20bec2eb8f33048200dc64e90611d46093c1a98261085506862e082df01221934170900905a628aa094d013149a3d52089c12904de044c103804f08720bec1b68d2b0386058425f8157006e0682094c113040e013c21c836d044e12fc0ac82fb1a56070c0ab80b9006e08b431b8ea5044a0974094422d8886432471142278226013c21c809105f210d2103c0ef04da072c102804f08720db425f8157018a420413681090e9a175c799420586da1a141414113840e013c102843902260eb41f34113809e15141b682270d0a0464089801f20721c040e885da844f13040fc845108e1081e027820508720422102c4c106da00e47a2908102ad07b614d90de838731cc2f780ac831718f400e40d981b237a20afc5c102970b7c32686748097012c106414782b203ba092c5d70485043e2f1842482130fb402740e7826e127c04981568113024c073408387060e14194407982ea28e2027c083009e2d0402780830212043c56f8089024a295c03c82270c2a19ca092c04f010604245a485a5021e2b7c04482930672027c12f8f2116963ef42b1814680f3013c041810916920a4c0678999026e12dc014810f15be01e4304808902660d14734875b0ece1d640928b3f0932116c25283f31ee104963ac869f0106013c0878adf168e022425482930c2a2d2c2538a4b0ac60f2c35c84c701321212084c04f01062d1c2638083009e2d1c3348b4b024a04245a041258106013c5a38029011219a45a580790c120a4c09280990d721a741648999026e12fc0a58e0d1689052e2068486824b020c027810f15be01e430480890df21c840928b47052619a45a584a709523504831848516820f2c25b87671d76056c6c4818b0dee2a92092c04f01062d1c3348b4b0526158c33f851514ae162459f410f80f21824044804f01062d1c1498133021e2d2c0928b41096e057c5a485a50386295c1a483c105ca116c59f85d10ac6052a0e1c25f042a1a743518ed10e8e1c94330415f8106013c3348b46829712941f98390824b03dc149410f8c1e01e2084c4b70526129c03c86090106013c5a38089095204cc59f85d11a7a0fcc35186a709021c4422390d3080501e6027808302122d2c3238b47011212a403c8137097e043c224849f024a057c87a814b15bd057e2248619068e3ef42ca840b08b5052e0448079021e04940c58293066a070c23d835b0dfd049608d82c30a1e0e6c872410f809e020c5a240798106013c0848b4b13322d1c334807882130424041804f168e022425482930052393c3ab8b45097a11246828d1f0592295c079899906ce3b6c22e8137076a11540e483f70016007c85e41098106013c2e88db9052502260278083168501e60448b48809f01e40ac80790cda052c092810900f20a4c0f683351e4e2fcc07b84a5170e04f45ba8099042a29bc1a0815f157a0d9413581cb0732013c1048173040a09ec14886d7021e062c5c68573097a3dac075415f82120a4c0f68f27024a057c03c41ed852604240a58af50d72049403c809f149219bc579835d18922a4a0afc66f06ba2e4a0a5c12502960a4c2bd80790cda19bc1998b9282970b64092c079024a19bc4d5412582be26b408482931e4e261c19f86b9013204944be8365183e25d4135802f03960e648a483210411049612c814b031604944b3414b82be26b414981091e4e261c19f89c501e609fc179859d0eba259c0b986c500fa1812084c0790cda052c35387610d3a3b4403c81ed040e08b408482930cde261c4d58ef112ea268c352870f0d9e4232084c14b0d3e01e4149814902122bba116c1ed02961a7c4d2810915d9081e0f6814b0d3e2bd408489ac83db056403c415f8cda01e20a5c14b0d4e1d8434e8ed100f20a4c3368f07172605644d690d516fd052e3378078827f0284202410da15e415a03cc079052619ac5c8901f046104261df810880f3284404380790aa201f41c58dbc82130e4c0c54089819e2d02041c08904c6020c77f835502be042414989cf06e61bbc0868a6a821302241aa873f0dde1a7c61282928113098c0418eff06aa057c1b78a6f04ba0ddc37686a91da201ec5bf84b71aea3b0c86189ad0316189c08d86d3170d020e084826301062bd409f89ad09760a4c776814b157a07b4044413f8526098c041813f16ea0d5475e8261142904fe084826301062bd41168b9305de3bb455e856b0dda3b446c48b7e81070a4c041818b094e0cc41aa815f06de0f8c1538e890c1203cc03d8edb16ed020e253815f06de04fc11b834504fe168c377869f0eb21ae44e28a4b1c9e01ec04c80f30ac6182416582bb01060ab41034237866204241aa89f104c20ddc0af836f0dde1d64727807b0596423a09fc22d1426098c116815f185a04fc377410986de056c1a1829306aa45343768263045a2e4c0af832b06de08dc20b8491094211ec0848099170e448421d85890c4e418c271807b003e1b4a1a1c3550a4e0a4a131c38f045a0d0c13189ab16fa08b46ba86a90dda1d8a15ac62505690d0e116815f0cd22df45c284b706de3a24890807b0aea062a180c57500f5098e334815e845b0ef41318355060208b41f48293065e0ddc37786d90d3e1bb47688f15028a)))) (q (q (ReplayFast.packedGroup 6 0xa0c0278347049601fc01f90f920a60814121824106da180a102c20506da056a102c347009e0a0c03f803f21f2414c17d824b20fa08141e6848d1fc641b42e98749041a078c6f44205807e43e425e85f9040a3ffa141c4bd009e0d1c125833904b2072c1b9828300fe3f8c83e853d041206ec834830b04810a0e19c82590396092c0318283065a0dba1b9c1cb20960f141e18fe320fa0824106830b1ec63cca1a3c2fb068e1a142ea436f85f638421b3c5e702b50d5e5b189250b160cf41bd85b885070db4141815686a70db425f8d0c868f092c1a341038166072c081434785f6035a196c32d04ce09841a3432d869a02f4196899e869b28041328b5a868f289405e896e86870c1412d88e2867f27bc133866903e50cee334832884ab07440e580ac84a3094412a86f4811312a422490bd0112127a12cc51704b102fe05f8a9686730ce4130826504b6298a19cc33904be099c4e643398e762822199ca090b4a2802196c26512c90cae571826113e50ca6194826704c228b2194cb6104ca280a186c30d00b90c9e0348fe2861b131c186431182b20332186c09120a2394a17fc2d505310be653982f90862099c1bc86ed14e60be42188ed103ba29c217cca770cd20cb453c8a7706aa0dd453a86ef05e70b2c18241058b4a041216cc32f07710b4e0af804902710886110815e857f04e41eb815e81cf039c06542bb81ee0c12156c01b121d09be0ad89bb057626ec137866f137909be13782ad12ed09be4dd826f057719b44df426f919625ac15d89bd0a82099480f8989071a0e2c289826f005e068c4c98cd912fd0aee33789ba855b307c46542a980da0dfa151c33d06760c12149cc2d04c22b0a140c34905d2304a0b5c939129205ac4a5427b814202f406e86910d261aa434f82ff18a9083e1a2820e84b309ec105825913b909ee1058a0884a32aac1288a0282ab055474e41299ed604a20a1c36b0285073e19281ce84e30dac29841c586ca15ca0a0c141038903ae25e80ea839b12c40e641638282058a0f5c141226d03fe04983a080bf0a6c07f4047808e017c0f5426f85e6134474242638abe127a11fc4c7021102ee05d867d12c102ee05d80bd13c5016e2a0826500b5045608a8280846f01b431785fd03de0fdc1b84231890a3504213847307ea1712116c53b00ea0a8a06cc0d91d0508ae88280d981b236ea105c2610415089e02e8dbb036e3a0a112c22513a209744ff422584b6098452c421f9bf604ac700420b84ca09445584207920e1cdc46841ed8caa123a09cc139025604b46c841cd8c22112a0e1c60102bd06860d0812b025e36620d0ce1f025a364a0afc3ef009d055674185c71d41051e32c8594828312b404841299ea640b411f40df8166379c33580df0ee6034612d8a908087010c057815c817f087c56d404382ba19ac00d80f70122010c08082e10c3d010e021858904e20d8c048804f08720ea47e684890a6a120c05480c902ae1d0407e8f58815f04dc1a080bf0b0e034405784db009a013c00a83c321e1034605f858702360052057c0bf0b0e158c00d80af00fa286c0688657147102be0e680bf0b0e010c1b1801b01ee02440578014817f006c07b8141008604dc138834106c602440948147020e02fc0e68739015f130400482c30e8a032c05780fd00de018c6bd90bd01422e720a0c4a7094a05020a3c01b01ee08ac09886990d3e43ec0a0c66b175504a603e81d900360cd407b8a1b094a028487d86a30d421c4436d80d1052a09d42018a2281a3183c3358a38817f0f7c865820a808704dc138834106c6006c07b8091039619ac26d814b00c20e741058043065205cc03e827b1ada129c51c40618396160c19380c301a1010e0e5834107320e7410584c9155e42bc021835701fa364200dc09102c2006c1a68061017e04a40a08a9713ee01f41b0898d028e052e2c48682828f02443358b1115f208ec28a85630732132455785670bba36ea0a0c35f003504a6030801b02c20d7c0488140817f006c048835b15b9018604889f702c202441c68a4f013e096c06f838b227a1dc200dc09102c2006c588866b0122006c0ed80ef057e2c0425b870f0b4a1dac36886890e8e04a412c80bf00c104a6048801b162205840778395131a2a5c0bb8b0a803702440a38a97003602440ed8c3115f2169c12c8b010e1e02fc3a1871d138e1d9c2b1809907e21a7c21482c51389006e0488129149e051c54b833d160212dc05f85af00362be42c4814b0ece1a7c35c89c501320b147e6804e8297362454b4129812204a20a3c09102c20e340a383410296395c3b381db0e1e2c020a5c14702c202441ca898d160212dc0e58341071a04dc72b87670cce167c75f80c3059a03ba0a3c091149e04a661286a30d2a027c87f89f682270db47b5843307920af48134073899e05ec1278e2e806f17040a38037097e052a01bc073006e10742c4804f08720db489e81c321fa1c6c0ab4073806e1074207841f009e10e409b84c121f216040f6801c806f013c21c8113006e3d4c039826f025201bc1cb913c80e7044c01b8f53009e10e41b6815f097e01cc0ab80c50afe0c347e9871b055101ce1b681c300e61a148098566806f013c08983c508723f8c01b815501de0f0c2608137095616c40fd83ef03f20eac20684690621055601b804f0226412c260843907a6) (q (ReplayFast.packedGroup 6 0x163c00d41498292006a143c2cb00350a0e172801a84c71b4c00d425b8c0e006a12cc4fd003508fe2ca801a84773b6c00d42259fb2006a102cf51003507c625e801a83cf12a400d41df8cd2006a0edc4bf00350756337801a838f19b400d415982b2006a0d8c437003506ae262801a8347130c00d419f895a006a0cbc4ab0035030600d84ab0a520302072c4110035023607282ff008202320c9c4c70035060e24b842117f105de11f801a82eb07c400d416189ca10aa0aec1010a2103be0af880b0349037e0d181a918c6042200dc15d003603ba05fcfe301ad02be0378f6e812331bc35c40858892007402691111d3e0a6c2ac846a80f3151c2f185d703aa017a030c0850551002e2138485084a07bc1fa800b07d5010e0518a71013e24e200dc0910036038c0b081db0ce205dc1c6838b01be368483c401b82c201840218091015e05841c68061055a006c19a866b00f20c3405f8f270d421b6c3078294815f060c0574079855a407c03c8a9081bf006c4f4826500fa34046d740af81be02bc33c40df8122038c0578101058a037c0bb8da10b760e2c71640af82ea02bc04882c50c9a0b8468f417582c219ac0b0838d0122040416284cf05c202fc7134095812a098a00dc01b015d052e2559062827f0ffc0f3813d85f22962089c15f02261092098c5cb05f904563ac8f9905e5044e7a4855905b9041619882b6812b025424f40eb9ab237a200dc0f7003502be0b080ef02ba01864a388e300c219ac0ed805b06be24140bb895280c30e34471895b01d6099428c834303b6052c057806081d7256c33880eb11c60e34048890f0c1e254c161810502961abc1c5907e820b0c140ba838b21d903ae1c68091121e0cdc4a3893f022604140ed40df8716133c162810105c238ba06ec1b10d7e1a0206ace4f149630940e340d1895e1bea057c0af087d02fe2e082df12b628e402180d080c33324326868f012202fc077836300c20d04021890f0a32183c0e584db0dce065c467823b1d45018604880d51bce0d0c35c86a30d4e1c443b0806121ba29da05fc0910c9a037407580be815f10f421c80af01be0e34089c09101d6044c32680dd017f02fc0778cc90122010c48788e3128e0cdc307807d1896430434940eb81d6044e33585c105be0374021895a81d70244347864d01ba0d040e580ef0086136c487819707161c2206ec0910166379c15680eb1436238c06e8ead21f503ae156807d1afe27ec77490851ba211dc15d40df887a058206ec9d71436288c6228a38815f03742ee8439087a05840ae824b0d1e03ac0578091055a407c06f40eb868614641a08f9701860b3206ec43d01dd03564fb825b149d018612d8a23188a286a02ec0ed0c41011e02e804704b62974002895f06360174023825b00fa01841128a5b04f60c12030ca5b00f602f425d836100fa11245fb86270da6041c0c98731009d011e002895f00ba011c18d807b1406052446b405d808e00144af831b04ba098433d86ed0592274a023c3390636011c12e826103bd011e19c831b008e0ce418d825b01b9011e3348a0a800b0584002826101ce017409b824b01aa03ac0238329124a01842538e690e0a0caa02ac357169d011e07380eb039612fc02e824b008e044c03d811b2179011e002807d0952039c06a864d097e0174125807b0586046c85e86d300aa031408a82fd202a011c0d586970b2a06e41478dbc80c30dac189864900c103ae06a800504b60984073805d14ba0c1480f8a4700aa01ea06ac00504b6098406a833901bb19a453240d5800a099413080e700ba0dac09b824b039603545b18b6d033e2d7403e892b15d215a407b80eb01ba16e409e8b55013210ec07dc04b084903764958b5d15d215a407580f7097e0dac35186a10d2a1a6c098810702ae02e406280c301ba10ec27182fd04e2050c0278e61197a0a3c83d40dd889a0372075c5630b122d542dc8ead027d035607381cb00ba0dac09b824b0c8e0cec334828b06920c2473482870e2a163417485e9033a3dac0a68f3301d61dea002c0e700ba04dc12580fb000a03545018a0b0c8e235c10281cb0cd20a2c734830921760cfc2c689ff066a17a42dc80b90d3a0d3419986d4840b19a419c41df8cd2276a06ac00503be19a406a807a83bf099c07d80e704960ce41948a3b03960c24472859106aa0ad2002c0fb01ce0174125831b1456281c51c81cb04ce15c400240fb8c9a039c02e807b01f6058406ac25d01ce017416180c50236130412580d505fa186c03990bd0da60af43178115202a06ac2ca8ce1098e057a0d5c3d107620ea47e180d8822b12a43588eda80e7040403940d581ce017416180c3026e015419480d513a5015608d853f0586030c06284c1095242f408a8055057903ee16180c3018a046c2608a07140612a485e86d311ae18c480f82bd13de045402ac00d00aa03ec883419f9cd20d14644806180c20f7a073c07b0f8e093412c805d0496094408d82c3097e0dac25490bd0da6112403785370c5e01341ef80e681ab0d14606877480bb0174263816080bb058403d8347009e12f417d82830cd2017435780d51fc601942e4806908ea17e42a986551f91017614182fb097a013c1a3824b033e01fc7f1907d202a081401f81cb21f2414c02e8e791bd206ac0f181df0c72274a0cfc06300ca067c03485f8840b) (ReplayFast.packedGroup 6 0x6c40cb80171a82418c008853702b60dac064829e802f013c0ea80270432000488b82fb05fa09fc02b844107520eac01181df0c3a0eb4205801d0a6e0f1c040801708a610640ed8121053e029c18b80cd012d020688b80570882004c01c832d083100e617d80ed01d20abc0984027809e008c0008225224e08940d885eb035d008e193804f007202040138023000206c4077827302be0ea41d5840d083a00841958bd70a6e14ec1e381df222e015c30e82fb05fa0da414f808d20c2390412440ef807202040138023009e06c40af83ab083a17dc01081a701dd00e602781b1004e000401180810072057c20683ab03f609e405d819701e208b47a9853b034e150c22b847f03f2056a078c279008e069201cc1b107aa00e41104081864e0202057c3870365020601380010631009e02781b1079a14b41e9802700e213fc147815907160e3405780d680e3065c0384027809e0f4c2968023000206c40cb802700e3006476285770a95009e1e983cd0362009c89e90fc804f06c428084ff0a8e009c1e9828f00e20f3413c816107ee0f1404082fb00261444339816902010206020833904f20584129815b00eb046c17d407187ee0f347a980752096134c0408041067209e4038408180261444142867302820402011c001009e06c40cb8023010214b412b828f1d8a127424d80190a8e0af40788075034e1054085867281e30f34078838b071a0582078c2bd0a8e19ca040c3270046013c0d8815e80af060c0da8459035a333a011c197009e06c405580a904320eac1e9840d01c607c47a183c50536173a000c04f032e000404083ad101603c420680a9004607c41e285ce8047020440580f103ea013c0c380231b0e0a841d683ab00ae00040db811f205a048c0ea83970b7506de05483c7018e13a41be812385c20bea078c0811016013c1d581b1022e0f0c1e380f0822f065c00c82571f7103c6040804f030e008c1d682191eaa031c1d1880b1b0e0a5c1d681b1032e048c242906300260e2c078815b029e053408b80b48247202c1d18d87052e0eb41d48001182e102c19081f70b12048c00b84530353068c09d41238026048c1b182e08247065c0d480ed0246076c24f41a986fa056c2f3820b04a502060278187036202041e3907d02bd020602781b1030e020400c850b06b20892040c1970101061e0d881970a5a0f4c282801901030fd476283b70529008e01181870002013c0d8819702be015c1d583ad1b0e202c55c896d1872020424290631a82072400c83c709da06a41b38276835306c413680cb03c9061e02780230362057c02b873c823f00642708186822b0bec0f2402985360eac01440bb8176367c18681bd1cb902ee05d8dbd037236ba05dc1b71fe9020e1f3804e80e3094c03891048023065c14d8f55003200441fa8f7a806b114c09d402d83aa01ec01a802d009d01760ea815a806b07545ab81d503be2d7401a8923203e2b8402e8269009d01760ea892303be2d745a683dd0142145452d8563001e039c500807d012100d60ea899b03aa077c5ae8149124500b60ef802d176a077c01683550892252c2d186ef0d3e18945cd8edf01e60b6410a80990e262a0a016c3310356068c0ef819306aa0dd437786f10eb21a6c01a8449050e00b417489390ac6128c08a90dd1eea073c4858609047e117c46e80f300fa0a4c6d98099020e190c10780530be2370a016c193005a0cc41aa83750dde00d414381d5000a0bfa01ac193005a06ac198835506ea1bbc34f81a303aa250c6128625203e129c89789c507c600d453d8b9515fa026407986090ac60bbc1459063044a320c2138485003e09441fa84710a9e0f141e18f8105120062016c33106aa0dd437681a300ba04d44038167089200b44a1405d86aa0cc41ba86ef04de0a1c464402583e200941ed846f08ea056402e402583e20094237847508a2056418380d6804b0aa40f8802508e604e413e82dc804b05641e283d3004a079c7ae9106804b05641e2802503aa06a429683d3038e0cec7ae8fdb023e3d7c00b833f015a16dc04183510bca058426b80ba867f4134112433b82b216f405a42c9889e0b220f0c19f038e1c6413c413d841a078409e4337885a3842199c12f1b750a6614c8100865b076c0ad432b803a0b2218dc29b02750c4628681df1e990c2686685fc85ff0de437787590dda3b441aa894305fe11ec39485750cc90bfe200804e85e7129c2528b9a85d324e426f894a801f0db40e5826d213233e400782c31c9108ee30c80f304750b960a2824f838e056a104c1db02ad05ee23084d880d703340bd834106ca01ac13581cb0a920824832901a8413072c1358365005e4194365417b8682033413581cb0c0608240c4834104d6072c10480010732158c1b28c59005d02ee08080bb02f6093c6ff417184f205c413b42e183ae056a09ec0eb02790b7e1d58224853f0bf414f82fa85bb112489a42cd8736098a165c6411bdd0b2600c80210ea906160f884950aba0614238413b832e04ec78742c58a0e3d32029c2b700a6098a077c24d01dd006e32a8f428017002c00d4027804e006a0a5c14b00350af61dd801a8227044c00d4115822a006a15dc35300350ade8a9801a856b0fac00d42ad9ffa006a044c08900350aa6188801a828f051c00d422d845a006a14acf4900350a3e7f9801a8517))) (q (q (ReplayFast.packedGroup 6 0x64648814d026e0db411482eb0c5e064c2fd8cbd0be2077c038834b05723444012822705822752034c5d70be20104001836d03b6013c2a28241029a10242fc807a80cb02cc2f185f103260364018813c8083000c1b6820903260104731803100ca043c83e85f100060db410481930bae178c1218e07027901060c9800306da082404180691c0e0102034c5d71a2a000a02ec5f1024900ce0c985d4803b021c10c806907863f8c00e822480431254164400985f60dac14f400380ba05640278003015e01740c981df01ce4514016800913ba27b475e89e503fa2782004c4f91b121dbc34685a31416280c0fe89fe8007013c03e80af00ba039c03c8c2d0dde1bcc34f87590d8e01ec004901f0d7227146128e4f050e026c04e80f301ea182432181bf038205940b980330d66000c0c8818f153a29042e68a94801301ec03c8c2d0dda3b440ef80210c5a00b46c48ad100122a8a044ced106aa12dc333816701c101e603e80af00ba077c07380890ed61a540c9802d189601e2048c7590d3e393c30580d4811301f4057805d0326077c073802d1b1201e65598aab03fa2a9c05080908013064c02e81db03ce0dac09b84490076046c16182a5056a18c4166806f00121d14065808901260a6c03c83af02bd02be02e80af06d602ec07383790dda3b4403d811b0042189c23a80b1034e0a7a058c2ed034e11d2057c0bb00ba039c1bc86ed1da202c405789008163017405d82fb00f6064c07381db00760304058807d20fe013c2f8851b1b7a41643218dbe8163017407381df11ce02c446a40c180ba076c01d819321ca053406b85f11f0d02ee02e81db0326235c47d807d124a02ec17d80df0e3e244c111818d007618da05dc05d124a23ec46b807b054a18bc016800109f2248201dc1e7089200ea058c105005902be6c4802c8083064c2eb9037008102b600c910d1c8e39142e18e42808b011439940a7825638f204bc2c302b2029a046c0b3227a07c40128e55089205d407c816d07860c6a040c19720c6109c1b882310c6207ba038cdf91016020a035c3130c8901060168e9b066e3a8201ac32f00e1009e0168b5a804b01048a180ac804711ac7ab40218b2600b2008c1f1046d000600080210046009404681b102ea020c0848503075a193c2a587f5004e020428d806b01ba0bec04b880b006a0044066817b043900d617d81db06d60a7c0648111023600d204bc2fb032e056c1b581d702a20a7a046c1930042000408480250aa101ae17e818902c1009600081930042020c084802500d614ac2f180e304b20394898848480d7064c0849035010500960108001032604242a280830a06005c206832b075a05d401181df0bae17c488a811f004a0bf40b0914b01ad009600c801d032e175c0d18561023e1d4489a9060804707540718097004200040d88083075a0234281802302b20e2c1c6900d0c9e1fd40b0880b00d63e5c2918024812f02340ea8550811b008400081768103009c17d82fd130209dc13c81cb06d209fc2228672804f008403e81b11b75008601080270d5e076c040815706d6318c185831502b227ec04380390002025c0ef808d05f60f941d48fb5042e361c2cd4097804e076c04380210d5e02040ab836b061600e44fd8159000209dc105809707ca0ea47da80a785f60c7a04bc0970a0213fc33b8672812f008c07140818072021c01380210d5e3d141d68e63044a1764032907d029e056400083e500ce0204105867305c619740988e82811b00e4018806680e30cf45b6402781c600e400080270062021c033807109fe0b7c29a8e63056901c6011900d1cc6401414a40678a8a151c0384027804200e4000808707ca14f40ad83a9071607541c685bb1a221abc7a2815509e2087a010c021010e00e4000802703b60db403381590576055c7a283ad07ca0206212810f20ca1c9c0b840678042021c01c90810e5e0eb43a48067021e025a033c039010e1cbc1d6800107c9009e0ad838d0043019c013803f010e1bac03f872f00ca01ec12183ab0042000423a81d306d23ca2033c365004e00fc00086eb00fe1cbc0ea806503a611d407140278072021c00083e5007200c401340398362021a013c039004e019c12181bb0a5e0da40bc4067a1020a5424a83f5003214ac07280e2807313fc21290811fc6019c12180870a8e0302013c0210181008e80684748023090c1b48241063a074478480a68003013c04083ab0046004401380010362065c01c8019022e0fd4213855b04320ea418c8279017606c40cb84270ac606641d5829b011a412c0c0845720ba0682046c21901e100e602780810432008c0088027000214ec88b80af009e02040118011004e0864000853b222e015c1e383ad018e0f0c29b8533011a02c40d183a90832196401c8452816306c40cb9063002603c488b8057041a142413b815b05e2348c17a408d802219ca040c04f004600440138001044a020429d83c7011a123404bc38d20761644339408d8362057c1c582250ce6197432c9015026102060278023044a0044013800106fe095c040903b0be61232040cf53209606c410284d30ce60e3405840278a5a0f4c19f40118046013c0d8801107a6043a008c023009e009c1d58017078614ec0084017832e00641fa876c8023013c0ea80270432000488b82fb08820ea41d58023075a) (ReplayFast.packedGroup 6 0x8c01089430052008401783050ada0a8c326805b002a1d5c0278f990ca2153449c405b9da21aa47e28779002a041c3138262805f05140ad8021004600bc1ae88fe805f09ac0108023077e245c36788dd00b61504132851280530b94014402b8ab20352014c0810042071c4a5402180520084172802b1506027c00a844901ba289c34890fe805700a4010802f00620f740158086805f00840148c1f186229c4015c065009d00a601082e5005a29ec60f8bb480433994172802f05e602fc0108365039609ac62483bf1aba2cb434e86cf17e62c12010c029020a0082014c105010e00ac01440bf804e2d346188b5c805f0a740e3802f0042040c071402f838e013c0d8838b071a0e0c082802f038e05141df8c4920222cb40cd819d038a166473080be820b0d745668ac702922b12081c149005903fe23481a9003d034e0978dd301a637f2003c6470101000e00180068077068c01d40ad834602b207dc00303c100d6001803481f3000c0b840f580060612079c00302d503c60018280812b068c04a40ef8006081a076c0030d7503ae001832281d3000c1fc40e7834607e2072c003182503860d1841a81bf000c0ca40dd8346201a06dc003113d03560018596819b000c48e40cb80062cf2063c00316c103160018a868187000c59840c180062f2205dc00312a102c60018bc0815f000c4cf40a580062ac204ec00303e5026e0d1849e8127000c494408d80062572045c0030b75021e0018430810b000c5b64081800619ca03fc7231b8d01e60468ee680e702ac0548013003e35c2038c01302a6022c0a5406d823a35c2035c647056101a60d186e480cf0dac104406183be0182005c197001501960d881fc80bf000c834405d8006070a02dc003021500e601c874880b3000c1944057833e13d202ac003207501460f39110809b065c762404b8006152a022c00313f901060018a3a807f000c472403d8006282201bc003145900b60168bb2806300b45404029805a2b2a011c02d129100860168bbe803b000c13c4019800609da00bc1b10d69003e25b85a503d242dc46280b9001e0d6c48982c300f5003e02d88d6801b248c344876b1e3a4354313871f118a01ec15289248013164412d4007814a3bba001c1d502b6076c09b8019009e000c0c9800904da001c67e858901f60bbc24485b307be00dc054822101920eac20d8021002d001e0018009039609b40d5836d03be00640278193000e04240af81291ed60f14006800f00960bf40bf80310205003600181cb04da0db40ed81370ba601342bc824519620c2403640078006072c136836d03b604dc5578997001a41f403f81291ed608340358007048e437c026401780060db400b4009801201ea00bc209018a00347a98f570b09003600c804f0326419c084400980060db40ed81df0032013c0c9800913f634ac01d8059001a0bec00b8521003a08240fc84cb0a7a1d241e185d30bd632c424685e500e5007600c804f0006064c0a68f450a7a00fc82582250ba617ac1214017809e003417d80091a5606ac00c80030326005c0a681191e8a41f429e803f209611a400e85d30bbe04f200ec36d03b604dc124816f061e0c9404a401785f627ec0ed803b00b234ac0018019032607e4265803f007a0074075859b142d003600481db007634ac0d581df0032013c0c982c302361cbc29e8017001900762f58005063d005e397803f0326108c3a4801d03de0b14036400d8012046c4fd81db00760164695800d000a0b1c383400d80120b0c05c81db007601dc0ef824b058e036c34a86f306f20152004c1ab00060db409b81df0032013c0c98f430212057c1e28017016600a4161811b018600c417e800d00820024011822f058e1d2c14c8bd5025a3042011c0190326057c188802904fe02cc084800306da04dc07f80230626015c1c086bc8083013c0c9801902120f140af811b00060b0c06182fd001a08cc16d85b11f6a011c12940318586030c08d819302be042409b82bf05a601b41388143046608f42fb8085206500a605980190326057c405810905f6412c88b81e31bd61d941e782ca802f00640c9815f1016013c08483c51e86076c09b81df00060eac01483ad0752062c010813b0836007c0098081002e0a2417d904b01e6445c06c824b00621bbc1bc8a0280631a7c46f82150e6900660278003032615142a3829b00320f4c1ed803100de05f479d81f103be17c42eb85e30042056c1b68041209632c4799831d061e06ac04a8037022501060018369003200c40be804f0a8e15142f180210be207c40378f3b07b60f4c14d8193023606ac239849f0c5e019c07f84d30272017c028813c8063013c00c83db0006064c0ad836d041216d4161904b00b900660ad804f0a8e151414d8003032604dc02085f10bc6006417d82fd1cd201c40228005061a019439780310e923a4c6f1813f1d1d01962f88041032600140a68702808b064c8408e41010500662f185f1000601040628019008a01a483e806480d3010400180c50032011403485e30be204dc0c980830bc201961068064808b064c84090af008a020a02fd0811fd204e200cc003008201a411c8c910bc6175c2f8836d03b604dc02785470a8a064c0cb90ab029a006411482eb00be01e407d9081081a020a03cc04f0a8e15142f185d70006010403482392156)) (q (ReplayFast.packedGroup 6 0x1a001c001071a064c1c58003000a0024071800701ae118c03782b6800f00041c681930716000c003400980020e340c9838b0006071c0278015000e04741e282b6800f02fc002c0e300760084137800382b20006004815b0002000c002800700160e9c3768ed106aa0774079400b811a008c19884b71d12448418080cc800b01ec000803b00060024000815b000e191c09b81e70892026c002830504ba0de43768ed1001a3ef400580a300860774043400b80060c1412e815b0d1602e4161819300150036028802a800b064c00081e70012056c22483490c8e04dc04d800d023600142ea400d801200040058fbd011e18a408a400b82b60bdc19985d51c52053408681e48013056c09b8001009e020403d803b0022002a002c44903ce001413182d5059e0252002c2d705a20252000c0810006001400080079242024c491800d001d001600180bb06aa0e9c3768ed100090006001892500f6001c227800100120e9c37683551da21c3c50f4009800600fa003c9810c8e067c001809b000e30b41d3803e800f01ec0ad80030dda3b44004802306aa001c77040098dda3b4400183550009001e313862d03de046c27540058e1e250a001c07b009e056c00380750012056c0018193000a1c0a004c01302b6000c00483d9000a029c7124009800e056c001800901020ad423a844f000a0bec55780670c621c1c031801f20fa03c2003c15b000600640a681190236001c0c980168033056c002800300660c7c009c03b1a21001e0c980d68007020400c80030caa00a2001c00700320024040819302b6191c0018f871f92196c32c8013078607b402985a8802717ec82c84e706d63c0c031821320fa0b9c18e82110039001e00c80090102191c0cf8007002626040c981a102be3d0c02482dd013603d4866862909ba13341d9812d0159004e00c819300120204003824f058601a4045821b002601fa00cc0810036064c127811b029a009400c8109079e104c7c3863f0c820bdc6e18eb50556034a00cc24f029a053c08d811920fa00747a28019069214f40e580e52096037c12440258102093c0a6801d057a405c0a7805f01f1007e050809f05f21b0a00dc19301020024059820103fe0a0c8578647049e04dc08d814f200217fc30c861700ae2abc02e401381d208d4075400980120154040804f002600ec0d880090036007c0238d110e5e0c7c1d6803905f607b4030401f80360204009803b049e0024034824d1a22025a00dc081009e004c0d8824f0232053408d80179fc60bec329401381020024027800b0362093c003801300aa36c4381812f029a389401280b48027099c12f8a5c801701e400b4009809e02042c883c10692191c00381b1049e260400480110016089429a804d051e02a4055801f03de0ad40f685fb078a058c31a815d00e1002e4c081b1075a0f8400580a901c2007c22880e7011600642be4011869200240d8824f0b220f043238011075a002c07091350025002e005814b003d004e1d583ad036202a4070801f08a2113c00d813900e615bc31a40118362093c2c883c10c8e089402680830e16057c05480ab078a03fc0b182bd002604041448622801306c40174007800e00240138011018211e4062401183b2002401a80070266030402c84a706f21bb4377869f0eb216e45258f750c161834044802c8013001c0638009000e00c401080ed013a067c13781370b460d5415380b10dda189420b847b1da2021c04c90c3009e0f042c8828b0c5a089431180c3075a0042018c009000e0d5431280870782184c0184009800e009c1978009013a031428e847b094a448404380b10c4e13dc018c001006d002600480c4804f031c003c0070101002604f825d0565001e013809d01ee013c003832f001200f404384a50142381431290cf0a3a1a8c350830304c21c4436d8291006209d4201403d802e02641aa8416802f0ea40d8875e8013009c0ad801706d6013c01e808703620ea42c884e3001214d41fb82ad019203f410481270e8100f60ad8027013a001c2528005219d009e00b815b009e001c040806b0326009c30c81eb0ab60ea430a86f901a209548354017800e009c0278007065e00f47d086ef0d3e038c00b8080807b013c032803d0196149403d403d809e001c04e901f007a06c41d4804101960734000804480830d3c14684170dde026436c86fd01a100f600380278916021a003c04f000e01941d48085039a000401e400781c602040108087000e02bc09b81e70892026c1f880410d421b6c35187110d3a3b4405084a500963ef404e833501ee009c2018d89073e029411f836d0c12196c87480948097158c2038146808334f487d8dc1010a08ec04e4021828a056c02781c70096016c010806d010e09ec03e80410042012c036808700b60cf41b08e9880db012c02d8021017a04d41fe836104062ffc2d685ab0d5601b419e83a5012101b601080bd01c60e341c58bf70c4e42240d88077038e012c0a280cb00da02fe06c8fbf01ad01de010805b00ee09ec07181c70076008402d82030d5602f45ff85ab0b5a012c06d80910181016e02580bf00b6024a05fc0210096080c35486ed185a00fa02dc021028a012c07780bd211203341b48bff0b3e0d8425c803f0a3e0c1436785988097033c010402f8752155c01d805c805303ec02540218042) (ReplayFast.packedGroup 0 0x838b0326000c0028001071a04e411580d702b2429a001c003016e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26996 : (runProg 6 (evenMask 217) (s26996,get4 s26996 0) p26996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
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
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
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
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h44 h60 h63 h64 h72 h76 h78 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2242 44)
  have u43 := (R u60 (R u44 (R u12 Z2252 12) 44) 60)
  have u42 := (R u60 (R u44 (R u12 Z2258 12) 44) 60)
  have u48 := (R u60 (R u44 (R u12 Z2261 12) 44) 60)
  have u36 := (R u60 (R u44 (R u12 Z2262 12) 44) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s26996 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4351 u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1137,(R (R Z5365 u84 84) u103 103),Z1137,Z1137⟩,⟨(R Z1945 u40 40),Z6016,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2933 113),(R Z7057 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4614,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1286 93),(R Z5484 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6250 u28 28),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3320,Z7625,Z3320,Z3320⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z5108 u42 42) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1470 29),(R (R Z5627 u48 48) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2550 113),Z6486,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3639⟩,⟨⟨Z928,(R Z5229 u43 43),Z928,Z928⟩,⟨(R u80 Z1640 80),(R (R (R Z5768 u36 36) u42 42) u43 43),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2772,(R Z6720 u28 28),Z2772,Z2772⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4442 u42 42),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,(R (R (R Z5391 u43 43) u84 84) u103 103),Z1167,Z1167⟩,⟨Z1971,(R Z6060 u28 28),Z1971,Z1971⟩,⟨(R Z2995 u124 124),(R Z7207 u40 40),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4659 u42 42),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1344,(R Z5527 u48 48),Z1344,Z1344⟩,⟨Z2329,(R Z6370 u40 40),Z2329,Z2329⟩,⟨Z3454,(R (R Z7708 u28 28) u40 40),Z3454,Z3454⟩⟩,⟨⟨(R Z560 u76 76),(R Z5139 u78 78),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1495 93),(R Z5668 u36 36),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2588 49),Z6536,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3738⟩,⟨⟨(R Z983 u84 84),(R Z5268 u36 36),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5800 u42 42),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2791,(R Z6798 u40 40),Z2791,Z2791⟩,(R (R Z4167 u43 43) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4522 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1196,(R Z5424 u42 42),Z1196,Z1196⟩,⟨(R (R Z2079 u72 72) u103 103),Z6106,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z7347 u28 28),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z320,Z4715,Z320,Z320⟩,⟨Z1380,(R Z5553 u43 43),Z1380,Z1380⟩,⟨(R u109 Z2421 109),Z6410,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3505⟩,⟨⟨(R Z694 u16 16),(R Z5161 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5709 u36 36) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u60 Z2646 60),Z6586,(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3817⟩,⟨⟨(R Z1015 u28 28),(R Z5299 u43 43),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R (R Z1789 u36 36) u43 43),(R (R Z5839 u42 42) u43 43),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2840,(R Z6837 u28 28),Z2840,Z2840⟩,(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4567 u36 36) u43 43),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u8 Z1218 8),(R Z5459 u48 48),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2186 u108 108),Z6184,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7523 u40 40),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R Z5082 u43 43) u78 78) u84 84),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1402,(R Z5600 u103 103),Z1402,Z1402⟩,⟨(R u113 Z2517 113),(R Z6449 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3575⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z5194 u84 84),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5734 u42 42),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2731,Z6664,Z2731,Z2731⟩,Z3879⟩,⟨⟨Z1108,(R Z5331 u84 84),Z1108,Z1108⟩,⟨Z1860,Z5978,Z1860,Z1860⟩,⟨Z2876,(R Z6971 u28 28),Z2876,Z2876⟩,(R (R Z4296 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4362,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1142,(R Z5369 u84 84),Z1142,Z1142⟩,⟨Z1954,Z6024,Z1954,Z1954⟩,⟨Z2946,Z7095,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4626 u43 43) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),(R (R Z5494 u43 43) u48 48),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2316 109),Z6274,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3335,(R Z7639 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z5117 u36 36) u78 78),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5634 u42 42),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2554 113),(R Z6500 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3649⟩,⟨⟨(R Z933 u84 84),(R Z5240 u42 42),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u128 Z1650 128),(R (R (R Z5774 u36 36) u43 43) u48 48),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2776,Z6736,Z2776,Z2776⟩,(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4452 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1172,(R (R (R Z5397 u42 42) u43 43) u84 84),Z1172,Z1172⟩,⟨Z1975,(R Z6070 u40 40),Z1975,Z1975⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7240 u28 28) u40 40),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z283,(R Z4668 u42 42),Z283,Z283⟩,⟨Z1348,(R Z5534 u103 103),Z1348,Z1348⟩,⟨(R u109 Z2356 109),Z6382,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3460,(R Z7721 u28 28),Z3460,Z3460⟩⟩,⟨⟨(R u12 Z567 12),(R Z5144 u78 78),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1499 93),(R (R Z5681 u43 43) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2602 113),Z6548,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3765⟩,⟨⟨Z988,(R (R Z5272 u36 36) u48 48),Z988,Z988⟩,⟨Z1749,(R Z5807 u48 48),Z1749,Z1749⟩,⟨Z2797,(R Z6807 u28 28),Z2797,Z2797⟩,(R Z4174 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4531 u43 43),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1200,(R Z5433 u36 36),Z1200,Z1200⟩,⟨(R u109 Z2110 109),Z6122,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7390,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5065 u78 78) u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1384 u28 28),(R (R Z5561 u48 48) u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u49 Z2505 49),(R Z6418 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3527⟩,⟨⟨(R Z747 u16 16),(R (R Z5168 u78 78) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1535 93),(R Z5713 u36 36),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2675 u124 124),(R Z6606 u40 40),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3830⟩,⟨⟨(R u29 Z1057 29),Z5308,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1812 u103 103),(R Z5848 u42 42),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2853,(R Z6861 u40 40),Z2853,Z2853⟩,(R Z4236 u48 48)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4576 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1223,(R (R Z5465 u36 36) u103 103),Z1223,Z1223⟩,⟨Z2230,Z6194,Z2230,Z2230⟩,⟨(R u128 Z3304 128),(R Z7542 u40 40),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5090 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,Z5606,Z1408,Z1408⟩,⟨Z2522,Z6458,Z2522,Z2522⟩,Z3596⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5200 u84 84) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5743 u48 48),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2745,Z6678,Z2745,Z2745⟩,Z3883⟩,⟨⟨Z1116,(R (R Z5335 u48 48) u84 84),Z1116,Z1116⟩,⟨Z1867,(R Z5986 u28 28),Z1867,Z1867⟩,⟨(R u128 Z2880 128),(R (R Z6984 u28 28) u40 40),(R u128 Z2880 128),(R u128 Z2880 128)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4390 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,(R (R (R Z5377 u36 36) u48 48) u84 84),Z1146,Z1146⟩,⟨Z1962,Z6040,Z1962,Z1962⟩,⟨Z2978,(R (R Z7120 u28 28) u40 40),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z232 65),(R Z4634 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1328 u28 28),(R Z5501 u48 48),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2320 109),Z6354,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3392,(R Z7661 u40 40),Z3392,Z3392⟩⟩,⟨⟨Z550,(R Z5123 u78 78),Z550,Z550⟩,⟨(R u93 Z1487 93),(R Z5645 u48 48),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2558 113),(R Z6514 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3675⟩,⟨⟨Z944,(R Z5248 u36 36),Z944,Z944⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5781 u36 36) u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2780,(R Z6753 u28 28),Z2780,Z2780⟩,(R Z4155 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4496 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1179,(R (R (R Z5403 u43 43) u48 48) u84 84),Z1179,Z1179⟩,⟨(R Z1999 u40 40),Z6082,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3045,(R Z7246 u28 28),Z3045,Z3045⟩⟩,⟨⟨(R Z296 u72 72),(R Z4687 u43 43),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1353,Z5538,Z1353,Z1353⟩,⟨(R u109 Z2361 109),Z6390,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3465,(R Z7803 u40 40),Z3465,Z3465⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R Z5151 u36 36) u43 43) u78 78),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1504 29),(R Z5689 u42 42),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2612 113),Z6556,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3793⟩,⟨⟨Z995,Z5281,Z995,Z995⟩,⟨Z1753,(R (R (R Z5818 u42 42) u48 48) u103 103),Z1753,Z1753⟩,⟨Z2817,(R Z6821 u40 40),Z2817,Z2817⟩,(R Z4190 u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4546,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u8 Z1207 8),(R Z5444 u36 36),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u109 Z2122 109),(R Z6138 u40 40),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7498,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z352 u103 103),(R Z5069 u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1390,(R Z5570 u42 42),Z1390,Z1390⟩,⟨(R u113 Z2509 113),Z6430,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3540⟩,⟨⟨(R u80 Z757 80),(R (R Z5174 u42 42) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1555 29),(R Z5719 u43 43),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6614 u40 40),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3861⟩,⟨⟨(R u93 Z1082 93),(R Z5318 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1845,(R Z5864 u48 48),Z1845,Z1845⟩,⟨Z2867,Z6905,Z2867,Z2867⟩,(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4590 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1242,(R Z5473 u103 103),Z1242,Z1242⟩,⟨(R Z2237 u108 108),(R Z6204 u40 40),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u128 (R (R Z3311 u124 124) u127 127) 128),(R Z7567 u28 28),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩,⟨⟨Z455,(R (R Z5095 u42 42) u78 78),Z455,Z455⟩,⟨Z1412,(R (R Z5612 u36 36) u48 48),Z1412,Z1412⟩,⟨(R u49 Z2526 49),Z6470,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5206 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5754 u36 36) u42 42),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2754,Z6690,Z2754,Z2754⟩,(R Z3946 u42 42)⟩,⟨⟨Z1122,(R (R Z5342 u36 36) u84 84),Z1122,Z1122⟩,⟨Z1871,Z5996,Z1871,Z1871⟩,⟨(R u128 Z2884 128),(R Z7011 u40 40),(R u128 Z2884 128),(R u128 Z2884 128)⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4404 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1154,(R (R Z5384 u43 43) u84 84),Z1154,Z1154⟩,⟨Z1967,Z6052,Z1967,Z1967⟩,⟨Z2991,Z7165,Z2991,Z2991⟩⟩,⟨⟨Z247,(R (R Z4651 u42 42) u43 43),Z247,Z247⟩,⟨Z1336,Z5521,Z1336,Z1336⟩,⟨(R u109 Z2324 109),Z6362,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3433,(R (R Z7689 u28 28) u40 40),Z3433,Z3433⟩⟩,⟨⟨Z556,(R (R Z5132 u43 43) u78 78),Z556,Z556⟩,⟨(R u93 Z1491 93),(R (R Z5664 u36 36) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2578 49),(R Z6524 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3684⟩,⟨⟨Z962,(R Z5258 u36 36),Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5791 u48 48) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2784,(R Z6771 u40 40),Z2784,Z2784⟩,(R (R Z4162 u42 42) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4514 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1186,(R (R Z5410 u48 48) u84 84),Z1186,Z1186⟩,⟨Z2068,Z6090,Z2068,Z2068⟩,⟨(R Z3049 u124 124),(R Z7321 u28 28),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z300,(R Z4702 u48 48),Z300,Z300⟩,⟨Z1357,(R (R Z5545 u36 36) u43 43),Z1357,Z1357⟩,⟨(R u45 Z2397 45),Z6402,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3495,(R Z7810 u40 40),Z3495,Z3495⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5157 u78 78) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R Z5698 u48 48),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2616 113),(R Z6572 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3800⟩,⟨⟨Z1002,(R (R Z5292 u42 42) u43 43),Z1002,Z1002⟩,⟨Z1762,(R (R Z5826 u43 43) u103 103),Z1762,Z1762⟩,⟨(R Z2836 u103 103),(R Z6830 u28 28),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4211⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4559 u36 36) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u8 Z1211 8),Z5455,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2182,Z6154,Z2182,Z2182⟩,⟨(R u128 Z3195 128),Z7509,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u8 Z365 8),(R (R (R Z5078 u36 36) u78 78) u84 84),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1394,(R Z5577 u48 48),Z1394,Z1394⟩,⟨(R u113 Z2513 113),Z6438,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3564⟩,⟨⟨(R u80 Z813 80),(R (R Z5183 u48 48) u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1565 29),(R (R Z5726 u43 43) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2713 113),Z6654,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3874⟩,⟨⟨Z1095,(R Z5323 u84 84),Z1095,Z1095⟩,⟨Z1851,Z5964,Z1851,Z1851⟩,⟨Z2872,Z6947,Z2872,Z2872⟩,(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R Z4596 u42 42),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5479,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2241,Z6216,Z2241,Z2241⟩,⟨(R u128 (R (R Z3315 u124 124) u127 127) 128),(R (R Z7580 u28 28) u40 40),(R u128 (R (R Z3315 u124 124) u127 127) 128),(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩,⟨⟨Z495,(R Z5100 u78 78),Z495,Z495⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5620 u48 48),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2530 49),Z6478,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3620⟩,⟨⟨Z907,(R Z5216 u43 43),Z907,Z907⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z5762 u36 36) u43 43) u103 103),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2764,Z6704,Z2764,Z2764⟩,(R Z4130 u78 78)⟩,⟨⟨Z1132,(R Z5348 u84 84),Z1132,Z1132⟩,⟨(R u109 Z1917 109),Z6008,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2895 49),Z7029,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4345 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4352 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1138,(R (R Z5366 u42 42) u84 84),Z1138,Z1138⟩,⟨(R Z1946 u40 40),Z6018,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2934 113),Z7082,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4615,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1287 93),(R Z5486 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2313 109),Z6254,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3325,(R (R Z7635 u28 28) u40 40),Z3325,Z3325⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z5109 u43 43) u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1473 29),(R Z5628 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2551 113),Z6488,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3641⟩,⟨⟨(R Z930 u84 84),(R Z5230 u48 48),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R (R Z5769 u36 36) u42 42) u48 48),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨Z2773,(R Z6723 u40 40),Z2773,Z2773⟩,(R Z4139 u78 78)⟩⟩,⟨⟨⟨Z35,(R Z4446 u43 43),Z35,Z35⟩,⟨Z1169,(R (R (R Z5392 u48 48) u84 84) u103 103),Z1169,Z1169⟩,⟨Z1972,Z6062,Z1972,Z1972⟩,⟨(R Z2996 u124 124),(R Z7227 u28 28),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4660 u42 42),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1345,Z5530,Z1345,Z1345⟩,⟨(R u45 Z2337 45),(R Z6372 u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3455,(R (R Z7709 u28 28) u40 40),Z3455,Z3455⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z5140 u78 78) u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1496 93),(R Z5670 u36 36),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2589 49),(R Z6538 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3741⟩,⟨⟨(R Z984 u84 84),(R (R Z5269 u36 36) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R Z5802 u43 43) u48 48),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2794,Z6800,Z2794,Z2794⟩,(R (R Z4170 u48 48) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4523 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1197,(R Z5425 u43 43),Z1197,Z1197⟩,⟨(R (R Z2080 u72 72) u103 103),Z6114,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z7371 u40 40),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z340,(R Z5058 u78 78),Z340,Z340⟩,⟨(R Z1381 u28 28),(R Z5554 u48 48),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6412,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3506⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5165 u42 42) u78 78) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1530 93),(R (R Z5710 u36 36) u42 42),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2651 u36 36),Z6588,(R Z2651 u36 36),(R Z2651 u36 36)⟩,Z3826⟩,⟨⟨Z1042,(R Z5301 u43 43),Z1042,Z1042⟩,⟨Z1799,(R (R Z5841 u42 42) u43 43),Z1799,Z1799⟩,⟨Z2841,(R Z6857 u40 40),Z2841,Z2841⟩,(R Z4227 u42 42)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4571 u36 36) u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1219,Z5460,Z1219,Z1219⟩,⟨Z2187,Z6186,Z2187,Z2187⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7531 u40 40),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R Z5083 u48 48) u78 78) u84 84),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1404,(R Z5601 u42 42),Z1404,Z1404⟩,⟨(R u113 Z2518 113),(R Z6450 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3579⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5196 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5736 u42 42),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2734,Z6668,Z2734,Z2734⟩,Z3880⟩,⟨⟨Z1111,(R (R Z5332 u84 84) u103 103),Z1111,Z1111⟩,⟨Z1863,Z5980,Z1863,Z1863⟩,⟨(R u128 Z2877 128),(R Z6974 u40 40),(R u128 Z2877 128),(R u128 Z2877 128)⟩,(R Z4299 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4364,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1143,(R Z5371 u84 84),Z1143,Z1143⟩,⟨Z1956,Z6030,Z1956,Z1956⟩,⟨(R u60 Z2947 60),(R Z7107 u28 28),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4627 u43 43) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,(R Z5495 u43 43),Z1304,Z1304⟩,⟨(R u109 Z2317 109),Z6284,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3337,(R Z7640 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z5119 u78 78) u103 103),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1484 93),(R (R Z5638 u43 43) u48 48),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2555 113),(R (R Z6504 u28 28) u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3651⟩,⟨⟨Z936,(R Z5241 u43 43),Z936,Z936⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5775 u36 36) u43 43),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2777,(R Z6737 u28 28),Z2777,Z2777⟩,(R Z4147 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4462,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1173,(R (R (R Z5398 u42 42) u48 48) u84 84),Z1173,Z1173⟩,⟨Z1976,(R Z6072 u40 40),Z1976,Z1976⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7242 u28 28),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z292,(R (R Z4675 u43 43) u48 48),Z292,Z292⟩,⟨Z1349,(R Z5535 u42 42),Z1349,Z1349⟩,⟨(R u109 Z2357 109),Z6384,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3462,(R Z7725 u28 28),Z3462,Z3462⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z5146 u78 78),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1501 29),(R (R Z5682 u48 48) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2603 113),Z6550,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3767⟩,⟨⟨Z990,(R Z5273 u36 36),Z990,Z990⟩,⟨Z1750,(R Z5809 u48 48),Z1750,Z1750⟩,⟨(R u63 Z2801 63),Z6812,(R u63 Z2801 63),(R u63 Z2801 63)⟩,(R Z4175 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4535 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1201,Z5434,Z1201,Z1201⟩,⟨(R u109 Z2115 109),Z6130,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7489,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5066 u42 42) u78 78),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1385 u28 28),(R Z5562 u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u113 Z2506 113),(R Z6420 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3528⟩,⟨⟨(R Z748 u16 16),(R (R Z5170 u78 78) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1552 u78 78),(R Z5715 u36 36),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6608 u40 40),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3831⟩,⟨⟨(R u93 Z1070 93),(R Z5313 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1813 u103 103),(R (R Z5853 u43 43) u48 48),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6876,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,Z4239⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4582 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1229,(R (R Z5466 u36 36) u42 42),Z1229,Z1229⟩,⟨Z2232,Z6196,Z2232,Z2232⟩,⟨(R u128 Z3305 128),(R Z7543 u40 40),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5091 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,(R (R Z5609 u36 36) u103 103),Z1409,Z1409⟩,⟨(R u49 Z2523 49),Z6460,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5201 u42 42) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5745 u48 48),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2748,Z6680,Z2748,Z2748⟩,Z3884⟩,⟨⟨Z1118,(R Z5336 u84 84),Z1118,Z1118⟩,⟨(R Z1868 u108 108),(R Z5988 u28 28),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u128 Z2881 128),(R Z6986 u28 28),(R u128 Z2881 128),(R u128 Z2881 128)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4397 u43 43),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1147,(R (R Z5378 u36 36) u84 84),Z1147,Z1147⟩,⟨Z1963,Z6046,Z1963,Z1963⟩,⟨Z2979,(R Z7124 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z233 65),(R Z4635 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1330 u28 28),(R Z5511 u36 36),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2321 109),Z6356,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3393,(R Z7662 u40 40),Z3393,Z3393⟩⟩,⟨⟨Z551,(R Z5127 u78 78),Z551,Z551⟩,⟨(R u93 Z1488 93),Z5648,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2575,(R Z6516 u28 28),Z2575,Z2575⟩,Z3677⟩,⟨⟨Z954,(R Z5251 u42 42),Z954,Z954⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5784 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2781,(R Z6756 u40 40),Z2781,Z2781⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4498,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1180,(R (R Z5404 u43 43) u84 84),Z1180,Z1180⟩,⟨(R Z2001 u40 40),Z6084,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7285,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4694 u48 48),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1354,Z5540,Z1354,Z1354⟩,⟨(R u109 Z2363 109),Z6392,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3488,(R Z7804 u40 40),Z3488,Z3488⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5152 u36 36) u48 48) u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z5693 u43 43) u48 48),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2613 113),Z6560,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3794⟩,⟨⟨Z996,(R (R Z5285 u42 42) u103 103),Z996,Z996⟩,⟨Z1755,(R (R Z5819 u42 42) u103 103),Z1755,Z1755⟩,⟨Z2820,Z6823,Z2820,Z2820⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4547,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1208,(R Z5448 u43 43),Z1208,Z1208⟩,⟨Z2133,(R Z6140 u40 40),Z2133,Z2133⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7501 u28 28),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z5073 u78 78) u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1391,(R (R Z5572 u43 43) u48 48),Z1391,Z1391⟩,⟨(R u113 Z2510 113),Z6432,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3543⟩,⟨⟨(R u80 Z758 80),(R (R (R Z5178 u43 43) u48 48) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1556 29),Z5721,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6616 u40 40),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3866⟩,⟨⟨(R u93 Z1083 93),(R (R Z5320 u42 42) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,Z5954,Z1847,Z1847⟩,⟨(R u128 Z2868 128),(R Z6909 u40 40),(R u128 Z2868 128),(R u128 Z2868 128)⟩,(R Z4266 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4591 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5474 u42 42),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2238 u108 108),Z6210,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u128 (R (R Z3312 u124 124) u127 127) 128),(R Z7570 u40 40),(R u128 (R (R Z3312 u124 124) u127 127) 128),(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩⟩,⟨⟨Z459,(R (R Z5096 u43 43) u78 78),Z459,Z459⟩,⟨Z1440,(R Z5613 u36 36),Z1440,Z1440⟩,⟨(R u49 Z2527 49),Z6472,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3617⟩,⟨⟨Z883,Z5211,Z883,Z883⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5756 u36 36) u48 48),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2757,Z6692,Z2757,Z2757⟩,(R Z4122 u78 78)⟩,⟨⟨Z1124,(R (R Z5345 u42 42) u84 84),Z1124,Z1124⟩,⟨(R u45 Z1873 45),(R Z5998 u40 40),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2885,(R Z7012 u40 40),Z2885,Z2885⟩,(R Z4338 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4406,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1155,(R (R Z5385 u48 48) u84 84),Z1155,Z1155⟩,⟨Z1968,Z6054,Z1968,Z1968⟩,⟨Z2992,Z7176,Z2992,Z2992⟩⟩,⟨⟨(R u8 Z249 8),(R (R Z4655 u42 42) u48 48),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1341,(R Z5522 u36 36),Z1341,Z1341⟩,⟨(R u109 Z2325 109),Z6364,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3434,(R (R Z7697 u28 28) u40 40),Z3434,Z3434⟩⟩,⟨⟨Z557,(R (R Z5133 u48 48) u78 78),Z557,Z557⟩,⟨(R u93 Z1492 93),(R (R Z5665 u36 36) u42 42),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2579 49),(R Z6526 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3688⟩,⟨⟨Z979,(R Z5260 u103 103),Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5794 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2785,Z6793,Z2785,Z2785⟩,(R (R Z4163 u42 42) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4515 u36 36),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1190,(R Z5413 u84 84),Z1190,Z1190⟩,⟨Z2070,Z6092,Z2070,Z2070⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7332 u28 28),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4703 u48 48),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1358,(R (R Z5546 u36 36) u48 48),Z1358,Z1358⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6404,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3496,Z7835,Z3496,Z3496⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5158 u42 42) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),(R Z5700 u48 48),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2617 113),Z6580,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3810⟩,⟨⟨Z1005,(R (R Z5293 u42 42) u48 48),Z1005,Z1005⟩,⟨Z1763,(R (R Z5828 u48 48) u103 103),Z1763,Z1763⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6831 u28 28) u40 40),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,(R Z4215 u36 36)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4560 u36 36) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1213 8),(R Z5456 u103 103),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z2183 u108 108),Z6156,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u128 Z3197 128),(R (R Z7514 u28 28) u40 40),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z5079 u78 78) u84 84),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1395,(R Z5579 u48 48),Z1395,Z1395⟩,⟨(R u113 Z2514 113),Z6440,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3566⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R (R Z5185 u48 48) u78 78),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5728 u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2714 113),Z6656,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3875⟩,⟨⟨Z1096,(R Z5325 u84 84),Z1096,Z1096⟩,⟨Z1854,Z5966,Z1854,Z1854⟩,⟨Z2873,(R Z6948 u28 28),Z2873,Z2873⟩,(R (R Z4282 u84 84) u103 103)⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z4599 u43 43),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1254,(R (R Z5481 u42 42) u103 103),Z1254,Z1254⟩,⟨(R u45 Z2297 45),Z6220,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3317,(R Z7582 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z505,(R Z5104 u78 78),Z505,Z505⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5621,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2531 49),Z6480,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3632⟩,⟨⟨Z908,(R Z5217 u48 48),Z908,Z908⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z5763 u36 36) u48 48) u103 103),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2768,Z6714,Z2768,Z2768⟩,(R Z4132 u78 78)⟩,⟨⟨Z1133,(R (R Z5358 u48 48) u84 84),Z1133,Z1133⟩,⟨(R Z1920 u103 103),Z6010,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2921 113),(R Z7042 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4346 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4354,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1139,(R (R Z5367 u43 43) u84 84),Z1139,Z1139⟩,⟨(R Z1948 u40 40),Z6020,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2939 113),Z7083,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4622 u42 42) u103 103),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1292 93),(R (R Z5489 u42 42) u48 48),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2314 109),Z6270,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3328,(R Z7637 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z5110 u48 48) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1474 29),(R Z5630 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2552 113),(R Z6494 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3642⟩,⟨⟨(R Z931 u84 84),Z5231,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5770 u36 36) u42 42),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨Z2774,Z6734,Z2774,Z2774⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4450 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1170,(R (R Z5393 u84 84) u103 103),Z1170,Z1170⟩,⟨Z1973,Z6066,Z1973,Z1973⟩,⟨(R Z2998 u124 124),(R Z7230 u40 40),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z267,(R Z4666 u42 42),Z267,Z267⟩,⟨Z1346,(R Z5532 u36 36),Z1346,Z1346⟩,⟨(R u45 Z2338 45),Z6378,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3456,(R (R Z7710 u28 28) u40 40),Z3456,Z3456⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5141 u42 42) u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1497 93),(R Z5675 u48 48),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2590 49),(R Z6540 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3756⟩,⟨⟨(R Z985 u84 84),(R (R Z5270 u36 36) u42 42),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1735 u36 36),(R Z5803 u43 43),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u63 Z2795 63),Z6803,(R u63 Z2795 63),(R u63 Z2795 63)⟩,(R (R Z4171 u48 48) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4526 u42 42),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1198,(R Z5426 u48 48),Z1198,Z1198⟩,⟨(R (R Z2081 u72 72) u103 103),Z6118,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z7372 u40 40),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨Z343,(R Z5062 u78 78),Z343,Z343⟩,⟨(R Z1382 u28 28),(R (R Z5559 u42 42) u103 103),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6414,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3509⟩,⟨⟨Z724,(R (R (R Z5166 u43 43) u78 78) u103 103),Z724,Z724⟩,⟨(R u93 Z1531 93),(R (R Z5711 u36 36) u43 43),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2660,Z6592,Z2660,Z2660⟩,Z3827⟩,⟨⟨(R u29 Z1044 29),(R Z5303 u48 48),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1800,(R (R Z5843 u42 42) u48 48),Z1800,Z1800⟩,⟨Z2844,(R Z6858 u40 40),Z2844,Z2844⟩,(R Z4231 u43 43)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4572 u36 36) u48 48),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u8 Z1220 8),Z5462,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2188 u108 108),(R Z6190 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7540 u40 40),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5084 u78 78) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,(R Z5602 u43 43),Z1406,Z1406⟩,⟨(R u113 Z2519 113),(R Z6452 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5197 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5739 u43 43),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2736,Z6674,Z2736,Z2736⟩,Z3881⟩,⟨⟨Z1113,(R (R Z5333 u42 42) u84 84),Z1113,Z1113⟩,⟨(R Z1865 u108 108),Z5982,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2878,Z6977,Z2878,Z2878⟩,(R Z4306 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4378,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1144,(R (R (R Z5374 u36 36) u84 84) u103 103),Z1144,Z1144⟩,⟨Z1957,Z6034,Z1957,Z1957⟩,⟨(R u60 Z2957 60),(R Z7110 u40 40),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4630 u48 48) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,(R Z5497 u43 43),Z1307,Z1307⟩,⟨(R u109 Z2318 109),Z6350,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3339,(R Z7641 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z5121 u43 43) u78 78),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1485 93),(R Z5639 u43 43),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2556 113),(R Z6510 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3671⟩,⟨⟨Z941,(R Z5242 u48 48),Z941,Z941⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5777 u36 36) u43 43),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨Z2778,(R Z6740 u40 40),Z2778,Z2778⟩,(R (R Z4151 u36 36) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4471,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1175,(R (R Z5399 u42 42) u84 84),Z1175,Z1175⟩,⟨Z1996,Z6078,Z1996,Z1996⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7244 u28 28),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4679 u43 43),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1350,(R Z5536 u43 43),Z1350,Z1350⟩,⟨(R u109 Z2358 109),Z6386,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3463,Z7761,Z3463,Z3463⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R (R Z5149 u36 36) u78 78) u103 103),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1502 29),(R Z5685 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2604 113),Z6552,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3769⟩,⟨⟨Z992,(R Z5275 u36 36),Z992,Z992⟩,⟨Z1751,Z5812,Z1751,Z1751⟩,⟨(R u63 Z2804 63),Z6815,(R u63 Z2804 63),(R u63 Z2804 63)⟩,(R Z4182 u78 78)⟩⟩,⟨⟨⟨Z87,Z4538,Z87,Z87⟩,⟨(R u8 Z1204 8),(R Z5436 u42 42),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u109 Z2116 109),Z6134,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3158,(R Z7490 u28 28),Z3158,Z3158⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5067 u43 43) u78 78),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1388,(R Z5564 u103 103),Z1388,Z1388⟩,⟨(R u113 Z2507 113),Z6426,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3531⟩,⟨⟨(R u80 Z755 80),(R (R (R Z5172 u42 42) u43 43) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1553,(R Z5717 u103 103),Z1553,Z1553⟩,⟨(R Z2677 u84 84),(R Z6610 u40 40),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3854⟩,⟨⟨(R u93 Z1076 93),(R Z5316 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1814 u103 103),(R (R Z5855 u43 43) u48 48),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z6893 u40 40),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4583 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1231,(R (R Z5468 u36 36) u48 48),Z1231,Z1231⟩,⟨Z2235,Z6200,Z2235,Z2235⟩,⟨(R u128 Z3306 128),(R Z7544 u40 40),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5093 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,(R (R Z5610 u36 36) u42 42),Z1410,Z1410⟩,⟨(R u49 Z2524 49),(R Z6462 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5203 u48 48) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1593 93),Z5748,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2749,Z6682,Z2749,Z2749⟩,Z3885⟩,⟨⟨Z1119,(R Z5338 u84 84),Z1119,Z1119⟩,⟨(R Z1869 u108 108),Z5990,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2882,(R Z6987 u28 28),Z2882,Z2882⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4402 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1148,(R (R Z5380 u36 36) u84 84),Z1148,Z1148⟩,⟨Z1965,Z6048,Z1965,Z1965⟩,⟨Z2989,(R Z7148 u40 40),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z239 65),(R Z4642 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1333 u28 28),(R Z5514 u42 42),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2322 109),(R Z6358 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3395,(R Z7663 u40 40),Z3395,Z3395⟩⟩,⟨⟨Z554,(R (R Z5128 u36 36) u78 78),Z554,Z554⟩,⟨(R u93 Z1489 93),(R Z5653 u36 36),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2576 49),(R Z6518 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3680⟩,⟨⟨Z959,(R Z5252 u43 43),Z959,Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5789 u42 42) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2782,Z6767,Z2782,Z2782⟩,(R (R Z4158 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4506,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1181,(R (R Z5406 u43 43) u84 84),Z1181,Z1181⟩,⟨(R Z2002 u40 40),Z6086,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7309 u28 28),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4695 u48 48),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1355,(R (R Z5543 u36 36) u103 103),Z1355,Z1355⟩,⟨Z2382,Z6394,Z2382,Z2382⟩,⟨Z3489,(R Z7805 u40 40),Z3489,Z3489⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5153 u36 36) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),(R Z5694 u43 43),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2614 113),Z6564,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3795⟩,⟨⟨Z999,(R (R Z5286 u43 43) u103 103),Z999,Z999⟩,⟨Z1756,(R (R Z5821 u42 42) u103 103),Z1756,Z1756⟩,⟨(R (R Z2834 u103 103) u127 127),Z6825,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4556 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u8 Z1209 8),(R Z5449 u48 48),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2170,Z6146,Z2170,Z2170⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7504 u40 40),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z5074 u78 78) u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1392,(R Z5573 u43 43),Z1392,Z1392⟩,⟨(R u113 Z2511 113),Z6434,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3547⟩,⟨⟨(R u80 Z759 80),(R (R Z5179 u43 43) u78 78),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5723,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2682 49),(R Z6620 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3868⟩,⟨⟨(R u93 Z1088 93),(R (R Z5321 u43 43) u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1848,Z5956,Z1848,Z1848⟩,⟨Z2869,Z6920,Z2869,Z2869⟩,(R Z4270 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4592 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5475 u43 43),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z2239 u108 108),Z6212,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),Z7572,(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z5097 u48 48) u78 78),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5615 u36 36),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u49 Z2528 49),Z6474,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3618⟩,⟨⟨Z894,(R Z5212 u36 36),Z894,Z894⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5759 u36 36),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2759,Z6694,Z2759,Z2759⟩,(R Z4123 u78 78)⟩,⟨⟨Z1127,(R (R Z5346 u43 43) u84 84),Z1127,Z1127⟩,⟨(R u109 Z1905 109),(R Z6000 u40 40),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u128 Z2886 128),(R Z7013 u40 40),(R u128 Z2886 128),(R u128 Z2886 128)⟩,(R Z4340 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4414,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1158,(R Z5388 u84 84),Z1158,Z1158⟩,⟨Z1969,Z6056,Z1969,Z1969⟩,⟨(R Z2993 u124 124),(R Z7177 u28 28),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u8 Z258 8),(R (R Z4656 u42 42) u48 48),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1342,(R Z5525 u42 42),Z1342,Z1342⟩,⟨(R u109 Z2326 109),Z6366,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,(R (R Z7706 u28 28) u40 40),Z3451,Z3451⟩⟩,⟨⟨Z558,(R Z5134 u78 78),Z558,Z558⟩,⟨(R u93 Z1493 93),(R (R Z5666 u36 36) u43 43),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2586 49),(R Z6528 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3733⟩,⟨⟨Z980,(R Z5262 u43 43),Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5797 u42 42) u48 48),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2786,Z6794,Z2786,Z2786⟩,(R (R Z4165 u43 43) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4518,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,Z5420,Z1193,Z1193⟩,⟨Z2073,Z6096,Z2073,Z2073⟩,⟨(R u60 Z3054 60),(R Z7335 u40 40),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4704 u48 48),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1359,(R Z5549 u36 36),Z1359,Z1359⟩,⟨(R u109 Z2409 109),(R Z6406 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3498,Z7844,Z3498,Z3498⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z5159 u43 43) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1510 29),Z5703,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2628,Z6582,Z2628,Z2628⟩,Z3813⟩,⟨⟨Z1008,(R Z5294 u42 42),Z1008,Z1008⟩,⟨Z1765,(R (R Z5830 u48 48) u103 103),Z1765,Z1765⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6833 u28 28),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,Z4219⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4563 u36 36) u42 42),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u8 Z1215 8),(R Z5457 u42 42),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2184 u108 108),Z6160,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u128 Z3199 128),(R Z7516 u28 28),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R Z5080 u78 78) u84 84) u103 103),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1396,(R Z5593 u48 48),Z1396,Z1396⟩,⟨(R u113 Z2515 113),Z6442,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3569⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R Z5188 u78 78),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1567 29),(R Z5730 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2719 113),Z6658,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3877⟩,⟨⟨Z1102,(R Z5329 u84 84),Z1102,Z1102⟩,⟨Z1856,Z5974,Z1856,Z1856⟩,⟨(R u128 Z2874 128),(R Z6951 u40 40),(R u128 Z2874 128),(R u128 Z2874 128)⟩,(R (R Z4288 u42 42) u84 84)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z4603 u48 48),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u29 Z1255 29),(R (R Z5482 u43 43) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2299 45),Z6224,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3318,(R Z7586 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5105 u36 36) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5625 u42 42) u103 103),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2532 49),Z6482,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3633⟩,⟨⟨Z926,(R Z5225 u36 36),Z926,Z926⟩,⟨(R u80 Z1638 80),(R (R Z5764 u36 36) u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2769,Z6715,Z2769,Z2769⟩,(R Z4134 u78 78)⟩,⟨⟨Z1134,(R Z5359 u84 84),Z1134,Z1134⟩,⟨Z1924,Z6012,Z1924,Z1924⟩,⟨(R u113 Z2927 113),(R Z7045 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4349 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4356,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1140,(R (R Z5368 u48 48) u84 84),Z1140,Z1140⟩,⟨Z1949,Z6022,Z1949,Z1949⟩,⟨Z2942,(R Z7087 u40 40),Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4623 u42 42) u103 103),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1293 93),(R Z5490 u42 42),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2315 109),Z6272,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3333,(R Z7638 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z512,(R Z5111 u78 78),Z512,Z512⟩,⟨(R u29 Z1477 29),(R (R Z5633 u42 42) u48 48),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2553 113),(R Z6496 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3644⟩,⟨⟨(R Z932 u84 84),(R Z5237 u36 36),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u80 Z1649 80),(R (R Z5772 u36 36) u42 42),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2775,Z6735,Z2775,Z2775⟩,(R Z4143 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4451 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1171,(R (R Z5395 u84 84) u103 103),Z1171,Z1171⟩,⟨Z1974,Z6068,Z1974,Z1974⟩,⟨Z2999,Z7235,Z2999,Z2999⟩⟩,⟨⟨Z272,(R Z4667 u42 42),Z272,Z272⟩,⟨Z1347,Z5533,Z1347,Z1347⟩,⟨(R u45 Z2339 45),Z6380,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3458,(R Z7719 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z5142 u43 43) u78 78),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1498 93),Z5676,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2591 49),Z6546,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3763⟩,⟨⟨(R Z986 u84 84),(R (R Z5271 u36 36) u43 43),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5805 u43 43),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u63 Z2796 63),Z6806,(R u63 Z2796 63),(R u63 Z2796 63)⟩,(R (R Z4172 u48 48) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4527 u42 42),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1199,Z5432,Z1199,Z1199⟩,⟨Z2083,Z6120,Z2083,Z2083⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7373 u40 40),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z5063 u36 36) u78 78),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1383 u28 28),(R (R Z5560 u43 43) u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6416,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3512⟩,⟨⟨(R Z745 u16 16),(R (R (R Z5167 u48 48) u78 78) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z5712 u36 36) u48 48),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2666,Z6596,Z2666,Z2666⟩,Z3829⟩,⟨⟨(R u29 Z1056 29),(R Z5305 u48 48),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1801,(R (R Z5845 u42 42) u48 48),Z1801,Z1801⟩,⟨Z2847,(R Z6859 u40 40),Z2847,Z2847⟩,(R Z4234 u48 48)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4575 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u8 Z1221 8),(R Z5464 u36 36),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2229,(R Z6192 u28 28),Z2229,Z2229⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7541 u40 40),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5086 u78 78) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,Z5604,Z1407,Z1407⟩,⟨(R u113 Z2521 113),Z6454,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5198 u36 36) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),(R Z5741 u43 43),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2743,Z6676,Z2743,Z2743⟩,Z3882⟩,⟨⟨Z1114,(R (R Z5334 u43 43) u84 84),Z1114,Z1114⟩,⟨(R Z1866 u108 108),Z5984,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2879,Z6978,Z2879,Z2879⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4386,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1145,(R (R (R Z5375 u36 36) u42 42) u84 84),Z1145,Z1145⟩,⟨Z1960,Z6038,Z1960,Z1960⟩,⟨(R u60 Z2959 60),Z7114,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4631 u48 48) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,(R Z5499 u48 48),Z1327,Z1327⟩,⟨(R u109 Z2319 109),Z6352,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3372,(R Z7644 u40 40),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z5122 u48 48) u78 78),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1486 93),(R Z5643 u48 48),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2557 113),(R Z6512 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3672⟩,⟨⟨Z942,Z5243,Z942,Z942⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5779 u36 36) u48 48),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2779,Z6752,Z2779,Z2779⟩,(R (R Z4152 u36 36) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4482 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1177,(R (R Z5401 u42 42) u84 84),Z1177,Z1177⟩,⟨(R Z1998 u40 40),Z6080,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3041,(R Z7245 u28 28),Z3041,Z3041⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4686 u43 43),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1352,(R Z5537 u48 48),Z1352,Z1352⟩,⟨(R u109 Z2360 109),Z6388,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3464,Z7789,Z3464,Z3464⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R (R Z5150 u36 36) u42 42) u78 78),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1503 29),(R (R Z5688 u42 42) u48 48),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2605 113),Z6554,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3773⟩,⟨⟨Z993,(R Z5279 u43 43),Z993,Z993⟩,⟨Z1752,(R (R (R Z5817 u42 42) u43 43) u103 103),Z1752,Z1752⟩,⟨(R u63 Z2807 63),(R Z6818 u28 28),(R u63 Z2807 63),(R u63 Z2807 63)⟩,(R Z4183 u78 78)⟩⟩,⟨⟨⟨Z88,Z4539,Z88,Z88⟩,⟨Z1205,(R Z5438 u48 48),Z1205,Z1205⟩,⟨(R u109 Z2121 109),Z6136,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7493 u40 40),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5068 u48 48) u78 78),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1389,(R (R Z5567 u42 42) u48 48),Z1389,Z1389⟩,⟨(R u113 Z2508 113),Z6428,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3536⟩,⟨⟨(R u80 Z756 80),(R (R (R Z5173 u42 42) u48 48) u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1554 29),(R Z5718 u42 42),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6612 u40 40),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3860⟩,⟨⟨(R u93 Z1077 93),(R (R Z5317 u36 36) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1817 u103 103),(R Z5858 u43 43),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6901,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4584 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1236,(R Z5471 u36 36),Z1236,Z1236⟩,⟨(R Z2236 u108 108),(R Z6202 u40 40),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u128 Z3310 128),Z7559,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5094 u78 78) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1411,(R (R Z5611 u36 36) u43 43),Z1411,Z1411⟩,⟨(R u49 Z2525 49),(R Z6464 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5204 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,(R (R Z5753 u36 36) u103 103),Z1606,Z1606⟩,⟨Z2750,Z6684,Z2750,Z2750⟩,Z3886⟩,⟨⟨Z1121,(R Z5341 u84 84),Z1121,Z1121⟩,⟨(R Z1870 u108 108),Z5992,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u128 Z2883 128),(R Z6990 u28 28),(R u128 Z2883 128),(R u128 Z2883 128)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4403 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1149,(R (R Z5383 u42 42) u84 84),Z1149,Z1149⟩,⟨Z1966,Z6050,Z1966,Z1966⟩,⟨Z2990,(R Z7150 u40 40),Z2990,Z2990⟩⟩,⟨⟨Z244,(R Z4643 u103 103),Z244,Z244⟩,⟨Z1335,(R Z5516 u48 48),Z1335,Z1335⟩,⟨(R u109 Z2323 109),(R Z6360 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3397,Z7680,Z3397,Z3397⟩⟩,⟨⟨Z555,(R (R Z5130 u78 78) u103 103),Z555,Z555⟩,⟨(R u93 Z1490 93),(R Z5657 u43 43),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2577 49),(R Z6520 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3682⟩,⟨⟨Z960,(R Z5253 u48 48),Z960,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5790 u43 43) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2783,(R Z6768 u28 28),Z2783,Z2783⟩,(R (R Z4159 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4507,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1184,(R (R Z5408 u48 48) u84 84),Z1184,Z1184⟩,⟨Z2067,Z6088,Z2067,Z2067⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7312 u40 40),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4696 u48 48),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1356,(R (R Z5544 u36 36) u42 42),Z1356,Z1356⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6396,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3491,(R Z7808 u40 40),Z3491,Z3491⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5155 u36 36) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5696 u43 43),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2615 113),(R Z6570 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3799⟩,⟨⟨Z1001,(R Z5288 u103 103),Z1001,Z1001⟩,⟨Z1761,(R (R Z5824 u43 43) u103 103),Z1761,Z1761⟩,⟨(R Z2835 u127 127),Z6826,(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z4210⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4558 u36 36) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1210,(R Z5454 u36 36),Z1210,Z1210⟩,⟨Z2179,Z6150,Z2179,Z2179⟩,⟨(R Z3183 u61 61),Z7506,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z5077 u78 78) u84 84),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1393,(R Z5575 u43 43),Z1393,Z1393⟩,⟨(R u113 Z2512 113),Z6436,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3563⟩,⟨⟨Z776,(R (R Z5181 u43 43) u78 78),Z776,Z776⟩,⟨(R u29 Z1564 29),(R (R Z5725 u42 42) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2708 113),(R Z6624 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3873⟩,⟨⟨Z1091,(R (R Z5322 u48 48) u84 84),Z1091,Z1091⟩,⟨Z1850,Z5958,Z1850,Z1850⟩,⟨(R u128 Z2871 128),(R Z6921 u28 28),(R u128 Z2871 128),(R u128 Z2871 128)⟩,(R Z4277 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4593 u42 42),Z141,Z141⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5476 u48 48),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2240 u108 108),Z6214,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u128 (R Z3314 u127 127) 128),Z7575,(R u128 (R Z3314 u127 127) 128),(R u128 (R Z3314 u127 127) 128)⟩⟩,⟨⟨(R u12 Z471 12),(R Z5098 u78 78),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5619 u43 43),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u49 Z2529 49),Z6476,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3619⟩,⟨⟨Z906,(R Z5215 u42 42),Z906,Z906⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z5761 u36 36) u42 42) u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2763,Z6696,Z2763,Z2763⟩,(R (R Z4126 u78 78) u84 84)⟩,⟨⟨Z1128,(R (R Z5347 u48 48) u84 84),Z1128,Z1128⟩,⟨(R u109 Z1906 109),Z6006,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2889,(R Z7014 u40 40),Z2889,Z2889⟩,(R Z4342 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4426,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1161,(R (R (R Z5390 u42 42) u84 84) u103 103),Z1161,Z1161⟩,⟨Z1970,(R Z6058 u28 28),Z1970,Z1970⟩,⟨(R Z2994 u124 124),(R Z7180 u40 40),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4657 u42 42),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1343,(R Z5526 u43 43),Z1343,Z1343⟩,⟨(R u109 Z2328 109),Z6368,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,(R (R Z7707 u28 28) u40 40),Z3452,Z3452⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5138 u36 36) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1494 93),(R (R Z5667 u36 36) u48 48),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2587 49),Z6534,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3735⟩,⟨⟨Z981,Z5264,Z981,Z981⟩,⟨Z1712,(R Z5798 u42 42),Z1712,Z1712⟩,⟨Z2787,(R Z6795 u28 28),Z2787,Z2787⟩,(R (R Z4166 u43 43) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4519,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1195,Z5422,Z1195,Z1195⟩,⟨(R (R Z2078 u72 72) u103 103),Z6102,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R (R Z7345 u28 28) u40 40),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u8 Z310 8),Z4714,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1360,(R Z5551 u103 103),Z1360,Z1360⟩,⟨(R u109 Z2412 109),(R Z6408 u28 28),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3500,Z7846,Z3500,Z3500⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5160 u48 48) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5708 u36 36),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2633 60),Z6584,(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3816⟩,⟨⟨(R Z1014 u28 28),(R Z5296 u42 42),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R Z1788 u36 36),(R Z5833 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6836 u28 28),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R Z4222 u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4564 u36 36) u42 42),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u8 Z1217 8),(R Z5458 u43 43),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2185 u108 108),Z6164,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3209,(R Z7517 u28 28),Z3209,Z3209⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R Z5081 u42 42) u78 78) u84 84),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1401,(R Z5598 u36 36),Z1401,Z1401⟩,⟨(R u113 Z2516 113),Z6444,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3572⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z5193 u84 84),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5732 u42 42) u43 43),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2726 113),Z6660,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3878⟩,⟨⟨Z1107,(R (R Z5330 u36 36) u84 84),Z1107,Z1107⟩,⟨Z1857,Z5976,Z1857,Z1857⟩,⟨(R u128 Z2875 128),Z6959,(R u128 Z2875 128),(R u128 Z2875 128)⟩,(R (R Z4294 u48 48) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4607,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1281 93),(R (R Z5483 u48 48) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2303 45),Z6246,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3319,(R Z7606 u40 40),Z3319,Z3319⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5107 u78 78) u103 103),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1468 29),(R (R Z5626 u43 43) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2549 113),Z6484,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3635⟩,⟨⟨Z927,(R Z5228 u42 42),Z927,Z927⟩,⟨(R u128 Z1639 128),(R (R Z5766 u36 36) u103 103),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨Z2770,Z6719,Z2770,Z2770⟩,(R Z4135 u78 78)⟩,⟨⟨Z1135,(R Z5364 u84 84),Z1135,Z1135⟩,⟨Z1943,Z6014,Z1943,Z1943⟩,⟨(R u113 Z2928 113),Z7050,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4350 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26996 ok26996)
