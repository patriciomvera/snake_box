import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s18134 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131953610571822) (lf 57349) (lf 57349)) (node (lf 1466539) (lf 1130511269750145062) (lf 1466539) (lf 1466539)) (lf 7047258181) (lf 3260771)) (node (node (lf 10537246853) (lf 1144037462735044704) (lf 10537246853) (lf 10537246853)) (node (lf 1035945575462789314) (lf 17181638779) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 140203907735783) (lf 131954482987054)) (node (node (lf 156134677913612) (lf 1135024766727454806) (lf 156134677913612) (lf 156134677913612)) (node (lf 1513262256791060552) (lf 1153012773601722382) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 140753999134936) (lf 139646433083459)) (node (node (lf 1417261) (lf 1130537656016338952) (lf 1417261) (lf 1417261)) (node (lf 1810587) (lf 891820483057057840) (lf 1810587) (lf 1810587)) (lf 3162383) (lf 1144000075715428380))) (node (node (node (lf 4630618117) (lf 9371864819434403758126) (lf 4630618117) (lf 4630618117)) (node (lf 12685058205) (lf 138001997414448) (lf 12685058205) (lf 12685058205)) (lf 7986864231) (lf 3375485)) (node (node (lf 11745222791) (lf 1144024268729729096) (lf 11745222791) (lf 11745222791)) (node (lf 12101424440460528091144) (lf 747672308155727880) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 7986913395) (lf 117659958689859)) (node (node (lf 1351843) (lf 1144046260170244168) (lf 1351843) (lf 1351843)) (node (lf 64327135043605) (lf 891794095449096212) (lf 64327135043605) (lf 64327135043605)) (lf 141304224719085) (lf 1144037459110920259)) (node (node (lf 61026049810447) (lf 138003205947404) (lf 61026049810447) (lf 61026049810447)) (node (lf 16980353237) (lf 1153030369411907652) (lf 16980353237) (lf 16980353237)) (lf 3326245) (lf 105565197271084))) (node (node (node (lf 4765048839) (lf 139650192015486) (lf 4765048839) (lf 4765048839)) (node (lf 140750441922748) (lf 107762542248004) (lf 140750441922748) (lf 140750441922748)) (lf 68726792478765) (lf 107215269888028)) (node (node (lf 1946329093) (lf 1135024766056366166) (lf 1946329093) (lf 1946329093)) (node (lf 44535388872717) (lf 1153030365385375752) (lf 44535388872717) (lf 44535388872717)) (lf 16980549861) (lf 16107700259)) (node (node (lf 100617059360903) (lf 1144046260975550548) (lf 100617059360903) (lf 100617059360903)) (node (lf 65426781003847) (lf 140747555340310) (lf 65426781003847) (lf 65426781003847)) (lf 17249067261) (lf 864786796436111388)) (node (node (lf 16308936883) (lf 85221681266702) (lf 16308936883) (lf 16308936883)) (node (lf 1040479) (lf 130856380121168) (lf 1040479) (lf 1040479)) (lf 3227975) (lf 1144019870012129324))) (node (node (node (lf 13490004101) (lf 1008918478797406284) (lf 13490004101) (lf 13490004101)) (node (lf 117111747322053) (lf 1071965573368102982) (lf 117111747322053) (lf 117111747322053)) (lf 139104127590573) (lf 918828892922937388)) (node (node (lf 118209782145171) (lf 1008918479602712652) (lf 118209782145171) (lf 118209782145171)) (node (lf 1062970472097415308) (lf 76971183046668) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 17114783975) (lf 1144024269602144328)) (node (node (lf 401445) (lf 85221278351368) (lf 401445) (lf 401445)) (node (lf 123709622509781) (lf 891802893152731172) (lf 123709622509781) (lf 123709622509781)) (lf 17248952513) (lf 963870386285101084)) (node (node (lf 1107986125593821334) (lf 138003206029334) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1153045214564942040) (lf 3539285) (lf 1144046258291195948)))) (node (node (node (node (lf 1106053) (lf 105564793847854) (lf 1106053) (lf 1106053)) (node (lf 2056363) (lf 137999850012710) (lf 2056363) (lf 2056363)) (lf 6778560549) (lf 3195245)) (node (node (lf 13758603405) (lf 109964049170504) (lf 13758603405) (lf 13758603405)) (node (lf 1035945575395639430) (lf 138004682096744) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 140203773452463) (lf 13087703118)) (node (node (lf 157236471185422) (lf 1144037463540351072) (lf 157236471185422) (lf 157236471185422)) (node (lf 7718232147) (lf 1153052356020912142) (lf 7718232147) (lf 7718232147)) (lf 2056315) (lf 131955624009812)) (node (node (lf 59926672416781) (lf 698139315498287116) (lf 59926672416781) (lf 59926672416781)) (node (lf 1826971) (lf 1062958370958917680) (lf 1826971) (lf 1826971)) (lf 3391773) (lf 9298122869240100470812))) (node (node (node (lf 11074084997) (lf 9298122879135705120814) (lf 11074084997) (lf 11074084997)) (node (lf 16980091037) (lf 10402725936) (lf 16980091037) (lf 16980091037)) (lf 16040911047) (lf 3539325)) (node (node (lf 1171593) (lf 131955087032396) (lf 1171593) (lf 1171593)) (node (lf 118760746303684) (lf 1153012773199069192) (lf 118760746303684) (lf 118760746303684)) (lf 16443662547) (lf 109964048269379)) (node (node (lf 10773348923200854310916) (lf 9298122895628379537484) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117112149942421) (lf 118757188763668) (lf 117112149942421) (lf 117112149942421)) (lf 9445872513900345000124) (lf 139654084452478)) (node (node (lf 131403384938639) (lf 1130533258238197772) (lf 131403384938639) (lf 131403384938639)) (node (lf 16980353181) (lf 140750642348100) (lf 16980353181) (lf 16980353181)) (lf 3326257) (lf 131953476337708))) (node (node (node (lf 13355786375) (lf 117660630548566) (lf 13355786375) (lf 13355786375)) (node (lf 614467) (lf 1071964473856475204) (lf 614467) (lf 614467)) (lf 13429788191944845590604) (lf 963856087936163868)) (node (node (lf 99516339626117) (lf 138554572718204) (lf 99516339626117) (lf 99516339626117)) (node (lf 12248998395249496195084) (lf 118756383457288) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16443547829) (lf 138551552901244)) (node (node (lf 1035927981531652258) (lf 1144046261109768278) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12618104422856248672278) (lf 7305658340891777351716) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17249067249) (lf 9371729701549977747484)) (node (node (lf 99517816152213) (lf 1062934733740933134) (lf 99517816152213) (lf 99517816152213)) (node (lf 139653010940118) (lf 140753326932048) (lf 139653010940118) (lf 139653010940118)) (lf 3457357) (lf 8265060173910305767468))) (node (node (node (lf 7453250302387237781643) (lf 117659824472142) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8412670172896167502018) (lf 140754334302278) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8855504637150434525356) (lf 1008900880973979692)) (node (node (lf 117659959222406) (lf 116561118134350) (lf 117659959222406) (lf 117659959222406)) (node (lf 43435743043599) (lf 8707754992490189996044) (lf 43435743043599) (lf 43435743043599)) (lf 16577781943) (lf 1008918473160097859)) (node (node (lf 860197) (lf 891797947497889800) (lf 860197) (lf 860197)) (node (lf 15101272279) (lf 1062968270321975332) (lf 15101272279) (lf 15101272279)) (lf 3187075) (lf 1144014371380248604)) (node (node (lf 1007677) (lf 137999715532836) (lf 1007677) (lf 1007677)) (lf 1892581) (lf 3539287) (lf 954862088726675502)))) (node (node (node (node (lf 1204359) (lf 131954281660462) (lf 1204359) (lf 1204359)) (node (lf 4094009373) (lf 1062940781927301158) (lf 4094009373) (lf 4094009373)) (lf 16443547845) (lf 3482023)) (node (node (lf 112711552966797) (lf 117660630564950) (lf 112711552966797) (lf 112711552966797)) (node (lf 40136939708425) (lf 666607517010395144) (lf 40136939708425) (lf 40136939708425)) (lf 1144045712696983726) (lf 138551552802940)) (node (node (lf 1843357) (lf 918844280381472840) (lf 1843357) (lf 1843357)) (node (lf 16309199059) (lf 7305649324896429572116) (lf 16309199059) (lf 16309199059)) (lf 2089211) (lf 1008923977362178134)) (node (node (lf 1062952877763674276) (lf 1130494775330652172) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 2056395) (lf 14496366640) (lf 2056395) (lf 2056395)) (lf 3522845) (lf 1144046257217454108))) (node (node (node (lf 13221601413) (lf 1144046258425413678) (lf 13221601413) (lf 13221601413)) (node (lf 1040447) (lf 138004682096688) (lf 1040447) (lf 1040447)) (lf 15503777959) (lf 3506559)) (node (node (lf 5570207763) (lf 123157516910670) (lf 5570207763) (lf 5570207763)) (node (lf 1663051) (lf 74773770403848) (lf 1663051) (lf 1663051)) (lf 68727329415253) (lf 12885540899)) (node (node (lf 810742502000967812) (lf 9372081008709192351820) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 134704470204565) (lf 738672809240461334) (lf 134704470204565) (lf 134704470204565)) (lf 14093884496544365527102) (lf 864785696924467228)) (node (node (lf 1071961176664260750) (lf 738675560569667598) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510338127) (lf 118760544010310) (lf 6510338127) (lf 6510338127)) (lf 3350935) (lf 100067101491244))) (node (node (node (lf 11208417415) (lf 139650863104126) (lf 11208417415) (lf 11208417415)) (node (lf 1663171) (lf 140754334285892) (lf 1663171) (lf 1663171)) (lf 132507057873069) (lf 131954482839580)) (node (node (lf 954848892909928580) (lf 954873085050912840) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 130306960629957) (lf 6051207673089068548108) (lf 130306960629957) (lf 130306960629957)) (lf 139104664330421) (lf 109964249645128)) (node (node (lf 319525) (lf 9372081019704308629600) (lf 319525) (lf 319525)) (node (lf 135804250415303) (lf 882795691481890852) (lf 135804250415303) (lf 135804250415303)) (lf 141304358904001) (lf 918833290499686428)) (node (node (lf 1098981675319574692) (lf 1130494775867523092) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 23623114846) (lf 140753461166184) (lf 23623114846) (lf 23623114846)) (lf 3211601) (lf 1008900880974069804))) (node (node (node (lf 42334217674757) (lf 963886880570130516) (lf 42334217674757) (lf 42334217674757)) (node (lf 8412670172895966150788) (lf 16845176912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1957999) (lf 105564793585699)) (node (node (lf 153933104447496) (lf 138551351017550) (lf 153933104447496) (lf 153933104447496)) (node (lf 100948774286038799349235726) (lf 118756651892748) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140204310192311) (lf 1144026468625399884)) (node (node (lf 7046832137) (lf 118757658787848) (lf 7046832137) (lf 7046832137)) (node (lf 14564368585) (lf 140748628820006) (lf 14564368585) (lf 14564368585)) (lf 3326211) (lf 131954281512988)) (node (node (lf 1548467) (lf 137999715991588) (lf 1548467) (lf 1548467)) (lf 1925351) (lf 3539291) (lf 1144013273076580398)))) (node (node (node (node (lf 1597587) (lf 1080973873409228846) (lf 1597587) (lf 1597587)) (node (lf 12953559213) (lf 1130537658029604902) (lf 12953559213) (lf 12953559213)) (lf 1892455) (lf 3277175)) (node (node (lf 5301723143) (lf 139650863120510) (lf 5301723143) (lf 5301723143)) (node (lf 57729796874309) (lf 675614716265152520) (lf 57729796874309) (lf 57729796874309)) (lf 16175186156) (lf 13087801526)) (node (node (lf 303139) (lf 1144024264971239496) (lf 303139) (lf 303139)) (node (lf 16309182611) (lf 7305793440084505690132) (lf 16309182611) (lf 16309182611)) (lf 1711436586065756268) (lf 1144031966183538774)) (node (node (lf 1433647) (lf 1130511268005314572) (lf 1433647) (lf 1433647)) (node (lf 15101305037) (lf 140753461166128) (lf 15101305037) (lf 15101305037)) (lf 3473695) (lf 783720898397323308))) (node (node (node (lf 1105927) (lf 117659959459926) (lf 1105927) (lf 1105927)) (node (lf 12819292335) (lf 107762542051396) (lf 12819292335) (lf 12819292335)) (lf 15906726059) (lf 878296495806578716)) (node (node (lf 14161191059) (lf 1008922876978135124) (lf 14161191059) (lf 14161191059)) (node (lf 1679437) (lf 882780300735184904) (lf 1679437) (lf 1679437)) (lf 16443662549) (lf 117660629778499)) (node (node (lf 8412526040113556504708) (lf 139654083887182) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9002984002601856041108) (lf 891795194960723990) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9445881521099734106302) (lf 1080958479038251036)) (node (node (lf 167129056133164) (lf 137998239137806) (lf 167129056133164) (lf 167129056133164)) (node (lf 8523604055) (lf 1071975471858434118) (lf 8523604055) (lf 8523604055)) (lf 3227973) (lf 963875884916981804))) (node (node (node (lf 1122313) (lf 1144024268595511368) (lf 1122313) (lf 1122313)) (node (lf 55531042086981) (lf 138003206422598) (lf 55531042086981) (lf 55531042086981)) (lf 132507057823917) (lf 1144021518205829148)) (node (node (lf 1237015) (lf 1135017070146060360) (lf 1237015) (lf 1237015)) (node (lf 990904631520952460) (lf 7305649320498383061004) (lf 990904631520952460) (lf 990904631520952460)) (lf 1684411689229664342) (lf 1008916280780783688)) (node (node (lf 7046832167) (lf 1130481580922486792) (lf 7046832167) (lf 7046832167)) (node (lf 9076798002144061571222) (lf 90166933192740) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304224686305) (lf 131953476206620)) (node (node (lf 135801968320663) (lf 85222083919892) (lf 135801968320663) (lf 135801968320663)) (lf 17248821471) (lf 3342675) (lf 1080981569856520236))) (node (node (node (lf 11610988683) (lf 131955758104662) (lf 11610988683) (lf 11610988683)) (node (lf 98531217785703672605851654) (lf 17181139024) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826438291503) (lf 107214061289518)) (node (node (lf 1286173) (lf 1135023667215827028) (lf 1286173) (lf 1286173)) (node (lf 53331750412361) (lf 6051207674188580175886) (lf 53331750412361) (lf 53331750412361)) (lf 17249001689) (lf 123151745400899)) (node (node (lf 11611234443) (lf 1062934733338279944) (lf 11611234443) (lf 11611234443)) (node (lf 1827037) (lf 140748629082150) (lf 1827037) (lf 1827037)) (lf 3482023) (lf 7896125283639350624284)) (node (node (lf 1564851) (lf 140754334023716) (lf 1564851) (lf 1564851)) (lf 1990891) (lf 3490145) (lf 100067235708974))))) (node (node (node (node (node (lf 90117) (lf 1135007173333450798) (lf 90117) (lf 90117)) (node (lf 1466523) (lf 891803996086911014) (lf 1466523) (lf 1466523)) (lf 7852630117) (lf 3309923)) (node (node (lf 11610988677) (lf 138554572701820) (lf 11610988677) (lf 11610988677)) (node (lf 963880284776317062) (lf 129752774836328) (lf 963880284776317062) (lf 963880284776317062)) (lf 132507192058031) (lf 13087801524)) (node (node (lf 10537312397) (lf 1144031965982212182) (lf 10537312397) (lf 10537312397)) (node (lf 1728595) (lf 78072305287182) (lf 1728595) (lf 1728595)) (lf 16510779608) (lf 139651063988302)) (node (node (lf 59926403964941) (lf 1130538755527983112) (lf 59926403964941) (lf 59926403964941)) (node (lf 1827027) (lf 107759119401008) (lf 1827027) (lf 1827027)) (lf 3244303) (lf 8265096193911231774748))) (node (node (node (lf 4630814725) (lf 131953072914478) (lf 4630814725) (lf 4630814725)) (node (lf 16980091061) (lf 10402529328) (lf 16980091061) (lf 16980091061)) (lf 7449927751) (lf 3391869)) (node (node (lf 95667109314694) (lf 112162400485452) (lf 95667109314694) (lf 95667109314694)) (node (lf 110514274869385) (lf 7231871349203642138632) (lf 110514274869385) (lf 110514274869385)) (lf 7852679251) (lf 123157516910659)) (node (node (lf 1368227) (lf 131955086180428) (lf 1368227) (lf 1368227)) (node (lf 1531287650685304900) (lf 891794097059708948) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 139104664527037) (lf 138554572243011)) (node (node (lf 61026049777679) (lf 85221547245580) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832803997) (lf 118760409792580) (lf 14832803997) (lf 14832803997)) (lf 3326247) (lf 918833291573428268))) (node (node (node (lf 9597689991) (lf 109964049154120) (lf 9597689991) (lf 9597689991)) (node (lf 1597507) (lf 138001863475268) (lf 1597507) (lf 1597507)) (lf 68726792429645) (lf 900827138327379996)) (node (node (lf 5704491029) (lf 1144031965311123542) (lf 5704491029) (lf 5704491029)) (node (lf 59928820162573) (lf 118756383260680) (lf 59928820162573) (lf 59928820162573)) (lf 16980549845) (lf 16107700291)) (node (node (lf 127005875364007) (lf 9298167937122211463254) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834326425623) (lf 140751985098774) (lf 47834326425623) (lf 47834326425623)) (lf 141304359002353) (lf 7527055294175667142684)) (node (node (lf 12282388627) (lf 137998239399950) (lf 12282388627) (lf 12282388627)) (node (lf 15101321431) (lf 17181638736) (lf 15101321431) (lf 15101321431)) (lf 3342663) (lf 7527172396562072010796))) (node (node (node (lf 109960357789828) (lf 131955087016012) (lf 109960357789828) (lf 109960357789828)) (node (lf 125907840344261) (lf 1130534361642156102) (lf 125907840344261) (lf 125907840344261)) (lf 139104127393965) (lf 918841537910636588)) (node (node (lf 118209782145159) (lf 131955087114316) (lf 118209782145159) (lf 118209782145159)) (node (lf 61028331806791) (lf 118756651433996) (lf 61028331806791) (lf 61028331806791)) (lf 17114783959) (lf 112163272900684)) (node (node (lf 3288637449) (lf 137997836484616) (lf 3288637449) (lf 3288637449)) (node (lf 119311441764553) (lf 8707755005684329529380) (lf 119311441764553) (lf 119311441764553)) (lf 17248821441) (lf 1008906382558887964)) (node (node (lf 1107989974220062870) (lf 1062934734277804054) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 843877) (lf 3359063) (lf 100067639148590)))) (node (node (node (node (lf 1204357) (lf 954868685796442158) (lf 1204357) (lf 1204357)) (node (lf 2056347) (lf 138003206160422) (lf 2056347) (lf 2056347)) (lf 16443613413) (lf 3309933)) (node (node (lf 13758734477) (lf 112163072426060) (lf 13758734477) (lf 13758734477)) (node (lf 1646665) (lf 972854494452875272) (lf 1646665) (lf 1646665)) (lf 1144046262788374758) (lf 117659824472131)) (node (node (lf 157236471513110) (lf 138554572800124) (lf 157236471513110) (lf 157236471513110)) (node (lf 5839151123) (lf 6051207677487115059220) (lf 5839151123) (lf 5839151123)) (lf 1024123) (lf 1135023667417153620)) (node (node (lf 59926403915789) (lf 738675560435449868) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728715) (lf 6979977264) (lf 1728715) (lf 1728715)) (lf 3440925) (lf 9371909845535072895004))) (node (node (node (lf 13221568645) (lf 1080987067548958766) (lf 13221568645) (lf 13221568645)) (node (lf 1564735) (lf 16845176880) (lf 1564735) (lf 1564735)) (lf 16040911015) (lf 3359103)) (node (node (lf 1155209) (lf 1144026467752984652) (lf 1155209) (lf 1155209)) (node (lf 110514207752328) (lf 882780298319101960) (lf 110514207752328) (lf 110514207752328)) (lf 16577880275) (lf 109964250579016)) (node (node (lf 99517413499013) (lf 1080987069562224716) (lf 99517413499013) (lf 99517413499013)) (node (lf 134704738771141) (lf 140751985082388) (lf 134704738771141) (lf 134704738771141)) (lf 9445872513899808129212) (lf 1144052852273938499)) (node (node (lf 855780147877691534) (lf 1071941932861472780) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9298167940976408625308) (lf 118760409989188) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3277107) (lf 1135006073687605292))) (node (node (node (lf 10134610055) (lf 123158188687456) (lf 10134610055) (lf 10134610055)) (node (lf 680003) (lf 1130534361507938372) (lf 680003) (lf 680003)) (lf 13429720636300764741676) (lf 1008892084880957468)) (node (node (lf 117108525670533) (lf 139654084345982) (lf 117108525670533) (lf 117108525670533)) (node (lf 12249124497688531337228) (lf 140751984984072) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 16443416757) (lf 139650862661699)) (node (node (lf 1035923583015338118) (lf 9372081014206750490710) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12618104422856248573974) (lf 972868789983297572) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17249067233) (lf 100067639001116)) (node (node (lf 103915996881045) (lf 1071941932995690510) (lf 103915996881045) (lf 103915996881045)) (node (lf 1843297) (lf 130856380121192) (lf 1843297) (lf 1843297)) (lf 3359055) (lf 1080976072298299436))) (node (node (node (lf 1155085) (lf 16107601998) (lf 1155085) (lf 1155085)) (node (lf 7822338331541218279556) (lf 14496784464) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9298240007368015970476) (lf 1008913530458210348)) (node (node (lf 188437) (lf 117660629778510) (lf 188437) (lf 188437)) (node (lf 61028197556239) (lf 118756651696140) (lf 61028197556239) (lf 61028197556239)) (lf 16577650871) (lf 1008918479804039244)) (node (node (lf 7046733833) (lf 1130512367248523272) (lf 7046733833) (lf 7046733833)) (node (lf 14564384969) (lf 1071946878650482724) (lf 14564384969) (lf 14564384969)) (lf 3227907) (lf 900825489059938332)) (node (node (lf 1007679) (lf 882795697320525860) (lf 1007679) (lf 1007679)) (lf 1925349) (lf 3359067) (lf 963869287981432878)))) (node (node (node (node (lf 1335431) (lf 1135012670891589678) (lf 1335431) (lf 1335431)) (node (lf 8389107757) (lf 1130533259983028262) (lf 8389107757) (lf 8389107757)) (lf 16443547813) (lf 3178869)) (node (node (lf 7527046286980775231620) (lf 123158188703840) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 57729796874311) (lf 972858892499451912) (lf 57729796874311) (lf 57729796874311)) (lf 141303419363565) (lf 139650057355331)) (node (node (lf 15101075613) (lf 7822338331533634011208) (lf 15101075613) (lf 15101075613)) (node (lf 14295916691) (lf 972867689397911572) (lf 14295916691) (lf 14295916691)) (lf 2056435) (lf 131955757334595)) (node (node (lf 1062944631225090188) (lf 85221546786828) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663131) (lf 129756868476976) (lf 1663131) (lf 1663131)) (lf 3359007) (lf 9372080982320913285148))) (node (node (node (lf 11074183301) (lf 9372080992216517935150) (lf 11074183301) (lf 11074183301)) (node (lf 12953575607) (lf 17181925424) (lf 12953575607) (lf 12953575607)) (lf 1621353597059760200) (lf 13087801379)) (node (node (lf 3422740499) (lf 16107618382) (lf 3422740499) (lf 3422740499)) (node (lf 5302231115) (lf 7305793433487435923464) (lf 5302231115) (lf 5302231115)) (lf 68727329300565) (lf 12885540931)) (node (node (lf 1026919682631049378) (lf 131955757334606) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 9003002018649834406084) (lf 7305793441184017317910) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 115457101795695841518534718) (lf 7527046286976412385308)) (node (node (lf 1071961176664227982) (lf 747682759824424974) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8523620447) (lf 108858631127110) (lf 8523620447) (lf 8523620447)) (lf 3547567) (lf 963870387358842924))) (node (node (node (lf 13355901063) (lf 954873084245606472) (lf 13355901063) (lf 13355901063)) (node (lf 1728707) (lf 108862053679174) (lf 1728707) (lf 1728707)) (lf 130307900154029) (lf 1134992876326379548)) (node (node (lf 954862087519248530) (lf 963880284305670216) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 121509793800333) (lf 675616913140924428) (lf 121509793800333) (lf 121509793800333)) (lf 134705544077493) (lf 954873085252239432)) (node (node (lf 7046750245) (lf 1144052859924365436) (lf 7046750245) (lf 7046750245)) (node (lf 119311441649815) (lf 891802890870849572) (lf 119311441649815) (lf 119311441649815)) (lf 17249050865) (lf 98966516121628)) (node (node (lf 1098981675319574676) (lf 85222083657748) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 193520556818512) (lf 3244369) (lf 131952938696748))) (node (node (node (lf 42334217805837) (lf 131955623886932) (lf 42334217805837) (lf 42334217805837)) (node (lf 1630279) (lf 129752774836304) (lf 1630279) (lf 1630279)) (lf 69826438324303) (lf 105564793757742)) (node (node (lf 1286299) (lf 139650862661710) (lf 1286299) (lf 1286299)) (node (lf 100949364644900102929465358) (lf 1062968268711362572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9372058511608756486326) (lf 116561319460942)) (node (node (lf 860169) (lf 138003205914632) (lf 860169) (lf 860169)) (node (lf 15101272265) (lf 7305793449980110340134) (lf 15101272265) (lf 15101272265)) (lf 3350935) (lf 1135012669683630108)) (node (node (lf 1548459) (lf 1062939682415673380) (lf 1548459) (lf 1548459)) (lf 1990887) (lf 3318163) (lf 105565331505198)))) (node (node (node (node (lf 7158066364012550996100) (lf 918829986730311726) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953559197) (lf 107762541953072) (lf 12953559197) (lf 12953559197)) (lf 7449944167) (lf 3449251)) (node (node (lf 5301985295) (lf 109963377229896) (lf 5301985295) (lf 5301985295)) (node (lf 44535120437257) (lf 675614717875765256) (lf 44535120437257) (lf 44535120437257)) (lf 140753663541484) (lf 109964250497096)) (node (node (lf 319523) (lf 1080987069293789256) (lf 319523) (lf 319523)) (node (lf 1744981) (lf 882786896194338836) (lf 1744981) (lf 1744981)) (lf 14020088513050675347516) (lf 131956428505155)) (node (node (lf 26941189316623) (lf 891797947766325260) (lf 26941189316623) (lf 26941189316623)) (node (lf 16980386013) (lf 891820483728162884) (lf 16980386013) (lf 16980386013)) (lf 3490079) (lf 7895990184446622285868))) (node (node (node (lf 1543626759) (lf 123157517598816) (lf 1543626759) (lf 1543626759)) (node (lf 17114325175) (lf 138001863278660) (lf 17114325175) (lf 17114325175)) (lf 9224444023324234301610) (lf 107214464581660)) (node (node (lf 7748434236364146507923) (lf 131955623903316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 59928551710789) (lf 891787498379329544) (lf 59928551710789) (lf 59928551710789)) (lf 16443662517) (lf 117660831973462)) (node (node (lf 1368103) (lf 1144052852273938510) (lf 1368103) (lf 1368103)) (node (lf 9003002017000365523092) (lf 891795196571336726) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445881521099733975230) (lf 9371720694350722990108)) (node (node (lf 1378164161560985618) (lf 882790748645785614) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 778327) (lf 140751985492038) (lf 778327) (lf 778327)) (lf 3293509) (lf 1008911881190768684))) (node (node (node (lf 73735) (lf 112162266267724) (lf 73735) (lf 73735)) (node (lf 46734412128261) (lf 108862053875782) (lf 46734412128261) (lf 46734412128261)) (lf 139104396091597) (lf 105564659540012)) (node (node (lf 188435) (lf 1144024269400817736) (lf 188435) (lf 188435)) (node (lf 1062962225558880396) (lf 972867688861040652) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17114783987) (lf 131954818703432)) (node (node (lf 319497) (lf 738675560167014408) (lf 319497) (lf 319497)) (node (lf 9076770979996205891734) (lf 7305793448880598712356) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304224686273) (lf 1144013271868620828)) (node (node (lf 855784546461073558) (lf 1062934734143586324) (lf 855784546461073558) (lf 855784546461073558)) (lf 15101305049) (lf 3375445) (lf 9371909854331165917228))) (node (node (node (lf 13758472331) (lf 1144031965176905814) (lf 13758472331) (lf 13758472331)) (node (lf 127008023060679) (lf 17181925456) (lf 127008023060679) (lf 127008023060679)) (lf 69826438094895) (lf 963865983540813870)) (node (node (lf 1279055281468375052) (lf 1144030866470584404) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 53331750395977) (lf 6125057700878335901710) (lf 53331750395977) (lf 53331750395977)) (lf 17248985305) (lf 123158389325902)) (node (node (lf 15772000427) (lf 1130533257969762312) (lf 15772000427) (lf 15772000427)) (node (lf 1810643) (lf 118758396723238) (lf 1810643) (lf 1810643)) (lf 3514795) (lf 1080976071224557596)) (node (node (lf 1564843) (lf 91269867372582) (lf 1564843) (lf 1564843)) (lf 1925315) (lf 3514795) (lf 954863188238303278))))) (node (node (node (node (node (lf 90119) (lf 1144014372588208174) (lf 90119) (lf 90119)) (node (lf 2056371) (lf 1130512369261789222) (lf 2056371) (lf 2056371)) (lf 7315693637) (lf 3342691)) (node (node (lf 13758472325) (lf 139654084329598) (lf 13758472325) (lf 13758472325)) (node (lf 1035937878814244998) (lf 138004547862632) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 140203907735727) (lf 109964250480712)) (node (node (lf 8117414155484147122316) (lf 131956429291616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5839167571) (lf 140747018207246) (lf 5839167571) (lf 5839167571)) (lf 17181884632) (lf 963886874261880899)) (node (node (lf 26941055082509) (lf 698136016963354636) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827019) (lf 108857020432432) (lf 1827019) (lf 1827019)) (lf 3424537) (lf 8265105201110486532124))) (node (node (node (lf 9463472261) (lf 1144009971320078382) (lf 9463472261) (lf 9463472261)) (node (lf 12684992669) (lf 16844980272) (lf 12684992669) (lf 12684992669)) (lf 6912794663) (lf 3416479)) (node (node (lf 9597722761) (lf 963882482657837132) (lf 9597722761) (lf 9597722761)) (node (lf 119310502125705) (lf 972868788104249352) (lf 119310502125705) (lf 119310502125705)) (lf 7986896979) (lf 138551552819324)) (node (node (lf 1400995) (lf 1144026463994495052) (lf 1400995) (lf 1400995)) (node (lf 1531270608053633044) (lf 118757188567060) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 9445872513900345131228) (lf 138554572824700)) (node (node (lf 91277957943850287122169870) (lf 137998105378828) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16980353229) (lf 107759119499332) (lf 16980353229) (lf 16980353229)) (lf 3506479) (lf 963869287847215148))) (node (node (node (lf 10134560903) (lf 112163072409676) (lf 10134560903) (lf 10134560903)) (node (lf 565315) (lf 1062957274601717828) (lf 565315) (lf 565315)) (lf 59930162339885) (lf 107212853329948)) (node (node (lf 99516339626131) (lf 131956429209696) (lf 99516339626131) (lf 99516339626131)) (node (lf 59928551661581) (lf 74773770665992) (lf 59928551661581) (lf 59928551661581)) (lf 16980549813) (lf 16107724992)) (node (node (lf 127005875298439) (lf 9371954913417183887446) (lf 127005875298439) (lf 127005875298439)) (node (lf 65426781003799) (lf 747687701318516772) (lf 65426781003799) (lf 65426781003799)) (lf 141304359002337) (lf 783712102304301084)) (node (node (lf 16308953267) (lf 85221681463310) (lf 16308953267) (lf 16308953267)) (node (lf 17114603743) (lf 129749620686928) (lf 17114603743) (lf 17114603743)) (lf 3408201) (lf 1080973873275011116))) (node (node (node (lf 1006739467) (lf 1144026467618766924) (lf 1006739467) (lf 1006739467)) (node (lf 112713432342661) (lf 140750777180230) (lf 112713432342661) (lf 112713432342661)) (lf 9298240007368016167116) (lf 107213927071788)) (node (node (lf 117657878806662) (lf 1135019269169315916) (lf 117657878806662) (lf 117657878806662)) (node (lf 44535523106831) (lf 76972793659404) (lf 44535523106831) (lf 44535523106831)) (lf 17114783927) (lf 954875284275494988)) (node (node (lf 7046832165) (lf 882790748243132424) (lf 7046832165) (lf 7046832165)) (node (lf 14564384981) (lf 90166933454884) (lf 14564384981) (lf 14564384981)) (lf 9482770506746634698944) (lf 131953610424348)) (node (node (lf 9076653868811560468630) (lf 747687708499165220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 876647) (lf 3408215) (lf 105565197287470)))) (node (node (node (node (lf 1597573) (lf 963875885051199534) (lf 1597573) (lf 1597573)) (node (lf 9224227824150015983770) (lf 91269867831334) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15906676933) (lf 3342701)) (node (node (lf 95118293049477) (lf 12886392910) (lf 95118293049477) (lf 95118293049477)) (node (lf 44535120453701) (lf 630578721601978376) (lf 44535120453701) (lf 44535120453701)) (lf 1144046262788374702) (lf 123157382692931)) (node (node (lf 157236471513102) (lf 139654084427902) (lf 157236471513102) (lf 157236471513102)) (node (lf 102158438002440724053245970) (lf 675621313334919188) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1040507) (lf 1144030862041055299)) (node (node (lf 130303739076749) (lf 1130493675819008012) (lf 130303739076749) (lf 130303739076749)) (node (lf 2056403) (lf 129749620490288) (lf 2056403) (lf 2056403)) (lf 3473693) (lf 1080987066340999196))) (node (node (node (lf 10000375941) (lf 9371954891426951331886) (lf 10000375941) (lf 10000375941)) (node (lf 516143) (lf 129752774836272) (lf 516143) (lf 516143)) (lf 16577781959) (lf 3383707)) (node (node (lf 9530605704) (lf 116560447045710) (lf 9530605704) (lf 9530605704)) (node (lf 118760746303624) (lf 891787497708060680) (lf 118760746303624) (lf 118760746303624)) (lf 9224480056519836713138) (lf 112163071557699)) (node (node (lf 125906229502117) (lf 1135039061183922252) (lf 125906229502117) (lf 125906229502117)) (node (lf 119311307415701) (lf 7231862349700968775702) (lf 119311307415701) (lf 119311307415701)) (lf 9335178535360133824700) (lf 1144052856904466556)) (node (node (lf 1071961176664260774) (lf 140754333827084) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1826911) (lf 140751985475652) (lf 1826911) (lf 1826911)) (lf 3359035) (lf 1144013272942362668))) (node (node (node (lf 11208351879) (lf 16107700404) (lf 11208351879) (lf 11208351879)) (node (lf 1614019) (lf 140750642962500) (lf 1614019) (lf 1614019)) (lf 139104396091627) (lf 1008913529384468508)) (node (node (lf 117110136348821) (lf 918844288031883336) (lf 117110136348821) (lf 117110136348821)) (node (lf 130305886871749) (lf 140746616012808) (lf 130305886871749) (lf 130305886871749)) (lf 139104664461525) (lf 139651064529022)) (node (node (lf 1035927981061849222) (lf 1135039062526099552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311441748119) (lf 747687705076613156) (lf 119311441748119) (lf 119311441748119)) (lf 17249067201) (lf 105565197139996)) (node (node (lf 134702322458773) (lf 1130534357884059662) (lf 134702322458773) (lf 134702322458773)) (node (lf 193520556818512) (lf 17181638760) (lf 193520556818512) (lf 193520556818512)) (lf 3457359) (lf 9371864818334892130348))) (node (node (node (lf 42333143932939) (lf 138550545711182) (lf 42333143932939) (lf 42333143932939)) (node (lf 8412634141899923931268) (lf 16846094416) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9298226494919463764140) (lf 131954482970668)) (node (node (lf 188425) (lf 123158187999310) (lf 188425) (lf 188425)) (node (lf 61028197523471) (lf 1062926485121794060) (lf 61028197523471) (lf 61028197523471)) (lf 140204310421687) (lf 131955087138892)) (node (node (lf 401417) (lf 85221278613512) (lf 401417) (lf 401417)) (node (lf 123709622493385) (lf 118758396264486) (lf 123709622493385) (lf 123709622493385)) (lf 3260675) (lf 105563585888284)) (node (node (lf 11585104751533025017898) (lf 891802896575283236) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 1990885) (lf 3391835) (lf 131953476354094)))) (node (node (node (node (lf 1597575) (lf 1144019870146347054) (lf 1597575) (lf 1597575)) (node (lf 8389107741) (lf 1071947981182058534) (lf 8389107741) (lf 8389107741)) (lf 15369543845) (lf 3211639)) (node (node (lf 1171471) (lf 16107700406) (lf 1171471) (lf 1171471)) (node (lf 44535120453641) (lf 666607518621007880) (lf 44535120453641) (lf 44535120453641)) (lf 140753663541484) (lf 12886392867)) (node (node (lf 1843393) (lf 1080976074177347656) (lf 1843393) (lf 1843393)) (node (lf 16309215443) (lf 738671709728833556) (lf 16309215443) (lf 16309215443)) (lf 2056427) (lf 131955758227542)) (node (node (lf 1062952877763674252) (lf 137998104920076) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9224371956932425629850) (lf 17181638704) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408159) (lf 864786797509853228))) (node (node (node (lf 13221666949) (lf 12886393012) (lf 13221666949) (lf 13221666949)) (node (lf 12953575599) (lf 891820488761327684) (lf 12953575599) (lf 12953575599)) (lf 7449976939) (lf 109964249595939)) (node (node (lf 10134659219) (lf 138550679928910) (lf 10134659219) (lf 10134659219)) (node (lf 15772262603) (lf 882780299124572168) (lf 15772262603) (lf 15772262603)) (lf 1675403390463279188) (lf 13087801422)) (node (node (lf 1026915284114751620) (lf 131956428505166) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8117540287063797563540) (lf 882787995705966614) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141304358953199) (lf 7895981168451274506268)) (node (node (lf 8781505959233624260750) (lf 1130494775464869902) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 794719) (lf 140750776565830) (lf 794719) (lf 794719)) (lf 3178821) (lf 131953610555436))) (node (node (node (lf 13356032135) (lf 1008916279774150728) (lf 13356032135) (lf 13356032135)) (node (lf 1613893) (lf 138001997496390) (lf 1613893) (lf 1613893)) (lf 139104396091621) (lf 1135014318951071772)) (node (node (lf 954862087049461892) (lf 1008916280579457096) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 130305886822541) (lf 6125057699778824273932) (lf 130305886822541) (lf 130305886822541)) (lf 2023543) (lf 963880277192015907)) (node (node (lf 401447) (lf 698134917183275016) (lf 401447) (lf 401447)) (node (lf 9076798002144061571270) (lf 90165322580004) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17249050849) (lf 963869286773473308)) (node (node (lf 1098977826827436180) (lf 882790749048438804) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 23623114832) (lf 3277139) (lf 1144008871808450604))) (node (node (node (lf 9887797121270128132100) (lf 1144030865665278036) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 47834058006599) (lf 130852286480464) (lf 47834058006599) (lf 47834058006599)) (lf 69826438324271) (lf 107215270035502)) (node (node (lf 1269907) (lf 1008922877649223764) (lf 1269907) (lf 1269907)) (node (lf 44535523156041) (lf 140751985016844) (lf 44535523156041) (lf 44535523156041)) (lf 17249001717) (lf 117653516173379)) (node (node (lf 3154485291) (lf 85221278810120) (lf 3154485291) (lf 3154485291)) (node (lf 1008925627905638600) (lf 972885282792177702) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3416479) (lf 1144019868938387484)) (node (node (lf 1548443) (lf 1130533259848810532) (lf 1548443) (lf 1548443)) (lf 1892547) (lf 3375457) (lf 900819992709759022)))) (node (node (node (node (lf 1089541) (lf 1080976072432517166) (lf 1089541) (lf 1089541)) (node (lf 16980123837) (lf 138001863180336) (lf 16980123837) (lf 16980123837)) (lf 7047274567) (lf 3187075)) (node (node (lf 9961593105863866925062) (lf 1008916279908368456) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 57729259970569) (lf 738665108900970504) (lf 57729259970569) (lf 57729259970569)) (lf 17181843694) (lf 13087719502)) (node (node (lf 352291) (lf 9298167929425630068808) (lf 352291) (lf 352291)) (node (lf 64327135158341) (lf 972885281584218132) (lf 64327135158341) (lf 64327135158341)) (lf 1711436586065756220) (lf 1135030259721961539)) (node (node (lf 61026184060967) (lf 85221547048972) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101304989) (lf 972886384317087812) (lf 15101304989) (lf 15101304989)) (lf 3522847) (lf 9371729710346070769708))) (node (node (node (lf 2617368583) (lf 16107618484) (lf 2617368583) (lf 2617368583)) (node (lf 17114325167) (lf 118760410406980) (lf 17114325167) (lf 17114325167)) (lf 1941613) (lf 100066027659292)) (node (node (lf 1220629) (lf 1008923976489762902) (lf 1220629) (lf 1220629)) (node (lf 59928551710733) (lf 972886380290555912) (lf 59928551710733) (lf 59928551710733)) (lf 139104664576213) (lf 123158187999299)) (node (node (lf 6912532487) (lf 1080987070099095636) (lf 6912532487) (lf 6912532487)) (node (lf 9003002018649834291348) (lf 1153030366324899862) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 9445881521099197104318) (lf 810743600907665436)) (node (node (lf 12282405043) (lf 891797947900542990) (lf 12282405043) (lf 12282405043)) (node (lf 8523604047) (lf 140750776762438) (lf 8523604047) (lf 8523604047)) (lf 3162439) (lf 131954281644076))) (node (node (node (lf 598025) (lf 954875283268862028) (lf 598025) (lf 598025)) (node (lf 97926681079912863791333380) (lf 138001997692998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104396091565) (lf 107215270019116)) (node (node (lf 188423) (lf 112163071574092) (lf 188423) (lf 188423)) (node (lf 1062970472097464460) (lf 738667311682322444) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16577880279) (lf 1135017070347386952)) (node (node (lf 860199) (lf 747682759421771784) (lf 860199) (lf 860199)) (node (lf 9076798002144061472918) (lf 882795693897973796) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141304224555201) (lf 105565331357724)) (node (node (lf 1107989974220161190) (lf 85222217875478) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 17248821469) (lf 3424597) (lf 1080987067414741036))) (node (node (node (lf 112710479093899) (lf 131956429193312) (lf 112710479093899) (lf 112710479093899)) (node (lf 118210990497927) (lf 16846094440) (lf 118210990497927) (lf 118210990497927)) (lf 140203907735787) (lf 963877534318641198)) (node (node (lf 156132597465100) (lf 1008923977160851542) (lf 156132597465100) (lf 156132597465100)) (node (lf 1513254010252525640) (lf 738668407435853838) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 140753999134936) (lf 16107724878)) (node (node (lf 11745452171) (lf 1071941932593037320) (lf 11745452171) (lf 11745452171)) (node (lf 1810635) (lf 140748629278758) (lf 1810635) (lf 1810635)) (lf 3195149) (lf 963856087936253980)) (node (node (lf 1564827) (lf 137999849750566) (lf 1564827) (lf 1564827)) (lf 8929278100447367282850) (lf 3162467) (lf 963870387493060654))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918839888777412654) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400987) (lf 91269867634726) (lf 1400987) (lf 1400987)) (lf 7315693605) (lf 3211625)) (node (node (lf 11611119757) (lf 1144052855897833596) (lf 11611119757) (lf 11611119757)) (node (lf 8486466154191170060422) (lf 130852286480488) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 140203773485231) (lf 112163273736268)) (node (node (lf 4228046863) (lf 1135030264285593696) (lf 4228046863) (lf 4228046863)) (node (lf 7718215763) (lf 140751985033230) (lf 7718215763) (lf 7718215763)) (lf 17181868248) (lf 1008922877850550356)) (node (node (lf 59926672416805) (lf 1130481581190922252) (lf 59926672416805) (lf 59926672416805)) (node (lf 2056415) (lf 108858631045168) (lf 2056415) (lf 2056415)) (lf 3375389) (lf 1080981568782778396))) (node (node (node (lf 10000343173) (lf 1080981569990737966) (lf 10000343173) (lf 10000343173)) (node (lf 16980091053) (lf 16846094384) (lf 16980091053) (lf 16980091053)) (lf 16577847527) (lf 3506557)) (node (node (lf 1171597) (lf 1008918478931624012) (lf 1171597) (lf 1171597)) (node (lf 119310502109321) (lf 747672311913824264) (lf 119310502109321) (lf 119310502109321)) (lf 16577896691) (lf 139650191573059)) (node (node (lf 1466531) (lf 1080981572004003916) (lf 1466531) (lf 1466531)) (node (lf 1531287650685304852) (lf 81370840432660) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 9445872513900345131196) (lf 139654083887171)) (node (node (lf 131403384971431) (lf 1062934733606715404) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832738461) (lf 1107993268392165444) (lf 14832738461) (lf 14832738461)) (lf 3244337) (lf 1008905284121002028))) (node (node (node (lf 11208302727) (lf 12886376526) (lf 11208302727) (lf 11208302727)) (node (lf 581699) (lf 1130533261996294212) (lf 581699) (lf 581699)) (lf 68726792233005) (lf 954870333855924252)) (node (node (lf 117108525670547) (lf 1135030263614505056) (lf 117108525670547) (lf 117108525670547)) (node (lf 12249124497688531386436) (lf 140746615816200) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16443547861) (lf 138551351017539)) (node (node (lf 819750800901554310) (lf 1135039061855010902) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12617996332616565440534) (lf 7231871364596804927524) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 141304359002305) (lf 7895990175650529263644)) (node (node (lf 16308920467) (lf 137998239596558) (lf 16308920467) (lf 16308920467)) (node (lf 17114587351) (lf 17180721232) (lf 17114587351) (lf 17114587351)) (lf 3391821) (lf 918828887218683948))) (node (node (node (lf 9597722763) (lf 116560312827982) (lf 9597722763) (lf 9597722763)) (node (lf 125908377247941) (lf 140750776918086) (lf 125908377247941) (lf 125908377247941)) (lf 9298240007368016167084) (lf 963864884029186092)) (node (node (lf 117659959222418) (lf 1144026468424073292) (lf 117659959222418) (lf 117659959222418)) (node (lf 61028331806735) (lf 882782499758440460) (lf 61028331806735) (lf 61028331806735)) (lf 16577781975) (lf 963882476215304259)) (node (node (lf 303113) (lf 1130511267736879112) (lf 303113) (lf 303113)) (node (lf 123709622509769) (lf 118758262505508) (lf 123709622509769) (lf 123709622509769)) (lf 3162371) (lf 1135007172125491228)) (node (node (lf 516157) (lf 90170355744804) (lf 516157) (lf 516157)) (lf 106994141370981130044981282) (lf 3424599) (lf 918833291707645998)))) (node (node (node (node (lf 1138823) (lf 1008911881324986414) (lf 1138823) (lf 1138823)) (node (lf 1548349) (lf 137999850209318) (lf 1548349) (lf 1548349)) (lf 15906676901) (lf 3285391)) (node (node (lf 112710479093893) (lf 116561118937172) (lf 112710479093893) (lf 112710479093893)) (node (lf 57729259987013) (lf 7305577260705321746440) (lf 57729259987013) (lf 57729259987013)) (lf 1144046262788341934) (lf 123158390014048)) (node (node (lf 1581213) (lf 1144052856703139964) (lf 1581213) (lf 1581213)) (node (lf 14430150867) (lf 675621314945531924) (lf 14430150867) (lf 14430150867)) (lf 2072827) (lf 1008923970718318659)) (node (node (lf 846771849111306380) (lf 747682759690207244) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728667) (lf 17180524592) (lf 1728667) (lf 1728667)) (lf 3490077) (lf 1135039057962696732))) (node (node (node (lf 11074117765) (lf 1135039059170656302) (lf 11074117765) (lf 11074117765)) (node (lf 8523341871) (lf 138004547862576) (lf 8523341871) (lf 8523341871)) (lf 16577781927) (lf 3408255)) (node (node (lf 1543675923) (lf 117659958689870) (lf 1543675923) (lf 1543675923)) (node (lf 118760746287240) (lf 118756382998536) (lf 118760746287240) (lf 118760746287240)) (lf 2007157) (lf 112163273834572)) (node (node (lf 125906229436549) (lf 1144046260438679628) (lf 125906229436549) (lf 125906229436549)) (node (lf 121510330671253) (lf 7305649325995941199894) (lf 121510330671253) (lf 121510330671253)) (lf 14093884496544902398014) (lf 819749700650762268)) (node (node (lf 1071952929991475342) (lf 698139315632504846) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510338135) (lf 140750642544708) (lf 6510338135) (lf 6510338135)) (lf 3391803) (lf 105565331488812))) (node (node (node (lf 13355835527) (lf 138551351476348) (lf 13355835527) (lf 13355835527)) (node (lf 1630403) (lf 140750642700356) (lf 1630403) (lf 1630403)) (lf 132507057873101) (lf 131951864864796)) (node (node (lf 810733704834072708) (lf 109964048318536) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 112713566560397) (lf 972858892767887372) (lf 112713566560397) (lf 112713566560397)) (lf 139104664461493) (lf 918844288233209928)) (node (node (lf 3288653861) (lf 1144046261780856928) (lf 3288653861) (lf 3288653861)) (node (lf 122610110881943) (lf 8781397866791225835556) (lf 122610110881943) (lf 122610110881943)) (lf 141304358904033) (lf 900818891990171676)) (node (node (lf 846776247694688404) (lf 698140415546802196) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 193520556818512) (lf 1108015258624950376) (lf 193520556818512) (lf 193520556818512)) (lf 3178833) (lf 963864884029276204))) (node (node (node (lf 42333143932933) (lf 139650057355342) (lf 42333143932933) (lf 42333143932933)) (node (lf 8412670170696942895236) (lf 10402725968) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9298240007367613317292) (lf 1135014320024813612)) (node (node (lf 172041) (lf 16107700302) (lf 172041) (lf 172041)) (node (lf 100949364644900102929465414) (lf 140746884251660) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140204310323383) (lf 1144026463994478659)) (node (node (lf 860209) (lf 137997836746760) (lf 860209) (lf 860209)) (node (lf 15101272277) (lf 91266444820518) (lf 15101272277) (lf 15101272277)) (lf 3293443) (lf 963875883843239964)) (node (node (lf 1564861) (lf 90170356203556) (lf 1564861) (lf 1564861)) (lf 1876163) (lf 3440987) (lf 1135006073821823022)))) (node (node (node (node (lf 1597579) (lf 900815588220796974) (lf 1597579) (lf 1597579)) (node (lf 12953559221) (lf 1130534359494672422) (lf 12953559221) (lf 12953559221)) (lf 1099008066820014244) (lf 3252619)) (node (node (lf 5301723147) (lf 138551351492732) (lf 5301723147) (lf 5301723147)) (node (lf 57729259986953) (lf 7305586267904576503816) (lf 57729259986953) (lf 57729259986953)) (lf 140753663541484) (lf 12886392899)) (node (node (lf 15033958556) (lf 131954817744968) (lf 15033958556) (lf 15033958556)) (node (lf 14430134419) (lf 118757188304916) (lf 14430134419) (lf 14430134419)) (lf 2072701) (lf 1135024762163740739)) (node (node (lf 1062952877763625100) (lf 882790748511567884) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101305045) (lf 1108015258624950320) (lf 15101305045) (lf 15101305045)) (lf 3440927) (lf 7527055302971760164908))) (node (node (node (lf 13221798021) (lf 112162401321036) (lf 13221798021) (lf 13221798021)) (node (lf 17114341567) (lf 1130512371275055172) (lf 17114341567) (lf 17114341567)) (lf 16040960235) (lf 116561319460899)) (node (node (lf 12013707411) (lf 139650191573070) (lf 12013707411) (lf 12013707411)) (node (lf 13758980235) (lf 972885280778911752) (lf 13758980235) (lf 13758980235)) (lf 16980549875) (lf 116561320345684)) (node (node (lf 1026919682161262724) (lf 138554572243022) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 9003002018649834406036) (lf 882787997316579350) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9445881521099734106334) (lf 8264916049926136627228)) (node (node (lf 3288719405) (lf 85221681004558) (lf 3288719405) (lf 3288719405)) (node (lf 6376054863) (lf 118760544206918) (lf 6376054863) (lf 6376054863)) (lf 3195205) (lf 105564659630124))) (node (node (node (lf 7305658333200028598407) (lf 131954818580552) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 46734412161093) (lf 118760544624710) (lf 46734412161093) (lf 46734412161093)) (lf 132507057823949) (lf 1144000075715338268)) (node (node (lf 954862087519248516) (lf 131954818678856) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1062970472097464516) (lf 738667307924226060) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 69826975260759) (lf 963880284506996808)) (node (node (lf 3288653833) (lf 698136016694919176) (lf 3288653833) (lf 3288653833)) (node (lf 8191327264458147414166) (lf 118758262046756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249050817) (lf 1008905283047260188)) (node (node (lf 1098981675319459988) (lf 891797948303196180) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 15101321433) (lf 3293523) (lf 1080980470344876076))) (node (node (node (lf 10537246859) (lf 1008923976355545174) (lf 10537246859) (lf 10537246859)) (node (lf 56630151012359) (lf 138004682096720) (lf 56630151012359) (lf 56630151012359)) (lf 69826438291535) (lf 918841538044854318)) (node (node (lf 1269899) (lf 131955623985236) (lf 1269899) (lf 1269899)) (node (lf 53331750412365) (lf 6051198666989325418510) (lf 53331750412365) (lf 53331750412365)) (lf 16577896665) (lf 117660831105102)) (node (node (lf 11745468587) (lf 137997836943368) (lf 11745468587) (lf 11745468587)) (node (lf 1558312547588390986) (lf 118758396526630) (lf 1558312547588390986) (lf 1558312547588390986)) (lf 3449251) (lf 8265042150715703230492)) (node (node (lf 2056381) (lf 1071946881670430756) (lf 2056381) (lf 2056381)) (lf 1892515) (lf 3408225) (lf 918834391219273774)))) (node (node (node (node (lf 1409392645) (lf 9298077843139431333934) (lf 1409392645) (lf 1409392645)) (node (lf 12685058221) (lf 108862053597232) (lf 12685058221) (lf 12685058221)) (lf 7047274535) (lf 3219847)) (node (node (lf 11745222795) (lf 131954818596936) (lf 11745222795) (lf 11745222795)) (node (lf 57729796874249) (lf 738665112659066888) (lf 57729796874249) (lf 57729796874249)) (lf 17181843692) (lf 116560447045699)) (node (node (lf 417827) (lf 9371954905720602493000) (lf 417827) (lf 417827)) (node (lf 64327135158293) (lf 882786897804951572) (lf 64327135158293) (lf 64327135158293)) (lf 1711436586065690684) (lf 1135030264486920288)) (node (node (lf 61026184060943) (lf 118757658820620) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832804045) (lf 891820485338775620) (lf 14832804045) (lf 14832804045)) (lf 3309861) (lf 100067639132204))) (node (node (node (lf 4764852231) (lf 138550680387708) (lf 4764852231) (lf 4764852231)) (node (lf 17248559293) (lf 138003206406212) (lf 17248559293) (lf 17248559293)) (lf 68726792478797) (lf 105563585798172)) (node (node (lf 1946329107) (lf 131955758121046) (lf 1946329107) (lf 1946329107)) (node (lf 59928820162629) (lf 891787499989942280) (lf 59928820162629) (lf 59928820162629)) (lf 139104664576181) (lf 123158390112352)) (node (node (lf 10847144907794593103878) (lf 1135039061720793172) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1761367) (lf 82470352060438) (lf 1761367) (lf 1761367)) (lf 9408965512754617893054) (lf 819750800162406428)) (node (node (lf 12148170899) (lf 1130512367651176462) (lf 12148170899) (lf 12148170899)) (node (lf 778319) (lf 14496366672) (lf 778319) (lf 778319)) (lf 3211591) (lf 1135012670757371948))) (node (node (node (lf 13490004103) (lf 963882482523619404) (lf 13490004103) (lf 13490004103)) (node (lf 97926681115943859833552900) (lf 1062958374113345606) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 132507057627309) (lf 900827139401121836)) (node (node (lf 712727) (lf 963882483328925772) (lf 712727) (lf 712727)) (node (lf 8707854107422429315212) (lf 891789696731316236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577880247) (lf 1144024264971190339)) (node (node (lf 7046750217) (lf 1130494775062216712) (lf 7046750217) (lf 7046750217)) (node (lf 9076798001593970114710) (lf 972886382169604132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17248952545) (lf 100066027749404)) (node (node (lf 1107989974220161174) (lf 118757658902550) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 17248821465) (lf 3473749) (lf 1135039059036438572))) (node (node (node (lf 112711552835723) (lf 1135030263480287328) (lf 112711552835723) (lf 112711552835723)) (node (lf 127008023044231) (lf 138004548747372) (lf 127008023044231) (lf 127008023044231)) (lf 132507192090799) (lf 1008901980485607470)) (node (node (lf 156134677913620) (lf 131955758202966) (lf 156134677913620) (lf 156134677913620)) (node (lf 1513262256791076936) (lf 738668411193950222) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 17181884660) (lf 138551552344142)) (node (node (lf 15772016811) (lf 1130534357481406472) (lf 15772016811) (lf 15772016811)) (node (lf 2056413) (lf 1153052357631524902) (lf 2056413) (lf 2056413)) (lf 3244301) (lf 131951864954908)) (node (node (lf 2056383) (lf 882796796832153638) (lf 2056383) (lf 2056383)) (lf 7315726437) (lf 3195235) (lf 1008906383766847534))))))
set_option maxRecDepth 524288 in
private def p18134 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfe456b40af80762d845ad8ad9162209143028065015e16d42b380df0da918160108604965b011c1438063005600945964afb95f62bfc0ac8afc95ef03ac57b49138be2011c1438b5516ca18022b5c56b0139160e19089128ad7160c2b54b2f866a0e2c16c43f98042181420e83f8965b2b445988b2f165a1074172803f00420fe43024b458ba616e2316c049050518960aa8b4a8c3f0adc03443e384ba0f8c13c461d83c6002c02280e48c332d845a4815916a5185e56a82c1168d18063008b6105322d6a308c41d04f10bfe20e8279187e0bfa307cbd3048118161608c3a8c07141c25385048c030a4c1468b5c8bf7103413645f996a605bc5b045f382de2d5a03bc077003517c62f88b5902aa2d322f8c15d02de2d122f7c42b02950a1e21882868b67093462a41298a1630c208cc1190251097e122825e827f046c09f45338a1a14ca297c50d0a5d147e285851e8a631434298459d8b6616722c8c5b30b2116c62fd85f88ae316c42b845a98b6216a22d5c5f30b5515be2f9856e8b9318442e445af8c4a16ba0f6c62503d9171e31285c68bab18b42ea456d8c1e15b20ddc60f037517b630786188ba7185c2e9457d8c3e15f22b3c61d0acd0f9e30283e68bd7180c1f345d98c020f9a1bbc5f106ed175e2f783768bab17ac1bb45af8bda0dda186c5d9061916ae2eb830c8adb175418641ed8b5e07b20ddc5ab0375001e2b680068ad715ac00345678ace001a2b7c56f000d15c62b880068083109402082e504f131f62148280884700fc21141d7849e075a09cc12102710c4628983108a57143c2954c33877e30ca615c24d185530b62888c2c817703d405d44ad8a2612b229bc5110a6d14ee288853a8a7b144429e414b8246052a0a4c123029104160798104826f048409b4133824204ca09ac1210269051e091814684d709341354271849a09c221dc515087514a628785288a4f143c29345258a1e1492143c24f050d04c609081308a5b143c2964c7b842a1472136c24d04d909a61268268986b08ec61a45e7849a179a5f2c3a517c931e610081fb03b9065e00d83f50295064e0c981f3032d31de275850298eb10b46094c738092304a638c42918250fe61fc82788bfb08e42fe4b658056018a5aacb5502de2d922d1c5b10b4531be15b82dc984700ac15381e2865f0f1c6114329865e0ca229ac4370a6a122a636c055180d31ae2d183e70b621812613c3b3184d182630f86088b0318742c04c5f831210141628c5e98d3009c03145ad8c5a16b40f6442388460bb413c4bff82462ffa19ec4eb03c10ce619c837b0679319e275835a84df09341374c6584f2318e04e85830b81318610081aa98bf10d422543f787ea0fdc00d4c5d89b60ff22ffc61f0bfe0f9a0a6c1230299316e2c4859498b305fc1064c578bee0f3a2dfc32d01a10fe62db85be86bb0fe4248435b86b60e0c1ae4c1180aa304262ac4a708220ff2195c4110656188a0f1c04500c507860f081f903c5160e30b8582850b00240724281849e0a020ebc04f050907560eb81f103a9314e5eb810a97ff01545ff4c21909e084c3d040e986fe0de411d853a81cf03a400880e688df1394610446b824200bc09843eb88de0fac2354139882a04e2194c3290729314611c81da989f02d40724bf7881a2fda626c0cd03a5312e11a8c0a989309341cb839904e10c4618884ac988f04940bc801a8027004c1fe4279848e09e2622c1bd0419310e01a80d09883048c21583fc8b4f185c2d34c3f8b7a173a4b5c29f052625aa30dc1770355177630d85dc8c470934153802b04dd12ae1fe851309560e522bac6230aea30f62fb83d084bb091412e45bd8c3a16f228dc50b0a3530ee12284010532097261cc0b501a130de1cf826105b130d628883c709e214ea619c22d01360432618c213088e147a617c50f0742130c2964c2d846e14f21a4c3490aee165a295c3a50a55035e28785290a56129c20583fc81a7034c00580d6985700d41354c298a22136c29d83830959309e1e98531184b18ac2fa45858c361612611c23d0a7d308611d8538983f07141064c1d873e0b7260dc4cb0a0530660de81dc982f00d406a453f8a2214fa60ac24d024200dc00d49cb939a272c1ca45e7882a00dc13645bb8be616ea2d0c0b7041915ce2b985a080d303dc03445938bce164a141c24f0505304e12782849823093c60847d1876a0efc3e84c0f981e164a2ccc47103610bc617885798af2166228cc50b0a3130462188284981f18b42fa4c0d8196031c00d4c0b82ee06c2604c39f06690a261278288980f093c2188288980b117c16d4c03861e0cea2bfc5b90c2e15fa2e5c62d0b953006287852a8b6f187c2db4bff886205322f1c62d0bc517362c485f68af315e42e64bfd97b617da2f3c62d0c4115de2bb85e697f70e9416f4bf984322f9a29cc5110a712fde21b846697eb109c2454bf382ee06b25f8c3f307f2122a5f7c3e907d6122a5f6c57b0c4d2fae035843d17cd2fa6092812704192f9e0bb819497cb143c11384630a591476285851c8b1318942c44be384a2094c1ca4be1860a0d225efc0bd095e0cda2fec1bd091f05dc10f820c891b12341f8848e8ad315a42fe83e697bb0c3c19b4bdb8c4a188a5ecc62d0b252f5e318859b8bf6166a315c62d0c552f56035819497a707c40ee458f843e06422bdc57b0b1d) (ReplayFast.packedGroup 6 0xa40fa8203039e1e8a306c955005215ca139c27302e2268a139c96504e60e4c1c082dd00b2101c52281f5040e0654056860d012a062402c80f70f96127c50a87c312fa0abc1ef87c90fa2028c654848504621f3250ac28b053e2d7c52d497d806e03dc05181a9198509ce1c9838105ba062402c840703ea081c0ca827312ca02b404a860d052a1f2c3e1849f055a0f7c3e483b5195208b41188797090a1f324b2c2c30c1b05c4537460b80b202b22bfc2c50afd101e0b684068b53182c2dd825c880f2914203825502c22792203ca1512aa062410381fd080e06c44be896518be18342d481b9833206e250ac20703fa101c4fbc0a9036125f6054897c93cb279401b802b12b527964b2802913d5101e50a840713ca27da543c3b5195127de4ad817113dd27962038163131705944ba4407942a101c2b9c98b02ca268a203c3810726291401582df03ea081c0ca8a1513ee32fc015840713d60b143cb819d19922792203c02b02ca101c1628a40880f101c21a801d089618342b9811893ef27dc0b28a86942b29140148a1512fa05c45434a1587020e4c07b80f5182a0b7c522802903ea081c0ca8cbd01ee062466382c50f2e33240518a1499931e5c1c481fd029610bc29f87cd08f61f1a663c96502e22902662c35103bd2a0e4f98165150532fe6628cbf134d33160c2818913e52856662819f03362852662c39307120e041c789b3033a272a522c1f5040e06541c98381148a28b44c98cc505ba279c0c586610586288a662c1f5040e0654660c0f501ee3312522ccc103ea081c0ca80f501ee29140c381891316331609a812107de006a522c1f5040e06546608a4507020e4c16f89970cc303d407b86610cc6006a4cbccc505860afc4cb4cc5933a0b1451c4a4583ea081c0ca8a4501ea03dc60a8cc3998605940ac89e4998727bc0a78a0c998307d41038195148a03d407b8a111982006c0908cc2998307d41038195148a28446608cc3829e27ca660c3ef026929161c980f5070203dc091801b049a0fbc16f8cc1134e291409a89f2948b093452281850cc60b045394cc187020e4c12682df19820e041c9824d05be061c3318cc3132e0afc4ce4cc3849a330a660c3ef049a33040c4866319870b141618a38998304d44c54cbf830e262a65ec0290066255407789888213037c0844cbb80e6040222bc4831825113e227845707f9324e2a98c929973154c11483a9194e300425b8cb0996f049409181aa996b05f40d84cb3849a094416b4cb188aa11341fe4caf875e0ecc4814cad8b9a0f4a655c27b0551023e0478104995304345d2cc0f07a12b165d28ac505222eca653c2290a510c9e1828326994b0ea464941b389c60f1c29d41af836607ec0d745b18b6204a2651c45b05ad328618285d4993f153c64dc4851935327663c81ac993708f429e40bb862e02ea64cc21d1801325e1bd835897e308c41e085308b4b02f45f84599812a16620d2c5a5034904ce2078132992b139429d45a58b361692649c229180132462a4848508dd323e2aa8c8d898a14a2628c14118a1322e12d82590ade17aa5e7c45908a20ff2041c227179d01e60418079003532262758358990f06f40e94c85870a0b72641c40d04dd320626a80d903c131fe1c582dc98e30acc1634bcf87362f3a0a4c42b0291318e242823d035a01340d84c558c5614c261fc141014206aa5e7c559179d30ee0c7840f026d30c610a843d0a3d301e187835697e312bc0e94bd3809a006a5e7c45d180116c631385b1079915e622f808b03290bce2bc82f2965b109c5964b9797ae04325b5c47b0a612d9e03580fa96cb036426a81de96c3014c1414b5f809e31c2057c04d015d2d2e20a8b4a96bb00cc20981cd026d2d6e018826a969b105401b8270969700dc1374409881209725a4c2b508752d1e0de81de95ff10c40a54afd972e05bc5e74afb837a08e40ef4add87d2304a56ac02900c5244e10f8be68c33022c16d4617808e018a17fc2e505fd17060a6814b026e17f409a43f9882a04da170c415026904c6014813085b70b6c1be82e0815f06a42f7403d807a2bfc0b78afc807b2d54057828b007a170415383f916ba00fc17285f301562b722fcc233048117ce01082c107c5170e1e885af0bed0f8e17e85d10b9e16dc2de83e287f300fc172816f07f117062f98b66884700fc211819f18c516d60de81ce884b10bc0a5403d815e00f415285f8807b00f45af441782fe0ff2198c493082d01061988270807b00f40238c06807b2bec057828b16aa00f4172803f00822d2c1538b4d083a09e42e085d30156185c17e4041815e0a2c01e8b550082170c2d18425007e16d40cd813e87f302ac1fc45b582ba2d6201ec0af05162d5401e8b4900920a8c4898b4d01562d1c30b8ad505fa2d14302457f880a0194010818900ea15fc12e403d96aa02bc30c828b054602ac0248b5b02b2066c01e85b516ba2b7403282c1013a16042e782fc96b72d645a88ad7083e2d645a7c6050b6e181c200843296630f2c08b4b2d97e213ca588c39b0a492be60228c4e95ef17542c34335872e0cd2489c2e7051210a45a745b585ce0a242148b6a815f18742f88047015e2be4031802715ed02be2f88047050e244c30e8b55165a00ec031801d0056009401380af05ca16d41fc46d5987e0bf22dac16f01d62c521fccb5916a2)) (q (ReplayFast.packedGroup 6 0x70410649df849a093c15449dd825a064a4edc03104e1274e02381469397033408249c989120ff24e2c4ed07f9270663d80bd095e0ce24dec38b05ad024610f80cd012204124ddc3fd1366050c0ee49b7896217fa4d9c4df09d20ff24d8c21f025a05dc0c849ab88fe120c1fe45f3851a17ca4d3c50d184d264e2658992880f0ebc5f041b98372101a084c3bb021116ae12585aa8adb092c2b6430d84960c320ddc11f0375268e1088cba8a5f0f0429747d184461f42204c2150201008e0118408933f0ea4649404188220102170c03705c126761d48ca6850f01541434139806e04e24cdc23117b218ac1e0852f0216135406c8358932f032c0824993837a3132297c2310a5d169610a858917b603fc2d28c7a931f030c4c5c21501fd03ee16b82db071601ac19d80bd01f5261626f84e9089d25f61e2823b0a7525e61cc83e092d30ecc1e8496589960cda4aec3af07a1256e4d0899f07290d261a4810a92af0eec06f810a92ab0f44488cc250a5d206e15983768fa313142934067835a06c40338bd2865300d41948c828f9308f424285388f87138462e42d1859a0b441ca47a38816097a020c0350081182e07a80f70c151cce26185288dc7295c51e828d14d506e60dc8a53051e28e233cc2ed14a519ae07689de802700540094661814e0182306c38903fa151429e460b824200bc00d401d872600721fbc17302da28a21c9c60b0b7e0e4c1fb860d02da03b44ee460d8726182c2df83f700c201440ad816d13f516fe01785be8c170e4c305896102c2256a305c16702da279a211c0350845101e2038a6e8b7f103c0c68134872716fc1c98a2902aa28322dfc39302de05744fd4393808e0e4a203c60d14b50e4e0558060803b29cc00e89a7145a02ac0b68978803b16fc4bc8393139201ac00e804b080d16fe1c989c900d616fa1c9c06b0c1625e41c982e514be012400e43938cc2284404a8393070201ac16e820703ea03cc0fe8195145a06ac0cd8745103601cc3cc46618c1625e403580470039182e04a806b0c15174e1e0810c8b7f010c00e45bb806633022dcc2150a3d169e2be82e705ca29822cfc05515fd15f61c9838907020e3c4e089cb05c626f217fc29305fd108e07a80f30b7d101e07689e287ef01841fb8957009a25744b0815912e90fde04a80ac8233153429d407589c60d52030c06107ee29ba030c0750b76048c33c857d00c204640dcc293053228d208cc0610afa16ec08c842b02960664203847100ea048c33c813b037228d42d3841d007e01941728c64837303dc07a85bb024606e400d857d0232101c1c9838100ea19e416c801d03ea03cc0fe82c10c0a1bb42dc84930ba60c041e58422837301840dc857d0b7601d40918679023202bc20380290b3e0b0430285b90ba60bf40b289b105ca27b2030c5bb00ea048c08c842b01ea03dc12780610035167e014866a8afb16ec1c9838100ea048c33c82d9023202bc0dc8407040e03d40fa80f714820b042be824f003600a40c789ef030a1e8a2bec9c50cf2290407a80f714b60a3417286e30f922442203c3f71345046603a85bb024606e407a80f7023229bc203824f003600a42b9c16516a9101e08c8a6f14ea01d42dd81230cf228e44ce81b914a60a3c203859e823301d42dd820703fa15cc01481190e6515ce0dc80750b761f441c98381024619e416c801d040e07d40c786610ae610c4030c061182515ce1c9838105b215f43e3866b058215ca335ca4102ca27aa2bec57d0cd60b0403087c3051a0a6452d466b946a0b8c524466181ea03dc00d866107de0fec23684690cca127417b85590cd51f460c087d1005233023e8c573030a05bc4f747c980c2006a399c9f70295001616080048cf303d407b824d0056006a33bc5410a5118361468a408b7716ec66181b88b7716ec03a81b90726081c07a81fd070203dc0908c1500520b6400d860d0e6606ac3e486770cf228344d989ff05260b9401f85f28cf3066c0ac89c48cef19dc33c82c105ca26ea3e4c98f130a0b940cd86788e6702a403a460d849e01d40dc899b146a0b04054824f1406081c0fe81ab137a066c33b45bb940e05540dc459f815227022bec5bb133501d60dc83f70b3d0016146802105fa17cc2e880050afa01d22ddc2e31355169e52489bb015e27fa2cfc16d12e914d625b84ac8847090408b440780ca0bb421143f782de06e216fc493084e14d212fc437188106e651481b902e62584014825e84e704ac0c7425f82d2279a0dcca2901ea03dc0dc801b0242048c4f3815313f506e65118a2913260e4c1c0824d049e286c16c8a1f05320b0436782ab0c0a16e42e982c1053202a417e82e5136d046607a80f707ed028e1f8846c803b2914051801d143600dc0158118803b028c4c98a2d148a00740c581b913cd00760518a45003a06e6014803312c203bc4e9401d87020e4c12a82df0146264c51682c5080a29140fa8207032a007408cc96102ce279a00ec9e7003a009c4e980f30232167c2dd81b904bd028e0518a4504e625e40148a8284e7028c522816313e600cc07789da8373030c39940a383ea081c0ca8a45080e09cc306801d07260e043e482dd12da02b4051898b13c9028e0c482c301ee10143e8828b04ba16e42d381b901451f463e18b5f051a25a23e4c60d07260e0401582df005606244cb87a3804e) (ReplayFast.packedGroup 6 0x14442148b5f035612426a3c35109e52d861a98b60946f351c1498299146d351e52a828f1475246e521828d14e1245e48d891705ee24526a2c5150a260484126841507f9350e1528a7c8abb08742ae4adb830e2b6a653c41117b909e62b08cda80030a3415f840504f2000412e4c8f878208bc619847b0b36329a244c51109112cae111839b191d2b2e56580ef1655317e5dd8bad051a2f0a2d4c2c5004216a462f4d4184ea23c269fc38b06fa0cca69ec38307c134ee05582da92230ecc4884d39808e052a66bc01119ad34de0458192995b32b407e4d358aaa26722aec55d0a512f761cb836117b92ff61e68bfd18f533762fb858917b610242dc806b19b934ce4c58c5b0215346e2628d1a9a6308742ad852a99ff155c67f4d2f847a14e25c0c371055128f6117895485230a4414e82971701264e30a84d885ff00fc17f4461844e118218cc22f1479081e1108992838f071c18c41ad840e007421e81f50329019e0d6806687c70a341f14c55876631541e84d2d956e0a645644d2b8426147254fc211020105b60b7816d02c22a7a694c1ef03bd2dae1088b6a832f048c0cb4d278b12263a692cbed0251348e0288c4e9a431624204806b043e065410085a497ab1694204820117a9347e21883fc9a2328d431049db8462269a16ac2d513b52ab60b9816d05232e0c1488b86954b3444564815915492aae5588aab051e2ab268ec21101fd346e111852c922324441e94c5598aa17d268cc1f903de074205cc0b901a1049609081249a2f0ea42964b6786e20ab2550caa116cd2dae10a87be939708844e54aa7853a2e8a550c16d16d506465538aa0824b04940c84d1596960b6a1adc0d906b5344e1188a8695db061c0c28aec9a23055c0b88b7a92ab0ecc4aa4aa782de05b40aa8aa69a1f0e9416b4d0d874e0b5a685c22d16dd3426042801a81470fa40514d078b12268a678cbb1177e0a5c5614269881a09a24edc40d13b513b611d84ed19e12dbe1da8ba502152a866838b6f02e62a82683c15b02ba2ac2025c04b009a2f4a4f5cbe913d60832571cae303162d5a682c3d3181e043266cc7950426204a2ccc62b17b205dc11c8598897312e466c4997845a255a235c2e1026611ac16d446188c21304293408d8746089404689969a0704145ae818e99c308e46704d01843a08cc6764cff843a1cca5b8c1a316e133f6019818e99f7135427e4cf789ba33da67cc4dd09ce2f3a67bc4e7089d12ae21684aa86bb0fcc1ae4cf5844e0832679c40f08c9337e11a821919bd33c60e281dc86330c642564cef97b218ac2cc4c8581fe31ec05e8c848e670e843994ced8aae0902675c5610481149622d852499d3130429241198476139408c4c85895e3212307c2330a9a13943074ce3881e338a673c141035533960e1820c8623071425c831099c700a409b4ce197b218ac51a82010b31337e0bb8beb0c5e16542cc4cdd887a0b6a263c4c70972121a5f5c2150b122f6c5f54599846216625f5c40917d6147a1fcc03707f1336e11a824099b3131c1fe49c9805e00b40e74487890e272266bc00901a133561118ca90a59334e1e082310215174e11885d299a300ac16d4ccf999200a40e74aa982ba2aa2666c27b055901f60be807d0c3d332e2388095035d30261b1830f025f098460440c9819204bc0ea41ad824a048c0d64b9797e208c41e08b969993073c65d8134998f06f426484bb1375316628a8c5899870c3c1b1839f04c20cca660c39f1909278e28989e2829b06c40d5842b029919de11184c50ced32fe26285411339023e1d38221011d32f618b8394819b132c1d180cc946b0f041188bd90c5628d264ac23b192932ee0e7841303a50d7e26a835e819b03346424ca983a2103c4f74ca78c6214ca649c3a508b614b2642c36517b9319627281de98bb08dc2a8824098a705a45b74349860a0eec1a44c4d818603fa614c043008e06aa613c271169a00c40c74c2587ea0fec2454c15801a00640684c138ab6117424b49f3862a137425d89f292eb08c41e08c5317e125861fb897502de25825f0c28f15752f4e0de81da94e701ac5394a29842a28a25b5cb6702de25da5b3c96302e628aa048c3a301212d96217804d02952bfe2cd86310a5d2a0e0e4820c94e715ec2044a6f837a13940ee4a61808e0532244c23d091126c622c89b093970e8c4e54a5f8586147a522c1bd143617f42898a4494b702f45b34a57898a294e2a9899c949311742a987d0948b06f42fe82390a2a26ea4e2c42709e5122624484871389290622f81928a57116c2954a3d877a2daa51ac52f16ca042a093c12713d528b60a18bf28b332fc42cc85d29453147c5f6840894470de46424a1f8a2a05ec1064a1b843e04b426481d0942b152423745938b26146a0dfc0f5037e123a508c215142203fa047c0c9011d28465f68c7a941b01440a549ed818a032400d4013847606f42a489ed08de13944f38c3508fa12040ee81df0026310400c80e4940f0de40824a0384c20b6a4ffc21f040207240c749fb80d610224fbc20103e6081c20b48bd81be22f24f9c1c1095927be0e881d3006604d24f6c1c1097630a2197c4e3065d27ae0df801a93cf132427f49c5843e123c5f481c107f926f61cf8261137a0cca0d2cc33045a0692277c4ef138927960d689e50361105e5f4841704192796026814c93c7))) (q (q (ReplayFast.packedGroup 6 0x2f6c20485b900d6297c21e82db0d9d0a4616082bf14510a265f685b884ff16245ed898b064231ea12ec4af017a28420cbc3db00b5001e003813d822a1aaa02dc511078a2f8a003c00704ba1b3c13f850b0db20f442fb858917b6262c20489a318f616e400f806b057a01b432f843d058a110c21f85af060a0c2c18486350486006400a800d049a005c34284b51226184c0cb80630ad2016c2b3400784ba1b3c13f86350a16090c00c8015001a093400b86d706d21b641e885f70b122f6c4c58409134631ec2dc801f00d60af4036865f087a0b14221843f0b5e0c7c25180b10ada176400386851226065c031805b80b604f4551427f85121b5c1b4827e85130edc368425d84ba05c41cc827f8db20ec4368425d849a05c41cc86d919ba0f420ebcc4d0da505c6128824d19660b6421e815f80d628a20abc437087206c20aac3e907e211a209fc2911555046e16a80410209027624c81930f8900de0b48161171500161cd855c800300041fc81f7040a2a8404e80370656001201bc0370002351408d842f0149046e04e800118360fe2052c16f0c21027601b8001082a2a84311804382de289a01bcaa1000200dc1538a7c806f2a8404e800105c200dc2f38a5d041207dc0318043008e15e40eb409d80020a8c6a3405981f2045a01cc03905c100fe17282e3139900e604585e6800b0cb40e94001800200e45ff80550862001402c81ff040a304414482af06a6331201cc005027e057c0b889fc800b0014000402185ce26fa000c00114ba00040b78a20800b0484010809d000a25ec20789b707cd001608d80a504fe046c0aa803f014a100400286050b6e181c02480390866107c0ab8a12814b093c28a85130242103c4db83fd085202920aac24f0a2a144c0908a471496103c21483fc823704840aa8a47081e26dc08d41558836001401c8401007e10cc30385b70c0a0e441c3837f071a106201fc049005200fa04ec02102422a1420789b702aa28aa010c03900422a8404e8a430152271c0558a2b0afe269204ec09d0955046e500815914390276014809d023601240abc121136e104c5ff843118ee0a2208dc005057e00a4127811b007214542898121014a10a41fe841302ae282c50c804906fe0e341528c6913a20cec2c141578092056401f8a26814b285c0ac8a30813b012401fc2a500c50086550800508e210f408d803900420ffc01f8499013a0afc2d48915054a055c05289a082af11c410481ff0362167c40e819f0b450276238820903fe027405281b10b3e0564500409d887a08240fb819513320b0c0c487ca807f00e4002811b08e210f450e8499057e24541528a268043001421e8a43057e11c408d80390932350c48a400180020016538816f1449000626b8001057e0b0400282d71509001600284d700020afc1608021007e16fc24989ac807f135c00082bf04b9008608d8021150a1b54001c515041207fc288848b091a10ac0d54001800a00e420e80010b7e269421686d5130d000620e800509ae00e43fc8a851456269400089c7015e283c0ab80a512ed0006202803f05ca0bf41f185d10b9e000c30485b70b7a1604000809d07ca06dc22547f9800a107401c86d5085a05bc4dc46d5815e1b543fc89fd02e202944af47f982be056405289628dab26540ac8990885b0b9436a842c883b001426b841d0ff1246e21584908ff317cc51589b9015e18460ae89fc883b135c00280390be610744e380af02ab0554507441d883a2d3a2f9c03f05ca17ca2d1c9c7137205644da4005800a2a24002816f1461001608d84d705c600142d18021150a046c010825d82de28ba010c5150a1e33ca002c49909ae0b8c2df811b0a2a143c207846d0302001401082c10ff1008626b82e30b7e046c28a850f081e11b40c08005080200e4010825d0b6e1842002c005134900862df802105ae1fe60b789948c230b8c01c85d105f9168e15f892289af290c255c16f143910b601f82e50c21106653f85bf12b50b5e2df89a484ff02ac4d441db829a274a08dc39106fe0b642df82d68073076c08d803912ee352452e41db8072046c0dac96b12de0a5c52a411b8072046c51b8a5d0072046c51b891a8237046c01c828b05c2179c0ff82090086011c0d581f70a2215e424681b514aa26fc5028a2114c60b9c0ed41b5836a075a0edc19b1045075e0ff8209035628ac288848d02aa28244da8a1705ca067c41141b5852628940ac8a088347246c52e411b85162b52029ca3f14b20a345364039851600e46a38052807300e408d8a43024210544db813f941e055c515411b80720a2c0b8815f02363044500411b824210544db89fc80a7048401c8967082a26dc4af81db12ed00e6127851504120e44289820b070e07fc1bf8511040a04841228d1f08020a740eb89b709560ff420c8429085a00e4029804f009209fc0f281b512b2257c4c1897f0346046c3fe87f9100a04fc23984d718d510b668f829d05160a6456a896e87cf257c0edc15912c5075e68f829d0516104c20783e9080209140ff820503ae2b7401c805300aa01244af897312f626044ac841f16be25fc21a81a307ce260c0ed842c87cf046c25083e70b4604fa68fcd1f12ee0a2c6a3c04915a9347e14d8a70885b144c288842d1a8d26de28a8513049e347a224c609136e11226a4c29514e12d7e28a820903fe) (ReplayFast.packedGroup 6 0xdbc16b824d0e123054061825713aa065a2e7c2d7003200541b68367182a1c2407287150186037c4e781968b9b190432e89a30d5d15761fd83ef0aba11a22dfc6510b7b0aec392416582ca1c922d5c1150611156616b85588b53021c0824583984a160c2ac45a38736016a2c1c27f0acd16061e28511002a01841ed8be2886708d4219457f846231522b6c2231919122e2a3821d09150c7618e85ae8ad31cb415d86588ab31564184456784ee0c242ac8c248abb0e9423345598ab2007c3624559803e151608786510a9a08dc120821d003200540d980e509ae0aec35245278a9a08dc25144d7846e13940ef81f1096b15342fc442f844a10ba14ec24f049a0a74562828f052e2ad214ec24f049a2e6c14e8bb286871b3c36b86d105660d0c2e144ab81be2dba200c23d080110c617b83d28437173462641378c8a0aec37f401f84360b9400f83ef001a04dc01bc03716a9086e10d86c90d061ad400f851106c70ec41e685f517b20d8c07984130d5e16c432e8c330d3217f433a421b8d06150c10d83790ced086e35a83b1003e326c33a821b18650f3e11b840103e6317210dcc0f079d007e00f84310826190411b85510436090200fc43109561ad417c833b003e1b22255cd3105ca1a2434882f9003d122e11b824088630d4c218848a8947085c120448b85ca1a1a225c2370aa210ca218c3530aa208dc17b810f086210ce10c8240886319141f78019002a003400b80930cca04d4039869d186a039437b80df15a60584568435386a61aba217c08717cd10b622d899e883f089c22e852686770e9419d430986121afa0d2c17501360692209c251049a0e9c04482d886130c24209441d8112272a184c3090d1d100624281b087cf08741204309883a085c07c8019001a03441f38309080207e4120441d857633fc38f441b874e0224082441984520412209c10f0c99101610b8c868803131411181d287ff06f411d8c6487cf155c18443e584a20934231808b17f50f8e28780f307522f8a162cba9058a2bba1eec2f70b61001e029836d0dba001c32143ad8e160aec323421b8436085c31d43ab847629ba1c6c0c319590d8e15d864086a70bdc35a433b84a20934651433987360f142a283e085af03cc1ce805a84ef093c12682a9057a093c00c80150db60cec19c81110c8609dc36e855907c20f0c36b80e501be2cf416b8b4086770af42a783c507c20ce61cd839d065b1b7415d864282cb1bb4223866c829f05940a78b7a86570f0c1ab432197122d4c0c58ade863f0aec364430b846a186a184c2bb0e3d0af612682bd049e09345ce8bb705322ec217ec18515e50af617e82bd17450bf6149828d17550b9610b8c5c85c3030c128824d189a03f4108806b180a19ba16bc6e10da20b941718b9684a70e64659405385ae093c128825300a609fc1ef83d707b60a345328a690729014e127824d00a61b8c1704053849e093402942e1849e09341708c5e85af093c128824d04a60b5c62f83dd07b2014c371839485af09341ef83d707b629445268be2857b0a3c5df429d853a2f8215dc01f051600540068063003e0aec127824d057a2ad455d828f15890af612782bd051a0a6455f42bd849e0934559829315710aee02e801e85130a244c542919a4a268a0f6cbdb0b7210f469040b1823a047c0f64075842e09e200fc29100ea02c413b80070e0e03e400c800d01a2030c5924007816201d413b8707018601d413b80b10e0e007c003850b049e09344c585870b220dac31487110b720c14184843d0baa0aec1558d3b0dd509de148827704ff0f7c1eb83db14f229ec5f14277852209fc5368a6b04ee2f0a13fc29107ba2f0a13bc3d917c504f60de85a480eb0a44003807504ee04f41268cdc84ef007c13b85f70b122f6c20482c50b7109de148800700eb0f4c1d68074827b0a441ea801f000e09342fb827f027a1b920b8cd270bed007e0038215049e093400f82fd0551007e148824d000e02c400f817106f201d466e83d280eb093c12983af07620ecc37b80750e0502c6003824f049a2e0200fc24f052209345cd8a3914762ea418580f90a2e142c12183ab17c60eb41e985f50bee16245ed898b081231ec2dc801f08060b5c036843f057a175405884a306420c7c2d5830d0de618dc2f582770ae10c861a08ba709f22e8a09ec371027901d61b58074861709345d48a3b14720b82161c3df17510a46003821513be0a4416182fd86d60dcc1b8871105fa1c1a184c3b70df50bf61828c4d0186162c2ee83248587277c17e82bf05850bf64ef82fd058717dc1b582c285fb09342c4840900d62f6c2dc843d05b6277c4c7832a8523001c4ef829106120bf418583210bee2f6c2dc824d0b121024035843d05b60cae1b886e486430f4416183b106c61bca17ec9df06da0bf4372430b8e0e1bac1cf817086130a4400389df042a093c126827f0bee0c241b582c30dd631342c886290b7210f416d80ab05550b0e16183d086130dcc4ef42fd873205c2170c3d907ba2f8a16bc98f0dc90b0e1d883af0ded0afe10a858917b60a9e52f840883af1bf417b86ec827b16245ed89c11315001e09e86d9000e093c12982a703ae0f4c1d683af07661b5c03a86e083af001c10a824d0bee16245ed898b18f602f4257833903ad0a9e09e86d9054e17dc36883b107a10a9e10a824d0b12)) (q (ReplayFast.packedGroup 6 0x76e0038cb883af001c65841b5800e113a0d1c007181901e600380788297001c6234147800e310206bc00701ad02be00383fc8037001c00d40a5878e138c29b4003849e000c052409d876615d2001caa1008e02bc001804303fe08140a381b5008e052c0f18c23004a08240fb8001031e0e441bf850f05b2028c126809c815f02bc0238003008630440ff82050346308c0a341b58a2a144448d40af849e30440da4003800e010c0eb84fb09f2000428a851303fe081413b8c41015e2a840ed81df0006308c1984277841207fc0d880a91541094e015826a828f10940ef81468087010c127425191061ea42238862849b000412689e9132a062c517424f800227c40b08a2a83b7011c10481ff03b5068e51b81a2849b0004127824d13e9093e0c38185135109360c4898c848724cc413847b1291075e00089f902c228ca0acc0c301f9012e003823902ee06f42fe81bf01ee06b44e4801b0096339a040c60116a901de003807b1a11016e003808100ed014e003840f04bd00fe003860b00c100860058284803f001c2768486802b0c645eb8c32801b06f451a4007802a156400a800d007e045c13b82e1000d005600a800d06ca00fc15e801507261aaa00cc5f507a10056006803f00b6006437b83bf002a007c1848117079203cc1d18be304a607fc1048095013606c433e401f86da014c36b401987760054006801906de0c2200cc3bb07a217d45ec801e802b006400a80e5001a00fc13b8117079203cc1d18be30826277c284827706120af41278a590686278200fc03f0d9a0b1435d400d801a00fc35a40178aa61272006c00d002e0e1c00f8309007e1b2415d81590c81007e006830903ae0ec400f803f049e090c126833b0c661adc36686af06a6143415983d50bea2f644ed847308ee08c42e98b6f01ba036c04b85d505da0c1c6458b9a802f008400b837f001a0c241f18159882600fc364835306c61a0a09bc2e718a9005e0eb805b07f60fbc01080f307c6104c5f18017014e160423684988043003401f8116801b075c02d83fb07de0944126827702220f7c1ed83d7001a2f8c2878137002e029c24d85bd05b211b200bc05b0041003600c800d022203440eb824f002a093400b866102b2191409b86f301860cec04189af13ae27544ec80930be62622170c05b0c1a168a0ebc6c5007f0b8401f85450e5100fe1708231022a0c241da81d7007e016c1e985f517b218ac08680951896157434041d785c200fc08a830903ae043c1f285be8abb0c6437e449584662d1a1e6cb0516e22e621d6c23517e50cb6043818e85c3158402d849c85af151c61642c58462255a0b3cb5902ce2ac20a8c5f102c20544629429d8ac214120b2c21d19d904d611b8538807f00fc09a810f0c72059469882bb0cdd0596336813582ca00fc08a830904a2093409a82d905b630dc16283a7074a10f41da83ad07a217dc2c48bdb05ae0b8432a413580d60454184810f026a194437e83b1153e058e2c48c3c826b0454184801f007e34c40878569026e00341f78135053a0f545aa85f517b218ac12780ab0ba62fc41768b8502c62aea14ec1150612007c01f8d31021e15a4118829d05ce2a1a14ec57f0ad1094e689871882cb0594087864305761b74680869a82cb0594196825305390cb601f816501560b16128824d05b2157416d4253822a0c2417c86fc82cb016c0b282c504a60454184803f1a62159c21e8253053a02ac1628115061200fc6988251049a0b641cf83b5079a17dc2c48bdb05ae19bc32a870b063f084462642d78a3e16e41098638858b104c01f4253807e34c4087832c832f156c24a41658ac2126a01fc3ef001a094c01f813516a900fe1fd83ef032e11a41298165007e155c0b2c3fb07de065c234825302ca05a45e2427f831606145c6403f801a093400b8ca51792024c162803f15dd094e08a830903ae065e02d83fb07de127424c855b08d900fe0c586628043008401f8a7705da270a010c05b049e298c0108a5482b3016c12785a70afa19e453a405b82b20c24088819704fe0564184825308be0cec18f824d04a20e6416c843d003a016c03582d6863f0c7c320427f84fe0c7e0ac85aa84ff19040ac8309032e09fc24286750d6a30cc2ca85890b9a020c36489fb0ae509fe36681590612065c32086af04fe17042e68083063d170611883c10a1a0564184827708e2161c2c88bd90c56042c29986b505ea0acc355837706ce0d1435d45bd84ee0f6c0538581802a01845f181f7041200040c745738b0209da13fc159061209fc13b43f5845609020acc5bd02b10e4e1b589de82b3065c0ac801f0d9a156c087856882b3065c00f83930de2056417b870282b30fd41f78015001a29e453d8b8f178e05645bc85c10ae5160e10b85f88727065c128824d06760e4c68682db0c32160c0cb801f0cb216f6238857e8b0701ac0cb801f05af11c416b43938726065c22f843d0676007c20986590caa18e41d982130aeb15d428f456785f204da1c9c1970676007c23882bb0afe1cb216bc0f90ad22fc415d862f0cde162454f419784a209340cb83090726159c1d28d0f05b2118c0358089076a0b5c32845678b7a0e4c20986508727065c18481d70b050b5e1e885f70b120404108866c832f309416b8393032e19421c9c39904a60e4c02d41978ace309437685cf0db6) (ReplayFast.packedGroup 6 0x44c09787050c92263c2c385d5077e1bd2097c3bb04960924276852482270e7408983e1078a1b2a081c1b30a3a142c12582490782142406f81030e0a17542c3898f09f1040e0d9850901be1a841e0840506e614741cb83e10dea040c33d84f907120e1c285824b049208542ea8587025e1a2c37385fd1346199a284c3c104621474285852a836710141b983c307c20e741bd80f7078614742858373049609240d985090baa0ddc2c3859d0a5a13ac1ac80d919a61c344c786568a5b18f44c7869e83670f0c28e850b080a0dcc0e481b309c608ac1ac80d90a560efc359452b849609241bb859d0215147608a86c6880b10142af8722880b152c284854b080a04442af864e880b142c1258249042a17542d785870c4216544c5851d095e10140758cd30d95101605e80eb19a61a4c20286a68a4b1794247430b89aa12bc1854509877e0f043804501822a1b2a27ec3c50a960f8227dc5e90b3a0b1227cc1110c91123e125824701be0d1a081c24902060efc12584ec8207165461940d5820633f406a414f829e18920adcacd02b62df21f2c36907c906765ec862b033912260bb84010a921f2405384e109b609dc0ca4447843233aa21dc39f142231ec05e862714e62cba13fcaed04fd108e22f8bf8826b153409a43318e9e030c429404380860cc20d6c0430359080e021820287f7010c1fd42058086081206bc04301ad093e021824e8097010c025405b8086016a03bc04300ed007e021801e87b7010c1ed43d780860f5a1c9c04307250e46021839084bf010c12f435380860d4a184c04306110bb602182ec85c3010c17042bd80860af213bc04304ed0936021824c83ff010c0ff41db8086076a0ebc04303ad06d602181b48347010c0d14079808601e2091c0430b6502be02180ae8037006c021c1230085106652b811688230e9429243f983162d521fbc62b17b20f040858c810a5d0d86187836106b10fce24e8437093d0f962af8446875b15545884065807601942b540bb838602ea097c385070630dc52d812e871f130c529437d8452345a014c0290c2d06b607a807903590dc607580fe86c70fe416d4331847205dc0d581410a1e089c198807901ea3392198c2270a1e08e40bb81ad183e1222196c23904020714026427f84fe2b82185c55f07c903de1cb80f6805f150c01742d784663062104c1fb04110aee26387648553152c20840fb873e03ea13cc2251a05097e11c8362841308241984203843a08dc2a383f305ad07562a1852a839308dc2a681b28337022c520403980722c240cd8b7e8373143c67a41b1847a08320cfc225065906762e9819f17e106361da83d081db12bc076416d992e0f82092c3c5024905361e28c9e8257157c4bc41258a9e25e2090c5d319962fc207bc3c306c20f82076c0bd17b9019e1d98530809f0ea420c40438242054201cc471079a067c0ce8b00805f1134017853d06f20e1460081f3087500be0f781fb18020df421d402d81ea03dc00d8661196d001e11a821702ee00b40038203035a073c15d8c2912c1001e003808b008608d410b8be902ee013c2c7812d13c6001c0df802f00ce093401c85fd01da22cc17b88a881db05dc0218007046a085c5f481bf005a02ac05380790356014402ac055153203bc586405581d603b4548404f800e08d40bb821713c600b40c681d50816029c026c1b104be06aa01cc235042e09042ab8177009a163c0968007008608d40df821717d200e404580ab00f2013c1558b67184d00e60bb804d0b1e001c01c8007014e08d40bb80430bfa001c026858f025a06fc0178067068604540d5814d008e015408780d1123a247c66f877681a32ab409f816f158a2afc1468ab8809b001c045802d000e06340ea840b009a08d423280a702ad0136003823502ee085c4f1804317d226c412680a71895001e02185fd046a123c0bb8217031e04ac0268007013e0532026c21702ee08d44f1804d0142121a026cc4b009a0eb2016c1770086085c11a802d13fe06b4106402d811600b2027c04f00aa06aa016c23502ee05b42c782170086072410682bb185207341c0838f024a012c01681bf0206029c08a81ab01a20144154833317fe085c13c837103720fdc48b896c8553108c335897082db05dc11a82a9014e06ac1f48043087a00742fe818d14c2059e0b6816702d205cc54e42a9846a010c21e801d02ee085c4f1802d037e019c21b8147014e0c2a102c3fb0551010e11a82170482081400081d109f6010a277c1bd18a113b628585ae898f043c44a44b987a60bdc45943f381ae14ea193c32707e6255a243c177090d12260bb8c0b090f06ac5f38053031d11de2c48bdb1909113e2d7859512ad111e1e183e0884b132c28044178b122f6c4c58bdf0a39104e06f834887e717742cb424f87e206f41f983e9049d035e2138c01086e035a208c4e512f90ff6027828287f710dc21480ae87df0b6c09c8b5487cb0dcc27e41278abe1272018c03105aa09c4208852c800f001c09343e3800e27aa1edc00713d90f5e00384b88727001c67b4391800e33e21b1c007198d0d4e00384c68687001c244433b800e105a198c00713ed0c260038a4485db001c2774067800e019a170c0070f850af600389848577001c305425f800e097a142c0070f4509de0038bce849f001c4dd424d800e26aa0ffc0071365)))) (q (q (q (ReplayFast.packedGroup 6 0x654404843d056631c418e851880db31ec25084090b7201bc036843f08860df212dc13f076a201c1e985f70b12204412d874114ae1f9212dc9a30a5504fe1da83d30bea18ac12d8319108e106412d83b507a617d45ec8cd301b20674117891109aa18ac18c85f70a62237447881bd0b620cf45a387b703de07ec50d85a50eda03340cf8c270b3e319c1b588cf005204fa20cc25b076a0f4c2fa862b06320f2c4778419108d096e29a83b507a617d45ec8c3311e5096612d825906f9016e05d805a8a6b14d43f98c350a92204229ec3b507a6222c2fb8bdb0a77225c09487ae8a6b0ed41e985f517b214d461a8c330a9223ba29bc0db006114d61da83d30bea2f64298cc33111914b622e849e8a571f945248794871b01cc1c64525887a127a28ec10309fd10ee4048795100e0ec42d843cd9a3227cc26480ae84fb2f6c618843a807300e41e64153808a0124603405784fa015a05dc0e10175053e0a78b5716da054c5c8451782ee086461d8bf882af08d40bb821917f213e40ab846481eb03d42d04509893a0fcc248450181b2057a27cc195081e063a27ac14101c60cf20b8c17107a1139e01582ac84bb330c12e8c0889c30f1c2a08c9489bb00ac2fd414b81ea32f203fc14b00fe006a0d8c51102ee06c2256cc1116ed123e1da8d048903038c070801a82e706f40f2414b8296006a0adc17302b511862628be486530b6419482dc889f13d40e9444980022a0a0a5c14b0c3d0c5618a84ac883f121419742e185da1f220ebc2e1090204d205bc0f302ee035405b81b88367154c22e841f08c206ca017c485005e326c1bc87c909c2136c22481d719d111261708d2e888f070c00d42c984ae0b221c7c55119350df61be838e887716245ea417382e62aa2032c513183d00c60188064880b00c422443bd806215c21c7c0310bd50e1e01885fe870b00c42ec437d806215ba1bbc3730a0d0dc610c811a86c3030c4384355846a111a191c0c31a650c5e1b984fc85e7158425142d599c217d2153c4951a460b5a150c3b305ee0acc619809b08f60bca124c217037a1694124429d8ac20a7424f8603093a109c13b428589aa1252125c1fb146909262ca862f0a5e334c0f4c4d501b2125208dc5610bf10036119800c80b3161c2fa86210812297c1e9403180b20ed4018811b07a207ac0f485f716de16241b841c587f60d520afc4eb092904661eb84fe81d3139464a8383023203a4237848108fa075c67480ae8233071429a410389ce137405740598206046402c80308233040c08c87210a1a00c412582490df20ef414286e902be0ddc2c3859d1866268c33f868d000e19a2142c10302321c8437c83bd0a1a00c41258249050a02f4346821705421c740af83770b0e167420485d3186601ac04a871b0cfe1a8c21181bd199e02b2150c10305410a1608181190e421be41de850d050a1c74150cd310e350a16018824b04920d820afc1030232057c39041198206046438e848b0d79091e10e85470a51091623e802e8233040c35e80310a2e142c081824b049207242a6870f077617542d785870b2a1be42048c3300d61a8c33f811909ca11bc07484330f920e1433489a30dd20b645fb82dc840708942d4415d8a0a0e4c24f412b84c234fc16c40318062080c153810f02061af2020c3b107b900c6153812b020600c4020815d05421c3c0e486bc82bb1c5c0e486c6808304ac153803100821caa08dc24b04920ed42e1404182060a8439040318236010465280310dde116c39340318452010401886e703aa1c4a018c99d194a08a439983a90ada143c079815d078e00c416a82d1009e0c5c60b411b8aae15043654041864601042a0872680830c8c15c82290752040c652899d0e66046c393815d0e1e0ed4020415d896e102c1228247014a0fec1428b7302ba2e7a191c2b9020609141258249133e0e3c52981db0aa610f401884af070e0c8c2ef85c9058e0df438783510e410e1e38283510e190df617d82f70dea0d4436f836b19550d4624080a4854f040c32582a704070ecc10142a782561924081864b0496091c1248657078e0ed431f8237054e194c2a3853b0b86299c1a88a80854f040c32582a1876a0a82101c50d04050a86124824b0a16170a101c24b0492170a020c2450496092452785c2806b0e84101403184520ea4018804f006a0104138840d06f904ae12582490776037c24785e90aee167408581eb0bad040e08a81030d960aa434b4103822a040a086c59d12ad040e11881030d720ee4286824b0492113a081c369022a04ac36581030d660434339814d0d850436116810c8207045409586cb02061ab409286c28207045408186a905ea1aca095c11504960924286812b0d5a0a8436181110c7e0f042ea85870c42268c32d80830d8e085415342a1822a143408186a9048a092c1238249078216bc2e2805d054104ae08a83c302561b0a173cbf105ce174a15ac2b5015d0d8657b898a81db2f6c2c4898b01da31ea19cc3c306c106ce24d84b70499057e286824b04920f042ea410d81360432089c261087612bc4de8d3f087a057c61b41038226040c1b983390a0104361238249077e0bc4086412f8aaa0f82089c3730206044c1cd83e1078615b41e082310a1a14ac06f868a82271554081c1b3020610141b9851d02260e5c1f083c50a01044e285824b0492) (ReplayFast.packedGroup 6 0xec1ea85f717b6096448583b5071e08e4079822502ee021c0328be709f210f4026851f012a079c24743d5886223ba1d1c25912160e3e2d887bc83470d7413d803b0346076e0ed8553071b120c24e41a3876a0f4420f833f0bea17dc3158bdb0346226429d8695112e2fc4297842f084210f428c84a1106a136406685ed111e12cc44684730709068e2fb8bdb0bea107c07981a30612338448781290f81068e20f88510bea0ed42cc8847109e0f743d04105847203cc1128177010e10bc03284f90099016e11c83a317b218ac677812103e605f40a081a300b604121aec27b166107be2fa85f702ee226444b875d19de07bc5f5435b8eea243c5f5821f10a107ee0fd877484f7043c13d42fb8bee16244d1879e853b268c3d5427b84f600ec17d81c9053a08d44a985570946221214ec3b5046a0d6c14e81770f1e34041fd83d086b70ed40e4823506b6155c68084a306ba33bc0bb819d09710d761da801886b708d41ad8cef040228d4464435b8b0e268c44180070fbd0bee0e4827b00760bec1ad87931a021da21adc3b50ac201d40e4835b036606741e8435b8392221a17dc03b04f608d40b28075046a09f40f98cea833b17dc683819c84fb0ed411a8cef0bea10c4436427b84f600ec13e81c905f60d6c15d8ce10f210d6e31081290e710bee0e4823502ee1e4414ec3b519de17d4218877e84fb0a440e48235076a09f43f0805919de080451a87b480b3085402c427d876a072410c8beb19be17dc218893884f700ec13d83550ac207241da83d10bea17dc5ed81290e5e01b439d427b8392065c148856100ea07241da83d1033b17d43d6806d0f3d065e10c837117d617dc1da8cdf086222da037c3c7071d01063c9878100821cea01dc19d032e00ec037822f839224ba0cec197007620740cb803b002a248a0cbc03b00de09ec0cb806f007608bc0ce4197807601bc0cb827b8fee15842c187e6832f065c109806f007608bc0e489250ac230cc2ca8bdb0a4a147a0f4c8a30ac2160c42d419d839224c468088aa832f00ec03781970f2e0dc43fb419780de00ec0cb81c90f9a0dc4455419780de00ec00a87c706e2228a01dc19d032e07a401d82f700de24dc148835c83d301bc0ce8181032e07242b081e8833b00ec17b827b104609ec01d806f033a0bdc0e48824833b01bc13d803b05ee0bec3cc881706d6067213dc03b05ee01bc13d81c9127209ec01d82f7032e01bc49b82f704fa0afc1ae427d876630f213dc03b00de08bc17b82fb039224643ea836b053908be117806f0ac20e320f4c49f014614220cec56103920dc444d849d093e1424238839104f60d6c4ba40b3916a04a43d8403b80de065c01d80b3039220c40378197007607a4059c1c9076a0f4c2fb8bdb016620cc094879d06e22012059c561076a0f4c2fa806d0bee200c3f18217094607e42d2810f0e7d01b611985f903e228d201dc19d080a01bc0e481970076085c1ea85f70892232413e82ba8077043c420822d091e342c01d83d50bee2f6c2c48a3d18aa10fc23c811f0166232403682ba833b0f542fa8bd9186601bc2b081c908860f542fa819d171d1016037823309d610140e48418887f0f542fa850d18aa06842d68883042a1d62202c2330ac209040f881df01b2342a1fbcc1106b50e1e22c89dc84e310ac50642058ab6087426287d11492128c0fc8ca8832f01bc1388205070e065c17d855b043a17e4450855b04620e3662a82c788e212720cbc06f04e208141c383d50bea2f642ad810f032e0b1c6198442858f043c10e855b0bf20f542fa862b19fe08bc18c8c5508e2304c1d988ad0ebe0e343d841978ab611141ea82c708ba17d43158bf108e2065a163c21d0ab617e41ea85f70b8e16242fa862b19fe10fc5f887fb056611c40cb843d058e095c3fa427180de08141c3827105f60fdc40c8a3d045e13545b7889f01b2125442b427187aa17d45ec806f070e101413881e888930f541fdc5f70b120aec4d187b487ef0bec49041e987aa17d43158bd91002334c29781e90fd909c61ea85f50c560c644598233083108161c3806f04e20dac2ab820505ee24e441183b307a217d40ce8b9486bb043c3bf4271870e01bc1b58205089234041d983d30bea2f641fb42058aae33fc24f849d08aa0d7410283fb09ce09c2224c93907620f4c2fa8bd90809111640285830fe1110e45b858310dd10162028830887f1d144d1879888330f542fa862b17b2101418c8a35037a21aa202cc3312710fde4598c3310010e1e0e4806e82570e7c09541cb839611220ebc3f103ad0dde2af8376805f150401743518a920d42074c54301d1093e11c824e86fb085423b41fd88061012016c1fd0059012e10f804a867b0ec419e425b81362a1a037c06f04b60df446e82f911990df617d82f7119d096e03783b504b6201c46e833d974a30ca12dc259076a0bdc1b5825b11e6202411683d116de17d444680d918ce167c1fb425b8a92096a18ec4d50a09096e61a888c84b3238c17b88ee83f7268c3e0413f884214342e382b3012e11cc2d784a509b2096430a8c71088a0e1a037c13f0a6a20541da88070ce208c44d3891107a610842fa85f717b216245ed810b0fe6037406d825b102601b43a087e5100e16c43ca8225010e08c41e985f517b2042c06c85f717b6171c48884d50a1a03344058b4703f6)) (q (ReplayFast.packedGroup 6 0x1b41d783d10bee2f6c29d81bd07fe0eac0108051189e3322036c8ff0026224202cc02f0a4e0102017c041010e0164059802f00da00ec2a0899d194a1304234843708de039c25580df04562d0c27b853880db00bc059808700b2043c1d783a2805f02cc02c810f008201b41d783d10bea2f64074802f025901b6059808700b2043c1d783d10bee2f6c020806d05ee14f40e58a15090a10ec0d140b3810e0164087804100761ee4059890111fe0ea41148543048a2674600840b11d60ed421888910bea0b845ec8c33101902ce1da816480b30f2c08b80870082122c01d8041016601641d784ab07a217dc2c48bdb016e17d40f585cb0efe0acc17b85d5033e15341f584e508de11c4177834104a22bf205bc29d04a216e202cc0590a8e02da06ec3610ea902de02c821d0bf220e2059c0b709160ebc1e885f717b6037417d80b305ee0c6206ec5510197183c2728a1509ae10ac3e48a0c816f0ed405b83d105f61d8205bc48b076a154427287c902520f442fa8bd9016d021e043810102ae060401d80f3008205e447f8cbf028a05dc11e80cb01ba0d0c1f889e482f322440bc8144830304040ab8b3082f3144411e81bf02ee087c2008c63013e06b403c827307c5055e0208237043e09042a680408203021c020803b020222440dd889502ee0ebc1e885f517b20604200414583961fca096c5310fe50406043812d02f201042458041028a0ebc1e885f70b1217d45ec84ab0212079c04a815700d6040415d4179807620e20a2c219091104b6043803b008204b422581cb100104b60c685f517b21ff405bcc3310d1021e0208511079602dc04380070bfa03cc08b4087816e0674020823b0a22087c0de80f3041a05e404383ff0756073c506814507b5021e043823b0a22087c0de80f3041a05e450f812d05da2d1c60c8a0d028a10ac1ed8a070a7d06760ce8b308347072c40940b7834602dc08781db075e0f442fa8bd9030204120edc03b109102de0d180410076067442483af07a217dc2fa8bd9016e060604a8108816f05dc0c08401016e1d320d1c1a3037606760ce80408347010401d81a28377072c3f241b3813623aa0d1c849033b086425a419783760e12094c79b10520a443a3404f99fe21ca020c041009e04a4087890c825304a4020803b04f623fa094c10f009f0104027890d00761e441da83d10bee16244d18129110a001c3f041299292072c418404f808200ec1e5804f022d02de42687bd043e010c5f5890a809f09ec45f804f104e342c51e80d909aa125443c4059928e1e1c14887d8808300ec0208059021e32bc0cb83d10bee2f6c08780b704f61f0409481db121d02de08780b7036610bc44b843d0a3e079c2554197821e32bc08781970f72043c0ed890102cb05942d84197816e22420b2c2f711d50166020803b021e0162036c8f102521eda02cc2d504f6016202fc05f0159016640682a111d5010601d81fd00b20b2c01d835500da0bcc13d804080db0d5411a8165061101660368059032e25742fa85f717b2162416281fa832f32bc0d187b880b306cc02c895d0bea17dc0f7859906b501666578903120201642cc889080db158403a819700da06744ae406d80da082c11788c280db0ed403a806d045e0bec1e8406d876a158403a806d05f60f4c0f682be80db0ed403a811b00da07cc218827705221f3a0cbc07506e206cc0cb883e84ef09f44a541fd807609dc0fe43198ece16c439743098f121e2c3be873507660f72179c22f04f61da2165c77504f61dba0fec2cb04f607f2165c78b0e8e0a843be4277807609da163c5530a5909de1da8277058e0b5411782ca85ab20540e58902858f09ec16383d10bee16244d1883914921eca163c3cb045e045a13bc3b504ee0b1c165c8c303962012163c2c70956072c115881505e61fc2163c90306e2082a13bc27704f725742fa8bd9058909de13b827a857f18bc1638bf084f71ff41e885f50c560c64457427780da0f420f6c589057e0a72036c5f50bee16244d1806d12021ee40f6884880db1584036422f8466156c1f3420b92960a443ed41fd8e92072e11684aa80970c24105804a81c31284064c1fd132501be275823901e6088412781bd13e62bec27a8c59015e038412f8cbb0192006c0e8817d0395013e16a8968807700ec027806f1116238c275841f11ce08c45b7884501b22bea0f4c5570ad901be037804f045e0ecc01d806f009e006411a8cef040228d4454406f807601bc02781e900ea21920f4c277009e07a409bc231026e2a1a13bc03b009e158403a806f10ca0ecc1e985f500da20da12cc47108fe14cc1eb8cfa833f1ed40cf83b10b6223220dcc3030ba9068e0b189a2833f22d4148875e827f08e462240dd844a021c5f38465019708940bb808709f1031e0bb819e816f08e4079822502ee021c5f384f900ca09dc1268a2c811b032c0638071813e028400d404f809e068c263835c809f068c1da827b07aa00ec1ae838f009e09ec0d184e104520ea40cc833f04b201c448685f70bea18ac5ec83b519a6174c5f8852f01ba036c47786c111ee04fc3de40718bee171c2fa8bd9061e0d942618c2f066610f412a8c71059623cc3db86b100e2334c29b85d2809f0234114850f047203cc04385fd016e013a046c23901e605dc02181b9011a027c0508446871f068c1da835d04f6) (ReplayFast.packedGroup 6 0x2f6c2c487af0eba02c420481830b71023e064809f01f20164062808f046200345b78a8712aa036404a84d500fa006c0ab815b847205040b94157834a225a09ec1b5092d03e60648b30816310845ed8c7b09422f6c28582150b7231ec05885ad080610d40cb40c9813e01d4006409f804203241e5813d00b20314047822101e603e404f800d02ae0aec11c81bd18b2097c09f817d0036050462883ab15f215940ad4157819203e4006806f057504f608780c98796045c00681b3042e027c064815702be1e444a4895d0bee04f4465415f84f61e1c12488be82af251c13d8952819300340d9809f076a03244a9879102e207b44a040c9813e08c4064815716de140415d4157876a09240f683b502e222ea064c3b50f1e1f7c0af85950b120c7c68e80c9127d027e01083a502ae131c0f48b3080f705f404f82b700f601a2026c0a1009904fe0de813f000207420edc24f099212ec12f8209036a09345a4416382c603fa0bac9ef02ea279a0d9c54d0365075614a8bb6839f0dec63f41cd98b2097a0dbc38d023d02de05b8bb08367085c66d41a58446116c64984cf097e093424c417b82ee087c139417587da0fa4279400d801a019e0e5804280b3088420d403b874e0c14276808903b500360218067001a00ec11683b5010e085c17281750ac2128c0fc805916de03644a58955050a23020bac067001a00ec0ba821702361d820bac10f00cd00ee021800d045a2a1c04d8932801b010c033810f02ea0b94006856109960d94283400d807634c41168a8701360ed41e885f70bea0694006817b115906961da83d10bee16242fa800d02f6263c3af400d916a003449d415f821603640af88c882eb010c08781c902ea08b41da8a8707a2026c2fa85f7116605ee10b8233037a28d42d2878082eb05d404d893703d200ea0bac22d150d03360db81a4819302f40e740678042010c033822d03662a1a052c9f30a92138c1a880a508fa279c05740678192010c033806d019a0c3c1b2839f045a0ed454383d1013617dc3b680e911e1033611683b507a22a1c2fb809b0b1207ec3b640678086075406681cd00da05ec11683b5150e0f445b7809b0bea17dc35888f30f6e23c43158bdb0a1a019c06d8175042634ac23c84750b5a12cc2588196839b23a400a88fa82f70224110841b08be15e41c381e7032605ec1b581cd0206140a0eac9f30a920d4408fc1b5093d032e11181d48193010c116825b11dd021e69880208087032404387ed0ac2010c3f5827b0fe2032c3f14043810e032402187ed1a621fbc1da810f0e7a05c40f687e881931f94043c0c903fe07f4043806d021e047c1da8561042e0f442fb81eb0e7e16940fc84a2823f0ed4419811f003107fe06482e503fb021c0f48527021e20bc1da83d1100207ae2fb85f5042e08cc0de813d146a1d2208fc00d1005032640880c9076a008403688130e821fcc0b88013101620541cf827b03d62032064c021044210740fe80c881c3110407040c980da0ed415c8671102620543f9880b0a1608c413d83d112aa315454385f50bee108408f8bdb10120bac23985790b861e5466c83071a56032404e41fd80261fca0f4c3a503d104c60a88131032105761b5815c83f723c44c788e883e7086c1e841ef88f623ba0f6c39f03d70df461e41e78116117c68a819a83cb137c18841db85620b720e7c4cb1981070622f849e8377022c22f8363033506c62a484850939067e16d8c1d04ce0ad20bfcd2d158502d605a8c42808301040bf819f149223120d1c427015d05fe680817e833f01040bf85570a5a21f2067c009019d05fe48282c7008101b61d2845b1a3501060bf806d040a01b40bf8041112505e60bc8908833b027c65a418d829601da0bfc17f0f4d060662d8cd282ff01b44258d3102fe229c10e855b03021d8c4d1858719b62f643ff8c3311610606087884a82ff01b4117884a82f30054476406d918a21f40bc894f120a1f740de806d127a06f4119810f0f1a0c7c51a858682f3122c482416582fe2fd20abc4c5037a33520aacc6103c9013610081c1009901062a98040823f0804125411d823a047c2d64145876e3282096c2b305ea0b22094c3c10a1a06e44cd4101872e0cda074c215082d02de14083fd085230440d740b381e608940d8403581b20ce2010c087006a008444540878086149c0284043806a008441b4035804200d4021810f11c5010e02880210076010c46f84e50a921f240594043821e00d604383cb006a045c02885470b0500d6010875100422114043805104761444010803b0a8e087405b885f12ba17d42fb8bd90b1212ac0e5810903ce1f9c04a8c4d10ba00d41d08389048e326425e84cd00860cb40aa833a816f08bc043c087166102ce0e58806810f00ec0108051010e02cc0de821712ba17dc05b85a50ef6154466d81cb0e8502de496855119b6072c40f40b380760084028808712ba17d45ec81cb02121f9c04a83cf10c5021e4948779076a217c10b81bd00b3169461e405180420164028892e80db0e842688cd480b3014413d80210076249a028c051004225742fa8bd900b225742fa8bd9058a072c473807510410166162886480a300ec01088df007600842b0885f0b062292020c4c50fa21154226802f83fe13fa010c041004200bc65f80591661008602c802f010e010401d8b310442))) (q (q (ReplayFast.packedGroup 6 0x241c088877300b623e4061801511b201ac05581590b0e162c2ee805f07320214028830301720c94592829b15250146000890707860142033c4f101e9017e47c877300d605642c685c911ca04b4478405b8002016c483404f8002241c02788f900b70e5c1f2890a80a3266c028404f8002005446c89070786044418d87730186013c001805b01562d6c167814b18862ca4592829f1525016e00a88d9009e000c5a5805b087a09a4166801d06522b3c5898b17030a242c0cd87be80b702440c987be80a313f4487401592160054480805b00a2243a00ac001002a0f94483405b800208c447883bf120e0dcc2af805b12ae23e42cd863100be204c18e8c8e80bf0db42af8127071a096202dc001120e016c088877280b70004028890f002a241c02d83e51201016e00080c30462016c48340518002005418b8906802b0004478890707320e741cb88e50ee623e400a890100a2243c0a68813018608b402f4015800223c44838015121e153c0a68813186616542c48001120e0e743b98367072e23e41bc837b02b23134035884f16d627cc1c3849d093e0fcc08181c4802b0004483839d0ee60d9c1cb88f907020dfc1bc837b11e200544cd88130b0e31344278b6b0bfa225a02fc001120e0e5c47c805b88260c2c193404f8002241c1cc8397169a09541ce877311ca0a2c1358b5b04d200ac0c987bf00e62bc4545829f009d014618283b90a1a08c4086881a809f2e8c5ad8aea809b0e6c09740438a261454057403b876e0c1413a834680630eec61982b304ea0bd404d82f0804305fc0108bbf05362eaa010c29f154d00660008179101d00360f78810800300ec000804f004200c400c825d073e0034021836506fa18bc2ca804c803300340008043076600c40b8821503320064433404f8002010c1d9803102e20854006804f00ce0664434801980be03fc00c8408808700040188215001a0084027804300a2019c059887b0f5a0ed40b8886f10ea0e7c12e885905f20f440478bfd0bee02f4257858917b6300c20485b902720fe2018c00d0042013c02180511a6200040cc80b3110e1eac1da821110da07cc02f80ff153e006606080bf00620062027c0db07660004010827b009e05c443c8873073e0974435885705f20d9403e404f81b60ecc42680010042003444180d50f520844435805f189a013a000c00101661d6c00683b307a217d4670874a80a3022c21140318c562f6428682310ba6334c5f8852f023a00c2021cb3100030004087803b010e213c059885107660144044800d07a217d45ec862b011a308404e884d087a019c501884914460c3c02d8042811b043c0598051074e023441a4001821e00ec043884f016621440288089001a00043d08c21013a10f442381370195000608780b300a20e9c00082391069021e01d810f01660144216884c8087003466981210a5e224406c8c1106bd000606380010141003602183b5045a021c066800d042a023c62a83d1147a2a1c05f85f50bee0684058400d819a003400a8753002a043c42340db81662212043c0cd01f2005400680db010e21b206dc3b501b60f4207cc00d002a21aa066c00d067a21bc059c03b019a06c4059804281eb12041ac40b3845a02cc543809b108d033601d80b310990286112820302ee03d4050408d8406023408240b3891600ec07c80cd076a153408780b30eb205c4439883d08de13941a984fe81f302cc01d8882819b003402180b30392072c43c40b3839202cc01d85510042019c0d881c1023e136c09a847100861e940668868807b02a401e4059842a142c06f830501863134699858717b2178c0a280590211036e06d884681d307c469440e1857a127a06dc5f517b230cc02140d58116118c1138be680cf03540d8806681ab00ec1d783d10bea2f6406a810f058a214206ac3af01b60f442fb8bdb0b1217d45ec803b00420cfc13d88510eb615840b88215081231ec2dc8109038221d403584af087a02543d680fb015a062c06a40db8076036c043827b110d036e01d827b10a1035609c803c819709fc1f740998ac2127a04bc553093d00c601882eb0132025c2ea83bd068a129418640c984723272012c02519a103160dd846a81670fa40eb40a181aa034a04fc27f16a902460488ae303122b6a048cb6905fa2e4a047c3b502c501f6118850d134e0f4c24785f50bee0bac0dc80e880bf161c2c48c5717b218ac1734059820e0ba41a3404d8a5e334c09084d507ed00ee01d80590a22003411e81bf0042017c059821f02ee022c03d817b032a13e4026801a80b3008401d821f001a05dc2bc83cb001a00ec0038021022e024401d8021001a087c0bb808b032a114c27c83cb000e11842b2805f074e09e402c85070a3a0dd202fc00d00760f2c0038116807700ec010405980f6016404483db0142017a036c4850a92125a01dc3b50192027c006806d07a217d42fb85e300fa03e420e8059011e3244242841d17b61ebc4478213065e147c448843d0075023e11080f3113223ec03781db047204fc481817d01be0f6c203814109aa306203ec3b500da0f442fb8bdb0bea2f6406482b9001a08c413d8c5512aa334c2e984d50842036406d8095011e107402c807d07b6056c3d78695111e084c69580e10139023e26a8afb018901b6064809f011e01b40658013112d01b6036890e818b) (ReplayFast.packedGroup 6 0x1412030c5550001017624c802c80b701c40d7400b80160044031405381be090a010c021055e0012028c0011656020c020403b84ea001201bc00708de183c13884d680630c840188ad9030e2ba2018c18503122d8a017c05d000900961568024804f02341374025804e001200bc2ab01a20016018800511b6036c1548050800b014401880db002e001446c4017806208c41e080db005e014c46b855f004a234c2758369002e03dc06c832311a1009619f802f00a600c406d855f02ae04bc05e8843004a2342018c115006e00ec2c18050805f044408780da800b045400288d6804b0e5c1b7896506f634f200bc3c302d9001600b80010aa600141cd8097004a148c06b8504804b154c283800586de0dcc0ac808316560e6c2a9805b1a6a0eb4002852901a61154226820f026631f40128053066200c401780e680630dcc07f858b0b0a00c45878b0b02d603c2018c0df11a500961b783730aa6016c20883ad04d20564068861d06e60dbc2a9805b08220eb41348b2b1a6a034c0ac803100c2037406f802480c30184591828d163d01861498060804b009459f8b35051e2ce2030c2991631016e25b84c101062cac2a983f3028e04c2029c09d022a1daa028c889022a043201fc26d194e09aa01ec371014100de2b0802d80fa010406a8001021e021400381bd042e04942d285950111009e678814b029a2af2012c0af05320a4c5994007822a001a00fc1ab02ca06ba003c007003e135427284eb018e02cc57f82c480470e6c000401f803e045400380be803f158408a8001003e03240a181410472043c00384330a7209040f8820f03be036424d843d004a04f401384af016e02cc2c98cd2803f08e40878007003e10cc120811503e2077c06c802300821214012c0cd0136032c05981811345008e11c801f048207c40ee8143000e010423f81190472007c12081f103ba001c02080c5090a0ae40fb81f5022a13fc012828b093e06dc0ae84a918da0f2401b82d102420aac2e8803d0b6e008c0b081691705009600f8115047209040f881df03ba001c019802503520104062810f03ee07d422b850501a60dd41a7834d093e00dc05d82d100ee00b401f816916062e1c5c185f315c900fe5a8808115ae04dc5ac402d81a605840b7808106622c52013c315038e039200fc033004a08fc00f4025847230fa00fc1150002043c00380270016007c012802c8067069c63c4025804e002c03b8033022a001c0568025092602fa019c0270016007c00381a90261007e08a84710472001c0bb81ad00f201945f3818f09f2121c029801f012a2e5c0594027821e001c01381c3003601ec01980790a2d00ce08a8001005b02dc066809b0522032a013c02d022a11c411c800703ba077c0d380d9041a14444ba80b2800f08e40038217037a043c01f805105ae12540a08033034e03e45ae81670156009c0308c3918b2019426981468067014416b8141007e0a9c24a81bd042e08e40ce8481139200cc030813880a3160c02d81d900a103e60a081bd03a216ec09f405b807e08e45e984eb15f2064201fc2170b0606f42278217037a074c2da823905ae050401f81cc80a301442b08115021e153402d82490109014624a8115000203e42a6805081f31354118852f0c6213ac2cd895701f1055611c8154826f0b043028b45024100c609b8031163603ac59a4031851e0a6401880eb167105661e183690099055e469876b0776037c699414d85262b220a5c29f03a90516152862c8213003448640af967e2cec1468b36810f021c08a88e28143000408440598f7a02bc2b18041042e0fd4057814500822cac3ef87d9014201642b1812f0fae132c28340598fb202bc1b787d700b202840a2c111015d01661dd80af00822cac3ef80590fa502863988115014104e611a8217037a07340e84137967e03ac593413598ba085c08a811c811b103424f408b81160b6c5a58d3681130224619808c80830104426412f8776037c1914041822a02fa000c001008104b600088bc824f000417f412580022532090c0010601047e0008762823b000441d410d80022272085c0011125042600088c6820f000445c4105800223d2081c0010f0903ee00088fc81f300044a140f580022512076c00111c1036e00088d481ab000448240cd80021e9a065c00110c1031e00088768183000442540bf800221f205bc00110fd02ce0008880816300043dd40af80021f72050c0010e6d02760008776813700043ab408f80021e0a046c00112690226000882a810f0004495408580021e3203ec0011189017e000890880b700044a7405180022542027c001105900ee0008854806b08c41e080ed0c5e1654297810b09aa00d2018cb27051e2c8200ac001120e00c400a83691201005644b801511b235040008907077600c4154890f01be13ec0008907068e0c141b788f88063242c000890700622394092890f0462013c48088f1076e005446c827512ae037c2cb857700760d2c47c84d50abe10944274031809e240400a88d911e209d417a8031016e204a027c001120e0f0c00a88d902221dcc027805b11f2030c02888e504ae2c7466b805f187202e41ab8c7506b1017e00a88d911f2239412b802700ba2ada028c001120e013c1cc805f05b20e2c088877300b623e400a8051063e1efc0f3890a80a301442c3405f8002)) (q (ReplayFast.packedGroup 6 0x2c00f80290186008403580fd0b0e18ac5ec80a70156000c1318013121a0b1466988ff112a0364666804317e2009400640218042000a014c0130006007c130800b11ed009e05b8014804b025c00180ab059e02cc0a080568043098c132809c803f031c16d401d800a2f0c00280a9179a2c1c00e81271775007600182a301562f0c5d68bcd00f22bd200bc0051685004606f889080070014001400b800a000c003c03d093e001402780ac800b01740378005000e005c1438190800f01bc0a2805d003e001602e8093003a00141298c2b00420042002c0050012007402e8093004e00ac00540058012007402e80931696004c0128623081a001469b80ab014201740608071000e00c2012c009003a0174005401d80de024c02e801c80430174010401b812e01b40194011802203bc008805501d62a6c0418a968023006c0088b23010a2c9a008c01b002201ec5904021804a2d8461180090015007e0048021003d00965b0802500430024010807d011a2ef2012cb610012007e058801f178d00860588ba101062eba00fc08117690076141828107d2023a00dc0af1521004604480831521001600280ab0017002c008808501062b32008c02f158d002e005802f1575002e5de807b158100165f7800505b6099c20a808b0026000c03780c10062027c041800712660b8c5e84007807623ba002c00f0016064c0018093010e030404f8007000a1dfa005c01317de179c00b80a9005206bc01c8810800f00c404f807300fa020c0428a8d04a62b9a001c021004a000c2f384dd0156001c24f8044800f00940108003015613742f3803d0089000e0018383009600b401280ab14460084012802b1906003c01f800b00c61874023801b0022001c28240118022078200dc025007e18b4010802b017e127402d80531685004621b8427012a124427780108007026401e8025007e18b400f80bf0152004c00c80a5000600a40244003809a00640528025007e18b400f80bf0006008401580a90156004c022843d081a0b34641801d072a0c4c00d807f008e054200dc467087201a400d8047009306bc0844045807e064c0488058803f0094010802b00c6026401e8025008e008401580a9003200fc0528bef091a09bc0228b2d0472007a022c025008e0114054801302aa306c41a403f80420094015809b007e02ac05a826f19060fa40e781e3009102d601280210056025c05a409b812e0084012802b013602d60a9806281370094010802b001e026c13780b507d2012204dc30f0171012663980ba804b00940178aaf18222a92010c0210136012456a80c4818f02ac01040c5818a04ec0a740c5813612b404d80c5011a30445bd40c5813630445ba40c180de0162027c40b009d02fe5e58bc101062ee204dc09b17462e740418baa8137026c5d88081177d026e03e808d176d000604d8000812b0254000403f807e000204ec09d000102ee1958000816f0564000404d809a000201ac035000102c61618000815b0ddc00040a589fa0002051c0f7000102861548000813325e4000409787860002049c36f000101d61b6800080df0da4000406d86ce000202fc397000101761b9800080970f14000403d8abe000201bc54b000100ce1f08000805b0f64000401987320002009c1150001003e088800080130f7c0004007938a0b7c3014001805a000406080010216004c00380190003000401b81348003158424e8001001215840878097001e00f410b84a303f2127c0ba843d0141003e2b0800700120524019849e8013158400383710b0604c4119811b009613a4087856106e217bc69c8b65001e002405680e10125012e0f880e904e20772000c007000208cc08d84eb03e203a40ee80e30bdd00062b08099087a00040878393023a025c05084fe8003026421b85610002012c01e84a308da028c20783cc809702640038149006705446718190800f00cc0038075021601bc08b40078182001c08e4033817e0314063804b049e029403680070176017c07d80b1046202dc2ca85890066025c09789a308120414076806b03ca067a019c007014a01b402f823101e6081c1108105027e104c02e84d50065031e00380c0818b02fc052805d08fe001c12f80c0814b029405fc10b00ea0472052c007192202ec11c843d00be02fc05280b0817f001c02580c0814b084c060851f037a3442050c0a1095e132c05240bb8002005205bc2c500bd013e1f9804e81670b4c0c640af952a020c547409b86f20dec1b48c88812f045c08f802d04661584251809a811f0024137403d8ac2128c01e809908a207e450d804f8a0e141404b849c807b158410c84a3022a00f408781f90456112c1b88075009e023c24f404f8ac208642518115007a043c0fc844b06e201d4265836503a604b405e804f023d023e21e80af03a613fc05e84d5072204b4047804f9316161c5ec8cd3009d023e0478349020502be257811f014b085428d86270af6263c083404f81ea265c027409d989213f204ac335012a040204bc4a7034502562138122807f00ac01f400585ea0012046c2990009022614b8004810b0a54002408385260012040c28f000901f6146800480f70a7c00240378a9a00da033c3c700cd01e614c813680ef2cac00040118022033a038c8bf00cb019403881c9018101c603280a500590196271854b06d2) (q (ReplayFast.packedGroup 3 0x263c47b40018026000c47788ff121a0efc00d80a30462008c47b8015018634cc44a80d90001002e0098065014200dc00880e7002d001600c8013000a0054006843d0016007414480c311ed00760098005002a0064001807502250016002801f001e007200cc013001e006200ec07700c2034c00e8aca803f0034001807504c20abc00e80ab0a4204aa006c005001e004c006801980161dc2006c003003e099412a800b0032004c01480c3001a288c16e8c6f039e0ac44778027004a23fc0108013025224340338894804f004c2ed85e117b21644619831f10221ef44898040804b0c1419240218026161c4c78026801b) (ReplayFast.packedGroup 2 0x3000e000400780130ee1000600280130006000406f83bb0016021c477890d0566143411882c50b2a01042c485af13460c0c3de8051002a34cc05e8009025e23da004c05f00ea2592000c00b0002002401680050026021c47788ff121a0acc094858713461ef40288015006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18134 : (runProg 6 (evenMask 217) (s18134,get4 s18134 0) p18134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h12 h15 h20 h28 h44 h46 h56 h64 h72 h76 h79 h80 h88 h103 h104 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u28 (R u20 (R u12 Z1421 12) 20) 28)
  have u26 := (R u28 (R u20 (R u12 Z1427 12) 20) 28)
  have u32 := (R u28 (R u20 (R u12 Z1430 12) 20) 28)
  have u60 := (R u28 (R u20 (R u12 Z1433 12) 20) 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s18134 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5528 u27 27) u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1493 93),Z6412,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2525 49),Z3771⟩,⟨⟨(R u72 Z284 72),(R Z5646 u26 26),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1812 u103 103),(R (R Z6651 u44 44) u64 64),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2818,(R Z4408 u56 56)⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),(R Z5741 u32 32),(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z7106 u64 64),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,(R u124 (R Z3101 u92 92) 124),(R Z4647 u103 103)⟩,⟨⟨Z1095,Z6020,Z1095,Z1095⟩,⟨(R u109 Z2317 109),(R Z7643 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3382,(R Z5171 u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5558,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1532 93),(R Z6460 u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2586 49),Z3873⟩,⟨⟨(R u72 Z332 72),(R Z5671 u27 27),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1840 u44 44),(R Z6806 u88 88),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u49 Z2895 49),(R Z4491 u27 27)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5785 u56 56),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2156,(R Z7257 u104 104),Z2156,Z2156⟩,Z3195,Z4707⟩,⟨⟨Z1164,(R Z6076 u44 44),Z1164,Z1164⟩,⟨(R u109 Z2361 109),(R Z7740 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3496,(R (R Z5432 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5597 u26 26) u27 27),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z6546 u116 116),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,Z2743,(R Z4148 u32 32)⟩,⟨⟨(R u12 Z470 12),(R Z5696 u27 27),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1937,(R Z6855 u64 64),Z1937,Z1937⟩,(R u124 Z2983 124),(R (R Z4537 u32 32) u56 56)⟩,⟨⟨Z979,(R Z5849 u56 56),Z979,Z979⟩,⟨Z2203,(R (R Z7376 u64 64) u104 104),Z2203,Z2203⟩,(R u124 Z3291 124),(R Z5104 u32 32)⟩,⟨⟨(R u93 Z1287 93),(R Z6138 u104 104),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R (R Z7799 u44 44) u104 104),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3645,(R Z5463 u32 32)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5620 u26 26),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1749,Z6586,Z1749,Z1749⟩,Z2778,Z4334⟩,⟨⟨Z554,(R Z5720 u32 32),Z554,Z554⟩,⟨(R Z1976 u104 104),(R (R Z6974 u88 88) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u124 Z3030 124),Z4588⟩,⟨⟨(R u28 (R u20 Z1000 20) 28),(R Z5982 u88 88),(R u28 (R u20 Z1000 20) 28),(R u28 (R u20 Z1000 20) 28)⟩,⟨Z2269,(R Z7533 u116 116),Z2269,Z2269⟩,(R u124 Z3308 124),(R Z5132 u27 27)⟩,⟨⟨(R Z1410 u92 92),(R Z6268 u44 44),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R Z2482 u104 104),Z3715,(R Z5505 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5534 u32 32) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1497 93),(R Z6420 u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2532 49),Z3811⟩,⟨⟨(R u72 Z288 72),(R (R Z5653 u27 27) u32 32),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1817 u103 103),(R Z6660 u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2831,(R (R Z4440 u26 26) u103 103)⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R Z5746 u32 32),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u45 Z2095 45),(R Z7169 u64 64),(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3105,(R Z4660 u56 56)⟩,⟨⟨Z1111,Z6034,Z1111,Z1111⟩,⟨(R u109 Z2321 109),(R Z7655 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3452,Z5181⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5575,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1536 93),(R (R Z6470 u88 88) u116 116),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2613 113),Z3879⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5676 u27 27) u56 56),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6817 u64 64),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u113 Z2927 113),(R Z4515 u32 32)⟩,⟨⟨(R Z908 u26 26),Z5805,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z2171,(R (R Z7272 u44 44) u116 116),Z2171,Z2171⟩,Z3207,(R Z4720 u56 56)⟩,⟨⟨Z1193,Z6084,Z1193,Z1193⟩,⟨(R u109 Z2365 109),(R (R Z7747 u64 64) u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3551,(R (R Z5439 u26 26) u56 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5602 u26 26) u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6554,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2755 u56 56),Z4167⟩,⟨⟨Z502,(R (R Z5703 u27 27) u56 56),Z502,Z502⟩,⟨(R Z1946 u46 46),(R (R Z6863 u44 44) u116 116),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u124 Z2987 124),(R Z4548 u32 32)⟩,⟨⟨(R Z984 u84 84),(R Z5859 u56 56),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z2212 u44 44),Z7492,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u124 Z3295 124),Z5114⟩,⟨⟨Z1341,Z6150,Z1341,Z1341⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z7811 u64 64) u104 104),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3675,Z5476⟩⟩,⟨⟨⟨Z244,(R (R Z5626 u26 26) u103 103),Z244,Z244⟩,⟨Z1759,(R Z6600 u64 64),Z1759,Z1759⟩,Z2783,Z4351⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z5725 u32 32) u103 103),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1990,Z7004,Z1990,Z1990⟩,(R u124 Z3034 124),Z4603⟩,⟨⟨(R u28 (R u20 Z1004 20) 28),Z5994,(R u28 (R u20 Z1004 20) 28),(R u28 (R u20 Z1004 20) 28)⟩,⟨(R u124 Z2274 124),(R Z7547 u44 44),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3318,(R Z5137 u27 27)⟩,⟨⟨(R u29 Z1472 29),(R Z6356 u88 88),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2506 113),Z3724,(R Z5514 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5538 u32 32) u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1508 29),Z6430,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2556 113),Z3830⟩,⟨⟨Z293,(R (R Z5657 u27 27) u32 32),Z293,Z293⟩,⟨Z1822,(R Z6756 u104 104),Z1822,Z1822⟩,(R Z2839 u103 103),(R Z4464 u26 26)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5753 u103 103),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u109 Z2115 109),Z7206,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u109 (R u93 Z3147 93) 109),Z4676⟩,⟨⟨(R Z1143 u88 88),Z6052,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2325 109),(R (R (R Z7667 u44 44) u88 88) u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3458,(R Z5189 u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5583 u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z6480 u88 88),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,(R u113 Z2617 113),Z3885⟩,⟨⟨(R u1 Z415 1),(R (R Z5682 u27 27) u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1871,(R (R Z6823 u88 88) u116 116),Z1871,Z1871⟩,Z2952,(R (R Z4521 u32 32) u103 103)⟩,⟨⟨(R Z930 u84 84),Z5816,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z2182,(R Z7314 u116 116),Z2182,Z2182⟩,(R Z3235 u64 64),(R Z5091 u32 32)⟩,⟨⟨(R Z1198 u88 88),Z6114,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2384 45),(R (R Z7769 u44 44) u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3613,(R (R Z5446 u27 27) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5607 u26 26) u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6568 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2764,(R Z4176 u56 56)⟩,⟨⟨(R Z507 u76 76),(R Z5710 u32 32),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1967,Z6918,Z1967,Z1967⟩,Z2991,(R Z4560 u103 103)⟩,⟨⟨(R u28 (R u20 Z991 20) 28),Z5868,(R u28 (R u20 Z991 20) 28),(R u28 (R u20 Z991 20) 28)⟩,⟨Z2223,(R Z7502 u88 88),Z2223,Z2223⟩,Z3299,(R Z5118 u26 26)⟩,⟨⟨(R Z1355 u92 92),Z6184,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R Z7839 u64 64) u116 116),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,Z3690,(R Z5483 u103 103)⟩⟩,⟨⟨⟨Z266,(R Z5632 u26 26),Z266,Z266⟩,⟨Z1763,(R (R Z6608 u104 104) u116 116),Z1763,Z1763⟩,Z2787,(R Z4377 u32 32)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z5730 u32 32) u103 103),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1999,(R (R Z7016 u44 44) u116 116),Z1999,Z1999⟩,Z3044,Z4620⟩,⟨⟨(R u20 Z1008 20),(R Z6002 u44 44),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u124 Z2282 124),(R (R Z7577 u64 64) u88 88),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3327,(R (R Z5144 u32 32) u56 56)⟩,⟨⟨(R u93 Z1485 93),(R Z6380 u116 116),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2511 113),Z3741,(R Z5520 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5547 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1528 93),Z6440,(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2575,Z3855⟩,⟨⟨(R u15 Z318 15),(R (R Z5662 u27 27) u32 32),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1830,(R Z6771 u104 104),Z1830,Z1830⟩,(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R Z4472 u27 27) u32 32)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5767 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z2128 109),Z7248,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z3179 u46 46) u64 64),Z4692⟩,⟨⟨Z1148,Z6064,Z1148,Z1148⟩,⟨(R u109 Z2357 109),(R (R Z7684 u64 64) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3464,(R Z5423 u103 103)⟩⟩,⟨⟨⟨Z88,(R (R Z5592 u26 26) u27 27),Z88,Z88⟩,⟨(R u93 Z1590 93),(R Z6538 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2714 113),Z4132⟩,⟨⟨(R u65 Z441 65),(R Z5688 u27 27),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1924,(R Z6842 u116 116),Z1924,Z1924⟩,(R u124 Z2975 124),(R Z4531 u32 32)⟩,⟨⟨Z934,(R (R Z5834 u56 56) u103 103),Z934,Z934⟩,⟨Z2186,(R Z7362 u104 104),Z2186,Z2186⟩,Z3259,(R Z5098 u56 56)⟩,⟨⟨(R (R (R Z1225 u8 8) u32 32) u56 56),(R Z6124 u88 88),(R (R (R Z1225 u8 8) u32 32) u56 56),(R (R (R Z1225 u8 8) u32 32) u56 56)⟩,⟨(R u45 Z2394 45),(R Z7778 u44 44),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3635,(R Z5458 u32 32)⟩⟩,⟨⟨⟨Z141,(R Z5616 u26 26),Z141,Z141⟩,⟨Z1729,(R Z6576 u44 44),Z1729,Z1729⟩,Z2773,Z4188⟩,⟨⟨Z512,(R Z5715 u32 32),Z512,Z512⟩,⟨(R Z1972 u104 104),Z6950,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R Z3023 u27 27) u60 60),Z4572⟩,⟨⟨(R u20 Z996 20),Z5960,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z2238,(R (R Z7506 u88 88) u116 116),Z2238,Z2238⟩,Z3304,(R (R Z5123 u26 26) u56 56)⟩,⟨⟨Z1406,(R Z6202 u104 104),Z1406,Z1406⟩,(R u80 Z2471 80),Z3706,(R Z5495 u56 56)⟩⟩,⟨⟨⟨(R u72 Z276 72),(R (R Z5639 u26 26) u56 56),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1788,(R (R Z6626 u64 64) u104 104),Z1788,Z1788⟩,Z2805,(R Z4392 u103 103)⟩,⟨⟨Z671,(R Z5736 u32 32),Z671,Z671⟩,⟨Z2035,Z7054,Z2035,Z2035⟩,(R u124 Z3084 124),(R Z4631 u103 103)⟩,⟨⟨(R u93 Z1076 93),Z6010,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2313 109),(R (R Z7611 u64 64) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3335,Z5159⟩,⟨⟨(R u93 Z1489 93),(R Z6400 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2515 113),Z3762,(R (R Z5524 u27 27) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5530 u27 27),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1494 93),Z6414,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2527 49),Z3773⟩,⟨⟨(R u72 Z285 72),(R (R Z5648 u26 26) u56 56),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1813 u103 103),(R Z6654 u116 116),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2820,(R (R Z4428 u26 26) u32 32)⟩,⟨⟨(R u80 Z708 80),(R Z5742 u32 32),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z2083,(R (R Z7112 u88 88) u116 116),Z2083,Z2083⟩,(R u124 (R (R Z3102 u92 92) u116 116) 124),(R Z4648 u103 103)⟩,⟨⟨Z1105,Z6024,Z1105,Z1105⟩,⟨(R u109 Z2318 109),(R (R Z7646 u88 88) u116 116),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3385,Z5173⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5562 u56 56) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1533 93),(R (R Z6462 u88 88) u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2587 49),Z3874⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z5672 u27 27) u103 103),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1848,Z6808,Z1848,Z1848⟩,(R u49 Z2901 49),(R Z4495 u27 27)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5792 u56 56) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7259 u116 116),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3202,(R Z4715 u56 56)⟩,⟨⟨Z1167,(R Z6078 u116 116),Z1167,Z1167⟩,⟨(R u109 Z2362 109),(R (R Z7741 u44 44) u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3506,(R Z5434 u26 26)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5598 u26 26) u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1659,(R Z6548 u116 116),Z1659,Z1659⟩,Z2751,Z4152⟩,⟨⟨(R u12 Z472 12),(R Z5697 u27 27),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1940,(R (R Z6856 u44 44) u104 104),Z1940,Z1940⟩,(R u124 Z2984 124),(R (R Z4539 u32 32) u56 56)⟩,⟨⟨Z980,Z5855,Z980,Z980⟩,⟨Z2204,(R (R Z7382 u44 44) u64 64),Z2204,Z2204⟩,Z3292,Z5106⟩,⟨⟨(R u93 Z1292 93),(R Z6140 u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z7802 u44 44) u64 64) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3651,Z5464⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5621 u26 26) u56 56),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1750,Z6588,Z1750,Z1750⟩,Z2780,Z4336⟩,⟨⟨Z558,(R (R Z5721 u32 32) u56 56),Z558,Z558⟩,⟨Z1983,(R (R Z6975 u44 44) u88 88),Z1983,Z1983⟩,(R u124 Z3031 124),(R Z4592 u103 103)⟩,⟨⟨(R u20 Z1001 20),(R Z5984 u88 88),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z2270,Z7534,Z2270,Z2270⟩,(R u124 Z3309 124),(R Z5133 u27 27)⟩,⟨⟨(R Z1411 u92 92),Z6274,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u49 Z2490 49),Z3716,(R (R Z5509 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5535 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1498 93),(R Z6424 u44 44),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2553 113),Z3816⟩,⟨⟨(R u72 Z289 72),(R (R Z5654 u27 27) u32 32),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1818,(R Z6724 u44 44),Z1818,Z1818⟩,(R Z2834 u103 103),(R Z4447 u26 26)⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R Z5748 u32 32) u56 56),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u45 Z2096 45),Z7174,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u45 (R u29 Z3115 29) 45),Z4668⟩,⟨⟨Z1114,Z6046,Z1114,Z1114⟩,⟨(R u109 Z2322 109),(R (R (R Z7661 u88 88) u104 104) u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3454,Z5182⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5577 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1553,(R (R Z6472 u88 88) u116 116),Z1553,Z1553⟩,(R u113 Z2614 113),Z3880⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5679 u27 27),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6819 u88 88),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u113 Z2933 113),(R Z4516 u32 32)⟩,⟨⟨Z926,(R Z5807 u56 56),Z926,Z926⟩,⟨Z2176,(R (R Z7277 u44 44) u64 64),Z2176,Z2176⟩,Z3208,Z4731⟩,⟨⟨(R Z1195 u88 88),Z6086,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2381,(R (R Z7748 u44 44) u116 116),Z2381,Z2381⟩,Z3559,(R Z5441 u26 26)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5603 u26 26) u32 32),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6556,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2757 u56 56),Z4171⟩,⟨⟨Z503,(R (R Z5704 u27 27) u56 56),Z503,Z503⟩,⟨(R Z1950 u46 46),(R (R Z6868 u44 44) u64 64),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u124 Z2988 124),(R Z4551 u32 32)⟩,⟨⟨(R Z985 u84 84),Z5862,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z2214 u44 44),(R Z7494 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u124 Z3296 124),(R (R Z5115 u26 26) u27 27)⟩,⟨⟨Z1350,Z6154,Z1350,Z1350⟩,⟨Z2435,(R (R Z7819 u44 44) u116 116),Z2435,Z2435⟩,Z3680,(R Z5477 u56 56)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5628 u26 26) u56 56) u103 103),Z247,Z247⟩,⟨Z1760,(R (R Z6602 u44 44) u104 104),Z1760,Z1760⟩,Z2784,Z4352⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z5726 u32 32) u103 103),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1993,(R (R Z7009 u44 44) u104 104),Z1993,Z1993⟩,(R u124 Z3035 124),Z4604⟩,⟨⟨(R u20 Z1005 20),Z5996,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u124 Z2276 124),(R Z7553 u116 116),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3321,(R Z5138 u32 32)⟩,⟨⟨(R u29 Z1476 29),Z6362,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2507 113),Z3733,(R Z5515 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5540 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1509 29),Z6432,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2557 113),Z3842⟩,⟨⟨Z298,(R (R Z5658 u27 27) u32 32),Z298,Z298⟩,⟨Z1824,(R Z6757 u44 44),Z1824,Z1824⟩,Z2868,(R Z4467 u26 26)⟩,⟨⟨(R u80 Z819 80),Z5754,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u109 Z2116 109),(R Z7208 u44 44),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4679 u56 56)⟩,⟨⟨(R Z1144 u88 88),(R Z6054 u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2326 109),(R (R Z7668 u44 44) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3460,Z5192⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5586,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1580 93),(R (R Z6492 u64 64) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R Z2649 u56 56) u60 60),(R Z3930 u32 32)⟩,⟨⟨(R u1 Z420 1),(R (R (R Z5683 u27 27) u56 56) u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u45 Z1873 45),Z6839,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2963,(R (R Z4523 u32 32) u103 103)⟩,⟨⟨(R Z931 u84 84),(R (R Z5824 u56 56) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z2183,Z7353,Z2183,Z2183⟩,Z3237,Z5093⟩,⟨⟨(R Z1199 u88 88),Z6118,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2385 45),(R (R Z7770 u104 104) u116 116),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3620,(R Z5448 u27 27)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5610 u26 26),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6570 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2770,Z4183⟩,⟨⟨(R Z508 u76 76),(R Z5711 u32 32),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1968,(R Z6920 u88 88),Z1968,Z1968⟩,Z2992,Z4564⟩,⟨⟨(R u20 Z993 20),(R Z5871 u56 56),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z2224,(R Z7503 u88 88),Z2224,Z2224⟩,(R u124 Z3301 124),(R (R Z5119 u26 26) u103 103)⟩,⟨⟨(R Z1356 u92 92),(R Z6186 u88 88),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3691,(R (R Z5484 u56 56) u103 103)⟩⟩,⟨⟨⟨Z267,(R (R Z5634 u26 26) u56 56),Z267,Z267⟩,⟨Z1765,(R Z6610 u104 104),Z1765,Z1765⟩,Z2801,(R Z4379 u32 32)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5731 u32 32) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z2001,(R Z7017 u44 44),Z2001,Z2001⟩,Z3051,(R Z4624 u103 103)⟩,⟨⟨(R u28 (R u20 Z1009 20) 28),(R Z6004 u44 44),(R u28 (R u20 Z1009 20) 28),(R u28 (R u20 Z1009 20) 28)⟩,⟨(R u124 Z2285 124),Z7588,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3328,(R Z5146 u32 32)⟩,⟨⟨(R u93 Z1486 93),Z6382,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2512 113),Z3756,(R (R Z5521 u27 27) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5551 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1529 93),(R Z6454 u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2576 49),Z3861⟩,⟨⟨(R u15 Z320 15),(R (R Z5664 u27 27) u103 103),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1831,(R Z6773 u116 116),Z1831,Z1831⟩,(R (R Z2890 u88 88) u104 104),(R Z4476 u27 27)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5779 u56 56),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2136,(R Z7249 u104 104),Z2136,Z2136⟩,(R Z3180 u64 64),(R Z4695 u56 56)⟩,⟨⟨Z1154,Z6066,Z1154,Z1154⟩,⟨(R u109 Z2358 109),(R Z7733 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3465,Z5425⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5593 u26 26) u27 27),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1592 93),(R Z6540 u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2731,(R Z4140 u26 26)⟩,⟨⟨Z455,(R (R Z5689 u27 27) u56 56),Z455,Z455⟩,⟨Z1930,(R Z6848 u104 104),Z1930,Z1930⟩,(R u124 Z2976 124),(R Z4532 u32 32)⟩,⟨⟨Z936,(R Z5837 u103 103),Z936,Z936⟩,⟨Z2187,(R Z7364 u116 116),Z2187,Z2187⟩,Z3260,Z5101⟩,⟨⟨(R (R Z1278 u26 26) u27 27),Z6130,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z7781 u44 44) u64 64),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3639,(R Z5459 u32 32)⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),(R (R Z5617 u26 26) u103 103),(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨Z1730,(R Z6578 u116 116),Z1730,Z1730⟩,Z2774,(R Z4327 u32 32)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z5716 u32 32),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R Z1973 u104 104),(R Z6952 u44 44),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u124 Z3026 124),(R Z4576 u56 56)⟩,⟨⟨(R u28 (R u20 Z997 20) 28),Z5974,(R u28 (R u20 Z997 20) 28),(R u28 (R u20 Z997 20) 28)⟩,⟨Z2239,Z7522,Z2239,Z2239⟩,Z3305,(R Z5126 u26 26)⟩,⟨⟨(R Z1407 u92 92),Z6214,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u80 Z2474 80),Z3707,Z5498⟩⟩,⟨⟨⟨(R u72 Z277 72),(R Z5642 u26 26),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1799,(R (R Z6628 u64 64) u104 104),Z1799,Z1799⟩,Z2807,Z4399⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z5737 u32 32),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z2041,Z7082,Z2041,Z2041⟩,(R u124 Z3090 124),(R Z4632 u103 103)⟩,⟨⟨(R u93 Z1077 93),Z6012,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2314 109),(R (R Z7612 u44 44) u116 116),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3337,(R Z5161 u56 56)⟩,⟨⟨(R u93 Z1490 93),(R Z6402 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2516 113),Z3763,(R Z5525 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5531 u27 27),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1495 93),Z6416,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2528 49),Z3774⟩,⟨⟨(R u72 Z286 72),(R (R Z5649 u26 26) u56 56),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1814 u103 103),(R Z6656 u116 116),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2822,(R Z4432 u26 26)⟩,⟨⟨Z722,(R (R Z5743 u32 32) u56 56),Z722,Z722⟩,⟨(R u45 Z2084 45),(R (R Z7117 u64 64) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 (R (R Z3103 u92 92) u116 116) 124),Z4651⟩,⟨⟨Z1107,Z6030,Z1107,Z1107⟩,⟨(R u109 Z2319 109),(R (R Z7652 u88 88) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3434,Z5178⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5565 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1534 93),(R (R Z6464 u88 88) u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2591 49),Z3875⟩,⟨⟨(R u72 Z380 72),(R Z5674 u27 27),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1853,(R Z6811 u44 44),Z1853,Z1853⟩,(R u49 Z2907 49),(R Z4508 u27 27)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5795 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z7265 u44 44) u104 104),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,Z3205,(R Z4716 u56 56)⟩,⟨⟨Z1172,(R Z6080 u116 116),Z1172,Z1172⟩,⟨(R u109 Z2363 109),(R (R Z7742 u104 104) u116 116),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3542,(R Z5437 u26 26)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5599 u26 26) u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6550,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2753,(R Z4160 u103 103)⟩,⟨⟨Z491,(R (R Z5698 u27 27) u56 56),Z491,Z491⟩,⟨Z1943,(R (R Z6857 u104 104) u116 116),Z1943,Z1943⟩,(R u124 Z2985 124),(R (R Z4540 u32 32) u56 56)⟩,⟨⟨Z982,Z5856,Z982,Z982⟩,⟨Z2205,(R Z7489 u88 88),Z2205,Z2205⟩,Z3293,(R Z5107 u103 103)⟩,⟨⟨(R u93 Z1293 93),(R Z6146 u116 116),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2411 109),(R (R Z7803 u104 104) u116 116),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3653,(R Z5469 u56 56)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5624 u26 26),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1751,(R Z6598 u64 64),Z1751,Z1751⟩,Z2781,(R Z4340 u103 103)⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z5723 u32 32),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1984,(R (R Z6976 u88 88) u116 116),Z1984,Z1984⟩,(R u124 Z3032 124),Z4596⟩,⟨⟨(R u20 Z1002 20),Z5990,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u124 Z2271 124),(R (R Z7540 u104 104) u116 116),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3314,(R (R Z5134 u27 27) u56 56)⟩,⟨⟨Z1412,Z6350,Z1412,Z1412⟩,(R u49 Z2495 49),Z3718,(R (R Z5510 u26 26) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5536 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1499 93),(R Z6426 u116 116),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2554 113),Z3817⟩,⟨⟨Z290,(R (R (R Z5655 u27 27) u32 32) u103 103),Z290,Z290⟩,⟨Z1819,(R Z6725 u116 116),Z1819,Z1819⟩,(R Z2837 u103 103),(R Z4451 u26 26)⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R Z5749 u32 32) u56 56),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z2107,(R Z7180 u104 104),Z2107,Z2107⟩,(R u45 (R u29 Z3121 29) 45),Z4671⟩,⟨⟨Z1140,Z6048,Z1140,Z1140⟩,⟨(R u109 Z2323 109),(R (R Z7662 u88 88) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3455,(R Z5183 u56 56)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5580,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z6474 u88 88),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,(R u113 Z2615 113),Z3881⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z5680 u27 27) u103 103),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6820 u88 88),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,Z2942,(R Z4519 u32 32)⟩,⟨⟨Z927,(R Z5812 u56 56),Z927,Z927⟩,⟨Z2177,Z7310,Z2177,Z2177⟩,Z3209,Z4732⟩,⟨⟨(R Z1196 u88 88),(R Z6100 u64 64),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2382,(R (R Z7753 u44 44) u64 64),Z2382,Z2382⟩,Z3589,(R Z5442 u26 26)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5604 u26 26) u32 32) u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6566 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2762,Z4172⟩,⟨⟨Z504,(R Z5708 u32 32),Z504,Z504⟩,⟨Z1956,(R (R Z6873 u64 64) u116 116),Z1956,Z1956⟩,Z2989,(R Z4552 u32 32)⟩,⟨⟨(R Z986 u84 84),(R Z5864 u56 56),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2219,(R Z7495 u116 116),Z2219,Z2219⟩,(R u124 Z3297 124),(R (R Z5116 u26 26) u32 32)⟩,⟨⟨Z1353,Z6156,Z1353,Z1353⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z7822 u44 44) u64 64) u116 116),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,Z3684,Z5480⟩⟩,⟨⟨⟨Z256,(R (R Z5630 u26 26) u103 103),Z256,Z256⟩,⟨Z1761,(R (R Z6604 u44 44) u104 104),Z1761,Z1761⟩,Z2785,(R Z4356 u56 56)⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z5727 u32 32) u103 103),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1996,(R Z7011 u104 104),Z1996,Z1996⟩,Z3038,(R Z4608 u56 56)⟩,⟨⟨(R u28 (R u20 Z1006 20) 28),(R Z5998 u104 104),(R u28 (R u20 Z1006 20) 28),(R u28 (R u20 Z1006 20) 28)⟩,⟨Z2279,(R (R Z7571 u44 44) u88 88),Z2279,Z2279⟩,Z3323,(R (R Z5140 u32 32) u103 103)⟩,⟨⟨(R u29 (R Z1483 u13 13) 29),Z6366,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u113 Z2508 113),Z3735,(R (R Z5517 u26 26) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5541 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1510 29),Z6434,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2558 113),Z3852⟩,⟨⟨Z300,(R (R (R Z5659 u27 27) u32 32) u56 56),Z300,Z300⟩,⟨Z1825,(R Z6758 u116 116),Z1825,Z1825⟩,(R (R Z2887 u104 104) u116 116),(R (R Z4469 u27 27) u32 32)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5757 u56 56),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u109 Z2121 109),(R Z7209 u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4680 u56 56)⟩,⟨⟨(R Z1145 u88 88),(R Z6056 u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2328 109),(R (R (R Z7672 u44 44) u64 64) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3462,(R Z5420 u32 32)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5587 u26 26) u27 27) u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1581 93),Z6534,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2682 49),Z3934⟩,⟨⟨(R u65 Z434 65),(R (R Z5685 u27 27) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u109 Z1905 109),(R Z6840 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2970 u26 26) u60 60),(R (R Z4524 u32 32) u103 103)⟩,⟨⟨(R Z932 u84 84),(R (R Z5828 u56 56) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2184,(R Z7354 u104 104),Z2184,Z2184⟩,Z3242,Z5096⟩,⟨⟨Z1200,Z6120,Z1200,Z1200⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z7775 u64 64) u104 104),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3632,(R (R Z5450 u27 27) u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5612 u26 26),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1712,(R Z6572 u104 104),Z1712,Z1712⟩,Z2771,Z4184⟩,⟨⟨(R Z509 u76 76),(R Z5712 u32 32),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1969,Z6946,Z1969,Z1969⟩,Z2999,Z4565⟩,⟨⟨(R u28 (R u20 Z994 20) 28),Z5954,(R u28 (R u20 Z994 20) 28),(R u28 (R u20 Z994 20) 28)⟩,⟨Z2236,(R (R Z7504 u88 88) u104 104),Z2236,Z2236⟩,(R u124 Z3302 124),(R Z5121 u26 26)⟩,⟨⟨(R Z1357 u92 92),Z6194,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3703,(R Z5487 u103 103)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z5637 u26 26),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1770,(R Z6614 u104 104),Z1770,Z1770⟩,Z2802,(R Z4380 u32 32)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5733 u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z2031,(R (R Z7021 u44 44) u64 64),Z2031,Z2031⟩,(R u124 Z3079 124),(R Z4627 u103 103)⟩,⟨⟨(R u29 Z1044 29),(R Z6006 u116 116),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2290 u76 76),(R Z7590 u44 44),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3331,(R Z5147 u32 32)⟩,⟨⟨(R u93 Z1487 93),Z6384,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2513 113),Z3758,(R Z5522 u27 27)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5555 u56 56),Z35,Z35⟩,⟨(R u93 Z1530 93),(R Z6456 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2578 49),Z3866⟩,⟨⟨(R Z323 u8 8),(R Z5667 u27 27),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1834,(R Z6794 u88 88),Z1834,Z1834⟩,(R (R (R Z2891 u88 88) u104 104) u116 116),(R (R Z4484 u27 27) u103 103)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5781,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2144,(R Z7250 u44 44),Z2144,Z2144⟩,(R (R Z3181 u46 46) u64 64),Z4703⟩,⟨⟨Z1155,(R Z6070 u104 104),Z1155,Z1155⟩,⟨(R u109 Z2359 109),(R Z7734 u44 44),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3467,Z5430⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5594 u26 26) u27 27) u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1594 93),(R Z6542 u44 44),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2734,(R Z4143 u27 27)⟩,⟨⟨Z459,(R Z5693 u27 27),Z459,Z459⟩,⟨Z1934,(R Z6849 u44 44),Z1934,Z1934⟩,Z2978,(R Z4535 u32 32)⟩,⟨⟨(R u20 Z946 20),(R Z5843 u56 56),(R u20 Z946 20),(R u20 Z946 20)⟩,⟨Z2188,(R Z7369 u64 64),Z2188,Z2188⟩,Z3261,(R Z5102 u26 26)⟩,⟨⟨(R u93 Z1281 93),Z6134,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2396 45),(R (R Z7786 u64 64) u116 116),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3642,(R (R Z5460 u32 32) u56 56)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z5618 u26 26),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1735,(R Z6580 u116 116),Z1735,Z1735⟩,Z2775,(R Z4328 u32 32)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z5717 u32 32) u103 103),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R Z1974 u104 104),(R Z6953 u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u124 Z3028 124),Z4584⟩,⟨⟨(R u28 (R u20 Z998 20) 28),Z5978,(R u28 (R u20 Z998 20) 28),(R u28 (R u20 Z998 20) 28)⟩,⟨Z2240,(R Z7525 u116 116),Z2240,Z2240⟩,Z3306,(R (R Z5127 u27 27) u32 32)⟩,⟨⟨(R Z1408 u92 92),(R Z6246 u88 88),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u80 Z2477 80),Z3710,(R Z5499 u56 56)⟩⟩,⟨⟨⟨Z282,(R (R Z5643 u26 26) u56 56),Z282,Z282⟩,⟨Z1800,(R (R Z6632 u44 44) u116 116),Z1800,Z1800⟩,Z2815,Z4400⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),(R Z5738 u32 32),(R (R (R Z693 u13 13) u16 16) u46 46),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z7083 u88 88),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,(R u124 (R Z3099 u116 116) 124),(R (R Z4636 u56 56) u103 103)⟩,⟨⟨(R u93 Z1082 93),Z6014,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2315 109),(R (R Z7622 u64 64) u116 116),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3373,(R Z5166 u103 103)⟩,⟨⟨(R u93 Z1491 93),(R Z6404 u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2521 113),Z3765,(R Z5526 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5533 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1496 93),(R Z6418 u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2529 49),Z3794⟩,⟨⟨(R u72 Z287 72),(R Z5652 u26 26),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1815,(R Z6658 u116 116),Z1815,Z1815⟩,Z2828,(R Z4436 u26 26)⟩,⟨⟨(R u15 Z741 15),(R Z5745 u32 32),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u45 Z2089 45),(R (R Z7157 u44 44) u64 64),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u124 (R (R Z3104 u92 92) u116 116) 124),Z4656⟩,⟨⟨Z1108,Z6032,Z1108,Z1108⟩,⟨(R u109 Z2320 109),(R (R Z7654 u88 88) u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3451,(R Z5179 u56 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5573 u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1535 93),(R (R Z6468 u44 44) u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2612 113),Z3878⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5675 u27 27),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1859,(R Z6812 u116 116),Z1859,Z1859⟩,(R u113 Z2921 113),(R Z4511 u27 27)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5803 u56 56),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z7266 u104 104) u116 116),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3206,(R Z4719 u56 56)⟩,⟨⟨Z1187,Z6082,Z1187,Z1187⟩,⟨(R u109 Z2364 109),(R Z7746 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3547,(R Z5438 u26 26)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5600 u26 26) u32 32) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6552,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2754,Z4164⟩,⟨⟨Z492,(R Z5700 u27 27),Z492,Z492⟩,⟨(R Z1945 u46 46),(R (R Z6862 u64 64) u104 104),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u124 Z2986 124),(R Z4547 u32 32)⟩,⟨⟨(R Z983 u84 84),(R Z5858 u56 56),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z2211 u44 44),Z7491,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3294,Z5109⟩,⟨⟨(R u93 Z1299 93),(R Z6148 u116 116),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2420 109),(R (R (R Z7807 u64 64) u104 104) u116 116),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3672,(R Z5473 u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5625 u26 26) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1755,(R Z6599 u64 64),Z1755,Z1755⟩,Z2782,Z4347⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z5724 u32 32),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1987,(R Z6995 u116 116),Z1987,Z1987⟩,(R u124 Z3033 124),Z4599⟩,⟨⟨(R u28 (R u20 Z1003 20) 28),Z5992,(R u28 (R u20 Z1003 20) 28),(R u28 (R u20 Z1003 20) 28)⟩,⟨Z2273,(R (R Z7546 u44 44) u116 116),Z2273,Z2273⟩,Z3317,(R Z5136 u27 27)⟩,⟨⟨(R u29 Z1468 29),(R Z6354 u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2505 49),Z3719,(R Z5512 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5537 u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1500,(R Z6428 u116 116),Z1500,Z1500⟩,(R u113 Z2555 113),Z3823⟩,⟨⟨Z291,(R (R Z5656 u27 27) u32 32),Z291,Z291⟩,⟨Z1821,Z6755,Z1821,Z1821⟩,(R Z2838 u103 103),(R Z4452 u26 26)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5752 u32 32),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u109 Z2110 109),(R Z7182 u116 116),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u109 (R u93 Z3141 93) 109),Z4675⟩,⟨⟨(R Z1142 u88 88),Z6050,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2324 109),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3456,(R Z5188 u56 56)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5582 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1568 29),(R Z6476 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2616 113),Z3882⟩,⟨⟨(R u1 Z408 1),(R (R Z5681 u27 27) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z6822 u44 44) u88 88),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,Z2946,(R Z4520 u32 32)⟩,⟨⟨Z929,(R Z5813 u56 56),Z929,Z929⟩,⟨Z2180,Z7311,Z2180,Z2180⟩,(R Z3234 u64 64),(R Z5090 u27 27)⟩,⟨⟨(R Z1197 u88 88),Z6102,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2383 45),(R (R Z7758 u64 64) u116 116),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3591,(R (R Z5443 u27 27) u32 32)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5606 u26 26) u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6567 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2763,(R Z4175 u56 56)⟩,⟨⟨(R Z506 u76 76),(R (R Z5709 u32 32) u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1957,(R Z6910 u44 44),Z1957,Z1957⟩,Z2990,Z4556⟩,⟨⟨(R u20 Z990 20),(R Z5865 u56 56),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2222,Z7497,Z2222,Z2222⟩,Z3298,(R Z5117 u26 26)⟩,⟨⟨(R Z1354 u92 92),Z6170,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R Z7835 u116 116),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,Z3689,(R Z5482 u103 103)⟩⟩,⟨⟨⟨Z265,(R (R Z5631 u26 26) u103 103),Z265,Z265⟩,⟨Z1762,(R (R Z6606 u104 104) u116 116),Z1762,Z1762⟩,Z2786,Z4364⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R (R Z5728 u32 32) u56 56) u103 103),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1998,(R (R Z7015 u64 64) u104 104),Z1998,Z1998⟩,Z3043,Z4619⟩,⟨⟨(R u28 (R u20 Z1007 20) 28),(R Z6000 u104 104),(R u28 (R u20 Z1007 20) 28),(R u28 (R u20 Z1007 20) 28)⟩,⟨(R u124 Z2280 124),(R (R Z7572 u88 88) u116 116),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3325,(R Z5142 u32 32)⟩,⟨⟨(R u93 Z1484 93),(R Z6378 u116 116),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2509 113),Z3737,(R Z5519 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5543 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1527 93),Z6436,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R Z2574 u116 116),Z3854⟩,⟨⟨(R u15 Z315 15),(R (R Z5661 u27 27) u32 32),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1828,Z6770,Z1828,Z1828⟩,(R (R Z2888 u88 88) u116 116),(R (R Z4471 u27 27) u32 32)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R Z5764 u56 56) u103 103),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u109 Z2122 109),(R (R Z7231 u44 44) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3158,Z4687⟩,⟨⟨(R Z1147 u88 88),Z6062,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2356 109),(R Z7680 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3463,Z5422⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5589 u26 26) u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1583 93),Z6536,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2708 113),Z3946⟩,⟨⟨(R u65 Z440 65),(R (R Z5686 u27 27) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u109 Z1906 109),(R Z6841 u44 44),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u124 Z2973 124),(R Z4528 u32 32)⟩,⟨⟨(R Z933 u84 84),(R (R Z5833 u56 56) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2185,(R Z7356 u116 116),Z2185,Z2185⟩,Z3258,Z5097⟩,⟨⟨(R u20 Z1202 20),(R Z6122 u88 88),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u45 Z2393 45),(R (R Z7776 u44 44) u116 116),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3633,(R (R Z5456 u32 32) u103 103)⟩⟩,⟨⟨⟨Z139,(R (R Z5613 u26 26) u56 56),Z139,Z139⟩,⟨Z1723,(R Z6574 u44 44),Z1723,Z1723⟩,Z2772,Z4187⟩,⟨⟨(R Z511 u76 76),(R (R Z5713 u32 32) u56 56),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R Z1971 u104 104),(R Z6947 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3011,Z4568⟩,⟨⟨(R u20 Z995 20),Z5958,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z2237,(R (R Z7505 u44 44) u88 88),Z2237,Z2237⟩,(R u124 Z3303 124),(R Z5122 u26 26)⟩,⟨⟨(R Z1359 u92 92),Z6198,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u80 Z2468 80),Z3704,(R Z5490 u56 56)⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z5638 u26 26),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1784,(R Z6616 u104 104),Z1784,Z1784⟩,Z2804,Z4388⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5734 u32 32) u56 56),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z2032,Z7039,Z2032,Z2032⟩,(R u124 Z3081 124),(R Z4628 u103 103)⟩,⟨⟨(R u93 Z1070 93),(R Z6008 u116 116),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R Z7605 u44 44) u104 104),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,Z3333,Z5152⟩,⟨⟨(R u93 Z1488 93),Z6386,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2514 113),Z3759,(R Z5523 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5557,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1531 93),(R Z6458 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2579 49),Z3868⟩,⟨⟨(R u72 Z329 72),(R (R Z5668 u27 27) u56 56),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1837,(R Z6800 u116 116),Z1837,Z1837⟩,(R (R (R Z2892 u88 88) u104 104) u116 116),(R Z4487 u27 27)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5782,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2146,(R Z7251 u116 116),Z2146,Z2146⟩,(R (R Z3182 u46 46) u64 64),Z4704⟩,⟨⟨Z1158,(R Z6074 u44 44),Z1158,Z1158⟩,⟨(R u109 Z2360 109),(R Z7735 u116 116),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3495,(R (R Z5431 u26 26) u27 27)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5596 u26 26) u27 27),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u80 Z1648 80),(R Z6544 u44 44),(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2742,(R Z4147 u32 32)⟩,⟨⟨(R u12 Z460 12),(R (R Z5694 u27 27) u56 56),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1936,(R Z6850 u116 116),Z1936,Z1936⟩,Z2979,(R Z4536 u32 32)⟩,⟨⟨(R Z962 u27 27),(R Z5848 u56 56),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z2189,(R (R Z7371 u104 104) u116 116),Z2189,Z2189⟩,Z3263,(R Z5103 u27 27)⟩,⟨⟨(R u93 Z1286 93),Z6136,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 (R u15 Z2397 15) 45),(R (R (R Z7797 u44 44) u104 104) u116 116),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,Z3644,(R Z5462 u32 32)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5619 u26 26),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1737,Z6582,Z1737,Z1737⟩,Z2776,Z4332⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z5719 u32 32),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1975,(R Z6973 u88 88),Z1975,Z1975⟩,(R u124 Z3029 124),Z4587⟩,⟨⟨(R u20 Z999 20),Z5980,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z2241,(R Z7532 u44 44),Z2241,Z2241⟩,(R u124 Z3307 124),(R (R Z5130 u27 27) u103 103)⟩,⟨⟨(R Z1409 u92 92),(R Z6266 u44 44),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u80 Z2480 80),Z3712,(R Z5504 u56 56)⟩⟩,⟨⟨⟨Z283,(R Z5645 u26 26),Z283,Z283⟩,⟨Z1811,(R Z6636 u44 44),Z1811,Z1811⟩,Z2817,Z4403⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),(R (R Z5739 u32 32) u56 56),(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z7089 u116 116),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,(R u124 (R (R Z3100 u92 92) u116 116) 124),(R Z4644 u103 103)⟩,⟨⟨(R u93 Z1083 93),Z6016,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2316 109),(R Z7629 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3375,(R (R Z5168 u56 56) u103 103)⟩,⟨⟨(R u93 Z1492 93),Z6410,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2523 49),Z3767,(R Z5527 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18134 ok18134)
