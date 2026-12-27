import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s25947 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 83570400690200) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 1130533262801600592) (lf 125908377247941) (lf 125908377247941)) (lf 128108541542600)) (node (node (lf 9740205152082650513412) (lf 107214597963816) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433647) (lf 963880277863219272) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 101165002129428) (lf 114912724082885) (lf 114912724082885)) (lf 139104664576181)) (node (node (lf 83417800140907063963435012) (lf 10603528222) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857884217955877012) (lf 1130517865209397262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 9076680879959936892964) (lf 135804653068487) (lf 135804653068487)) (lf 3178761)) (node (node (lf 2214797333) (lf 117660629778496) (lf 2214797333) (lf 2214797333)) (node (lf 4094074909) (lf 1071946881670430756) (lf 4094074909) (lf 4094074909)) (lf 106994141370981130044981282) (lf 3178821))) (node (node (node (lf 1597579) (lf 11678277678) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 7084324430306089467934) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 1099008061853302892) (lf 57729259987013) (lf 57729259987013)) (lf 68726792233005)) (node (node (lf 13624254603) (lf 918844280247222307) (lf 13624254603) (lf 13624254603)) (node (lf 12819226767) (lf 1130494775062216712) (lf 12819226767) (lf 12819226767)) (node (lf 8707854109071898083468) (lf 891802890870751264) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986667575)) (node (node (lf 117110136316053) (lf 12885426216) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669463) (lf 1130512368053829652) (lf 135802102669463) (lf 135802102669463)) (node (lf 794709) (lf 9076870031144286797860) (lf 794709) (lf 794709)) (lf 3162391)) (node (node (lf 1286299) (lf 14227865684) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 1071947981182058534) (lf 4362592311) (lf 4362592311)) (lf 1876069) (lf 3457359))) (node (node (node (lf 13221568645) (lf 786467) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 918833285130780712) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 7674584199774221926408) (lf 57729796874249) (lf 57729796874249)) (lf 925807)) (node (node (lf 112710479093893) (lf 1135024762163740739) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 1130537656016338952) (lf 12282388627) (lf 12282388627)) (node (lf 14027423944) (lf 1044942872669356064) (lf 14027423944) (lf 14027423944)) (lf 2072701)) (node (node (lf 84023517438318590189256710) (lf 11543511084) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717040857240) (lf 1062934734277804054) (lf 101717040857240) (lf 101717040857240)) (node (lf 2056415) (lf 8560181070686570725444) (lf 2056415) (lf 2056415)) (lf 3326245)) (node (node (lf 990895282651873420) (lf 6641539518842936737816) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581121) (lf 129754721378412) (lf 1581121) (lf 1581121)) (lf 15906676901) (lf 3162467))) (node (node (node (lf 4764917767) (lf 878288799225069596) (lf 4764917767) (lf 4764917767)) (node (lf 11068532857727317475340) (lf 9298113870836938735660) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044949476249747592) (lf 936826793187606542) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1657386792662138960)) (node (node (lf 95668115988618) (lf 10201464856) (lf 95668115988618) (lf 95668115988618)) (node (lf 99517816152213) (lf 1062934733606715404) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206549) (lf 1108019656671526944) (lf 134705007206549) (lf 134705007206549)) (lf 17249042624)) (node (node (lf 118208171532423) (lf 112162266251316) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564843) (lf 135247849324571) (lf 1564843) (lf 1564843)) (lf 8389369933) (lf 3391797)) (node (node (lf 53328528793629) (lf 7527055291976643887128) (lf 53328528793629) (lf 53328528793629)) (node (lf 614467) (lf 1130537660042870852) (lf 614467) (lf 614467)) (lf 15638257863) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939990040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 7084261378811794538524) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 1130538760359821392) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449976939)) (node (node (lf 110511187370119) (lf 13087146024) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049777679) (lf 9298122900026426048596) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510062301381) (lf 7674584206371291693076) (lf 121510062301381) (lf 121510062301381)) (lf 139104664330421)) (node (node (lf 83418980840616371656237060) (lf 100066161770526) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 34638307581975) (lf 1130533258372415502) (lf 34638307581975) (lf 34638307581975)) (node (lf 999917328870719638) (lf 8781541981979301953572) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293449)) (node (node (lf 101715094462613) (lf 112163608428616) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107741) (lf 140754334023716) (lf 8389107741) (lf 8389107741)) (lf 1876163) (lf 3293509))) (node (node (node (lf 1409359877) (lf 12886237248) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 9297969747952281223198) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 1130538762238869612) (lf 44535120453641) (lf 44535120453641)) (lf 139104127639725)) (node (node (lf 1155085) (lf 1135017070347386952) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 1130511267736879112) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449665551) (lf 101166210138144) (lf 7449665551) (lf 7449665551)) (lf 135805928259766)) (node (node (lf 117110136283269) (lf 14362001448) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 1062934734143586324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510157849) (lf 140749837746214) (lf 6510157849) (lf 6510157849)) (lf 3391773)) (node (node (lf 1286173) (lf 14362214486) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 1107976778201088038) (lf 4228309039) (lf 4228309039)) (lf 7047258149) (lf 3277145))) (node (node (node (lf 11074183301) (lf 1335408) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 109957605818408) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 8560172030501967134728) (lf 110514274869385) (lf 110514274869385)) (lf 16040935654)) (node (node (lf 918820095354028164) (lf 86871619387416) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 29140480991253) (lf 140754333794312) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430150867) (lf 1044943972181000224) (lf 14430150867) (lf 14430150867)) (lf 141304224719085)) (node (node (lf 100615582834835) (lf 100067235512366) (lf 100615582834835) (lf 100615582834835)) (node (lf 499763) (lf 140747891458070) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 9076861048134287851600) (lf 1728667) (lf 1728667)) (lf 3326247)) (node (node (lf 34636696838159) (lf 918817891967893528) (lf 34636696838159) (lf 34636696838159)) (node (lf 1441187619047702560) (lf 138004682702958) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 1892455) (lf 3178857))) (node (node (node (lf 11208302727) (lf 963877533110681628) (lf 11208302727) (lf 11208302727)) (node (lf 11611234469) (lf 954858786031042606) (lf 11611234469) (lf 11611234469)) (node (lf 13758980235) (lf 828752500919402510) (lf 13758980235) (lf 13758980235)) (lf 16577896691)) (node (node (lf 1543675923) (lf 94568469331996) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 1107970729880502284) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653364884) (lf 7674593222366639472676) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3162371)) (node (node (lf 7895918115861830975622) (lf 12080513076) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466523) (lf 17181925408) (lf 1466523) (lf 1466523)) (lf 16980353237) (lf 3408183)) (node (node (lf 35736342732825) (lf 7822284261949826400280) (lf 35736342732825) (lf 35736342732825)) (node (lf 1663171) (lf 1044943975603830854) (lf 1663171) (lf 1663171)) (lf 16040911015) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 10469531676) (lf 1335429) (lf 1335429)) (node (lf 810742502000967812) (lf 9297933718055750565916) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 118210990497927) (lf 1130534363923857512) (lf 118210990497927) (lf 118210990497927)) (lf 16040943787)) (node (node (lf 900803497552822404) (lf 963864884028997667) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11142328850567594852366) (lf 698136016694919176) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306155323533) (lf 891795194289324054) (lf 130306155323533) (lf 130306155323533)) (lf 1103514964915290292)) (node (node (lf 99516339626131) (lf 116558836432926) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957927) (lf 1107970730014720014) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 8707800041680603316260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260685)) (node (node (lf 84122707067016) (lf 13422690376) (lf 84122707067016) (lf 84122707067016)) (node (lf 16980123837) (lf 1130511269750145062) (lf 16980123837) (lf 16980123837)) (lf 1892547) (lf 3227975))) (node (node (node (lf 2483134469) (lf 13423370312) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 9298023791147809767454) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436416069) (lf 1108016360619688046) (lf 5436416069) (lf 5436416069)) (lf 139104127393965)) (node (node (lf 42334217805837) (lf 112163273179212) (lf 42334217805837) (lf 42334217805837)) (node (lf 12886327468) (lf 1130517864806744072) (lf 12886327468) (lf 12886327468)) (node (lf 1504262754050555918) (lf 108863999754272) (lf 1504262754050555918) (lf 1504262754050555918)) (lf 7986913385)) (node (node (lf 7822230220957683957892) (lf 95669054717996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 1107970730417373204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558296054108602394) (lf 1071971072872398928) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3359007)) (node (node (lf 85835946946058649289785356) (lf 16912449648) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516143) (lf 107764488822852) (lf 516143) (lf 516143)) (lf 7852564549) (lf 3539291))) (node (node (node (lf 1006706695) (lf 711652308504789016) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 963882476215304232) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 7305649320498383061004) (lf 128107132035269) (lf 128107132035269)) (lf 16040902830)) (node (node (lf 1171471) (lf 98966247473176) (lf 1171471) (lf 1171471)) (node (lf 11363716799950764785700) (lf 1130494775330652172) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14430134419) (lf 1062963868517138464) (lf 14430134419) (lf 14430134419)) (lf 9445872513899808129212)) (node (node (lf 118208171548823) (lf 116559910174766) (lf 118208171548823) (lf 118208171548823)) (node (lf 417835) (lf 107762541953056) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 9076897092324469669996) (lf 1810525) (lf 1810525)) (lf 3440941)) (node (node (lf 122606218043535) (lf 83570400231448) (lf 122606218043535) (lf 122606218043535)) (node (lf 17248559295) (lf 1130512371275055172) (lf 17248559295) (lf 17248559295)) (lf 7986864231) (lf 3178861))) (node (node (node (lf 13355835527) (lf 918821190502998046) (lf 13355835527) (lf 13355835527)) (node (lf 12684992677) (lf 963870383332311094) (lf 12684992677) (lf 12684992677)) (node (lf 59928820162629) (lf 8560027918612425900046) (lf 59928820162629) (lf 59928820162629)) (lf 2007157)) (node (node (lf 12013707411) (lf 105563585773596) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 738675560569667598) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1062950678135930916) (lf 1761367) (lf 1761367)) (lf 3260675)) (node (node (lf 7896026205551422750854) (lf 112162400469046) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056347) (lf 891802896575283236) (lf 2056347) (lf 2056347)) (lf 16980353181) (lf 3506491)) (node (node (lf 10625756950164884652056) (lf 7896125281440327368728) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 97926090784102505085681668) (lf 1071965573368102982) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1908841) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 13087522846) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 918820092333621276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 1130538761970434152) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 68726792478765)) (node (node (lf 1006739467) (lf 963869282075697204) (lf 1006739467) (lf 1006739467)) (node (lf 16040452267) (lf 698140414741495816) (lf 16040452267) (lf 16040452267)) (node (lf 8117504253868195217548) (lf 7674584207470803320854) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986896983)) (node (node (lf 99516339658901) (lf 138549069316126) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015777091735) (lf 1130494775867523092) (lf 105015777091735) (lf 105015777091735)) (node (lf 794711) (lf 1153035864822644772) (lf 794711) (lf 794711)) (lf 3178773)) (node (node (lf 101165338624136) (lf 13690994764) (lf 101165338624136) (lf 101165338624136)) (node (lf 12684992669) (lf 1130517866820010022) (lf 12684992669) (lf 12684992669)) (lf 1925283) (lf 3391821))) (node (node (node (lf 4630814725) (lf 14228676692) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 954849989938020382) (lf 57727112241161) (lf 57727112241161)) (node (lf 4899512329) (lf 101164196823048) (lf 4899512329) (lf 4899512329)) (lf 1135037413930401964)) (node (node (lf 95118293049483) (lf 963886874261880899) (lf 95118293049483) (lf 95118293049483)) (node (lf 3691421747) (lf 1130533257969762312) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 134152767569952) (lf 6510223433) (lf 6510223433)) (lf 206716105818216)) (node (node (lf 30238650327059) (lf 109962706092076) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288719513) (lf 101165472858134) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056413) (lf 1071986466035187820) (lf 2056413) (lf 2056413)) (lf 3244321)) (node (node (lf 121506572181645) (lf 6715317487938654404632) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575583) (lf 114361558589520) (lf 12953575583) (lf 12953575583)) (lf 15638241477) (lf 3473761))) (node (node (node (lf 1543626759) (lf 954846689523949592) (lf 1543626759) (lf 1543626759)) (node (lf 33538124849165) (lf 1135023662652096552) (lf 33538124849165) (lf 33538124849165)) (node (lf 1044949476249747652) (lf 6051198666989325418510) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 62129856913489)) (node (node (lf 96217938911367) (lf 112160387203096) (lf 96217938911367) (lf 96217938911367)) (node (lf 11363716799950764670996) (lf 1130512367516958732) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 7852433477) (lf 140753058463776) (lf 7852433477) (lf 7852433477)) (lf 25636552766)) (node (node (lf 100615985488019) (lf 138550143057966) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548459) (lf 138004279394336) (lf 1548459) (lf 1548459)) (lf 6510321693) (lf 3457327)) (node (node (lf 999903581552459918) (lf 7084324427007554584600) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151800) (lf 1062957274601717828) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7986798631) (lf 3375473))) (node (node (node (lf 7305658333200028598407) (lf 963857187447791646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906218125) (lf 918844281589432392) (lf 15906218125) (lf 15906218125)) (node (lf 59928551661581) (lf 1153011674090078222) (lf 59928551661581) (lf 59928551661581)) (lf 8389566517)) (node (node (lf 29139004497941) (lf 117658213859356) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 882790748645785614) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7986667543) (lf 140749837729828) (lf 7986667543) (lf 7986667543)) (lf 3482023)) (node (node (lf 18143619768329) (lf 12214730806) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362575917) (lf 1130517866685792292) (lf 4362575917) (lf 4362575917)) (lf 1585320401323032608) (lf 3408193)) (node (node (lf 352291) (lf 954846690329395224) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 1130538759688732742) (lf 117111747322053) (lf 117111747322053)) (lf 7047028777) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 1466531) (lf 711654505716105244) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 1071971070926241872) (lf 117111747289221) (lf 117111747289221)) (lf 128108541542600)) (node (node (lf 79791760605869319544422404) (lf 112155286634531) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 25841409253391) (lf 954875277631717452) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871749) (lf 891794094777696276) (lf 130305886871749) (lf 130305886871749)) (lf 134706483601589)) (node (node (lf 83418980732527781374738436) (lf 94568603549726) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424645268) (lf 1044920335231418382) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976533143) (lf 7674737337554715590692) (lf 122609976533143) (lf 122609976533143)) (lf 3211529)) (node (node (lf 1677893641) (lf 12885688384) (lf 1677893641) (lf 1677893641)) (node (lf 8389107765) (lf 1098968479434702884) (lf 8389107765) (lf 8389107765)) (lf 1892581) (lf 3195205))) (node (node (node (lf 7158066364012550996100) (lf 13087653934) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 7822194193255813709854) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 1130537662727225452) (lf 40136939708425) (lf 40136939708425)) (lf 110016824881924623630630988)) (node (node (lf 11476787339) (lf 954873085252239432) (lf 11476787339) (lf 11476787339)) (node (lf 16040583343) (lf 101165472743432) (lf 16040583343) (lf 16040583343)) (node (lf 7449747527) (lf 936838887815544864) (lf 7449747527) (lf 7449747527)) (lf 135805995245751)) (node (node (lf 99516339626117) (lf 13422362664) (lf 99516339626117) (lf 99516339626117)) (node (lf 100617327796375) (lf 1130517865612050452) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510256153) (lf 1153056755543883812) (lf 6510256153) (lf 6510256153)) (lf 3211543)) (node (node (lf 1302683) (lf 14227996756) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 1130534359494672422) (lf 4362592303) (lf 4362592303)) (lf 7315726437) (lf 3539279))) (node (node (node (lf 10000375941) (lf 1335392) (lf 10000375941) (lf 10000375941)) (node (lf 3154485291) (lf 954863182198259752) (lf 3154485291) (lf 3154485291)) (node (lf 7047028745) (lf 936849886690279432) (lf 7047028745) (lf 7047028745)) (lf 7584210991)) (node (node (lf 112711552835717) (lf 1135024766928781398) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308953267) (lf 1107970729612066824) (lf 16308953267) (lf 16308953267)) (node (lf 1712332) (lf 1107993268392067104) (lf 1712332) (lf 1712332)) (lf 1711436585663037500)) (node (node (lf 84023517546404981246148614) (lf 11543642156) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105565532897432) (lf 1071941933532561430) (lf 105565532897432) (lf 105565532897432)) (node (lf 1826971) (lf 9076861041537218084932) (lf 1826971) (lf 1826971)) (lf 3162407)) (node (node (lf 8117414155484147122316) (lf 7822131139562495524888) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047702560) (lf 138004548485228) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 16443547845) (lf 3195235))) (node (node (node (lf 4765048839) (lf 900827138327379996) (lf 4765048839) (lf 4765048839)) (node (lf 11068532865973856059404) (lf 7896026214343152943150) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044949476249731208) (lf 1107963581577822222) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1657386792527921232)) (node (node (lf 95668115988614) (lf 138548666662936) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702322573477) (lf 1130533258238197772) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470204565) (lf 140753863868448) (lf 134704470204565) (lf 134704470204565)) (lf 17249042624)) (node (node (lf 118209782210711) (lf 116560312827956) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564827) (lf 135250333057056) (lf 1564827) (lf 1564827)) (lf 6241755165) (lf 3424565)) (node (node (lf 35736342749209) (lf 7896017195049270280216) (lf 35736342749209) (lf 35736342749209)) (node (lf 680003) (lf 1107993270875504708) (lf 680003) (lf 680003)) (lf 15638257831) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 10201096216) (lf 1106053) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 711654510547943452) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 1062977065811017832) (lf 1630279) (lf 1630279)) (lf 16040960235)) (node (node (lf 110511187370117) (lf 138551552344104) (lf 110511187370117) (lf 110511187370117)) (node (lf 11142112669538808283150) (lf 1135023662652325972) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306155323589) (lf 1062950677062189076) (lf 130306155323589) (lf 130306155323589)) (lf 1135041812513980628)) (node (node (lf 86321931657363) (lf 105563719991326) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633159703) (lf 1071941932995690510) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 9002902910864219226148) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326217)) (node (node (lf 101715094462601) (lf 116561655005256) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559221) (lf 101166211096614) (lf 12953559221) (lf 12953559221)) (lf 1876131) (lf 3342661))) (node (node (node (lf 2483101701) (lf 12885450816) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 7896026205547059920926) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7047028807) (lf 140754334613612) (lf 7047028807) (lf 7047028807)) (lf 130307900154029)) (node (node (lf 24740957888523) (lf 954875276826345507) (lf 24740957888523) (lf 24740957888523)) (node (lf 12953444525) (lf 891797947497889800) (lf 12953444525) (lf 12953444525)) (node (lf 1504262754050588742) (lf 891803990382395424) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 135805928128694)) (node (node (lf 6641530511650192507012) (lf 786472) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925158) (lf 1130533258775068692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794649) (lf 9076861025044543668262) (lf 794649) (lf 794649)) (lf 3473693)) (node (node (lf 18143888187405) (lf 138552827412566) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228309023) (lf 1130538757541249062) (lf 4228309023) (lf 4228309023)) (lf 7852630117) (lf 3359067))) (node (node (node (lf 13221666949) (lf 1597552) (lf 13221666949) (lf 13221666949)) (node (lf 11745452171) (lf 109958679560232) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035271) (lf 8560181037701221892104) (lf 128107132035271) (lf 128107132035271)) (lf 131407344877742)) (node (node (lf 918828891447050372) (lf 10200875032) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412517) (lf 1130484879725854732) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309199059) (lf 1107994367903711264) (lf 16309199059) (lf 16309199059)) (lf 9445872513900345131228)) (node (node (lf 118207768879251) (lf 105564793733166) (lf 118207768879251) (lf 118207768879251)) (node (lf 499755) (lf 90170355646496) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 9076861061328427384936) (lf 2056395) (lf 2056395)) (lf 3457321)) (node (node (lf 10551816850933027127318) (lf 954846689523728408) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 175926223028256) (lf 138005085356148) (lf 175926223028256) (lf 175926223028256)) (lf 7449944167) (lf 3211625))) (node (node (node (lf 13355786375) (lf 878301993499017246) (lf 13355786375) (lf 13355786375)) (node (lf 11611234445) (lf 9298023803242437673012) (lf 11611234445) (lf 11611234445)) (node (lf 1053954476615417994) (lf 7231862345302922264590) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16443662547)) (node (node (lf 3422740499) (lf 95667980976156) (lf 3422740499) (lf 3422740499)) (node (lf 134702859493557) (lf 1130538755796418572) (lf 134702859493557) (lf 134702859493557)) (node (lf 1098995421161226388) (lf 891813892295540772) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3187075)) (node (node (lf 7896026205551489900690) (lf 138550545711156) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056371) (lf 747687708499165220) (lf 2056371) (lf 2056371)) (lf 14832803997) (lf 3424567)) (node (node (lf 53328528777241) (lf 7896071238244798824472) (lf 53328528777241) (lf 53328528777241)) (node (lf 1728707) (lf 1130531063107223622) (lf 1728707) (lf 1728707)) (lf 16577781959) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 13087506460) (lf 1597573) (lf 1597573)) (node (lf 1026919682631049378) (lf 7822203199355556839452) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 963880284776317062) (lf 1099005862830047336) (lf 963880284776317062) (lf 963880284776317062)) (lf 9224444023324234301610)) (node (node (lf 109961364447366) (lf 107213927350316) (lf 109961364447366) (lf 109961364447366)) (node (lf 11142328850567594819598) (lf 1130481580922486792) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306960629957) (lf 1107967979624333334) (lf 130306960629957) (lf 130306960629957)) (lf 1135041811574325428)) (node (node (lf 117108525670547) (lf 117658348077086) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957911) (lf 85222083526676) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510272597) (lf 8781587017975575740452) (lf 6510272597) (lf 6510272597)) (lf 3162383)) (node (node (lf 101165338640532) (lf 138551887888456) (lf 101165338640532) (lf 101165338640532)) (node (lf 12685058221) (lf 891803996086911014) (lf 12685058221) (lf 12685058221)) (lf 1892515) (lf 3260743))) (node (node (node (lf 4630618117) (lf 13691543628) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 9298059819944828796958) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 1130538762373087342) (lf 57729796874309) (lf 57729796874309)) (lf 1135037413930598604)) (node (node (lf 9887797112474035109892) (lf 1135019264605519939) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1573038) (lf 1044920334828765192) (lf 1573038) (lf 1573038)) (node (lf 1712209) (lf 114361557975072) (lf 1712209) (lf 1712209)) (lf 974965)) (node (node (lf 1237015) (lf 98967589650476) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 85222217744406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 1062977067757174888) (lf 1827037) (lf 1827037)) (lf 3408159)) (node (node (lf 85837127663781805736280084) (lf 6346382606463792283672) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516127) (lf 138001864130628) (lf 516127) (lf 516127)) (lf 6778560549) (lf 3318163))) (node (node (node (lf 1543577607) (lf 819738699561877528) (lf 1543577607) (lf 1543577607)) (node (lf 24741897609229) (lf 112157702848552) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 7674584201973245181964) (lf 114912455598217) (lf 114912455598217)) (lf 131407344877742)) (node (node (lf 3154370575) (lf 100065759117336) (lf 3154370575) (lf 3154370575)) (node (lf 11363716799950764785684) (lf 101165472776204) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1744981) (lf 1107999865461932064) (lf 1744981) (lf 1744981)) (lf 9335178535360133824700)) (node (node (lf 100615582834823) (lf 117659421818926) (lf 100615582834823) (lf 100615582834823)) (node (lf 11584834534455200006170) (lf 138001997414432) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321749) (lf 1153055660864077932) (lf 6510321749) (lf 6510321749)) (lf 3457325)) (node (node (lf 855771350710796430) (lf 6420241640352802766872) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559225) (lf 1130517868833275972) (lf 12953559225) (lf 12953559225)) (lf 7449927751) (lf 3244397))) (node (node (node (lf 11208417415) (lf 954849988058832926) (lf 11208417415) (lf 11208417415)) (node (lf 11611185293) (lf 7896161332227578953792) (lf 11611185293) (lf 11611185293)) (node (lf 44535388872717) (lf 8781388847497343172622) (lf 44535388872717) (lf 44535388872717)) (lf 8389566579)) (node (node (lf 12013723795) (lf 109961632350236) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 747682759824424974) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839151127) (lf 1071957877390688292) (lf 5839151127) (lf 5839151127)) (lf 3318163)) (node (node (lf 1253401) (lf 116560447045686) (lf 1253401) (lf 1253401)) (node (lf 9224227824150015983770) (lf 1130512369127571492) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 14967038111) (lf 3522875)) (node (node (lf 10625756967207516225560) (lf 918817893310365720) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 97926681079912863791333380) (lf 1130534361642156102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7584161895) (lf 3473789)))) (node (node (node (node (lf 1597575) (lf 1335336) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 918821190502776862) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 140754334580840) (lf 1646665) (lf 1646665)) (lf 68727060930637)) (node (node (lf 2885804043) (lf 963870381587324982) (lf 2885804043) (lf 2885804043)) (node (lf 12819226791) (lf 85221278220296) (lf 12819226791) (lf 12819226791)) (node (lf 8707800064226900869260) (lf 1153035863883120662) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 974935)) (node (node (lf 117108525703317) (lf 11543085096) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802505339063) (lf 101165472841748) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510272537) (lf 8781695104366632828964) (lf 6510272537) (lf 6510272537)) (lf 3195157)) (node (node (lf 1269787) (lf 13691125836) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 1044926383417786406) (lf 16980091053) (lf 16980091053)) (lf 1990851) (lf 3457357))) (node (node (node (lf 9463472261) (lf 14362632278) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 9298113863140357341214) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 891787497707929608) (lf 57729259970569) (lf 57729259970569)) (lf 1135037413527748780)) (node (node (lf 112710479093899) (lf 116561319690324) (lf 112710479093899) (lf 112710479093899)) (node (lf 3557187603) (lf 1071941932593037320) (lf 3557187603) (lf 3557187603)) (node (lf 7584096337) (lf 135252279214112) (lf 7584096337) (lf 7584096337)) (lf 2072827)) (node (node (lf 47832446984211) (lf 112161729380396) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288703129) (lf 891797948437413910) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 1108015263054217324) (lf 1810587) (lf 1810587)) (lf 3178789)) (node (node (lf 846763051944411276) (lf 7379400274593406222360) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 138002669437008) (lf 12819292335) (lf 12819292335)) (lf 15638241445) (lf 3490145))) (node (node (node (lf 2617368583) (lf 963853888912908312) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723173) (lf 7084360466799689891884) (lf 59927477723173) (lf 59927477723173)) (node (lf 936859236700815496) (lf 6051207674188580175886) (lf 936859236700815496) (lf 936859236700815496)) (lf 62129722695761)) (node (node (lf 783713206178758790) (lf 116558433779736) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740197) (lf 1130517865075179532) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704818709) (lf 1108015258624950304) (lf 5704818709) (lf 5704818709)) (lf 25636487230)) (node (node (lf 118208171532435) (lf 100067638165556) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548443) (lf 129752774836256) (lf 1548443) (lf 1548443)) (lf 6241820749) (lf 3506479)) (node (node (lf 8191210140077751713934) (lf 7822194189957278826520) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1597507) (lf 1130533261996294212) (lf 1597507) (lf 1597507)) (lf 6912794663) (lf 3408241))) (node (node (node (lf 1122313) (lf 963877533244899358) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 918844282663174216) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947140) (lf 8781587005880947834894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7852433461)) (node (node (lf 46732801155093) (lf 10469769244) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 1130511268139532302) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 7305793448880598712356) (lf 65426780905495) (lf 65426780905495)) (lf 3514795)) (node (node (lf 2214797335) (lf 109964048269376) (lf 2214797335) (lf 2214797335)) (node (lf 4362575901) (lf 1044925283906158628) (lf 4362575901) (lf 4362575901)) (lf 843877) (lf 3506497)) (node (node (lf 417827) (lf 954846691403137048) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 1044949473161969744) (lf 125907840344261) (lf 125907840344261)) (lf 108807456308923179341512744) (lf 3383707))))) (node (node (node (node (node (lf 548871) (lf 3539327) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 6346391615862070296604) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1130534362313244752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638249672)) (node (node (lf 9740205152083657170950) (lf 112163272884264) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 34637770711055) (lf 954875278705459276) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713566560397) (lf 1107966880112705556) (lf 112713566560397) (lf 112713566560397)) (lf 139104664461525)) (node (node (lf 83418980840616371656237074) (lf 95668115193886) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1499191) (lf 1130531059349127182) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 8560181053094384680996) (lf 135804116066455) (lf 135804116066455)) (lf 3227913)) (node (node (lf 2214797321) (lf 12885819456) (lf 2214797321) (lf 2214797321)) (node (lf 4094009373) (lf 1107975678689460260) (lf 4094009373) (lf 4094009373)) (lf 1925349) (lf 3227973))) (node (node (node (lf 1089541) (lf 12080930868) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 7822203200455068467230) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416071) (lf 1108015258624950299) (lf 5436416071) (lf 5436416071)) (lf 110016382146554406048989228)) (node (node (lf 13624270987) (lf 963880277192015939) (lf 13624270987) (lf 13624270987)) (node (lf 16040452239) (lf 138001058430984) (lf 16040452239) (lf 16040452239)) (node (lf 5436399631) (lf 1107975676205760544) (lf 5436399631) (lf 5436399631)) (lf 135805189939383)) (node (node (lf 117108525670533) (lf 13690830888) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 1044920335634071572) (lf 105015642742935) (lf 105015642742935)) (node (lf 696345) (lf 936849888703545382) (lf 696345) (lf 696345)) (lf 3277079)) (node (node (lf 1269907) (lf 138552693194836) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 1098969578946330662) (lf 4362592287) (lf 4362592287)) (lf 7852597349) (lf 3244369))) (node (node (node (lf 11074117765) (lf 786499) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 918844280247222312) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 1062950676256882696) (lf 114912455614661) (lf 114912455614661)) (lf 7584210991)) (node (node (lf 112711552966797) (lf 138551552344176) (lf 112711552966797) (lf 112711552966797)) (node (lf 8929043885775664726162) (lf 1130538755527983112) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712328) (lf 140750642249760) (lf 1712328) (lf 1712328)) (lf 1711436585662906428)) (node (node (lf 84023517546408279848181766) (lf 138550008840236) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105565532881048) (lf 1130537656955863062) (lf 105565532881048) (lf 105565532881048)) (node (lf 1728715) (lf 9076861042636729712710) (lf 1728715) (lf 1728715)) (lf 3211559)) (node (node (lf 1302559) (lf 819738698689347608) (lf 1302559) (lf 1302559)) (node (lf 175926223028284) (lf 130854232637467) (lf 175926223028284) (lf 175926223028284)) (lf 16443547813) (lf 3228003))) (node (node (node (lf 9597689991) (lf 918841536836894748) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238057828838834188) (lf 900815590502498350) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 630859) (lf 140747018076174) (lf 630859) (lf 630859)) (lf 7986913395)) (node (node (lf 783713206178758790) (lf 86871887822876) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573461) (lf 1130534357749841932) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653364932) (lf 140753998102560) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2105536)) (node (node (lf 118209782145159) (lf 117659824472116) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056383) (lf 138005219033120) (lf 2056383) (lf 2056383)) (lf 8389369885) (lf 3473717)) (node (node (lf 53328528793625) (lf 810731503327019032) (lf 53328528793625) (lf 53328528793625)) (node (lf 1614019) (lf 1130538759554515012) (lf 1614019) (lf 1614019)) (lf 16577847527) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 13087473688) (lf 1138821) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 9297870667660967264284) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 1130533264412213352) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906726091)) (node (node (lf 83572078723204) (lf 878301994438541356) (lf 83572078723204) (lf 83572078723204)) (node (lf 11142328850567594852390) (lf 698134917183275016) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912724033677) (lf 1153035863748902932) (lf 114912724033677) (lf 114912724033677)) (lf 1135041812513980596)) (node (node (lf 99516071190675) (lf 109961766567966) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512784544503578662) (lf 1130534357884059662) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108003719927611542) (lf 9076689887159191650340) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195149)) (node (node (lf 101715094446217) (lf 117661166649416) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 138001058676774) (lf 12953559213) (lf 12953559213)) (lf 1925351) (lf 3162439))) (node (node (node (lf 4630585349) (lf 13087801408) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652258) (lf 7379562407478526738462) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4899528713) (lf 1099009161364930670) (lf 4899528713) (lf 4899528713)) (lf 139104127590605)) (node (node (lf 42333143932939) (lf 954875284275494988) (lf 42333143932939) (lf 42333143932939)) (node (lf 12886327468) (lf 1130512367248523272) (lf 12886327468) (lf 12886327468)) (node (lf 1504246260973486094) (lf 1107976775717404704) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 1112522164304265398)) (node (node (lf 7822122132367603810436) (lf 917544) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651925142) (lf 1130534358286712852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 598041) (lf 1044949475108126800) (lf 598041) (lf 598041)) (lf 3490077)) (node (node (lf 33537319477269) (lf 917600) (lf 33537319477269) (lf 33537319477269)) (node (lf 516151) (lf 140748629696550) (lf 516151) (lf 516151)) (lf 7315693637) (lf 3391835))) (node (node (node (lf 13221798021) (lf 16912769148) (lf 13221798021) (lf 13221798021)) (node (lf 15772016811) (lf 1135017065582231592) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614601) (lf 9076861008551869251592) (lf 114912455614601) (lf 114912455614601)) (lf 131407344877742)) (node (node (lf 918828892453707914) (lf 94568200896536) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64324987412501) (lf 85221546655756) (lf 64324987412501) (lf 64324987412501)) (node (lf 14295916691) (lf 140750776483872) (lf 14295916691) (lf 14295916691)) (lf 9445872513900345131196)) (node (node (lf 87421443301511) (lf 109962840309806) (lf 87421443301511) (lf 87421443301511)) (node (lf 516147) (lf 91269867290656) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 1153051262549065832) (lf 1663131) (lf 1663131)) (lf 3375405)) (node (node (lf 10551816850933027127310) (lf 963853888912687128) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 175926223011872) (lf 17181925560) (lf 175926223011872) (lf 175926223011872)) (lf 7047274567) (lf 3309929))) (node (node (node (lf 10134610055) (lf 900806791725080606) (lf 10134610055) (lf 10134610055)) (node (lf 15906218155) (lf 7822320306140008218676) (lf 15906218155) (lf 15906218155)) (node (lf 1679437) (lf 7305649321597894688782) (lf 1679437) (lf 1679437)) (lf 16443662515)) (node (node (lf 82814444134824463330082835) (lf 98966515908636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973625493) (lf 698139315632504846) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 936849888569327652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195139)) (node (node (lf 7896026202252887867526) (lf 105565330604086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1400987) (lf 101166076878884) (lf 1400987) (lf 1400987)) (lf 16980353229) (lf 3359035)) (node (node (lf 53330676293661) (lf 864774697781821464) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 1062958374113345606) (lf 1613893) (lf 1613893)) (lf 16577781927) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 10940039198) (lf 1138823) (lf 1138823)) (node (lf 1026915284114751620) (lf 9298023790048298139676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035937878814244998) (lf 1130537662458789992) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1941613)) (node (node (lf 109961364447364) (lf 1135014320024813612) (lf 109961364447364) (lf 109961364447364)) (node (lf 11745452199) (lf 698139315229851656) (lf 11745452199) (lf 11745452199)) (node (lf 130305886822541) (lf 140747554947094) (lf 130305886822541) (lf 130305886822541)) (lf 2023543)) (node (node (lf 117110136283283) (lf 10603986974) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669491) (lf 738675560972320788) (lf 135802102669491) (lf 135802102669491)) (node (lf 712789) (lf 9002947946860493013028) (lf 712789) (lf 712789)) (lf 3244303)) (node (node (lf 828746454143238280) (lf 116561923440716) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058205) (lf 1130512369261789222) (lf 12685058205) (lf 12685058205)) (lf 1990891) (lf 3293511))) (node (node (node (lf 2483200005) (lf 14228414548) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 918821191845249054) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 1130538762775740532) (lf 44535120437257) (lf 44535120437257)) (lf 1135037413930598572)) (node (node (lf 9887797121270128132100) (lf 1135019269370642508) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1573036) (lf 1130531058946473992) (lf 1573036) (lf 1573036)) (node (lf 6510223437) (lf 127555697704992) (lf 6510223437) (lf 6510223437)) (lf 974953)) (node (node (lf 30238650343447) (lf 100067101294636) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719541) (lf 738675561106538518) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 1071984267011932264) (lf 1810643) (lf 1810643)) (lf 3473695)) (node (node (lf 85837127663781805736280076) (lf 6420169582758764707864) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953575607) (lf 108864000450630) (lf 12953575607) (lf 12953575607)) (lf 15906709733) (lf 3375457))) (node (node (node (lf 2617319431) (lf 900803493190197272) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 1135019264605519912) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 8707908114877520871436) (lf 128106595131529) (lf 128106595131529)) (lf 62129856946281)) (node (node (lf 9961448981879698046982) (lf 105563317338136) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11363716796102272647188) (lf 138001058463756) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5704933445) (lf 140751447654432) (lf 5704933445) (lf 5704933445)) (lf 25636552814)) (node (node (lf 118207768879239) (lf 11677728814) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564861) (lf 114359611818016) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 1153056760375722092) (lf 6510321741) (lf 6510321741)) (lf 3359023)) (node (node (lf 999886538786652302) (lf 6641602569237720039448) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17248559293) (lf 1044942876092203076) (lf 17248559293) (lf 17248559293)) (lf 7449927719) (lf 3309933))) (node (node (node (lf 13355901063) (lf 954870333990141982) (lf 13355901063) (lf 13355901063)) (node (lf 15906218149) (lf 954868680561950784) (lf 15906218149) (lf 15906218149)) (node (lf 59928820162573) (lf 9002749776382260445198) (lf 59928820162573) (lf 59928820162573)) (lf 7852679253)) (node (node (lf 7748434236364146507923) (lf 112160655638556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460757) (lf 1130494775464869902) (lf 134702859460757) (lf 134702859460757)) (node (lf 7986667591) (lf 1098979475154960420) (lf 7986667591) (lf 7986667591)) (lf 3350935)) (node (node (lf 13745439023113) (lf 117659958689846) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 936838887815544859) (lf 1548349) (lf 1548349)) (lf 6510321697) (lf 3350935)) (node (node (lf 303139) (lf 918817894384107544) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 1130537660177088582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7047258185) (lf 3506557)))) (node (node (node (node (lf 1204363) (lf 11544059948) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 954849988058611742) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453701) (lf 1071986464089030764) (lf 44535120453701) (lf 44535120453701)) (lf 68727060930605)) (node (node (lf 5033287691) (lf 107214598438966) (lf 5033287691) (lf 5033287691)) (node (lf 11745419407) (lf 738675560167014408) (lf 11745419407) (lf 11745419407)) (node (lf 8707854109071898132620) (lf 9076861016248450646038) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974903)) (node (node (lf 99516071190661) (lf 11677319208) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107859607) (lf 138001058529300) (lf 101717107859607) (lf 101717107859607)) (node (lf 712777) (lf 1153049058962374692) (lf 712777) (lf 712777)) (lf 3277077)) (node (node (lf 237595) (lf 138552156323916) (lf 237595) (lf 237595)) (node (lf 16980091037) (lf 1130531060959739942) (lf 16980091037) (lf 16980091037)) (lf 1990819) (lf 3490125))) (node (node (node (lf 10000343173) (lf 14362001475) (lf 10000343173) (lf 10000343173)) (node (lf 10920940888539839889416) (lf 900814488306286632) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7047094345) (lf 1107960283042938888) (lf 7047094345) (lf 7047094345)) (lf 1957999)) (node (node (lf 112711552835723) (lf 117655261069347) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282405043) (lf 1130534357481406472) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 17181376544) (lf 62128917192781) (lf 62128917192781)) (lf 2056435)) (node (node (lf 47832447049751) (lf 116559775957036) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565532897460) (lf 1044920335768289302) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827027) (lf 140753327554668) (lf 1827027) (lf 1827027)) (lf 3195173)) (node (node (lf 990878240020267148) (lf 7822122132363240767512) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 127555698122856) (lf 12819292319) (lf 12819292319)) (lf 16443613413) (lf 3514795))) (node (node (node (lf 4764852231) (lf 83570400452632) (lf 4764852231) (lf 4764852231)) (node (lf 59926403915789) (lf 9297969755648862617644) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560226109437932765320) (lf 738668406630514702) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1657386792662171752)) (node (node (lf 86871016292486) (lf 117657945423896) (lf 86871016292486) (lf 86871016292486)) (node (lf 101716973740181) (lf 1044920335097200652) (lf 101716973740181) (lf 101716973740181)) (node (lf 7852433429) (lf 1108016358136594464) (lf 7852433429) (lf 7852433429)) (lf 210014640652350)) (node (node (lf 118209782145171) (lf 105565196386356) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056381) (lf 130852286480416) (lf 2056381) (lf 2056381)) (lf 8389369941) (lf 3522863)) (node (node (lf 18144022470681) (lf 7895981166252251250712) (lf 18144022470681) (lf 18144022470681)) (node (lf 565315) (lf 1130534361507938372) (lf 565315) (lf 565315)) (lf 16040927463) (lf 3457393))) (node (node (node (lf 9740061028098481635332) (lf 107212987826206) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130303739076749) (lf 9298077857433082495048) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 1153035863346249742) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68727329169461)) (node (node (lf 29139004465157) (lf 10469900316) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759956) (lf 891797947900542990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164807) (lf 7674728330355460833316) (lf 135804116164807) (lf 135804116164807)) (lf 3547567)) (node (node (lf 1677910025) (lf 112163071557696) (lf 1677910025) (lf 1677910025)) (node (lf 8389140541) (lf 1062939682415673380) (lf 8389140541) (lf 8389140541)) (lf 827427) (lf 3522881)) (node (node (lf 1351843) (lf 963853890657894424) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 1130531063778312272) (lf 112713432342661) (lf 112713432342661)) (lf 128108541542600) (lf 3408255))))) (node (node (node (node (node (lf 155659) (lf 116561319460899) (lf 155659) (lf 155659)) (node (lf 29140078370853) (lf 6420178592157042720796) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 1130537660848177232) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638233288)) (node (node (lf 9740205152083657170948) (lf 10939662376) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 61027123585063) (lf 9298113888429124780108) (lf 61027123585063) (lf 61027123585063)) (node (lf 130305886871693) (lf 7305649324896429572116) (lf 130305886871693) (lf 130305886871693)) (lf 139104664461493)) (node (node (lf 83418980840614172431630340) (lf 98966650126366) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 30239992635415) (lf 1062934733740933134) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951430) (lf 8707755005684329529380) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3260681)) (node (node (lf 84122774184073) (lf 138551351017536) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107757) (lf 140748495478820) (lf 8389107757) (lf 8389107757)) (lf 1990885) (lf 3260741))) (node (node (node (lf 872488965) (lf 12215148598) (lf 872488965) (lf 872488965)) (node (lf 100617059360903) (lf 810734801861902366) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 1108015261108060268) (lf 57729796874311) (lf 57729796874311)) (lf 139104127639757)) (node (node (lf 7453250302387237781643) (lf 1135017065582231619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 882790748243132424) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449747471) (lf 140748494503968) (lf 7449747471) (lf 7449747471)) (lf 135805928259798)) (node (node (lf 117110136348821) (lf 14227767336) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 1130531059751780372) (lf 135801968320663) (lf 135801968320663)) (node (lf 794697) (lf 1062950678270148646) (lf 794697) (lf 794697)) (lf 3375389)) (node (node (lf 1269899) (lf 14362083414) (lf 1269899) (lf 1269899)) (node (lf 532543) (lf 1130537658029604902) (lf 532543) (lf 532543)) (lf 7047258181) (lf 3178841))) (node (node (node (lf 13221601413) (lf 1597536) (lf 13221601413) (lf 13221601413)) (node (lf 11611234443) (lf 954873077803057192) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 7305793433487435923464) (lf 128106595147973) (lf 128106595147973)) (lf 909359)) (node (node (lf 774704907278172292) (lf 85772107743256) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1482805) (lf 140747891343368) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 936857579513495584) (lf 5839167571) (lf 5839167571)) (lf 1711436585126035516)) (node (node (lf 87421443301523) (lf 98967723868206) (lf 87421443301523) (lf 87421443301523)) (node (lf 516157) (lf 1107970730551590934) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 9003056057440805912656) (lf 2056403) (lf 2056403)) (lf 3309863)) (node (node (lf 18144022421519) (lf 900803493189976088) (lf 18144022421519) (lf 18144022421519)) (node (lf 1441187619047702560) (lf 130854233006190) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 15369543845) (lf 3309923))) (node (node (node (lf 10134560903) (lf 963856087935901724) (lf 10134560903) (lf 10134560903)) (node (lf 11068532865973856010252) (lf 7896161322331974303790) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15772262603) (lf 6125057700878335901710) (lf 15772262603) (lf 15772262603)) (lf 7852679219)) (node (node (lf 1204243) (lf 10469310492) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 1130537656284774412) (lf 103916265447589) (lf 103916265447589)) (node (lf 990909030104334484) (lf 7305658340891777351716) (lf 990909030104334484) (lf 990909030104334484)) (lf 17249042624)) (node (node (lf 6715326495144419672198) (lf 12080382004) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466539) (lf 17181138976) (lf 1466539) (lf 1466539)) (lf 14832804045) (lf 3359031)) (node (node (lf 53330676293663) (lf 7527136356769936703512) (lf 53330676293663) (lf 53330676293663)) (node (lf 1630403) (lf 1130517868967493702) (lf 1630403) (lf 1630403)) (lf 16040911047) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 10940022812) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 918820090991149084) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023060679) (lf 1071984265065775208) (lf 127008023060679) (lf 127008023060679)) (lf 15906726059)) (node (node (lf 109960357789828) (lf 918841537910636588) (lf 109960357789828) (lf 109960357789828)) (node (lf 11142328842320922066958) (lf 1130480481410842632) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 121510062301325) (lf 9076861015148939018260) (lf 121510062301325) (lf 121510062301325)) (lf 1135041812513849524)) (node (node (lf 117108257235091) (lf 112160789856286) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503578646) (lf 1098963530759962638) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568553853078) (lf 8560226089090658467876) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3244301)) (node (node (lf 828746454143238280) (lf 13422559304) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559197) (lf 882796796832153638) (lf 12953559197) (lf 12953559197)) (lf 1990887) (lf 3211591))) (node (node (node (lf 1409392645) (lf 13423108168) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 7527136360068471586846) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259986953) (lf 1130537662861443182) (lf 57729259986953) (lf 57729259986953)) (lf 139104127590573)) (node (node (lf 42334217674763) (lf 963882476215304259) (lf 42334217674763) (lf 42334217674763)) (node (lf 1425580) (lf 936833943771676680) (lf 1425580) (lf 1425580)) (node (lf 1504262754050588686) (lf 140748628738080) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 135805122822326)) (node (node (lf 7822230218758660702340) (lf 16912449576) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076626847213796245654) (lf 1130537656821645332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792315561036808216) (lf 1062963873617641552) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3522845)) (node (node (lf 51129505521685) (lf 16912449632) (lf 51129505521685) (lf 51129505521685)) (node (lf 4228243487) (lf 140754334040102) (lf 4228243487) (lf 4228243487)) (lf 7315693605) (lf 3490139))) (node (node (node (lf 1105927) (lf 16913031292) (lf 1105927) (lf 1105927)) (node (lf 8633859947400709554314) (lf 954875276826345512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 1107962482066194444) (lf 128106595147913) (lf 128106595147913)) (lf 16040935598)) (node (node (lf 918828892453707908) (lf 95667712540696) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64324987297813) (lf 747682759690207244) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 1044949469739221024) (lf 16309215443) (lf 16309215443)) (lf 9445872513900345000124)) (node (node (lf 100615985504407) (lf 112161863598126) (lf 100615985504407) (lf 100615985504407)) (node (lf 516139) (lf 12349300768) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 9076870070726705397868) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391789)) (node (node (lf 105014031999119) (lf 83569326489624) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575609) (lf 891820488761327684) (lf 12953575609) (lf 12953575609)) (lf 7047274535) (lf 3342697))) (node (node (node (lf 11208351879) (lf 900827138461597726) (lf 11208351879) (lf 11208351879)) (node (lf 95119232770189) (lf 7822284278442500816950) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 7674584203072756809742) (lf 42336231399437) (lf 42336231399437)) (lf 16577880275)) (node (node (lf 10134659219) (lf 100066027552796) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 698140415144149006) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653250196) (lf 1044936279626416164) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3219847)) (node (node (lf 7896026205551489900678) (lf 109963377180726) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056363) (lf 882795697320525860) (lf 2056363) (lf 2056363)) (lf 14832738461) (lf 3391803)) (node (node (lf 53330676293657) (lf 9298023787849274884120) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681115943860034904130) (lf 1130533262130511942) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 15503777959) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 10603749406) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 900805693824106524) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 1108013062084804712) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68727060930667)) (node (node (lf 1138699) (lf 878301994975412276) (lf 1138699) (lf 1138699)) (node (lf 11745452175) (lf 1130484879457419272) (lf 11745452175) (lf 11745452175)) (node (lf 8707854109071898132676) (lf 7305649325995941199894) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974963)) (node (node (lf 86321931657349) (lf 10604118046) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015777091751) (lf 747682760227078164) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839167513) (lf 9076734923155465437220) (lf 5839167513) (lf 5839167513)) (lf 3522835)) (node (node (lf 101165338640520) (lf 117661435084876) (lf 101165338640520) (lf 101165338640520)) (node (lf 16980091061) (lf 936839992360697894) (lf 16980091061) (lf 16980091061)) (lf 1925315) (lf 3342663))) (node (node (node (lf 4630683653) (lf 14227767363) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 7896161313535881281566) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028805) (lf 140754334679156) (lf 7047028805) (lf 7047028805)) (lf 1067481769849749676)) (node (node (lf 9887797121271134789636) (lf 963886874261880867) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1466419) (lf 1062934733338279944) (lf 1466419) (lf 1466419)) (node (lf 7583965261) (lf 129754720993312) (lf 7583965261) (lf 7583965261)) (lf 958569)) (node (node (lf 47830836387863) (lf 105564659515436) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107974297) (lf 747682760361295894) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810635) (lf 140753059119208) (lf 1810635) (lf 1810635)) (lf 3490079)) (node (node (lf 103914386137229) (lf 6641530511643681980440) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575599) (lf 138001998348358) (lf 12953575599) (lf 12953575599)) (lf 16443580645) (lf 3408225))) (node (node (node (lf 4764803079) (lf 918817891968114712) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964941) (lf 116555749425192) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035209) (lf 9076861010750892507148) (lf 128107132035209) (lf 128107132035209)) (lf 62129856946257)) (node (node (lf 96217938911371) (lf 109961363914776) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025196665124454420) (lf 1130511268005314572) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6241820741) (lf 1108013059601661984) (lf 6241820741) (lf 6241820741)) (lf 210014640652350)) (node (node (lf 118209782161559) (lf 11677859886) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548467) (lf 127553751547936) (lf 1548467) (lf 1548467)) (lf 8389402717) (lf 3408175)) (node (node (lf 999903581552459926) (lf 6715389545532692463640) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17248559289) (lf 1130531062973005892) (lf 17248559289) (lf 17248559289)) (lf 7986798663) (lf 3285391))) (node (node (node (lf 13356032135) (lf 963857187447529502) (lf 13356032135) (lf 13356032135)) (node (lf 12684992653) (lf 963875879816708160) (lf 12684992653) (lf 12684992653)) (node (lf 51132458639373) (lf 9076536752677232869390) (lf 51132458639373) (lf 51132458639373)) (lf 8389566549)) (node (node (lf 1220629) (lf 116558702215196) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 101165472792590) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839052823) (lf 1107986674409717796) (lf 5839052823) (lf 5839052823)) (lf 3449251)) (node (node (lf 1677910037) (lf 12214599734) (lf 1677910037) (lf 1677910037)) (node (lf 4362575925) (lf 936838892849070116) (lf 4362575925) (lf 4362575925)) (lf 6510223393) (lf 3375425)) (node (node (lf 319523) (lf 7896161310237346398232) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 1107994370387132486) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7584161833) (lf 3539325)))) (node (node (node (node (lf 1335435) (lf 13087637548) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 6641602572536254922782) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899528773) (lf 1130534364192292972) (lf 4899528773) (lf 4899528773)) (lf 62129722466349)) (node (node (lf 9597722763) (lf 1135012667535679552) (lf 9597722763) (lf 9597722763)) (node (lf 16040452263) (lf 747682759421771784) (lf 16040452263) (lf 16040452263)) (node (lf 8707854107422429315212) (lf 101166075904032) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986896951)) (node (node (lf 117108257235077) (lf 12214255656) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669479) (lf 1130511268542185492) (lf 135802102669479) (lf 135802102669479)) (node (lf 712729) (lf 9076861023945032040484) (lf 712729) (lf 712729)) (lf 3293461)) (node (node (lf 253979) (lf 117661971955796) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 1062940781927301158) (lf 1564735) (lf 1564735)) (lf 8929278100447367282850) (lf 3359055))) (node (node (node (lf 11074084997) (lf 14362894422) (lf 11074084997) (lf 11074084997)) (node (lf 1333122667058069512) (lf 900818886352863272) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 5436416009) (lf 140746615422984) (lf 5436416009) (lf 5436416009)) (lf 7584211047)) (node (node (lf 95118293049477) (lf 117660831318102) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170899) (lf 1098963530357309448) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078755400) (lf 891820483057057824) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 2056427)) (node (node (lf 84022336846697872777953286) (lf 117659287601196) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864792845495992472) (lf 1130531059885998102) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827019) (lf 140753864425588) (lf 1827019) (lf 1827019)) (lf 3309861)) (node (node (lf 990895282651873428) (lf 7895909108658213191704) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819226783) (lf 138004280049768) (lf 12819226783) (lf 12819226783)) (lf 15906676933) (lf 3539297))) (node (node (node (lf 2617434119) (lf 1134990677303123992) (lf 2617434119) (lf 2617434119)) (node (lf 11068532865973856059428) (lf 7822338316140471222316) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044945627757707400) (lf 891790796242812942) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1657386792662171728)) (node (node (lf 95667109314694) (lf 10201333784) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025331) (lf 1130531059214909452) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135043605) (lf 140753461166112) (lf 64327135043605) (lf 64327135043605)) (lf 2105596)) (node (node (lf 100615985488007) (lf 109963242962996) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564851) (lf 138004682096672) (lf 1564851) (lf 1564851)) (lf 6241820701) (lf 3375413)) (node (node (lf 35736342749213) (lf 7084333434206809341976) (lf 35736342749213) (lf 35736342749213)) (node (lf 581699) (lf 1098986071620747332) (lf 581699) (lf 581699)) (lf 16577798375) (lf 3482023))) (node (node (node (lf 9740205143286557491204) (lf 1134993975838007326) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709974640019669132) (lf 9298113886230101524552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 9076861011850404134926) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104664576213)) (node (node (lf 46732801187861) (lf 138548935098396) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 936833944174329870) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 8560172045895129923620) (lf 118211661586583) (lf 118211661586583)) (lf 3383707)) (node (node (lf 18143619751945) (lf 116561118134336) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094074925) (lf 1130533259848810532) (lf 4094074925) (lf 4094074925)) (lf 843843) (lf 3547567)) (node (node (lf 1368227) (lf 9298122867041077215256) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 1062963871671484496) (lf 117111478853765) (lf 117111478853765)) (lf 15638249700) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p25947 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b0e35b8ced05e23452760c02b004e314a75fc3df081a050475ecead0f253aee2eb84fb08193ae63d98708866317ac0358416865f0cbc1af83309d6f00ec74a4eb580b2071c0a04eb3899213aa757c1f71d5d3ac6007800b02cd3abe2e7805f04453ab63eb8724860701c420a42ff86060d5c17f4ded80ee37b2755c1510ae6142a754c11b0ad613a2753c45114d716e42fe4a5b94ba29ac1c38a5a94bb0df41bb837914b9320601d808d002a032a0b7c183190105ae0b7801702d53a9661c8cb50476327a349c1fd008a0842347c0ef025518ee34985870d1d18e631d85850c713a8e3f987538fbe1d4a750c24305213a7e305864a9d3b027c063431b8cd2170c346431586360c541b94d3187760ca2697c5850c9534b66968d310caa34ba4dec52113793a6e3ba87ce841707d4018825d04153a6604f80de9d2f027c06d4e95813e032a749c6bb0dc51abe33486908d571aac2c786ae9d2318c436f4e8b82263a2a119c5ed04651dce40283530efe1dca747c30f1d1b1ffc3b5c7e50ed53a2e2b583cc9d130f942e38e2302261022743c6a90d4e0c9c28441c183420702742c3b70c95032604f80c89d07069c0d080c89d03027c06e42478402091c0114e7f9192231c0f088de9cfb1acc55f4e7b8bba192273cc29f0bd2193273bc5e70c9139d61ef8063081939ce152864e9ce30af41b94e6f83fe17a42cf4e6d8ca21c02735ce6b12d619dc4b14e6b8cf219ec4d24e6981021cf639e8e678fd21c0a732c6510f91398e0408e618f1a1f9c3804e5f91ce07844804e5d8cee2cba337c59f0d7a19bc2a74e5b8bba17fa72cc1f51bc2083a3f1c3a307891bde37b87e287e70f741f94e578fce1e3272ac1f5041519ae35e866a9c9f16f43648e4f0c69394e5b186b516ad39461ee85a708660fca4fcc18109b627e2727c6e10556193a335c66b0a9d393634486ce9c9703bc0964e4988ca155423e40cf82a215cc0ed40cd819a00340674d81877a3602723c56707f2126209ac19f075604d40e54e45833e0ebc06981cc9c871a1433f859e9c830e1c31086c69c7f15e41e48e3d8f761ef43bd41d78346075a71dc5610c361f6a368c56d0da102560fe803f0b8a0bbc10b4093812a002c0494e3980ce024a377c0090dde1bb271ac0751c6938de2bc86db1ac21ed271ac3e70a0a10662f584189c6707fc18e82308e3f16a410540e39bf217bc1f380e302c61062379c6f30e3d38c622586049c5f07fc2f1822e9c5b16dc2ff46ad8bd619a419086ac85870b0c1b94e2b8ace1272714c2bd0655389e12882b09c4b03bc0b64e2387ca07f402680229c4313242a74e1f888e1d02586c7e90e352c2e5868b0b0a9d38762e3804d0809386e3d987889c331fa439e4e178cd21ab270ac44b0e83178470546f58dea1d02053c1a7014d384e14d829506e51ea63eb87a888270f9c2094e0b87ce10526bec3e71c251cc670587308e6b1be439a47a19afa1e82709c5ef082938462f682309c1f03bc0b34e0d873206fa705c7fb0f69382609281130045381e087811f004538162ca868c837f15ac0df4e038ace139a700c5eb1bff0f9c20c4dfd9bce15e26fdc3e70bde10626f2c1a11bc937e60ff85ef046537de3c2870f8fc21c3a6f1c1a11bc51e7e3fd879e9beb1e1c6f9c7d70e391f4e3f087d29be31aec3684def8fd21e0a6f6c5ef046137ae3e987e10f0937a639487b68df31be43d0474f8fde1d3a6f3c7ed0f6d37660d08dd89bcb15bc6f1c38f038137863c487b30e7d377e2b6849e8e5b15bc3964dd98ae237626eec7830fd21f2a6edc1a3034e03726ecc39d0381375e33c83830d89375630586349ba7358436c465f8ff2197a6e8c5df0bf9373e34e8cdc9b9b160c35446078d6e32d2302c6050b06181a6e5c5830b0a19226e4c6fb0fe9371e2f286a89b8b19046dd86610ff31fe43fd87d89b8704a420184ee8fbb1be43ee4d97870a365a6e0c6d91b7f35843f54dbd8fda369a6ddc6410da9369e1c08da68efb19043be4db9878a0d24187477d8efa1b6a6dbc3791b5936d61998367055136ce06081c09b63080410183729b5f0dec6d6c6411abd36ae35d839b0c621b4a6d4c5f70cc1369e2b286790d8936966c783c69b471de4394c7ef0e5136866c783c483b303640ec47618fde1d826cfc3e907d6153a6cec831105e008a6cdc6c501ee19c42744d998c3a098a6cbc5650c3a1b1a6cac2bd048a0e4c1b94d93833a15940d94d918cf20f143618d8f8fda1de26c6c39502320f326c5c0d3121936260e081bd072a04ba6c3c2b9061d36162b286c49b0704840cc4d818346053c0eb4d7f8b6e17f23e0c5c3080d1d0e39d86518fce1d0a327c64f0b1a1942070c0e1002a038a3bec805078a1bf637e877c8ebb1bf43ae46ff8dfe1fe43e046d78c861a7436b47c18c821a7436a46eb8dd61f042c04d7d8fbe20026bdc153032d35e636d82911aef20043acc7df0eb135d632086da9ae7191436d4d71876e1b823aac7fb0ea935be07780229adb068c0ec4d6b899213a23edc65f0d8e1f6c3f6c7ef0fd935a603280dc9acf1ddc6b2c7fb0e61358e40187378f7a1cda6b0c7fb0ff1357e1d386db079235763fc87fb0eed1cb60d080c50732070237dc6fb0e59356e25d8578837f068408d81be879b06840df43cb879a0d1c1e54d59833a15641bd81ed0365355e0cf83a50395) (q (ReplayFast.packedGroup 6 0xb47788cfc9e6305147978ce90b9e1c2c38487750f661e5c3a38eaf060a385c2f58d031e130f7c7844f2f8bda0c7c70b4f2d853a3a62795ced50d4d3ca626f860f87ba0fd2111c1f70445028e30780a29e4f0c741a1423380e607fc19382329e4b3c840a2423d80a63c7c11e8d0e9dff07fc77f4f23828a37b60ff8ded063e3c8635a8d169e3f00a478ec18301053c2627b840c9e0f015478381ff19d13c1e02a805319d2326477fc31d1bd93bce050854e9de319a476ec5c31e113b6e2f68efe9d371c2c74d85fa9da7399c0414d0f81d205dc0a14707831a1c1a27ec50109f9278e2b384e8882b17841f3806b08291c4e3f38712828b343c0a2876d88361812392c01d01c91c1e01e80908d5f1fec3b68352847b1c943eb8706828b343c11e814500d6310403a8c990bc21abc2ff4145847a013c68183df19da278c033806900ca32646748c6f0bb63acc27b840d0f261f5c3928ca3038e05ec0a283051e0d1c560bd87149d8f03a40bb84db006e041a759cef31db5278e687823d13c601b46378d030952344c2ee8ef093c7278c64c8d0319d2176c0fb8ced07be013c27b840d0f2a1ecc3a38eb31a2e0c2c1128d1905023aee1eb82b29d67177c76e49e38bc63b72043c5b5010d1abe2dc85b719fa1abc68a49cd9bea0b52136c6690d5108f61368c411a1e08f43d3c3e70bc2113c20a44ef83fe37b2275c4eb0a6a13ba3c8c5330a0d08f61368c41047a05cc046803d1912060465146ed82f6328a11ecd0f04da31046768d031e3a115467e823d03160234007803d1912136c46d86ed11ba3acc26485b709ce14cc77d85068ddb13c427a8ed302d908f61368c411a060f7c64c806109ee08f40fb85db081a1e3c3f487830dda1c6c3c8808d004a00f401d8c8918a603a426d8009020602b41f8479189ee0f7c030840d0f1a1f9c3d3878f0fd21c6c0c68edb1912328c074803709b6040c0f0852e847b340c64c84f700c2343c1368c4107be33a411e81ff0bc608c40c68305063e322468b80e91d8d0b5601980e909b606ac081423d9a06326427b80611a1e09b41ef8ce903fe178c1188305063e345c2868ebb139a1e4c11e86b30fae1d2c68a87250fbe050c3b280eb01d20b5464482f113c51c5602e83df09ee071c2068ebf0f22001c3f0871501a93c765bb808f008200f401d8cfd1912314c65184db0356262c78d88f2880f0f942034f1b8ad606f278cc5451e2f14fc2834a6b88aa29aa78ac03709b603a41fa81430f023c363f3872085d30a5c1b942dd85d20b741b94f038c12189274bc281038a3a5a76ec5ff0c0a16e422d4ec1853a38ba301c5910b26008a2ebc28101bd15f676e879489fb13f42a7426d9a1e175c2d08ed10c06345c78a8ce919da01542d0857b00f6340c2be8f010b223b02051c29704da028c127457d9a2e01542d0857d0af634442d58d150bfe17746898ee50f2a1e343d987e70e8e1c047818d1700aa0c141858f0d193201fc0148c8905e206241a04f038c8e0892301cced0b4215ec2ef8f0f0c0634442d585ad1a2a33f433484471a063c0c3544f158b423baa785c0571dc93b7e33683728baf175c68746af82fa014c78545d78d5e16d42eb8ed18bc217fa2ebc6af1e1e345c2da807b1a06015c2eb8f010b22178c6748ced1d83181422d8ee50f2a1e343d987e70e8e1c047688edf067a0d0c0b9807f004a00a47608c89092a04842044ed183ee0c1411282811dbe0ab413c8ec11da11f0e3f487c30b013c3e2da8efa9c6707fc11846af9c6617843578d170bfe16dc3598d148d5f3c4c67e802d1e1e33a402a8ced0d5e1e0c3f487031da33b4403f4f0f8bc207fc78782309e271784788c44714d53c3e18f8cec9e1700b42878f059cce01fa719cd031a2233b47198ce91e0a163c2c185dd0bbe344c3048ed11e153c360b98f069e17345c2ed81f700ae0f7c772878f0f1a1fa43f387c30e02160403f8665005a00a468a8cfd19123c2627182f10d213c1676880571e1238cc67485db1e063c143544f039da20c1402b8f0319320c84784cd171dca1e343f3870100fe00b467e85b90bfd3c0e02b83df09ee10343c687930fce1f5c38087251e053c1e76f83429e0b161c2ff4e3380ae0f7c0ff85e31c6608c464c8305063e345c75d84fb0f1a1e4c3f387d70e021c940be8f0380fe000c0a14f018b6a17fa043c60b0c6d02160428001010d3bfe18f82309dfb0f7401683f49c4b0624712464d8bba193277dc5df0bfd3b3e76786329df319a4364868a8d5f0f7401683f50a1e136c3578d1505e23222733ce670f053bde016850e8d5f00b41fa850f09a634542db86ae9deb16dc7754ef3838e328a778cdcb0bfd3bbe14e8d13095231ba776c6690d4d3bae2f185fe9dd307dc2ed82229dcf178c7194e2d8bbe38b2772c3df0bae13d42064ec58472173c0be80830e161c243ba87b30f9e1d1c2fd86551d8a344a135c27704d60dca771cdef0f1d3b86178812e9dbf0f5c68c4edd8f661d1a76dc173031a322427b80e91d7d3b160fb82231d8a08841828d1705023b662f28ed51b8d3b5e13c849501953b562ca86529da70c8468b4ed1830a328a74ec277036e3a72767c5950d15143e1ee85b109b20fd2286c50d0a7a143a6bec0771af93b36264850a9d9719a42e1859e9d93136c1fa4ec79d763af40a147c187ca1f02762c30b1d5d) (ReplayFast.packedGroup 6 0x362623480a696e72dc45b9854e80133ab40044d85877636d265cc09b08262dd2213c47307e5107665c8067083a1fec213809a9973019c20e87fb19fa0104629809a883b361404d8cfd00821074213ccb9084d1076033841c9b0b019c2094d579bba342220ec413083a34142198cfa9a2f10f42188cfe9a2b34242d380370f9637bc3074d098b4e17ea2bec57d0f11341e2398e50884f31742528ca0883b109c20e8cfe9a0711b4239847519f6341c2df840499fb019c0474ced9b961ef2651c09b16ea314c2dc87bd194533a620385c318e932e62bb898e9947328c639c4a5094631ca651cc6d1933129c6844c89853e31be2f4822e98a710c42128cfa96f337cc0044b75887a109468244178bde105a3fdc5e1082d1fbe0bb8f148fd317b474347e780c23afa3f2c1a11b110b562f28f2a8303060416a47e1809a3a223efc60b1c9d1f1e1c38d988c0f181c65c414587ca05123e2c06501191ef62ee86008f770f94765471f83ea1c7a3d9c6bb1c991ec625a8e488f5f159c6e141b3833a06ca0e6c19f03991eb62b78db2841f07d4107420983ea0822106c1f5041906d60ce81b4836306740d843ef87ba0fba1f8c3dd07e10fde1ee83f68397067c0e5422583ee089210fc1f7043d10361ef840c844307dc11041d9877e07623bfc4371c2103b63bf80ec8e5f1dfc39747178f7a1c5a3cec7bd0f751dd63de879c8e171dd438547958f661e523cdc7df0f351d2e3ef874a8ec71f943b146f18fde1bc21a9c7ef06a51e663f787988edf1fec3b747678ff61d9a3d2c7e10f491ce63f087388e1b1fa438646e98fce1ba22c0c7c70b011eae3e285808a631ec4298476f8f5614c238bc7af0a611bc63d6853086a71dbc1a940ed8e2e03b2004c6f100111ba63748008939b165431a47d783423c6a3c4c0631dd10cc61f383308e4310b4785430387ce0c0a105c5af0415033e0d180ce8da31aec36840f5834a03d2127c201049d08be0ff822e845b07fc116446b87d211aa38ec1e71aad06ee0d081ba837b06840de41c38342070a10cc1fd0431085e0fe8216842707f4109421583fa0852115c1ff045510261f284088c271afc30946cf8d761b3a366c6bb0d991b2e35d86ca882f0f9c20b42c584060b12108c1fd042107560d181d483b7068c0ed41d38346074a369c6bb0da51bb61c48d84880b0f94202432780e60c9a356c0731dcd028e10080a28a0b01bc76044f380ee37e2184c3e51c390b7e2b68daa80bb01740318c66828b1234202410786ce0d84195409b828a340c16f806319d2041c04d806706120174637808d001a106614e80de8613026c083818b19d90c1e0a38022835f062c71c41458136051435a86b719da345c68a85050d5906b60778ee0813b01a40ff829d045d026e67681070136371c792409b99321bb464c8ce919da0274644809b16f1027602f82df020e026c0358107011a2734651409b828a017c16f81071cca112467e83dd083601ac1f385cf03ee2dd40c68c89194603a426d8e11006e1e243c087870f661f9c3eb87470dd21c8438e800905aa040c04b8c53035e06b404d8c6f013a0c1c18584191a2d0c1e02f81f7044a3a5c09f409d89e205040e280dc8137017c0e38eb5013a026c09f84f3060e0c243b8c53106a61dc43d749cd820e010401d8ebd19fa27346294ebd820e0514012804119fa3ace21b8ec89ccb017c16f810700d6382c0a285eb1e41384601b8ec89a33179c7054b79828a3b0c6768b791a3137b6034808c9b2b0eec6ca47718f7a1dc216fc107028a17c416f86b50d6e33b468b8d15031a3bc422c80929b8f01a411e47498eea1d225bcc3d706891e4629a879096ef11a424e42eb86220dca16fc1451a0617340838b7916ee3224676842b0d6a1adc68b8d151a32371c689818b19323acc1eb8c6f067a0bac16f82b305420ba26e3c145085617341ef83050642326427b8d0f1d7a1032689c3d706853446032878298831794353478d80ce1e323e7ce650bf51e360b6800f01191e0e046871b801a037a193c1ff064e38421fac6ef0f1d041e6208ced020e015c7838d02820f041c620814519da08e46748ded07e91c263c687e70e0201fa1fac1451882340c083823919d207fc6768709063a01cc1fa4709828a3104681842f0b9a0f7c083823919d23264384806f18de05f427b840d0f1a328c3f381c70e023afc001807e8e1305146208107047233a4676823d1e4108c60ff8231045e0c4470943f5846208ac2f48eee847b07fc76d4107988205142218c41047a33a402a823d19d20fd46768709188213c40a286b50d6e345c68a8d190a0a19a464c810719123b0c7788cfd0b4e00b47628d110b7a1b24346423d87ea3c8c676410782fa19a40a280291e3e08f407487030e160c143f487751b8e1e0c38d87cf1a26172c7648cfd020e34442d186550bf5041e2e18ef90d92134c18d82c7020d3b261ee85a71d910fd6676870909e231040a28d0307be173402b840d0f1e1e343f487e70f061c0435b8d151e3e32240a286b51a2e3bc467e85a7005a020c29283f49e63368c1e1470999da31040a285f10d6a1adc68b8d150cd23cbc67481f70b9e01547988c990642385c6e385eb1a26340c23084a918de01b47128c891e3e1c243d98747044219145254f31828a1ad468b86b71a2a3cbc674805502fa3cc478f80831912))) (q (q (ReplayFast.packedGroup 6 0xdc26d8c6f001a00fc01d8d1f18ae16cc620805f1a751bce6f98c690211017e2d984db006e0f740fb81af193a336c074805f03021c643798df30dd21cfc3c38e55015e0fda620c0650836113c3078c411a8931be032808f083631ba65cc04108aa023a643c0651a7632e464e8c871a86010404784491a8a143427b8928990f31dc647848f18ae00bc21b85a70efe31bc3c5803f0dea35546438d1e997331dc647848f18ae00bc032818b011a010401f8d431a3e169c3bf878b0dea3554643ce5518f30f5c12882b498ef019401e8c7898df01943e28c871a961414695808f089e115c6a28c6f013e175c3c08c7707e300dc26d83f10c1e11b42d98eb704e6347a643c48f190e31be6378d48990f321c6a28065192f11340474c878f8a17346438e57027e3274639c18b1a7531a60d58cda9883175c3c0448f992e123c6a48c73013e00ec032808f083632e468f85a918d2350c1f284491a8a17342fd87c91cae175c09f8d2b193a07fc14e8c41045531a665c8d1f00ca00ec047841b192e123c6a48c7318d2328469585c9013932e6032803b011e106c64b848f1a92027c13980cb042a160c1fd809d1a8631a46954c97813e00ec0328c97011a347c13986930196031c64cc119072a15bc1e6448f813e00ec0328c99011a325c68f82730d26032c0638119072a123c1e64c9780ca08dc64b4c9980ca00ec64c808e994300e42d485fb0f9637bc70c83f31caa11b41288eb69933027c032803b089a114c6a28d43190e175c64bcf2d1a55321e03287810efe323c63ccc75011931ce0328c7298d3173c6348c6f011a31e46398d0898f31f2c6f7877f18ef323c63ac18d1a7531ce32c8d4f18e30a9474c4c6f89660fb462b8c6d893611cc4924c698076315c19886591a9e35541528ebb1a75319e11b8d1f1a76317604a8c5b8d6e354262cc5cf04720882164c7030e023864328820d1caa0884111837f0592090c1d483530ed20c3a250c05504723c7a24dc49b0a6e1282628c6510bae1e2400e8d9883e700dc0f945d78bb6018c32885d704410a9e1538c6e9883008c0ac80da8663355c683413f80c23c22003c331027e31b4003809b1a2e31ca5bac2bd05f129e62f6822e8f5309342cf452f89c61022198c00700d2026c6448c99027f001c0348dfa80bb17747804007800e31746338331013615dc09f8c6d00ba31a429787a918b613dc0bd88dc8f531ea46388c731cb6161c2db8c750d66310463b47a998d21ad463b8c5118f114be2ed841b02e6062c0c68c5b18b213dc20687931d5a1ea4687852f060a0c2c26e8c7718ea385c2f28c72827f0cc4227806b18e21ad47008c76800f026c1988b75089e339c04d84a500b60cc45ba8455089e106c04d8cfb000e328465c813f14f1001e198844f19d6026c6508cb908aa33ec20d81730316063464b8c8709b600dc64c8e5b0b4216dc3078d0b000e1acc1828daa99d311c47284b758662026c5ba8ce907da116403584a71a3637fc35a85eb0bce3482674c33119d2116467f806b0d6a38046804ce98662026c2248d050d6a1adc6868d0b19d23262628c3211a2507ce26d83f0827f393c6fc4007838e1e043c287131e1a1ce409f81f3000e0f0470e80d494f331442398099194232e453c8e49007a0234727c067192e05ec46f4e4998a202642398a79194200cc02d8c99030e325c0e38e490f021e14389870f01aa02d41408e4d84a20aba724c3f31bef168472d4a7998a200cc6438a7909b602cc6fb83f09c730f5c15a4e1d85020aca189c31302d9384617884e49bf300ec0464dc38ede1c9a6dac52b0a3223726d5c6ab1a19339e2528ce69a37129c6ff85e71a353666182816c86630cc40494115822a03d2683c0331a0d33a63348c4098d716c43074b75894a026a535c38f079910761dc81d2866318145ba8a6b066200ec0b9841d013636d46cc8c5b18e231b42e684f700c210343c987a91b5633a42978c6b09b21ad463a8c771e5e31a26dacb7514d60cc401d8173083a026c6da818d1b32316c62c8c5d18e2319c63685cf00c613dc2bb840d0f1e1e4c6f787a90efe33a46354db598d236665ba8a6b1b32026a629c2bf01e929ae04d8a6b18a533b634d8cf69503177c7764a178ade06f2198ca17083a33b462d833118da13dc04d8c5318ba15dc54047fb9dc61032198c06b0ff60cc46384d0389ce151424c4ced8136340c6518ced1931345e0348c889a072dd404d8a1702e6107468b8db5007a129402c8cfb1a0a31446508cb91a0600cc6838099038e1e043c287130e1e1ce406a80b503e60ab6140825107820ab26dac09b083a285c5ba8d17094a33ec6828c511942321c0198d071bea060268bc4a5192d1e963d2878498a7314c03587fb1a2d285e20e8a1714d6026c6da8c710b72328c636809b0f7a31ca6dacc5b008205cc1988c6d00c213dc2e6840d0f261ea46748dab8aee3172674c52f0d6e134c674433186621ad463b4a1796ea36ac0c68a1694f3314465081ab190d285e04d8a6b008212946288cb9142e340c0de856f14f136ce04c86ee942f31446508cb9190e06ac50b4dab81362dd42528cea9b33263c2528cb98aee32823e0c4e30f812dd6035841294d7026c5ba8a6b194610946364ca380d61fea535cb750136328c0358a6b0bba32662528c9899472dd43fd8ca296eb026c65c806b16e9) (ReplayFast.packedGroup 6 0x7cc62b8047008a010c6a18d1f191e08d42d98d2b1a7614143568c7f193a01446ab807f0e0637bc62e41f3830e352c012800b001a002462683111a5608d468f8d3b009a01246a18c8f062234ac2dd81f31a8a17540048c4d00aa060c254807f18fe1c0c3808def0ca2143c6a882ef01be084c14082ab044a319e182833c8e83112c18141f388320024626805503e601fa20cc009030631320f9c7031bde38546a4847303e50c462828c7f0952319c6a24187804a002c0068009189a08e411d8d2b1a3e01340248d43191e061c6a284a9083231fa0c3c5a70012313421d823b1a3e34ec11c8d2b1852309c1888eff0bde31fc64e823100a205d413882e700fe084c38185c51bde3ca46a841799a9e00246268c29184e05e462b81870e82347c3b68d4b047210bc6958d3b1c9235123a0c009189a106c11d82351a9634ac2f184231a8a01dc3a044238012313421484231a923a9c6a14187801231340c38d991a96385c68f82351a5634ec3568d211939385e2dd8217042a0e4c69d82691c2e32740b98c29184e0b6c1b983cf06320d0a70bc009189a05d469d82ed191d36660048c4d1852309c11c823b1a5634ec68f8d1b00ee01bc6cc4d1b9c3a08c42c18217042a0b6c1348e1306e60c5c1154187801231340138c29184e061c6a28d1b18fe014403f87030e1a385c6a58239047634ac69d8d1f1c9301dc2f782311c3b09c417382109c2f002462680991c2e347c11a8d2b00ee319e2538c669c2f17840048c4d004e16ec10a8251016a11b47008d4308e6352422586009c03111c2024d1b8012313401383111a961414695823500aa347c03f8d3b0b761c0c10b8def05de3544789850f1a850c460388009189a08e4695829d045f17bc1174187801231346148c27095231fc0c38d4b047208ec6958d3b1a3e01bc14e822b045e0c4418b8583042e08541738d1384d20dca0c3c009189a30a461385051a5608d468f8d3b0b76085c10a827104d20b6c1b982a1079e0aca0bccd4f001231346148c271a26347c11d82351a9634ac69d85050bc631fc0bc8277030e08c20bcc009189a344c68f82351a5608ec6a5850518fe34ec3568c9d1a9e336c0bc81c71a360a6c0e98d3b1192240c103890706760ad268dc5051a3638ba6d5cd1b046136666a28d6b895231fa6abc009189a34860bc8cda9a3731fc0c3c077030d344e0048c4d1a76344c69582391a9609cc6734d139852309c13dc27b04e6085434985830b0a0b6c1188e13002a08b4127831706e509ee173827a9a1b0fcc6ee85fa9a17019404f85d69a0b171410b4d018a66142a67fc583042933ee0908d6a99d7052c07a4ce78b760852633ce151a91317626d860e84f709ec10847a789ee109420647838b6639546f0860e87e3178c2dd81819c6608bc10b8d950429017e2e38216805f071c48740098f0634ac68b8d4f00be31fc0c387831a56345c6a7806900be31fc0048c570076023c22684a71a9100263c18d2b09de0c140348181191e017c63f8099005e0fc42268417011e024c2788041007e05cc0ab8d431a3e32741ee81f500b203a4004814287e3017c63f8d4907e21e0e02f8c7f18ba352c3c18457089e1e9a3f7c27304291e0e3c181af1a751e0e62e8d4b193a1e0c0c08c8f02ee03a43f7805f18fe176c27b87e7038e336a62ecc6718b9325e0748099005e0fd263bc067031602321fac3df07ea04fa62ecd3b00be31fc0c08c8f18ee317468f4c7780b600d463b8c878e3e34ec1288c73056931de2e7873b0ca208841408c75856634ec639c3d71aa91e9e3d38d4498df083468f4c69807e08423f7c41b0fde352c21584371a8a350c0358041011d1fbe20d805f18fe016c0fb8181191e1fbc6a1841f09b6351403585e1011e180401f803b0b6e347c62b8d5109d60b3c04c8b79193a06bc17f896296f300dc1ee80e916f23b1a3f7c41b00be31fc2dc8cb90f7a01ac6a78187895235120c0c03d03023274033818701191e9e2528d488303336c0c08d490f4e352c22b8c7501251e9e3d38d4509ee04cc28681811a92017c63f81c702f610ac2e6813f0fce1e3c0018def131a114c6a185a707e611b426147a78302352401e806b192d1e0e6a286f380d61e9a247c4a51a890fc66958d17094e353a0c0c57702f631d446f405f80ca017c6a18041011e11246a284531a92060464e850d09ee336c2bb89a68303019402f8d43008231cc046405f80ca31a420d8d3b0f0634ac02f808d031a062c66d8c8f193a0fc43c786f30f0e37cc0c08c57091e352c2278d450bb604fa379cd3b00ca017c046818d191e136c01b8c6908361dfc3078d4b0b661bcc68f43f19a76019402f808d031632740c68c8f19b631a420d8def161a0fc40c08c5680bf1e0c6958c6900be0194006803f1a3e08dc6a5844f08ae35146a484a301be0a946a747839a7631a420d80650a0a027414e8d4b0bde08ac2d38d45060a0c7464e878300c20f740c68c8f09ee1fba379c065007e0234634841b07da113c22b85bb1a8a352410a821704e60b1c62b849b08e61bcc6478187193a143427b89968de700cc0b984db03e61bcc3c34c6980ca023c012803f007a00ec68f8c8f18ae16cc6348d3b035e327466d84db030237d43074c6980ca10dc6a58431083e352470a8d44988311b4260405f80ca31dc6478c871a9614146958cb91a86)) (q (ReplayFast.packedGroup 6 0x14404080e31a56173c6a585c90e021944182821f050203ac2ff47c184420a04327448f84ee350c0bc85b31852347a142c009189a09dc21c8d4284ef05e4025841904ed0a0e2d4802b0b9e014438187011c32194438f820d18b2088c15c837f05060a14357874d04c510660bc80e31a56002462682350472347c69d8e4f1a9509de20c8c57091e352c7448d491cca09da247c009189a110c13bc277091e352c380865102f2038c6958009189a31fc028800118b20a0435b8eb51a7510660bc804b091e352c20c87c118b5106620d84191a753ad66a88edd0b1e3b5220cc0e31a5600246268c7f00a2123c6a585cf04721cfc380865108320882247cc7f1d6a11442474eb58b721ef40004e9d805210e462e4e9b808a0852247c48f1a9105e60bc8d3a9ad731d46a54d558b8e013410a41798012313464780e31a5631fc02881791a96110c25087010ca2316420cc2811d76355213dc5c704f505e620c80e31a5600246268e971a3e08d40148c7f00a205e43b6808282f31db43818def0012313401481790b4216e46b54e9798ea00026b5cc5d1a85353e0248e4e990f15cc6b64c758b76396a500c66d0589123e223848e8303171c02681808fc312d450046118b8e0134204426f8ef20f1a104c2690c22093a0bcce5b000103ae697800081cf00b404140e380020a7c63a40c98b2a1614348400181c608246a581790192347c6aa800118ae0024626802704de1c0c70c87e081c703ac64e80e71a5601cc0048c4d00a2015c63f8d45053a038a073c009189a05e402a800118ae08246a580c91a3e009c6aa826f0e061c0470c86510e3e09440734c79804e0202633c29d055d1cfe01380510101032639f80c902f209de0048c4d04ee0212137c0c9001231340008c57004e05e404040eb81920024626800118ae009c0bc805304de03ac68f873f98ce1cfc6a14c678e0637bc0648009189a000462b80270412352c2d38c5d0a1e323c6a88c2980920bdc682473f8412352c2e3804d0d6e34ec6a8847785de085a13dc04d080d03ae0048c4d00a603240008c571a9e08246a585cb02f216a40c38d4901d6351413d82e98e02395c09f427b82f203240048c4d0002315c029802704df34840414187804e172c0a0c6591d360202075c2091a9616a40fa8009189a014c064800118ae009c0bc8c2502fa020c38187011bde386438f820d04b21adc0758d43088a1312075c3dd18ba0fcc307846f08ee02bc26a86e901d60b4c3b7875e8193002462682090886352a000c2091a960024626844300123134000805118fe0154695804f1e59000663382091a96032468f800102f2002462680830e06386464340e78412352c0048c4d18b20a0415883d71a7503260008179001231340648c7f00a20204064818718fd03261378c8f008a07f400080c91a8a0f9c1048d4b02f20024626809f00e2008c0738e81038a106417480830e021944786827b09e2056c0a08c9c85d30024626805300aa3274695815b1bf509be0648d4504de0ba463f427b80e2002462680df1bfe0a042f7827a85d301141f381fd00e2027c01180f11852309c74080df077e3a74174426f80123134028800102f202040c3c009189a014402282091a96353c3808651030e34ac0a2c28918b100060648d45001231340168d430056347c2e381451a9200041048d4b1a9e129c63f809f00e2037c140826f0f92194462c8eb484df00246268029191e00b46a1802b1a3e03246a285c7028a35246a784a718fe027c0388e2301e2037c74083bf0412352c32c80250b9605e46148c270bf616946a884e305ee18ec10c839b04de0dca0a2c445028903260648025008a010c68f8c8f02f2002462680570e7e3ae478e473f8412352c6aa81790e7e1f8638f8c791a7509ee62c8d2a8193353c0648d6a830f30a4613827b1a7503266a782091a96172c0048c4d013e061c6a48e971d6e00ac01680291a3e350c647848d01921f84036813f19393ade66d8e97013e002462680571a9e08246a585cb02f2061409f8083193a1c0403680df0bae3ad614e8d2a9d2f061c6a48009189a015c0bc87970e1602041048d4b00123134015802d0052347c6a18c8f0b8e123420484e318b53a262dc845102890fc602683f09d0f012c3e04145808e0512732c009087e3132728ce491a8538062dc8e009c9f16ec6d5c2ed042d31b62d983f28e8317843a043118baa009c18842098c0a31b468f8e4f08360024626820918ae009c6d581791a9e02043818def1c9239446a14e498b66109a636c76d18da17847244c6d8b7618046368e4f9a921db42258e499a8a353c2e98009189a082462b80271b5605e404087010952194463f85051a5624b4322822098db39246a1820918ae05e42598c6c9c931db42dd81791a9e39247278d491246394622384a31a89393e22886009c931db40bc8d4f0bc235142518d4908a2248a70bc4670c250cb615e832c9b570024626805500a234ac2828c7e9b3317541104c678012313413bc18519b5082669d8c731a9e30a461382b504ee082469585e30a0a36aa104c009189a1db415a82731a3e00ac12881791a9e01542ea80810012313402a802b0e061c0470c86510412088c1638c669aff17842238d7e9aaf175402a8311851202040f9ce6d0441061e2518d4e82f3353c0048c4d02f200940c38d4b0eda) (ReplayFast.packedGroup 6 0x153c1ae81c09ebb15646904f5b9bb2010c79d4f5983da07bc4634f5782b6058401146f1833a15643784f558992139a7a2c2f71e8911fe2aa847e8d0f1a04343859e9ea70ef42b9816303ad3d462c785830d213d3e1de814f03a53d362b9815103a93d2e2b9815103ad37a66f48578869703040e142678a8a14fc285426184ce0d2c1304f4991e207844854e97873a1b3a6fbcdf71d2e243276dc5711db53cee2b88f3a9e8f0de476e4f458b8a086279ec5711e793c6e1ca8f1a9e87046c2734f4182aa065a79fc6fd0a613cf608c8f3b873a0f3277cc679070e187436187f10fe61d8c3a98ef89e730f146ae86d89e6f15943d14e8f98d61a747474a7f8cf219ec53f4f358bda08b2799c5571bad3c3626880f49bef3c346fb890c9e5b0edc1574f2b840e17dc1eb8cee9bef37dc1c781bf131e14844c54d979d82365a794c3911be13c961c5833b07b13c8e1d986da9e43358478ec3af1ae50b661bf820705b138ee31e8e3a9e3704640dd4f158c361d7625e865e895f170410a429181a60a443ae84ae9e1b243446b81e5131d3c2e2b086c69c1f0c740398e0e9e130e2c1ec474d8d5e1d3412f475b8eb60a42783c5c104251d6e39b875a9df3081c12f8ef186a20b42777c34f1ae93ba640087dd1dcf12ec3304ee384263b862e285c10da51d463a882d89dbb090c1314edb873a37c2765c61d1d9539062b08e409dab0e740df47518ec61d42765c3a71d193b261e287771ac23942762c2271a610cae1d386d885ab0ca4195815705a93b0e1d98e509d831fac75fcd611d7b0ecc6ba44078b7e101a6d0c37d1b421b1275bc2b90cfa393a746c6410cbd1a86350830f1d1a1b6275ac2b91c9f0e0c7274eb38b861012647c5e904591ae634e86d9191e1ae274bc97b03ce263a732c4cd01e9394634d86d89c9f0b4c3b187f10d89198e2fb86629bef263c0f088f29b8337642b882791be136fe2648508861b08741864d6f85721a7410e830d0ed61ffc6354d6b8bee34da6a8c12105f9352e2fb86b89a93190c32f4c4d8b0e31326a2c55d1bad197e32f86da8e6b1cd42574a658c8229926a1c3b30db2358c0e64d3b88ca1e82335c66b0d2134ae32386da9a4303e40d947a18db61e842574d1f8aba19dc362447f88ca11fa66dc6770dd9328e09383cc993b36fc3624c8f8dee1ffa63fcdbf18d51dd63ba88028dbb191c36e4a658c8e2992639c6a10db131be6b08c6b875a1a7436c47a3875a1a746e08dd68ebb1d743d14c5b8b8a084a62bc46b0a9d31362ca8632984b012410847c18b76084a209c07508251d5e1da833907b11cf602a842d0bb6020c730840c8e73233c06988c88e4b16ec01f821489af113c65144238e7a021220cc043026206840dc854e84ef01b46b7425981e20b120f8c06d0e4a05c2075c5a900561c0c3808e190ca21c7c1068c5906fe090c00440e38ae6075a004c5cf00aa316426b8222800303ac07180d1000218f40048c4d184a05e4695805503e2347c0158277084601c404087030e02386432887391d32315c20c8d4b0b9e16a438f8c590446083412c825309af0ae41d484d68833000407184230e7201c474c8c5704ee002462681791a56015407581f11a3e00ac04087031bde106422584471ca2352239cc001054a038a211cd450846000407181791a56176c13b8009189a07c468f802b00aa03ac068863d184a020438187011c32194472a820d0f1208841bf82b90752090c26bc3530eae0a42263c5db0056015404087030e0237bc70c86511cae0fcc3078e55041a1e24110840d08ca131c26b837f05720ea41218770884707c468f85a91a9637dc000427781c600040048c4d083610646a2842f04ee352a20cc0711a3109de00085dd084507c60008009189a07c413b841b1a3235142178d4b0bba16ec300427784ee323c6148d5108321adc6a544198092393c69d42a79da6143a13bc2771a8a00042f382a71a8610646a5848f8b7617fa20cc009189a000407181791a56015407582e980523c7c7338eb2854f07c413b8d450002346402685c7088e085c6a586b71aa20bbc69d4277800209dc6b5428589be31aa13bc277191e30a462d427784ee000407181791a56176c0048c4d00aa03ac01480830e0219443e042779a760024626827705da060c647427782e631cc1a241f180123134071806d193a34840048c4d01c601c46a28e971a9610bc00081791a56176c0368c9d01d60ba404240eb81c600040048c4d02f234ac11a80eb1a3d05e603782a681d700040048c4d047235aa071c009189a038c695817901d608d420c80491a3d03ae0048c4d04ee350c016817901c634ac63f80510002309414280810e0637bc70c8d3b01d605cc0c48cdb193a143c0e38d51091e183c1f98c291a3e39540f88d4b0af716dc72d41f18e0a1ce41418521016207c2075cd3b050a00246268c7f00a209dc6a1802d01021c0432880e31a5603ac11183050af6352c2d38c6f18e60cfa637cd3b050a00246268c7f00a209dc6a1802d01021c0c70c8179058e0bb4637457b81c634ac0048c4d18fe014414282771a8600b404087010ca203ac11183051a761c0c70c81791a9e347c1a085b3058e0832075cd3b050a00246268c7f00a209dc6a1802d01021c0c70c817901c634ac2bd85cf1a96353c68f820d058e0d040048c4d04ee350c016828518fe)))) (q (q (ReplayFast.packedGroup 6 0x2d6c0e388e503562ca4213c18d17810d6e0c38ae081ab0d6c099807d01a201ec03c80b317b203547898fa881ab068c06a890086b73dbc03e807700d20a0e5f6842d156d04e632882208167068c7b680b308722ada059c07d00d6107c5f6407d8272302c03e8bd9086e3dba03ec139181606940d383e500fa008c6ed80b31a322fb42158d9c81672c1c0ff8b9f06da0d8c05941f19bb62c1a059cc1d05520a24410407d83e22b840d381a51c462df40188139181601040258ab7165208ec141846d1bb62c1c04c805116b605fc0d5807d01661c3c382428380822adc1b681f106b6069c0d28e2304fe2b8409c8c0b0342110c49241f18272302c0568bff0346061c5ec81f100762adc21d8f6c83e304e460580ad17fe07c45f68d19183a172c1f3818717b2169c0d281a1034e180c063874300460c0c1288b9f03fa2c1c5be805b051200e411b871283e304e460581a303e23db20c3c047030d07c60568bff085e108455b8bd90076061e2468e82827302b45ff8139156e38545f681a316b610b46fb413b85520aba09cc54d0a7604e465c849f098104e601d808e815b07c45838427030e02b45708047027211240358fac827302b45708187008e0f940f88b0702762df40cd8ab70056014409c84290e862e7c3d3808105063c4c605413983e204e23a1c1a5034e07fc03b8022830f07c45838187084d10a609d842916f9061e259853b0a9a125c5ec81f1160e04ec5be80ad15c2061c741825100762adc21a80510e8610a611a823b173e302c2148bc08e8716cc01c840d9cd239520f8c13b16fa02b457084b30a9a14ec0d381a3030e0944206807103e2036c5ec849705020a9414e80390b663a0c60e8b9f0076175455b823500aa1c4e3a18e54881b068c206857f854a0382206cbed094630720f8c0ad15c2011c1f2813b16fa06940d381a300e2036c0118603054a0a7460e8b9f1e22302c11b8659110d061e2a681a10a76069c06680c7008e125a09dc0ad15c201140d081a704e6031a09cc427160d03560e38b5a815b03545838e35015a37fc5cf40ad8e262adc02a821b030e035458380ad1f522f042dd813b00e22fb425181388277061c6a78b290b761c4c55b8027034a069c7118bd908e62d6c0d5817f00fe1c0c6f7870d050a02dc61082511ec902b60c381fd0e262adc06a8b070966153429d80a9093a06940d081a7015a388c5ec8473110a283c01180490afe2d6a056c02700aa02043808e570ca21c0c0fb854d0a7602a424e81a1034601c40368bed16820f7c2ed8789081a04f409d8a1b140602b437741878e262adc01380d503362df40f88c0b088208ec2d48e6d173e01540c380eb010139b606a8b071bff0a747c441f181aa2c1c0f88505173d07c65be8dff17b238d43898ab7046a07c271ac7130f4f10fc55b41f18e262adc02a802701aa2c1c0d180810e02194472b8f6d0346111c5f685db0f121e9c2068221060a2d04278828103e137fe3898ab7004e035458384351c921e2c282870b173e015448dc23501011c4e06a8fa3160d07ce0d281a71f010356259854d0a7602a424e81a5034e026406a8ab703e62e7c25384a5183a2fb41f385e700d61c4c7058bd9089e00cc2398c0b1a0e1e1438780b504a2246c41980229237068401f8fab12351c4e0358041131211242c5840483e7035455b8d1703e515fe0d58b2888531ab42f185430a9201dc6ff40d581aa07cc14f8f9b084f12945f640d5973e15fc06a41f3894e307206ac1f30e7e39b406a41f38852110421a8bed18163c4c5ec40d5813201445cf84a7183a07cc5a080270e7e1c0c3808def01aa12945f687131d5e109c605471385020c141858ed90001176623b82170b430bb427444278bce3c442ff8bd90b42109a0f9cb9f0e2607cc0d180d316b615dc48a41f380a2129c60e84a517da01d471a85e71c16000420d85d903e61cfa389cb9f0aff3ea411a8b7d0b76129c09cce5b183903560fb87130ca2088410f80d50afe04e43744fad8c06382a7d5c23716f93ea65cf823918151e963d283f29f4f168c11c85fa9f13069c0d1806f01c93e0e0d081a31f1206840d18f829f4b24540ee88fa9f4701946ed4fa18aca0e243634f9f9ace0f1a7cecf7100d62f3a7cdc077045d3e6622085a90476061a7cac4a71f293e5e2b28f609f2b12945f84f938a8615247c8c0770bde3bfc6ffcdff1f1f08f42854f8d970208ec6074f8b8a9a150c29d854915fe2c2c2518afc9f133e2447281e711f53e260f681df12293e1e2158aaa8e7b05f427b873c9f0b06840d188131032077c4164f839e92260a5e7cbcf086e3e0a5e7cbcf08562f527c1c41f17d13dc62df804108a63dc2326c60b0c9926260d281a707ca01040114925931223cc05889389237239c49280b112353e060fe803f00453dfe6e8850a9c0b381431a4f7d9ab63afc3da47438e8608827a2c0491e89398e02b8e630e4120e641f851310713dee6fb8b4a9ef3015c2064f7785ee04c2708c1a5034214ec2a4812d1c2204aa7bac5bf1ee13dce18f86a89ee3122c2024603834a069c30144238d3a088a105c42304153dbe0d18f6d9bee2d6a7b5c6b317053da60d58b56954f2a9c026804115392a9e553803f16dd3d9e1d283c68f6715a41cb87b2830317bc03b81809ecb0bbc1094f63816206d27b0cda50d8d3d7e2b580a5013e) (q (ReplayFast.packedGroup 6 0x2746ed809d009e001c2da86050116180c2ff4007813a013c0c5818d02e6061c003841b0116059c7b880ad0a9a150c29d854901da2cd45788b7b16e62c545b580e9038e13dc2e787e681db152429d84e70a86142411780ed17362cdc5c98b170b9a03a40e384f70fcd03b60d1813901da08dc0988b3d09b6071c27b8a3682cf06940d384591c4607c2003c04f030e062c2a185490a1202740d281a70346059c6fb8bcf1ee2388c0038139084a061204ec04f0316068c044806500d201ac04e818702d637da0c3c18702f62d2a0b5c04f03160224032806900d60274005818d0a7615247ce8bcf03e2101c04a84e882cf068c5a68b9b172610ac6fb409d8a861524284836d06c60da42da805d1ba20aa4199809d02ce2bcc5c984a91741059e0b38afd17ee2fc4144830b09f2298a0b3c5430a9a14ec2a481a302ce30c45ae8b0b061613ec0e38a2a82cf12a458884f70616191c531409d95de094c59d404f809e06940d1817b013a2cd4033816706422e140b586b516f5027604e804f00ca01a4035806715de2cdc59d8237167a0174129c4a91685027602785430a9205ac04e828305760c84283804f04a605ac04e828305760c741908df902f60d6c049823715ba15340d0853b034611342248499030a04c42398577143228d40ee89f286b72e6c35a8ba88577150c2a48b3d046e3e3c59b4283834a150c2a481a302ce2cf411b8b37047a13bc288409d834a068c0b48b3d046e2cdc68b8b431bf62cec04e822b053a0a0a04ecd1716862cec15d809d05050aee59d8b43034e068c11480db050712a4577416b834a0d8c1b481a30b6a3bec0b581690bfe0a0c2f1833285070d0c1eb8b4884a705ec02781a503462ccc033816902ce0c8418e8b4b02d6061a0bdc03f015905ae30285430a92113c283404f809e00f4020825302f605aa129cb1316a214ec2a484e709b605dc46d416b8346068473f404f809e023203ec1850135013e04985430f8a013c0358069015a04cc1b683630a92068c0f8805d08aa0aa4708850900fa094c57f816b1805094e1b6836300d20aa40358253094a3e2a129c1a315fa2fc40b5c28902d507c60f88185045e129409c8b92845f2c0c11b8af283e3150c2a6853b0a92026c5b984a515e1061e5a6823716ad06165cb823717f505ae39c8905026e254a027cf710126023422b844d00d2384403e80ad0a9214ec2738543026614240768131009e04e65f4823716e104c65b7823717a903b65928237162902b613a84ae80fb152429d84e70a8604cc2848b93171e2c5c027c4f709b605dc4fb402780fa02b45ff804f156e11345f684571816173420d81a50346009c3c08e57027e1ad45a08c2700ce2f04190818b02cd009e03e804f156e009c5ec813916fa16cc01c841b034a06843078c5d09a62ca401e84270259013e0278bed00ae009c5ec813916fa00e403e841b0a8615240768b410a1205f403f807d00f6013c013845f17da2f6420d87030e0237bc72b8ef70e4230845408c2681db01f403d804f004e117c5f68bd902722df42d980390836066c07684c71cc62e7c1938c2681db04e45be8235173e1ab45e040af9cce3c7a027c02717b204e45be803900fa106c0568bff0896302c11d804f015e020c0c28b5a815f013c0b58b2902722df40568bff00fa112c605823b004e2f642d9803903ea0f7420d83710a9a06940cd81a10a8615240d187031bde386430783f3041a1c7c269855b09aa0b1c1bf81310832002c570825308de02c405786ef0576376c58388e5030e03b4298418783921dc20b5c13916fa02b45ff807d0896302c11d802717b2106c174804f809e01440f84139804e2f6403e841b015a2ffc09c800b004a00fc0248ab7165205ac5f6844b1816060c3bf878b0e16128403f8b9f00a208bc14e8b0682d704e401f8ab700ae0124594802500fa106c0c1807f027201f401f840b004e117c2dd8ab702d61c0209cc1391816061c2dd821705de2f020c3c0ad17fe01f409c8c0b08ae2adc2258bed004e2f642dd841b18423bdc3c0816b9cae1c8477d8c268273061c09c8ab7012a2f0209cc02717b2169c2f881fd00fa106c0d281a1034e00b409c8bed07ce1d0c0118fa9009e01d41748b41165205f404187031bde183c77b84d31eee308209cc02700f617c403e840b08bd03562e2847681671e041408138804f02b45ff835b015a2ffc03e844517da114c55b805708a2302c2e6841b034a150c29d8549034e02cc5be8e23009a171c06a8b29004e3ea4037807317822c1c5a0850908ee13dc64b8c2109d2137445b4027815a2ffc03e8453156e0354594818301662df42e3804d034e06947118027088a2fb402b84511816173420d81a301061c043288e571ef204fc35b84f1168230840398b9f0f120c1423b819902d503560598b7d009a02b45ff807d08a2302c0d281a10d6e30842718f76816702b45ff807d08a62adc01380b31652012c0568bff00fa114c55b802708a2302c06a81878d6e308206ac0b3165206940d084e302620bc45e040b3815a2ffc03e8453156e1144605823b0b5211145f680570b9a106c0cd8f1f0e021adc35a8e5718422f046138f79027e13c41648f2f173d01f603e8f6f01662c1c0388065050502ce7b7807d01662d040338075050502ce06a8ab701662f640568bff0342068c0c3809315c2) (ReplayFast.packedGroup 6 0x9141594543872a0f3229dc3b11a9114be1d686b883f310840fc44fb8b9e3e9a198c1a11ebd0ba621b82e8862310cc198405b80b60c42277c3b11ae5138e2648f4288ff12d423f44d783d63d7226ac39b1b81131e1c08d208943110c250414580aa0512018c0311c91130601c8782892700dc62e431381e60c4a241c0471dad11de1c2836288df0eb4639423d871208f2230c03918d9112e2e28f64886310e477b4285806e0a12217c1891c1d10a62b58ca2884f0df46c8441983421eb20ecc1a303b10b961c781be81e30b9407841f18b8607c220bc5711d2d101e1d98d651ac2101a20ac3b91e95101e19081cb0d2a04cc28543698aaa12f42bc43638ac63d8a1adc4bb1d190cce1e681c1013e3822193c12503850c861d986d886170e540df4137826e072a15dc3a71a910a0e0a783bd065109f61be8d1e847b15940da422f8c621b420fdc4830926153a0fcc02d0b4e17340fc80830e061c046f78e570c1e14547bc41f98b9a00b42d385250a3e1fec30740f181e228020f9c05518b107c6025852e83bb115420a41c98b7a3b3a0d2c1dd03ca23ea0cdc7cf044104ee2d9813a830b362c4a6413b807204ea0b3c0390b66395209dc3f31bc2395209cc4511ee903b62d383f2809f1114027407d9bfa1b1a027c48b0611009602280ec800f009c0038025009e01f409c81850276059c364818787ae1b8209dcf0f009e01f409c813b046a2e943598ba882773dac5c241399e1e04e431e807d04ea02b4005836d06c6376c09d413980ba01f402785b504fa30c413a8bc71eca1acc616404f8b6a3bac003804f15322a7c2da854306c60da42a48efb0a160ccc561830b09f229c402e86411575013e003804f027206140b5c049015904e62da81a50a8615240d18efb031204e4708800b02d23b442834139800e16d409c404f800e16d402781399df62b0c73e80071afe181402e8aab08a22aec2518aae81b70134056404f8a761524273804f000e16d42ff858f0d161b24563404f800e16d477d8e7d1585009601380070272013c2e080ad04ea01240228f65004a013410982c701b605ac55986b7157d05ae0b58b2515ba304c5ea818309b616c474e87871be63da4084416b8472110c5678b17174a2e3c77b818309b61e1c6f9810903562d3206dc027009e170413a8213058e04e47b280ad009a0124275800b008a081400385430a9205ac6ff823d0a16036c0e4818716062bb45878af90886066c77b41c9967a1ad45a34187830e13e460b8be31662169c74e819b9bea3b1a0c3c19b0342068c0c381f903f622444338877070a07243a6418783e22cc40c38ae883e307c435a8b2483e3061c35a8adc830f014404c8b7917aa1adc5ef40db8a8615242858025154e2a545468a9915222b0c1ee8ec709b603a404c805909f21c6445b86e8809f04e400380db009e2acc0f88139000e036c0278ab31bfe2a440b58a9900ee2aac7c385cd15361c54140818683e308f435a8ac2809f04e400380db02d607c4027828300ee2fa4037822f095207cc7c642838272001c06d816b03e2013c5bd802b02fa014c2a18549047a305c28582830e0201fc20d842d082e2fa2141ce570e4237ec5f4416b834a150c2a481a300e60c9c18e8eff0a0e05c2027c23b000e036c09c816b001632247c6804f1f262dc2027c4a9009e2bc20b5c0530476001c06d813902d60a0c58a818300520f94221854d0a8614ec2a4874316e61734384813e850716fc1f2804b0e860a0c203840909161182141c4e30d6e2e0a0b5c23b0886036c2a185491f22068c22f8f7a8273001c09c816b154504e60038139015a09d40248025009a319c5518af7177a01442218b1b1762060c782877e827304e45514185830a2a8a13ecba1046a2e020b3cb87046a2eb206dc16701b62aca129c6e50d9d08be581823b15e107ce2f4829f1d3d07c659e823b1669061e0038aab09522aec2f48e9e830b2e2c11a8b6c82d72ef411d8b6c82cf059c5cd823516f5059e11c823b16d504e65de82391715036e54f8237153902760ab8192809f069c0d1829d01b5001e0278007013a068c09c816b02ce37da0b5cbbd00d207fc4c484371761059e03481ff13122ec429d816707ce37ec2268743177200f4045857716363d544fc41679a2e2f1c5da816b053a059a0b5c0691a2e2f1c0d381a301b6059e2548af68273345c2da85e30a0a180457b8457089e3e545dc409d800e069c0d1809d1ad22bda04ec00702f602745de8b8b009e0db40d281a106c6069c068816700ce04e413c8ad302d60aa45e38289104623ac41081ab004600f458d416b8c9a0aac7c1413986da0d8c09c82ae82cf013c0038b39038e0da41b1832901a2001c0bd809d177a2e2c1b683630346242410e89050273017415440ed8b8209f410a409d96da08dc5c5404f969e001e2a185490346013c0c5809d000e07fc11e89890a1601f40768417179e37dc72940ed83fe08f40d281a70116180c0118e3306723e14729407d8bc63c02003c04f0316150c2a4800700fa16d42278f7f09ad01f604e800707ce07cc027818d06da0d8c29d85490346061c09c84e701da01f42268ddb1bee346421b82a9181e2e6c5928b030512136c4a8407d83e606940d381a302ce37dc0458023108615dc03e4167886210dc5fd4139813a0104098c449011d03b60988b8e800f))) (q (q (ReplayFast.packedGroup 6 0x6960d288c903d623920d2c1a503c2231a6b9c5550aa622b2343c3970d0e1b4a6b7c8cb03ca24026b4ca111ecd0afe48188e508ee243a08ac2bf022933ae15f8cea9a93155c2aa899c958f2b1c64f4d2f9aaa139c17b84e49a5724840f688e69a431ca423b4a1186f60de41be8a1093ef14ac4fb4d1980d600fc04747318e62072a4fbc5190a4227da377c2e70ddd344e2958527138d33f67ac88f103d6235265ac5190a4229ca651c1510a11325e7a481ed03ce23923f3cdb10fce0dca4c5c5210a4e262a639c521133d270e2958521138531be1be8da5153531b63f68e4098cf15e439881cc98bb24840f3890098b3390448c430d87520c324f9c9f303ca07bc48549f39192079c46a466985fa19a458789f298630de41be894482db00540b64c2d88ee368c5894c27874e3b22610c59b0b121a423a1c1e30e850d8e058861f06c52cd659a8800983b15a472186ce982f187c05882609827396c2ee8d2e974319c45d04c0f85722e92605c693184a06ea601c5c50d19138e2b584e297ff15ac0e04bfb817e045c0dd4b1b801a2c6a5fbc18b03ad2fc6006800b01b92fb601f808c97633cec0858bb11e9d1c4e10e8713061906f62b7811703790a3e6bb828e97d30554032819697c70ec46b7436d8ae60db23b3c3990ecd2f7e1bb8dac864f15ac1cc80bf064d2f662b98ecc97ab081c6534bcf9e5a0f625e2cc5b1e0e1b325e0c0a91bb12ee61bb82d2884f18742134bb58eee2c4a0dec0c103792ec67ad8866975b0ddc1e44ba986fa1b1a337c5eb0cdd2e96121837f06a52e8607b82d2826f0ecc09b8e50845f0e6c1174b9f87360dca167c2cf1b252e4e2b3849f172612725cdc5c10c6517ce2f98660972f007400b80de97270fe4262466d8cda1a325c7cda315f91d0e1d9874285a30ae41684b8b898a33525c3c67d0aba03ec7274b8586ee2bf2588cb110eed09be1bd826e898f3cc426342cd8fd61c9c1c08d93059a1bb25b8c56516e1095e12b86ae970703fc33d82d295df17842cf472b877a2bba1b1cedd0e560d8a5c0c6691ea21aa25bec64f178909be1d38dbd04dd2dee10d828c8d430eb43504b798b7a38121a7c5bb042d0a4e14a8106851f0a4c1a7828e96e32dc46d342cf859e1bb22afc3810abe03fc0d9430f85721ff43ff87610ed60b4c0bb830e80bf013402f4b738b6e1a325b8c7f50df6131a5b7c00f002e02325b5c0451a092b1e5638cb48dab190434d8d610da92d6e1d38d748ff70e5c3fd86d296af0bf402482fa96a3005400580ca969b008400980c696930ecc0e54b47872e1a242b486d296870ecc0e64b418d3a3712094c4030252380a06cc3bf01b12cce2b3849f0a8a13b2588c3a71ba50a0e7a7829d05052abe1ca8b1081b32abc06c806703a50be6599803f05f12c4608c8b111e35163e2c785fe967b092c05d8d8887870e841e14b3b89922ce61fc8e02966f16f431a4b358fba1972361cea30d852cce17c8b0f04292cc62e08634965313242b383f909c9057e2c6863482b3057c0ac8022964b159c7104b1b8016037a58bc6730dd50d2e2b7839506952c563348dcd0d152c4e1bc83c896232c3c74d82f8961f0be42e282fc8eb7090c3ad47fb85f617043fd4b07870e347a581c53f0a1104de4018737026d2bfe2e08dd495fb0e9c1e44af99ac22bde1d88d2a95e715cc0ed4af188e21182577c57302c6076a576c5eb0d512ba63218dce8eb719143ad4ae18a8e14e42734add987232a411c8cb495a71b946f84acf8ae2376413c86d2958f08dc654415382a63b12561c3a90dad19262c885970c912afe1dc83d88f9f17a43e7864a957714fc05c80a6956f0e246c94329857a0ca251ac3890aca28d2551c0a915452ace0eb806d1ad9048e1c98123017e06ea557c08d1bf200f40dd446f9ac211ba555c7d30c4929c67588067011904f61d9846f027a29c2170c2e106e52a9e39b88030db92a8e37d823c8d7315ac35c4a9f87921ddc6b08d2a953b158423a86c689e73cd4279822b00e614320d8c0f703612a6e1be86c495333a4c5b441b1815206c254ac3370139098e30a826295231a243824a8d874e0f1c63787769503019403681908213092c1b9410582aa104428640038212000c0824a719ac6072a51bc5350a8a127a51ac6c71b9208f23e7c6bf04920dca183c777079105360a683068ecf03143e747558ece1d5410e828a945733f40c94a1b89923aa2507c5650712283c0d9486781b2219a1a5c1230695286610282f8941f3724376472b8ea61caa145c30d06a20a2a501c3f91ea927e66b6809f0e7127ce34582fc931337ac31249098222048c01147098ace1c2245bc7790795224617f8d5509d5221e26f8d1486db3d5c0eb436786ce0d641b687a690ef0d9c1ac82fa90cf035c01147fb85f60bf43f7c04904291f9e15f80228b7f159c1fc85bf09c91d6e72283af0eb51f3e2b781c28f5b048438247a984960aa23b8c3cd0ee207023d3cdb10f520dca3c1c04519cd1dc602180ca8e9b07041e680431d291d0e7cf81348e73075c6b6806d01bd1c561c982db1a2505b600e816c8e270d44146470987f2125a382c3f909d51bbe16d83728d73049c0e143338ad60cca356c2491c2d193637680f70ce213aa309c6fd0791180e12486128c0301143f74429872a10a22dfc545092d156e30d8f0a81c70efc071454984fe) (ReplayFast.packedGroup 6 0x125c3908bd70816169422f80050a721aec2a381ab09ca305453f84d90d6629b45df8c1905da0892390c5a508161af42a085470d6e1ad40d58ac1186a08e43f48ba68b4b06ac24b85390a8e13942d28bd7182a124e5df84d90b62102c00285410d76151c2fa8b2709261e1c6f987210a122cfc27b8ec70cf22a22390c03f18ed16962a3853909ca00fc00285cd0b4a1adc5f08721027e2d1463b8f088e4300143c78def09261c4659785f517951a9e35e831f8bda3dca112cbd7164e0a143c086511cae0c7c2e485ed0bca2e7460880630bb613c411286aa863f1af435386a909e20c7c2ed8b9c844b0c1432382248c4b2934523867d147d17d601f82ed031a2dbc09741ab8b8a06aa2d5c42317ad168635d86de8a8701246d5450f8c8222fa24bc4970b760f7c29c86bb0a8e2cc472d85ff1dd617242ef850f035613942d086090a8616ac2fa8be5186a2eac26c843103ee2a2c58b87808b5716b42d58be08beb18242a0840b0a8e177c28385c907be13d439088bd0f2a1a5c2c045a198461acc00045438b76125c5988e5b0bfe177c320850f800a2f7460f8c33005a16b4390878f1bde143c2498c2f18522cb224bc4970933115c30244978b76125c56085ff0bbe1acc56244978b7606ae35e86bb18522b8434540b78d7e1aec31940058eda0012017c54b0a7212640128496800b150c0178005156a10b45f5400396b206ac0bf80b7000637cc3884543800a00bc221842b155912760d28fa511bd078e4f988df1306078c48a442199fa237c4c181e911f500be002803f0a860d3c02f802f1d062faa017c0050a86017c01f834f042e17041088365093a01942a0806703b6152c29c8273093e16842108c0d160a2cfc56f8479005e2d622d0ce8317ad150e20d8093000a150c2d0876d17d5150e21585428b43001420d85390a8e3a0c749827b012a16822a1c49d06ca01942a0806703b614e43b68bbf05da0cec2a18e8d16b1127601f841b011d001620d85f51a32001206dc54b0a72036c71a849c8beb110c5778f0b17ae15041f381fd0a721afc2a583710b8e19bc60c805f0bea1acc60a45f585de2efa211c6b11766300c5f0404f8c121954312400595de2ad42fa8aef156a3b640278f0b155239f42a083e703fa14e435f854b06e2171c3378ac50bde2a8420d85c915de2ad474d87d10ca217e40028422809f07f47858aa90b8e17bc55081f71cfa179c55e854107ce14e435f854b06e219bc56285c9083601345778ab5087a2ac40278e9b15721f4c30487ab0cca2b0406a8aa49d3739f42f38abd061211b46aa825115de2ad40278ab91d363c0a785c43715de10e455a841b1a312bbe0fe85bb15dd3c2635b8bca910f2efc5d98bcb163a196c4434e0b88c6382a77ec02d19d117be35f86bd07ce17ba77bc3e70d7e152c1b885410a7207f435a8bab0cde171435b8ba695db1af45764edd98062b0276cc43d15613b5e35b8be08877169c21d8efc9da71adc5fa4e7f8d7e39fa601c6bd0d76300a768c6bd0d762fe43588bf518070bbc6014ecf8d7a1a9c35484f1060a15f62be85da95df1afc35e83e715dd3b262368ec5808a09cc74a4ebf8d7e152c1b885410a722f945e883e70cdd3ac67698efc9d5f1af435d868a9d53128c6174e9f88f20fca598c6bf0d762cc273bc6bf1ced3a6e35f86bb0caa2ae4598c2751661039e21d80e69d2f37bc2184a638d36298a749c42b176d3a3664b89151306077c47d4e83885610dc5e84e7f8bce194a73ec6bf0d7a07f41f285c70b3d1e962d584d908e20fba2d2c5a70b4a2f8225fc4710b5a1e9425f407d897a186c03e4e759cea26c4310899a9ceb187c30e899c9cdb0e3c0dd4e698b7609d41094e6385da1a4a0cdc5cf03352a9e1d88aa71c8939663218e369c7f0e9471f475b81a61d6a729c3870c3a01f2633c55718cd392601685ad0c1d0fde2d983f698bb31744954b6b85de2daa48dc02b123538d61398d548f0709cc3c14e2f89e2176a654c3b71e11176e2ed8e749873327c65482351871388e6ac81ed1e6138861c78bfe9bff151429b84e49b7b159c27243f79cb20fda6a8c3910d990db61dc836c8fb30af419b8d5086b715643ec88f1074e36f430a835b11f936f62ac87d911e2154c47b8dbd168e23b41bb88fd11e21df61d3877c8fb315646ff88fd0a56231c20a87d911c937fe2ac8dfe9c2f149c4794e158a56231a708c69b06ee2c465888afc9c1f0ddc6134e058c4e385a701c62d0d0a1b4a3ecc4bb1d7e1f643208da911cd37fe28c88f88ee7090c3b984ee9bfb0e040d94dfb80de38ba6fcc2110426002c2c18e32959f0e6c5674a9182422a426fac56b1e8507e602b81f8957f0e3c55f44d78702135a164c0350591002611c800881d708e40754c5180da31421fac06107e901f62ab807c836b0dec0da4deb870e1b120dacf31036933ae0868cea9b93372472047318e6215e22f7c5ef0b3d374e2b88f3b05ee374a6f0c37b1c7d376e2a2853709d1374e1cb86d29b9f0e9c71f4dcd8ae21b4a6e0c3a71c6d36f62ab855911fd1ae61ca86b8899b149c6de4115899a04526dec52b11ad36960f588129b470fac2cd85910d5214426cec37b0369364e1be8afc99d713446754d918a4e218a6c5c5550aa6265262ccc59120535fe2db85bb05f529ce6bf89e90a3629ca6bfc5230a2627aa6bbc3a718dd)) (q (ReplayFast.packedGroup 6 0x2ff404c8c031775026635b8c0680c70894017806306ba026405b8adb008a08547628b010952372c60240b7844a00bc10b817900c602dc5fe857f06ba026460085cd07be00142c08c2505da2eea2c0c5a70926386c23c8c070a721aec2a38b2309da137c52f88ab150e18643398580813309440bc822500c602dc5fe85a7000a300404c8c050c1219541398adb08f2141e4c484928133018c112809904e62b6a04cc063044a30041288179016e2ff42d382170816001435f803308f2124c3c28e790e1e2e6411c8ab10a0e0264580457f8b4e001435f85c506ba18046008adb08f2124c3c287d30b4a09440278c051cf22e6411c857e8b4b112c5dd457f956202545dd40b7844a00bc2dd80b70b76018c0bc8225000a1afc35e81fd180215fc60285d30c1216942cf85df0bc630245cc85ab0f062b6a2d5c1f70b5a0f7c24987811cae1bac34c85da8b4b018c1128c010afe301430481790b5a16ec002801319ce09443008adb08f2124c3c28641155515fe35f8e7a80c71afc0318e7b02f215fc2388473044a00bc1ae8ae31d8a1294584457f80c615fc73984a5160915fe112802f081600142bf845914f515fe112802f06ba1aec32d8c2b030e2f0a2bec02f06b9018e251822502f200bc2be8c110b760d7460f84710b5a00143008ae50066124c3c087850f16395c387870b00c62af402b807f1792353c596817f16bd018e2dd860115ca152c2a085390a8e1c9412880631616026604c80b480c716ec00285051746018c7728efb186515f60bc84a3044a00bc1ae8c1f08e2196c4cd42fd84e616941088d8d019905e6112802f0d7e1aec0bc8bd70b7615f40bc8bd7044a2f4c35f82fd0cae39ec5ee42fd844a2f4c17e817917ae16ec1128bd3005e1afc35e81fd0bba167c2bf8ad708ea22c22bfc1790f062f5a283c03f00ca11640474179844a2f4c10b854106ca128c2528bdd15f605e45c8823917662aa401f87c517ee15fa24bc65317b9085e10b849715ae00945ed8507163e0124112802f04e618943904497842e125c5eb8507163e01241128bd3005e02b45ed84750be1125e10b8225005e1afc35d85bb092e15f63198bda8a0f089410b802f0d7e1aec2838b9b17b5141e112821717a600bc00286bb0a0e2934522862108ea28f41398ad68a0f085c24b8bd70b9a00141128bd30816117428385830b8a15f45f285ab1d9e2e422d5c0f71b8e221a2bec217092e16aa283c497042e2f5c283842317c9141e10b822517a61afc35e81fd0a0e167c2f282fc8a0f089410b8bd3005e221423a860115ad125e10b8225005e1afc35e86bb03fa16ec24b8be50bbe167c44588850c36222224bc005042e16ec775869d0d3615f45c842fd89462f7210bc225005e0f7c00286bf0d7a1aec0fe8217006e0bf42d684970b76141c2388a55110a220c1f9859f0f0217242ee85df14a6195c30b8c330d2e1baa283c4970b760bf410b80f7044a00bc2838ae11d5d141e07b85390d76151c2768c0709be141c52c861b14ad125e17e8217006e03dc112802f000a14e435d8547092e171427685f50b9a1a7c60384df14b2293c30d8d148d3f33a46ee87868beb2ff460a847109be293a24bc2fd0b5a085c01b8225005e0f7c00286bf0d7a1aec0fe849717fa11c452a888511060fcc52986170b3e1e0432b85c90ca230443758e6f0bca2e7460c869f0f11125e17e8225005e125c23885f18cb6294a24bc5cd05fa16b410b8037044a00bc1ef80050d7e1af435d81fd0c02125c56d865508f2124c6028a55110a220c3c086170b3e1bac2f286971811125e2d685cd0bf61f2c6f78ce909262b6a17ec225005e1afc35d82fd1736300217ec1ab042e03dc57082250816001417e85f108b2136c52342fd842e03dc5708225005e102c00282fd0bea137c523845906ba125a17ec473149e137c6118ea900ba305210bc5390a8e085c61484e505f91e1e2e6865b1a1117d6611802515cd16961398c8085fb085c6148225005e102c00286bb05fa301c2fa87ab15b6169422e87868b4b30a460386bb0fa2169460047d18b7602da3d5c225004a1c846004787948e19dc5264721844a00bc20580050d76180413985bb08ba29345228621147917d617e82170092089401785f515b609cc312c2111902046406645f585fa0894017821706ba30046148c070d76169623c850794aa19dc527449380663a7a1aec6bf0d762e6a17ec21705fa11c4239849306b9125e2dd860115c5124e02485bb0c0202b4571435d88e611c41ae8ad5004a2f0a1aecc29044a102c00286bb0a860bb42e08c2306ba189217ec225005e0bf4527435d8bea117217ec225005e22140028a4508161afc35e85410a8e07f422c85bb0b3e177c283851514a1085e112802f16460bf45708217149e1aec52a8c031cb90bf62388473165600945654217844a00bc59184930d7a1aec34582251646102c00286bf0d7a0d7435d836b03fa2cbc17e8625042e004c01f859f08ba128c2ee8b2c89270d7429c86bb06d6151c2e085c5161e2cac59784ed08e2293c52a867d148108960d584931dae151c29c84e50926089424b840b000a07e42d28721148e117c01f85f50d6e1734597877f0f02395c09f8c7716891c8626c84db158217d459745a59e12124e11284970816001429c854717ae06ac2728c1509b2291c249845e844b) (ReplayFast.packedGroup 6 0x16242c8841b07ca0f9c623842b0bfa3122212c4370bfa312a1d5c3ab0e61108e2518cdc881b128c6654317862e0f9c1f283db081a32fc2158cc0881b0c5c20f831707b60f9c21b8cc887b7106c2c885890bf90d766e48476862f211c112c40d0aca15e4211835d044a10341f287b70f721ca43f683170fba2adc11e86ed1f4203dc05480990ce216c430a8781166622ec30b88bb100e0f6c33986eb0c7e17ca211c22508461edc39487ed047a11e47d04423881a15942bc435d881a15942bc822507ca1edc18b835d1159089611286c10dbd103641884b307e70f941f384590b2216242ff435d8e521fb43268ab6862f1ca43f68ab709be1bb217ec67101ee283a175c0a9146908961f28cc4842f0c5c17541ab8b06163431b418780d21c1a040c051088202020bcc057005610320a2c5a90bf5036e34487d8816f0e1c30e85570d8d02662d68492806700cc64884f9199500ce27b84f5192500be0178ccf0856331a017c43d084a3322002c0390c1d000e0178003000a39f402f8bbb05de301c35b86b31812177c5fe4003800a017c00182ef0065000e002805f1aaa094401985c70a8614e42a384e904f6114c228861108da123400186bb0d6e1b7c61b4003858e2c9c60a8ab515be1374014800280c70e247cb402f800a12cc06d8611005e00ce35d8032809f150c4f140338dbe2f32017c0050b8e013429c85470bb1001604c84b3006601ec0278aef000a118c6be4005842e013c577803300f6026400281fd005e2f5c5ce802d0b5a11c40fb83f30f022efc6018c15028a304405b85d500c505161f386bf0d7a179c6e5859e816f2c142538c1080c72f5c2d683dd096601c40318c110c121bac3328c190bd6382a031c2a51cfd00be10b8033013212cc01780050d7e196c2d18063172208e427d819b0f920a0432880b708ea2b5c3008ec50b062bec0a28496816f013c577803300f60264259802f000a118c52240638132085c32d804f0066001477e8def0f9613ec77b404f813212cc0178063009e0d745f7404f80c62f440278beb0b4e0264259803300f611741ee802f000a1afc35d84711dfa29f44508a450f0208e45db8b95180639e45fa8bf30c12172c58b404f8066018c5e8802d013200142dd817917de16b423883f30f0a1f4c0278251016e396c5f940b78cae3c0a027c06317a202640bc8bef08e200cc01680050b5a0fcc3c085bb07ba1afc35e81fd0f82339c009859f08462fd41778bb6806700cc0318aef155a1c941288bd10b760264259802f000a1afc0fe835d0c022fbc56c85ad08e2124c3c287d3009e195c112404f8d7e1af47818bf30bba22c42cf40338132018c002804f17a22ab45f5817917de196c05b8ad900662d4c2bb84be816f00fc04c84b3005e14e417e404f809e06ac05b4179813212cc2be40b7809e0264259802f06ba3032027c3e7013212cc01786bf0d7a14e42a381fd009e05e405b8bd7182211c42f3859f0b8a305427284d916b215dc54140b7816e2f740fe86bd0d7e0f9c2f3859f0b8a3b5a05bc09908e202dc04c84b3005e2d7c2bb8998816f0264238865b03fa1af435f83e70bce167c2e280b682f3013c1f386bf0d7a07f455a8abd0bce167c2e286b71581013e04c86090cae013c55a8aa90b46172c2388179151e341c3c087850fa6188c2538a93030e2a841b8c29d1f35061e55483dd03ee1bac55286731db905e604c84b3005e3b142538a92809f05e402785c51dae013c2e2809908e2195c05bc099096600bc2a3853909ca2a1426c84db0e21013e0bc803f042a09cc03181fd016e00fc10a82510a820f9c0fe85390d7e152c1b8866f0b460264238804f0faa386c68386b515d505e601f80990cae18240028bd70b5a11c40bc82150c0209442838ade82f3171460a809917ae11c42d683dd0c1212cc01780050a72151c27284d90f4a22ac3c081790dd617542e88b9d1832371c5df417989b21aec3398a868133026410b8063000a05e45e88beb07ba16b42dd81871a9e300c5908bf5050a1e042ff84238b9217742ef85e317e62fe45ca86090cca07dc375418780c62eda0bcc09915de2efc577809918361aec0c340998132018c5db806318063b4a04cc09902f2300c73b86b7185d066e11c8055033505e604c8e771791026604c84230afe05e410b8aa50b0237bc2d28bb317961dfc6148b1c8b4b026410b857f084605e455285811bde10c45d945818caa00140fe87cb09f62e342f785c51e11108e2bf8179042e19542d180050b021f2c3e48def0ca2300c21185a515522b042498285151e16ac54b45a5980637bc10b85a3000a16940a28b91174e124c1428ad1163216ae1398e628b4b085c31e8def0b56172c30485a3000a174c0fb823900aa088c18285a48ba72e4457a849300e23a6456845ab8b4600141b7836505020aa40f98b91092600b45688ec901d916966f782170b46001435a8c0315da2f9461a83dd1c9219d43e145819806085c00286b50d6e2b0461a84fb0d4e2e9a2bfc179042e19542d18063000a2f445568bb70afe37bc3e584fb172a1a9c768457f800a124c56c827316d61a4c5fa82ed050a2c820bcc06302f22edc03180951da5108e2a085471f21085e031821716622fba112ce7b17e5085e57781ab166230320d5cb310d6e06ac6114179889a346205bc4231d7d02660318be715de))))) (q (q (q (ReplayFast.packedGroup 6 0x10ce2198d0c8bfb213433c88248be70ee41c88db08bdf35743f141e9905207a440742cf8e521fb41678c9e8bd30e9c6a28d8f1759131e1c081e9098d179e0d086bb073a36c22e8c1a1076a0e3c6d845ab8d1233ea2d1c4b9097626422cfc69d12ed166e73a893b1286186c4a2459789861314228849e8b2312ec470458989761f844fa4581896a243a0e5cf9f0395152e1268e048a5b15540f383a50c42143a276c4ed0fc5145e6b68ab30665142e268815b0a15143e1be8f6089f30dec2c044f58c8e38da276caf90eed137e39487ed1b362ada045c08b0112008a26dc09f0086004a25fcd6d06aa0702002c5b309b6001213bc5e9053e085c11640a18c1a02842354013802609da1b6c01306d9124e0098686890b004c3f344818026307222ec013121105660098158829b004c0a6443580262ec2209c01310cd101600987a686cf004c1b3433380260cca1f9c0131ead0c260098e068537004c70442478026091a0b7c0131c850456009859e8047004c01140eb886a2bc2048c2791d29013e02a80eb07d100be2a2830904f6017c027802f1b06048417789e2805f171c0178f13009e30ec04883090902331c21f88d68123060c6418543196100be027827b00be171c0178543024232c42a68003012100be027853f04f60c24240854d0a8a01346aa805f0006278c1778d83005e02460c08add1a26292429689ce805f30ec017829b02de271a027c013061211a42a2827b00be01342e381fd009e0244011811519d6062c2098cb08537000c6638c3b199208e42208cb11956346c38a806f00e60a6c0ea818518bd013e0358cb1012a013a057c0af1d390fae0158053010500c60188e6718f10fa602a891a87cf08dc01581f30e3e0a0471343e598da1de21edc1c309ce13a402385c3090a101218bc20704c108965398a7514ee145c4f64013908e0c5c1f4859107ce0f9400984f507b621bc29080dd11461c9c27182251b22117407b8d58844b13d40098847097e16441f284e302420f6c26f822480432bdc6b18e4480270fa41d3884700261cdc401832b0db60fcc28c850e8027211c01083eb07d21c74276855700261b941d383e709261ddc6b080dd06561b6c27c850e87d7211c2a98559062e16441f283eb10ea37d443044ed908e16441f283eb1ae637d42d54493909e08bc249881e87e70fa41d388470b220f9c34a850d0266055c1f9871d0e6e200c2cb86da87e70c5c34e886a8043211c1f48317097e0fcc25985790f6a35946b0802107d2211c25f83f3096615e43da8d6106561efc37e8d650b220f941f584ed0e3a20e427c8df5003621a2276c3170d3621ea249c3e9074e12fc5894317908e0c5c249859107ce0fac28c850710d1124e24984ec862f13b425f83e906f60c5c28c854b09be03dc5c78d588a9716441f383eb0a0e230a196c3bd029e0cdc19644ed8b22211c2d18838897f211c25f80130ba216442d18493107112fe00988470bfa204a249c4290b2216242cd81bf0a9613b21f4c013105903766b28d610e3a12fc1954021874e0f9c19586950a1a04cc38e8d7510f9006e1bd8afc8027004c1ed883109860fca009c01b0026211c39680210bde105424940218026006c3968813108e0d6c31f81a310960c5c42786bb0ada367c2b98579107e1b543da401b9096004c423864900360fa41f280211032179c06e82ab1046184c32283af18f6130c2f9856f018a186424f8c670c62213a2f9c847109620641ad85f31ef918fe2f388468b4b0ed42d24625866a38a2307c3b11cb1181e6568cdd0512318a2f7cda5101917661a38d748b4b0cd419645978c821892009c0130b23211c295880c8027004c20a84f5908e124e28c883e88bb16242cd83e509e9004e24984b3108e117431f85d90be60edc1c8801307b216442c485ff108e17cc2ec8b4d07d20f9430386c91bbe130a009c33906760f5c2c8859b0d52004c2c48215194e339434e85ee88bb16442c485ff0b2e166c1c786530b4a18d436f87570d522f3c307856f08ba00046a686b11aa5183e1f383e5079a06341ed845f1bee183a329c2e5071e124c00980211bb215c479e80cb09223084369464d87621dca31fc63f10320ebc41145d98be6176231fc5f306b6208c72c884a8bb31764409462598d62272311c18b0a19124e1f984928a77187c29d4619908e378c2f946178952318a309c82301a62062276c3e507d6046c2764611874a2c4a307cce519b21ac4671445d88ba231444a861f116908964318225115117f60f6882c8beb37a423b4363870a0d8a2e8c5d1105917ce40981e1103117c66b38f668bdf225c44082071119179e25d884a8bcb15641bd8e3e8bb30c5c42745d38f361ee22e8c1e71031172669087b68b8b12d42bc45bb866a0f622d5c5590aaa21922d2c5890b361a34214868a8b470f9c2b981511ea6368a2c0cb8f03650d3633c837d1bae393c3fb834d0c25125e24b87768aff375c57c87ea8afb363c7b3454b873a1a322a3c39d038513b62b584ec8a0f15cc65144f589d61a3426fc3e507d613762b484e6897f04cc34a850c892f35845ad449387b620c222ec45d11621884449445d8c36187444744598772321a212c3bf1e95107e29983cc87b7004c00d841b011e0f941f3841f07b610b422184391a810fde01c83f6883f16242c8841b07ce116420f842488b3) (q (ReplayFast.packedGroup 6 0x31c64940178912123402b83fb07f200ac656807b0052012c0408543002e01cc0cb87e5025900ae02b814107f632ec014802b0a863292015c04d0e0219440f982810e06386465d823900561c7c1288ce507ae0ac20a0c029020307c405a404d80ae106c02683e91949031e077804b07f2123424487e51c95013665d804d0051018603b8060810300a40258b63010208ec65d8549194902060408c8919b902060308ccb0b9a015c20d802900962d8c65d8549194a0204649817d027e39841f5408183fe00a402580ef085e0c7411584130c2d018602b841b16c611146698c8919ba172c32c8181194a08ec01581450f9a3ae4040837118c5015e0148e87016901362e38542805f09dc0e74029805e335c65d804d005e335c02b8ccb197602ac0308c3d190a00a45b085a90476031c656805509420b243818701026638643288191041a088c1638305067e0f5c67240c7805e335c0308c3d047616a402b8ccb197602ac6428183088600a477f80771926064464489c700a63374222814119a502ae2e785cb195a337403b8c8880af32ec0178cd7190a018461e8057009b329402680d50169015e02b85cd0816060c221802916c216a411d80830e061c046728e191cae0f5c1068f79027e0b1c01982c9195a0c7419e4061805e335c642804103ba32942d4825b04aa332c2e68cbb19ca10f41eb878f0f261e5c5868e191d5a1d240308c9303163c9c1a18cad060a08dc3c44061806a07d4074806102ee13dc68783f5060a025c19e82c7041e040412880ab0352031c627443d805e335c2e68041027e31dc649442b894a318a1f8cd7d19590956020844904a909ee2538cdc84b701040178cd7083610ac665825580d6023a0eec02f0337335c65d8095016b1adc670402f816a318c2dc802f187a077422a87bd0d5901d663181dd199616e422a8254805f02d40178c630b7201d422887bd1e261ab203acc6319a612940cd402f816a318c0178c9300ea332c072c0e50b72114412ac7bd039f12a466e402f990a060c05a807b0266064403d802f194a073c6568079046a178422389c71d4e10fc66941cf98c6178c03b8ea702eb332c072c4a519a500be005802f0a1a00cc46e402f8f0602b420585e1088e3804753827b005e38aa05acc85016a01b4032807100de324c61e8ccb195a05d4014869f085a096c73085da816b2d945b18255194a387c66583f1195a0134642804f187a00a40c1842d015a1e0c673834f0002313c128827104d2096c38187010e1a395c2ed8033087a334c251847519ba02d4152809701ca073c242443d88a2181212dc05500fd095664282550a0a32b212ac25519961d040988cd284ab013c61e80350262334c7448c4f030610b411a80550106082c38080010bae003409c419b9c3e332a098c00919ae04c42238ccb0012335c2dc84a31cb63372098c00919ae013c61e8235087e248a027c065197100260278c4f013e120c000865b001230f421e8065008e08dc2e785a90bf61f246858131199500260278c4f013e120c000865b046e16a40688b610056110427d819b0f961f241408e190ca21c7c106825b04aa00242518ccb00e23a62027c0d116c21b2c61e805508823e6402746cb8d96332c2518cdd054a32ec75d8ce48d97010403281308d6b1adc670844b19751a9e35b8ce5197633841eb8095194a08dc6568d1719ba1a9c63186b1089a129c66946b187ae1a9c6318d170d5b33742548cca8d4f0a7415946a18d6e339465d8ce107ae025415a82b3194a094414e81678982059c65685150e76395c2ed469f80da01c401941b18a7e14f472381b116711a5e2b486968d330e746e646978b6e16d4365469386721aaa337c02d1d610a9e0168439054d19961d487548303000c0c043f180060fc2285c5730a1518961da862481b70e5c06d44878ada380a1b3c36106cd028624380a08c5718ac35645f380062dfa2f7c0031711179e1d487128a93000c68d436f80061bba1b3c36f06cd03161ce82df0c6203143b38c290a91174608d876689ab20a440781ed10850ef635d8b9e857704cc144c2b90d4107a666f828918c904d609a880f057620a41bd884903d236b41d3837b0cca0efc1de8821104e17bc36b41e9857620a409a880f06f613540f4866510123d2c613883a89ab212415d8829026a36bc40742bb826a203c42486bb0b32164c008801f072217cc40a884303c20d6c1d982bb1b62153426a863d0c9638dc15585210a4e12cc25e80c7106a20bc723883289ab07f435d83911b622d2c008801f0cde190c41082ab018e2074566825d000e206a15dc8490b32164c2ce83b7076a3a1441088270d522ba209ac8490576210c2f988150bce0edc41086bb0ba2209c27788030e6e135409a880889ab0e740df852110690aee2f3884910520aec33a84d51b6e207215dc8491052179c1df88211bb202a442182bb0c2a1b9476d42bb89de1ff43a78f470576207425e868d8e5a20ca343c2b91771135634384d48d170dec71145f383461aec2f9468787a21b9233ac8151086079c414465d90021f742fb865c851f190c57b821d051d19ce59a8f228cdf08041018b5d16be0dca332c1df1029194e2ab81e70afb0df42be8dd68c930ae45c3463f8aae2a6a30dc7ed1e6518662ab8c6e8a8f15c42a34613870e01f209ac1e50269183636d86570af1) (ReplayFast.packedGroup 6 0x1c7c02180d5194900e60148c3d005e001466b8009198601441748c850e7e039c627817302fa010c65d81ad192500de0148c3d005e001466b8009198601441748c850d6e33843c5870b0dea1cfc0738c4f02fa010c65d8c9319ca035477f83d7194a0f9c6564031883e075a014c02f0012330c0028cd70b4e00c4000804d19a6196c23880290bf610cc18887cb006e00e46278def190a329413983ef1e8a13646704029800a335c2e785cb005232b2026c02f002e001466b80091986113466586b71976338467283d7012a0ad465282510d62059a018c17b194a00c466e800519ae02d43058009198600bc2de8ce50d923754319825108da04ea018c009198605ec652802f000a335c2e5804d0062334c1888c4f1942129c6314031805e005c0028cd7001200c4661404d800a335c0048cc3005e005c32c8cd30063113466586a10c2d00be01780010062013c61e4031809a32b40028cd716c62d9411d8cbb00623292027c017000a1a9c66b404d800a335c11c8237187a05ec652402f802e001466b802f195a08e4026402f802e001466b802f194a08ec026c6a7187900be65d80091986001466b85a716c600bc6448cdd0caa15240228c4f013211e43c287d31e06094435a402f96c62d9400a800b00de01dc6318ccb197638740268269005d013670e8211042a0b6c2c185851c2608b412782168063170413a80ad0426003400582e705b608c4709858d049e085c11540178012330c0268017187a013c67080311bde014c0008099189e292c0028cd7047632ec5b58ca480a7013c670800519ae00246618017187a00b40188def01da11b421d84d300963392027c017187a00246618e97006101360028cd70012330c00b8c3d005a00c46f780ed08da10ec70c85a70bee013466984730cb233a46278cdd0002339413c860b0fbe18dc67085c10cf60834652404d802e30f4018800519ae0024661802d1bde3104076404b8d920722018c017187a001466b8b6316ca1d140258239047632ec6568ca51afa332c0268cdd191200c400a800b191e38741048216809b2d8c2548c63053a01bc38d854880971d143818017187a0024661800519ae169c0fc86b71996338465d8ce501560f5c01980e7015e05cc0be8c8519260bc477f833f195a0c14111403380aa014c6568eff192500c60028cd705020a7c0f98cac802f005c656800519ae32ec0c38c850062332c2e6800919861dfc3c08e57027e06bc6494031802e0fc2015c2c11e19005e00b8ca5000a066a00bc00519ae08dc4914005805630f40028c8519760634049802b187a0014642803d197606343e28c6308ae113c0ba40059976005c6568031194a1db40158c3d0012330c00287811cae181422b844f19a6332c25285db18c613c401984a300ca062c66e8c7716de1e340b482a5001a0c640e88738806300ac61e8031091e177466e802b187a1bcc20640318932334a015c009198610e400b8cad0012330c0158031190a012c63a8ca4809701542d98235015d00c60158cbb002e32b46a78ca50af600c402e8000806308d40048cc30b6601540168b6316ca338426c8431054e13043c0878b02e605f4128825d0ca21bd46498c4f041a03bc02182c7025604bc15781b703720a04151829909ca087c1b984cb060a0962015ccbb002e32b402a8009198600ac0008031009a353c2c585b7194a338411a84d908620a9c260878102fa09743288c93189e136c025404d99ba00ac00086090012330c2d68017195a175465d8055005a07dc1ee8b610062353c6528235009a338426c8431054e13043c0878b02fa194437586f50442088c333820d050e2e943b48d86809b005c6568cbb0062353c6528235005600040048cc30b5a01542c782f116e61a4426984e10cde05cc1a283d71e5100c60048cc3005600042d68c851d3a1e2c3858017195a01540048cc3005a060c03f402b9976005c65680550012330c016802b046a32946a78e69190a0bbc0c18ce11e0a0a12015ccbb002e32b402a8009198600ac6528d4f190a02bc2d88ce105de39a2015c017195a33742ea8cbb00aa0024661802d16c62d942d980af190a00ac6698031189e016c63187410146332c39e8c930312013c1288e550e76395c026404f80da0abc15a828105420f4c11083730e8e0c4c3ca8e2e806309e402182b509220abc74a83b70f52032a015c017195a01540048cc30b6602bc64285d50062313c13c802b01660aba026c5db09e23142025ccad19ba181c6cc402b8012330c230846d002e32b402a802d006203ac62780010086021c0488cdd1aae318a014cd1719b9005e65d80171dea339471c83d70dce0b7c261401799a6005c6fd8f9b0051005e00b8cd3053e09ea014c42b1995005e2828c628013002466b8017187a013c03a40098056332c00b8c3d00ae114c669842b005232940158ccb002e30f402b845319a600246568d17084500a601486b718523382015c01704aa30f200bc029002e335c0158ca51a9e32ea015c01719ae00ac7898cca8057005c66b802b046a012a015c01719ae00ac025ccad0a0a0394631402b8052005c66b842d009600ac6698e890272313c00085af04ba05e2015c4a50262318a00bc029020200ac65680611996005c66984a518c601bc040401780ae106c014848d0916313c0008017194a08ec105817302fa))) (q (q (ReplayFast.packedGroup 6 0xf8c1f086f10ffa1ccc3db8579025e04b40dc812b082a205a095c12b028204b442281130ab206dc1f183e10de21edc2bc84b3035e1cbc3fe85190a4e31ac43c84b5115e229444d8a911b0222641c081b08257050409681b9108a044c2ac81b707c60f8437887b70af212cc0ce87170fea06bc397815902ea10540bc8389025608f437686c7153a03dc05486710c2a376c7158519115d05d60a08845022615640db83e307c21bc43db8579033a1c5c3fa81af0e5e21fc2938389025608f43768a9d10da03dc338870510e1056642281130ab206dc1f183e10de21edc2bc87330ffa04ba0a0c12d037221140898559036e0f8c1f086f10f6e15e439987fd02ea10540978176825b072408988450ab20f8c1f081b7035e1cbc37887b702b21464293885b10aa13240968347036603dc59c85c510ad04b60e48113108a15641f183e1036e1bc43db851910b605642bc87330ffa1b6c0968140839314ac42241b99056211408981b707c60f843788779003506de089884503da20ac0db83b9036e06e40e48f4b1079072e33887d8839306e442283e307c2044c37887fd18d606dc0f588531ea6216a0dcc519108906de089884503c2205a0d7c113108a15640ce83e307c214c2095c113033a0f8c1f0812a835b0144594419b8d661b120a2c3b90ae6051422c4113822621120c6c57300b6076a089c113102105be1bb83c28227044c0b7418782aa061a0c5c089030f37640c0c0bb0182008a09fc5b70b6a1a62092c1bf06aa3d2a089c56b024a060408985270a56229c42f811b140622cc2aa82e5113e286c27184c907c60f842148e0d06362974755887f033e079c79f8f6682273b542958527024a060442a813f10a2044c79d41838ffa1e645e087b08283214436c8c6b0d2a214c0a08bd8827f14ac42e8ebd0c8212ec40086f9027d06060bc852b0a323b5442d417b8ba615e20bcc51911810566295815882ef148443941758a3205d2092c1250a3220f20bac52111710496092855707c60f840b781bf14360d541ba86711e961b143f5876f033e205a0b7c521106d00ee04f8191150200ec01141258a56202a089c5730992044c09281690662016c011841101a905a62b984c90ad606840ea8d6d097e016c1b28ef282cf090c02541598a4221620a6c57308b20ee46ec8f3b028b00440eb41278ae21324344812709d105060b1815710a104fe1ef83e109550446268815b0222314a09dc3bf00c2074a09cc5d308f904d602a87d682630e3c1dc8090825f3c8c096c4a7168504ae55b85651b85045602b80230806139a080c5090bd60c0a077c6790ac23682076c3ff1ea902d61fc80b50ce216fc6ff861505d6391a075c4b70f41039e1d281ca81cb19dc63740d58ae636fa063c38b1ce102d62b38a0f0dda03dc3fa8aa31a0502ce33087f91e4502be2ab87a2815b0de46e740ab804604ac09780b917fd028e024834e81330e640e040958ef61e743bb8d61074e155c306802c8023004426d408b8022022a048c0110a2d004e0088012810f00441b640858022124a041c01109010206008845c80ff00440ac40778022053203ac01108690186008841280bb0044199405b80220fca02bc01106110156008829a80a700443dd4051802205ba027c0110229008e0088022809b3b7c367404b876235e2021c61d007312ec2ab87da806f1b3c2b686368067329c66c8237195d00be1038d22803f1a6c0004019993a3b0a008c019003e20a41e783d307ae206c0088815005e36c40d08b67101e0784421402f8b26162c0ff8baf0bde08dc2ff8c1a802307fc00881a31b6215045d785ef03ae08d463b8ac8803f04d41d38849109a0df41e083c50ef21dec3f6879d003e203c26a85651ab6210a00fc84d06fa156c419872d103a18745d4855d106a10a4412884d005e109c2b0868d1039006640d8135109a0064414837d03fa0ad400f83990726203c26a8825059e22da00fc1350032007c37081fd19f1007e09a8019003e0acc2c9858b006608dc01b85ff1a6d00de09a80190566007c01982370b26162c2ff8d71177e36c2019c5930b1607fc2ce8203171a34a46b88404803f068c33a8b4e8033212409a803307aa0f4400c88251036007c15588210b32164c325864317922f1c6d8401f909221342cc858b0c6a207430e8207004e17cc6d8401987a20f544248135109a16642c580110402006400f80370c6a207430e80271786121201bc3d107aa21242cc85930022080400c801f055620843258643178e2f242424033903621242c9858b0bfe35aa017c84d0bfa3682016c5570a1d00a66aa804909d5005e2b686d280130c941918372800b03a402c86e88003001466b8009198610dc0028001001200a422f80168003001466b80ab0012330c0148c3d005a00bc0028cd700021d143a38def1d7210ec2928cbb0066020a000c00519ae00bc0148c3d0d6e338401b8c6300e20004042817302fa060c65d8c93190a00cc1788eff01de32b40f9822305020c1406f80e11c4a00340e884ff025e0cc434740018012330c0148c3d005a00bc0028cd70e063ae46f787cd087603b468484d308da33940258001013219546278c7119b900de0028cd7005e00246618029187a00b435b8ce100a20ba46428037087603b4269846d00721c0c75c8e190f9a34246728cbb0096000404c861f189e) (ReplayFast.packedGroup 6 0x397c47586430bee12ec05942278d3a179a111c0af11dd087e00680111d1a0aac0068917120a13bc40087dd0c8624042fb8ee680230034008821f055627ca10fc01105560e640df821f03ce0886290897e843f0e640df800d014108760a580228423148446d4011801a00441088212842f245c0f288e0842300341084213920a079446742118e5a05840e7820f8a5623220b0c8d903ca243a008c011022e058419d8ceb1e3602e401181550285058600882e5041a00440b082e51e76042c6ec80b9022e14844b1898b0246249c19c8be30415058600882e502c20836290895082c3003400881610e5a0b946c58521134a258c4d18dd71e421faa104c9a512c602bc4b941cf875e034c0e4416185ca0282091c02301163d02008c399001a27cc0df801103ce0286290891080230034396890b12960ebc069820c801b068c2b98f5304120e64396800d077e09146b681d701ae004402d80bf024606ec04c80490a7209fc1b98c4d04b1003610480a10ae605341dc81d702b6116420a800d039e0582006c3b915660e6406f89f9001a02ac73641cf8ae60ee40eb815b1566068c091824713f2378c736853905b9058636f8abe81430284104872d042207bc46788d90aaa073c7a988d3073215cc6b681d502d20d840ad816111b6083c0118f5b017e048c47181bb11a219f407b8eb4839f0e8c39681cf11b1084646a821101a2252c7a9896d07521cb410642119ea625b42b98d6d03aa05a41b0897f041e016c7ad8123130e19244ae420f8172029c29b809882d30c9c0b4420d929607244be40a19e960d7c10481f31e9a054409283991ea615cc050833d02223cf46c681191e3614d405c802300e2144458a8273060102867a68151041208347a68209024a15cc05086e31bb22fa474c40a1814218ec7358d3e841b044408c803b1e3502860d185711bb23b6c20b80a10c5e19aa105c52112e5082610483bf1e960aac21042099ea6082467e8f4d01a234ac10581ed11d623bc34e8c6b0cca1ffc3bb876b0fc60d24186420b9e9a03447a5839f1ea625b44a5869d18d608743ff88010ed61d6414542099ea6105422c80d1041207ac46988cb119e0a3c470420991d6239c477828f11f9080e1138d84840302fc01141ff8c5e18a402741fd877e09141cc81f3006204ec0308077157635b2018c147021600c20fcc587139907de320804283e70e645fd41f19d461f1a0efc5570af2379c72041cb84d209c41b941b98d3a298a0a1c1190325045e08b80bf1cd9044e35e82c2800b044c002412d80c22cf203fc0c10269010e1c3804280eb379420c8e8b017601fc09d404b896602d201cc56b013100be01c86bb025a068c01689a7005e050c025898103da06e447c89531e7a3cec6ec8acf077e01d40858a0104d5012e01789a7055626a449489530bee190c77484ee805f269c0a1802f130224fc1bc81ca805f00bc1eb89a9009604b449484bb0bee2d046e289750d2a3d3c0a7829d065d012e49f81df12ca0dfc01789a907ae04b44a9864316fa012a0efc02f13520f5c0968929055e17dc25d8b4112ea0af4141402f825a00e41dc8391127e0f643ab8f250d2625d44b28929178a1a7401741dd8ea20c5a01cc039130226ac1be81cb8efa26a201cc9a70dbe04b41dc8039071a00b41558953125226a44d5864307623c544cb872d11f207ac46e87571e4a25d45f18964807324fc4d589a90c3a0e1c01c89a6828736d44d340398c8200e2096c9a7025a0774489802d03c223e476a8c72825b26ac489802d025a26040f389a6825b269c09689130766050c155872d1352254c4cb86431e29050e0ee812d05ca267c49f8387028606dc4ba41439352077419c8387025a0b944cf8913016e18743f587f10fe635843b1875309de0c844a98695052624a40a18965040e19f418b825f01520d4473680f705ad050e1da81a11b1a14e4063412d83ba244c01688f903be0e244c089a9025a25d479b8c6b12ca1ff419d87ed19b61bb42ad899f0ce2265c0908d830f5a1ebc515412d93520774489802d11f2077c4c0814307aa04b449f82ab12a63c743fe87ed1b4e336c37689650396267a096c913025a23e20a1c913005a23e40ef8981076a26a40ee87571e4a0e340a1896483bb244c01688dd03ca269a0edc0d303a3191c0b340119e7600446ec41cf81a2072632384b51a7506e601681ef11ba07b447c8ed5133e3cf44b28f3b01ee079c48983b10e5a265c57b8647096a11940c187fd0f421d840688f4f09b21a1c4ba41b798fe347a025c6430486193402582b901a23d3c4ba41b1896a119472280d30c8e1cd2016c9a7036200b41ce81b882eb0e9c1bc8a9e805b26ac016893f0aae06c439689970b8a1ed46b089a90bb201f2016c55703620e1c0e48981074e05d44cb8d771b9e00b46c98671096612e430a8779131a1fb40db41758aae05d20e4c1b1071e06e6290899f037e36d20dbc5bf133e35142918965193223720d8c35b1352356c32084bb0f721f746d48928835f12ec3208dc082f31efc37e8b8482ef12ec72941759c82379c2e240298422316c014415986fa2a3202ccb4900b22d0a0a1c93f1df224a20a0cbc517a9025604a8d92825b365c4d4412b8b920da207ec5591ef90166089867900b22dc46d38a0f0fea03a407e86fb028608f46d98722822706dc08988450ab2)) (q (ReplayFast.packedGroup 6 0x14e26183d107ae11640ca864f0dbe18ac0338f9b0186014c0348a790a19014e16f850d0bda38b402940c39f3618c40b2823301860ff451b8f171bbd019e26182df0306115c0bc8ac70016019c1948d04832b0f5c36f84f3098618c40c18453089a115c5388ac704e628dc5818dde8307130c2b682df0c6230e456e82731c62165c7168f1882f3115c5f68ac682bb19a42d2410589921372020c40f0bbe143201ec041007a139a055c06700d636fa027c6a3009d00ae0ae802a80fb310c11a8d24803b0e0c1c08a1480271b9400e81050f6602ac009800d11e226144c3807d01aa05ba03ec8f1071201f44be410581560882080c5690b5502ae3728101045e0074082800d16d22d9c6ca816f0156148409c820b02b226920b2c16502ba02620b7c5a317150416055800d02020074372864f19be14842938a65020a04e60908b3a820b191c4a840ab803a0404372846d058e003412884cd046e148459483f901562cea064c0c90141040600686e5017f130c03c8cd481570bdc66283f7194d02162b68084803b004c006801d06b602ac4ae88f10a4225fc05f87b70e521e643f68dfd01ee2cec4be8465096a369c4c3839b0ad23d541f6847b0c2a2b4a05fcd5b130902ae006818302f20074009835b0272060c05f81af001a356c2e28105136204040554105801a171406a8653121d02fe0c1801d02721324009800d034615cc0d781c30d760e6c2b4854f020207fc3db87bf0e521bf46ac84d702de02fc07b8105014a13a47aa81510a0e3aac235867f089217ac12486a9062a06520ffc35b001a356c2e2899a838706bc0c181390992004c1ad801d001a070c3da87b70f7e1e7c39486fd1ab2135c0b780bf01ee04140688b3b0a0e102c0f9826f133907ce23284b50959070e0068d5b04de26c20d7c183002600340bc835b1ab623f20c1c01306b600340bec1af12d104e60068013022605e41ad800d1ab614844d141278a4223da089c52112c50406372822e81ab2ca417e8b3a803b01bc2d1801306b6003400e83a50af21efc37e8bad0bca23b200ec01d00db149c486401d820200340098e170ae601b41cd801d02a2262c264856901aa3b3405e85eb0e5609b4129401d801a131400e406d86b615e43db87bf0e5201b437e84d7099205bc05f80bd020b3d4c46940bf8e5602fa080c52712bd02f60a8857302023aaa00ecf53003901be293897a80db1ca43f6806f00da23fc4d2855f12d5026610080bd004501e625d84b5133501b67358a9a80cb12d44ce403982aa052c032401d867e32ca009c72d0072026400e8127001a004c2aa896106ee357c320899a80271cb401c8099003a056c009867f024e0c9c1d3800d00f2138c08d806d07da151c05c81690156060c19586db0d2a18f4133850d081e01440ff8602815725844878091970a0ddc3bd85f11abe1e745a184a70af101e6396803901320074093800d0112024403c877a812314ac5c288d0811314ac46c4013873206fc00940658156376200ec0390e5a362c006815b131608dc032801d014200ec04480910193148401089508113082c6358079100500ee2908994803b03242b886bb034215cc6c081511e9a00745c0803a80cb15c4340811900ca002c0aa8105082202240ca8247066e1aa205fcb8512b5026601c82210e5a25f42aa800d0a562354271811b07da151c2e284b508ca02a409c40798f3a1712037c97f130e35144ae403b8a1a00ec03880ab013100e6396803900de0c9c03c806d80da138a03cc039099901be4c5803980720e64037856b064e02fc271811b1436170c0e180b902d201e418d866d020a3c340554079864e0e642b5811b038602e40b48a1b19d60194341808b0822041403c831f032902fe037856b0e5a35241cc800d08520f3407b852b11a223541a688e280df00e411b8f4d014201bc290897f134a194c4b1406f807208dc7a680a1001a02fc20880650a6a14cc203877700dd02fe01c82371e9a003405f8695020a1e4403240bf81420c8440286fd00df01742908d9312fd01961cc811919d6044a01dc5351a0100e61cc803b037e1b8c0068065007600e40388ceb01563c6a02ec521134900ee01c80710732017411b40398e5a00ec01c898b09c60c9c036ceb31435019631d8230807703441cc803b00720194271856b02360c9c50d81c3063602e40b4850c80cb1cb4006806d0ae6141c6c0815100ca07cc26784d10a1a02e4354808b048d01b60508d430d2a14340ab8521041101962838535013100e63718399001a08dc01c806500da0172032c0d10a1a035434a8e81192a019461f817d1a86232201dc41b0dc60034278823b017202fc037823d19d605a401d42478b06177c204845e847b10a411b423b9e361ae411bc521010314ac46d406f81023334032806f187e32bc2ed8797197a1c2c17683e9194d08c67358ce280a7014c22f42018402008a116c5570aa62692115c453093d087e2908a68843b000c1704201848e362200ec01d09a2315a0bdc17b0f6105a60aa821c8227070c055c0b9040102461cc81a1048a0eec08986e5082e3b6c317869080273d4c2b9872d07320684264856b08523a2c193816901220cc41e680ab00260d94038854f0a2211ac2ca858d0d51056e3728416802315cc1df8d6d03ae056c030400d801a004474682ab0022087c0f0800d11fa) (ReplayFast.packedGroup 6 0x66e08a80810336252c0f381ed140e0c2c2908a24833700042ab819b1295039606482b080030454040800112b1036e48281e111d50006000890503c23cf44754001920a256428c852101ca299c06d800081cb3cf4080821f1efa15642a98a1281030394040827504f2252a13ac11501cb09d4072852b11a109fe46881eb11d909ee6738c3881cb039413ac08104ea09e620a826e84eb09b413789370762191c57b88010eb23d340688ea084e3003465a40e584e214ac07288c6838302240a2c56f14d605140e0427184e609c46da823704ba1332138c27104e702246da42718ab22bdc3fe87ed0a56238c1c486c50ce2336c13888da8373190c30f875c80031aac0dc800084d714ac28c89be837f14ac4de411383da3782040c081128e0204089811504de040410641158a56233a089c08112b20df42ab819b03de07b446788eb1b1a10a429989511b0206dc4a4408184d6020408a8273073a06fc089427391da07b40ba8519019224ca08ac8d1022a05d4499851f019109ae040826b03da045447682ad12663834089426b8102095c4b54081810209b41358f3d04e607b415688e884e71464290802f020205d449e426b8782084411b425b8ada18c412d42118dca1eca040c26b072a0204006802f042206fc02e837d184d0846139821104ad0206618808119323c6c13a8f4d04ef309c017427596363a52040c273010208460f780e588520842040c3a30aae0394214808084e714ac4714271899a2ca46da426b84d607b4156826d11d109be28c802e84d709ac1ad819a84d723fc135894504db1464064426b83da0e8c616868b133a1464293852101ee00bc4c98b3b1349095e2ab819a836b144c017411583de2342031c565176a018c12b81b48207159c08a40e986fe3bc41354005800a03a438c810284d71b0c12f426986ae03d20bfcc45196e05fc64542399a66311411c8d26817f1a741d680bf0ffa1b72087c2c1021e39920e8c0d103a106ae0d58f0084cf0cd415e8d7f0bfe3bac2ef862484c70c3c36c425d8d122ca212dc39715a506b62a58d85045206b46be40858c5a021201ec39d0ae23b8401e425981ee13e2076c02300ae03b212ac7610ef2024a069c3b101a5089e32182271585094e1c08b82820f09045bd810684a30af4557424f821a047401140eb88ca190407540d38c86119425b80d30f41089e40087590ffe1dac1134195896e0652124c38909bd091e1ac824b0ee108f62b18d9c8477118c2f0845a846b1bfc3f54233815208c630e80b71d460c5a10ec5690d121fea10cc38b0b75084e25e80a2841738f40a1420989862d52100c24b02c107fe131869883d324dc23b88f0839f146c01741c98a36070e044802e803f1aac00f419b86fa0e9c6c983070ef235843f6819b065506be635897080b3369c3f58d6500b10226009808882f30e1c0db40138a5616240bc852b0ae6004c1df8d6d01a23d4c23288d311c219041d687a083070de41bb893282f3083c0c181790a56003446681a511c2376430f80a9035d060e295800d119a23840b288e282f314ac0bc852b0aaa15e43da8d611d7a23820b0c3bb1ce1030e1ae89188087191402140998a4224f2009c0c30132004c0b088d90ae607ac47a81310a462652061c0c30132004c10988cf0ae6060c098852312a106be75e877508fd059676080b68187004c0618164832b090c1d784650c8a0a420c3c903030b12f429d418383d623aa0b2c165013207941074165839e232205fc3b1181d026604484b502ca026405f81df12b1059604c800d1261053629589b2818711640688164817f12d42aa80c3002600342aa814d0af214ac3db87290f6a358457b80be81db15a40764179897a23820b2c3b10391052e1d68e8e828715542e240ab8a8a02aa09fc2f30439048e19d814281c3052c0c340c7876a031a064c00d005d02ae29b83da8147079c71f408d801a24ea009c08d0026028c0f788d88147023400680130192253a009c0450025023625a80138156004c051808d0a562782046c08d019305d449d40a3811a02ac00980a30aaa14ac05689d2817f274c23b89b4815714ac4ef89e70147023404cc555076213d2049c3790fc502364f9805303de3d4c2b988cf11a623641d1869d03922bdc06887ff100a07543b586fd026636e2029c52b11a9011625a897c807b086402480450a8d0076508801d14b5003600982ab0019005625a88f4801b004c1c6800d007a105400a875701260b94279835b01c2193c04c81e9195d0056009803d082a0034070805301260b941ad808d02460f5c00a4093801a004c01e84150191023607086050b4613146308ccf0bf20612029c91d0042240201ec03d001a02fc396835b0a56014c470405f876a16ea029c8cf0b22183a01ec05302ca1b7c11b84c90ad2017c01e8dec80bf1b7c2b4801307ae0e34006808d1d4a09d45a386d300be30a47aa408d8dbe004c00685051dd611642db813f05be0d6c09140538dbe08dc2b484c9001a059400983d70126028c688803d08b2014c04680ab0a7e05e4748870882f301e404485550185028e0068add1872060c13a8cb3168e01e40518b3a812718140498adc82cb14ac465412380f2030e06180990c1e06c44cd40c3922e183c482409992ae3df448240678ace10042734041808217fa00acb3b023e043c09180150131)))) (q (q (ReplayFast.packedGroup 6 0x25fa037c1ed033a003c289802f1ea61054212896d126e257405f894a80d323b411188fe8033236c0f28910801f003c2ba80690032003c0468089005e072467e842900dd023667e8429058e00044f9808d005e08940f7806f8a26236a00cc2c700de023c21480190141023e034800f058e325c037c08100d70efc035406980d236d4163806900020444034800f0032069421489c280d301a4360806e80d309e4034406b9e9609ba034c019123200642908519005e04044884019801e01ac21481c5011e087c03481e703ca028c4ec89ef13d202241c382870cee0062051c00f00d6023c034842903ce261c4bf8937070e06dc4b6833704a101ae035808f80d2023c007842903ca0b1c03780010146238c46688db02f2234a051c3b70dbe0862047c00f038a0694034806f86760e2c36f8bce80d7003c0e28c9680d3003c03481e511c201744654069801e3cf40f081c51cbe23f402ec5f709761904059400f858e003c000403382ee2612007c013001e00cc35d839700ba01a4080819e80d3004c01980f51e7a02841ad85211efa268a033c61111e1017615e833700cd00ce019842900b900ce009835b00ba04840358519005e00cc47f852713262cec4ce80650be900ce009805d024200cc28c802f00de0cec448867100d201ac1ad8deb0fd61fd46b0879d0af2149c0098121011e23cc59d8014811f12cc1ae81af016a168a037c06f050a2cec4be406b80260174090835b0066251449b88e907120cec28c8527112200bc49c867102721b1449d87f50f3a050a02ec09900ba14840bb89a280d3004c00780690b422da2034c33b07160af4033c07305f100ce019842901ea00cc03383a51862003c0098099131608b405183c90eee35940e680d104de33ac0458b3d007614b4032406784ae2462019c3c1001e004c08e826f19d6043409084c9152a029c07285670272019c697808f02aa01ac03481930c461b8c0a98dd10065029e08683a506b6284405183c90a4e1ddc3bc8d650fda073406880a711fe23a472088f4814f1ca406684c906b63674492808b00ca092c0538537049104361d2835b1422049c04c898b030a022c01d83c90eee1de46b28729039a367406880a90251003e009800f067609bc086810104420564009826f021a040479e83a501320de40b883c682b3004c137810d020203d4050410d8026003c19b833b01ea056408c8d8d193210a40c88551026602840ca810d008a0eaa0cac0e706fa0de4141415984de004c007833b02b2065409081910266066c142806f027225f20cdca1101cd06560ac8013001e0cec1108a111ad205c6073877902661ca40c880f71ab2049a0acc26f0026003c19d80f50a4e028408e8a3114422824516835d027228ba08ec01301ea0284090826f09920f2c3bc87290fda246431f867113c60afa086c52114dd003e07a8013032e0664086811d02b232f436f86bb072e01cc0078155033638cc2c185e30fde3a920acc0130332360c0b886bb072e01cc009811901ea05620b8c013032e1b7c0b88ca902a505c60ab826e82b305641ad81950af21ed46b083210d3a148452141598a4228720a9c91f124205644974073857a054c0d3824e801f05c4007807304f5069e0d38200801f3a9456e807302e238cc0078cfe81eb0efc00981b1057a053c196833702a634c41148f4b1b023d3c29e80d7049e063c07a813b007e3bb417f41b1877e004c7a5819e82c307a44be401f8a42249a009c1b1058e00040098161003e0aac54c8d950b12082200fc013003e03220d8c1c902c3004c1c982c7000209140d886df0556032454c801f16ce05820d8c2ab04b5057607b815c830f05dc5064013830e004c28c81c9011227c413a89dd0c2627fa009c1870112004c0c3808903620af419a821d13ed06c600f81c2810b160c2c28084830f08dc0c38519005e05bc5948b3b05ea0bc45e782b4830f1b7c11b818707ae087415e819f0dbe097426285a31965067e00f802e833709ec56e4195897624b200fc4f1003d061e10886e282bb0e142ac81b28253092c6c441118112004411b80e5899204a2046c3bf02220d2c0308b3d0319017e2788db480870e2c02f40018a320002009c6e500250006000802e80271ecc4fb400181ca00040408043011a061c0f083af033e11b4009833b071600340cd8f3d05ca046478d80a9032a26c40ae8942833723f40dc88e882bb090c0ae4195801a06540f88098832b00340ca8944830f00340c38916830b049c1ae805c82bb39041c3862104c90236000808d0362010a046c04300020204046800d02ba28140c28a0a82bb240c1b18916811b010c23680131e7a03242368639096a130c2cd8cd08087039400080430516066c0f0828f11ea0cec1c58f3d05ca04644ca899d011a0e1c0db8971057a055c0ae428f9932078400681db11d10a2e14580428337066c021428b8002003401081e503b62332021c00101020a2c006804302020282021c9191206010c48b428b8102083a0f8c24303e202da132c7eb0fe61abc3a982b714320992143c1c913d50a1600688f1130e0d7449b42838a42298213ac1c913f9087e4f98c99192d083632186728337008400040db8976245a000c947022a02040cd800101b60b94106400184da0454000819b1262083410f835d0a32149c017894f0272253210fc2e511d5) (q (ReplayFast.packedGroup 6 0x234202cc0051199015e0648004809b004c468404b8002012c0f089b68097000404089c0808f02340094045866e01ca020c38b04cd00f62ae8eb680770e3c0e040338006072a016c38f028900061638000803f05cc0e440158d7a0132002c005003e007400a89030ab2011a014cf3700b1007e00a801d000a07844814005802a001400f82e511d100560168029002a07842ac80790af21ed43db8d610e5211dc75e899a805b00a400a801f005a14640f08559005e023c0ae8b3a802b007c00282e511fa00cc002801f05ca005401483b311ea190430f865e8067001400f82e511fa001400f802d00520b9400e800f00660d6c7be403385ca00cc28c802f1d7a2cec59487fd01ee19c43b082d911cd00b6014802d0a4e07842ac8f7d132100b6002801f05ca385a014c01d122e007c00e8029007a00ec016891900ca012c729402d805200ec002801f05ca00740c34029803a245c00e8005003e011401e803b001e00a41c8812b120e2404487820700c6121c28c802d167601040c48c9e808b0074002801f05ca239201ec01d00d900ee00e8005003e0b9401d8057001e397c77c803d072215a477180630c0a01ac02283d100ce0aba035c01f000a015c172801d0076397c77c803d0722003c2b48ee300c609bc1eb86050ad237c434b81ab0082062459d40678ad23b8c35d8e5f040e2db42bb8519013600bc24c8451099204140cb84e5023e055c0b480f10211008e0458d7b0045018e2fb82071e56347202bc00f003a001400f82e50065011e7be8942803f14844d1801d1222017400f4045840e33e201ec91903c223fa01dc91703c223f2019c90703c223b2002c005126e015c019800500d6011c01e811b0a3200bc27183ed008a00ec4c340458aaa151c054804502f5011e0028220807b00cc002897c807701140ef403586fe081c1684005808e00d40f3803d000a00ea023c005006624ea01dc00f126500d6002801d1205001601a81e7000a003c01d803d84160e940f38bac807715541bc821312d100d601a8005003a003c0488906806b001400e800f120e00ec48c8c590c4219e43f88763006a317201dc01d00ce015a01ac20701d10016137803300ae0074002890f03ce0e9401d8a1b0ce218644ce400584de0de40198057035205cc007803d00c600ec269811b09c6151c02380cb1d2a025c0f386e500f2130c63e8c8d013607d401a800501cd00ee019803a80c700cc00e890e80670074038809300ae242c01986e51db614844bf811b0106028c2a3802f0922125409e851d12da25ec031818b047501c6050801d1206003c499818300ae026408d80930ade068404a89450d760e742a380bb1c222a345c2802f126a1ddc6af8b3b0992038406e80631aca18f4055810300e213f40d68e451261025604980a1012a250a04cc099014302841d283790126015c052826f060e046c59d84c901ba101c6be85010a060de454683a51ac21b6c31e8d65039a03440ed8527129a36144b74083873a3b6c3138082814b028404980a5014e1dda052c00f0a420292053cd610a423af44d140a5970a258a050c09300ae007400780a50142148428c83cb005e1de43f68f331476149c08d8b3b1465029600e805701260de42908519005e1b9476d80a31b5a28e2051c11b09c612542a340a1944e05dc5144093803a01ac49b81e7120501ae0358093130a02840b28986814301ac02b8ed50441024e00e890b00d700740f3891700d6246406d8eca80d7015c00e81e700cf3b5405040658186243a031c149021d015e02b801d192e018c02288f10ab215e43db872902c1018e00e805700c6325c0338065001e24cc4b084b50145019e2ac89030b0202b2031cc9711ca23a447a81430f7e1bf40334057803a325c02b8093121615647be898480af0074052855900ae007464b85190dca00bc0b782591675015e00e8c97014e015c07e83a5001e268c035896880af156400780db00ae018c2bc40a7803a029664b80928123082c5c2408f8e4e1ca46b28d610f6e04bc2bc406b81fe1a2a032c5590121018e3db87290abe02b45114057944e36dc50f4033926e00cc4c3401d8a32023c02b806b0a3200bc09280a5001e00742b981511d9a1a540538065008a0e9c1958d61096a24ec4b088f5033a07b41668062814f015c0358519005e15cc0a88ecd0d2a1324284840b1e9a03447a58425073e1b6440086f90962191c0f9894e814b01ac28c802f014a015e0358519001e00bc7a68057014e13242b981510a1202f403880df165211a404f8b791725015e264857302a214241df80cf017a01c406b8056814f13242b981510a123b342f581a30d762c942338051165236f405e81fb15e60d5400b40a58ae6054476684c90a12068c35d856909fa029c395810f017a01c405280ec814f15cc0a88ecd0346132428485690d7613f42f586a90b2a11ac0528f4c814715644b0895d016207b46f4823c812723f44748db711e1015e02b8b3880df04cc15c814a80d701bc03580810a4225444d2807795ee186c3fe406f80de01ac0408521127a25441378dd901523cec07b84151ea625fc0498972806306f40188147025a01da018c3bf0276075c08580310a7a09a2049c24306ee095404986870ef219c43a781fe80df09bc20a852100de24f44bf8db71345023e20a802e80df049c0f6806f04f2) (ReplayFast.packedGroup 6 0x9610282ab076e009401f8059009e007430e8387004e0184026842900a6157436387f30ea6098412f80a9048204fc7364061807e007402c82ab009e012c0128d55040a012630e8fa10fe61d4c3ee8261182e02a402b849b0966198a01fc3b70716009402c82ab009617dc6aa8003007e01b4042856d002e180424f82e3093614fc2a683730966190414b80b31ada014201fc3b707160f640128059009617dc155804f1ba6013401f8ce7042a021402b80cd0162315201fc025007e01240348199008d00961c582ab076e185425783d900c20aac2e0861515fe0094257800b0006012c0038bf100e100961c5816b004a06ec15584af0b82185400181a300ee07e40378367018e0164026805d003a08d47d04077876e0e2c1ec861500c3018403ac05900e7012c00086410cba36ea038c3b703f201bc1b382a9018e38ca037c58302bd01b602b804f0c3e0162033c067082a011c2b9813100d71494029406987ae05fa033c02f001e147c0234065801e0464031c09d005d01861cb82bd0d921b9419a8b56800300042cf405f8002210202ec00112ed016e000895480b300044d6405780022662029c001134101460008914809f00044a0404d800223ea025c0011255011e00088de807b007c15a403b8002263a00fc01f0556007c396800f005e105401cc0011332255448a80d3135900c60008967135e25dc01e89a0805b00044aa8aa71229007e000802d006226bc4b38983074e007c077899880630004006802d018a003c017803903fa259c48a837700020e944cc86e5135a130c25b80eb0c82326c0e38d5e805b00044b3895513060ddc276401f800226b40188915074a109c3968940803b00044d7400f801e14540098019800210a44d040138002259a007ce0f0002260c1728515134100364c1800180f2004c00081ef03ce0f0467e88c9001e00bc0338f530ae6011c46988d1001a233c008809103b203047ad8a17026a238c07b803d11b50036009800103de01e4007802f001a0ab4466400f80f2017a002ce0f005d00060008079002606a467e81a5077207ac28c802f001a3d4c2b9800f003a234a000c00500f2006400f8001002600b413f82ab001d00b600981a5058e00ec4634001802600b400081a500771b040348f53039d00b600989b500ee012a00fc01900f233f4009401980f2001400c804d003e00b4027872d001e00ec4ea81f713c900ee0278de501520e3c20c801f007600bc289805100a601d4745813b0266015c144897880af02dc11887eb08de2712029c9fb0462272a028c38f08321cb44ed80751d16275c15d813a809f013c1558062809f007c2618591007600bc1c780d9076e068416383830a260aac605809b11b615ac7108131048e1dc43a68b510a8210741b9816d06260c8c03e82a913a238ec4e4401f8026085c6b7804f003e07943968de51206003c0548231120d013e0098d6f042e013c139872d1bca08cc02c404f85560192026c01900f200140268073003e1cb4048800f12ba013c0178f530ae6004403581d900fd013e28d8072803301e4002804f00a200b40098051003e07940008557120e24141c1851b005e2bdc3fe87ed1a8a1b1400c8671165214a46fb40518aae01442bf88ce80a30004468404f809a020403c800511aa146c0178f53015e25b2026c07913e6004a00ec1d700de09fa002c00500f23852002c013003a01341c7800511c6007c0f28de5083202ec48c8087039d001600282e5001a06d44d2404d930e007600e808f00f2083c009821700ba35ba00ec0131eb6376400e89f311aa007c39680bb126e013401785730022016c0ea81d11295013600e851b11a900760028e0d04e1004e00e807900250076027801d0a560132027c089009e156400e817d12b9013e00e806d11d9007600e8079012601c429585210a3200bc46d88e301aa133200ec07900a600741db804f00ae146411b852b005e1324045856d0ab21aec00e8083034615cc2a7859108ce11a42bc87b70e5237f407b810509d2100c028818d00c2016c28585eb1b7d015e0368519019202540a6837f0a5609ac0df89b9057231ac29387fd011a26ea027c07900a60e4435d851900ae022c2b6802f046e121c264804f0a56020e2ac8082809f068c0b185730a9e3b3423386a5009d025600f8067137d014e03c80570ab2014c1d384c70ab2164408940578a32015c049c06d1c290226044801c8123035c59e408d8ec22cec5d08b2880db14ac0364075871e01d2044c2ab000901b60368079009901b6036808d05ca1464064802f119a022401d88c911c23af43fe8761099a2cec59480f70ce20b64465408d8a32015c01788db0076154c041c8c91efa2382036c06d00ae032446a88cd1b6e2382036c08300da0232041c08300ae23545ef88e081070b1c041401d8a56146400e8057119d00ae0158180805b007c01681ce803b14ac00e807907620d6c32385911c6d01ce03c88d4803b01cc00e808f8a3200bc01dc41500750076039851901920072046ce1111a9007600e88cd02ea2352045c067005d020e28989631c2225fa03cc26d000901ce039851901920014107407380e200844ab80730192001408a40739efa154c1ad895100e604dc46740738ba20012038c06704dd01b6706800480d723544bf864912d9019e044800d000901960028063801e))) (q (q (ReplayFast.packedGroup 5 0x67400a8013070200dc01982b704a6014c2b486d30ce2352c169869b01ee018a01bcbc718262ef2019c033077a09040838353051a1a5410d8d4b05aa0b2c6794015871a0ed419c82bd008200545de87cf05a9008e01b804d004600341bd8f5304ed00de01b802380b20ee4022805d0092011c0a78415067236040e9802f0a6614fc06880070c82059c14083b1009e2c6c5cb851d01d60e3401d80570eae008c0cb8e91013e08ac5bb4049808a002402e404580b2001c01fc227009500de006804d06f601741d080011e71009e00680011621009619b8064802f0de41f283c6802b34b400a8d390cb634d200acd2d002a196469940158cae34b2005c64100b100267a9851f005d001e02d80038556013c02580090006001c009820700160f5467c400b8556013c025800700260164013800b0012000c155804f0096001c009820719e20edc1ec804f0096081c02c86c919ea19ec7958053035616d430285ff1652177c676802e800f012c02c800900060e2c0038b7505fe19c42fb8024800f00241c58003000e011c155800b002a011403a40078556000c004800b0716001c00ac36b0d761afc5e18b3705f5001e1c58009076e0f64025800b000e01640048003002a21dc0638072802b1b7c344806a80170aac02780590012000c30a806d0c3a005c00e800b00a6005401ac525008d005600180090556013c30a806d002e016430e801d0016012c2fb83910d7619c41db8015040e004c012804516e90096297805c802b012c02c85f719de38b42db8cf70bfe3bac0008e291ea1002e1c886d1009601645a386850026081c7958e5b0c8233ca004c2ab07ae0f4c02c804f00121854036861d0da20072004c2ab07ae013c1e9800b001219c402580590026081c1bf8ef9003a00540268dd91e7602a407b81dc802b012c0098059076e0dfc1038671002a017419c804701f20b643af87651ac21d4c777825e802b012c00980591df2007435d85f706fe081c3388007060a00d41a087650e961d4c11f8c1704be01ec02b82410ada00541b980f1058a03cc0c8400b85560f5c1e980090026013c02580591df217dc00e86cd0d9e15a42b6805300ae06ac261867b096e351a004c059066a01ca001c2ab076e000c00483d707a6112c02c804b002e001c0128f070b8212bc1b7800b052e0a64126803700e10096027804b1aaa08146a8801d004a0cec023852500a60124214804c804b013c0258ef90025005e30a801680130aac0128c5b1e0e005c00440279df2007200bc04f00b201b430e801d0722005a004c02500960aac6348c250f823c1c00182391bf20a5469e802707aa01a4004818f008d) (ReplayFast.packedGroup 4 0x3401e80470026007400b80530bd203ec0f18f530061005e00e8003001a0e9c0098377002e04cc00d83c70eee35945a4805102c6009a00dc0150006003401e80470026078c7a9801b00b9005e0038003002a00f400b80e303c5005e00e8003001a0e9c027801306ee0f1c00b877700ae3584195869517b2000c0068013002a00f40238377074e0f1c3bb8d6106561a546af863d1aca001c0288743168601740688203167a04d402a802a800f39340274003802a019c00380030071001e00a800705021cb4157401f875a098a00dc3770d3a0e9c33c8262801f005408b801f001e3c6c01780b902d2048a00ac02100360054011802900020aac0164029809e014402c875b000d008601b84f10036008400a802300a2013402f8033002600a400e803b009e0e440098141009500ee00d802300a2017c0108037009a13c400a8033002600a400e822f055600e201bc01b002a008c017869b000e0a04016403380360084021401b802a0034026801b0eee35845ad805880431b94003802300a2008400ac0231d1a001c00a8059007e017200ac0231d1a000c0118051002a016c0ed804e802b008c0288e8d093a013402580590bee016c1d784ef0c8608343fe87ff100202cc30a86f70eb212cc3b0838d00b2016c3218339076a0f6436f804b0bee)) (q (ReplayFast.packedGroup 3 0x3c0274007800a007402e8001002a003463587fd08521fb413e8052800b00542b880011b1a011c001c42900d50006001800100a6005401e803480030014000801d002a001c2b0872d00ad001e0028001003a001c0098679002a0c9c001800d15361fac6b08af7074e394402d8011005d001e0018015001a00f4009805103c61cb42be856100ad000600a8003001a004c01e837700b2000402881e3092e3d9a000c003002a003401e804700260ddc003805d02b60004338801e800f000c00a803d0012011a002c003001a004c002801300060054006803d06ee001c00b801b0016357a00dc1e31eb6004200bc003002a) (ReplayFast.packedGroup 1 0x140008007008e00540018000800f009400a4005800e00540008019000a007402e8c6b0ffa1fb42928b07008e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25947 : (runProg 6 (evenMask 217) (s25947,get4 s25947 0) p25947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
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
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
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
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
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
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h28 h39 h44 h60 h63 h64 h72 h80 h84 h88 h103 h108 h112 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s25947 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5047 u112 112) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,Z6612,Z1755,Z1755⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨(R Z164 u8 8),(R Z4268 u84 84),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1148,(R Z5774 u112 112),Z1148,Z1148⟩,⟨Z1951,(R (R Z7191 u28 28) u80 80),Z1951,Z1951⟩,Z2979⟩,⟨⟨Z480,(R (R (R Z4768 u8 8) u72 72) u84 84),Z480,Z480⟩,⟨Z1358,Z6140,Z1358,Z1358⟩,⟨Z2232,Z7529,Z2232,Z2232⟩,Z3351⟩,⟨⟨(R u44 Z578 44),(R (R Z4853 u8 8) u72 72),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u29 Z1506 29),Z6386,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2505 49),Z3632⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3994 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z959,Z5211,Z959,Z959⟩,⟨Z1821,Z6678,Z1821,Z1821⟩,Z2754⟩,⟨⟨(R u65 Z227 65),Z4553,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1182 88),Z5980,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1976,(R Z7402 u80 80),Z1976,Z1976⟩,(R u63 Z3018 63)⟩,⟨⟨Z501,(R (R (R Z4788 u8 8) u72 72) u84 84),Z501,Z501⟩,⟨Z1396,Z6200,Z1396,Z1396⟩,⟨(R u60 (R u44 Z2254 44) 60),Z7562,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3422⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4884 u8 8) u72 72) u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),Z6434,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2522,Z3684⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4029 u8 8) u72 72) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,(R Z5343 u84 84),Z1042,Z1042⟩,⟨Z1837,Z6798,Z1837,Z1837⟩,(R u63 (R u39 Z2795 39) 63)⟩,⟨⟨Z291,Z4687,Z291,Z291⟩,⟨(R u93 Z1292 93),Z6020,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z7447 u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3158⟩,⟨⟨Z534,(R (R (R Z4808 u8 8) u72 72) u112 112),Z534,Z534⟩,⟨(R (R Z1463 u84 84) u124 124),Z6274,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2320 109),Z7735,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3496⟩,⟨⟨(R Z721 u80 80),Z4924,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1606,(R Z6514 u28 28),Z1606,Z1606⟩,(R u113 Z2555 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4124,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1118 u24 24),Z5492,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1869 u108 108),(R Z7074 u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z4747 u8 8) u72 72) u120 120),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1341,Z6082,Z1341,Z1341⟩,⟨Z2181,(R Z7486 u80 80),Z2181,Z2181⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z556,(R (R Z4829 u8 8) u72 72),Z556,Z556⟩,⟨(R u93 Z1490 93),(R Z6341 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2337 45),Z3564⟩,⟨⟨Z781,Z4970,Z781,Z781⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6560,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2604 113),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3974 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z904,Z5062,Z904,Z904⟩,⟨Z1763,Z6624,Z1763,Z1763⟩,(R u49 Z2682 49)⟩,⟨⟨Z176,(R (R Z4300 u84 84) u120 120),Z176,Z176⟩,⟨Z1167,Z5841,Z1167,Z1167⟩,⟨Z1961,Z7207,Z1961,Z1961⟩,Z2991⟩,⟨⟨Z485,(R (R Z4772 u8 8) u72 72),Z485,Z485⟩,⟨Z1377,Z6152,Z1377,Z1377⟩,⟨(R Z2237 u108 108),Z7535,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3357⟩,⟨⟨Z594,(R (R Z4859 u8 8) u72 72),Z594,Z594⟩,⟨(R u29 Z1510 29),(R Z6400 u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2509 113),Z3639⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4006 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,Z5245,Z980,Z980⟩,⟨Z1825,Z6684,Z1825,Z1825⟩,Z2769⟩,⟨⟨Z247,Z4584,Z247,Z247⟩,⟨Z1200,Z5992,Z1200,Z1200⟩,⟨(R u39 Z1996 39),(R (R Z7412 u28 28) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z505,(R (R (R Z4793 u8 8) u72 72) u84 84),Z505,Z505⟩,⟨Z1407,Z6214,Z1407,Z1407⟩,⟨(R u44 Z2260 44),(R (R Z7587 u28 28) u64 64),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3452⟩,⟨⟨Z671,(R (R (R Z4890 u8 8) u72 72) u120 120),Z671,Z671⟩,⟨(R u29 Z1564 29),Z6442,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2526 49),Z3729⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4034 u8 8) u72 72) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R (R Z5377 u84 84) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,Z6842,Z1848,Z1848⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨(R Z295 u72 72),(R (R Z4734 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1315,(R Z6028 u64 64),Z1315,Z1315⟩,⟨(R u109 Z2110 109),(R Z7455 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3195⟩,⟨⟨Z541,(R (R Z4814 u8 8) u72 72),Z541,Z541⟩,⟨(R u29 Z1469 29),(R Z6290 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),Z7810,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3506⟩,⟨⟨Z741,(R Z4943 u84 84),Z741,Z741⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z6520 u28 28),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,Z2575,Z3793⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4168,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1122 88),(R Z5568 u120 120),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1906 109),(R Z7084 u28 28),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u1 Z408 1),(R (R Z4753 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,Z6094,Z1345,Z1345⟩,⟨(R Z2185 u108 108),Z7493,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3317⟩,⟨⟨Z560,(R (R (R Z4834 u8 8) u72 72) u120 120),Z560,Z560⟩,⟨(R u93 Z1494 93),(R (R Z6348 u64 64) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2361 109),Z3574⟩,⟨⟨Z789,Z5005,Z789,Z789⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6578,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2614 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3979 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z930 u84 84),Z5100,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1800,Z6660,Z1800,Z1800⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z191 u84 84),Z4345,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1172 u24 24),Z5958,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1966,(R Z7298 u80 80),Z1966,Z1966⟩,(R Z2996 u124 124)⟩,⟨⟨Z491,(R (R Z4777 u8 8) u72 72),Z491,Z491⟩,⟨Z1388,Z6162,Z1388,Z1388⟩,⟨Z2241,Z7541,Z2241,Z2241⟩,Z3376⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R Z4864 u8 8) u72 72) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1530 93),Z6412,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2513 113),Z3645⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4012 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z986 u84 84),Z5266,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u44 Z1829 44),Z6694,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2780⟩,⟨⟨Z267,(R Z4608 u120 120),Z267,Z267⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z6000,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨(R (R u39 Z2002 39) u47 47),(R (R Z7435 u28 28) u80 80),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,(R u60 Z3054 60)⟩,⟨⟨Z510,(R (R Z4799 u8 8) u72 72),Z510,Z510⟩,⟨Z1411,Z6226,Z1411,Z1411⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z7708 u28 28),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3460⟩,⟨⟨Z692,(R (R (R Z4899 u8 8) u72 72) u120 120),Z692,Z692⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6494 u28 28),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2530 49),Z3741⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4055,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R Z5384 u84 84),Z1095,Z1095⟩,⟨Z1856,Z6950,Z1856,Z1856⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨Z300,(R (R Z4738 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1329 u28 28),Z6052,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2122 109),(R Z7463 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3208⟩,⟨⟨Z545,(R (R Z4819 u8 8) u72 72),Z545,Z545⟩,⟨(R u29 Z1477 29),(R Z6310 u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z7846,Z2329,Z2329⟩,Z3530⟩,⟨⟨Z768,(R (R Z4948 u84 84) u120 120),Z768,Z768⟩,⟨(R u88 Z1641 88),Z6536,(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u49 Z2586 49),Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4219,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1132 88),(R Z5694 u120 120),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1936,Z7089,Z1936,Z1936⟩,Z2946⟩,⟨⟨(R u65 Z440 65),(R (R Z4757 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,Z6114,Z1349,Z1349⟩,⟨Z2189,(R Z7517 u28 28),Z2189,Z2189⟩,Z3323⟩,⟨⟨Z564,(R (R Z4840 u8 8) u72 72),Z564,Z564⟩,⟨(R u93 Z1498 93),Z6366,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 Z2365 109),Z3595⟩,⟨⟨(R Z799 u8 8),Z5023,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1734,Z6586,Z1734,Z1734⟩,Z2628,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3984 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,(R Z5160 u112 112),Z934,Z934⟩,⟨(R Z1817 u103 103),Z6668,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2743⟩,⟨⟨(R u1 Z195 1),Z4447,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1178 88),Z5966,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1972,Z7312,Z1972,Z1972⟩,(R u60 Z3002 60)⟩,⟨⟨Z497,(R (R Z4782 u8 8) u72 72),Z497,Z497⟩,⟨Z1392,Z6184,Z1392,Z1392⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z7545 u64 64),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3412⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R (R Z4871 u8 8) u72 72) u112 112),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1534 93),Z6420,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2517 113),Z3672⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4024 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,(R Z5294 u120 120),Z999,Z999⟩,⟨(R u44 Z1833 44),(R (R Z6782 u28 28) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R Z2784 u120 120)⟩,⟨⟨Z281,Z4651,Z281,Z281⟩,⟨(R u29 Z1255 29),Z6012,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2035 39),(R (R Z7441 u28 28) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z524,(R (R Z4803 u8 8) u72 72),Z524,Z524⟩,⟨Z1445,(R Z6250 u28 28),Z1445,Z1445⟩,⟨(R u109 Z2316 109),(R Z7723 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3471⟩,⟨⟨Z715,Z4909,Z715,Z715⟩,⟨(R u93 Z1582 93),(R Z6502 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2551 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4095,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1112,(R Z5401 u84 84),Z1112,Z1112⟩,⟨(R Z1865 u108 108),Z7039,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2846⟩,⟨⟨Z343,(R (R Z4742 u8 8) u72 72),Z343,Z343⟩,⟨(R Z1333 u28 28),Z6068,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u44 Z2150 44),(R (R Z7478 u64 64) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z550,(R (R Z4824 u8 8) u72 72),Z550,Z550⟩,⟨(R u93 Z1486 93),(R Z6328 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2333 45),Z3540⟩,⟨⟨(R Z774 u80 80),Z4955,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1655 u80 80),Z6550,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2590 49),Z3826⟩⟩,⟨⟨⟨Z139,Z4231,Z139,Z139⟩,⟨(R u88 Z1137 88),(R Z5756 u112 112),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1943,(R Z7094 u64 64),Z1943,Z1943⟩,(R u60 Z2959 60)⟩,⟨⟨Z471,(R (R Z4762 u8 8) u72 72),Z471,Z471⟩,⟨Z1354,Z6130,Z1354,Z1354⟩,⟨(R u44 Z2199 44),(R (R Z7521 u28 28) u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3335⟩,⟨⟨Z570,(R (R (R Z4845 u8 8) u72 72) u120 120),Z570,Z570⟩,⟨(R u29 Z1502 29),Z6372,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2459 u47 47) u64 64),Z3615⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5037 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1749,Z6596,Z1749,Z1749⟩,(R u60 Z2648 60),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5057 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,Z6614,Z1756,Z1756⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨Z165,(R Z4277 u84 84),Z165,Z165⟩,⟨Z1160,(R Z5797 u112 112),Z1160,Z1160⟩,⟨Z1956,(R Z7193 u80 80),Z1956,Z1956⟩,Z2982⟩,⟨⟨Z481,(R (R Z4769 u8 8) u72 72),Z481,Z481⟩,⟨Z1359,Z6146,Z1359,Z1359⟩,⟨Z2233,Z7531,Z2233,Z2233⟩,Z3352⟩,⟨⟨(R u44 Z580 44),(R (R (R Z4854 u8 8) u72 72) u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1507 29),Z6390,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2506 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3996 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z960,Z5215,Z960,Z960⟩,⟨Z1822,Z6680,Z1822,Z1822⟩,Z2755⟩,⟨⟨(R u65 Z232 65),Z4564,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1183 88),(R Z5986 u28 28),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u39 Z1983 39),(R Z7403 u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z3041⟩,⟨⟨Z502,(R (R (R Z4789 u8 8) u72 72) u84 84),Z502,Z502⟩,⟨Z1400,Z6204,Z1400,Z1400⟩,⟨(R u44 Z2255 44),(R Z7566 u64 64),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3424⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),Z6436,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2523 49),Z3688⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4030 u8 8) u72 72) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),(R Z5356 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1838 44),(R Z6831 u28 28),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u63 Z2796 63)⟩,⟨⟨Z292,Z4688,Z292,Z292⟩,⟨(R u93 Z1293 93),Z6022,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R Z7451 u80 80),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z536,(R (R (R Z4809 u8 8) u72 72) u120 120),Z536,Z536⟩,⟨(R (R Z1464 u84 84) u124 124),Z6278,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2321 109),Z7761,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3498⟩,⟨⟨Z722,Z4930,Z722,Z722⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z6516 u28 28),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,(R u113 Z2556 113),Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4152,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1119 u24 24),Z5526,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1870 u108 108),(R Z7080 u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4749 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1342,Z6084,Z1342,Z1342⟩,⟨Z2182,(R (R Z7487 u64 64) u80 80),Z2182,Z2182⟩,(R (R (R Z3313 u112 112) u124 124) u127 127)⟩,⟨⟨Z557,(R (R Z4831 u8 8) u72 72),Z557,Z557⟩,⟨(R u93 Z1491 93),(R Z6342 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u45 Z2338 45),Z3566⟩,⟨⟨Z783,Z4985,Z783,Z783⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6562,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2605 113),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3975 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z906,(R Z5069 u120 120),Z906,Z906⟩,⟨Z1765,Z6654,Z1765,Z1765⟩,(R u113 Z2708 113)⟩,⟨⟨Z182,(R Z4308 u84 84),Z182,Z182⟩,⟨(R Z1169 u24 24),(R Z5848 u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1962,(R Z7243 u28 28),Z1962,Z1962⟩,(R Z2993 u124 124)⟩,⟨⟨Z486,(R (R Z4773 u8 8) u72 72),Z486,Z486⟩,⟨Z1380,Z6154,Z1380,Z1380⟩,⟨(R Z2238 u108 108),Z7536,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3359⟩,⟨⟨Z599,(R (R Z4861 u8 8) u72 72),Z599,Z599⟩,⟨(R u93 Z1527 93),(R Z6406 u28 28),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2510 113),Z3641⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4007 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z983 u84 84),Z5252,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u44 Z1826 44),(R Z6688 u64 64),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2770⟩,⟨⟨Z255,Z4593,Z255,Z255⟩,⟨(R u88 Z1229 88),Z5994,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z7414 u80 80),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z506,(R (R (R (R Z4794 u8 8) u72 72) u84 84) u112 112),Z506,Z506⟩,⟨Z1408,Z6216,Z1408,Z1408⟩,⟨(R u60 (R u44 Z2261 44) 60),Z7625,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3455⟩,⟨⟨Z682,(R (R Z4892 u8 8) u72 72),Z682,Z682⟩,⟨(R u29 Z1565 29),Z6444,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2527 49),Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),(R (R Z5378 u84 84) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1850,Z6850,Z1850,Z1850⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4735 u8 8) u72 72) u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1316,Z6036,Z1316,Z1316⟩,⟨(R u109 Z2115 109),(R Z7459 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3205⟩,⟨⟨Z542,(R (R Z4815 u8 8) u72 72),Z542,Z542⟩,⟨(R u29 Z1470 29),(R Z6294 u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),Z7835,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3512⟩,⟨⟨(R Z747 u47 47),(R Z4945 u84 84),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),(R Z6524 u28 28),(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,(R u49 Z2576 49),Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4208,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1124 88),Z5606,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1920 u103 103),Z7085,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u1 Z420 1),(R (R Z4754 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1346,Z6096,Z1346,Z1346⟩,⟨(R Z2186 u108 108),(R Z7513 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3318⟩,⟨⟨Z561,(R (R Z4836 u8 8) u72 72),Z561,Z561⟩,⟨(R u93 Z1495 93),Z6350,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2362 109),Z3575⟩,⟨⟨Z790,Z5006,Z790,Z790⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6580,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2615 113),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3980 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z931 u84 84),Z5108,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1813 u103 103),Z6662,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2731⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z4356 u120 120),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1173 u24 24),Z5960,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1967,(R Z7305 u80 80),Z1967,Z1967⟩,(R Z2998 u124 124)⟩,⟨⟨Z492,(R (R Z4778 u8 8) u72 72),Z492,Z492⟩,⟨Z1389,(R Z6174 u80 80),Z1389,Z1389⟩,⟨(R u44 Z2243 44),Z7542,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3382⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4866 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),Z6414,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2514 113),Z3647⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4014 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z988,Z5275,Z988,Z988⟩,⟨Z1830,Z6696,Z1830,Z1830⟩,(R Z2781 u120 120)⟩,⟨⟨(R Z269 u8 8),Z4615,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),Z6006,(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,⟨Z2030,(R (R Z7436 u28 28) u80 80),Z2030,Z2030⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z512,(R (R Z4800 u8 8) u72 72),Z512,Z512⟩,⟨Z1412,(R Z6234 u80 80),Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R Z7718 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3462⟩,⟨⟨Z694,Z4906,Z694,Z694⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6496 u28 28),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2532 49),Z3756⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4075,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1101,(R (R Z5386 u84 84) u120 120),Z1101,Z1101⟩,⟨Z1857,Z6951,Z1857,Z1857⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R u39 Z320 39),(R (R Z4739 u8 8) u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1330 u28 28),(R Z6058 u28 28),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2136,(R Z7466 u80 80),Z2136,Z2136⟩,Z3209⟩,⟨⟨Z546,(R (R Z4820 u8 8) u72 72),Z546,Z546⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6316 u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2330 45),(R Z7847 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3531⟩,⟨⟨(R Z771 u80 80),Z4952,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u88 Z1643 88),Z6540,(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u49 Z2587 49),Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4227,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1133 88),Z5732,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1937,Z7091,Z1937,Z1937⟩,(R u60 Z2947 60)⟩,⟨⟨(R u65 Z446 65),(R (R Z4758 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1350,Z6118,Z1350,Z1350⟩,⟨(R u44 Z2193 44),(R Z7518 u28 28),(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3326⟩,⟨⟨Z565,(R (R Z4842 u8 8) u72 72),Z565,Z565⟩,⟨(R u93 Z1499 93),Z6368,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 Z2421 109),Z3596⟩,⟨⟨(R Z802 u8 8),(R Z5024 u112 112),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1735,Z6588,Z1735,Z1735⟩,(R u60 Z2633 60),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,(R Z5199 u84 84),Z936,Z936⟩,⟨Z1818,(R Z6672 u64 64),Z1818,Z1818⟩,Z2748⟩,⟨⟨(R u1 Z206 1),Z4491,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1179 88),(R Z5970 u80 80),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1973,(R Z7376 u64 64),Z1973,Z1973⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z498,(R (R (R Z4784 u8 8) u72 72) u84 84),Z498,Z498⟩,⟨Z1393,(R Z6190 u28 28),Z1393,Z1393⟩,⟨(R u44 Z2249 44),Z7553,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3413⟩,⟨⟨Z618,(R (R (R Z4872 u8 8) u72 72) u120 120),Z618,Z618⟩,⟨(R u93 Z1535 93),Z6426,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2518 113),Z3675⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4026 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,Z5296,Z1005,Z1005⟩,⟨Z1834,(R Z6784 u80 80),Z1834,Z1834⟩,(R Z2786 u120 120)⟩,⟨⟨Z282,(R Z4660 u120 120),Z282,Z282⟩,⟨(R u29 Z1260 29),Z6014,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z2038 39),(R (R Z7442 u28 28) u80 80),(R u39 Z2038 39),(R u39 Z2038 39)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z528,(R (R Z4804 u8 8) u72 72),Z528,Z528⟩,⟨Z1451,Z6258,Z1451,Z1451⟩,⟨(R u109 Z2317 109),(R Z7725 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3488⟩,⟨⟨(R Z718 u80 80),Z4911,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1590 93),(R Z6504 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2552 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4099,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1113,Z5432,Z1113,Z1113⟩,⟨(R Z1866 u108 108),Z7054,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2852⟩,⟨⟨(R Z347 u72 72),(R (R Z4744 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1335,Z6072,Z1335,Z1335⟩,⟨(R u44 Z2151 44),(R Z7481 u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z551,(R (R Z4826 u8 8) u72 72),Z551,Z551⟩,⟨(R u93 Z1487 93),(R Z6330 u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2334 45),Z3542⟩,⟨⟨Z776,Z4959,Z776,Z776⟩,⟨Z1659,Z6552,Z1659,Z1659⟩,(R u49 Z2591 49),Z3827⟩⟩,⟨⟨⟨Z141,Z4232,Z141,Z141⟩,⟨Z1138,(R Z5757 u120 120),Z1138,Z1138⟩,⟨Z1945,Z7148,Z1945,Z1945⟩,(R u60 Z2962 60)⟩,⟨⟨Z475,(R (R (R Z4763 u8 8) u72 72) u112 112),Z475,Z475⟩,⟨Z1355,Z6132,Z1355,Z1355⟩,⟨Z2209,Z7522,Z2209,Z2209⟩,Z3337⟩,⟨⟨(R u44 Z572 44),(R (R Z4849 u8 8) u72 72),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u29 Z1503 29),Z6378,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2490 49),Z3618⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5038 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1750,Z6606,Z1750,Z1750⟩,Z2651,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3886,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z883,Z5058,Z883,Z883⟩,⟨Z1761,Z6616,Z1761,Z1761⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨(R Z166 u8 8),(R Z4280 u84 84),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1165,(R Z5798 u120 120),Z1165,Z1165⟩,⟨Z1957,(R Z7200 u80 80),Z1957,Z1957⟩,Z2989⟩,⟨⟨Z482,(R (R Z4770 u8 8) u72 72),Z482,Z482⟩,⟨Z1360,Z6148,Z1360,Z1360⟩,⟨Z2235,Z7533,Z2235,Z2235⟩,Z3353⟩,⟨⟨(R u44 Z583 44),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u29 Z1508 29),Z6394,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2507 113),Z3635⟩⟩,⟨⟨⟨Z35,(R (R Z3998 u8 8) u72 72),Z35,Z35⟩,⟨Z962,Z5228,Z962,Z962⟩,⟨(R u44 Z1823 44),Z6681,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2757⟩,⟨⟨(R u65 Z233 65),Z4567,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1184 88),(R Z5988 u28 28),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u39 Z1984 39),(R Z7409 u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3045⟩,⟨⟨Z503,(R (R (R Z4790 u8 8) u72 72) u84 84),Z503,Z503⟩,⟨Z1403,Z6210,Z1403,Z1403⟩,⟨(R u60 (R u44 Z2258 44) 60),(R Z7580 u28 28),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3427⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4887 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),Z6438,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2524 49),Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4031 u8 8) u72 72) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),(R Z5373 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,(R Z6834 u28 28),Z1845,Z1845⟩,(R u39 Z2797 39)⟩,⟨⟨Z293,(R Z4716 u120 120),Z293,Z293⟩,⟨Z1304,Z6024,Z1304,Z1304⟩,⟨(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R Z7452 u64 64) u80 80),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z537,(R (R Z4811 u8 8) u72 72),Z537,Z537⟩,⟨(R (R Z1465 u84 84) u124 124),Z6284,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2322 109),Z7789,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3500⟩,⟨⟨Z724,(R Z4940 u84 84),Z724,Z724⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z6517 u28 28),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,(R u113 Z2557 113),Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4156,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1120,(R Z5547 u120 120),Z1120,Z1120⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7081 u64 64) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z352 u103 103),(R (R Z4751 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1343,Z6088,Z1343,Z1343⟩,⟨(R Z2183 u108 108),(R (R Z7488 u64 64) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127)⟩,⟨⟨Z558,(R (R Z4832 u8 8) u72 72),Z558,Z558⟩,⟨(R u93 Z1492 93),(R Z6344 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u45 Z2339 45),Z3568⟩,⟨⟨Z784,(R Z4987 u120 120),Z784,Z784⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6564,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2612 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3976 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z907,Z5071,Z907,Z907⟩,⟨Z1789,Z6656,Z1789,Z1789⟩,(R u113 Z2713 113)⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4324,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1170 u24 24),Z5954,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1963,(R Z7271 u64 64),Z1963,Z1963⟩,(R Z2994 u124 124)⟩,⟨⟨Z488,(R (R Z4774 u8 8) u72 72),Z488,Z488⟩,⟨(R Z1382 u28 28),Z6156,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2239 u108 108),Z7537,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3373⟩,⟨⟨Z605,(R (R Z4862 u8 8) u72 72),Z605,Z605⟩,⟨(R u93 Z1528 93),(R Z6408 u28 28),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2511 113),Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4008 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z984 u84 84),Z5258,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u44 Z1827 44),Z6690,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2777⟩,⟨⟨Z256,Z4596,Z256,Z256⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z5996,(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z7421 u80 80),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R Z3049 u124 124)⟩,⟨⟨Z507,(R (R (R (R Z4795 u8 8) u72 72) u84 84) u120 120),Z507,Z507⟩,⟨Z1409,Z6220,Z1409,Z1409⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z7706 u28 28),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3456⟩,⟨⟨Z683,(R (R (R (R Z4894 u8 8) u72 72) u112 112) u120 120),Z683,Z683⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6446 u64 64),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u49 Z2528 49),Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4042 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),(R Z5380 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1851,Z6876,Z1851,Z1851⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R Z297 u72 72),(R (R Z4736 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1317,(R Z6042 u80 80),Z1317,Z1317⟩,⟨(R u109 Z2116 109),(R (R Z7460 u64 64) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3206⟩,⟨⟨Z543,(R (R Z4816 u8 8) u72 72),Z543,Z543⟩,⟨(R u29 Z1473 29),(R Z6298 u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),(R Z7836 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3527⟩,⟨⟨(R Z748 u47 47),(R Z4946 u84 84),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R (R (R Z1632 u24 24) u28 28) u64 64),(R (R Z6532 u28 28) u64 64),(R (R (R Z1632 u24 24) u28 28) u64 64),(R (R (R Z1632 u24 24) u28 28) u64 64)⟩,(R u49 Z2578 49),Z3799⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4215,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1125 88),Z5610,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1924,Z7086,Z1924,Z1924⟩,(R u113 Z2928 113)⟩,⟨⟨Z429,(R (R Z4755 u8 8) u72 72),Z429,Z429⟩,⟨Z1347,Z6102,Z1347,Z1347⟩,⟨Z2187,(R Z7514 u28 28),Z2187,Z2187⟩,Z3319⟩,⟨⟨Z562,(R (R Z4838 u8 8) u72 72),Z562,Z562⟩,⟨(R u93 Z1496 93),(R Z6358 u28 28),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 Z2363 109),Z3589⟩,⟨⟨Z793,(R Z5007 u112 112),Z793,Z793⟩,⟨Z1712,Z6582,Z1712,Z1712⟩,(R u113 Z2616 113),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3982 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z932 u84 84),Z5146,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1814 u103 103),Z6664,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2734⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4364,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u88 Z1175 88),Z5962,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1969,(R (R Z7306 u64 64) u80 80),Z1969,Z1969⟩,Z2999⟩,⟨⟨Z495,(R (R (R Z4779 u8 8) u72 72) u112 112),Z495,Z495⟩,⟨Z1390,Z6178,Z1390,Z1390⟩,⟨(R u60 (R u44 Z2245 44) 60),Z7543,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3385⟩,⟨⟨(R Z615 u108 108),(R (R Z4869 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1532 93),Z6416,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2515 113),Z3649⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4022 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,(R Z5280 u112 112),Z992,Z992⟩,⟨Z1831,Z6704,Z1831,Z1831⟩,(R Z2782 u120 120)⟩,⟨⟨(R Z270 u8 8),Z4616,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),Z6008,(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,⟨(R u39 Z2032 39),(R (R Z7438 u28 28) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z518,(R (R Z4801 u8 8) u72 72),Z518,Z518⟩,⟨Z1440,Z6238,Z1440,Z1440⟩,⟨(R u109 Z2314 109),(R Z7719 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3464⟩,⟨⟨Z695,Z4907,Z695,Z695⟩,⟨(R u93 Z1580 93),(R Z6498 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2549 113),Z3758⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4083,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1102,(R Z5388 u84 84),Z1102,Z1102⟩,⟨Z1860,Z7022,Z1860,Z1860⟩,Z2841⟩,⟨⟨(R Z321 u8 8),(R (R Z4740 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1331 u28 28),(R Z6060 u28 28),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R u44 Z2138 44),(R (R Z7467 u64 64) u80 80),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z547,(R (R (R Z4821 u8 8) u72 72) u112 112),Z547,Z547⟩,⟨(R u93 Z1484 93),(R Z6318 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),(R Z7848 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3536⟩,⟨⟨(R Z772 u80 80),Z4953,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u88 Z1647 88),Z6546,(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u49 Z2588 49),Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4228,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1134 88),(R Z5733 u112 112),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1940,Z7092,Z1940,Z1940⟩,(R u60 Z2949 60)⟩,⟨⟨Z455,(R (R Z4759 u8 8) u72 72),Z455,Z455⟩,⟨Z1352,Z6120,Z1352,Z1352⟩,⟨(R u44 Z2197 44),(R Z7519 u28 28),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3328⟩,⟨⟨Z567,(R (R Z4843 u8 8) u72 72),Z567,Z567⟩,⟨Z1500,Z6369,Z1500,Z1500⟩,(R u44 Z2448 44),Z3613⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5025 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,Z6592,Z1736,Z1736⟩,(R u60 Z2642 60),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3990 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,(R Z5201 u84 84),Z941,Z941⟩,⟨Z1819,Z6674,Z1819,Z1819⟩,Z2749⟩,⟨⟨(R u1 Z207 1),(R Z4500 u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1180 88),Z5974,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1974,Z7390,Z1974,Z1974⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z499,(R (R (R Z4785 u8 8) u72 72) u84 84),Z499,Z499⟩,⟨Z1394,(R Z6192 u28 28),Z1394,Z1394⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z7556 u64 64),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3417⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4874 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1536 93),Z6428,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2519 113),Z3677⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4027 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1013 u28 28),(R Z5317 u84 84),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u44 Z1835 44),(R Z6791 u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2787⟩,⟨⟨Z283,(R Z4677 u120 120),Z283,Z283⟩,⟨(R u93 Z1281 93),Z6016,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2044,(R (R (R Z7443 u28 28) u64 64) u80 80),Z2044,Z2044⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z531,(R (R Z4806 u8 8) u72 72),Z531,Z531⟩,⟨(R (R Z1461 u84 84) u124 124),Z6270,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2318 109),(R (R Z7726 u28 28) u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3489⟩,⟨⟨(R Z719 u80 80),Z4914,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1591 93),(R Z6510 u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2553 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4107 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1114,Z5441,Z1114,Z1114⟩,⟨Z1867,(R Z7068 u80 80),Z1867,Z1867⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4745 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1336,Z6078,Z1336,Z1336⟩,⟨(R u44 Z2152 44),(R Z7484 u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨Z554,(R (R Z4827 u8 8) u72 72),Z554,Z554⟩,⟨(R u93 Z1488 93),(R Z6334 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 Z2335 45),Z3543⟩,⟨⟨Z778,Z4960,Z778,Z778⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6556,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2602 113),Z3829⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4240 u120 120),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1140,Z5759,Z1140,Z1140⟩,⟨Z1946,(R Z7151 u64 64),Z1946,Z1946⟩,Z2965⟩,⟨⟨Z476,(R (R (R Z4764 u8 8) u72 72) u120 120),Z476,Z476⟩,⟨Z1356,Z6134,Z1356,Z1356⟩,⟨Z2229,Z7523,Z2229,Z2229⟩,Z3339⟩,⟨⟨(R u44 Z574 44),(R (R Z4850 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1504 29),Z6382,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2494 49),Z3619⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5043 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,Z6608,Z1751,Z1751⟩,(R (R Z2675 u120 120) u124 124),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3946,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z894,Z5059,Z894,Z894⟩,⟨Z1762,Z6620,Z1762,Z1762⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨(R Z167 u8 8),(R (R Z4298 u84 84) u120 120),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1166,Z5800,Z1166,Z1166⟩,⟨Z1960,Z7206,Z1960,Z1960⟩,Z2990⟩,⟨⟨Z483,(R (R Z4771 u8 8) u72 72),Z483,Z483⟩,⟨Z1374,Z6150,Z1374,Z1374⟩,⟨(R Z2236 u108 108),Z7534,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3355⟩,⟨⟨Z593,(R (R Z4857 u8 8) u72 72),Z593,Z593⟩,⟨(R u29 Z1509 29),(R Z6398 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2508 113),Z3637⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4002 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z979,(R Z5243 u120 120),Z979,Z979⟩,⟨Z1824,Z6682,Z1824,Z1824⟩,Z2768⟩,⟨⟨Z244,Z4583,Z244,Z244⟩,⟨Z1193,Z5990,Z1193,Z1193⟩,⟨(R u39 Z1987 39),(R (R Z7410 u64 64) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z504,(R (R (R Z4792 u8 8) u72 72) u84 84),Z504,Z504⟩,⟨Z1406,Z6212,Z1406,Z1406⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z7583 u28 28),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3451⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4889 u8 8) u72 72) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6440,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u49 Z2525 49),Z3725⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4032 u8 8) u72 72) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R Z5375 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,Z6839,Z1847,Z1847⟩,(R u63 (R u39 Z2807 39) 63)⟩,⟨⟨(R Z294 u72 72),(R (R Z4733 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1307,(R Z6026 u64 64),Z1307,Z1307⟩,⟨(R u45 Z2084 45),(R Z7453 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z539,(R (R Z4813 u8 8) u72 72),Z539,Z539⟩,⟨(R u29 Z1468 29),Z6286,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),Z7805,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3505⟩,⟨⟨Z729,(R Z4942 u84 84),Z729,Z729⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z6518 u28 28),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u113 Z2558 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4165,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1121 u24 24),Z5566,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1905 109),Z7082,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2902 49)⟩,⟨⟨Z406,(R (R (R Z4752 u8 8) u72 72) u84 84),Z406,Z406⟩,⟨Z1344,Z6092,Z1344,Z1344⟩,⟨(R Z2184 u108 108),Z7492,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R (R (R Z3316 u112 112) u120 120) u124 124)⟩,⟨⟨Z559,(R (R (R Z4833 u8 8) u72 72) u112 112),Z559,Z559⟩,⟨(R u93 Z1493 93),(R (R Z6346 u64 64) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2360 109),Z3572⟩,⟨⟨Z787,Z5003,Z787,Z787⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6572,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2613 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3978 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z908,(R Z5079 u84 84),Z908,Z908⟩,⟨Z1799,Z6658,Z1799,Z1799⟩,(R u113 Z2714 113)⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4336,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1171 u24 24),Z5956,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1965,Z7285,Z1965,Z1965⟩,(R Z2995 u124 124)⟩,⟨⟨Z489,(R (R Z4775 u8 8) u72 72),Z489,Z489⟩,⟨(R Z1383 u28 28),Z6158,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2240 u108 108),Z7540,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3375⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4863 u8 8) u72 72) u112 112),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1529 93),Z6410,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2512 113),Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4010 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z985 u84 84),Z5259,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1828,Z6692,Z1828,Z1828⟩,Z2778⟩,⟨⟨Z257,Z4599,Z257,Z257⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),Z5998,(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R Z7422 u64 64) u80 80),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z509,(R (R (R Z4797 u8 8) u72 72) u84 84),Z509,Z509⟩,⟨Z1410,Z6224,Z1410,Z1410⟩,⟨(R u44 Z2264 44),(R Z7707 u28 28),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3458⟩,⟨⟨Z684,(R (R (R Z4896 u8 8) u72 72) u112 112),Z684,Z684⟩,⟨(R u29 Z1567 29),(R Z6448 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2529 49),Z3739⟩⟩,⟨⟨⟨Z88,(R (R Z4044 u8 8) u72 72),Z88,Z88⟩,⟨Z1091,(R Z5383 u84 84),Z1091,Z1091⟩,⟨Z1854,(R Z6944 u80 80),Z1854,Z1854⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨(R Z299 u72 72),(R (R Z4737 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1327,Z6050,Z1327,Z1327⟩,⟨(R u109 Z2121 109),(R Z7462 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3207⟩,⟨⟨Z544,(R (R Z4817 u8 8) u72 72),Z544,Z544⟩,⟨(R u29 Z1474 29),(R (R Z6306 u28 28) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),Z7844,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3528⟩,⟨⟨Z767,(R (R Z4947 u84 84) u112 112),Z767,Z767⟩,⟨(R u88 Z1637 88),Z6534,(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u49 Z2579 49),Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4216,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1127,Z5656,Z1127,Z1127⟩,⟨Z1931,Z7087,Z1931,Z1931⟩,(R u113 Z2933 113)⟩,⟨⟨(R u65 Z434 65),(R (R Z4756 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,Z6106,Z1348,Z1348⟩,⟨(R Z2188 u108 108),(R Z7516 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3320⟩,⟨⟨Z563,(R (R Z4839 u8 8) u72 72),Z563,Z563⟩,⟨(R u93 Z1497 93),Z6362,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 Z2364 109),Z3591⟩,⟨⟨Z796,Z5010,Z796,Z796⟩,⟨Z1733,Z6584,Z1733,Z1733⟩,(R u113 Z2617 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3983 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z933 u84 84),(R Z5152 u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1815,Z6666,Z1815,Z1815⟩,Z2736⟩,⟨⟨Z194,Z4424,Z194,Z194⟩,⟨(R u88 Z1177 88),Z5964,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1971,Z7311,Z1971,Z1971⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨Z496,(R (R (R Z4780 u8 8) u72 72) u120 120),Z496,Z496⟩,⟨Z1391,Z6182,Z1391,Z1391⟩,⟨(R u44 Z2246 44),Z7544,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3410⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4870 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1533 93),Z6418,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2516 113),Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4023 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,Z5292,Z993,Z993⟩,⟨(R u44 Z1832 44),(R Z6708 u64 64),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z273 u8 8),Z4649,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1254,Z6010,Z1254,Z1254⟩,⟨(R u39 Z2033 39),(R (R Z7439 u28 28) u80 80),(R u39 Z2033 39),(R u39 Z2033 39)⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z519,(R (R Z4802 u8 8) u72 72),Z519,Z519⟩,⟨Z1442,Z6242,Z1442,Z1442⟩,⟨(R u109 Z2315 109),(R (R Z7722 u28 28) u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3465⟩,⟨⟨Z714,Z4908,Z714,Z714⟩,⟨(R u93 Z1581 93),(R Z6500 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2550 113),Z3759⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4087,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1105,(R (R Z5399 u84 84) u120 120),Z1105,Z1105⟩,⟨Z1863,Z7029,Z1863,Z1863⟩,Z2843⟩,⟨⟨Z340,(R (R Z4741 u8 8) u72 72),Z340,Z340⟩,⟨Z1332,Z6064,Z1332,Z1332⟩,⟨(R u44 Z2147 44),(R Z7477 u80 80),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z548,(R (R (R Z4822 u8 8) u72 72) u120 120),Z548,Z548⟩,⟨(R u93 Z1485 93),(R Z6326 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2332 45),Z3538⟩,⟨⟨(R Z773 u80 80),Z4954,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u88 Z1650 88),Z6548,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u49 Z2589 49),Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4229,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1135 88),(R Z5738 u112 112),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1942,Z7093,Z1942,Z1942⟩,(R u60 Z2958 60)⟩,⟨⟨Z459,(R (R Z4761 u8 8) u72 72),Z459,Z459⟩,⟨Z1353,(R Z6126 u28 28),Z1353,Z1353⟩,⟨(R u44 Z2198 44),(R Z7520 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3333⟩,⟨⟨(R u44 Z569 44),(R (R (R Z4844 u8 8) u72 72) u112 112),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1501 29),Z6370,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u44 Z2453 44),Z3614⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5036,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,Z6594,Z1737,Z1737⟩,(R u60 Z2646 60),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3992 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z957,Z5209,Z957,Z957⟩,⟨(R u44 Z1820 44),Z6676,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2750⟩,⟨⟨(R u65 Z221 65),Z4547,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1181 88),Z5978,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1975,(R (R Z7400 u28 28) u80 80),Z1975,Z1975⟩,(R u63 Z3012 63)⟩,⟨⟨Z500,(R (R (R Z4787 u8 8) u72 72) u84 84),Z500,Z500⟩,⟨Z1395,Z6196,Z1395,Z1395⟩,⟨(R u60 (R u44 Z2252 44) 60),Z7559,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3418⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4883 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z6430,Z1553,Z1553⟩,(R u113 Z2521 113),Z3680⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4028 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1015 u24 24) u28 28),(R Z5342 u84 84),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R u44 Z1836 44),(R (R Z6792 u64 64) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u39 Z2793 39)⟩,⟨⟨Z290,(R Z4680 u120 120),Z290,Z290⟩,⟨(R u93 Z1286 93),Z6018,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2056 u8 8),(R Z7444 u80 80),(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z533,(R (R Z4807 u8 8) u72 72),Z533,Z533⟩,⟨(R Z1462 u124 124),Z6272,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2319 109),(R (R Z7731 u28 28) u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3495⟩,⟨⟨(R Z720 u80 80),Z4915,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1593 93),(R Z6512 u28 28),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2554 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4115,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1117 u24 24),Z5474,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1868 u108 108),(R Z7073 u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z4746 u8 8) u72 72) u112 112),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1337,Z6080,Z1337,Z1337⟩,⟨Z2156,(R (R Z7485 u64 64) u80 80),Z2156,Z2156⟩,(R (R (R (R Z3311 u112 112) u120 120) u124 124) u127 127)⟩,⟨⟨Z555,(R (R Z4828 u8 8) u72 72),Z555,Z555⟩,⟨(R u93 Z1489 93),(R Z6336 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2336 45),Z3563⟩,⟨⟨Z780,Z4968,Z780,Z780⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6558,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2603 113),Z3830⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4247,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1146,Z5772,Z1146,Z1146⟩,⟨Z1948,Z7165,Z1948,Z1948⟩,Z2978⟩,⟨⟨Z478,(R (R Z4766 u8 8) u72 72),Z478,Z478⟩,⟨Z1357,Z6138,Z1357,Z1357⟩,⟨Z2230,Z7525,Z2230,Z2230⟩,Z3341⟩,⟨⟨Z576,(R (R Z4852 u8 8) u72 72),Z576,Z576⟩,⟨(R u29 Z1505 29),Z6384,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2497 49),Z3620⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5045,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1753,Z6610,Z1753,Z1753⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25947 ok25947)
