import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s39310 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 101166076067876) (lf 57349)) (node (lf 1302683) (lf 963875884313002048) (lf 1302683) (lf 1302683)) (node (lf 1400987) (lf 7896017198347805163550) (lf 1400987) (lf 1400987)) (node (lf 2089183) (lf 1130485979774369812) (lf 2089183) (lf 2089183))) (node (node (lf 13355835527) (lf 3293509) (lf 1153035864956862502) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 1008900884195442732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 139653010145376) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 16846323828) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938927759) (lf 3506557) (lf 96217938927759) (lf 96217938927759)) (node (lf 96218744414351) (lf 6641602569237720039448) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925323) (lf 8265006135112823734324) (lf 1925323) (lf 1925323)) (node (lf 16040960177) (lf 140749299908635) (lf 16040960177) (lf 16040960177))) (node (node (lf 7822230218758660702340) (lf 963857187447791646) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857884217955877012) (lf 7379472334386467536924) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364932) (lf 1130533257969762312) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 135805995245751) (lf 135249057988616) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1204359) (lf 3522845) (lf 129754184122416) (lf 1204359)) (node (lf 10551816850382935736334) (lf 10201727000) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559213) (lf 7896161313535881281566) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 936833944576983060) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110510650499205) (lf 3277145) (lf 1153035866970128452) (lf 110510650499205)) (node (lf 24741897609229) (lf 954863186225037366) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027664485213765386246) (lf 7379517379178834346028) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 197919140266056) (lf 1130512369127571492) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 97316510998665) (lf 109962102702152) (lf 97316510998665) (lf 97316510998665)) (node (lf 12953460911) (lf 7822230218754297856024) (lf 12953460911) (lf 12953460911)) (node (lf 14027415695) (lf 7896161326730020814902) (lf 14027415695) (lf 14027415695)) (node (lf 1153052362330144976) (lf 1130517868833275972) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 87421443301523) (lf 14228414548) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669479) (lf 7084369465202851627036) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951430) (lf 738675560435449868) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753999134904) (lf 114358605185036) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 4630618117) (lf 3375405) (lf 127556637229126) (lf 4630618117)) (node (lf 417827) (lf 819740903752515612) (lf 417827) (lf 417827)) (node (lf 8523341855) (lf 100067235512366) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 891797948437413910) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 85772107743256) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416071) (lf 8265105209906579554348) (lf 5436416071) (lf 5436416071)) (node (lf 893035) (lf 1130511269750145062) (lf 893035) (lf 893035))) (node (node (lf 14161191059) (lf 819744752580083736) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 7896107267041817853976) (lf 12282388627) (lf 12282388627)) (node (lf 1071978770662473870) (lf 9371900862525073948744) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16309182643) (lf 1130531063107223622) (lf 16309182643) (lf 16309182643))) (node (node (lf 6715326495144419672198) (lf 900827139401121836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 9371900838335818137628) (lf 35737953558553) (lf 35737953558553)) (node (lf 1558297153620230170) (lf 1062934733606715404) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 9445881521099734106334) (lf 7674638246268285353998) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1006706695) (lf 3211577) (lf 17181818990) (lf 1006706695)) (node (lf 1026919682631049378) (lf 11543904300) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1441187619047702584) (lf 117659958689846) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 13153894427) (lf 15906676901) (lf 15906676901))) (node (node (lf 702640716170477700) (lf 3195253) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 61026184060971) (lf 7379409281792660979736) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912455614661) (lf 8265006131814288850990) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718439) (lf 140748629696550) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516339626131) (lf 1008895937198424092) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740197) (lf 8264852999531353325596) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 16845438984) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 1130537660848177232) (lf 2023543) (lf 2023543))) (node (node (lf 3825410057) (lf 864790088998453300) (lf 3825410057) (lf 3825410057)) (node (lf 516139) (lf 6715389548831227346974) (lf 516139) (lf 516139)) (node (lf 15101305045) (lf 792718756098211854) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 135249863294996) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548871) (lf 3178773) (lf 135250937036836) (lf 548871)) (node (lf 10478020865789331144716) (lf 954873077803057219) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548349) (lf 7379517371482252951582) (lf 1548349) (lf 1548349)) (node (lf 6510338129) (lf 738675560972320788) (lf 6510338129) (lf 6510338129))) (node (node (lf 7305658333200028598407) (lf 3227975) (lf 1153030368069730352) (lf 7305658333200028598407)) (node (lf 7181017131) (lf 900815592649981998) (lf 7181017131) (lf 7181017131)) (node (lf 97926681115941660810297348) (lf 7379481350381815316524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 2097179) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671480971) (lf 3408255) (lf 10671480971) (lf 10671480971)) (node (lf 8781505959783715651750) (lf 7822194189957278826520) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436432397) (lf 9371846808334429126708) (lf 5436432397) (lf 5436432397)) (node (lf 17248936145) (lf 891813891691561016) (lf 17248936145) (lf 17248936145))) (node (node (lf 17044108140563) (lf 11544059948) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339772796951) (lf 9371720694350722990108) (lf 31339772796951) (lf 31339772796951)) (node (lf 9003002017000365523092) (lf 1130537656016338952) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001717) (lf 7674638242969750470664) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1335435) (lf 3490079) (lf 17181311024) (lf 1335435)) (node (lf 86441664369572064459407374) (lf 819738704729260056) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12684992669) (lf 9371909846634584522782) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 1130533258775068692) (lf 1876163) (lf 1876163))) (node (node (lf 7379382255801213173892) (lf 3473755) (lf 8560226107782356140102) (lf 7379382255801213173892)) (node (lf 26941055082509) (lf 954868683783176256) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503794375) (lf 9371765739143089799212) (lf 15503794375) (lf 15503794375)) (node (lf 15638257865) (lf 1130533259848810532) (lf 15638257865) (lf 15638257865))) (node (node (lf 792713258540826760) (lf 139647641436227) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11879686289) (lf 7084369463003828371480) (lf 11879686289) (lf 11879686289)) (node (lf 14966988943) (lf 9371909859828724056118) (lf 14966988943) (lf 14966988943)) (node (lf 1153052362061512880) (lf 1130533261996294212) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 100615985504407) (lf 15033720928) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642742935) (lf 8264961085922410414108) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553853078) (lf 792718755963994124) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2089211) (lf 17181016076) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 127557308317776) (lf 9463472261)) (node (lf 1466531) (lf 1008892088102420508) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 117659421818926) (lf 17114341567) (lf 17114341567)) (node (lf 7852630117) (lf 1071941933532561430) (lf 7852630117) (lf 7852630117))) (node (node (lf 1946263557) (lf 3228009) (lf 1946263557) (lf 1946263557)) (node (lf 130304812884133) (lf 6715317487938654404632) (lf 130304812884133) (lf 130304812884133)) (node (lf 4899528713) (lf 7084360467899201519662) (lf 4899528713) (lf 4899528713)) (node (lf 7315693613) (lf 1130517866820010022) (lf 7315693613) (lf 7315693613))) (node (node (lf 15944596496403) (lf 954846689523949592) (lf 15944596496403) (lf 15944596496403)) (node (lf 1482805) (lf 9371900836136794882072) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 138000520839195) (lf 14027399313) (lf 14027399313)) (node (lf 7852679221) (lf 1130534361642156102) (lf 7852679221) (lf 7852679221))) (node (node (lf 7896026205551489900678) (lf 963864884029186092) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107974297) (lf 94568603549726) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056413) (lf 1098963530625744908) (lf 2056413) (lf 2056413)) (node (lf 9408965512754617893054) (lf 8781587005880947834894) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1543626759) (lf 3473723) (lf 6789149506826970382372) (lf 1543626759)) (node (lf 1368103) (lf 12886081600) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 117660629778496) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003074085041038983332) (lf 13288824902) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 774704907479523460) (lf 3211639) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 25841409253391) (lf 9371657641756916432920) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614601) (lf 9371846805035894243374) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718383) (lf 891809493645049904) (lf 17114718383) (lf 17114718383))) (node (node (lf 99516339658901) (lf 774708756708950046) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447589) (lf 98966515908636) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704933445) (lf 1130494775062216712) (lf 5704933445) (lf 5704933445)) (node (lf 13798732086116386390102) (lf 1130534363923857512) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 101715094462601) (lf 963869282075697204) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564861) (lf 7895981169550786134046) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 1130512367651176462) (lf 6510338135) (lf 6510338135)) (node (lf 3350935) (lf 1153055654958497812) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3162391) (lf 130853024677926) (lf 548883)) (node (lf 846763051944411276) (lf 1144024264971190339) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 532541) (lf 7379562407478526738462) (lf 532541) (lf 532541)) (node (lf 140752589668560) (lf 792718756500865044) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1188989884648439812) (lf 3375437) (lf 9002947953457562779696) (lf 1188989884648439812)) (node (lf 15772000427) (lf 819754097892048948) (lf 15772000427) (lf 15772000427)) (node (lf 125908377182341) (lf 9371729710346070769708) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 1130494776941264932) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222791) (lf 100066497421366) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 6715398552731947221016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7315529741) (lf 9371954894725486215220) (lf 7315529741) (lf 7315529741)) (node (lf 15906709681) (lf 1130533261190987832) (lf 15906709681) (lf 15906709681))) (node (node (lf 47830836387863) (lf 12080930868) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508503) (lf 7379481341585722294300) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839151127) (lf 140754333794312) (lf 5839151127) (lf 5839151127)) (node (lf 17249001657) (lf 1153035862943596552) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 108864805060676) (lf 7158066364012550996100)) (node (lf 999886538786652302) (lf 963853892805378072) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592303) (lf 100067101294636) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 16845553686) (lf 1892547) (lf 1892547))) (node (node (lf 900803498022609028) (lf 3375457) (lf 1153055658985029712) (lf 900803498022609028)) (node (lf 90673421238059478307651620) (lf 954873081829687368) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430036103) (lf 8265006130714777223212) (lf 14430036103) (lf 14430036103)) (node (lf 1908937) (lf 1130537657895387172) (lf 1908937) (lf 1908937))) (node (node (lf 936845489248256136) (lf 10939990040) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3691421747) (lf 8264961083723387158552) (lf 3691421747) (lf 3691421747)) (node (lf 16040845511) (lf 9371846814931498893376) (lf 16040845511) (lf 16040845511)) (node (lf 7852679219) (lf 1130537660042870852) (lf 7852679219) (lf 7852679219))) (node (node (lf 118209782161559) (lf 17047249022) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 7896071240443822080028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272585) (lf 882790748511567884) (lf 6510272585) (lf 6510272585)) (node (lf 25502318652) (lf 91268994875406) (lf 25502318652) (lf 25502318652)))) (node (node (node (lf 10000375941) (lf 3244337) (lf 135253889826896) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 783713206245113886) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819226783) (lf 109963242962996) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 11007123492) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321394720907) (lf 3162479) (lf 86321394720907) (lf 86321394720907)) (node (lf 8707709976289488486564) (lf 7895909108658213191704) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120437257) (lf 7379517380278345973806) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307833233580) (lf 1130533259983028262) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46732801155093) (lf 1144003925751349272) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412517) (lf 86871887822876) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027399313) (lf 1130480481410842632) (lf 14027399313) (lf 14027399313)) (node (lf 16443662549) (lf 140754334302278) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759301653) (lf 819750800632234030) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639129) (lf 105563719991326) (lf 12416639129) (lf 12416639129)) (node (lf 2056415) (lf 140747891376140) (lf 2056415) (lf 2056415)) (node (lf 2105569) (lf 90169885884436) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 1153022670682914852) (lf 4764917767)) (node (lf 10847144907794593103878) (lf 15033565280) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620231151792) (lf 117661166649416) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274567) (lf 15570108443) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961448981879698046982) (lf 3449251) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 61026049777679) (lf 100065759117336) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 9371909855430677545006) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943791) (lf 1044931880975925296) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136316053) (lf 810734798842003486) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025301) (lf 116558702215196) (lf 134702591025301) (lf 134702591025301)) (node (lf 7852433429) (lf 882790748243132424) (lf 7852433429) (lf 7852433429)) (node (lf 16577880247) (lf 1130537662861443182) (lf 16577880247) (lf 16577880247))) (node (node (lf 101165338640532) (lf 864791194952532022) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056381) (lf 7084333437505344225310) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 1130531059349127182) (lf 6376054815) (lf 6376054815)) (node (lf 3211529) (lf 127553416003606) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 107763951239216) (lf 1204357)) (node (lf 8117414155484147122316) (lf 1144031964036055126) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094009373) (lf 9371810767442782191646) (lf 4094009373) (lf 4094009373)) (node (lf 827459) (lf 882790749048438804) (lf 827459) (lf 827459))) (node (node (lf 84122371432583) (lf 3375445) (lf 1153055656837546032) (lf 84122371432583)) (node (lf 1417261) (lf 1008905282241953844) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 7896017206044386557996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621353597059760200) (lf 1130504672546062372) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 97316511015053) (lf 1597584) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751783085) (lf 7895990173451506008088) (lf 106114751783085) (lf 106114751783085)) (node (lf 1495254455284219916) (lf 8265006136212335362102) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 17248886993) (lf 1130538758749208632) (lf 17248886993) (lf 17248886993))) (node (node (lf 47830836371463) (lf 13087801408) (lf 47830836371463) (lf 47830836371463)) (node (lf 93694038668630720082395158) (lf 9371729701549977747484) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 698140415009931276) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443580601) (lf 90169349013516) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 134153572876356) (lf 2483101701)) (node (lf 1335331) (lf 10470162460) (lf 1335331) (lf 1335331)) (node (lf 4228309023) (lf 117659287601196) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 792718756635082774) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 3539297) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292621) (lf 1144030863249358932) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453701) (lf 9371846803936382615596) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 792724804284579878) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 783709901133471768) (lf 3422724115) (lf 3422724115)) (node (lf 92487031301390908245950482) (lf 7896071238244798824472) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999913480043151502) (lf 8265105220901695832128) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16443662547) (lf 140754334285892) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488007) (lf 810742501865848876) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 7896107269240841109532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510256153) (lf 936833944040112140) (lf 6510256153) (lf 6510256153)) (node (lf 1720444884563640382) (lf 135249460641806) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 17181769832) (lf 13221666949)) (node (lf 125906229502117) (lf 900806796556959774) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 139650057355316) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 11812429872) (lf 15638241477) (lf 15638241477))) (node (node (lf 95117487743109) (lf 3309935) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709976289488437388) (lf 6346391613663047041048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047094345) (lf 9371765740242601426990) (lf 7047094345) (lf 7047094345)) (node (lf 1648378493627318318) (lf 1130537658029604902) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 83418980840614172431630340) (lf 10469531676) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 7084261378811794538524) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 1130484879457419272) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 1130533262801600592) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825410071) (lf 900815587818102830) (lf 3825410071) (lf 3825410071)) (node (lf 12953526425) (lf 123155906297886) (lf 12953526425) (lf 12953526425)) (node (lf 1728667) (lf 738675560569667598) (lf 1728667) (lf 1728667)) (node (lf 3187075) (lf 108861583835156) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 1153018272770555942) (lf 11208302727)) (node (lf 819750800901554310) (lf 819749699845537836) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 581699) (lf 123159530176596) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 16846258284) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956875) (lf 3391869) (lf 9731956875) (lf 9731956875)) (node (lf 97318524510351) (lf 117657945423896) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044945627757707400) (lf 8264961099116549947444) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17114718383) (lf 1071953478740197424) (lf 17114718383) (lf 17114718383))) (node (node (lf 117110136283269) (lf 864777994370547742) (lf 117110136283269) (lf 117110136283269)) (node (lf 6936804533563976614036) (lf 6420241642551826022428) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 936833943771676680) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 1153002877594271752) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 1144014369366499382) (lf 1269787) (lf 1269787)) (node (lf 2056383) (lf 8264925058224903012382) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 1130534357884059662) (lf 15101321375) (lf 15101321375)) (node (lf 3326217) (lf 1153018271696814102) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3244303) (lf 107763145932836) (lf 90117)) (node (lf 1269907) (lf 963875879145463872) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 8264952079822667284510) (lf 2056363) (lf 2056363)) (node (lf 1826975) (lf 9932333076) (lf 1826975) (lf 1826975))) (node (node (lf 11208417415) (lf 3342661) (lf 1153052357631524902) (lf 11208417415)) (node (lf 1400875) (lf 1144008873016803372) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 6641611587432091074604) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 16509747227) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671497359) (lf 3539325) (lf 10671497359) (lf 10671497359)) (node (lf 131403384971407) (lf 6715389545532692463640) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663115) (lf 9371810779537410097204) (lf 1663115) (lf 1663115)) (node (lf 17248936169) (lf 140754334122032) (lf 17248936169) (lf 17248936169))) (node (node (lf 7822230220957683957892) (lf 1008895937332641822) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424645268) (lf 7822194192156302082076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 990909030104334484) (lf 1071941932593037320) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310323383) (lf 17180983304) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1335431) (lf 3359007) (lf 130853695766576) (lf 1335431)) (node (lf 10551960965571011592206) (lf 774702708455473176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559197) (lf 8265096195010743402526) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 1130517865612050452) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370117) (lf 3293529) (lf 1153051260133146692) (lf 110511187370117)) (node (lf 59926403964965) (lf 1008906381753581622) (lf 59926403964965) (lf 59926403964965)) (node (lf 12027736542807803314182) (lf 7822239236948668891180) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 197919140249672) (lf 1044925283906158628) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 114908697043081) (lf 116559172468820) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879702673) (lf 7896017195049270280216) (lf 11879702673) (lf 11879702673)) (node (lf 14966988999) (lf 8265096208204882935862) (lf 14966988999) (lf 14966988999)) (node (lf 1153052362330144944) (lf 1044942876092203076) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 100615582834835) (lf 14227767363) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669463) (lf 7379517370382741323804) (lf 135802102669463) (lf 135802102669463)) (node (lf 999917328870719638) (lf 1130493675819008012) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135256306679992) (lf 127552744914956) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 2483200005) (lf 3391789) (lf 134153707094086) (lf 2483200005)) (node (lf 1351843) (lf 864776900026302492) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 105564793733166) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 1130512368188047382) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3342691) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 6346382606463792283672) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874311) (lf 9371909854331165917228) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742765) (lf 891803996086911014) (lf 7315742765) (lf 7315742765))) (node (node (lf 12013723795) (lf 819738699561877528) (lf 12013723795) (lf 12013723795)) (node (lf 16308953267) (lf 9371846792941266337816) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 9371909869724328706120) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 1062958374113345606) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7895918115861830975622) (lf 954857684640038947) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953542169) (lf 8265105201110486532124) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 1130533258238197772) (lf 1827037) (lf 1827037)) (node (lf 9445881521099734106302) (lf 1153018271159943182) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1543577607) (lf 3277113) (lf 135256305746036) (lf 1543577607)) (node (lf 1026915284114751620) (lf 11678122030) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187619047702576) (lf 123157516910646) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547845) (lf 13154607172) (lf 16443547845) (lf 16443547845))) (node (node (lf 774698310208405636) (lf 3277173) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189316623) (lf 7822131139562495524888) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147973) (lf 9371810776238875213870) (lf 128106595147973) (lf 128106595147973)) (node (lf 1958119) (lf 1130504673351368752) (lf 1958119) (lf 1958119))) (node (node (lf 117108525670547) (lf 10603487262) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740181) (lf 9371657643955939688476) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309182611) (lf 738675560167014408) (lf 16309182611) (lf 16309182611)) (node (lf 69826975260727) (lf 1130538760359821392) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10330428896601853558792) (lf 900818892459933748) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516123) (lf 7084324430306089467934) (lf 516123) (lf 516123)) (node (lf 15101304989) (lf 882790748645785614) (lf 15101304989) (lf 15101304989)) (node (lf 3285391) (lf 17181081620) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3195157) (lf 17181212708) (lf 155659)) (node (lf 1279055281468424212) (lf 954873085252239432) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362575925) (lf 7896026205547059920926) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818512) (lf 1130493676355878932) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1122313) (lf 3260743) (lf 8560226095687728234544) (lf 1122313)) (node (lf 7181033515) (lf 954858788178526254) (lf 7181033515) (lf 7181033515)) (node (lf 125908377215173) (lf 7822203208151649861676) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 2097307) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222795) (lf 3441023) (lf 11745222795) (lf 11745222795)) (node (lf 8781442908838841073806) (lf 7895981166252251250712) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7315480589) (lf 7896161325630509187124) (lf 7315480589) (lf 7315480589)) (node (lf 17248936113) (lf 1130512370469748792) (lf 17248936113) (lf 17248936113))) (node (node (lf 30238247673875) (lf 13087637548) (lf 30238247673875) (lf 30238247673875)) (node (lf 65424767508531) (lf 6641611578635998052380) (lf 65424767508531) (lf 65424767508531)) (node (lf 1098999269653250196) (lf 1107970729612066824) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577896681) (lf 1153018270757289992) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1597579) (lf 3522847) (lf 114361557975096) (lf 1597579)) (node (lf 105014031999119) (lf 864774701003046936) (lf 105014031999119) (lf 105014031999119)) (node (lf 864795044384964764) (lf 9371954882630858309662) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1876131) (lf 1071941933398343700) (lf 1876131) (lf 1876131))) (node (node (lf 900799099506311300) (lf 3490139) (lf 1153035867104346182) (lf 900799099506311300)) (node (lf 59926672416805) (lf 963875883037933632) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512007) (lf 7379562415175108132908) (lf 13490512007) (lf 13490512007)) (node (lf 1908965) (lf 1071946881670430756) (lf 1908965) (lf 1908965))) (node (node (lf 936828446616682632) (lf 734172511369134104) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953460881) (lf 7379517368183718068248) (lf 12953460881) (lf 12953460881)) (node (lf 16040730767) (lf 9371954895824997842998) (lf 16040730767) (lf 16040730767)) (node (lf 1153051262549885104) (lf 1071964473856475204) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 118208171548823) (lf 15033172035) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505322647) (lf 9371765730346996776988) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798001593970114710) (lf 1130500272888872972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056435) (lf 7231952416195958210572) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000343173) (lf 3506479) (lf 129756331606096) (lf 10000343173)) (node (lf 1351717) (lf 1144000076923781148) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 123156980039726) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 1098963531296833558) (lf 7315693637) (lf 7315693637))) (node (node (lf 3020005381) (lf 3260777) (lf 3020005381) (lf 3020005381)) (node (lf 130303739076749) (lf 7084252369413516525592) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 8264952088618760306734) (lf 57729259986953) (lf 57729259986953)) (node (lf 892973) (lf 1044926383417786406) (lf 892973) (lf 892973))) (node (node (lf 15944596496389) (lf 963859940656201752) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339638579237) (lf 8265105198911463276568) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843409) (lf 138004682096667) (lf 1843409) (lf 1843409)) (node (lf 7852564533) (lf 1098987171132375110) (lf 7852564533) (lf 7852564533))) (node (node (lf 7896026205551422750854) (lf 1144008874291871788) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 95668115193886) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 1130537656284774412) (lf 1810587) (lf 1810587)) (node (lf 2105599) (lf 1153035863346249742) (lf 2105599) (lf 2105599)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 8781397866791225835556) (lf 2617368583)) (node (lf 30239724199943) (lf 13422952520) (lf 30239724199943) (lf 30239724199943)) (node (lf 869299194305118384) (lf 123158187999296) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 16845946950) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 61026049810471) (lf 94568200896536) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147913) (lf 7896161322331974303790) (lf 128106595147913) (lf 128106595147913)) (node (lf 1958063) (lf 1130512369932877872) (lf 1958063) (lf 1958063))) (node (node (lf 117108525703317) (lf 774706001822973982) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916265447573) (lf 100066027552796) (lf 103916265447573) (lf 103916265447573)) (node (lf 7852433491) (lf 1130500272620437512) (lf 7852433491) (lf 7852433491)) (node (lf 13798700558169410289718) (lf 1071986464089030764) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 101715094446217) (lf 1008905279020367907) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548467) (lf 8264916051025648255006) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 936833944174329870) (lf 8523620447) (lf 8523620447)) (node (lf 3514795) (lf 101165136543766) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211543) (lf 135251071254566) (lf 77978150488493595035746308)) (node (lf 990878240020267148) (lf 963886874261880899) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074925) (lf 7822284265248361283614) (lf 4094074925) (lf 4094074925)) (node (lf 140752589652176) (lf 1130500273425743892) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9740205143286557491204) (lf 3457357) (lf 9076734929752535203888) (lf 9740205143286557491204)) (node (lf 11745452171) (lf 864790094165835828) (lf 11745452171) (lf 11745452171)) (node (lf 1026937276696404162) (lf 7084360466799689891884) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15503777959) (lf 792723704772952100) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745353871) (lf 83572547936280) (lf 11745353871) (lf 11745353871)) (node (lf 1450033) (lf 7084333434206809341976) (lf 1450033) (lf 1450033)) (node (lf 7315431437) (lf 7379562420672666271798) (lf 7315431437) (lf 7315431437)) (node (lf 17248919761) (lf 1071957876786708536) (lf 17248919761) (lf 17248919761))) (node (node (lf 47832447000599) (lf 12215148598) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633258023) (lf 7822203199355556839452) (lf 65424633258023) (lf 65424633258023)) (node (lf 7986667591) (lf 698136016963354636) (lf 7986667591) (lf 7986667591)) (node (lf 16577798329) (lf 1153051256106614792) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1089541) (lf 3309861) (lf 114362363281476) (lf 1089541)) (node (lf 999903581552459926) (lf 1008889889079164952) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 105564659515436) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 738675561106538518) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 3408225) (lf 1153055660864077932) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 963880281084444744) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15503777927) (lf 9371810775139363586092) (lf 15503777927) (lf 15503777927)) (node (lf 1925227) (lf 1107975678689460260) (lf 1925227) (lf 1925227))) (node (node (lf 936845489248239752) (lf 13087473688) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3557187603) (lf 9371765728147973521432) (lf 3557187603) (lf 3557187603)) (node (lf 14966907023) (lf 7896161332227578953792) (lf 14966907023) (lf 14966907023)) (node (lf 7986896947) (lf 1107993270875504708) (lf 7986896947) (lf 7986896947))) (node (node (lf 100615985488019) (lf 783720904101576748) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 8265006121918684200988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272537) (lf 1130511268005314572) (lf 6510272537) (lf 6510272537)) (node (lf 25502253116) (lf 96766553096206) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 11074117765) (lf 3309873) (lf 17181573200) (lf 11074117765)) (node (lf 10773348927598900822020) (lf 810734804009386014) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325167) (lf 116560312827956) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 16845668388) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743115) (lf 3211631) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707655931444491223180) (lf 8264843990133075312664) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047028805) (lf 7822239238048180518958) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 1071947981182058534) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 1143997876692082712) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412501) (lf 6346391615862070296604) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 698136016694919176) (lf 1728595) (lf 1728595)) (node (lf 16443662517) (lf 1044949473161969744) (lf 16443662517) (lf 16443662517))) (node (node (lf 1677910037) (lf 864786790262095907) (lf 1677910037) (lf 1677910037)) (node (lf 106115288703129) (lf 109961766567966) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 698140415144149006) (lf 1826971) (lf 1826971)) (node (lf 2105537) (lf 96766955749396) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 1153029267752779812) (lf 4765048839)) (node (lf 10847144912192639614982) (lf 17046831230) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1153027620231119024) (lf 123158724870216) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274535) (lf 15570526312) (lf 7047274535) (lf 7047274535))) (node (node (lf 1215997189164187654) (lf 3187075) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 91276186993368266130636814) (lf 105563317338136) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107132035209) (lf 9371954891426951331886) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114718439) (lf 1130531061630828592) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516339626117) (lf 819744752982736926) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996881045) (lf 117658213859356) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 1130511267736879112) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783975) (lf 140754334679156) (lf 17114783975) (lf 17114783975))) (node (node (lf 828746454143238280) (lf 900819985864613942) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 7379481342685233922078) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 1062934733740933134) (lf 8523603999) (lf 8523603999)) (node (lf 3227913) (lf 135249997512726) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 108863462883376) (lf 1335429)) (node (lf 1302559) (lf 1144031961552699459) (lf 1302559) (lf 1302559)) (node (lf 499757) (lf 7822320294045380313118) (lf 499757) (lf 499757)) (node (lf 843843) (lf 1130511268542185492) (lf 843843) (lf 843843))) (node (node (lf 110510650499207) (lf 3424597) (lf 1153056756349190192) (lf 110510650499207)) (node (lf 26941055131685) (lf 1144013271063314484) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026937276495052932) (lf 8264952087519248678956) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 197919140266084) (lf 882795697320525860) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 114908697059469) (lf 94567664214060) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318524526737) (lf 9371729699350954491928) (lf 97318524526737) (lf 97318524526737)) (node (lf 1495254454881517580) (lf 9371810780636921724982) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 17248886961) (lf 891820488761327684) (lf 17248886961) (lf 17248886961))) (node (node (lf 47832447049751) (lf 13423108168) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 7379508363183486566428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164807) (lf 1130485979237498892) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248886969) (lf 91268860657676) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 135253084520516) (lf 4630585349)) (node (lf 303139) (lf 774704907478728732) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 123156845821996) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 1130500273559961622) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3162467) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 1144031962760986710) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899528773) (lf 7896161321232462676012) (lf 4899528773) (lf 4899528773)) (node (lf 16040943787) (lf 1130500274633703462) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422740499) (lf 783715955561054232) (lf 3422740499) (lf 3422740499)) (node (lf 12282405043) (lf 8265006119719660945432) (lf 12282405043) (lf 12282405043)) (node (lf 1071971074081079438) (lf 9371909865326282195008) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16443662515) (lf 936857584546742342) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532423) (lf 810742495423397932) (lf 118208171532423) (lf 118208171532423)) (node (lf 1515577) (lf 9371846795140289593372) (lf 1515577) (lf 1515577)) (node (lf 6510157849) (lf 1130517865075179532) (lf 6510157849) (lf 6510157849)) (node (lf 1720444884563509310) (lf 17181032462) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 135255768875116) (lf 13221798021)) (node (lf 125905692565637) (lf 954849992085504030) (lf 125905692565637) (lf 125905692565637)) (node (lf 35738356228145) (lf 105565330604086) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638241445) (lf 16845766704) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293082253) (lf 3342703) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 6420178589958019465240) (lf 1433647) (lf 1433647)) (node (lf 5436416009) (lf 7379562416274619760686) (lf 5436416009) (lf 5436416009)) (node (lf 17114718443) (lf 1107976778201088038) (lf 17114718443) (lf 17114718443))) (node (node (lf 86321931657363) (lf 783715955829489692) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864341) (lf 7379409283991684235292) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 1130485978969063432) (lf 16309199059) (lf 16309199059)) (node (lf 16443416757) (lf 1071971070926241872) (lf 16443416757) (lf 16443416757))) (node (node (lf 31337759285257) (lf 1008901984982138926) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495992472) (lf 139648580960286) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056395) (lf 1130493675953225742) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 114359142055956) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 1153029267886997542) (lf 13355786375)) (node (lf 1035927981531652258) (lf 864785696119324716) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 614467) (lf 139652204838996) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 15973179502) (lf 7986798663) (lf 7986798663))) (node (node (lf 87420906365063) (lf 3416479) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318524477583) (lf 123155503644696) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044949476249747592) (lf 9371765743541136310324) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960233) (lf 1130534360165761072) (lf 16040960233) (lf 16040960233))) (node (node (lf 6641530511650192507012) (lf 900806791725080606) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759972) (lf 6641602571436743295004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 1130517864806744072) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781943) (lf 1153003977105915912) (lf 16577781943) (lf 16577781943))) (node (node (lf 237595) (lf 900825483422752832) (lf 237595) (lf 237595)) (node (lf 1466539) (lf 9371729702649489375262) (lf 1466539) (lf 1466539)) (node (lf 1827031) (lf 1130537656418992142) (lf 1827031) (lf 1827031)) (node (lf 3195149) (lf 1153035863883120662) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548869) (lf 3293455) (lf 114360215797796) (lf 548869)) (node (lf 1269899) (lf 1144019869408149568) (lf 1269899) (lf 1269899)) (node (lf 2056347) (lf 9371756724247253647390) (lf 2056347) (lf 2056347)) (node (lf 17114587295) (lf 10403086356) (lf 17114587295) (lf 17114587295))) (node (node (lf 13355901063) (lf 3162439) (lf 7674728336952530599984) (lf 13355901063)) (node (lf 3154485291) (lf 819750799357165614) (lf 3154485291) (lf 3154485291)) (node (lf 1728707) (lf 6715398563727063498796) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 16510050422) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745239183) (lf 3359103) (lf 11745239183) (lf 11745239183)) (node (lf 131403384938639) (lf 7084324427007554584600) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436432453) (lf 7822320306140008218676) (lf 5436432453) (lf 5436432453)) (node (lf 16040927441) (lf 882806692436803640) (lf 16040927441) (lf 16040927441))) (node (node (lf 7822230220957885309060) (lf 1144003926154002462) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1499191) (lf 7895981168451274506268) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 1130534357481406472) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310192311) (lf 1153011673687425032) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1597575) (lf 3408159) (lf 134152230699056) (lf 1597575)) (node (lf 10551960982613777399830) (lf 783709907710230552) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 9371900839435329765406) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 1044920335634071572) (lf 1925349) (lf 1925349))) (node (node (lf 110511187435657) (lf 3359067) (lf 1153052359644790852) (lf 110511187435657)) (node (lf 59926403964941) (lf 1144014370574942262) (lf 59926403964941) (lf 59926403964941)) (node (lf 98531217821732469624815622) (lf 7896026213243641315372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908967) (lf 1130531060825522212) (lf 1908967) (lf 1908967))) (node (node (lf 114910844559501) (lf 116557896908867) (lf 114910844559501) (lf 114910844559501)) (node (lf 106114751766673) (lf 8264952076524132401176) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040730823) (lf 9371900852629469298742) (lf 16040730823) (lf 16040730823)) (node (lf 1071986469257216176) (lf 1130531062973005892) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 118207768879251) (lf 14228676692) (lf 118207768879251) (lf 118207768879251)) (node (lf 100617327796375) (lf 7822239228152575868956) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 747682759690207244) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753999036600) (lf 129751768203276) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 135253218738246) (lf 4630683653)) (node (lf 1368227) (lf 900805697045331996) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 109962840309806) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 936833944711200790) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957888523) (lf 3178857) (lf 24740957888523) (lf 24740957888523)) (node (lf 103915728511117) (lf 6420169582758764707864) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120453641) (lf 9371954890327439704108) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742765) (lf 1130512369261789222) (lf 7315742765) (lf 7315742765))) (node (node (lf 7748434236364146507923) (lf 864774695835664408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308920467) (lf 7896161310237346398232) (lf 16308920467) (lf 16308920467)) (node (lf 6510223433) (lf 8265105231896812109908) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 1130533262130511942) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551489900690) (lf 954857684640227372) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1405154423445291032) (lf 9371909845535072895004) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810643) (lf 1071941932861472780) (lf 1810643) (lf 1810643)) (node (lf 9445881521099733975230) (lf 7674728318260832927758) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 17181868148) (lf 2617319431)) (node (lf 1026919682161262724) (lf 12080775220) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1441187619047669808) (lf 109964048269376) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443547813) (lf 16845930564) (lf 16443547813) (lf 16443547813))) (node (node (lf 774704907479523466) (lf 3309941) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 61026184060967) (lf 7895918115857467949080) (lf 61026184060967) (lf 61026184060967)) (node (lf 110514274869385) (lf 7822320302841473335342) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911023) (lf 882802294390292528) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136283283) (lf 10940039198) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 94568469331996) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929188018558074372242) (lf 1130493675550572552) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975162423) (lf 1130533264412213352) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 84122774184073) (lf 900818886352986164) (lf 84122774184073) (lf 84122774184073)) (node (lf 417835) (lf 7379472335485979164702) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 1130511268139532302) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 7674638249566820237332) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548875) (lf 3277077) (lf 96768163708966) (lf 548875)) (node (lf 1279055281468424204) (lf 963880277192015939) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4362575917) (lf 8264961087021922041886) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095056) (lf 747682760227078164) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1188963496369373188) (lf 3293511) (lf 8707800048277673082928) (lf 1188963496369373188)) (node (lf 11745468587) (lf 1008901983707070510) (lf 11745468587) (lf 11745468587)) (node (lf 117111478853765) (lf 7895990184446622285868) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 2097403) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911367) (lf 3506559) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715651726) (lf 9371720692151699734552) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7315529797) (lf 8265096207105371308084) (lf 7315529797) (lf 7315529797)) (node (lf 17248919785) (lf 936849887965347896) (lf 17248919785) (lf 17248919785))) (node (node (lf 17044108140551) (lf 11678277678) (lf 17044108140551) (lf 17044108140551)) (node (lf 31339772698647) (lf 6715398554930970476572) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1130538755527983112) (lf 1761367) (lf 1761367)) (node (lf 16577896633) (lf 1153029265873731592) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1335443) (lf 3178789) (lf 135252279214136) (lf 1335443)) (node (lf 122606218043535) (lf 900803498022076440) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 95669054717996) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 1130537656821645332) (lf 1925351) (lf 1925351))) (node (node (lf 900803497552822404) (lf 3539291) (lf 1153051260267364422) (lf 900803497552822404)) (node (lf 59926672416781) (lf 1008911879311720512) (lf 59926672416781) (lf 59926672416781)) (node (lf 118210990497927) (lf 7822284272944942678060) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241481) (lf 1130534359360454692) (lf 15638241481) (lf 15638241481))) (node (node (lf 7674638247921714299016) (lf 734173610880778264) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 864788446912544912) (lf 7822239225953552613400) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040681671) (lf 7822320312737077985344) (lf 16040681671) (lf 16040681671)) (node (lf 7986913395) (lf 1130534361507938372) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615582834823) (lf 17046986878) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968320663) (lf 7379562406379015110684) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272597) (lf 828747552983023628) (lf 6510272597) (lf 6510272597)) (node (lf 2056427) (lf 1153022669072302092) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074084997) (lf 3178801) (lf 130855843250256) (lf 11074084997)) (node (lf 10773132750418740527108) (lf 10604380190) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292319) (lf 139649654702126) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 1130537656955863062) (lf 7315693605) (lf 7315693605))) (node (node (lf 3020136461) (lf 3309929) (lf 3020136461) (lf 3020136461)) (node (lf 130304812884109) (lf 7379400274593406222360) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436416069) (lf 9371756733043346669614) (lf 5436416069) (lf 5436416069)) (node (lf 15906726061) (lf 1130531060959739942) (lf 15906726061) (lf 15906726061))) (node (node (lf 29139004497941) (lf 963853888912908312) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579221) (lf 9371909843336049639448) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101206673) (lf 138005219033115) (lf 15101206673) (lf 15101206673)) (node (lf 7852433461) (lf 1130537660177088582) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253401) (lf 1144008871808360492) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 98966650126366) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827027) (lf 1107970729880502284) (lf 1827027) (lf 1827027)) (node (lf 17249067201) (lf 1153052356020912142) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 1153012775078117412) (lf 4764852231)) (node (lf 56628540203047) (lf 14228258900) (lf 56628540203047) (lf 56628540203047)) (node (lf 9445602264933595545776) (lf 139650862661696) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449944167) (lf 13959913552) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603750411) (lf 3277175) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026049810447) (lf 95667712540696) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035269) (lf 8265096203806836424750) (lf 128107132035269) (lf 128107132035269)) (node (lf 17114718443) (lf 936845489918836784) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516071190661) (lf 783715955963707422) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 105563585773596) (lf 101716973625493) (lf 101716973625493)) (node (lf 7852433477) (lf 828747552714588168) (lf 7852433477) (lf 7852433477)) (node (lf 17114783987) (lf 1130534364192292972) (lf 17114783987) (lf 17114783987))) (node (node (lf 828746454143238280) (lf 1144013272338382900) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 9371720695450234617886) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 1130517865209397262) (lf 6510338079) (lf 6510338079)) (node (lf 3547567) (lf 107762206408726) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3326231) (lf 17181229094) (lf 1106053)) (node (lf 990895282651873428) (lf 963886881576763476) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074909) (lf 7896071241543333707806) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 828747553519894548) (lf 843877) (lf 843877))) (node (node (lf 1188989885655097350) (lf 3490125) (lf 1153035865627951152) (lf 1188989885655097350)) (node (lf 15772016811) (lf 900818891184865332) (lf 15772016811) (lf 15772016811)) (node (lf 954873085387358340) (lf 7379508371979579588652) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870068535266164902) (lf 1130500274499485732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6420178585566483398790) (lf 86871082819614) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416622125) (lf 7379481339386699038744) (lf 35737416622125) (lf 35737416622125)) (node (lf 1495254455284219972) (lf 7822284278442500816950) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 17248919729) (lf 1130534360702631992) (lf 17248919729) (lf 17248919729))) (node (node (lf 30238650327059) (lf 13087719478) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633258007) (lf 7895990175650529263644) (lf 65424633258007) (lf 65424633258007)) (node (lf 5839052823) (lf 698139315498287116) (lf 5839052823) (lf 5839052823)) (node (lf 17248985321) (lf 1153052355618258952) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 872488965) (lf 3326245) (lf 127556503011396) (lf 872488965)) (node (lf 999903581552459918) (lf 1143997877900525592) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523358271) (lf 109962706092076) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 1130493676490096662) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3490145) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 1144024266179592264) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486466154191170060422) (lf 7822320301741961707564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 1130538757407031332) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 774708756306296856) (lf 1204243) (lf 1204243)) (node (lf 7717953587) (lf 7379562404179991855128) (lf 7717953587) (lf 7717953587)) (node (lf 16040648847) (lf 8265096213702441074752) (lf 16040648847) (lf 16040648847)) (node (lf 13651122103080490516530) (lf 1130538759554515012) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 118208171532435) (lf 783720897659125804) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 9371810766343270563868) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839069209) (lf 891797947766325260) (lf 5839069209) (lf 5839069209)) (node (lf 208914994790460) (lf 114358739402766) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 13221601413) (lf 3195187) (lf 134155988795496) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 819742003264143390) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 117659824472116) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 11141341222) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049483) (lf 3244399) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709976289488486540) (lf 9371648634557661675544) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 4899512329) (lf 7896026214343152943150) (lf 4899512329) (lf 4899512329)) (node (lf 69826438324271) (lf 1130534359494672422) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 83417800140907063963435012) (lf 734173611149213724) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538930286629) (lf 6420178592157042720796) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839167571) (lf 1130481580922486792) (lf 5839167571) (lf 5839167571)) (node (lf 134706483601589) (lf 1130531063778312272) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 31337759301641) (lf 900815587817930787) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526453) (lf 116558836432926) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 10403037198) (lf 1728715) (lf 1728715)) (node (lf 17248821441) (lf 101165002326036) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 1153030367264423972) (lf 9597689991)) (node (lf 100617059360903) (lf 783720902826508332) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620096901296) (lf 139651399532616) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7986864231) (lf 16846225512) (lf 7986864231) (lf 7986864231))) (node (node (lf 87420906365067) (lf 3219847) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957943850287122169894) (lf 109961363914776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044949476249747652) (lf 7084369478396991160372) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 140203773452463) (lf 1062946279485440048) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525670533) (lf 819741998096760862) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702859460757) (lf 123155772080156) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308434414017740820) (lf 891797947497889800) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783959) (lf 76974940848136) (lf 17114783959) (lf 17114783959))) (node (node (lf 101165338640520) (lf 963870381587324982) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564843) (lf 7822203200455068467230) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 1130533258372415502) (lf 15101321431) (lf 15101321431)) (node (lf 3260681) (lf 17181098006) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 114361021104176) (lf 1597573)) (node (lf 34636696838159) (lf 702645114417414168) (lf 34636696838159) (lf 34636696838159)) (node (lf 499741) (lf 7896107270340352737310) (lf 499741) (lf 499741)) (node (lf 843811) (lf 891797948303196180) (lf 843811) (lf 843811))) (node (node (lf 110511187370119) (lf 3178841) (lf 1153035866164822072) (lf 110511187370119)) (node (lf 26941055131661) (lf 864791193677463606) (lf 26941055131661) (lf 26941055131661)) (node (lf 1630279) (lf 9371756731943835041836) (lf 1630279) (lf 1630279)) (node (lf 1621353597059760200) (lf 1130511269615927332) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 97316511015049) (lf 95668451541038) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879702701) (lf 7084360455804573614104) (lf 11879702701) (lf 11879702701)) (node (lf 14027415751) (lf 7896107283534492270646) (lf 14027415751) (lf 14027415751)) (node (lf 15638077617) (lf 1130512371275055172) (lf 15638077617) (lf 15638077617))) (node (node (lf 84023517438318590189256710) (lf 13422362691) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730989123407855638) (lf 7896017197248293535772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 10403020812) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999134952) (lf 96766418878476) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 17181474884) (lf 1409392645)) (node (lf 319523) (lf 783712106733486108) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 139649520484396) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 882790749182656534) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3195235) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125925) (lf 1144037460319125600) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259987013) (lf 8265096202707324796972) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 1130504672680280102) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 810737553325326360) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 9371810764144247308312) (lf 12148170899) (lf 12148170899)) (node (lf 1071978771065159822) (lf 9371954901322555981888) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16577880275) (lf 1130517868967493702) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782210711) (lf 819749701120606252) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558581) (lf 7896161312436369653788) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549285556453179416) (lf 1044920335097200652) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 1720444884026638398) (lf 7674593210272011567118) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 7231862348606289805445) (lf 3408183) (lf 17181802604) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 963857191340261406) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208975238779568176) (lf 109963377180726) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443613413) (lf 12349300792) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049477) (lf 3482023) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941189349415) (lf 6715326495137909162008) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874249) (lf 7822284274044454305838) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958123) (lf 1130538757541249062) (lf 1958123) (lf 1958123))) (node (node (lf 99516071190675) (lf 810737553593761820) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987297813) (lf 7822131141761518780444) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 9127026696) (lf 14295916691) (lf 14295916691)) (node (lf 134705544077493) (lf 1130534362313244752) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1677893641) (lf 1144009973803499566) (lf 1677893641) (lf 1677893641)) (node (lf 516157) (lf 6420241643651337650206) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 747682759824424974) (lf 1663131) (lf 1663131)) (node (lf 3219847) (lf 127553281785876) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 1153030367398641702) (lf 10134610055)) (node (lf 1035923583015338118) (lf 900814493138354220) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 680003) (lf 123159664394326) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 16846274670) (lf 7986798631) (lf 7986798631))) (node (node (lf 96216999387271) (lf 3441021) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403519221927) (lf 139648178307096) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044949476249731208) (lf 7379562419573154644020) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 17248936173) (lf 1130537658700693552) (lf 17248936173) (lf 17248936173))) (node (node (lf 7822122132367603810436) (lf 954849988058832926) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424759956) (lf 6715389547731715719196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 1044920334828765192) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 96766150443016) (lf 16577650871) (lf 16577650871))) (node (node (lf 253979) (lf 954868679756505152) (lf 253979) (lf 253979)) (node (lf 1466523) (lf 7084360459103108497438) (lf 1466523) (lf 1466523)) (node (lf 17114587351) (lf 1107970730014720014) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 91270471270436) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155655) (lf 3326223) (lf 134151425392676) (lf 155655)) (node (lf 1286173) (lf 1144019866924638272) (lf 1286173) (lf 1286173)) (node (lf 9224227824150015983770) (lf 7084369466302363254814) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 16845537300) (lf 1843297) (lf 1843297))) (node (node (lf 13356032135) (lf 3211591) (lf 1153029268558086192) (lf 13356032135)) (node (lf 3020251147) (lf 864786795630952494) (lf 3020251147) (lf 3020251147)) (node (lf 1613893) (lf 7084333445201925619756) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 16846340214) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911371) (lf 3383707) (lf 96217938911371) (lf 96217938911371)) (node (lf 7010555477762724118670) (lf 7379472332187444281368) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7315529803) (lf 7896107282434980642868) (lf 7315529803) (lf 7315529803)) (node (lf 16040927409) (lf 1130511270958104632) (lf 16040927409) (lf 16040927409))) (node (node (lf 1237015) (lf 1144001175226966046) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 8264916049926136627228) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098995421161226388) (lf 1098963530357309448) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9372058511608756486326) (lf 1153012773199069192) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1204363) (lf 3440927) (lf 135251742343216) (lf 1204363)) (node (lf 10551960982613777399822) (lf 810731505474502680) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058205) (lf 8265105202209998159902) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 1130531059751780372) (lf 1990885) (lf 1990885))) (node (node (lf 684626317392527492) (lf 3391835) (lf 1153055658179723332) (lf 684626317392527492)) (node (lf 33538393350181) (lf 900825488254632000) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430052551) (lf 8264961094718503436332) (lf 14430052551) (lf 14430052551)) (node (lf 15638257865) (lf 1062939682415673380) (lf 15638257865) (lf 15638257865))) (node (node (lf 114910844559497) (lf 117657408553027) (lf 114910844559497) (lf 114910844559497)) (node (lf 12953460909) (lf 9371756720948718764056) (lf 12953460909) (lf 12953460909)) (node (lf 14027382927) (lf 8265105215404137693238) (lf 14027382927) (lf 14027382927)) (node (lf 1153052362329948336) (lf 1062957274601717828) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 87421443301511) (lf 14362632278) (lf 87421443301511) (lf 87421443301511)) (node (lf 135801968418967) (lf 7896026204447548293148) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108003719927611542) (lf 1130494775330652172) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140753864818872) (lf 135249326424076) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 4630814725) (lf 3359023) (lf 17181491270) (lf 4630814725)) (node (lf 1400995) (lf 954848892573876252) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 116559910174766) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 1130533258909286422) (lf 7047258149) (lf 7047258149))) (node (node (lf 1946263563) (lf 3211625) (lf 1946263563) (lf 1946263563)) (node (lf 130304007577741) (lf 6641530511643681980440) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047028807) (lf 6715425586424339398702) (lf 7047028807) (lf 7047028807)) (node (lf 893029) (lf 936839992360697894) (lf 893029) (lf 893029))) (node (node (lf 1220629) (lf 900803493190197272) (lf 1220629) (lf 1220629)) (node (lf 8929043885775664726162) (lf 8265096191712208519192) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712329) (lf 9371909876321398472788) (lf 1712329) (lf 1712329)) (node (lf 7852679253) (lf 1071965573368102982) (lf 7852679253) (lf 7852679253))) (node (node (lf 7896026202252887867526) (lf 963864884028997667) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 9371954881531346681884) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 1130534357749841932) (lf 1810635) (lf 1810635)) (node (lf 9445881521099197104318) (lf 1153029266276384782) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 17181884534) (lf 4764803079)) (node (lf 8412526040113556504708) (lf 12214992950) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187618913452080) (lf 116561118134336) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15369543845) (lf 13288128539) (lf 15369543845) (lf 15369543845))) (node (node (lf 774704907278172292) (lf 3162487) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026184060943) (lf 8264852997332330070040) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035271) (lf 7896107279136445759534) (lf 128107132035271) (lf 128107132035271)) (node (lf 2089199) (lf 1130511270421233712) (lf 2089199) (lf 2089199))) (node (node (lf 86321931657349) (lf 10603749406) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322573461) (lf 95667980976156) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 747682759421771784) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 1071984265065775208) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 101715094462613) (lf 963869282075574307) (lf 101715094462613) (lf 101715094462613)) (node (lf 11584834534455200006170) (lf 7822194193255813709854) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123160135106716) (lf 891797947900542990) (lf 123160135106716) (lf 123160135106716)) (node (lf 3318163) (lf 1153029266679037972) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3293461) (lf 114360350015526) (lf 286739)) (node (lf 103914386137229) (lf 963880284506996808) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575901) (lf 9371765731446508404766) (lf 4362575901) (lf 4362575901)) (node (lf 140752589668572) (lf 1130494775867523092) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 9740205143286557491204) (lf 3342663) (lf 8781587024572645507120) (lf 9740205143286557491204)) (node (lf 11611234443) (lf 1144009972528431150) (lf 11611234443) (lf 11611234443)) (node (lf 125907571875973) (lf 8264925065921484406828) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781959) (lf 747687708499165220) (lf 16577781959) (lf 16577781959))) (node (node (lf 10671480967) (lf 3539327) (lf 10671480967) (lf 10671480967)) (node (lf 8781505959783715618958) (lf 6641611576436974796824) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436383245) (lf 8265105214304626065460) (lf 5436383245) (lf 5436383245)) (node (lf 15906709713) (lf 1130517868027969592) (lf 15906709713) (lf 15906709713))) (node (node (lf 30238650343447) (lf 11677491246) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508519) (lf 7084333436405832597532) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667603) (lf 140747891343368) (lf 7986667603) (lf 7986667603)) (node (lf 17249001705) (lf 1153030365385375752) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1597587) (lf 3195173) (lf 17181376568) (lf 1597587)) (node (lf 855771350710796430) (lf 954846693550620696) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592311) (lf 98967589650476) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 1130538756333289492) (lf 1990887) (lf 1990887))) (node (node (lf 900803498022609030) (lf 3318163) (lf 1153052359779008582) (lf 900803498022609030)) (node (lf 59926403915789) (lf 1144019868133081152) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503909063) (lf 7896071249239915102252) (lf 15503909063) (lf 15503909063)) (node (lf 15638241481) (lf 1098968479434702884) (lf 15638241481) (lf 15638241481))) (node (node (lf 936845489248256140) (lf 711652308504789016) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1466419) (lf 7896026202248525037592) (lf 1466419) (lf 1466419)) (node (lf 13624729743) (lf 7896107289032050409536) (lf 13624729743) (lf 13624729743)) (node (lf 7852679251) (lf 1098986071620747332) (lf 7852679251) (lf 7852679251))) (node (node (lf 118207768879239) (lf 17046683715) (lf 118207768879239) (lf 118207768879239)) (node (lf 7010591510958326464662) (lf 7822284264148849655836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167513) (lf 1130504670935449612) (lf 5839167513) (lf 5839167513)) (node (lf 208914994790460) (lf 1153030365653811212) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 13221568645) (lf 3211569) (lf 134154378182736) (lf 13221568645)) (node (lf 10773348927599370608674) (lf 774706006990356510) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 17114325175) (lf 100067638165556) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 1130538756467507222) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887652997285959254020) (lf 3342697) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 6936768500368374268044) (lf 7822122132363240767512) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874309) (lf 7084369475098456277038) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676909) (lf 1062940781927301158) (lf 15906676909) (lf 15906676909))) (node (node (lf 46731190542357) (lf 1143997876691820568) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864371) (lf 9371954879332323426328) (lf 64325255864371) (lf 64325255864371)) (node (lf 1712273) (lf 698134917183275016) (lf 1712273) (lf 1712273)) (node (lf 13724904574675183108148) (lf 1130538759688732742) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 13745439023113) (lf 810743601377476654) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526455) (lf 100066161770526) (lf 12953526455) (lf 12953526455)) (node (lf 1827019) (lf 1130538755796418572) (lf 1827019) (lf 1827019)) (node (lf 17249067201) (lf 82473304375316) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 1153018272636338212) (lf 2617434119)) (node (lf 10846928735012479320070) (lf 14362476630) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1153027620231151800) (lf 116561655005256) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 16846028880) (lf 7986815079) (lf 7986815079))) (node (node (lf 25840603750407) (lf 3342711) (lf 25840603750407) (lf 25840603750407)) (node (lf 34637770711055) (lf 98966247473176) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912455598217) (lf 9371900848231422787630) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773485231) (lf 1130517867491098672) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108257235077) (lf 810737553727979550) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025317) (lf 109961632350236) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704818709) (lf 1130504670667014152) (lf 5704818709) (lf 5704818709)) (node (lf 16577880279) (lf 1130537662727225452) (lf 16577880279) (lf 16577880279))) (node (node (lf 84122707067016) (lf 1144013269854871604) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548443) (lf 6715398556030482104350) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 1044920335231418382) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 108861718052886) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3408153) (lf 101166881374256) (lf 1138821)) (node (lf 990895282651873420) (lf 1144030862041055299) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499765) (lf 8265006123018195828766) (lf 499765) (lf 499765)) (node (lf 942181) (lf 1130504671472320532) (lf 942181) (lf 942181))) (node (node (lf 1188989885655097348) (lf 3293523) (lf 1153052358302613552) (lf 1188989885655097348)) (node (lf 8633859947400709554314) (lf 954862086713409588) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1026930679425286276) (lf 7822230229749414133804) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 828752501791981604) (lf 1908841) (lf 1908841))) (node (node (lf 79724190736521) (lf 1335440) (lf 79724190736521) (lf 79724190736521)) (node (lf 167129056133164) (lf 7822203197156533583896) (lf 167129056133164) (lf 167129056133164)) (node (lf 1495239061718728716) (lf 7896071254737473241142) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 15906513073) (lf 1130537659237564472) (lf 15906513073) (lf 15906513073))) (node (node (lf 47830836371475) (lf 12886237248) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424633159703) (lf 8264925057125391384604) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986667543) (lf 1130484879725854732) (lf 7986667543) (lf 7986667543)) (node (lf 17248985273) (lf 1153055654153191432) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 129755526299716) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 711654512695427100) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 116559775957036) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 747682760361295894) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 3514795) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 1008922874427998292) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 7896107278036934131756) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 140748495478820) (lf 16040960235) (lf 16040960235))) (node (node (lf 1543675923) (lf 774702703288090648) (lf 1543675923) (lf 1543675923)) (node (lf 3691405331) (lf 7822284261949826400280) (lf 3691405331) (lf 3691405331)) (node (lf 1071978771065159878) (lf 9371900858127027437632) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577896691) (lf 140750642962500) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 878297596391964716) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 7822320292945868685340) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510256201) (lf 1130512367516958732) (lf 6510256201) (lf 6510256201)) (node (lf 2089087) (lf 130851414065166) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074183301) (lf 3326259) (lf 135255500439656) (lf 11074183301)) (node (lf 99517413499013) (lf 864777999537930270) (lf 99517413499013) (lf 99517413499013)) (node (lf 9371810785588483047582) (lf 123157382692916) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443580645) (lf 16845684774) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321394720901) (lf 3285391) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709974640019669132) (lf 86871619387416) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 8264961095818015064110) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438291503) (lf 1098969578946330662) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980732527781374738436) (lf 10940022812) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339638464533) (lf 6641539521041959993372) (lf 31339638464533) (lf 31339638464533)) (node (lf 102158438002440724053245970) (lf 698139315229851656) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443547861) (lf 1062963871671484496) (lf 16443547861) (lf 16443547861))) (node (node (lf 1677910025) (lf 900815593925050414) (lf 1677910025) (lf 1677910025)) (node (lf 12416622745) (lf 117658348077086) (lf 12416622745) (lf 12416622745)) (node (lf 2056403) (lf 16845488142) (lf 2056403) (lf 2056403)) (node (lf 3162371) (lf 107762072190996) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 7674638259462424887334) (lf 10134560903)) (node (lf 127005875364007) (lf 810742500590780460) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 117661971955796) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 15838961772) (lf 7449927751) (lf 7449927751))) (node (node (lf 96216999387275) (lf 3375485) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957943850287122169870) (lf 116558433779736) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 936859236700815496) (lf 7379517383576880857140) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911023) (lf 1130533260654116912) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136348821) (lf 864780749256523806) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322458773) (lf 139648446742556) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 1130512367248523272) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783927) (lf 1152999579059339272) (lf 17114783927) (lf 17114783927))) (node (node (lf 101165338624136) (lf 1144014371850010678) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564827) (lf 7895990176750040891422) (lf 1564827) (lf 1564827)) (node (lf 1843423) (lf 1071941932995690510) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 1153012774138593302) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 127555160834096) (lf 1138823)) (node (lf 52228882882575) (lf 711652313672171544) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953559221) (lf 9371846796239801221150) (lf 12953559221) (lf 12953559221)) (node (lf 942147) (lf 1130512368053829652) (lf 942147) (lf 942147))) (node (node (lf 84122371432581) (lf 3211609) (lf 1153030369411907652) (lf 84122371432581)) (node (lf 59926672416811) (lf 900819990696493110) (lf 59926672416811) (lf 59926672416811)) (node (lf 12027736550504451858498) (lf 7084369473998944649260) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1621353597059760200) (lf 891802896575283236) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 114908697059465) (lf 98966986424372) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751783057) (lf 7379508360984463310872) (lf 106114751783057) (lf 106114751783057)) (node (lf 16040730827) (lf 9371846809433940754486) (lf 16040730827) (lf 16040730827)) (node (lf 17248690353) (lf 936856485035114564) (lf 17248690353) (lf 17248690353))) (node (node (lf 84023517546404981246148614) (lf 13423370312) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 8264952078723155656732) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 16845471756) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153056760913526968) (lf 107761535320076) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 114362497499206) (lf 2483134469)) (node (lf 352291) (lf 810733704497758236) (lf 352291) (lf 352291)) (node (lf 8523341871) (lf 98967723868206) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 1130511268676403222) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3260771) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125901) (lf 5829873772398985314328) (lf 130303739125901) (lf 130303739125901)) (node (lf 40136939708425) (lf 9371900847131911159852) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 882796796832153638) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 819738698689306648) (lf 12013707411) (lf 12013707411)) (node (lf 16308936883) (lf 7822320290746845429784) (lf 16308936883) (lf 16308936883)) (node (lf 1071978771065127054) (lf 7896161336625625464904) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16577880243) (lf 1044943975603830854) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145159) (lf 864785690951942188) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772813337) (lf 8265096193911231774748) (lf 31339772813337) (lf 31339772813337)) (node (lf 778267) (lf 1130531059214909452) (lf 778267) (lf 778267)) (node (lf 14093884494345342271550) (lf 1153012773601722382) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1105927) (lf 3424567) (lf 135255903092846) (lf 1105927)) (node (lf 810742502000967812) (lf 1144001176435408926) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11806208975238779568176) (lf 116560447045686) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 16845832248) (lf 15906676933) (lf 15906676933))) (node (node (lf 6346382602072256233604) (lf 3539315) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189349391) (lf 7084261376612771282968) (lf 26941189349391) (lf 26941189349391)) (node (lf 7047028745) (lf 7896071250339426730030) (lf 7047028745) (lf 7047028745)) (node (lf 16040943791) (lf 140748628738075) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108257235091) (lf 819744752848519196) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 7895918118056491204636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 10402988040) (lf 16309215443) (lf 16309215443)) (node (lf 1103514964915290292) (lf 1098992668690514000) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3825410069) (lf 819754099167117364) (lf 3825410069) (lf 3825410069)) (node (lf 516147) (lf 6641602572536254922782) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 1130494775464869902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227907) (lf 134150351650836) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 8781587019075087368230) (lf 11208351879)) (node (lf 1035927981061849222) (lf 954857688666898476) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 139652339056726) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 16375513115) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956871) (lf 3473789) (lf 9731956871) (lf 9731956871)) (node (lf 105015240155279) (lf 6420241640352802766872) (lf 105015240155279) (lf 105015240155279)) (node (lf 1663051) (lf 7896071253637961613364) (lf 1663051) (lf 1663051)) (node (lf 16040960209) (lf 1130538758212337712) (lf 16040960209) (lf 16040960209))) (node (node (lf 7822230220957885309074) (lf 963859941058854942) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002839869819446395028) (lf 7084324429206577840156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 1130531058946473992) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310421687) (lf 114358336749576) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1286299) (lf 963875879145439267) (lf 1286299) (lf 1286299)) (node (lf 2056371) (lf 7379508364282998194206) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 698140415546802196) (lf 14967038111) (lf 14967038111)) (node (lf 3162383) (lf 96768029491236) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p39310 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x101a913c8af1079489616380e2a447190434f52218d3e487e8bf88c4a43b0b1410780dea4370b9413845a988ee193c2b684888b4f169c2e685a8a43315642d252178e6e198c31e52158ade1222869c47f21a547061cb83828b3319ec2cc84a48173014401380b92382101a909d1ef00ce484646687f781260ede45787f6876b0ed41f983b6a41f012408b91d4a2e708ec8b94383847a0e0a906c23d071e09cc8cd86a0a41720ec401c8eb1005482600c80150381481e00a81c2870719cc037827286ff0e0c1f5837ea40b07f42f584410f76430c11252038bf6129c2d0510b810e442a900c1ab0bfe16928ffc16b0bca16128fec6010dce1f0288bc453222d072602480a7003e038a0e2c1c9004207123f3c7770fcd47ee832900b06ba3f8a8fcc24300a6097a8fbd1f71faa07647e751f783be074c7f551f5827a05ea8f9c8ff108b237442251f18a7e14dc05f8114a3df19c434f51ed8cce099a8f5c5790bbd037e05b80dea3d304240184281889a1144140449b88fe199c13381770935479e22583aea3cb04f40e14233840245b411951e390de233a8f0c07323bf1a7c8eec7d91189094611d803f055e09428edc13d0301476605b8114a3af17ec2ef51d5816e038a8c4c33107ce462447b51cd82c647328e9c24523a31a4414046138b86171c29b42338c0608ca308c6130b861842436c3e710f621b2485c39d11e3242c42fc8f110bd473e23f8663093617942bf8464a39b179423251cb85a20b6414780e0846b114411a421783fe085a8e4c0b701c1471e10281ff01c147162ad8742a387231c470c8f511c147061b1817aa37f091c1478030a32f019c8cb51bd871e09ca8ddc44508d546e607f8130a36f1fbc3ecc7d9110a128a8dac0230c7946ce33f84a388f2128a8d8c47900e61292471c8d711c546be1f78401059d46b602c817ca3570914346863ca35309cc8d3d0d10fdd4696346807904f9468e048882f905e468647a87f091932324428c8eb10a1467e34e919d84e2466e86888c4a33323cc426519788f2128c0489195910a23cc3f7519389ba130c6bb51918ece3a1a8c7cf1706ae38b28c6c0750a71462e47e889b91e2226a39ec63d0f561cf42ef5189920e21928c3c43108bd46162078460a30711e424f5181905a45fe4798884a2fb0e3c62e517b847609428bcc07500f614e28bbca311452066c50f47398f561ce28bac5f70c191ce639c85dea2e70d5c323804304a545c632284d30d3d45be14680bd022945b609e817c81d3181422a87c681cb039400b80e8a1ab113486a516b83fa10e40c78224a28f10c48a3516988361b2c3d951678c16118c23ac8b5116e21da105c201046506160fd8571041505fe0bf8019030911ce121804d0cca0dbc13240b188ea0fa423940af81620054057516580ee02ba3eec05909291f6e00987dd0fb5458e3d4876d0f8a17343a151618c161ef48afc9051161457622987c8a2b7196424951598cda1a828abc64704a14556122827c901f09144075153848a1a4c13e480f873e09fa3f3c44f0f8515ee3f3880e8aef15dc2bd85dea2a30914343827ca29f02f418081148c2f1dac30b869ea26700240009132a29b0d0c203514b8eb61e8a8a4c33b0761451e208846290c344dc43048a191e623123f1c7e3114216f28a2c13d038d1f263d487c890c7235c4314279848a09e28a1c47f0935450623f824300b600c289fc5670b7944f632f849291a3197c24d489fa2761a7a003c0070002227a405c8f51015167647988d08a471474291859d0bbd37de6fc8df70bbd44ee89b88c6a273199c02d8496910322bc440489f82b2227c2de513791ea20ba89ac56f167d20d602b837703011fa63f488348183081406051338c8a1a7c8808488a213235c4504823a212208a898c5270a4a0c323f6c82b0c161fb445c511fa23e208a897c6d3061944b6458860aa2571a4413f5129848a0a02893c1430381449609e81c0a247044c18651218852085288fc907116144760ba8163006105be0af816f006108562f28214a23714ac29a903ea23340747d98527203508d63018201022608d288bc7a90c021be43e35115848a1a4c1405113884611c23fec8eb0ff944461ec8afc901b235c406489f913e202a887c7130e2a1c34845510d91ea21fa885c69304fd210e47d8842a213241c47b5107910222bc41951058b7a21fc44fc8f5113d1f0e3d487c2a2071a7c880c87f11ea231a66dc435087e336a42cc85911e223f287fc28d061143f62338900a1f7030c35f90eea1f3241447b50f787a642fa87ac55d006143ce1fd8310a1e3091c1248406a1df0a3416a50ed87da0c22875d0dd08c143a6439881b91f6206a873c483090a177a872c1470e8a1612871c33b21c30a342128406a1bf07ec10550dd91f221ca86dc42702d2119286cc2170426109c0c050d782e207da86ac201035208ca869c663093143464798836a19f243c22f88798fda21e245dc7d911761882424c8dd1091211e4838846a19b04f401850cb840208d2864c5590b0923e647d88f8a18f21c4862c9071045430e4868829916e20a2482c9071209430606182d4a17f107c23550bd884a0b4285dc621118a23cc45d47eb920a241c43844678fd6207a10ac1ff02d60852232c1ff04290f7623383dd08c942e60fd840f041542de0fe85ed0866089285ac5010a6d) (ReplayFast.packedGroup 6 0x1e1a90ec5e30425482e079920b04e1485e8d9867f05c620fe447883f04e1484e17e920d8d1a45528cfc7d3016146763018455219520364068012a2af070c0e3844d0c06432a86cc6930969241e34284b490fb074c43e48fb88fe4a2a05cc205017123d6339920c91e7132c909449b8486126a476c1ff21b1237e339919e91bb19cc8ce48d784024aba461c07324d5230603a92c6917f131c94b48b780c24a7245ac065245922be08c921c915b11fc90b459980e61662455c23b22ad08860fe8220844f07f4113424f8476093a12ac23b04a9093611d824c84a708ec129420d83f60832104c1fb041108a60fe8228844b07f4112422383fa088a137c23d04dd129623c84a484e308f4138487b89a64b0a415c87b1055208643d882090d322dc4344895916e22d2437c8b711291f8643787e0900f21bc40347f990de1fe22abc8af0aad1f9645787e4914722bc451488d915e2232402c8af1009224e46e889290cf23ec433485591f62152435c90710d5216e483885a9153235c476433991ea0ce23fdc8f50ff51f5e47987d68e6b237c39a462191861882453c8c10c41229645f86208b8322b42e0489791521702435c8a50b8121a645585c090cf229c2e04557912e155a1f3c86b07cd215e43483e690ab219c1f3433990aa0ce23f0c8570671004e3f080128fbf1f7c00947d78fae004a3f2c7e5002549960ff9264a4a301b4928523180e648c2925c4c924950a061228280a3db090c8f651a5848a46928e2c7ab238909463268250a3fb1ea48fe51b380e646ca3eec47f0fb944f623f913c91a311fc468515b88fe456a407c083101d453e03f914e828b080c0a247438f561d0a14bc247052d1f063d487c08f8b1ea43e247c78f521f1a13dc24504f508460ff8210842707fc109421983fe0862133c24304cd0996121826484c3090c13042638486098a24ac47f09291af63d686bc896b120425a434784920d1a2b2c4850ac9097e121825e846308041184237840208da117c201045d4b5e20e87b0892f11fc24b449388fe124a895c08322554b56300929291a71a3c469522f810648ba92ac07f24a903a63d480e8a22b021c88a513988fe44e2318c3fb07ea0ec213ec0310c6209f224fc67108f2488424f52d3834200c2968c0f500614b3e26992b4a59b01dc0f480aca2cb07a48b242738ce608f4958827286cf0d9c20342d980f2091417d827c85a70b4c1f682d8a597171c29e52c98dd61c92963c11d014d4af62e083e7257a22aa90ac4d324294b163758728a587011490a52c1809e13d2450c5c30b8e14e241bc671106e22848f752bf8cbe4972871c44b21c5207e40f83e7257b22dc43548858692060241fc86f107d20de11e8479106e221413984a5070a16340e352bb822a0cb48ec80bd0e2a0b5a8cec23d22b20b948ce519f847a0b948cf52b98d6e42d28aec5fd22b94ade33891dca56b01148b891012429491e3b58815a48e2052959c07901594ac68cd869ea25709141d6912aa55f0914140822ea55b17542d552ab85b603ca1d0c2450741485623b864524294aa62c98c70a54f019434f92952545185e2cb83970c2d4a7e874845ca3d711e494f457d8afa47aa244c47709114a9611e8272a36f19c48db51d1810609141d691d0919f19c425146178ce608f4139883f10de233c4778616a217091488552a3806e077404952a1821600c294fc5950949486e11e921aa2170e7c885529d8ce648b294dc0bb0bbd4a66322866d0d394a5e32191ee87431a441d051e38ff2478c34e5295a3c61fe2949c6f922b94a468d08092a4df07ac937528fa34e0232946c5330bbd234e24080850b3e12d245ec6b50db2188446988f51179002e00580f2a517016424b5161886a23ae2f591608a7f1df493a400f8cea1ad43b588e911de23d443788bd102a1884007819e8a7714ec2e7853e8fff23cc3ff48d591d62352944d199062d4a1e36c9285907e21bc46d5283816603ca940c105015d2196483886507cd49fe22487cf08e148b611e922ca4fb49e4047526b8b2a49aa93dc86f102949e63fc886f111e128623c84a0a4d711e4935527782d2039a935c67f24d60e34918522980e648a49185275848a442a939c77d0769162e0f280ac8b0f161c2e2858aa45348a441f527188420b3a937c04b015949b63be85a6893311fc24c526ba44e1292934c4a324cf03cc4018888a4cb179410952638baa173c2d0524187f60c1a43fc87f11ea01cc9205199a33220da43ec0450ade04dc244819f10fa20464798810a4c30e443b5525f8baa168292ec47f00aa125a92dc2db0db149661b58363080d48ae033922b0125495e1b8817ea4ab0bec8a8459988f20e5c2cc9231244f489c44652538902195402a84e3092d494633b84a2a49f0144070524d8eda18f2925c0670cf5492630a9196a48f21bc477524591ea22f4310427f848a09fa473c8f311cd490e00180f2a483221c8d951bd804e039a04bc23d00ca19f48de4095812a000404b43a1874209fa8a2c1e7228948fe33f9196a47b0414098523b9036209291cc295080d48de29a8130a343468443f5235841e060a919c03b0b5148c611e867f04e548be343880ea35308f40ea838d23520252916c2e304e148ae3fc922990de223c8d9467b88f219ec2c984a487071154302820a858b19cc1c683832336488a15cc2c50572)) (q (ReplayFast.packedGroup 6 0x1fc186548b8bee52262a5860ca90f24143de54858dd60c22a41c55d028951f606d821128fa0b52a40c2d528ff51ec167547d859e059ca3dc66104c951e620e86bf0f65512e2108319289551de2ac85a2a8eb153c0995473895e18f2a38c74506f951be06d8210a8db0c9ca35c7d328d30f64058454d8a9a1842a33c17106f9519603f8030a8c71f4c238546187aa02c28f9d1f30561517e22183cf08dd517621f844117e5516e22087bb28b3430c1134859829a437a1afc85906bd515e1c0945587f60b42a29c3f505a151460bb8464a89f21a4486544d863e512e2228470a8931d9c3dd544786a20ad2a22c5f50c1d082620980cd02a6082240bc5e10c1d078e40b81e2a8870134056486f90de2402a20c0db042d205e40d8816a87f016496e543d80ae097aa1dc18728731d841d95437802a4552a1ac5e3042d0f3622183cd08dd465603284c90cfe024c8ca84a4a867194c9d4543183ca4792882c1df0ade01148828488a85f196c0268262a85b4bdc27581b101594bde27592f6a8574efc1ac8860a8530184046542783b64e9ca12c82f0129441e02393bf220e16a2a11c65911f5433603e90cca8430504018541f8cfe09c2a0ed1a32751506e1db8094860b01fc18254198c8e00e43f887ef226e4344455825325ce215e209828505ed212601c91a327ed0bde339806525ce4a94198843705ee212442b54178ce64d5a948c03b03c24a442d45415806e4a8c8d09214a63315cc98c534d80fe4d32a09c6730d3d50463399170a81f014491a818321e24a5aa06c0b504de210607881950fb50ba632380390ce601843f887ef226e43444558253116e4b9c952833108260ba4177886510820acaa05c03709aa4e32a04c05304c51ebe43288f70f5d501e3328260a80b0d5c12653dd8cce4f72a01c65106ba0234a00c82f04a54f1602b93c4910b194c44253ff8262039291ac05124694ff6333805b26f14fee02b837304be10a48fa53f980ae19941bb8264a7ef191c9d453f58cce4fce02d9142a7e302449c8c3b727214fbe4398460a7db214418b53eb8ce2132c01c93e98c8e4f6235dc6bb052d4f9e01d8092a7cb191c336889f27514f8e01a93e180c202429efc36f04c94f7602d8498a7b700d433693d9a3c602429ebc2f125cd4f56270925ca3bf19b48ef53d38ca64e329e8c65322f64f3e14c91d4a79b1964276925ca797016c9bd50d380b2434a9e4c2a9062d4f1e32c93aca51b14bc946521b8cf2486a9e2c65b27870db413253bf86b24efa9d9c679006a4eca9e0c9030f694efe3288252a77b19dc01a9196a7770cec1d9486190c20f129bec56f26f94ee633c8270a76f4c8c3f752fd876a4bf29dac67900ca4ece17893b18122469c13853af81064dea9d6c4e3092d4eae261869ca74b01ac9d253a9807e0aa48bd53a7808a0d5c12953a5816a4c429d1c66504c94e4e02384bd2726094a9b0d361118d4e8619d844b0765232618b88c90d414e7e2e185a4a73b1094877539b834a05129ccc2e318894e5e026807926f54e5632d8262a72744dc46391eea723233435051d78ab2475a9c7c0470ca64e341ab88830fd2094a9c6c56f09114e2e03b80a6a7134c8c41653878eb6161a9c2c4d326f94e0e0f280a6a703165426084a4a6ff0134169537d8ca645ec8838488a6f71a1c32d937984fe455413290e304c54dde3338264a6eb0fd416a5373809e13bc05553718cce098a9b7c2c104c54db68f585950fc71f8c445536b80ee07a40535369a2e64d9e323889ea6cb013c055536380f2029a9b0d13704a54d7e03d84eb01554d7602784f101554d6e02386470d3a231c89b917b26b30a6490753578c8e1a7a9aac67325c92216023848904a6159c44252ed8ce64bb29a9c85d07394d4603292a2907f19fc03982e5107d4d3e349810522a94c3e33884c3094645fc462930e860b0c143469128a5a304f496891e4a69b0c14906534b889a0eca9a4c5630e7e0512995d32b230547ae03891eaa68f01b492882e724cd4d1648487bca6870a5431e53418b9a175429e533fa2021a8299ec14500614cee4638698a673174c2ee8538a66f0b9c36c53358afe450a999c49d0a754cc62238470a65f1d6c2c041c9858e0722996c34907b54cae884888aa6531fac3de52eda5da4a72351d29d21a21a8a993c1d90722165c5975325918a4c8e8bf91b2a64319c4251864524414c7e8d9864522fe23148f7531d82ca051298dc6430d3d4c663278488a62f4c5c60e818f1a394c5e0c9819118114c3e987869ca62b2bd4638819117a54c4e1f483b88fbf1f7c0795301809e4c02988c2e324154c3e31f8496a61b1134117530b81760382984c33d02894c1e02480aaa60b01e40555303848a00c2980c659092d1f7e40187dea5ff0bf48d252fd871a317297dc497092a198c2c246a3918a1a8635186150d414be64628698a1a715fc86952f780f6241a97ac605046d4bce74f8ea10bbd4bc63018230a5df1f9441e52eda3364b92975d2e50c8a0114463910d09114ba6281853ca53b01ac94e52e78ce609c2972c6450d394b8e34584b4a44f489c91852e18f4e1cdc3d2437586ea160290bc06d242d20fe41f91b2a5bf190c35152dd8cbe125a96dc13d22ad4b662e685d50a714b1e22583b0a58714e424192af8a0600c28e1d1c30e9d4a5e0688030a51717e4865526b870a) (q (ReplayFast.packedGroup 6 0x1f8e13e8e7b1dea1f8a753c06524351f8e1f7840105aa081410087e3185a369417391551b261a1c7538114936f26dc6ce5199840a0804aa149b784c2013c13e8e7b1dea081410089b704a220c442885131be63dacaa18de29ed70b9c18b49b7809e144c74d427d9cf60814101914104c201341f7840105aa1ad44db8db11a9e192c13e8da522aa1a4c3438db51b7a12fc03391de936f144c4db4ecf8d0e3a9e2a78724936f0ab46b887e31d7e455434986871e363c8c03384cb0c824f6a3f1c2e518591f66172867900ca0c5c8cc827084fb0b9433c8065250e09c2130c3ef08020b547a187d907de100416a820307ee08144db827d06120914018847f0fc637cc75382611b7a1c646e84ea788fe37062898e628fc73704a9f8ea684fb3bd410182050fc648b49818f6b05ca3b3c122827ca6071f8c2ee82030ba60814288954b2a8a3d6c29b82e509024c0c763554b8bba080c2e9820513820914018954789021502aa2c20504024bae2a78114a45b1f8c1018205040237046e282e505ce36946c98245022a00c423f854f1be53bd677a92eb1b813bd615482ad1d4d27064e082e705c63b4a4e0c5dd0ba6172c2ec8ddd05ca37da4dbc3ef08020b5477a89c11b511f661f7840105aa1f6477a8da9136e270674982af0406081428995451dc926de1f7840105aa3d0a3ecc3ef08020b547a183f707de100416a89b70fb20c1c4e08203040a551c156922d0fc600c423f85132a933afc1718de2aa8f36946c98da105c60aac3f1522d93820ab41f7840105aa26227a1c203040a3d0a3ecc9c107de100416a89b70a6a14ac1018205245a37cc288847f22823b1c79d8031200a19fc039862b04a2125c41684b70fb148b62958203040a48b46d082ab1be6551623f8989006148b62958203040a45046f94f57a34e02427a1c263048618a40184f27886611826f9cdf30a2214346d84df39b72144c78f49c187de100416a8203040a37044e0803104863a9c154898893830fbc20082d5136e3b3c6e0847f09023c9c7a180410cfe01cc4e08ea70552194c8bd850f105a3d5c868922d0a5637caaa1c11f022926de1018205048a00c431489b71b8254fc1318ea6aa8319c48cb553f8552262a4dbc47f090226dc155864d2a7e36c46da80472a8236f433884bd113f227c455554188fe54fc6d8850d0e0a36e2a9fc47f007e144c2888f1f2a7e1c14791553f8556120423f8f1b0c9a19c4a9ec8ab2a7744dc463869a936f18a423f953b0a26098c74d426187de100416a8dc10d2e36a46e2872504c226daa9dc2631b4126de6e28dc10c820fbc20082d51b52080c1fb82051b4a0c2417287e3055636841219141006236c42408db500e612f446f47e3840608144db89b3006109863208203040a0914018847f1b6209843f192eb85563682130c205040619b4122826100622706314826284c3081410191411b6200cc02680571a9e365426b92eb0d3a15cc4668dc9076e19944e081db04c236b24e0c0932852019c6c985271b691f8e2408db5097a151c4e0467b8b261f8c33d53fd8d26021c9fe426186de0982a9cc0cd041954de54585b7151154d624284810b4554ce32f865d0b0154c687587b2aa5f17fc3be81bd0b4921d6217839908c2217c43a552d848e0914183552b8bca02fc05b85df07e2085a9c3c179270d54a60da81bb0061549e2f581fb10cd5496149830c8d931b2436290baaa4711342ff81bd041554862f485eb1a75547e22681a9045d54762ff81ab0461546e2ff81ab0415546622681b9045d545e2ea85cf0b49545648290c50882538c11386d301d61502956c5fb255a1502a89c5590bf6129c90185a32a231d84a87c187240954362f585ed1831542e07f84b10a7554263658b06aa0f030c075812ea17742ec34e5505896200c2a81c777089e18043e2550182d20dfaa7fc5c30b8e52e2a7ac40d062a53d2187c7750bfa1f12185c30f07ea0c2aa7ec5fb034a1692a7dc16b24c9536e21394daa9f304143758323061953de3e5877523f94b563ba92d4a9eb0a1415954ad8dd252b2a79c16b0b0553c63188308a95b114c3e354898fd61eea2fac5f529111f563ea94aca9df1a4413d54ed8ac20512a75c04b0155532e1ec94caa9d3107c1e9846ea9cf01fc13c54e5a4ea14eaa71c4410be61ef2a70c34b10c9537e0ae816d0061537628180c0a9b705a410854d98cc2098aa38c14728e1531e22294c6a9af1064104874d1042240c3da54d5873e020c892512f81d644baa69c3d508dd53463bb87c4a99f1f4ca2f54cd8656467aa65c42308dd5326222832108e1531e18f90f68f6b1b2c3da54c58bc6522aa61c54f02615306198874d06bd52fe43994bd91f245a2a5cc54f297152ee3e586e90fcd52e637581050a79529628194a4a3cf09d48f354b78fca229aa5ac6cf0d9a18f2a59c74525ad52c621a87baa95f1f44a56c54b0c2151863e99460a957105c3a687b0a4ff0c9c93f547d8852036c108815b02ce51042e38099006246fca3e811d018152a63738726a94f0364a5346f98df2114c18654a781a600c2a52c0f90181528e19d837ca94343743d8549f90d22402a4ec761030e0ed2a4dc45f293343743d9486f90de1452478c39d11e21eeaa4bc7d10a9952560b8858486bf105c1af87b0a927217c41354918cc6125aa47c68d04f5523637484530612) (ReplayFast.packedGroup 6 0x4504791555f8252298aaaec3711ce6556e3878260aab336947698ec31b0e3772aaac035007636c29f5c5dd0ba615027b5c677232d360e18691549aeb0f2c1be4d63807200d46d04d4f8b1a0e821b8c2611a9e1bfc1308d4f0d6e0dc4200820307de08146a9865f22820b3c3684d4f86e2080c1028d751a9e45046a9cd5309ae137478f4d539af2133c6b84d4f9aea0dc472c82050402137c6a78d831ac60aa49fb883110a23dac18b8d5305b64d1e09981149aeb0dc426f8d74a67f17742e985cb0bb24bcc99f8f469aeb35d472c8d4f1b06358c99fc66d0c8e54ec9fb4d7586e23964200820307ee08148a093471b0635c425e8d750a4e354c186933ea68f081410191411cb210041fb84d709963cac78d8527061a378c99fc2e70a9e298a934cf1b23ea3a6a92bc6350da148b691692e4a3eb019c9f54e5d8122019c7344e4b8bba174c29b4d8b80e6237a6c3c0b5268d359e29a812c8fb301b493443719cb2080c10283710fb2353c6b891411ace358a3ecc7d91cc535b62928f1a8fb3396410181ff040a45043ec8da10c8e00e435088c7119a44dc1db8253012a0d240e681d703ba36646ca805923e91f666b38205040645049c880350406080404a8091039a07840eb80651d2e38cc3ec8e8e9acf4fdc89b955686e30dc472c43a180ce12921b8d3910742555499f803b0c8a21ec24485a90ace397404a8091039a0dc403281ff1dae495c706437183fe080404a8091039a075c0338d6729aa05fc1b88e4a9acf38748858dfe9aaf080c0ff805702f90e86aaa8d4f1ada355c33786731b160e846b34d578082191410181ff0d3e4b3c4638d57221a44dc24485a92866159c6c38d6306e2015c0c155558c8a080c0ff95550d3e4b3c46388cd221a44dc1db95531a9e355c0209433091216a46b185671b0e015c1bb8182aaab5554aabc8c70d415556339867104060814886913710f61a8446683b72aa6353c6ba8d671aae50cc1228d6300ae1204018555383c20252aa8c6b72355553e2a48132aa9b11fc24084f8aa9719143238ee500b63a4aaa2c66f0d3d509612b82ce9e97233498d4ef580ce37060f080928c5b18b43684853871e313a3fed42504a1098672c82611ced09f603181cf011909861f7840105aa098413e87fd1abe214c0278dc09d6f39a425e8e7290a700cc6a7804f009a012c6d88ef51b423adc6de88530f2a3742429cd951b4236c41f785cb07fa17646e483810b12214a75bc64b115644dc463850d1b7214946da8df3897a47ba3fecd9d04fa09840198eb71be63d2c3fe8e250a5637ba712c0670c82132c33893d88ffb019c23c82ad006602d4aa285131e46016c02c8ea31c4a08ec128882d106220cc3eb87fd076e033c0a4808caa8b1904265867123c64f8a7a5c0330a4a0ab479f95450fe220e4427831705b63d2c02c8e1d0a56379c94e94291d86073c0ed868d225239041cf8f08aa8b177410185d30b961764102913704a24bcc8a08f4b8a263c6a6f9ceb7055a022c13e826100660fbc20082d51e9614446f98f531e76016c802823b27ee20b441983b70a6a04b46f580612aa250a27a5ceb704c2019c2888df31ea6016c9f590049d6f0ab413e826100660fbc20082d503fe0ff475b824b047619349d4882d10660edcaa2954d1e9611e4033941d011a12fc2628f1f1ebe01641c08e2106ba2dec06381490fad3d2eaa2864d275220cc1db882d04760ab4045803307de100416a954f2a960234aa8812d0a6a3d2aaa8c03303fe28ec48d85111be6031c02c87d702923882aa5c0612a95553e32693a910660edc9f1954b8a22552aaa6ceb70c9a4ea441983b704fa098401985252a9a50749f180670a56379aaa6d54509923d2e1f782ad08020b547a5824b07de172c1fe85d909aa3c6c02c83811c3a16141ae8571192d5516019954500b2144432693a910660edc3828e2103ba0254a1484c92a9737ac29a8f3a9e6f1e5479b4eb784fa552c3818eb6aa9709f4101820522821c146f955458f2a144c79b53ed9d6e1e5475749b78ea60df2429c57306ba325a13ec27d05b6098442989b6a50f013472849b7806626dc6a7804f009a36c477a8da10c964a1a981d137109d26de1568317109e44dc2898251136e016c0278d62936f35c40268e9a90a710041fb827d06120c3416d82610066214c77a89b70c9a4a1e8bd8ecfa7da20c2429c40107ee09f4184830d04c2015c102820322820b6c01982011d9e4c0c94382ad062e214c1db8513011a38640e681cf03b638f47829543873e4822943cdb1097e4a1a981c20504064504aa180909d9f081410191411d9e4c0c04a95438fe21fcc8868851062e0ab46d88d952a7f192ca05530380c6019c1028203228208040e6953f03824c0c1cf8e1d03b63c22981c0632a7e442c0f09302aa7f36642898e3ca60736b42898f049d9f019c7679286a5d7149c7ad52879b6236d426885271b713b3e2898f1b0a4e37ca4dbc0330bba174c2e585d91dea368418b8853076e144c74d80591c121f8c046806725e6144429390048fc7080c10081cd03b6073c74b8e330fb30e7c0e0427d84fa3bd473d89b70fc6358c76787d91d1d3b3e13e83ef08020b5477a8ecea45b4a540484ecfa2aa3b3c53047e38fc609f473d8ef504a220c44288f6b062e0b9472a85dd0ba648b48a98536a45b081410092eb1ba9)))) (q (q (ReplayFast.packedGroup 6 0x3b1c1718deaaabf0fdc05080810802021c183808b2abd55f625b9138aab3556475c557b87960f5c0e2556f80a655ba8d0c05501cd44fe02d91a08017002c0cf4e338cbe11fc26f82450bba080c2e985cb0bb2081402c93e900624bcc04186711c66075c2ca91eb1116442489f9142a5574aac8a9557980a204aaab8c1b103e155be33082cb04c555b608b811d0141558e08e8538aac301348d0555b823a14f28ccc203040a466295ec5dd0ba645e28d0c2c329b1087e8d092a2843b087410f92bca7bf19949ef40f181e21fba137c2e303aa0e34a1491a704dd1c1e3838540894712fc251530782464c1a9f4c203040a09140438030a6cf194c02391a3a34645ea943d3df04ca482e1b685848faf0bc433c920a81e308f43ff90d104e209bc078861b032a1f5a916c4dd0ce64fa2745c5f3044d354e6a9922d1e3d26ce4d987151d1526ce9b392871365552620e87b2a793431c23049b3814202042ee85d30a6e10041fb80a100fe0c2403a8d5f0e1e4ef42a389b318894e6677884cb1dd14d9e94392890e2e1c3c2a3936701424e646af93bd89be39ca9cccda100f63ada9b3c40107ee0c3472c8dd51b3a39ec9cc8d871caa39a48a9c08722a54c46439845ca607137432393daa5134854943c6fd1d1548562ee85d30a7922061718a62901b13149de437185ca4a2490d4159901a0562130c1d70b2a4652050c26106e202846d08880a33318a47afc62b00613d4e03593109b43197c02784ef092d220605083711cb210041f783f71102090c12282cf131236841548f53233214ac1844f53848a36941fb952d1b260b8c4c64da183fe255c12180cd1b4122061b88f53009600cc7af8e59250e36747318e0527ee20cc44092149ea7080c102803109023d4c05089190aa2267c75bceb71cc53d7e7398f53aab602826d8d36727ed02860508db10d1a1bac8aa4f438062120429c4db19ebe0dc405082451cb2080c1028f431b6236e47a98e4b0902454c01882db009a4014791cecf27ed36c61b880a1048a177410185d3040a36c402695489b6339641b880a11ebe0914ab0956d0096392c8a982db1b62143c7918e9b27924c0c9fb4db19b7a36c42679562aadb177410185d3040a55260189281890214da7a1c2991e864a041229561249255242678ea39b7a0aa47515549848a55849248203040a35f4aa484810062012c28795639b7a37146ca866d25693d7e2ee8371014210042e983f70d0e455413f830d1ebe14da940cdb905524012924d5711b613d7e1fb83fd25ee13ac940898b87a206c47af495b809607c2050c40107de0fdcab782cf12b602841848c2d03fe2d9c0668d9c81430284924898aaa9317742e985cb0bb236d415492f292b7028492483ef080255bc1678e6d06e239644ad9563136726cc72c495b931655244ad8e8f05ca3aaa4adc2a912b655b47658ebf1da6133c9f2556d85ca143c79555499b4a0b946e249b39caa0b9473d498b8a6a39a2050c3ef080255bc1678e6d06e23964ab680a1018a0aa44ad850f2a91256e027898a900b37bc1718eca818b3a3c1718dd881433964ab683f708020c1c1f7956f059e09842ee81ff0ba602844d9895b055203147478dd900d614f40798805107a1becab9ce8f253a3a8a050ce6d1cb255b41fb8401060e0fbcab782cf06e20984ab080a12ae630b41548e9b099e3a8aab9c5dd0ba655caab0c203040a11fc0278030814355b41fb8401060e49241f7956f059e0dc410181ff040a55840508030aae71bec29e40a181423112ab6d2491cda0dc472c82610bba080c2e982051b6a36946c984810a7a55cc018804f1b6255b437d92ed1b7955ce1fb8401060e39646d28d9305c604bc48e556d9b621bec2678dbca4930fbc200956f059e39b41b88e5904c24924ab9956caaef29140668a7c8143028451c9575819a2982ab9c04f1ca20aa44c55249893a17742e98da51b4255cc9248dbcaae7130ca0bd325282d18e631c86d0aae30aa474d556f9cda36741028203228255b62878e62aac31204734555d88020fdc1028201022a14d4184498b840608144c4898b00613d0e0268f429afb12747254d7186b230ba1b8c2611cb20dc4aae8d711afa1bec72552498df614da789ceab1e264f147154d7d9b7a35f47a98f3f00ce131401a8203040a143c79191411d464924a0e4d7186e239cc13086fb1ae13c36122956a9af31ac44834d719af255747868d71268f135426d8f1e9e1b1ac4aae85d30bba14f478693469ebf1df41d94d79a68e55742ee85d309c614f46bc8f0c9c2b078470a4f0da2a6363e0828a6a9af33964aae8261268e0fbc2008205040645041678d792ac2174c2ee84e30a7a43641028203090209140188059228200cc1f783fd09b6401471082a903ba363c91783791e1a0d5c53b8b01020a06c488a4d8f83ba174c2ec8e450b4a018ca01878b1ebd35e63868d8e9ae335e42668d70aad719541fe85d90d6e18f43cc87930e8555a604891a72435558626d8db8a68f5584aae85dd0802174c1fb82050402558c18493470a794f269e48e9aaacf3b1c2688ebea51f0194947921aaacb3d6c2688f2aaac71bec1305561aaba0dc472c840104060fbc1028dbd1afa3d4c76595611ece143c7919141059e3a8c1548d6714c15586032803504060814172921b107620f442883b7062e024415484d11d46) (q (ReplayFast.packedGroup 6 0x14d46f142e983ba44d20fcc0c5002a028402981f91caa015401982e9090e077404a87f1221a44dc45b8f0527a63a5a45bc015014201540298033116e3a6c98c93ec916f1a8c9df8f371e5d1f8e32994268d47194c9d345998b32289c0a78a3e8b33054c0a88a1c890f17642e580150142015402885830d0a007473b840103fe0fdc786927522a60c349a78a6d1472053c0a98a2107922992174c0150142014470241f9818a005405080551cee1c3c9a340c5a77a39cc2cc8e7703fe08146ec86a3018a00cc01d80391c3a039c2438ea2818b1a8c6ec8599018a07e46f58481093a4fa402a8d6d1e3d07e62cc8dd9018a12040fc93e900aa01440298e0883f316646ec86a3018a07e473b8203040a0ba48a08487200a3d6c7768ec70c8e3732174cebf1aa601941748090890f197c9ea42e99dca27046fe41f99cee030c0fc81ff040a005402f80870102039c45b82cb1df23a6c0488ebf05d2378a062c6a31bb2166473b81ff040a121c3f18dbd002a017c04088b70a4a039c14c82cb01224d9c74980c51bf922de77688b71d8d36f63f186a31bb236f46f5c5251d8e01946ff85250a6a22de6f58f57116d36f63f18645090e1a8c6ec84810b3236f475c80651c1a0144a0a8e109c1b080c0ff82050062039c121829926ce3a4a6decd53138236f403080911bfb1fbc1db90d1119a4b9c9f14dbd9bba36f46e6c06511bd354e04580eb2aba36f408d866d1d8e01946a947e38b32376424093e900a6014432286a30fc6373471092990a4a38aa6e6cdd909024fa42cc805100a619143f186a3011607fc6fe87f1226e373429a8525200a22ac14c93fe9bff14947764dcd88020fdc6e6830d22a537360758dcc9bfb077404a4dcda53236f62ee85d30b9617649758df68d4737642cc86a31b7a015402880531b9a37f429a8e090c8a1a843f1c0150402231c466910d226e0edc2448091012a018c0e687e31bfe550c70a47e39c821f8a704c2011d3638643238f2b0cda1a7446388cd226e0edc8b9809504fa3c140e695431c7937f602a805300a2120473b8dfd1d3638646f1864700c202443f883b7226e2334129869d06ba19bc3368f2f1e6638347954dfd80a601442a18481011639dc0ff8dfd0262039414c8e5d0fe20edc89b88cd11564a649728e090cde4c647194e5d812201846ea4dfd8402220c88687f9118e024404a92e500c2018c0e6866f1ba637f41d692089c8305441294e339d563acc7578e0d8d6e1cdc32e91aa9b9b16646de80510d463734048809500ca07747064dcd8b3236f4029805100aa006c3518dd9076e23346e68e3300ca48b2719c3b7119a1fc488684811cee3afc9f18e0d0d6e1a2c98c92e51dae19bc32e8edb0e6e18f26e6ce9b26aa3a3a6decdd909024fa4351859903fe081407382991b7a22ac41983b7012237260328e549b7b39dc10281ff01ce0b2c14c848127d23a4c747806506e2024475587ef21a222dc6e446a39bb212042cc8e7703fe08140008033007236f49f480e705320b2c74783711b9a1a8c6e4c5351b913876ab78e9a9bb316640458e7723523874019803b007200dc6ec8e330a8607fc10280e705963a6c27d92be9c6739dc0ff82051d96039c1658e9b1c12197c8a1857f1c663abcab9919b117d387670e8e410fe23972720ce770bba07fc2e985cb0bb2081489b80e705320b2c455954125e53876029805100aa080492487f101220254033806500c6073478d8e1d1d3e3b0c7208645284e550c7845249a4d24434aa0887b1c3946a673b81ff040a3ba40338dbd01221fc41db9137119a46a4073954b23dd46a673b8299059622ac7494dbd83fe08146de4f678532039a765c1ff040a372407080e702363a8e16590049bb317740ff85d30b9617641028db925e537360ff82051b723aaa6e4c1ff040a36e46ec4dbd806600e47498db98596039a2ccce770142017c6dc8ea300fe01f499f8dcd1b7a16646d28ec31c6e00d433880910fde36a68bf91ea8b330284751807f267e39dc6dc8dcd1b7a01f402f86731d9600d46d48db51b3216646e28d8b2352190c6d6878d1b913b2e33980a100be02443f790d125ce3b2c17291971dd13b2e33991971e8d36f6050805f1de236f47658f67006a55a26e6d2491b9a132479f4dcd89964e622cccdbd1b3236946e684cb0b314cfe99f80351b394cfe050805f1b723a8c03f8e770dfe4ecc99f84c9247e3b2a9d9cf3f1b6a3cec01a84dd27e14e6625b84d722723c6a99fc6710996465a944c67f116949269cc84c91e7e36d426e8f3b0dfe4cfa751cdb91d464faa8d7cdd924a23aaa751cdb926721bfc73b4db9814239dc04092890142021c9d983f701021004183805f002a39dc2928ef91b723b2c7478eb91b4a3a8c75f4ef989c24b726dcc0a100be36e477c8f671d5637147958ea389ae21226dccd63235e028402f8de1107a0edc0488db905e230b4aaf924909ae3a8aaafcef109ae3b926f0c679243609c41788de0a7c73b2c76992991d7d37be27091389b7337bc26b8de281e337ac7228db91d8e4f8c01a80b505c603c29f1d3e31b394ece05080810116557c77893b31dda485426e9582a76736a405080811bc2021c75c805f2b024ecc2928ef8ab0312dc26b91391dc9557e0508081010e022caaf880513825604ac1c081095614940968a6aab03270426e85252aff) (ReplayFast.packedGroup 6 0x4314482822507221eea6ffc451022608da6fec1770eb616126fbc0db29b537ae0c790b69bcf1ddc1d94de38dd21f2c07445bf837a4c321c9c9050f7a1ee42df839310c93786213821482b302d401e81589bbb17c40c882249bb3040c0954325864a11c26eac6031ba7040c8654dd1a2be1eea6e4c60508aa1f126e2c5c30b9a36f63ad949488eb11d43054db9835211341d74db58dce03a26d6c309061a02dca324da5884a51541bd47c18de61dcc3e04d998eea1e826cac7750f81364e03f91d29b0710741064d7d889231923e1c4530dd21f0a6b6c7530c79358e3b9924c9aa7115430280e90f8a1b8492643e782c246fa1c3c45525e90bce2178315050a11741f3838705e5099e02982cb04cd2ace32e955093b300ec32288f30ce219148f7803b118e2314886917f091216bc1d049d78502082a4eac0390c8e23ca4e0c051041e46f491a48b780ca4b9a45ac645220648ca402c4e9260d1fde886913711091fd602c93348faf13ac98046a3808e194c244461d80ee04f40f281c68bb30d7412945d3a56209c21fbc38d04e503c632284d311bd03160628d5f01e20fdc03a956c87ef39dc3fb861d00f201dc03d83f71b4220121fbc5d30bb2168c1fb8401060e12dc73b88b5257e1f5c79d86a31c8a165462447d780be39dc26084d91bce36d47618f3f016a1bec3eb8f468c3b12dc3fa80a10c3a4afc73684cd1cc522d645a8f3b099a3c6a45ac4bb09823c7a402ce63097639a23fbc0f10fea1fdc050861d0fea177410185d3040a3d0c1fb82452a5a263472a8dd505c639623fbc4010ba60fdc2ec820100f6026c03c807701320c1c2d18c45262a1fda078c7f501e2471c05040f181e2174c2ec807b00f2027403a80770b460fdc20083070402298c5108a4d14de06443fbc8b71c7103c673b84010ba60fdc2ec87f7014201ec03c807500ee0c1c2d180f114c620147788ee91c7222d42ca8ab2900b1fdc05083f700f2100403a830714c603c403d8e77100a22d453548b79c6e0b8c6e948b59d6e368426c86a281e31fdc0508e770df601ec07847f78fea02ac3fa861d25791fd600a804901411a8eabf8eec8c3b048c8e3426f808e194c8bd40f18bba174c03a8540818b39dc06286fb01e209bc72540f1818a39dc2ee85d301e2028404086fb0c3907e6040955c81e303c425b8e77257e12040fc93e91cb2100410183f7040a1a8c29380810a6a559cab2803106120b944c646a381e212dc73b92bf0d4614949a346a38bba174c30ec53d04df39dc38780c481e339640fc8e77018a100410181ff07ee081407886a3116e09bc24093e909ce149c18385251382275c018805f010a187407382990596354a30ec3f708020c1c4e089d513b20ff404887f10fde43443ff861d1bc236946ee8e371dc21fdc3cd83af19a118762ee85d30b9617646e28ed31bee503472440f181e209be30e8e6881e303c472c81f9018a39dc24093e924a6358c1378dc91cc612049f48205040600c412187f5007602443f790d1243614d445a47f58fea3afa137c48103f24fa4137806500c23772137c48103f24fa472c82050406358c018824301e2031473b92530df609ba3fac1ff040a1fd47474d6381e2031473b9253090207e49f48e5900be1becab7826f84de22d60ff82051d563cac3facf6726cd09be0ff82051ece0dc474793671d7d03c60788e590c3a028402f8e77018a36d401a80910fde434499c807f1d86486c37d8f4681e307e472c861d014203c402f80251cee031432a868527d2021404093ad2aaa358c3fa8da51b32364c1378dac8feb1fd42878ebe8feb22d43fa850f1c79358e0508023004a39dcab59214916b143c78247f584de143c6f140f180be009479d93e9010a0204078461d8c3a35b4aaa8d6327ea03146b6861d006a00dc6ca80671ac64f146d681e1012a1fbc3fa910921a239dc0508e590ace16f42ca8d991ba201f404186fd116935b630e80391ca255bc73b48b7807200ec0ff82050d4655546dc8e9a8c3b019c0fc80c51cee07fc102861d116e35b435191c70236039c14c82cb01221fbc8bf91af26ce378c9288f2a9adb22dc6be4d539cc64d9c7284841804a46d230ece77018a1bec30e47f7816a210230ec06701221fd443187ef22fe43443f880a108f239640fc8e77018a19542ee84010ba60fdc2e585d90fee0c3445a86870106465c30a861d0cee37146fb8e49283a02d48d787db04ca04dc13d83491e260e140ea83c4916b1274aac89c1283d1fde03380910fde4344050807f1cf6486c72a46a389da4b720fcce59002a031420083f7116a1a1c45b81f91b05121e35181db0fee20ca0fcc1ff002a028402a805103f222dc73b80c5090e354c072829900a600cc7028e5126fa398a6a9c5dd0ba6046c29b48b79cee1bec06248b5916a07e473b80c50df6005405080551d7e3b0c25f80331ed63b4a45ac1f91cee031424386fb0066019404887ef21a245fc90d91b31e8d121e00a80a100aa1c3c24384bf09a23cea243cf1b098a3c7a0fcc0150142031473b81f90e1e0194342805300a20154019801b003a39dc32a9347090e22d404887ef21a2486c37d8e2a916b01549a38065006602443f887ef221a434490d940b00a639dc32986fb1d55121e9a380651cee386474d81dd25464a3ca0187ef1e563cbc86886b70c7a1cdc799867d116a))) (q (ReplayFast.packedGroup 6 0x82c03e90caabc310940b980dd0421577e47b89051c113ece8068fb305e2408aaeec049014d576e2e185c70a8157669578540abaf45bc8ec82d4abab129c2fd8536aba70fec16755d1809202a29a3c5fb268d573e4848e08ab9b01d4053801702294e2e904938aab9715942ef55c98be21104704819b2a71078e20e81e321bd571e1b28406ab8306a4ae08db8ab8b051c0f955c38c0647a411b853d034e4abaab2c6030416559486555c187661a448aa807f045d56fe3dd8e15121156f6212825702e60de2addc33b0eee0ec2adcc077038d56de02482ceab6b00640e355b3861a0c1c34695b180f209fa861d0c329c556be3bb8dc8ab5b0c7414691229e7f1b3c79f512388a2448aad5c0dd059d49362f2924cab531b9ca0a55a78bf6113c3c2958aa91f523cacd55a58be645aa85dc5110f651d963b187652175568e2ac8dfcab4317fc3588547094e13ec27a804f014e01dc087959fa5b2168aaced4ef222a09e404185a6ab374454a73853aab331f2caac5581867651c487187ab2b01565e21783c108c15656320869aab272bec1e08c62ab230fec1c0558f88221ec2ac6c7850f91562e37387c8a2471bac89155898ec23862ac3c3f3067a56168f490caab07061c372439b87361ee2ac0c33b21c6112c3d69102aaff112c18655738bf6392aab6ce5906fd55ae3ad817106fd55a634487869adb507c6b6837eaacf1ac427d5565834247a26a9c0e90db6354aaafc29526954d1e9a385a2aabb129c27b55598dce1f1aaaac0550b05554603a807d03dd552e916890eaa8f129c29d5543835e12b42d355419c3254e68618224a8773864a1d8224aa5b05c419e940caa5721cc23154fd84921e0aa7ac31d051a114c37487c3267e1a4487f54f384ee43faa28c43528a144bea71912f1d1537fe0d58dfea9ab43f46c154a1a942118aa4ac3b522a649b2a3ec7ad0522101aa38c42504b21d641bd54658da614f2a2dc6d30e49514647b89032893381491654418d621e8a969c1a725a550c603a80aaa84f4ef486f541f84b250763ac837ea82b1f2c3f3540d8342520a8f4c10f23d1501686382248f8f18043e343e58ab247fa1cdc3e505d60e6aa01c8f90f654a8608892a0a1c3080c19e90e0a7db10749f690dea71b1abc3ac87a2821b04349c653ff84ae05b41bf4ffba1023fec1c6909c8497092c1bc53eda1fa4b5a9f5d1d9002a47529f4c2d70e2a0b3a9f1c4250d9e096416b53db8bce177a9ebc2050bba14dc29e84ab02294f4e0b0817300614ef68748462a76739642c353ad886210cc5fc53ab8d1a4e9e0419154a7330fec1f6840126692d2e5a5819b15cd4e4e1fd83ed06f54e360838030a70b057401853818906551a9bed33f07f60fb49a853719662349c0c88c0ca6df0cfc3a1535186f60df402b8262a2c70cfc3a99162a69f1d143d8515d8eea45729a5c5010d791e0e19e80308eff1e0c3bf53478baa14da9a1c05307014cfe184931906194ce602a84fca62b119498a8216a66b43c49a18406a643014c9ca531980fe09fa98ac05101c54c36213821708ca01448ea5301a28613f297ac6b10f961ca26dac7cb1b694bb619f8406a5d711fc24084f48ebb122c3ae8668a1b343641c0528189064a02973d3c922d54af6863845ca56f01548a1529f804e071a945c07904f149a61b08406a4a7181422a87c8a49b05dc10c46f58dea18f23bfc77f0c7938ce2f28e32a4931f2c88b5235885e43aa916c87908c148960a387450b0d48562f88226a3db10cc1134221831e08828efc44d080d474e42294f4a38f061c0f851bd80a64dba74bc4271d2d46d60cd85f1044946be0b88586a3530214018515f9cb2098c02684fca26b150c96451038c7a3d9c13b83b0a1b30fec16b4f678ee21dec31e4f5b8dba1b8c31e4f5786764d2a7a3c42708c93d0e2fd853c9e7f109418e8259051a0b42372c4a70b4d1b7e36f86e50c793cee6fb947c9e6f010ca014f3389724ada797c4dd27b5276625e89d8916b137c45a42e989aa0ba2795c67324453c7e0ff952a9e371044a984dc180ca370277ac4c91de93c4e26994149e1b011c9c24f098986477a782c65327253be633893aa9de3133c9764eed897a4c8224dc059093535d63ad8d749dd3198c2494dfd8bca37f2192c44706493b9633692229dc3190caa245d98ca21762251c06709453b6e2b094fc9daf1564a79427d806e09f2769c5f328b5216620a88589d97137c9a84ec780865012761c07127013afe03293d69d7301149c64eb780aa48922abc47d0aad1f8612087e08673090419c4eb3883254e270cc5f31c31382621d8e088f8318043e0480580f62012757c073283d3aae26a92329d47011498c41e783ce535274fc07728611ed620d87b49d3710a4a204e978bca5142457c051115d3a4e223928a9d1f19dc1738e698d6a1b62731c423042937fe3018dfe84cf198413347f58cc61fd272ec48127d1396602d93709ca313c49804e4b810e4362724c05b23d9390622090c5120a3902722c4472a3539062f98e19044a1d840c385a49c7b4a7ca9c4e3988c243a4a9c4e37a2724afc1674e3388ca085c05b911c9c5705d410c4d75867605dc6ba4e2188221ec470ec5f311ee240c862890510f2089ca7182e7228d386622087ba9c2b107440d88f921be51c496b4e11829e383620e90de9c1317bca244e058be6) (q (ReplayFast.packedGroup 6 0x1502b87c3c114cd5c2eb858a62ae1b16e455856338b3e58cca94529f803e4a7ab85c31514c15c268b48b04ab6b109c0e395b502c20842897c905218a0a3418d844b225d5c1e2f28e9aae0b59cc91d91b4ae07040ca8e4183804200540c157018206547ab32c7512cc95bfe75990e92c755bf62268dd4985710d42198c2aadf7040c8ce56f985aa015ca3d56f782de07dab7ac2770dee0c2ab61c41d103623e46c187b301865b0a15cc2b926615bce30184471ba55bc619896c8addf06b413a83b4adcf47e4a1e8210a6e305ac10c419383264dc276bc5e51dad121e01d8486adcb179410b4b4b8f925b9431e41438286101a42dd6e710b5064e0c98b4aabfb318c62b83bd18d50e9e06e83a382ce08420a1c3a702850ae66e484232bfa1154302820b0746578c8ce80e903fe1ea40a1840706060ae4108830f22895bb60f4820aadd7599cadc56e9809a029ab73c02700420452b72c84100560452b71c5350a5613d239fc249005a008c0e183b88287050c39f8346a9270cc421c9492adc309e4945808303d95b7e0fd81fd16c15b762e29202a19f433c70450dda1ba461ab6dc75b28cd5b660cd9696adaf0fcca044e2b8bca10a406e8e2a8f7f10ec3df56818842517a5dfc14d177d1ebe22596808543104c150835906961ebab53c4432d4d5b5617890788f7317ec720467d8cf219f43dc408989620222b69c4110f655b463b7855f0b415b3e3b7877929695b362f291d687330b741cc56cb85c22192b05d1e92c1600c239ec68f0e795b26142841310a94cc62119330a57b0ef495e56c78d762092800d0012cef59dc86f47c98052008c08a477f889e18043bf86ed0f915b163ba9218ad871afc16956c190b210dc198881e8eff180431e877f0de61f223a0c7410ac20d1ab27c4412c9d5afe1a183b0a597170c965554b886a552a2b1c5630e8521d61988874ad7b5ab43de56bb8cda22d243ac3bd10e95ae63d58345080d5ade8628905225d0d7e3a6815106bd1efe2f787bead6b129c27d56b38e5614ac391567ba1be4b5c0a3967a977f05445df56b1ace643f4a5556ad883a5ab2b57c3c32c222162b56c909121e5aae35d922cad531df43d256a7879e11b2b52c04901c15a16b428870ad470e5c70c52ef88f24bbab50c42f086a34aab4fd0c5120a3a2ca7180eb0da60c42ac6c44f2b195a76342863cad370fac1d9569987d2432a977c07325de3abab3dc745219156be3e595ae8d771074b3d430386061aeab4bc43b0ece242c7045695859e5a4e3309682ad2309d4183568f874a0c1ab46c2d100a65a2e32d8264ad130d0cb43c75123895a168628e8aad0701341325681a18a2414a1d83fb225d078e0a681e2acff431448282250b2e1eeaa4ac77d03625252b3ec1b10bf64862b3dc81b11f2437cb3cc35b25ad59de1ae92d6aceb1d5c3d35673882a054c86f567190e659be2178460a1f7107440d88f921f544be220912eacdb012c0bd51b5887246d287dcd8321f61ecab35c6830f0d4dde02d9376a927066c2f8839d29260892b34c321088a11b2b33c0190042029ab32c7570c794f0620e93c11b054e8e16a82d100a64e8ab31c02900360382b30c48508fe1602b2fc05300a20de237ac4af0d290ac620682b08ddf1bbc37a55b5acb256d4071565d881a0acab2dc37d00ae0deab2cc01f002a038ab2bc5f308820892702c4411c09595602493049d1711047455653ac7e01341bc565182d25024a6d564f88c2431cad25593ab2631aab06d60d06215936222832108d5592e253959f8bf6567ab24c65d0da1064e0c9818f184d591e36980eb06155396a72830aa68701449a1554baa961ef2b22c29329b9590e12382450611479e13a91e700fa0c2ab20c50123ad5166a7184410be65162b1fc3792c6a098a861d0c32b491efe3b387bea2070cec3ac8753220548e63d69238ac033e8c06f41b9837206cc0184395887617cc70c839504494bb63d592ec9f470144029837e9f3758041864f998b8e140c98a4f759f363e8c7ba8f991f423e9401c864704a6137489b88c71e551aee05e86baac7b58bc29d55858ac2177a873c60321ce5612b1dc40d08c558e6121824906f551ce29e853b0a0251cab1bd1d504215026b1a940906f150ee2f98441218a2414a1d54d1889e5342b1ac3790cca0df22d5c7610b5558ce2818540ab0f180cac35631884e05cc1bf8053042158be04281c6ac5b537401851df8676477aa5bc37b0cc24d42136c43508c509ae136826b296d216e03e81c0873710dc482885b07362192b15c16506f9584e2249612a9d311243e794e8ac531ac43d35627a1ba4b5ab12c4472195588e3ac87531eb542fe22390beac43180c86a561f88ce24329e0c821278158762a39566ac371c5c85a561992061ed2b0bc38910c958562eb85c90b05584e3e79558ac2343a4230560fa3b200548e4560da4ea1502b05c1a725e158262079607829e437ab02c4af2bdd580e03a8079060d580637b827f060d57fe8a193f500aa0b3aad5c42504ae56aaadbc42504ae56da017c01d005e05f2afec44708dd55062f9844106760ec4af48761030e5502afdc5cf2bf3035406055f78eb6450aafac4a90a7557ce1ea8327233d57c62af876f0ea64dbaaf7d4b52bdb4d2c31e5539888217cca9c94e2abd714d42d355e986760ebaaf3d0c52b49579607082ceabc7) (ReplayFast.packedGroup 6 0x55d607295751ee9572e73e8e751ac23994b5d8e80a61b07fc21395cb261a170c2e4928121e24f4cba79746a41303ac39286bf0c5a4c649f581112ee2109c9869799224a4824b1b5771af225e54ba1841d2ee216ec2198a2aaf3317142e186130b4a12d2a6cc67511694fae9f597612e6e536480642e98f361f4c06f8603022604240879281065a5cdc3929799227a18e49e9974f05d15e963098218af471a9435587950e1a4d4412483fb2bd95e8635f80c49f433e84819851320954e6e2b0939aaf3f151453e579d9d6620844819168af372ddc7458b50af335dec8ad957781ca3e7480c901d1efa1344abb574f8a8a29aab94d169149d1f7689c84930fba198c1bf46578cae196c1bd4fe58bd611d2174cfe51f120ba484255cbaf021252adfc26d0fd652c29ebcbc10b722b5286cc617294215942188b1b0b7233ba4ebd74903ed185e30b8b370b6634ca30bc5b90b5a2ce22b2c43529411176299848100fe044c8f489d70366445215bca83151e0c5455740df81be5872119c05b21b1037e2b280df063a454c22e86170fa61c6c25480810a6614bc24085470f96181c27e93d704664fd4ba64233884a080408494fd28e20adc1bd83790ea61e2411990d503ea5d24ae589931cbe395c1c78e86846708cc0be83f5005a57ba15bd471084a1f2c12182b7228257bc3a992ed0ac60df4216876102ba5e2c9ed85eb2b7d4f6e57e85b918f54f5e18e84250fa6151c1eb83cb0f221e5c9ed87c92e9a45bc9eb845704b25ca29edc42504020424a7e969f070208cc0be814107f24f6ab4fc24304b20adc8a085632bdd037e240845d0aca1f4c196861702261c5417d82f905fe037c38d84a70a6614bc2a380eb0f960d2427e8e591eea5a7cba79574af2f30c461e8c392b922f22bc5cac10b722dc2abad5752f215a7e72c8d5f07ae55ecba0969eaf0f24c42dc89a0ad3f181c2f385df2f222aecbca855303f617ac745969f104a22c443385090c155d067188e7d1cea35847378e5300c64c0a22ec6170aca1c6c25385330a5e151c303845d084a0c74bb082012f1613f222ec7d30c2e159419681130c0e1c54aaf82fb05f20bfc00d871b0626129c25485330a5e12042a387cb09fa015424780590bce357c31e97412f0e5e2c3a984090f460eecbc88abb2f2a5a7c220881910e2437c22e8a2b029e2aa2bcaca1f2f2716e452d4abb957616cc51a5791948e16e450e46178aca1c6c25380810902151cbc7861709fa1f4c21387cb2f22044c08582ff063a0beca7e97852c7e1e249e983b1135a269c4b295c913255e4621391cf2f21185e2a3871b09020204253978f0fa612dc1e587910f2e49d427e97910226042c17f82f92af65ccc73a8e311ac2395c74380630c2d5e4621393f522864aec315810927a6561c1c0578f89fa5e06213817300aa0842ae5d2d3045643c2468c33d2b951596bc085330a5e151c30386b10e4a1afc06288d1094e151c2b252578c4e495a2b2c0190d6213f432f85e72f160fc421285650bbd5e2e00c85e72b96016c02c978b2f1b1e5c1c0578b8032016402d85e706f2572e1ff833f2b955e260b4978787ae07dabc2c42729fa0df41bd824327a55e06bc085470d622346468872486c7109c0ff80810902084410b83630b92101c87880bd27a55e0e8b79728af0305cc21385470d621c9427e92b704215dfe5318a6914e610fc78d577d88223c9a3f6d1d10b41088e2f687ed04455d0e54f9743154d5dee072901f1f3a40747be84dd2aed5de6b2f80e6aeef31a48da8c5aaeeb2f8c7598b58a63b0cf498e5773887a310a31cc62b0c715dc62f68227280620929cdc33d273518b6311862caaab039c0bc9554aedf05e4bb2576d85a60b448e583fb2cbd5d9e89c9766ae6b0db4b9a576b899629aa3aac75523895da672c97678b060ddc2c0576582ca00c2bb1c4fd09161b42811d28109fa12a42be95ef0eaa0df2806d01d1ffe407c80690231f3a5d6c7be5761802e005408a575f85a65cdc80e90210a223e72baeca69228e298abacc60124a61154bac575b80ca4c0abacc8d304154e16b9b80e522323df480f900d20463e7403293030a1e3ffc72c90189ebf06940f84f2f83ee07d40ae81ca9cef263418a89889ce70fcc1f496529cdb3d7c8a14e5580a24e126cec81b1d65357e73b8e7b1cda39cc72a8d5f1e5e3672a2bc42528ad497e92f8536aeaf006c07352b78cbe4ada2b2c6d10c6a1592baac04b270a02b2ba9d71317a101760b6805caea3109416982d1051a583a934c07b009a02aa88fd11f04490da61b49268ae9f07dc48b9744ae9b4aec212832cae9707bc1b681f487ef01bc1fb574982da05748f450d9884a015402c90d89e5f19040328f2eae435c8452b5747a09a412480790331fb619e49674b4b8c7a590c5a5574582ba05b49505591a3960b4c16880512b215d0e2178f1aae8314bc39e573f8356168ab9ec07d00fe57a2b9dc4f52e73197c3685737ae1629a2b9ad13906de161ab99c42703fe1e0e8788783080d404617382e320215cc644a860aae5f5c2c1ee572d88221182b95c07d00ea07caa50c41129415ca697695eeae4f1b2cb92c3c11e355c8e18a9536ae43293c18a8a5091a3234427e571f8bda10ccb8ec60b223e089ab8dc829044d5c669e48226ae2f153c06d8132ae2b17140a2571397960c545e457118baa))))) (q (q (q (ReplayFast.packedGroup 6 0xae01583610e32150c06f811301d61f2c3e9914b149a1d84769971f18d902f66d291390b0d00ae06f83610eb63a5c0158fa3239100ae06f83610a5200ac08981111d2e02f4386914b0ec2435c18e86bf018a1b3479f828d0eb6109407587cb0eca4fa412b836925ba161cae58a5d02ca438c2fd96cf038254d21b4c42509f60da4297853307e60fe481140bd863a4e72015c0df0a52044c1b087cb00561c3448c87c901d6435c8a587612d9e2972015cb4b0e36037c1b0802b00fa020471b961d2f4d00ae06f852906c2044c3e98b4b0e361f2c8b7934b2ec23a5c8e493e3022a081401587c9084a435c8a58f6708ae5e9cb0280bc969714a408984250e4a575c35897b100fa02049a38a3194d616ec5184abb8ba2176c29b4529822603ac3e58abb0a8614a429385210fa65dc255dc11306c2037c07587cb15761c6c526914b0ec23b4c5394abb81be0d840898abb02221d6c74b960101d61f2c86b8b4b2592452c3b08a5d0efa18b4825827f0c4a1984bb18dcd20192d2e088875b0d621a94355878f0e1a557cbd486132cc22d2c825d37d07e60fa49a84b4b8676112c8e28b4a95771f4c1968aba817b13ec25480810f0e045405e92ec95770d8406f81130f961f4c74b976101d6435c825870d22961d8452e877d29ce4faa52ecabb1da6287c2d98a5ca0971c9435886ab092e5cdcabb501d883e46ea31dd2eb0c7511762fd928082270d8406f875b02262464212845d06f60dfc12481792b0d1176212810f0212090c12b91e929fa58aa089c0df0fa6044c1b0845d0a861c7c38987190eb63a5cb00973701d6407c7be8f9d202e44648108641006a0784479445d8fa6044c22e832d20394096b9b977aa03b1f4c812445d81be3a5c3e981130d6213ec27e84a9091a0cb422e4ee5886a5bfa22ec49d022603ac392863908ba4e1271bc17103e5275e213924c8ecb090c12393e881c3038412b94552cbd0d863e9836086d313ecaa68081095245bc9768b4a86c3037c3e583691d2e03ac1b085430a8e1c7c29487130a4e1484b9a97512ee10d861b483cb0f960d8406f879b0e2a1d9418e845729ce1f2421287910eb63a5c4eb960f2c3a13f4aa686950916357c04097828ecb0cb417d82db23365d3c48b876486c31e6c1e580df0eb60da474b83bb0e4a3b9421283612e6a40746e6914f29ce4fa471b810b270e03826e6d74f209a3dfc824900f209e137c3218dcc86c310943cd87910eb6587427e954d091a020425491c922de4fa41218361238a52d2772c79b0e4a1afc1e583d701be0da41dd862d0c724c649f587652e8638e62dd8a208ecb587427e954d091a129c950957b0eab157498e436981be3a5c08481130fa61d6c3c8879b0eaa150c2a3871f0e265cd41b482d3249e515a3aac3cb0226539c06f8e970fa61e6c3c8875b021e042430187cb25021d5438a832d0eca275e2b383492e9e269e825904d1efe4124828904f0c92137c772872d23851d9621284fd0d2a1234a7e91c92d3e4fa41c08165237d1d561dd87250d7e5dfa35cc33f0ea91a5625486948c7713f4bb1848d0f5a1ae43c146338402477a174c4191c71037e06f82e90fa65d2c38a871b0e3e0c743b286332f4e07d403e974d23b24f74b5d46338eca0ba4ba5871f0f96180c94097b50c064354100842503ea275c11581ab0c7618cc8788787134e264c8c889ac8ecb0ba4ba5831d07961e5c3c8871f0e361c5406f87cb29ce5d3c825900f209e41347bf90512092192411e80650d6a137c139899d0eca31d2b86d70d14595d2eba580df0fa603ac526974f2e3e29a2bd8c3d7084a1c340fa81f700fa05a49ce95d6ae975ed41eb82e91232042421281f713ae5d2c0b497b0af4f5d3c7bf90492056137cbd357b581be5ece53585bb0b6e2bdabd8c2472cc60b3abd7d3d308c958162fd9281084a45bc8f892ed2c095eb62f5860aae97090c12b92d32e954e76212810b051a4e74168805301c15e26207820c9247091c16842e981be0ba449187150e3e0f5c3ee978901ca5aeeba78fa092470ba43e980df01d61f2c49185430a521c6429385212d765dc6bb88a4cad770f5cb5d57ab82d207daba2ca6b0b6e29b2136c41104d9248e17487d301be248c386863907ae07dc0b4977b2e6e2464ba256378cc21b42491c0df05d20f5c3ee87d30e4a1e54b1b81f503ee536c09e816d2aee5cdc49089192541248649085b71245466e8259049201e41347bf86410cda137c34c919b116d5ea635586a50902241caf897a307d22d2abd3c1e115e95e46454876aa03b1afc80e8f7d203e1374ba157718bda5c7c30588b11166545447c916919655d1e51185bb14f94c3651585bb154d48262a28ab485d31f4c06f80eb0f960ba498685430e3e1c6429396bb24122f4430b8223030e169c07587611da64f6ab5dc7dd01d6044cb9b8f7d2032407c4ec9118a61b037c98687d301d65d3c9048a68ac6f3e8c8ea5575945616e4554530d81be1f4c089832d204b5cdcba7901c85d31f4c07587910f2e1e6c17485430e3e1c4c293902524122f4430b8223030e169a904d71f2f290da60758368a04b03ac0898369ae6e0da2518c5b114610da688c90211efa409c812901f0b261324324849e85d31e6c3cb879107960eec3e980df05d2482438a832d0222042c17f82f905f64c341a480e51abe55d49ee95cb06d1) (ReplayFast.packedGroup 6 0x477e8cd89210bf651ca8e4c1f50a76021424081f702d205740b690d709fa4fd48a180e50fea18ac9c9962c8d934fd436451c380561c0c29d86851ada0f9c0fa8085090207dc0ae816d21ae1ac425a8f430a06248401851a98b9a5c4288fd11f0c1545be349863c95572aa42d68aaaa2af327cae48caea11b30542d68c12a04b4fd4a0e9142890709242414d6d8fa6423438187090dd61c2c8ab8d6d1d2e40928abd7b31adb35b4b0e508da11a151c71c8a6aa11b0f9c8ab875b005614ec9659341211a16140b281790b02120474b976701ca125c9c9862b29ba54145185157a2ae457e2a397b2a2af5ecc846c02b209714ec6b6c4a7124729bc2d98a2089374b2c21382171e8e014429d95f50d6213f4253849b0d93450c3fa86270f460dec19d87868ab73d0c25a448387f60cfcaf643e781be1f2c1dd87d307960f5c5348a7314ce293451084112c9d0da689585a081c310942948da506fa096482540df81c21c2c06f86fd0e121c0c015836907ce1d6c241914b1b4a1b2445092d92ecd120e3ad870b0dfa248cb9a908c87cf00ac06f80e106d21c2c21286fd0a521c24381860307ce156c29c87dd090640847ad89b1abe2466a2adc0e10e061c2c1f3802b01be0da421286fd0a52180c240962322dd0f9e01580df01c20da438584250dfa14a436e86e30e121c0c30187970f220f9c96c8539209e4dbc24190210c790f9e240802b01c20f5c3c883cb0f2e037c1b4870b084a1bf429487030c06413c8108f5b067e57c42b1962f04610da638584250dfa14a438487030c060804b0e84fd09565534296962307ce369412c8f5b0f560cfc1be857d06d10f9e38584250dfa14a4b11879106d2122c4d88f5a86d308cc21293f506d20b441f3945682ef40848af40e18056180c9c080df1ada038438a871b0e3e14ec2ad81770fba40848cd915f1f3b266c2db89a082ef180c29e85d50ab64e043cb879107ae413c9b7902102ee5e1ca394177ae1a16dc2d885bb1689038601580df1ada180c9c084251f3a455c8d4855b0eb6452c3898da50a5202f412b817102ee432c97883f5089a58cc16a929f01c146eeaf885a10ef2407a8d4c0df005635b4ba2519ba33631bc2d68c70a33716dc2d88c76a32331d42db8c7aa2bf57c4257901ea0431d648105157a702109438c86a50d561e3c3ca870d0a7a14a42ea910fa6de407a7cec02b01be35b43cb8f9d0ab65cd43898369211b05dca2b504f84661252810c2590cd1407e31e82912bdd3e761eb80df00565ecc6b6c603270210942a395f50d62587429e84fd094e12ac2ea85010a0635b49fa901f0e2a3e743cb83cb046653f41c091450461407e392901f0ec935b63ad902121211d963678425256e4fd48a1876500b235b280fc6cf084a1e5c3c8936f296a090c12482470eca0e04aff81772cc5406e212976c969717ac8b3427b881e459a06fc0df1696180c015875b20361c0c384827b22961b2445092d9203d1b26301908c84f7406c38586e30dd61c2438186fd16961d6c3e980df07961e4413d97372e9e1b2280dcb4b0eb61f4c06f86030056156c38f87192036452c84685410baa171c80fd767209d406e3ad86030f22443c2a085d50b8e42442c0823511f65cdc31f901b204e407c2c984c7093d443e1e5927506165cdc7d9901f1efa137c62250938c4612d22adc60327021d6c29e853b0baa171c28190910b0205e40b288fb25e218ac8d440df9696180c01585470fa61d6c35884fb094e12ac81090910a7a1bf438585470c061d6c35884fb094e12ac81090910a7a1bac27e848b2a9a457c06f875b084e37f41c0855b04923d6a848c5d50b8e1612810c17102ca455c9784b4b80562d2c81086fd0c061c4c29e85010a761c3484886d10eb219843d1904d11a608ba848c02b0c062d2c37e9021227a1c4c38a96250f2e0f2c3c894e52e6e5d3c8479093221e3e2484894d92109408637e86030e2614f4280870d0da2197c27e4b4b8056180c8108b4aa2df1e8c846c8d304614086b12823506593e769fa8f9d0ea61d6431e801b22853e76301904e9f335cc44864dd19ba2182a5a5d08d1f32151c5a587d3046a03943ee97371f3a408428990189f3300ac84687090e32151c5a597ab084e180c9c0978721964bc47cc83f5089a15049a588d3010a1e8c3a987590c7a12bc94f95b4a23752c43dd8c5b086e310a88cc26d0c2d42363e98b4b0056423488d91192592409288cc6032d3244628a7c5030a71446e5a5802b0c06109c88c872525921f4cb9b86d30f96432c1f9842d2ca24f6c2f587bd121e21e4bae51198d561e54381935127020cfcbd1508d969600ac3588725122e1ac430184fd2a9a3964b11904fa19641361f983e906f5412e19f8f5aa047118cb1d840f16c9373603288f49697180c0159625046a0cb401586032c4a08d41dd87cb16961b4c38183d72e6e407c7be8dcd201b137c5354b4b8056180cb12823507761f2c3cd83d70e4a150c2a38b4a8d93424c845908d21223e2483b872d09be19bc11e8c35133a1b226e6d5a10c2e4f6cb9784350bd64ca25a5d30d2a6e10c4b9b930d08225cbc8b388730bd623e452ed169150526c619f91c492475cd41b4402b80561c0c29a870909f65d3c88d90492ed63dfa48cc99922c226c2294c24312450da6212959086c34fd406f41138b26127a06fc0e52ebd)) (q (ReplayFast.packedGroup 6 0x4d04965832b0f961c6c189805d04ba00ac2a787cb1d2e126a12ec12b04ba5bf46ea92f107e60fa494f977884bb39b427e8055204a09740734e6d94621d6cbb4914b0b0a41343b0814725b657a47368c6918da316cae48bd09f3b01747ce90239d2e3cba7cec02b0a9e04ac507871b06560c4c02e87cb1f3939b67d1902310e221cc482881b223639b27cec53b090246ec772908d0bf657c47a194730a061d647ce508d896a1a3c8a58f2e9dcb255c4c489971dca26b27d1c435086210bc66c4e6da1722dda507c02b0a9e04c407c80ff0266283c2408fa3084e035cbc294fd0f2a1c9473694089f4700ac2a7813101f204cc02e908d0e1a039c7d180550eb643d627e8f2ea11b1c943ca8f9d9f46039a797cf2f0b7616e46374f2f95ee16dc57a4a0f8056153c099853b01f203fcb0e8f2f0c2618e45078f4727a618de31486370da1283e95f80e7270e3e8c3ac86d1141e42d2797d61d0056153c099853b01f203fc082810300ba1c94355878f0f2a45447d18263209a0dfc8a49125268e3e8c0738e9714165e12736c63927a65de271bd0d306f11216bb3848521e90976013817c82bb1064106405d87ae017438587030dfa1b4c015854f0f96057407f80f90a6a13ec12e87d30756109429494df01c138860d8926c84bb00ac2a7805d0e06057429a84fb01f203fc4cd919b1f3a57c480d87d30e061bf436987cb0fba0eac36e86e32c4618f4018825d0cd12856a3a802a941f17ec8cd499b82e21d6c9d991c8923317ac2f68bda8bbb0fa41d943ab933e151448c415d80ba1c2c50a405d8056153c1eb8a0f0e2a1c6c02e80ff01f2046486b81f702da057414b87dd1f42466c2fd9281006215144cd4297aa9a39b427e405d8056283c19483230e361f4c2a787cb25964d046de90db07ae0eaca85949520363d0cb5a85010a061f7414b805d01ce376422b85dc80bb57c400d918500b917767a185030bba14ec24091c301421e0c20489931312265c4d68965180f51448b4405d8bf614ec240801b00ba0974a3943aba5964d046de90db0a76454c18983d7180e5c040fb81f5028e061c5188e210ec20eac71b8f2f217220648628905216e52c45ed4f2f96ee55045a84e37a11a55046364e2186761e8c8a4874507d210b4a50908d044a209447c8e150f62106c5bf4c07a596436c29d83d7025607dc0fa816d02ba021407381cb0a06180c29e4aab980e382460c4a15a98600aa507c02b23be10941eb854f1c421c3488786b10f2a14a408280ff01f24ffc55594951c6e493c0188a0b942a283c2d68a0a955703e407f8103084a14a41eb813303ee2aac7974e218056477c1eb87d30a9e1f2c39281310206041407f813321ae4adc27e8e21292a466a710c1f702ba435c09984251e5e17ec8c89281294e58e44c98997131a25943a284391c4149de0b6825706f1493e0ae81a303e549362089402908312043c192ed096621028efc3d70056153c0998131016e07dc0b692769c6f0f5c0b8875b1c6e47242c381a3228147261eb956aa377007c00a80e6a30b14ec24083d70bf657c480d947301421d647d14a158b6216dc50a50c1ac220832825d23b2171406e0ae939a9557117472a4a318bd617b42f48c28936345ac55249238bd617b452f476588663772364ce151b060fec86043e7886646121b3c2e71d150d868b48a7a82ef333c67195c919bd037e725853a814312047a184b1255d00ae3e983e70142109406f802b0f9605dc385871b0e3e0c7429d91c309020d8486b81f703ea05b40ae8085237e1b248cd88d31e8606c43d185dd08ae0d9a364c16d084a12a4364436182ee1c2c015871f0e360f9c82597a682ef0f9c050802b0f9605dc37e87030e120d8486b81f703ea05b43b291bb2e891d9621285290dc6477c364c4a70d9213f21b0c3e7014205dc21286fd0a521c24015836123762284bd98a310eb657c46d2966104b23d6a1b0c4250a521204b118da512460964af88f5a82ef0f9c05084250056443c1b085470e2614a44d890d703ee05b40b491cb04b205dc3b249b1814210941b087130a52151c015910f07ce5ecc5188e97229617ecaf8877920364e0412c901e8ecb2aac8cd41778902109429487dd02ee466a1b0c3e701421f2c015910f01be1c9436783610eca07dc0b6914309fa26c492647658f9600ac06f80a107ce443c39283610eca14ea1b0c7250d7e031436786cd0a7612049a092cb084a1d6c8a585850b0258e47b3943f06c2539422b476581421b3424083e72f6612a43b284fca21f109438c870d1ada4d0429484810d0a1aac3c78795221d470e2e885db0a7935b638c8d6ca377151c27d8d6d8e0614ea555d1a90bf64e048dd49218bf6168a1b0c53b09021094afa84fd296a0cfc97682bd06f21fd49c940e1884a14a4b1180e0814335b41f381f702d20d8407290d70a8e1c2438f815d02da07d401586071242179c0508aab0bf606bc9c095d89557435c8cd40a1890202148cd803101425374201852286c31f4c8e4870b0dd61b4c8e18d6d07ce07dc0b4815d02da07d486b802b0f960d8449091df155617ec0d792c295572aaca9b84312ef60adcb91979f11d5477e24088d32c461e8a1b0cd6d07ce07dc0b491c90e161bac37e91c321ae0d8427e51c9805614ec24091c31ada0f9c0fa90d72392234c3d187530eb2477a926c53b0902) (q (ReplayFast.packedGroup 6 0x19e41389285266d3e367ce8f8d099a3e427cec4db09aa42827ccc4b7092e3dd625d84c91f193bd63c78e6d1dea12ec81e4c6d893a13046364ef59cda1e3c7ba9047100a3bd27bace6d0f1e3dd484f8faf099a31b4387851321593dd69af854f1cda1e3c77ad03d099a414a772c54f025d39b63558e3d896e125a6e8c993132e0ef44c84dad806a02426d2c039012135d603280909abf0b049904d578cfe46c26a1c78f0f2640ba636d0a1097642aa604c411284d285650a877d0eee350a50acd1d0eea347a507c4350bde52241364a0b8bd63e64a584a05824e02aa500c4232dc927c62ea85c70b0124ce49990b28307060ca7549a78bd637424ccd00521620d6484e499580f245524bbc53f1c95256e4ad9304926715b48514919a0ea12ec83948d188860f3c235487d87b21f4cb14484b9c1a48ec112455b90b248ec6ee4363ad0a0f7214bc5eb082210d430588b1116622e448288f910f252c43d884610ec21d141dd87a285070cec1e494668453180c86a8a4082f3102c51f40b98d5213d2050c07f22a101762208228805f156c29d402b81721f2c015805d005e109c2a78179062611a438d83230e160f2c1b180d701a2046474b92cb0a7611940b080a10c0608c404282971e5d028621392cb08ca058429d848123863a5c1dd81ff08ae43c492c97af01420a0c255884a86c7109c09582170206184c22b8362909728c42428fa307ba1044438887322ce43144828545109607f41128855262e2d0c1ca8b2a9097307c6048e09183905e6015854f017200bc02e879b02f2530c29a8a0e82f300bc3cd87970056153c05c8725142a036c06b80d12ade18e409880ff02f121061e595ba906f00e477a46f18242595231dc15f281918de2138d748bb3010c2ec432588420c922cdc10b2c89158e1a285628a671bc4aaf43ef8802031435f83ef05a90bce42582f2896701cc41b421d83fa0872241c04727a10ff6b218dac872710ec1c943ab8be654521b5c07d25a1097623b887c8387106471e41798c6e109c9e994fd070102e601783cb017200ac2a7805d0fa60ca409980d301b2109401787cb06d603fc0bc86d30dfa1c0c29a852909f61e5c1d58f2f29fa529cb9a8165070105e63e5802b0a9e017401787d301720ca41b581050206115c09980c3084a0eec3cd87250d7e1b3436782bf04ba031497688d102f2070c27d92eb095218f21b5c0b91cda00aa12ecc6d07fa2dda0bccf1b132d02e601783cb005605e4191871b0e2a1c2c18987d3005e01742a787cb0f2e1e4405c81030232566c6af83bb0692097427d96b509fa4bac34a852f0a6628c40e28e591eea5d0424184111f460f741b591668907185c3ae857d09060e048e283ed269618f45008a0513e257244bb425d87760d2425985672e6a269c7ba825d08220f741b5c87311f242ea05cc02b0a9e05e43858323005e1f4c02e87970e360c4c3e592cb2682470c095863b08ae030c1dd80b909665ad430b8fa30576166a05cc5852aaa0dac05c463b8a9e180c6ea853d07e60fa4281934301cd166e78d86cb158616cc5c244b3890a10447d184b30b7616dc5678e3d161112ce25985b9196a5bfc5db44b3960e0ba45664485890a34b42dc8b34890b16ec2db8b3682f300ac2a780bd02f1117621d8cce87fb3e8c15dc40f218105e6015854f00ba1f4c09980c3005e0eec3e58131020a03fc07c879707961e6c22b81790d7e03142cd88d105760dac1fe91a109f90ff695f85871e5d0aee0e184fd0c764ada0e1c6bf1e3609720bcc02f0056153c3e98131020a1f2c3cd80eb0266030c39286d31231038610196b8805f05e401583290a9e46e4015854f00ba05e419487d302661f2c01787030dfa1b4c070954d0755038619480d301b21094294854f294e0384a7e816528e24c0479740bd820604c2017c02b02f20ca4b8b81790056153c02e83290fa604cc06980d90f961094259870d221e1aac3c787950d4a1ac42948103020a03fc6d2915505764d2c01780bd06fa0fcc1fe83ff0676449ca7e8841268e282a017c2bb01a603642a7802f076a04f40e1845d294d00be2128457224a5e64242817d005e355cb5c901e896705e4015854f00ba0ca43e9813301a6036421287250d7e1b3436782cb057e03144998025004603fc29d91c309662104a5a8753209924ce772833b29fa26544cc8933085e5c92772c37b06f21d6c3fa90f49cdb0ca4a614e1d886238720bcc1790e161bac38186d300ba00ac2a787cb0fa604cc09880c301d6040c29a8919141f3a5c27d8f2e923324642cd88d10f7a2424486881b1052360cbcd48d1886a10fc621459b98da30f46268b771b060c54874914684bb31942dd8af282f3283c015825d023203e407f810306561f2c191871b0e2a0c4c02e854f02f2166c2138e972f1e08440b082968b37181c1a484fb0902454c2978533094e357c77284fd1cb23dd42cd85e72f164f6c86c88d1019a44643a29797179221c4826943a8b371d6c246976506fd05e602e90230056097407c80ff141e0cac3e5871b0626017473684811dca3cbc3ad914b0d1e234c25a859b263a00c40bc956d270d39b6015825d01f203fc507832b0f960c4c02e854f0c263b94797875b2cc239b472c976f06fd39b63ad9661270e4cbca108586893717ec92f425d8056153c29d8f9d0956129c507832322a6) (ReplayFast.packedGroup 6 0x17242c08671004a44cc2b6856f1b1238b48dd91711c9a36a44625133a21e009433891331dd947161be835b18a519ee1b796150ebd001e0ef8593000e19ea8ddc077009a0fc42e481e52dd245b409182169f3701e49b5839f023e049c7cd928aa36307649b651a1870a163430e519b918a45fc25151938fa63192251c67109454646033803703b6024a8c2d17f0f5a1eac4cf863d0d2246cc760487f90fe3a8a8c1cc6f0e9a31428bec0250d3145be1d8917ca237015c9e1510f9b7a39d286cc7171cf1430609380ae9b7b1ac46de4f739c524fe47b74f399e7248cc7b94dbd8cb600943d687ab0486267c383c6a50c7912f620183f1097918a6354863c804b009486c8e6b0992358209ad1931af6132c79e4025a1b20134012968b26ee04d47cc8f40897b048c09382d4826b43640129377009a5a2c09a84bd1ce904d67cc8f24804b04d403a85d121b2176c29c90d9096e100c1f88629015e048c0938e6b004a12f47328e591b420b52012d0d9026a01d401285d10f5a176c3d582431b7a39d2314c13500ea174401290d90f5a176c3d582430c521c1c7a08dbd8cb636f431e4707826a01dc86c8e4300f23b1404c83f907fe1c1c1dd838d075e299a314c4c70c511c1e86c84b70b92175c7cc8fe927ba11cc90546298c5239d409a807521b2176c2e887068c5304d403a85d121b2176c3148e751b7b1a042a0462987f2100c09a807500f20c1c04c80250f5a1eac121863d0cb6096477990f72e6d04d602690d9096e100c1f880ab026a11fc314826322324c1c09382d51f321c3c7a084bb1e4904d625b804d0156100c2ed81351b7a3796983811f018104d602684b7015a073405590d908060fc41fc83ff0bae090c0188135223636f4983811f221e0d24baa814503d2068cb298f9b05aa5b846d08de51d8a36dc6f48f1d1c3e08f403584772181379625d8db31bca3b047738e1b007a02d411e82e325dd36f625b804d015a43642e485d722324ddc6de93dca2b313642608f40a237436425b81272272446688c84cd09763cf288ccf1d09823c82887c40307e2097c132866105a9436686c957d1cc9423685982430cce42ac766908d1cb142c66c28d6908060fe418490b11ad5436626990d8a1eb120420185db07e2090c9348805015a049c06082d50062406c12f50d9a16639d2713c23d069202b40e684770806176c08f81231be236fc060806b00625d5409a8e27218315bc0ac50b38486196c83d50b185ca3102857c06303aa3fea7b8c5251ee142b69c88094a1571eb43d5848122dd429e2c9918286ef019c8ee426786ee099a852c7ab0f521a441d68786a14713646bd50a1911a233a6f6ceef253a486c6f6509f8a4a3cb26f6cf5d1e7a14d46f6418b83161f6a84ec69d252a35d284ccecd00ca3bcc7b4921b107a0edc6d68dbf111a199c9ea91b31e8142367c9868b1ed20a6403283711de5421e9db92a2a0fb489c6ab507b8f5a1eac240969ca0eb014c160907382324752837c7ad0bb610142e885c91e6a3c74240873ca04b00d401b8d96a0473b4482d806509be23d27fdc4d727cd3fa62638f0a9fcf134c26c8f209f8f13647374faf8ef216827cec4c71cd53e6626384d31e393e5e6d08f6e9f2b46cc7a74f938f5a1eac121847f0cce18f27c7c4810f5a1eac1218f8f0c7a19ac34592e522b23cb27c8cf6d25323ca27c7c6610cca3e3c33992df1db13e3e911931b1edd3e3633886731d893e2e7a28da11e79375e72b8e5b253a375a7c3c6450c863cc27c2c0730ba53dee155917a9ef301ac17185d29eef1f4c1ea96689be719146f94f758846084277ac36d23f1174e33985d29cdb012cabc4c6d87f65a3a4ccc421064e11c24bbc4330bda459a499c8731233206c47c818525ad20be2fc844704151af62c385590b1616042e194768b1701dc025858a88db20bc9df401d896e1aac3c586830f1e39b400e8015003611b402c804f123225dc8aa827f18da3d9c3878705052a1af4848915a92331e3c6a18e6d08da016402789330f161e4c02d837f00aa00cc25b89990e3a1c3c38282d31dea24647ba8f971f263e2c1ac82ab185d3dd6264908920fa4a3c8574ef58f1e350c499879311a607cc2a78a20933324cc1bf84b718da234c0f98aef1332136c7cb83591f0931b663684c909b642aa636cf9109823e3a499c1e103be3de248ccf85099241d2236ce6d096e350c3c9878b0f1e11b47c6804b009a246497b89770efa12dc48c88d306fe24cc2668f7720e524ce4cc8ffb189d246663690ab099a427a236ce6d096e350c3c9878b0f1e1c3c38e8ef500960124026858706fe0b4c2368977123111b67368ef5009212dc38e870f009a0b4c3c5879300960dfc2c38033003600746a1878f08da246648c8f7512660d5c1ac8fe89267314c61782ab12653dde2c390a71fce0d642b88c529eeb422425d908688db1aac34187050e3a1c3c6a187930f161e3c97b88d30a4e1dbc185854f0a3a18f405786bd039a0fd41f6846d2e6e426483c906f1ff20e34a154ef5896e1c1438e870f0f1e3dd47bb4e6d8f1e3bd47368f8d0e1e1aac25b878f1dea39b47c687050e3a3e647bbcf771f0e149c7bd897700c2135485190a520f6421c35a8f9c9f0f135484f4f7b89aa3f1a7bbc7050e3a1e3c7c78f931f163e5446985270d6a3dec7bb80691f3a25dc7c34f9d85ce)))) (q (q (ReplayFast.packedGroup 6 0x1c7c982c511bb42cc05c42c5800e150c89c85db0ba22374162956309f50b1646e800726ee150c9fa91391f26016c01283f107fe1a0c27d96db22961dec3bc93632dd6397c7188e75058a395a6c8c6891575237600393f526ee199c23f87ad0bb610142e885c904862372353c543000e3e4c9bb866708fe1eb42ed84050ba21724121808b22721a9c9fa84fb11bb1a0c39e914a916b36fc6d38dcf1b9a36ba341c0070cce016c2e485d7250d19ee88d85848b13150c55d4573a272001a078c6732139025e1728dbc800f025c00380f121663c742b9850d1e8915ce00390b30e1a3d42078c00701e239aa161c5db0ba24632078c5890cf603c41618e790902025c3d687ab048655bc330863d0d1613e62878dc6858712043d687ab04863ca479686610d1618f2078c025048603c47948661058615cc8558ee705323b0417288c881e319b404b80250c8a1a64463910d0a1e21ec0788dd727f213e2078c0250cda025c3228699118e443428782430b52000473c956f0cc20b0c8558dab01e2369a33dc589012e3d94792956f0a1e36fa332c2fb23851626732850d012f025c00385891e8219943cd8f508ccb001c358865b004a1eb43d582431c023c2c1fc83ff0d061a1c7a7916f1d8916268598e75012f025c2c48e6e8c5301dc9c14589800e39ac2928e7c897b01942e940979cde162432080250cda12f43148df90cf6025c7738d6b1dc600ec6c8869d221a23341db88b510f637047138efc812f39bc25e867b1bf218a4336858911ba36448868ddf0b12190400380250486383c34e88c5119a43441db8dfb1e621994855906f012e3b026fdc513004a00ec0f0887b1b823fec0308e271b9641d46fd4e27848619949fc8e269c1f3c1c78b887b27f2385a6efce6f0b1212f431488dd1b2200943a2910d0e3e3ce26c8c66d0c82009499d48dd8e3e364233dcdf90c5219b42c486b5004a237446388c5221a43442ce8e5b0cf6383c6ef8d731b12144c7518d511dda3562707d25b22a5377e33d910d0b1200946ef8ebf1d823b642898ea31b4e383c776c2c11de9377e33d80251bbe3bb233dc7ab0cca4fe433d4eed8a4e37ea6efd10d0e8a377c3c88f389bbf1d1434b871f0f3923762c4864122f918a600386291dd61c7c7a8462991ba396a25ece6f0b121afc6fc8629009a01ec2749269023e12f487a909304c518a67378df9062619b42c48641004a100c1fc8ddf1ae61a7446290d11cd218a47604e6985ca22da6efce6f0b1200942898df9253223142ce8ddf1cd20b6c17291531b4d39a63368e690b11377e0129299118a16747378df90cda162435a8ddf0db2388e16d82e522a635a26efc0251cde4a6401d86d31bf223341db8ddf1c45389e8558e0e9c47151c5354ddf8626100c1fc811b1aea0244186806122a6377a6fcc0071cd5162600385891e8a1c4c7a84589804a1eb43d58243090242cc2c48f251eca55bc33087171b7e42ac31e8ef300823b34335868b1ed20b946de8d7f009a01ec27492691c4e09926dec0652761162629290d90b1126962d4910122e12376274812724d1162646e8589134a15cc7b649a5804a19b494c88c7221a15cc4d2803b008236044028dc2934b15cc01289a504c619942d48f6e934b01344d248dd804a100c1fc82431e523cb4773866121563b0418482e511ba311403284e91ae5162601282430b123e4433090ab1f1d16262c48ef70e263c0a2c4c8c521a2090c2c48f6d0cc242ac76a929d0a4e37e24d2cd8110f622d47b94589918a43442c4886388060fe4314d13122a5162620183f107f20c242c4871305aa3b4440282e5116e36022c4c0251cae0b9445b8c4509d236422b9c7ad2c6d0b0e3d6866105861b421b6c06d119d001e0038e6481731a0455d400781721434711865b10c6051c1b68025048615ccb0a87ab0ebe1e2c3cc83491ec63c3c2b780068ae7051c3d687ab0b92175c2c48f611b7a15cc4d286289c47218c0128e2301720db46cdc50d1ea902e6431836d004a090c05c8f590cc2366c7aa8e238ce24ad26cdc7ad0f56388a05cc863028e0db424e80250f5a1eac12196151b3619942b78c6f134a02e2711c6a50d6238064cf863c9b37218c0a3961506da12740128d9b0d2e13d42b78c6e9b37218c0a3961506da1274012850f1bae15cc63789a509ea366c3d687ab048655bc33086291b7d232e8d58aba90c717242eb886327f216044654dd79ede55bc6e54dbd8ada31ba465c8cb06da39ba465c86327f20db424e850d0a1e232c6cd86fb1575366e32d80250f5a1eac1218f6f1b8646f477b8d9b0c7a1a1c3408ed11b5320fc7b64d9b8ada2692465c50f0a1a366c4658da91b7e35440338f331be5232e2c588ca9b370db424e84f4919736a46cd8071119536a6ab78e7891973bb46df486386da388c286850f09f338a4ab78d96817302e431e43c58d624baa1b6c025221e19c41b693f91cca45c496788c522fe47ac70083c51c5e44ac8d98e0e878b19c4853436da21e19c46de849d004a1eac2e487a90bae090c2c08f871b523cc434f88c5119643448bf886323d638fc6eb85711c3646ec27c8d732306492c1d0834906da3cd42c685af1e0e46141e2862324d5375e79885d70b92160401283f107fe31bc27c804d2376386c6eb91c51e0d375e20183f91f364dac08f81271bad36a688789d90bae) (q (ReplayFast.packedGroup 6 0x45c605496ed23b1366e8b78d9b1e4a3f9c0038e9d1e520aac201831307e20b4461a4d9b862645bc746800722e2192c8be8669230a366c28690051f4a011ca9e5185878a1eb43d5866b0c7a366c12286730a1a3b228bec7971d19227e32580470556227a8b8cf591eca133c3cb83c51eca001c3d687ab0cd23dbc8b8866b0ce618f41228ed0a2e3001c7548047134945be3cd8e8c855b0ab46d1513f808e443489b80970e9a094a899c663215544c61559366a23f048cae8510f918e504a880c3f907fe1d848b750e3870e167c29d4205878a112c146833b21c6438410283ef2cbe00c4b9e9690a1fb12bc95650f987f60fb41bc4f2385523c8a87ac3c501ae4a5a736c3c51cda00c4875c0d102f516be87585af18f216cc63b45af8b7216bc63e50eb95ee2bec2d68af89a6b185c69a40038fb2000c8cb50d98032481a69acd351a7216bc59d50c7997e16e458650b38a9213f2858c5c321b5429e1e493a0a13b07a43d250998a865cc2849c40b2125425e23a8460a1270f0c230508d8d621c9283ac40f11b940460759010a067110c8194fc39f865b5484b506f888a0c6487f5041a026417c1788fb8a02340447d94999888e266281fc32728d140de06d82ce9fbf15447ef5035831e11fa819c3c7277540963e986b10f49408e082830a9fbf1ac43944fa5800e40141558eee9eef100c7bb4f93a1f245a27c8c43b11d53e3e07594589f0f030c097415d903605727bdc50f0a1a3e927bbc00705a13dce05281309edb1064156820c9ed31d948638f269ea310444bb4f3988921f34a654f3388aa0c3a2adc43d0ab53cb600393789e2b11340d493ba9e1f1d6c8d74f0381b604ba77dc0db06520b4a77ad4bb29e93bb619594609db31154a8d4de78676113c6f34ec18bfe5cfa75fc0a503ed3af687490de9cbb1044acb4e278a9e414a707c44729a53806358872a9bf71d1443e4841889e21026fcc0a52f55236e2f594b0900f0caca3540f391b6201c079460f8bf2178c3074ddf8c9a3dea6ebc2ab04dd37362e184649b7b19b4aca4481884249fa23fc5ed0872447a1e2c3c5090211fc6de8dcd1bae40c426390349baf0f1425d83c5090236f46e684d3208137362408dcd207e1c648234dcd897611fc81e8719206536f61e2848108fe133426090309b531bdc7064d91847e090442a499f883e3dda1e2c99f0a8e0f1247ac41f08e1237621a84609197144481b48b5883a206c47c90bb1b051cf6287850d0d1d1bde87e95488d4f1d140a393ec8d1f5354aa4468980924ce2341c66f259d1a0603c926e8cf7018426e80908b13018c2c4464180ce00e48d14589807207540494573884653221c7c38f1fde165c822438f8b2a164c7f9437786ee3f5c2b68fde86ef15c42b79038822b045482484c7207d045626c84c1208102e63238ef8812f011c244402580b6001c72e93fc800f025c737800726ee0094333805b2bed009600380250cce446c2e485d70b0a4fca012c00727ea001c2b984ed004a1c7c3d34025800e3e4c05c86910d1215cc27684ef004a045484c8d7e822b001c2b984ef1f2602e4348868909c2009408a86a1118a43441bb8ec51e923a9c7754377800e3e4c335802506ed04563538d768173001c2b984ed071d025e0038f93012e1a3c2a18d90812f025c08a80b90d2e001c1c7d14b26ed0dbe20e90eb2a91025e08a8097000e199c2e485d708e619ea162c3cb229504569fa80068173025c003857309e239d204bc097000e1a0c9fa40978172001c7c9866708fe1eb42ed84050ba20fe42e483ff04860b1404b8d771ade42ac39e868b1ad20ec46c6838f2161025e05c80071f26025c3498e6a812f0b1405c80071cb20a647c98097211a3d047758ec50d0201941b88f48812f0b1405c8115000e3e4c33580250b1255bc04b8db71dd63c2c76280351b7a019447a82e51e9e1a247a440978d2e001c7c9866b0cce11fc01287ad0bb610142e885c904861cf4345836f0c823b8c78a80971d79190635088cd076e554a2c4c0071cb20a647c98f451dee3b44345806506e23db2162c0b9022a001c333847f0f5a176c20285d10b92090c89f8f451b023c4485990ab0e7a408c7b240b98172001c89f81151cf102e624e85430f5a001c23f87ab0cce232c08a80071f260b1405c85891dee3bccab786811b56203477d4589804a001c7c982c50172045433585890d021a247b2956f06de465a2c4c589000e009441f8f690d6244e205cc49d0a8602e46bf42c5804a0b1432086a79ad635a441f8d848c83045401280670b124e4404880350c8255bc6d48ef68c8336ac41f8dc68b1304547688ed52ade20346d342c58d2e04540038f93004a1a2416280670b123b44ab7836f27e1162600380671f261a2408a864100ce00942c48d748c831a5c0038667004a00dc1b7956f20b638a447a911b1e21162601291b686df001c3338025006a409488d88b4858b001c7c9868926ee00946b48d8d00e623d46b7836f1b124c9477041158a86001c7c9866b004a176c2e886bf0d4e0b1446e81151afe19042c48d770a6e1a348f08d688b131a2c3924115800e396435f840307e20b1416a85430b1237340038f9326ee016c23f85db0ba20ffc2eb82430a721bdc03a8117016e045405391412e924b4c0a245898b1237360038daf89ca44e246ec0070a8623747c942c58a86) (ReplayFast.packedGroup 6 0x26d49224763800e36843b193a90a4e376a3b1c4d31b651a0e0038e471d5207a49fb911f1b851766418831308060fe41848d691b1a36146c4823d0ce6388c396869b131e231c92287130d6a360217bc13505160c4c0378e8d0bb21a0c3cb883105ee3e647c68007009e131c7508ec50d36231c462913721a24fdc94e8db71bd2048c8ea468389f23e622ecc135051601bc74687970f2220c440688c522fe17647ca8edc8bb3175c2e885a10bb2175c2e885a1000e203446388c5226e43449548ea11d8a4fdc94e91c11b6e37a47218123009201d40f480a88c9b4fdc6d345d9a55235da1cec0071ca63a1c73586472496487caa2428b826a3a34037828b0f220c4c4318d6109be17442eb85a118e239ac033800713b2164c2ca8eb51e6a393c424880f1b9e188c92e42f7898e35da145c7910d020a2c7438e070d06399209ac1351cb50a2e1e2868100f2091420185db07f20ffc2eb804f26e63e6c6f2933c826b3a3438f806f9d1a2aec0378797106101be0378e8d0c9a213c55d8d491cae01941dd8007026a504c46388c5119a44dc86883b7116e10dc3c88eb51a9a00e412988ab01260cc4b64885d03ae0e7209acabb0c9a213c72b910f05ee0a2c55d864d1cae19cc11e9137026a491217bc84f13390a2e4278d490f521d8c63a41359d1a04d4326916f0bb2213c55d806f1cae1ea463a8673000e1a7c46288cd21a20edc45b86d505163d747568d4b0072094c455867b05ed35260378abb109e3a348b781350c9a17640038d491d5a3b54323806504e535260378abb109e3a340038d7f00ca35ec6a487911d6935fe3268e569af719b40038065254a43444628ee11a921e5c7584d498c8e09ca037cd611576213c746916f026a19342ec85db0ba201bc29e45d385e201ac2e9406f800e0fc42e883f900ea35ec6a48e5b08d238c41058e571ca601bc95d864705b6174a6bdd1651a93047472d4abba2de39d2427d16f1f8e3d5426684db22b23c946bf807b009e49bc4274857ad9221ca2ecc70b1de63bbc26c870b1dde3bcc0038e950c8e3aec33986d30f2e1e4434f8efd1dfe231c462913721a217648e08e131c76162c46683b7118a434446391371de6001c74a86471d7635246b58039116e19ec455885704a50bde20d82f69063001c32386431d612036a09869f0cde3b72332c4df2145193609a8e8d0c9a1c2c72d464d826a396c55d82c38cca454a0a8d10b101904d60a88135009e4b741614641a7ee19cca9d44cfa30a39f473a93e51b3d0b0e0a88135009e0b0c32084cf0d02213a320c04f0ba20fe4b768dd30151133e418916f02a2461418984f908060fe43d484cf05b60c2418386d301d614d46bd82ab1eca3d1476886471f09133e8b78151230a20c418984f9099e19048e1864d0da6191c6cd82ab1bea3de47684d9b8c8e1ea465c8be529c624344148e8b1ef2395a267c8310586054409a804f062613e42ed85d10f5214dc29c86d301d6133c1568d7b997251645f242c3858604d2418c1350bb617448bc8e8d22de054409a88310229213e2e485d725f520c602785d10bae4b3432091c325c61e442d2480d8b4a392a326cf650c9a0aac7668df105c601ac18b884f109a44dc3ff924322f5190618985350e49133e2e883f9022e45c209ac15122de3a3400384cf101a20c409a90051d4a3aa46b28ea100ce3894019930e826b190409a86a1118e231489b917f1156000401c88cf1aed359e33893568c833d547b28d7f1e821934262864090631bf455d480d800e20c495f86fd1ace40146b28ea11b4620347564d67855236fc6a891f51b6d20c6189800710622acc6b38ea91eca47d47a24d6795660ab402a800705563a947508067261d2ace0038d6505563602267ce8d22de054455984cf0d9639e2418cfa51eb1133e00388311ace40146bd8647007222ac89b88c70d3619bc2674d6790622acc18984f91ac20c4c26e8a7d246e1c92418cd671566001c7528f651afe193401c917b1062214418b83c500aa0c4c27c83f1092e12543158d9b1be2020405b8e3301cd366e16d82e322a63b326b3cab31ace3d547b285111b7d359e559831309f2366c156831309b2359a156c0071b760ab47544dbb85560aa46e14d678e4a359c53e4d9b893a0c4c00390051af636ec9fb8f23105a0b6c8688d9b22a63b226cdc0651bd92ace18984f90f5a5ce227cc00708060fc416792bf1eed05468b78e751b363a3400387ad02a2401479080470dfa3d7433684f91fce1b4432e89a51ec113e600390051e42011c14c88ab226e231c7f39298899f1e447b141519b363a3473281510dfa133a161c07b0585133e73e91850cda133c3d6850f26ae231c89b826f05321b4432e84f926b6470a27cc047134a372a0a8ce8d1b36399426786450626001c3d6840307e2054416786d10cba1bf427c92990a1e231c6d1913f1b9505461e28e8d1b3639942678645000e1eac8be81511aca46346c28ab31b1244fcaab518d800e359402387ad0cda4a64463913704de0a64368865d134a36220a8cd9b1cca05448c2c0071ca50546746917d0076133c32287ad0dfa39f494c88c7119a443489b83b7012e09bc129809501220a640a880630da219741e282450bb6174429e80b7227e38b47268051219945f672b84cf0c8a0c4c003840307f21bf41848c4505ca3ab46c2804701e1))) (q (ReplayFast.packedGroup 6 0x1eb43d58eb50d2218f431f849e8227001c2c685930b2a3ad48528e34815301bc04b8151000e0fc41ff80a921a60de462883c5099e191c03782ad02a21eac3d68245012e02a4331863d21a61a4412781131e160d5c70f424f85163c62054c3c5099e01bc1568097048a1a5c3d687ab0152197c31e86910f4502a603784cf0c8e0ab40a8869701523c447a28f6f0ce247bc1ac88c7118a44dc8bf87a304a647ac0008e47094a163485240a9800e0ffc1f8806f06f6133c32382ad012e0544127864d06ba19c48f78059118e2314466913722fe0edc12891eb1cbe0f141228359106e372c7268d89010604f40f2803121d602a2127c00707fe0fc4037837b02a2314204bc151055a133c0378e8d071a461432380971e0e3c7433891ef118e2314466913722fe0edc8b991eb106e386c71f858b1ae5025e72f8647220e093c23589d91e9a0fdc02386470f56443489b809704de094c2b383490ebe19743658f4488d7191c3d58d771b123c148f78349118e443489b809704de159c3af865d0d963602127c24f1cd50fde46395450f123d3a127d38f220e191c3d586711e0a47bc1a488c7118a44348bf809723d6159c2358e2d0f120fdc3af86f10cba093a235c3af1c610fde3d58e2d1b2e1d7c289865d1c510ebe09e81e500961fda1c6c3c5055a392c3498151048a133c34b806f0f5a17441fc87a90bae49d48a98c752a5e1df45e987a31c82440cb3288f718a252ac637424f9c52384c717866f113d05461568245099e1a5c0378e8d000e0e343a281511fce3e6485587130cd10546746806f099e0ab41c68745000e190c26f84c709b2054475087071aee3cf46d08f450e123d243369595118e44dc128824f1b6e0aac3788eea82a3136426f838d0e8a1a5c7258151075e3d743d1877d0dd644521d7c525075e36120a8c2452156197c26f81511b020ebc38c41518cda137c35a81510cca149c6aa9595118a167499b871f1ad5054636982452156197c34b8151075e1c921c6c245071a3fa478b84d32156198c783438d89be0e3412284c709b2134c23583f70c1a19048558f8b1f311906331865d1e5118367b08f971e6111ae26984d9098e091423590ab0c1a198c7b88f608c1b427c7f3446b878a1eb43d58f991e9a3d2433191aa87ef131c003866d07ee3e647a68ea121a6387caca913b22e50fde26c84df071a091485583af1ec2198c7f343af90c60546725815124ea430409381b112b50e361228d89098e134c6bb91331ae50ab6267806f1d1a001c20183f107fe0ab41fb8665075e11ac1c684df1aca36242698d730cc6434c389925d06f235646c08d5105ae0d5c1578c2e88d7137c6b743af89be35a21c6c00707fe0fc43a2837b07f2137c6b28359098e19046bb88d3075e356c1c68c4e87ef133c03782ad1cbe001c6b08e571ca607844ea91010c8e39ac74388d307ed0ab674682ad0e3e133c7e38e8d055a1c7c38585db0ba2556c38f85d10b921834639974f1cdd0ab6267806f1d1a001c1f883f907fe11ac156858b06f23e747298e571cbe381c46983570762214c74342ad87f20ffc1d7800708060fc47ce8fc71c62396c72b8e5f100a1c4c1c682cf055a30c2235c3f900de0fc423583ff18ca20342c583af18ba38c472b838d1cbd2036208806f1d1a001c1f883f907fe0de4628835d0e8a1e24ac783b11206317443c8763877a59ba1fbce5707ee38c238cc4d91eb11c1e263864c8d0746143b18e5e8c9b3d341ac8f0a899f39d4746871b099d19066c68d6f07f20ffc6b483b110a5133e73a84cf1d1a01bc3208795000e100c1f885c90bae1c1c32c86550b020b443268efd0d0635ac773856d09aa3412326c5d70b92160400387190c9a20347588e9d09aa460a326c5d70b92160478b864d2305203640682ab1e523dbc26a9106901b30d4617835909aa3cc238cc0071ade35945598d711b111c1e3c78641000e100c1f883f907fe1c0c38382452c860ec438687d305a21c6473b89968e3337447714707878a1eac3d687068c9b3c1c26a8d6e8c83001c1f883ff0c81133e73a806f1d1a001c1f883ff099e19063ca837a899f3a340378e750c9a39441e283f10f56203400387ad0806172438687190d561a9416886410b1618f4267846500525d5a326ce8d0f1e1932418c3c12c9d20361a4879506ba012c2e485d70f1e19340f2813d030239442c0476386b23a02341c0071dc63a541ac8efc8c9b175c2e885a525ee176c38187190a6d0d76003835d1d323ac41ad8e0a8c8332544dc907b22310d768c7835906ba385a267c007055a3a546d582af1ded0e765dd8d092d62350217bcb5b17fe0b0eb588c1a8517001c75a83571c5d054697f82c280df01bc55d41358ba2175c0a8406f85ee137c7468791051604d417b806f099e14941ce44cf8626100c1fc8309188a133c8c945d980ca3692267c31307e20c5461a87131eed0bde145813500de45bc74682f70a4a19042ec88050a4a133a320c31308060fe4184800707e235a46c282e50e260b445598c2c8bb3149400387970f2220c42ec88050c9a373c76e86411d69193629288310626100c1fc8309000e19bc34d88c70d0644dc3268e908d0719bc201831307e2001c167807b1062149446388c5226e434494e91c10ec60ab4341880d27ee45ec6e380012435203611e80071d5a3ac417286b50e5a) (q (ReplayFast.packedGroup 6 0xbac85b8bdc9b735ab446d8761081e091423083bb0d760ed44128187216e259250cc99112ae103c6dc844d1b7656bc4a58e0b0ec228644a884352d5a236a50ccd511431382e122824907620eec83a8951143316cc50c494b90e621dc40d88f9112a21646c1894b0bd2381e85d860a9beb1f2c6e449a192ae26844c84db9848a09241e88db893435ac44d04df1848e092473d8e7d080d37b6194812e9bcb103c41290c52d8621c46dbc31308c527de4c889890d4f1094124824306f61a9c1bc49ed8ec2480a4f1c3bd13bf104491a87b0939717b46cb49bd8dfa0b4a1efc6bf2da50d7e6db83df06bd2616198835e92e7402c7d49059205240f44b7c2a91e1925a62f6916a9283589c230493b881e5844b0449359d16591ca7149318bda118415d887110ee030c8628895044e182c07585430259247e374830892230bc41739076903f091412384511bc91bde2f587bc872f091412394848047518401189888473241443282e10f79008e37b8445131a08e437b844712ca008c4c842398dee110c4c94023804607f420b86f7085a0cc4142886d2c31008e40f86f7088a110c224842d0fa624c40fe85ed004627b44e589f713ba105c142833110aa2094a34916b12a1008e49887d30dee08e4a348443088a27442238023005a070449d818f1fe908e640f89310bda1f4c37b8443088e10b411c8023005a25a43dd94e30e5a19d436986d5123e1d2ca3481c1072e250448888a50b665e421cbc417048a0cc449a9079072e3fe249ac1fd048a090c17282e120da3fdc436818f120624d415587b2927b1b4c7e182e705ca3efa48fc7d3103e247ca348fdf127a16ec4f1496992621f4c37b8443121a20a44b489df28d2569449e4969921223e437b844312d245a44de4969921a20a448481fd0dee10b419896c928d2569449a49318fa6207c37b844508861124223842d048a25a44b7898512e625b420d85eb06620a144988de991ee45a2498c90510ca1ef478082e51dbd207e2fb89a88413207c10446f78dee0fc4a3146f78dee1f4ca318423083e51a44c4802d003605ec1218957132224c40a68fd305563f4237bc0c50dee43c26f2c101060d1bde4c4842312ae1bdc7594ddb848e092421085291ba75e842034dd18842006c123824300520c9caf2460f8fa2183a2fbc991298a255c3e896b10bee26826e7c81b11f21aec8004dcb877a371a40bc24504924b1a2fbc5f7102d371eb6196709b8723e440d84170d7659dc8384dbf886610d44c24dbb848a092422681bd0efa0ee26dbcda7295536ce0d892729b57215498848f18b42168c3b0818711e1369e4818879212536962fe96c482fb006c016824904860dec1bc875b02f9368e12282490efa0ec2430c35722e6077c4304d9f88960c426cdc3bd2925365e9e482249b2b3c3c89c91c89ad7007c00a8d6a9b1b0cec1e4837c9b1310c418a96fe9b0b1b4c4754d8182064bc26bfc6d30a7535ee18a8d77886635ce3658d609ae3567c29d81870da654e26b7c315230d35ae2fc885d01f608c26b4d4bd116520be21185e3286a20bc2324d658c06358e86595e30c99313e2b081b50b49009e0138021189d20be4178c6f1d253586208949908c5356e25389209ab30f5c0f840f381e61b626aac40f1d7a41d26a9d0c5216d354621a8d4d88165aba6a5c81b11f2383487287b08de71bcc37683f685930e7c94542bd857a0b24203409d814602740184d49a5b2480a63ac041091131be05b805107893196865881387d2085a39cc6b70da115de39c85770ebd0e260308035011904ee09d83890672204c0cf41599c1a05646c14c5d8c021404376853c8237046c8ea43c5878a4332627c3c52f0931161e2901e95770f14a7e4ab3878a5d224dcc3c52ded1e0e1e28782936b0f14b99498f878a39524adc3c52ea9234e1e293d2913f0f14b3241b9878a06e2431c3c52c1521761e292d290a70f14b67477f878a1dfa427c3c522051bbe1e286ee90930f14ae1480d878a51ca3fbc3c51eb51c661e295648e0f0f14ac346df878a4a8235ac3c523d104361e2810c8d230f1499a4683878a4e62337c3c51aa519961e295808c9b0f1471943fd878a0ff2320c3c51ac518fe1e294b48c7b0f1436f460d878a3d9a2e8c3c52a5105be1e2816e8b2b0f1488e44cf878a503a24fc3c5294d11ae1e28f3a86d70f141b543ff878a46fa1fbc3c50c7900c61e28030874319cc032864700720e8495283f701260efc9b0941287ef191c8f143a18ce60e3632392b0858f0b1c839435d80ca50642ec42ad8bfa3652145c3230615047e08f943084a3013c2728496849f0f2c8a4421f80ae4dea0a8c08304560ea489240a9843e502a04bc119042d01be0378097055a091405490ab0cc6001c1ff83f106f6054462882452156198c34141138072018c04940a9878a025c0a882ad048a133c34b806f000e1eb42ed87ab0ba217242eb80a925e619c4089824f06920944348863d115a18fc1ae91ef00b223148bf91eb0742129471a8d6500be01b48e883ad027a07946ed810d224909462eb85db000e17442e492f302263a643d587a30cc6434c3af8e0b0ace077c99585bc849f0ab405485d70bb6001c2e885c925e6044c03784cf012e054434b83f107fe093c3b085a11a0e38dc3d1424f878a0ab405485d70bb6001c2e885c925e6044c2678151048a) (ReplayFast.packedGroup 6 0x45c70b44d78a6a417a1c6c3711f72120c293904486e30b8c1c690511de2415c1b884d71d9e09ba26bc2ab1c450dc6241904504e23e04275807b0d0a01ac075905f005e14041b882990556416c32a86d0871b09c47c0838d1f4e01240358483208a1494091905f0cf2486c41c913704de0a6407180b31ea50e360358483208a50cc41690d10a1e486c30a42718906411401c82712076135c26890510a4e0e347dc44d789ae415c138903b0072120c822838d1f72149c8288e0b20be143471144d784e240ec329803909ae03c230ace3320bd09c60328483208a09c482b86730c2a486c94e905f0a6a3ee230ac0391072434489b8e2927ee377c25b8fa7257e416a138c03900ca120c82284e3116e38b47dc82e327c21fc43f7913721a2377c138905b0c2a4afc9d48fa69c5b120c82285351c16417a45bc4db1c5a41421c6c2e30906411471a8ddf20b60e3482b86fb0e1e417c82884d11c150e3633984d7071a22da71ac065105a20cc86883b724364f8482f84d11c6714948284e2d890641142938fb9279a3e9c7168e318a4a417a716c6792749120e2418e2d09923e02716c4831c5a12ec81d4e2d9ca238b2382c70520bd120e71884831f0138c601c923e9c5f1c3c82d4e2da0ae131ca0b4e298c8e4be2241c483282e415a712d3251df1120e90b8fb900ea38947d380492646045c416848326ba40ea712c83f20be4e2401f8ddf1c471bec82d4e1f8cfe01cc1d78839110e4a948d08d569c37169c1c78c709c2f4d6c9af90569c2701ec707c4e50155382e2ec91a71d4d37ce33684dd1ed64f64822806322163fca6f8c11d1bcf19c46f992cf118a3f848bf862923d63fca6f2c1dd03ae3f846378ff29bb71dc41a183b29ba31aacb3a4dcf8f4200743d34dcb863a43ba6e1c231045e170c4094dbf89aa4a426ddc019002a071a1f7c203093e0fba6dcc4350bd65af26d9d50127ea0dda6d2c59110cd31b63be967c989f1d6cb148d94988b1f2ca0a83d10eee1b6c370889f0f412d2e20789f71e4e07640ef904b216d27de207887110e6431440d90b703a6437a427c3cb109d0af600382bc93bb001c9fe421f800e087a4edc41f1c1d27461f98c6c939f001c9e54991800e4eba4c1c00726f525b61e88db28c53012c31449618bfe313a013c019004d257e1e58de686db130c1b6405d8be60172337c3f50cdd2576003939692ab196cb41493d87e23dda150c2af054124ae20e967a84d708f413542f390ee0bca48ec20121cd213e225884e901b17ec4064875a27a413a3e4c7f718891c1e20588748ccb0f2c33246a787ae5b6a341c3d12d51092612487068cdf100c34145f78f9619ba22dc3430e850e5e2ac8d5a861f21c484942eb88921f3418742e188665dca16ec3e91ba903164c48397018a0b720bec313127a3f341719082818b10841898529048e090c167817d01b617dc48e80c50886116a062c3130d7e0314175824505c2273c4ee89d1082e1ecc47b90c5120a1f4c80a933112da5a8cb2b42e1848a0c4c22d84470f920b8437e9011169517de189946085c340541718fba82fb05f417042eb848e09243d48449080d05f6210946d07aa05f2170c313048e090c21082cf018614a435f868f12ba105c6e887b311ee4314210946d0fa617dc49596a7064a25844af896912a90b761cb8989048e090c18982e10a520b4c85e84090852265c4c880c30626255c1758431057607ec06182450486360c40c882112064b5c1a7835910ca0b747fe42eba95e255c12186a685c30e5c4c4899706261afc1238243122e368c4ab94af05c2276c34780c3059e1094175899085c3091c18982431b460b82353c9db05d717d417589d085c310c44ab840f03f61afc12282432a920dbc47b89010776119c3538e0d13220d341ab886505ba0b8483686fd20d525fe1dd922c88b70c4c35f80c521e2091472b8e8d05ca1bf46f84397931209141cb86eb20dd0e5e4cb8989048a090c1898397103e116c39f8dbf12fe0eec4b289f7135a3794b56893492ff103c1218da508c1116e12182471b46255a1cbc31308b60e5a2fac40f1b950e5e12182472cc60b3c1f4839688b7104418984290a521afc39f845b072e112c4d6899328a25b4a22dc3130e7e1afc22d89ad086a54c222dc3130e7e1afc22d89ad0bea36e492689088beb1cfc4d685eb0bde36ec4c1897f0bc617d26ddc247224536e612282470f7a1b4c184845112c93696b6188729b4710a481b4307848a091c18483070da63e3a6cfce8b05ce538a6cdc3312db135268088fb316973edc1728fb09433376c01149cb88664af48da49a98ec2366a39fc245048e1cfa4d0c435169525464d48997131226b42068b4a9297129c6a4492da2ea06aca8e85270b4d247e12282471b3d205e1e894948e7f114c48f42eb92ae264450c82eb1a9a10cc4b242eb943226444d08957081e091412182eb0e7e36fc40b8db312a2373c4398db8902f36fc2ac840f003600b41dd83d108c225040bd892d12a221c43a290c90b86390239fcda5089e061c0d88da3125a0eec21989ca85d72864122824905d61ddc227873f07a20ec2175c9ad1322255c50c8dbf2d5a28c420781fb048a091c124824311b61ef43b08db910e221cc862881b11f21aec85c8d832cee563caa483530186252c43283d1054a0ec41da88171b8641a41f4818727d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x417c043921280870094822807320ae000c7c084df0002409c7f0804320120e849b48861202619b41c2905f05fa4452021c07320ae000c7c08025208a137c7f08e8513ba404c9c88eca804b3f840018f8100e6415c26f8067004a40b48db9190804b01cc82b8fe100063e040ee8037004a402402d93df20c6190c479402583ba2752001c0032012010c822807320ae19c401286471fc24da4816922100e6415c338804f0002409c8f58ff3259a4dac277811d20a20db47dc4043800640247f0807320ae0004813804f004a1394021902d06ae31443d1875904a1010e03d80ab02423e9c08e8fb9016a02b4323804304764b347f9813700d226741e887db24ea231ca099012804b013c000902700e6415c25b84c709b24114828807b1409000e00090272ac2416c33391bd1f4e14440464001800640249fa807320ae000408d84ef20a2009482284c70ce2000c804866700b60244239826320c60a643218699118a45fc7618ff311920b6c164824da366404a08dc003090502468a58264804b00040018daf201100060008fb900e6415c7f08f81006e009408d904509be3e04809806520ae02443f790d11cd2135a08dcf81004a404c03990571fc200dc265923e804b00047dc84c500e6415c0019009004a0edc4669139096e1a82012c07320ae000c8048fe1004a41446f79139208a12dc03392a2804b00dc26e8f6b04fa02548228ff303b6442c816400380023ee403990571fc2010c13886472026000c7c0827920b6197c01288c7226e4fdc45591731f4e0a64816805502361ce48288df320bd00967c09057049a0094822424d9f02415c1308535049909e67c082712026415c0218ddf226e231c012904504c24d5c33684c484c313742939050804b132c6b34003a0ae009489b88c704c2000c13c90448007416c82b853500050986323865f1b42414477c8251208900969fb88ab26b23e9a000c07320ae00048048647004a09847c084e509de4114828836d243e3be2130c025096e0004804807320ae3f8402193e104c21fc41db905b226e233432f88ab05321ce4126d05f0cda4d5a012c001201209c4809807320ae3f84021802505b60b9c82f824d20b646941308f8084f3191c338869a84c301cc82b800120123f840218ddf10660edc26f93e0849b00048048271202601cc82b8fe100860094173905f0d1a0b6c32f9437092d00967918fa7257e416c6ef82ab1d9d000e6de905e800301cc82b8fe10cce000c000803d006e3e9c7c0802520264a7441e888d1b5e41141b6905109de4972012c66700b63a1403c80252ade3cb4822905b0d1a417c747913911b212dc85040038cce016c03990571d0a000c7c0824d00f2009479690450d1a01b482f9139096e233c6c388891f4e2354ab78e8f20b509360018f8100e6415c809929d107a22346d7904506da023682884ef2271000e333805b00e6415c7f0808d03b6073c8168ff30006404c94e883d076e38f46ba4003873e442c041827904fe411416d866b0996000a046d139096e42b2039cfe100e63ee41309027011a4114126901304e20aa61c69008849b1f5c7c08061278e0e3402a90091f4e0aa405a92ab016a00dc40088030ff644dc3f980cf049a05341c4408d84c2409c7f0835d20a24f342768fa71ca244e47c0808d2011120e89c900886bb0d7403985432665098638d906680e73f84039807d00ea020403f8ff31f024114809803704c10d76381906680e701cc804838d06ba41121c6c05b278d0d76039900906ba3e0474289cf20263f840ee803707190d7674289cf2026016c3eb84f106ba02b44aa811f208a4f74813905109820f5c3eb9045107e417c38183718eb61e82039cfe100e6404c92a902706e241449e6852709da3e9c822808d1f02013c08f408d8552010c0ee80671e6e023483187f1226e3b1c3cc902c86e33f8403990130906136c1b893651f01136e7f08043096e13c42718f81208a3dac262d34d20bd120e08280a080e709c48138483208a149c828807302323e9c288871120b5120e138902706ba3e0402181dd071b132491541c7898a465a039c271204e01cc82b835d1f0200e432c84db071a138c82282611fe6120c7f08059038e163483e9195070a073489285ff0b4215648a141c784e2409c039905706ba3e0401c838d09c641141308ff309b6120c7f0813d00ca3a1474386150fde36b40498fa7039a379445791e5038e1134878461584e2409c039905706ba3e041c684e3208a136c991448384e2409c039905706ba3e040329086871b01cc82b8271204e0d747c0837189b629aa1aec075023a4d72039c271204e01cc7d3805502320d747c0807506e212dc055437180ea09c4813811900aa19cc323869d118a4c8c707904486bb01cc7d38271204e046405b8eb720b6015401c84dd1e56231c89b93cf115501ce07582711d0601cc7c0806509ba4c0c1ae407386e2411403986471e12417c13890270e16419a1b8c04f04e2409c08e80751c1d09c6241904504e23e041b8903b0fae415c1c68fb90a6a417c1728615022e3c8c7d3461586e240ec1388f81090641140278e12871b09c47c08483208a0dc481d87d720ae1394171929d1e4620ec7d38851257e0c5c155905a86e30dc41c6905086e30dc47dc8483208a135c1b88fb904e23e0424190450cf213342878fa70092) (ReplayFast.packedGroup 6 0x10c92a934d0602045c1fe935f260a029c82284b703463fcc038805a80db13cc98340439f72012403c86872b62000c828804300da411427580ad07a207c2036cff300d2000481d8e8512ba402432986872b620e140018fe1093a12e402dc38f04b9010e024800120763a144ae90090d0e56c403c80031fc248bc816942d208a12e4000938f2075000e343824500023a1474380030b1a010c02d8f8100f256c402592f722a2112c1c7813d03ca18a474f83a500620dac86582930b9a170c2e784070182083c736837522d9016e0219051000240ec02d90090a1a143c82d956f1f4d016e0368ff30086414402d8073804a40b202dc0012076134401d805b007101b602190510d0e0914000903b027a48bc04193a7205a0b6c0f0806d1f7231bc01a406d800240ec268803b00c2143c0498fa70fde01443ff92830061010e0018001207601b47c0804309ce41141c78067245e40b46df803880b711b42c4404380da3e04000903b000616347259045097e1c3c82d82451d0a0e3c9178083205a087c02d81e120123ee43fe804280db000c2c684f325ee162c1c740598f32418a001c003004b1e6c83340038d0e000481d902d00063e0401280591f7201b482884d100e629ac191813080e7000481d84d100c200ec8a993a7208a3fcc0ea927c80db01647dc80031f02016e000903b1d0a016c8228087043e402426a870f20b60184000903b0e3a44c4813405f8e3a409a02dc001207612fc01d93e10fde45fc928870480b300940018f81000240ec742807f24aa4d34050821f204e417c804805920a2149c387904520b612fc03386771bae46042524059800240ec2688d8e804b40b474284b7004a4114043821f2012000481d91070073418c01bc79520cd00960018f8100ce12dc816800120761284443888f221a1fe4755883720c64fe48044003848a01e4025915105b6000c2c5813d0c5212dc275803101ee41140598fb900da0092001c07922a20b6c34395b10896012c122800120763fcc9d083b3068200c40598003096e13cc2759051208a01c40128fb9016e00d62878fa6804b499c25040038096091403c86872b620d0401883fb22a2112c742800120763a1c98280ad0006411497b967d099e5292001c49d0976169c638400180063e040008e5120ad000601b9009006a41140018f81004a13bc8288001111a233405c4001806e40240018f81004a13bc82884b7006a4114338800123d60db47f98fb90c52047408b90271b623e9a01bc001006e4fe48314037804a12dc01a90450ce200dc7f991eb111a3d2a01bc66700063e0401284b7006a4114338800100b23a14743813d00ee07948a080b3006e404c131826527f60ffc1b28407075205449458fb905b61f6201bc0031f020094000813d03ca00dc831864300ee12dc01a84b3208900de2bf8834806b000c7c087d709ca009482b40038006415c01b9009006a0e3482240358002000c82b803720124f148168e8500b200e47f98991202604f40f082431d0e132402d8fb900fa31bc1e28fa7017e00d404a91950fde16348689231070a072c116857d27e9016e01b90090006415c742800100b200e47f98991202619fc26493c5205a078402d90271abe1c747d39051006a071a02dd289283620f201cc0010006415c01b9009278a40b40f0808b030e07d401c85a7071e2be201cc00320ae0aa401bc0390002000c82b865900b24f1c24b904509da414401b90130cfe071a01bc0010006415c02c93c7208a1fd48318037205a196424b84b7245e3fcc1c781d700ce49e408940378ca200e441b83592801000e0008025096e000c8098037208a19c43fa906300b640244ea88bf03c2075c462902d1fe645fc041839f1a9e451202dc001004a000c8098037208a19c425b866700be446c9fa8083205a159c8d88ff28007016c01284b700061764804400380e6000c0004073804a40b402d84b72aa5016e3398025096e016c0004037810e00da02fc0370002199c88d902d208a19c401284b70002078404a805b876e1fd4466931b20c500fe9288fb8806f009425b8e8509c2414401b905f0cda00fc81389dd201200e49ab88cd076e19ec7dc82fb22a5010e6378fa6807f009401b8693096e0c4c8568245000201640f081d7205a3fcc09e81e7073e00c41409129021a549201bc0250d2612dc00090ad03c2075c8168ff303ce0e7c2988281060a432a012c02507761a5c00090d30f450096000902d004a000c8044025a05a00fc80980251f02010c0008059006e3fcc88581e7101e020c1cf8623228a12642ff85791f5d010e0e689d507a249d4822403f804a3e0401c800121a6418c3218065007e073426f9211282500fe1389027004a3e0403280390002434c83186430d2e137ca098273118e0e143ce913708d24cb4129403789be075c57a40258476000402c8681259a49bc0f590131fe6017c03a807b015e09c47dc9045204e11e4860812120a23e9c261836d016a00fc57a8887031648a2001c66722350006000902700e6415c7f08e8500063e0426f8025208a010c816808d006e402402d93df13ba418c8098643254d00de03990570002409c0129045011a000c7c084df1fc2191c01b92a7202500de039905700063e043238001204e00948228043205a02347f084df006e442c7f9806327b10236339866d2026)) (q (ReplayFast.packedGroup 6 0x3ae48f590631fc23fcc0f283af027a20d4804403b804a000c82b8001207601040238fa7201255bc82d850d20a213a4091803a8053000481d802920b600fc021c50d20a100fe012800320ae0004021903a805300a4380905e8053000481d95612012011c00190570c8a19b434e88c7118a443489b917f0b3a09bc14c803f20a2143c7d3804902424d6cb2c80e31f7200a492885d3208a404c34995b126c6455422589a51d720b6c8318fe10db219740f583af0d660fdc39d83b2807f00940019057000240ec27490451be200fa021c12709d200ee6f39044804b000c82b86a100b241140288001207600947c0803b0006415c32288cd076e010c828867b1f7214d482f80f11be6404a021c8cd076e01648228001008640ea02cc001207600947c0800313b2415a028c0251f02000c82b800120760164028805b93b2411202cc0032722415a028c05120a240b4000903b004a3e0401d800320ae191433d90af1f723fcc29a905f0cda1a7c28788c71f4e4434a058dc11fc2404c1228c6e80a340b4000903b004a3e04001905700a223348cd9045076e149c7dc806103c23fea028c0012076000c82b864523de00e634f80392089010e0128f8100764f842938fb88073000c82b866d1c6100960019057004a411433880012076386c2c592cf1fc1009601c9027008600948098e4b0b1a55cc03c8245000240ec00190570c8a3a14743927522a60e1422580ad015606c4b3e90a7020a3fcc2d28fb900d2158412e80311fc2133c2cd40438006415c000903b0092012c0268fa71fc240242b7896e807300948098e4b0b1a1a4cab98079048a000481d800320ae191437882d924ea454c7dc83850b3600d47f0887b11061fa401c804d201245cc816910b1fe601a412e403980f209149598031036200de1a094ec806b012c2c5803102821692012c025201200dc82d9561204e00d48228039242e3ee201cc03720b6000c82b80012076191401290092ac2409c01a90451b16417c01c852b20a100e60019057000240ec3228e24806b0094804803720b65584813804d000240ec0218fb90072047c01a4043800240ec00190570c8a3bc4035905111be38c201bc0252012000481d85131f4e00dc82280398006415c000903b24d22014090811720a2409c7788fb8806f000481d8003263e415a012c00320ae00dc4638024806f000c82b80012076011c89b88ab006e1b2c82d403784e2409c00190570ce6000481d86450e021c5c82f90510a1e174c7d3935b1f71009600093552075000e000903b0006404c01c8f81006e40241389027004a3f8402181eb00a202bc8608121006b00d482840518006404c01b900904e2409c01c8f81004a3f8402181eb000240ec27990510a1a416c2878fa702420722021c0251fc200dc804804300723e040019013000240ec816805109d641144618e1f1fe501460019013205a00947f0804300723e042c592fd1fe5009601b90090086000481d8025271e40b201bc0391f020144822942f0486010c0019013000240ec01b8fe1278a4fe402c90630b1a169c327856d1aae01dc09e8629110e127c8868062806f00dc02180012076016c81690630c9e44142c6805e80b700e47c08051208a010c0019013000240ec239805a80c731d47d3405f80723e04001901300a241140218001207601647f0803700b721fc8314059a05a000c80980391f020144822867f285e25542128043000240ec74393f920c615b48d88ff30c3a3a7c318863280a32554a17865b04864bdc34295f10f91010e01c8f81000240ec25b84cd0976414482280432012153c9344043800240ec26690510006404c138805e807301cc0019013000240ec01d8039008620f41db8dc08087000c8098001207600ec021805911050116000903b1d7214342878fe120b6099c7d340438006404c032800120760114028804320123aac83193f91fc202a43258e22808b011482280432012000c80980012076149c29a905120be3a9c0319026808b000c8098001207600ec022888f00b31fe46e0404580060932021c00320260194000903b0076194c01c84871fc2010c3f887ef221a44dc8bf826f04a64efc1a58355008a414402c85272366411202cc00120761a8c8bf90d10006404c329823d08ee3a0c7dc80510dfe416c15186c50a4a411433f8eaf1aae22ec177855510da1cd2028d01320be41049dc4045800240ec001901304e2409c01d850f0a1a3e9c82d80510df60b1c82f93b51f71010e0019013000240ec01c803b1b8100e600084d52075000e02d80431f02000481d80031fc2011401c8fb900b2220c3fc942880b3016471780431f02000c7f080012a7e40ea01cc05900b6010c7c080012076000c7f080450a4e411425f8067011e1fc48868ea30071016602d80431f02000481d80031fc23a1482884d100b240b43f1900900da023403f898300a604cc038408da0a2010c02c806d0006016c098807183ee2882036c0031fc2000481d80431f0241442688059205a1f8c80480639abe00d202cc0431f0248bc7f98063000240ec268805b00063f84022808f0fe24434751805880b7010c7c080031fc2076c0e7902d245e3fca021c0431f4e000481d805b20a21c3c289905a80b70004287903a8087000481d8e8512ba4024329807922a21a1cad8844b070a000c7f0804900da) (q (ReplayFast.packedGroup 6 0x595c016d49d1c31006e02085fb0dd600cc191831d007200b438e871b0e2214f429d92cb0a66140c258801b01ca016200dc03f048e006c122831101c6204a016c5590bf601842d084b10066011c90c86eb0072016c18e8235008201440ff85e523ae148c2818501005a00fe44f803e805b00b448f804503821e5c1f24051863a0c8c028406180660c741918321008e01443c6877d0ab2568c8ff83da808f1bac019803900c20c7419083230626019411a804125aa011c3b780631ba21e9c3378311085a019c2a187170a66254444f40678e4218e44064063808e15642fd871f0f1214f429d92cb2192160428184a7096223ec315803f00a1011e18987a50f461c7c3a88757008e2032030c0410ab217ec122805f005244ac40783a50f4a1e8cb43871f0eae203202fc559243214fc2d1405b8dd617ec1fc85db0806470c2a0960d0622151c38f871d0efa04d43d2403980660c741908313046a00e4023c965131235dc4cb40458c721c8201cc03305fe0be4088810b05f60c7419083230dd601042ac8045094e149c01c87510eb6227c03087ad0a66017c38887150856039402d80af015605bc3418019009e160c1a385cb080d00e6022852700660bfc17c811102160bec18e832106461bac01f80390f5a189429987110e2a1e743d380e50efa26cc023858704a2396402dd00b20c240547d490591f065d6c829404782de019a01cc10b022200fc0228527094e00cc17d80eb063a0c841918065046a4b542fd82db00721df490c81b70062016c072804680b73964021c0570b0d00e60328033064208d4191810b022201142978527094e0bec075831d0dd6010496a85fb05b6010c90c876f07ee016c333858700ae00e4a1e405ba43200fc18e83230ab2016c17f82f9064205bc03786ab00c6160433485cb0e2a3744033d25907b5018e2be84912331016e35585870922197c055872103de1e448fb8ac12f3a2baa021c03f0b3e010c2c380e51cb2011e02387a30e361e82023c3bb22ca011c38d871100b33ea482e851120a5011e18980472e9e40147bf900f2092191c26f84bc808f3204635836317b10116088810b006603ac190832300ca08d437580410ab24b542fd96d10b4251dc3be81870086011444f83f721221aac29b854314e201ac03340458dd6586c299404382de4492019c6eb008217ec0238043020a00ca021c5590616010c93a802928ed010e185877d08964864186880f13a20fb4200840300c501062ac85fb095e3eba019c1110216011c022816f0dd60b6c019876f008601040fb80a302de159c02081f103ee167c024804f009a1af43c4878b12e5010e3c687930f22161c39487230a8e4afc02140338222042c023804502de073437585590bf648642d092031db659f4014803103f200cc02d805f1b2a01640f483d900e21e5c2c3937700a229a45338a390bea2992038d02920c23e0c947901480b301c41f483f503ee49a4024805880e3016c99f83fb07da018e14a96870d22227c35587a280b70fe4201933e808b1564022877d240601bc02d83010bf601143be9219074a0e7c2ac85a10a4e12bc22581110216011c02f919f00e24b240318dd280e35a1c355807107ee101cbd0853280e31aac1fb87c90a6610ac386837080c74b243d1914b0cba1d443e4842a80b70114023844b0222042c37590ff0612100c02f8050808b17ec02d80eb008e019411a86eb0ab24b5402285430a4e5b447d79477030e018c038870f0d5614cc1fb407180ce01ac6408afb18c62f64036c411106101ae111829717b5019e6358bd108fe316a032c5e12915018e22287d321da5322030c7570eb61f24a03405f8ab217ec0ff85e5007e16548eb928d0b0614042d08faf11590116375804514d638e4538405b8ab249d47d7931880b30b3c028ca612f3a28e2023c6eb048a0c2c0828916808b15642fd84a724061ac427d94770c261ca431487892191010e7d4902920ca418482c86430cda1a6c46388c5226e16749fb86d920161acc33083f6808305bc7af8030807f17942ca90c880731d5436f4029a4ea0da2012c7290d6e1caa001c069016a1f7a000c00320ae000481d84d300060094000802909fa00a47c080012076000c82b8645007e1fbc1db917f119a128c01c403f80523e04012800320ae000481d803f0a4e129c2558fb900c23c4c7fd8fe1039a075c96d8ff2807f000481d80291f02000c02d90568077373410540298006415c000903b0076404ca08802500524144274904500764c948094029807e416c01490270076404c13890090006415c000903b0a1e3bc47d38fb90596483a01fc00320ae00ec8098673004a000481d86450d3a2314991904509d2010a01dc0250006415c000903b007619c482284e920a200fc286905a807f000c82b8025007619c482284e920a219b482f800120761adc35088c7221a44dc2878fa72ade4024023826f0b520a64b2490628077000481d800320ae00ec322869d007e41442878fa70a1a416c28288c7221a12242b3913700f200a481380251d0a13d44d285691d721a4c8318fe1008a40241378253075e4d6c14c82a705360d247f98fb911ae270402080a503d62934816834b0439010613782990cba0124442813f24ea454c22592390da100fe000903b0006415c32288c7221a12242b388c522fe00942749045134a) (ReplayFast.packedGroup 6 0x52ac0fe949e854f17ac1fc88b111ee182ca55854312e2129c15343e18b6e11cc40383e087f311f423c847b07f10f8623485eb08fa11ec435886711ee2424a5589e112e22794ac788db07c21d143b083bb288111ce0b4901b29b6079c0d7809903dd11a60fe8966840b11a4a8e816702b60db20cec00d0bd611f423d819d040a27f4722897d03fa21ac1a5c8b1055315143054205839a16342f58011001211f423d8435082208144be81fd05b20aa4435886711de21c4484927b08c21eec1c8819e840b5c0c492419d801a07342c685bd113a228c40888e7119a28240e6858d0bd611dc00880090c36186423c820513fa1044154897d033a06ac7f68fef09c61a647f842a988fa11ec0fe8867055108162f5847d08f639141a5400d801a16ec1028472869725f40fe844110d622c41a544738b72268a1a5c5eb08fa11ec30585430696219c48482cb8f761ef43b086d305950d2e23c834a87f321ac1a5c4a71ccd08162f5847d08f608140fe844110ce24241fc4205840a10ec21a834b12f225d421194ce8697548c05d89f2840b0d2c1028e970ab217ac4b8897b0bf6129c139877d12ea0efc236c33111e10d2e2f5834b10e224141fcc3ef0f750d2e74b834b0176279484989fa817717fc74b85590bca07fc1fc90c908ca160c109875707d20fc42468577041602ec05543f98bfe15640b1817507c63c7c0558031095a0a4a1f1c5ff0ab217940ff82312196319405583f925350d2e4b8909312f10036236800d126e033e365834a801b11b448985eb08ee0034002847d0c3611e423d829908523a6cb8380db042217144a481470b6e251c1f188911132145c28a8575019e1afc3fd88c706521544358931b025e1c9429a90a887c711f423d890510d60f8c4f687ba88db244c2f5847708fa11e423d85430a8a251c25390471cce40c443588f722d224dc74d970701b60ca430993f5137911ae214946e88d306aca8d951d00e20fcc1f480fb08ca5c540f343f7a2420fdca7d440181860bea1fbc0c305f627221f7c76104e50f862f981fd08fa11ecbbe886710e50f16a5789aa876f11243e78354875f578408843a986523c0a1d2c1ab02d235621d0d169062a4372102c5ff04090e7e2b081b502c24c221c7c6e105590be623b847b05f25b4a1c6c42904210e260d181ad03cd08be31d836d02de08ba1bac36d1b850bee23b847b05f50dc623b847b05f625aa1b2c47708f60d944df436d81f603d4018436b88a20434117436981f654621b2c6cb0a350d8e30282058846111c102435d8fa6276a1aac32b2225074e0e98e0c869711dc23d886f22d10c468ce85352eb10c2e16c83098b2e3862183c77d04e50c1622a811c8603056c0c542ff8d7e1c8217ec4a712424d1cacf855f0ac21c0cb71811f091e044217dd1690d960be647f88930a350bbe28184f509f6013c05542d983fa11f423d85c110560892165c4a724c65752164d657044a10cc50342c78eea480a157c597141d0aae05281ee855310cc30f861b121220944398e19044a498479342a783fa11f423d85f31ae2219c07582a5904a3a2a151c0a503e50a6e2538d70852717fca3b42818c02562a13fc33b079658d405993ba84fb10d4142840d1b55014e14683eb06820b446e58053006109e686289051b3d09c602085e503fe129c1384273808217ec2f281ff0ab216849018271896201bc8eb85010a06008a137c47b08fa219a133c42901b6372a030c081120d016602c806084c7056c0f342618bd617b4612425d87c20a9414f8251a77a0832126c03102f6060406a96e4842f10a410b424787e643ca122c101061500fe2a189a08047008c01f4035804600d2121c0231ac908ee01183ee845b008c6224223804631ba10fc0231ad50276011809c843b008c37942058046358a0fcc023105d07ae011820483cf008c87a41dd80461f220edc0231565075601189b8839f008c4c741c98046256a0e3c02311a50706011889e8373008c0dc418b8046218a0b7c02310b90576011885282a3008c3bf41418046213a09fc0230ddd04d60118848824f008c406411f80461fda08ec0230e31046e011891c8227008c36f411180461ad2086c0230219042e01185f681e3008c33240c58046193205fc0230c8102e6011863e816b008c31e40b380461832055c0230ba102a6011816e812b008c2ca40938046127a048c02308d50236011836a80ff008c1fb4031804600c2039c6bf28b501c6108821307d201ae2e1820a80cf164c844406588162682028c6e70e51008e48b8023132e019402882470486207c4c6843100d6255c6d1898900ce35ca035c023132e0194028881f131a10c4011899700ca0144121806b1312019cb1d8fff1ac221cc157815c804701440118065088e286414c80c51cb501964b28051048e090c03889970046019421080c305a21afc347895701b6245a038c43300d626246bb841100a20c544c6873f135a0c1c2258c07132501ae208805104860a640628d6108c61afc43985292d8610a44ab40679312265c0288315122e207c4c6406580a2091c12192710045018e20589ca80c33dec7cf405b828e509a02ccfa11ef6232a028c91706522624a5f89170656265c1948989081a0c8c4c684311b6d011e20d91690d9647ca022c6d3290d00b648290c50be600b41124039830e16aa019d0c5120a)))) (q (q (ReplayFast.packedGroup 6 0x9560f383a2800b09544d78db500090b06207959684df206445888f7058100160028966843b196410e4005878a17b400281fb08fa11ec20e85c110d209bc410890111660b06703820c84ab001420e8005078a0954410820d0bd611f423d95271166182c0fd8869120242ea15cd0bb2f110a9e1ad958e84ab00141e281fb08fa11ec2f585c0845f0f5c62742138ef21dbc03f420f8ab21ee209ac11f026908161e7919e833b103c0cd85f11b2d0016a5780051355055e2f7954a818b10a406d82188103083c0ba83e304460314040829282ab17fc0558236819f369cb694005800a2562039c0eb0a860046a8b8f42801b08541f4951a801309cc13895111241001600680050022002403985b90b66285c1758a1280e7254c4a482eb0b5a2532004c0110c3e186c0398953128a252420885ad129a1dd4067892f0bda00043b488150011033e3ba8df480e716e42d98a1713fa284c3ba80731bea25f2039c47d08f607f42f6843310d60b6443881d92ef9004674b80110846033c2dd85b300e605544c38a1b03fa17b4137882522d60c1c4fc415585d61f344c08e8928be17b413789f5104a45aa067c42312a60bac3e6894d1d120ae4a2f85e904de24bc4a18825236901ce1b18072802311dc008815712a6033c4a685b102aa251a0abc4770b7616cc03980cf141a05563e5810b091640f2067c60501761dd42ac83110b4101ce50880bb1435004674b847d08f600444c38953140e27bc0fe85ed086621ac18740119d2e004423e847b019e07f42f6886b04de21c44128073128a253485b91b50b2e250c3bb8000819f24bc2d9898080e716cc50189e907865df2008c77504e50016039800d019e3a5c0b48155039a06741a4861f08ee004400286191fae40e40ab857b11ca1d3a0aac00d00e6033ca6d80c31d2e285c0b484270692073423b8011000a18643a282051cc23f5c0ab857b10660554ac787b513fa271412a844920060b0487b415588ee11f423d88f711fe21ac44986090a2d033e23b80cf0e8a055450b87cb207a1fd4109415588ee11ec8908e6329f6030c0aa82a711fe224c28d86cb045d0a9eac787b5137d055623e847b03fa17b444b886911262404ac78364819f11f423d89a32242398c0b594fb07ca161c0618e49019e280c1b28a070bd216c444889fb10d6122c0fe810b12f1033e17c86cb137627343e591fa80e700342b385b7019e01cc0aa94f7140e21f4508419da7ea0f5c1bf4155801a159c067807302aa0672102c055239d0676a7b8a071c8a0f644c381f12ae217b40c389f908720b620aac74508ee11f423d814702d21fd42ba8e611132226c43588fd0bda52ac4b88ed913dd033e2d685b7001a11dc0678155028e05a40ce89e913ca1dd43e586b1207a1fd43ce419d88ee11f43a694ab231615d20aac00d019e10442d685b70ace073423b8011000a11f430d847b040a23dc47e88ff1206226c4498879054e15d417d8155042639fc81c819d10d64fd430490070a2e0d5c6d883dc84270c2c33182c92286124c39b80a300aa07dc10882130f2e0fa42e187c4861711dc3e5903c85f7187c23b861b0c32202440588e7118e1da434c8001033a1cdc164878920790b2633191432f021d7a0cec47708f2410c81c819d20a90a9e2db847708fa11e423d87450e9a15c41bb8e031fb221ac30485171fb6030c27094db13c908162b380050c36186423c91690f6252ac3a2857106ee3f649fa8fd104aa44dc46386991fba0676271915a819f10442b380cf0f6252ac3a289ef02d20f5c6d940cf88ee11f447b88fd1136033c4e68429033a536c108837113dd067606d8928819f16b450d847d08f6033c304892910d6081423440098022002423e847b03fa10cc43582d910e2067c1c8846080e7067479c8a1b0b5a285a006c00d0bd601cc18583f7054e53ec06182fb045d0a9e2f5807306160fdc2d885ad14120a9c16483f908021ac414b42c98a860b240528d811bb2069c0d081e6845f448410a94fb123625ac1f583e901ae034411742dd85ba0852200c9fd2242033c4df43f99cc6033c3e9903f13890fde2d985ad129217942f5830b125e244c74d8603020624dc2008c64861711f423d81fd289e0c2a1b8c1470e9a15d2039c5eb08fa11ec039898103fa21ac43388b111ee2424412860b29c63a2c2a186d301d64b2c8b489271d362722039c07314065bcc4934073886a249c03985b914263a5cb8389e913920f0c047c6cb1e3501ce4a6807307ee284a039c94d124e17ac23b85b7141a0294039808f1cc101ce208843508fa11ec435886710e223dc484826d0f661ef42a886b1062601ca047c009000a186c30c84791cce3574271808f23c639c2185c44106150b2649385ad12490a9e4c085ad12f9067650185ad13f9003600685eb08fa11ec0ce8215224253ec1f283e90812030c3a2951b0f6223dc43581fd06e10676006819d0b6e0a9c72281ab2a36548c21683a50592129c4f289fb13e60f863a689e2859317ac23e847908f6169c3b087bb1212399c43340b7816e07bcaa8804900610a9e2db85eb07c20a9c0b482c907a607c40c3891508820b62164d0db0b86171480d82c907f225ea164c5eb0f6e11f423d81fd0882219c48488250f761d842d2818705910fe6a6d80c302d20dc41eb80d5013a07da153c5eb054e11f423d89e512f6) (q (ReplayFast.packedGroup 6 0x151c25385fb05fa02ac084914e89cf306c2dc8ae083c31564901877d1ab6129c25b80410ace163476081b5037608d48239129202a46cc44591090b7a139c0ef81e11fc659b47c1458994965ac454d457f8bda182c23f88b11aa62a722bdca4515625ac454a4579840656122bbca3714a65ac452d456da61614e2278c599148e28bc0a68a9689b710a4018845109b5087625395d52aba087427d44db82ce0862265c4cb14c9136616a82d300ae0ffa0c0c5ed2e390206a7b80808177151c25384da810f06fc0db8030810329cc0c080bb09b202040438e2b07ca002452c85bb143d021ebd9846d0efa06c4710896d0aea021c76d857688db13c423684110bd65144264860b0a8a2ac4a558a94899310d445894491171020604080bb09925eca26cc5eb030202ec55385450c1622cc47c823709b2002452b44d9830217ac05d8aa70a8a182c45988f9010208da236caa10b6e2a7a0c0c0bb2b461364bd940dd8b6e2a9a05dc4290176085453980bb01ba0604236824d095a15b4278ca5b14aa0f8452944ad8ec21df42f588db121a2254305890f10f2242447c84350822563cb698461095a07f428388690ad62a5c267c3bd154112b652d94ab14a509362f58a57046e110426788f6830302ec0c0824d02d20ddc1eb87610426236c1488909121e23e443c901b02d210a4ac796d304da1d1435f831327fe0b5406a84dd013a07ca0c0c181017511b62538e208303295c0c08761049b550cb6e84f0830317ac7698e1901d6243484c829a81bb132405dc42901ba179471595a303022abc51a8a9b08220f0c05d892314be47342328433049a365c2568187031e49b4552418181ba568c71585e5085206048e68465049a12b413985eb2b4615643be85fb0012295c52a8a53086a0ef4236418181760376aba856f01ba5e540c087610adb560c1d7c4350bd61044b2b8d97104a0eec47c958f0e8a51020c0c1fd086a17ac2088e19240a2424486890f11f2225443c96d32b1e182c230850703b2219c2b58a2e81bb03740c080dd2aea10d42f587610f76243c43c856c81bb55d41d785bf01ba10d42f584110ec21eec487887908c25c3c51043f7921e21e448488f9086a1044ac784610e8a0eecb144237955252ac54940dd846e037421483f72dba086211bc9610bfe10a411b85a72a2e15d41fa84ad08a2086406081c683030604901457788a2085a1f2c3e51dad13c62148169203613c22bac5c5273d0f96a4883e48adf28d42dc8ab88adb29cc5328a69144215a621a90928aab3ba443a453f8f121e441be4007800e571a22ec435087e1172299d3e907f65e3487c43f782e60fda06ec0d501b914962928b33077a2c9a1fbc1bb036a0fda298d28d1241096e12d82d28a5f1aa4357807e8a5712bc3bc85a68a5316ec2dc8d408a4b0f041e18cfa81bb037405545238bae168228dc5c70181145e2af87428a2b10d4b96450fa3522482282c1b1214d13f6205876289e71564138892089bb06bc26e44f18432114606a845089df17ec49095110b4113b6af884eb0ef21b8c87e44eb817207743559020801315640044181885217142b0821708ca03740c044e98c16083c458400f920a386486290b72b1e5b4cbbe872d0c92381400744e787b640ba271c411134101d603a823089c31d344ef44df80f6169a26ec1a500611366af084d889b747c40d7934689b305a480d94db01aa00c40d78d58810310a42f282170102119226bc3bf13091346a5588f7090a133e48284cd8a8e0b2a1fbc0ab07fe0fda1d7c39f075d132e1de8a6689930e9c263d51b07e654740d5810903160c04a7642fd8a8e0bf2262cb4d0b72351a128c40f04a1130e1898722807f0c4c01f445181ba00c21b5c40f08162e72086c4110d763c9a01dc451051a10a41d3803b06d604340b795fb219500ee0d0815b0075130622384bf8fa6532a25ec7cb2c5112ee10a86e70f960fa43e343f9886a0fe21d3c429074d12e6600874d184112ce06a85c5031605bc0a244a588420f64b2644a388f2121a250c2351829127e6b4860a893b206c364427f884a080419d81a9089a547ca3e81db04fd12663a788e308f5124e3d5914c892310d42198c2889131cb4002c76b115211ea001c00500050566002815884d700141354013800a004a007c005001d121e00288a689070014922447d800a188223dc005114911e600287e483730a3c0dc42c988420b2202cc0591f4111de3a98759023d11a69a0855d0225038e34480e323aa4ba2224c53b0a7a57d425585010382025484844098852090a200c3c318a90fe62188cf087ef140cafc43dd887e5bc21e3c7d3064e23d21e2c3c125cd0e8e2a183718f960dc21ccc4490f9a534a1cac33b1c290b661e382d880a711440d483d11bb609dc1d980b900a501aeaf090db29b605a42e280d502de01ac1f9814503150dfe412882710aa217c1cc437787ae507a1b8d1fd0dce1db43e080b903ba1aac390436585b6556437391fd089e418417382e51f76364c80a4363862a451a1adc44103fa4314482839510c90b6620f833b1c2a0b621abc7610e8a1e8a18cc44506231f4c889430fa6ee161a185c81911ee3db4aa44307800a17cc220840b08c621c448287bd0f7619d4a508d610e921d2c45e42fb87da5a9a17cc31907aa407216cc82512123864b2b8761030e40ca164c32711a1) (ReplayFast.packedGroup 6 0x17ec238851f29ee04542a187092352168c0c3857f2e42297c2718a56822b09c46b694f70a3e17ec96c85a3030e5ecc27c81150ec229649028ab48a3f09c42fd8471233a432c1f4857d0e121504aed851e8afb17ec86583e9233a09c423888a10a72147e28193150b7a3cba1cdc6b107365872153c5b91a5909c625394f71e5e09c415344f984e60a9e2de82a68047010401144ad865a11c600e8471095a512a25bc5fb222a16544904471803a0c9ca3085a9095a167c00e8327084213e423883f5096e12b400e832708425a9cace85aa89f30fdc02085fb0ab207fc2f28e2b0b2607042c0858509f24b7447d86590afa13a428f87228b5740a47dd8881202916a625689990039168651a85bb1569127647c849c8b3f167c256903f0039167e256801d064e0fdcbd9459b809a012c87c95b68b33205cace405f8bf6010402f404f809e450a24ed4790939017e9d3805e8b2b44543f645938f5a59020bec17d1f8516263d580b9127915ee26e8d5a8aef45ac68f456d813a07522afc3fb028a0ffa299c5fb2b1a1e14af5452b80ee01eca3b45238abe148a01bc1b7006d148e3c0845a89d3156439484e90d163eba278d68d05a913a6395802502ba07043ce44d5a10a13547c444d3a116134c84244b7ac1e5d84a4044b192322092256c7d30039123e3c9872a87ef17ec3588547094e1ca439596d10dc602e21d7c2d50cc20b3a1c0c275037e49ca060c03108a20302126c7410b421694258912681771b8c08f84eb091e155200ec01d14d1020620e89191211016e27a804f09f50076040805b01760072089c7290e4e1a9405c40bbabe23cfc05a831d0036077405d86a507ae457c394408180b600740408f3f2be202d418e828d0c0e17ec00d802b03ba179cadb8779095e148c93185410af2044a05dc2592be2093405d42598eb21aac3d34151835654740ed8d58815f10bc2188a8480b7016c00e95f107ae02bc0a886b12c521e943ac824d8ef207720a8c3d72be236543ee81510ef213aa0a8c3d72be202ee3d087a50eb21a940ee40af803a016c04080af0d6212b405d86b1095a1662057c01d00b60f5c6ca87dd2be210942fd84eb0a561b8c2578faf035606bc8f891a90e261c7caeb407584b21ab43ae405b803a0d2402d81511d1201d42b3875b20ca53dc491824d0efa05747d1905d29de192480a80af096e1ac482c87a70ce64c6c1dd88c711c21d3c208872f08c221c443b886b112a141c30540afabe202bc0f08f830d56403482c424d8eb657c4126407582a201d43b0877507ed01d6bd9805b2f2a1b9403a8187075e15ba0a8c01d02a21de41c095f100560784275848b015d0e060a887910ef20074af88081005607742759667235a507a0a8c01d02a21564901824882a3016c00e808104921ac42fd84a70a8e498c4a584f50a6e5d84385856c80eb0074af8807506760f2ca38815080eb1b940c3805b10b6252c2a1857f1499016e00e8081070201d4a9187610eea0fdc7d1805b14710fdebd9856f07ee236a03ac01d005617fc27481bb00e90e06a91801d070213c47998fa30d621e743ad856f0bd60fdc26644f18702007435884ac89d3109405395dd2dd2012c29944ad894e00ac1cdc5472582162a1c0c01d2be20924bd9875b049b1e7435581e0849302bc01542378a8a2a7a119c5590b42021490c41e18082077202dc40f2be21d6c212804109d602e40ee823304b209248e583810626016a0bcc435085e303a00ec01d0082006c2ac823729ee020415381e12a5e16f490087610ede07746e883bb02f22abc5538a9314862a1c54e85eb0a8a10740fd8331073644b200ec081003a08dca7b8589069613a425385470d6213ec27884ad049913c684e85a689d3020400e94f70b1215dc49185fb0af6166c2a286ab0d4a182c0ee88b10abe3902051c7452b1d007611b8081069606ac0518081046e0d2c0d5852b29ee15ec2cd86ab003a16521a5c17f09e23f8a051c4a70a8e356cb25961d0ac2028c0884237810208dc2e082a7a9ee0a9ca868a57155e544c107834b154d0a9ea7b85930176248c2cf85a909d22934107881910e223dc85c82a720e913a654a84e914a516a651b8a4509d31514274459f9246297c5258a9b156a16762a2860b116622e443c810c8177006c2fd84a70a8e1ac405d96d109ea122c08f4593803653dc2fd89230b2610d42ce85472a260b2c51b96ad14a516762c98435124616ac2ce877d2432061c2d4840b0b3e353450f90b72d8e365a2c9ca5f0866164a2e0c23705fa1564a97801b29ee02042de92010ec229a40bccfa3099629cc2f594b1121e21e4230907502f116f62ac952f261a16ae7d185930bd616742cf840f0b52353451483bd0a8a425a2d4c5bb144d167e2dd8a1c8b3b28b45228d511529164e51a8a4b1a9a2a6a236cd310b762cf217ec4a70a8e1ac42c5848d09e908de04082fd0b2653dc2fd85990aee16242cd87950f1e1aac35281dd0abe1d0c720834311ee11b411b45998bf6129c2a386b12c3a13d4051856d063a1c2c05d42fd8b2616640d582fd29ee02042cdc57b0b12166c2db8aa88b3715ec2a282968b13162455c4599835614ac3c786ab0b2b48042af81dc8b2717ec04097b3094e151c358961d09ea013c2c585930adb4fd48a186cf0ad9164e38580a7268e01f429d456da5920b4cb07856c8b17))) (q (ReplayFast.packedGroup 6 0x563c36086c70e5a1dac4748339090608fc43240c996362b6c21a85eb22c25c7c30588b1116622e486288f910f20894007c069001d007600294f700821634671950d13a62c4c5f8844111d6269c3058675116222cc862881b11f245ac1128ccf031a062400e8b8f0192332420b87b30f621b041a340c9893e321c220860b116243141128187030203acad183cb067651c4ade914309d9007696b872d1b06552406480c70d821b1c251400585fa10c409d804107be17ac8b0860b0daa1b5c45888b910f20d8c002827909c500162f5860b117221e48498bcd0bd6182c45c8879116623e4505858d003a568c5ea89632da6563c72e87470d8e001200ec5eb0c1622e443c88b3179200741948b51084a41d4203c3bb09390f7e17e8431027653dc0208bdb0bda5c7c30580eb116222cc45c90c5103621e4112836307be2ddc61e801d0652036c77243df881e42e40e88f26868f1b1c3a4800485fb0104a7b950d07be0bf41a3860b11624314b2b8187087e23ac0c080eb134e1d84369854f00210f7e1a3843f008253dca86860b1162241409d84cd0b7630421a3c04129ee543430588b1218a04ec60c843d22d6089468d81870efa1b9423642fd88e214da09dc04105fa163409d8ad685fb53dc020950d167a2b7c2fd843f11d6182c0c086d3116203ac51582f18a9e4d04720413b886617b430588b1218a089445c8879116623e4b8f80ef03fa3d4420887b12efa0b7c4368731069e04ea16bc4310b3d04562a4954680af06d40dd81e680830104238811500ae06f653a85a3151d0456a918057008211c4178811510e621dc47c88952da6182c2f586cb150504561b1834680af015c0de85330b7d015e02081151e65010617881030b7e0104b7d8fa305fa015c16b979d0d96127c1ef8f1b0bd60e7c29242d79922101c642405785e2040c2df80412df60bf47d1805705ae0f7e2be8fe517310b5e17881030b7e0104b7d82fd0652153c2dc82d719b2334c8b086d32a8e125216bc1030b7e3e8c1e08f870575015e08185bf0bfe10a406d839f04e208442ca8dd51b0202ac02b887307ea0b5c47c83de880f17ac23a8e5c85fb040c2df8fa316362c442f5916109c6182c24f86d3062622c445c8aff120a21e42a784cd09fa125405d8b0e8083040c2df82f100825bec17e84110a9e16a4203839f0a4a0f6c8154407820616fc208854f0b52101c6c48c3c880f2e245d583c107410bf6b7d8041020616fc17884110a9e16a428d854085031154081828080830bc421881030b7e17fcb7d84190822153c19485a9080e1564b838041096e173417e84950dba1bf40e0804309a216ec6848d4d1775101e1948529080e0fda20cd6fb05e210c408185bf0bfe10442a783290b522ccc20c85592e0e010456a84b703f6173417e84950dba1bf40e0804309a214945938f1b08c2371c15d833110e244e428988651f8a0b7c84244d1805614ac056404381b2010c1694495808215647a192cb0a0207042c09091284650fc3924419820616fc5998b49017614942708b268177153c08195f1017614ecaa384af0b5502eeaf883290a9e1b8c05d811f09d602e43558495080e1caa021d13900850bc61788b13150e040c2df8ccf2df6338c2f58f910c16127c36988b3190e206c47c8419171e5c1c2dc8cdc883316e466e892b0a9e4b2a140c6e70a9e438c14042f185e2106455785eb093e0bc42388a7a895b127c58242f1820616fcb7d84d10b82153c290839f1baa36041f18fb5085a06ec256822b11d60bc480745218a4216f42f5843f11d6182c36988b32596206c47c892b0b9516f6659979d176914862de85eb0c1622cc40d85210b97127c5bf45c18206153c1948f030652153c26896fb020616fc2e08559096e173417e85cb0bd610fc475860b0da622cc965881b11f216ec4958bac8b9b3f2c84082e32129172e17e846c8b83153c26896fb020616f421f88eb0da6551c24245bd8b7234da2d5c55509d516a68b089a10da60b94173853b222a3ef2104c2850411168e2f5849e8b3f0c546b94595a1263974663458b884a12722bfcaff2f3a2b122bece5d171915065868d8915a914de24f8a7a8a43107475996071959147e2a88e008a37040c6ea8d8107d20fd40da81bb03ce537410880ab0096153c0954519881a35ba1d0c411074112b62568d1a89a3106459e85eb1626548c5948437020614641cf83e3163a134459b45199626548c5948419167a36040dd81b5020617ac21b85fb1596153c27c8b0522d2033436588f711fe241444987bd0a321b4c27f853c89f3024c6f64419aa463cccb7d811487c717942ff83e301ae31921cfc5ff073e106406b80d106da02ac11844198bfe0e7c0b9837501560db41384209883207ec1988208895b34dc26b8d0282e7109c0b98210880f129c2a781030b1635b402d43479446397453c429384924132138d0cb07ea146c6324249abe21d6403f422ba22a44a4371853a822b0454253822a822b09241388115045758742a3839b2b9a4e2cacf411584e217ec08a822b10b6168c2ac8f2e845704541158521040253dc0378f2f2d9a16f2115c271068e08ac1498f2e868f09c42fd85370baa42d430984ad2da2498c7d7807f0f1e3cbca99872484570454238830304e21b740da822b021e0424100806f0bf65b441a384070856008c797411584e2) (q (ReplayFast.packedGroup 6 0xc441e24115820a04521f7c423140247340f343e38a9e53921f0c1050dd653921efccb9020a1bac08a426f883a09ba064c18f087203221e2c7d3000a512c18f8445020a0e6e375854f2a4a0d1e09781310092039a19cc28d29f10c062a7811f0e4d09361aa83f528c20932172c41b0d963acc0668819103a4f044328845288d08ce221877d0465093621180db1b465be47ba4233879e5a6c46841e187ee57c42aa81130dc613aa020c547008106f63be824c800b08cc0f081bd0a8a150c00282e5151245a4b0988f9151e05340208a5085cb08cc0f08299037a150c00282e52c26297490488f7218a0c040208a5e85cb08cc0f081bd0a8a10fc139c5eb2f3a45a447b89050f7613343b097b304e62912126c3cf204908ce0f08299037a15142a1800506560b94119961319d21f4c1264233800a0cac0f08299037a15142a196f30fa60934a2e823285cb001419581e1053206f42a2854305ca584cb7987d3049a307c5a1979d22d22eec47b8423218a23441a343018bda10f4113822501d6061cb2542e5800a07840de85450a8610fcb798232849b129c358851f004a5cea119c5eb2f3a45a447b88f9120a05343dd84cd0ec22d6c13984e683c306f42a281e108e229f4511801d0b7229fa0f0c24d037a1514002832b03c2584c6488ce90fa60fda0f0c005065609340de85452de61f4c0f08bdd07ee2fca0f0c005037a093419587d32de6150c220814d03c223e4211835528c20fd41198300849b06f400296f3049a1f4c175832b0a860b94211911328c20fd41198c3c85cb0bac2a282e5161a32e400e85b9197d0b963e982eb0a8a0b241fb8bbb183e2d0c45a8825068d093600296f3087e00140de87d30656150c0f0842322265a9ca30902907ea08cca47901505ca2bac5e490c3186108ce06d8da305aa5a4c09941e18bd6001419581bd0a8a150c11981e116a62f9445a8909099907862fd87d305920fdc27384e90d560784af8876f0ea2093428b42338a8a150c0a688b504662b0c5c085b9003a2e0a119c5fb0fa60b241fb8ba3159a063c2dc9539240a2edc3698761243208cc08991272d0d06f619c8471000a0e6cb0981bc87370ce400282eb07350eae8ed821087370e6c2d0801d0add0e6e23885eb087e182c4588905099a127cba34399894e00e21c7c5492c950dce1ea849c86bf110c1e796a707d650ea1a3c5ed0b7615da19cc0050fa6389a180d16918590a6e14d82e392223f041728fbc8073241486285fb0756595c70c85d500710a6e847907f05c63f22011c1ff0bca13cc14d85930376140c01140c187fe03020cec4390339095600c825485e7059c18042ef87860d7a03ac6cf00e90a6e0ff96cc800f0dcc003422f8f9608ba0bcc43302f1084e2388a6e83d71f2c1c7413b883e0e6205dc40d05e5029e207894080b710cc6cb404f883a24ca004c42503d5001600280a7009e016c05d813b042615142a1829b029a0024107881b082221c479381df21722dba14dc54517a5084e0278f2e827753dc15385450b1a307c2f68411078a2854109827302762eea109d4f70a5102eea7b85450a862c545708b4303fa17b40a68e1d116a563cb698acd0a0e0024433856b167d01f63718779095e126a02dc04f000a15140538db500fa084c05d843500b502ee2388a8905ae29f202dcdb5042615142a181030b7e016c05d829b07c60b5cbce8b90853715146508e5d10e221cc48288b511b60fbc5c040bb820616fc2f583292e0e125420886d30f7a552c48483c103be206c85c8ba280b7040c2df805b01763344b938c88817716e416b8cb480b7040c2df85eb01760a6c43889050f7a16e4369805b25963a6a14dd0931cba33da109c5450a86482467482d7020632e42df83291a3e397443988b51e062eea03ecdb50a8a150c1098b151686040c21882d70bd62c1c194807d2e0e125456686d3116a4d1203ec1030b7e2cac59f80bb07c22c7a02dcd051a9a2eda027c005014e150c253804f00fa0a9c358801d09ea016c8a186670cbe0bbc19c85ed053616e42b78cef05ae04ec8638efb27ad0ce600e85b917a90bbe153854315ae17b457e829b899a0a6c48680eb2e350a9e218843508662fea109c47114460b5c512413b882222d44fb8f27104a076485b40a78276001405385430a8a3044a7b8d31029a22d45d680090909053648488251c32538cb2b8e8b0ec21b4c0c380eb002104ee00280a70a8a2cd455382811a62336c2a28aa7020604ec5d683e3054d04ee2a28aa7050234c42f581030a865e7445a8cab12120ca43de85b90da6125469640a7800a029c0a6813b003a16e4633413b8a8601f42538b3d14562b7c358961d003a35c4277805b022e17142b088ec814f00142a1813b029a01f4a86801d0b7234dc66e8baf087e0b2c45a890880fb17ec25396d10eea0b1c372926312961584aea821d00fa1bb4297805b006203e4053414d800a013e2a18041894e1ac4b0e801d00820e6c27a805b1182013c32f96b282772c4c56594f7167a00742f5843f166e020426640c9829a212a020c5ff094e1ac429c82ef2c9500762ac85fb094e151c35892032da213d42458213023e42d2002c0410b1a53dc002801d01922f2c09d8c4c85fb1b0436384888277282c8b08675086617b430588b1218a08940c488b910f2424c8b588b311f207f42c684112da6) (ReplayFast.packedGroup 6 0x21c44398877218a241447c88950f7a182c2dc86d30a8645a46528cbb22d605245f441df83be103417d88dc83bf3974652418983be10d42f58871120a1ef4369887310360acc1d7818883bf077c20688dd07825e745d341df994a0b045c241d9819e004c00281df0c0e16ec2dc831903b21d847c988da864345a464643198c6e32ea0efc33b0bd6104415983190896077c19185152a9621c443b86d3120a225446d860b0ec2150c1e5810529f2479c29d82951af205043d141df8c0e16ec0ef81d90ec2236c484881b21722dca18ccc8d2f3a2e52159c5eb056621cc43b88950c1622d417ec2d717090ace1b18c38837306e47ab4273819e004c00285b314de0acc19484350bd60bf4438887310ee241447c88950f7a182c2dc86d30b76150c18c80db13ae34fc20882730f650c6645a8b7285fb145417dc3c118c10ace19486070b760bec15980db13ae16ba17dc6071212236c3b081d98b5e076463842b3884a2dcc1e5849c82935bf408192f1239a58f2067c013000a16cc53782b30a8a150c0a48435019e341c2dc8d0b03ae326436584011e35075e2f280db08520ca40eb40cf856615140a484350bd60f0c20585692a9621c443986d3120a23e446d867505f61d842058459019e1ec48b486c10d8e1d143a489c7196e11ec35888a90f461dac1c283da85f710d406d832908160f0c2a180cf21761afc28687250e4e0b4c3cd93771f550ace2f58a0b0c16458433a88b3117223e443c856913ce104472e87b305fa1ec20a4c36b029215142a184350bd60bec6a682b30652033c3658b8485f70dac0a48435173a22d4439840108c10ace21a83c31a9a552c5dc86d304e6033a0a4c36b0bd6282c3059161116622e433a881b11f221e42b48b9d13ce42e4b03820d2a924b5c0a4850b0d821b1c39682fa853729ec7598a4283a71134204418d87960e52009c013000a16cc5374189991a3acc5ca4175982a40d468b4045846218740944013800a011400985b302ea548469d84a102ea0624657818d1a2e45aca5e8824831b05d41918607089645a424f88f70a865adc69a8295020a1bacb7a85e504ea4d040e0858483130c8c1458d17031e11fc2a1829a82eb0c8c18c4013808a00140ba85b3002654843038d3b19be10fc0c48caf0b7634d4697855122d223dc48287bd0c06040cb7e8d810da64a7c2244189ae0e185a009d52103a616cc60a8cdf13fe07f42208321195e0a148b486cb083623dc47f835b10ca43144828279108a595c74587bb0f7a0acc0c4818d01da19d439980cb0ed622a4009435f8a8a34ba190c54f06520a6e06d84290c0e16ec69a8d2f0bca075e715821902c6075c04a83ff2949075e07f809b025905d6002832b0fa6108c99888d1038a3fd42d9832b0fa6108c46893310b7616e40eb93171f06026c1f78c76822b03fc0ba4045800a011414d811506410c968b48b7e8537045419295ad05360c962d9979d195d0a6e2d995211a76305413790c5225e569468b4045800a011414d96f306410a6e14d83218b662ec214dc5b30fa60cac5af8bc50a9e16ec2dc8bb9177a1ac47ef80250da61b8ca9c81c1031e1e9c1e78ba6808b0014022829b0b6634ec19087d306490a6e2d985eb000a0114b7e96f308ba337c2dc979d04de34cc657890506521eec3de86030206153c3b086d30a7a4b2c29d93410a02445414d85451a5e1ac4afa8725017207044f885850ac64dbc246817a83a716cc69d4045946201140e985b3146234a41fb8c2883a716cc69d82c9064101162d9835f008a305468b95e704dd011619587d30b76074c305837318162fdc60e826f086e01147ef43738fa60cac45a8909104a538c8b586d31fbe34720e9c8b31036216475983731166206c45890c503a6595a1b9cbe908420dcc600435f86be182c2a18545088a305466f8d2f2f3a09bc39e8caf218a241413c83292cae3a2ca71901903ae03ac3698f7d09ca14ea222c44306561f4c46883cf07d622d448484050ec238643dd843f17ed10163d283b307621a949d3435f916222cc40d88591d660d7c6578cff06520f2c2c5435f86561f4c164835f17d10fde8b590c504dd0c86bce8cc284bb10d4185841128a20d6c12e9548861721c4185963a862303c4004c40500110bee24385572a4d09ce35f908c83b31ac416241158fa60c8422294f905f60f8a00dc8190bd60112007c55310d5001600282350036003c08a8a1e82eb026c09840fd82ea03f413a400f800a4b5400d8273022a28d4238858d0882003c0ec8a22801f11042f6860b11d6060425688b1116622e486288f910f2003cb2b427380360c4451a84710bda1104511849f03b31514139401b80364b54002401b822a00140ec801b2f250d2e47c972883b30d2c08a8471000a16e4236847507ee10cc8b486cb11ee076478d44758b7617b400283210fa6108cb53916911ee43144d8844104e511b600d8a7e86970454238834b083328dcbce8a4e8697045400285b906960fdc5a5801b148d0fde002801b2ae90d2e4cf87d300360d2a1f1c6eb075f0c8c08283e285170c8c22581ff08520a3406d90ef075e124c05c80b529e503f60b180f701fa00c213ac44b06460a2ca92827501290f168b48b7c80130f2c00441d983b2354a08ac00506460414375854f026204bc08a950b009202b219cc44b06710c460028445063e))))) (q (q (q (ReplayFast.packedGroup 6 0x375425183f302da095c1eb83788037006c022c01315f900fe20782511ac214448b3401b860a01ac00d83a5019e0e7c23580db2bc23a6c0b083750b860db4adc8045082200fc09543a580262b0200dc30500d6040cb7e840f08620ca42a7812f0186523c106801b1a910c160358305074a051686d94db01ae03440a243a580d60e9418241cf839e05b40e781ab013e07ba1d2c1031baa5c0cb808d8107e60fa40d382d7074a330c35385ad197d0e962088b650bd610c42a7822b074a1b4c37b954b12120eec70a43a5886235241898463134222d4439430580d60c141cf8e9700260b5c58585ad16110c16035830500260dde16b8ac2860b040c2a78d890c0607ec218800500262c2c58685e904de241437b88db0da614f427f827f8b1e21aa057cf6d2da501ae1008459187e0e9413f83d700d610941098a3d015e2a141828a8f06ee382418985288a57109424e89091c1216c46684529893a24221d2cdb514ea0f5c54783a514de3e4c46d8e090ec23c5454243a594ea0e94bce8a3c88b3116453245218ee25a2228fc3d70eb61a9c14187a70f420cfcb354459840211641828a73042616b4100806b14da109410985e90eb60a0c5338a390a373824482826e86ef0f5c10994a1141e16c43a287610ece001ca208a9e860b042c1bb816d0609116622c82d714ed1166100845902d20e942138f4714de08542e190d51b6a1044218851b062a16b453f451b88c621c42d6890509c72ae47048aa088b308041eb845902161f2c12c445988b25cdc208843108c621cc40d88f905ae28ec54197892176138a22ac01315d908060098a20828707f421c91b5104a206c42a829d1b0503a610087a908aa03a46e4919d02860e0a28cc331086e5b249a943038aa213ea170c3d103e5011e194832b0646011c18196fd2bf9011e191832b06520c4c61d8c5717b2312c1708303082e45a40fe80468a2b0fac9894015803200540e54303987631ac1d08c4a82870c0c0a145138f96317405f91fc8a1f1204018437b88660dec8494089a036022404c80928113034c80d84dd2b3a0224049450d814a553a118c3290251073ea8e901b06d905160b785c50b86082c11883f301f60db40e781448a03027c0b7439b88960e6a0f6d65303d913ce48488251b3d13be19186eb204503de07b9524873704141cd43418682057ca4144ed862a312a275cc570662318a274c3dd1211139e220819b0ece242c3df44e587a20cbca1c41298946027c09444e1814a07d205ec54f0179134620883bd2935030606d836d06ea069c06044b781fe00c2014d275235217ec014850e895b15247b944a39baa36041fa81a1034e05bc04994a4894310d4867449b87a20e240fa41299b02040c0d081a7024b024c0944119823204949654495a9f605ac1c481f08927536c01397ab2c620344244c0990061011e1428046890f36541eb80a521ad022607f8088822b152408a4485830e5712241c8232369120614794a488f708fc120886488f32afc0cd8ac888eb107420d8ac288db42ec284949e888b1b2c22291688893577c8b44445a3a623fa023c04729c223da210c7d31331102637487c30ee64cfa200c1c51ff10f86a578afa866f1bac08942b186720f82007c5f303fa003c72042538d561b3c39540ef883a352a076c11f0225032e21a8819103609e4a9540bb83fa0ebc3658315050a104421888251052210c47c88550176597415887b5066e03bc07680cb0ca211e4419825287ef1034603439b86460e6a0dcc39f03710fbe176835a875f10c41de833110ae14621d6d153075703ac6bf437b84f221c213ec315077a0cc413e419d877a06721b4cb0d2f3a2b5209bc13702b10d9e1dd977c836710d4b5694e308220434231882506cd023621387a908aa181404683832bc6467494f8dbb157626d40e3830301d214fc929417387060da48ce81b303ce05cc1b6424d8f960932190c95505a50bee3f388412756257a04bd55907d247f42a786e70c0214ec85a8613017e1aac04b8728849b0cec227877707961f0c20241b98852036c19480cf02e6084474d81610b860db40224007884a080422683cb0676528cb2d837b28fa51c400380b3037105d6193824c80270014009817505f636d43e595592492540c21683ab10e221cc86288f90b660c8416b8be91bd632921d5c5b3082239742318ca5062a3352046c42901b602321b9c32306e50e568b48b7886e7181494986e9020209141d6838686331b8403f42fb800a004c2d98a6f0583153c1b842738f963bd210bc42d2b3107668da8c9e82eb004c00281750b665bec53741758b6605d40ec8013000a305465785ed22d223dc862916b2b52345a0ecd613002502361c1919d1b7602341084175842e076413980131b6a004c002817485670c6c3d4845321c20a3421286f9291a03dc11d8093284a1e0a0bac5b3074605d2139c13b0025076610b8013000a09cc2d981d914de0acc06d842907065c1c6dd83aa8567181c0ba85bb0a8634d40eb8d2e83b316cc68b81d9103243144b48db5182909ce2408012842f56a400941df8f9653420eccbb110b233fa0a4c14918990626654836319b105261b18c3c819f036c21495e1042e08441b485c902c20ffc3194013800a004c2d98c7e801303c418e8008802716cc13980cf0026001453781d90312109c21a85eb03be) (ReplayFast.packedGroup 6 0xd8c1858873009e431440d80e7216d046647b88ff10ca2114197824b056903763e586e706ca04648144089826a001c06e81e101120a742f68431000a07ac1248817030a153c0ca814d05ae0ab447c84110bda07f41e28b8309921eccac7860b0a0e15ac4334195882217b40fe843105ae2e2465f8ca904de00fc027825d2efa42dc0ca8226849317b4218824905ae28ec156c26f04f200fa14ec00503d60f5c23995a3053a092416b8a7f0b6e387453e958f0d62129c2a3874509ea4fd4a80424995060adc6bb41e183c20226044847083c3001415681e1030a0b1c6c48be7009e0922163c2d716a50ab6239847103c35c848a3834b10e503760f5950d17a2037414f81e1011300141948185102e406c04441e1853e54342a7800f8bf616f40a6881b11f20c9420e820d2a9209bc285800e81bb10f400281eb08e6568c2388361155e2aa447b8905099a0372044c54f03c200ac04f80990112143a14fc47114865e7453d429d9bee084a141c425082222cc45c897f0939097620e84b084a32f9c2db8be484935d4c8a341ebabe21f2c3ba81eb055a1b6c124807f0d561e72118c01315c907b68e390b6832b0b7cb0b418581f236520bbc8f7120243142338225090a38320a2c2c70a9217540a2417380262ce207cc5590bf6129c2a480a509ee12342bd850301f214e209acc3f00e711540038073026a51b4403817313362a2a0b9c17302ee17b440383d7030a110404087bb0b6e1d848128a88830b201c54741778292201c51e4173900e29420a4c41f07ae05a425f96d71ee904d609d807388aa0f5c0038149084a04d403982a702ee06540f68df7030a0ca40b9825106761a9c6778b9319d6127448488250461094621283d719b22e346698cd5093a1d6c29589092b1251020b9c5ed102e094466c8cd31b8a15640b94185800e11540a4813500e60a9c0bb81ed07ae0ca412885ed084a1274484882510e642dc0c2977c84a337dc5b341ed832a10940f68a8506761a9c54541ed842657245474195832a16b46208817189106560a88df716ce17b4208842507ae0204027977d08c60c4c24e8825216e06161c887bb189905de0038bca80e710945f8950d19c601cc66e8dc50eb60a0c0bb95a30ab22e3c0b9ce4104dd01ce0398ccf0b5a205c66f407399c62a1c6fb8b8f0102538c3698e190ec210941eb838502ee0ca424e88251166595c745860b030e01ca09ac455045e04d20a8c5ad0425052622a899b02a211540ca8c4308660f5c0b98149030a322c6778ceb2b92334c0f68b93061643144828231861242da0f6c33b084e05a4a6d838903d9061622a83d70b5a33c42db8ce7014a1ac4bd58b95010238643b0802b0f49052623988170292322c6778b9304ba334a0a4c411029232446428b7928a2013c1f3958f1c0a20640c2414982922d9c12e8c4082932e64027814882e711540ca8151151605cc10ec5ad14dd05ce6218a8f14ea0fdc40b8a8482a3001c22a819517e22f745fd82a714a205444cd8bf482a3001c22a8151082211cc40b8b5517de07ec040804f0616236c83a963b071605ca0cac99b026b1f2c09a8195188d073e3e5833b0eee113c20241958b5a31220b9c865053e0a7434741518b5a2fda0a2c0a5043904de3588302826b0f5c0f58d99055a1b6c12440e7807a089a046c54517e500f6034813721bd000e2f690c51c0a42dc11382bb1aaa065401e8002800f001cb7d80e6800f039c09a823101ce5bcc09a808d000e340c649808d000e039cb818cff1baa11342248cf4826b073c073ca65011b36d4046813507ae051408186031baa153c6c0825107e60fa4057965f01ce502428181e50a7a00ac12c847726a104d61ae8007155e001c046815108e229bc09a81718b5a2aa209ac42507ae05c4a96875b0d4e507c9ff8d9507e60cfc2a3813482a3001c0a88a6f0c060d8447b90d5120a382454e408d800e02341e396f300262b2c1cf8b39167a06e4582916911ee5bf44828172878f001c1ae8375802628aa12ac79f272a4132046c08d039f001c00996f315e505ce7048b28811b001c0098a2b088e5e741e38a2280d716cc2d68b48800f05cc003806b011a5bec666408d800e05cc046806b039e069c5c541cf886a17ac0038173011a01acbce803f19060c4c09440e9885603a20d3c1030c0637546c083e90342069c0f3825504e2062a0b9c08d000e01ac0b981ce84af15441ba40c188d63a6c1d3815b0b8e03020e7cd810a9e06840d380af03ce2da20b9c06b011a001c0818d810a9e06840d384f9015e030cbc4881b10e60d8c61740af9baa0fd46c08dd9294a1402046c00700262bba00dc81b11f202ba003c01b00d6073c0038145090e5bec0468b950b5a2e4a046c487189202342d68cee811b121c1eb8173011a095c21283290939095e0b98487011a206c85c8147081e083406183d71baa153c7398dd8811b242470485ad19a5001e0e7800704ae02340098ac484af004c5628b19163606e457f916911ee2414b7e83c8800f073c00980071b6a2c6a003cb1904ae1d6c2f4979d04de2bfc48280070793382458841cf839e00121bac0a52acd0c16212851e84af095c2d985b919d5095e58b85ad163105ce226833b0792570200dc06b2df6006a046c1730119033e6c48b0c80370c1403580cf003509462128dd509460fcc93b40cf884a)) (q (ReplayFast.packedGroup 6 0x91e2d68aa0847f57240a4c5ad1571038eae485ad1a6d00a60278149000205a4213802901c603acba7971e829300040278169084e052455485b7154e038e35886eb0bf6151c25380e32f4900a6375819707ae109c01482472ca1065e0b4842703fe0cec22581971b1905f62d695c9194505de65f85ad1985059665685ad195d01d68ab8cb280d7292c5e2838f1775000e2198003047e0d6a027c23502ca013c5f38b53149e49242d6817d04a1013e0b280010bda01ac0278a3b17062e24a63832316fe10441eb80750c1616b42db8543170a2e04040c0a502ed01d645884c90f5e2df2027c06b0bda05941a48001039a107412c843304ce013c4e18cbf01061d841eb80e7196a16c465d807519461324154404f84ce00040b2806b04b210cc2f6808104ba013c2d685b7216e5df40c383bb04da38643b083912742039c650426d87be330a133c00102ca01ac12c8a7f1506020412e804f0b5a386485b977d14de0e4403a8a7884b317b40008259298e0c8c6598cad0882020412e8e19126a595c3b0818707ae4e8464f91b5195e169ca8b80e72ae652e212cc99f14f5072e3b080e680d70594000845300d60c8c1eb87cb0f86458c12c87730cde072a0ecc1d9195d01ae53f85ad0b6e0f5c537806b14f9092e37487cb0e4d08c66ce88b28397114c3e594bb0811059611a800102ca5e745ae8a370b5a16dc5af813b16b505f60008323298e02940be8a311852305424880810f7a1b4c0158fde82fb04ec0004177894e559a0b2d79d16e24924bce85ad0b6e05940008b7300ea2ddc1fb8b6a82cb267c0008a43027f2ec45d6813b8d620294253830281cf0294a2081772965020e9028ed304f2386203ac77d0a0901aeaf8877522ba4e3409f4025af3a298200ac19b00b5002600a963f07e60cf400a81cb2c7e5cac0419240800301d41a4800100120c6c1888009002601d41a4800102760094159800501ce3a5c13386bf02ca0a741258f1b08221ecc47b90c5120a42dc9938e1900d5059600282ec81cf002403a834900020acc09d80051462009400981410496039c009800900ea0d2400082b3000a04ec0a08025053a28c45978ac9166659fc13740e781ce2be20a0c005146208c45748add0a362afa012c07506920be4000400980ea0d24000800902760d2400080750426004c13981411d2e00920a0c0131452004c03a8349000209cc09d8213084a0be418e8141143e17a4073414184922b2c87d882480eb0d2400092490282004c0b2863706d205040b2863702fa16c409d801304da07f41e5833b0692000422580051462159c220943b00ea23dc30584750f66542435882c50ec2481470c8591121a141c434426d95b25e7455f4165869200044cf80130276059412a826d161a2ccc241916884db004c1a480012b920f8c5144255855e2ba4aef8adc82cb00141188b4d064e2ce20a0c349000249240098005056e0d24000899f000a04ec51880130c0e34d4176825503fe109c1a5844b06760f2c91c943b028221c445894b702ca09b4305831322690d2e00282ed004a0c9e58583f7165d095612a817c80d701ac26242ed95c616b457242b7969216b45a6424b84962ce215ad16916050abe8b48ad8853b10cc21c8b2883d7004c0f54255802616b4567979d161107ae24f8b0c83331e44247417d802600140be8ad0832f48e40a041658cae4d42033c067213505667048a2881130224568413b869208d4000c013000200e4003813b0fa60f5420f858d0162517c2378327004a0fcc3ad965b26a2095431386230f0d00962d6802480eb22c445990c52876206c1129215129e2b540cc819702b100960f58ae280030a740098039026a0ad415b875b000210442d88075079618dc01284252946051c0b28afd1c3a032cb698e0d0d7e28745668329022a024c26c40258b6210442f480251c3a032c1268b0715861ac4bc490bb052d0936218831506c60abca024075807204d4009829d056a000415b85b1082217a403a8e9701ce2ccc5958ac91c3a032c35896d32f12144414b40e7884a1044ae491b5033628d456a882500b60ca42034075826a00e4009829d056a0adc0008e97004a572449f8b0301ce2b22012c94f161a039c56a4001800e00e400982b5056e163412687cb038a16c41768ff50336165c8bb8b2b00020ca4358855100ea009405f42ed8072001c09a8013053a0ad412682b70f9616340e28e971fea066c23c893f01ce2c0a15bc5ad15ed0ad600982ad800e2b5a14ec01315e509e6b0f803c84972ca4ae48b3c84932b7c8da8b2884472b2cbce8b04817702ec8da41eb965a57245a4417d80260226bce8b0a8073022401c8eed14dd00e60448039100e001201cc007026a088c0f5961308e210f42f6803914762a0c20e826f218a241411382251c321bdc17681870ec20d6c1244039ac2610f42f6800507a6092c6f490c5120a00e411382251c321bdc07581870ec21b4c81991150fa605f43d2871d0021092ebce8a4a823345a420d86cb023109268198a78844700144038471083207ae23881490009078647c814c832b027c24440dd844607d2044c135000e02245378c6917ae03740ca83290bda10c45b9826f007e0a0c13c860b074631fa0cac2d7187103760c283d71bee436ca6d8d7b01ba330c70e958f0e8a124a0c2c01315f1039e20785ed0862) (q (ReplayFast.packedGroup 6 0x23e443888b109fa16b42db839500222dcc0d883c4831301cc85b8187031221c445888f709fa16b42db8395002317b4305854316e61bac1c780110efa2e8a0c4d0b7030e17b4219822700e610340e681890b5a16dc5ca80f329ee01aa0c4d0b7030e17b4219822700e610340e685ad0b6e03cc924806a81e7241403481fd0f7a1eec33a80f310ca028c1ad811b866a491a079c287051203ca051c1fd06b62194199819e80e700245b4400b8ffe20440054017801a005c0518072815f59cc64940a3ad625e745f3407380122f7cbce8b56802f2d44006cdb50146005c0578073002e028c537800d0bfe06ac90c8dff000e0e5c3b0820902361df42f5845d046e1eec484890f103621e427e829a823701cc00b80a314de00342ff81ab24321d841048a0b053d02be7228a6e80cf0cc41de9696809305ac2f291ff0b061d5c92e4017815e01cc05194fb2cb208541f5863b07e20fa40b585e51cc6180c11a811b2196005c02a804903aa161c3cc87510eae1e5c3c69737065a047c03385270e5102be0c4979d015d08260518a72832f06a41e8951f06820424087856c8313028c530417d8462182a057c0a3149645a447b8905015d05de2d88a88815f382411440a3adf6028c05797012f3a30c2057c235014601cc16e9701171a2df44038ba10a9e02bc22240a380e65c0c0c48235000e0b74051817d087617ac0fd8417066205dc6468807195e09bc6dc96cb007d05de21d81fb000e05dc17282852de6337a0bec1fb198605f467840a3970a2e54b7980a317610626b7981891c12242447c819722d230ca0e7c28503f60b920c4c235000e065c03982dd03125bcc0fd8cb302fa338a0cbc5e900e60b7411a800703960ef4217819709fa0aec1b788770a225cc20cbcb8907422e620c4d6f3176902be06180ae82ef10ec0c440b790e613f2051c3bd074101ce11a8007016e028c0398a7f1516130455483a12c42133a05bc0a30b5a29bc0398071aa3a06ac263801902ce02dc0384119a2d2324a051c1a700e736d40bb8235000e10540518e4503f604640398a8b14fe2ae4554843f06c60a1413e887310aa2a84197844d1315028e11a800702ee07ec08c8073151629bc0518a7e82ef2dc408cc119046a5ac40034119823201cc0bb8e45148505de039821c8233180c86a8235000e01cc08c85ad14de292c52085eb09fa21c42db8905099a291208cc431086a2e62039d6fb2dfa05dc11a81192de65c0c0fd800700e6351c6908cbb19d609f4699407383f6065c0398d36832f065c0e58ca31b12334a0e5ce090fd613f20bbc235000e04645e096fd174a05dcb818bbc82ef3824487887909fa05da0cbccbf1a4a10bc0c4c3bd05d1046611a8007032e59cc20a88191036241443981190b5a001c0c483f9039611840d483bb0b6e073a0c4d51b085a06aca8e9523000e13f42308189077617aca58876112c207d404f836c839f07d40528c70839713f466a83631949065eb7982352e0616b45d882fd172905f6142843705c901ce11a96fd19ba345403995ce82ef5bcc5d74169862a0ef42504119ade600242d68119046a3754b8196fd085a32bc66f82091a2d04660038dff19fd028eb108ab9154213a4271408387ba573a039ccad07ba3452027c33d013900f60098254801300f41a4800107ae002401c800700e6013c05180830b6216b408c8c1b1bf205a208cc119045e00020b4cc131b122d720b2c8b31172206c43c83632ee90466051804f007a0d2400083d7001200e40038073133616b460983150b62304c6128c1b0862283ca5086b106ad028e0008807010700044cd8349001200e42d6803d000e296a027c03d0692002401c8007000216b44cd8be6807b0d24000803d02d2109c0048073087a07f41eb804f050a536c0618118809f00f41a4800107ae002401c85b10b5a013c6f097ab014a32d2027c349001200e42d68001133629fa01ec349001201cc21e800107ae00e404180a302ca16c42d6803d13362ebc5db831529421d1425e403d8692002401c85ad0b6201cc00083d70bd210744cd843d039a00f496b8745009e12f46964165800253a4051c083069200240398039014605942d6817705ae00044cd8bae82ef0d2400480390b5a16c4039843d0bd200040e6841d007a4b5c3a2804f0002266c1eb8d2d2c52029401541658146020c1a4800900e6000401c899b0b5a17a455c824d1551013e1b190e9009d028e1a48001001200e420f80a306761a9c2d68807148e107c000833b0d4e0b6455c40a38692002401c80010b5a266c4038ab92b922a82041c00900020f5c05181cf06920024039843d00020f5c01c85e90b1a16c42d681650822266c0e68177196a29fc5c189c30396020a0b2c349001200e4051817d000216344cd816482fb0cec1a48001001200e42c6841f0d4e16b40bb82d91705028e1a4800900e610f400083d7007217a42c681cd02fa08bc3e596130b6216b40b28cb517061044b14803d014505f61a48009007200044cd858d02fa05da01ec8f712024314233803c809f10cc2f6830b0052354a01ec225005343140fe822708f600f2004c001133608d4000804f084e05a41eb8197005211cc191800903e100a611a80291499038e0718d1a80530004027802929fe436a014c001009e0964000804f032e00a4537823f048d09663e590b12959) (ReplayFast.packedGroup 6 0x2abc22084cc81c700dc005800d01c601540738c130bda127c2a2813b1a59039e00580e300aa00dc00680090b6e04ec60894f70a9e04fc69840e3801600dc00680e322d223dc86280e703025ddc5e840e7806e319a071c0370b5a31a2057c6b1216501260718d3a806f00dc53080af0276039c057800b006e01240908cb50e9a278c65081b10efa25b471095172ae652e42cc41218b6e30da073c0af027600dc0058009009232542db8c96815f10440058121086617b401b80e7028a02940578179197615443a689e329423294189849b026502be052816b1d7e07bc1dd80ae82f300dc2d68c36828b002c01b812101ce17b40a28cb70a8a182c2db88b9197621e40c084fd1949051600580370242039c20885ed002a05140c085b1194105162d885ad1969048601b800d149e002c006803702422fa409d800d001601241284121801a00245ef85ad17ce05ac0c08be10396278c0f08bec81e717f425396d1028900dea5f8179006e03cc1b184fd024229cc96a95a71509048609084332c761034793803700120c4c1dd84cb2e1645a43d788f682f3048401b80f30bda45a416b849f11f204d42a192d5029a29ca090c179006f002c01b84330bda45a43658d77033e127c47b8f1b0626150c86283bb216e089c0c380eb03ea04bc04c8262806f03cc0068009179a04848b482d7120621e427e8bcb179e04141e88381071e00dc5e94121801200340798bcd036245a4481887909fa2f3a01bc0f3001600340d680c301ae034413181e709ba07bca768037022e04841f983fb2b6611145e541ad80160034a7d85b717a901260b585590092499202ac16b1dae499402a80d107ca1374155419f886606b2079c00b01e612ec0cf41e18e8a1f2c2c38e4923f5067e079819f24920b5c624419fa49216b416b8c4681e703cc5378179042a29ca0bcc00d149903ce079819f001a002c0c0817902d606b68b486cb11ee3c6c86283bb03d9067e005800d033d03ce0068a31081a073400481ad0866078463f82d722d223dc86290b7044e03cc62a41e183c208560c49168841307541b141e18b5a31ea0eac01710e106b60068a31001235a43058543035a308461484b90b6e0b5c2b28c1d17ee0c4c052923c835b16b45ea419f82d64994061821507da0fa40c0844522d223dc482819f29f22fda0cfd4f917f638245f7418187a212520bec5b1154d04fe6968cfd03c252aa08dc011029a29ba012c6b12591006e37584688017006c08d829b001603ac00d80250236003409f817d0bda20648628217044d05f614d8819218a3a2c557411b8302002c0758025023617b43e59559085a05f41134181801603ac00d8025020a046c2de806b1d1605f60c088b51049046e00d817c823334dcb588d02821b17b40c0860b087a22cc40d802e80d7110421e8ce2805f04d4b398cdc804b006c521800d00362d6400580eb004a17b43e5832511ee4314aac842d044d00960cf801b80d62984012800b005e17b40758433044e2094862887100360434073c009185d006e219840f0036118a017c02500160414035800d005e039c5ee84310f965ac45f3822d17c2153c37391fd077a350c17f8f1a81cf00345f6800d17ba17ac2189713007d01aebce8024805f00240358bde805b068c1a040259472002c07580250bda10cc1138825218a23e4438810516ca0d8c1ca4025801a002c0828118801f242441280108017002c0128a390017002c08d802f001a05f40cf85bd0a9e5434bce800f0882153c006950d00ea0f441378905005a3864a7187610da6039c06f419f82fa153c5da800d2a1a067c0078bb0833f0c940c4c01711ed05f60068b59027f5e745f1402f801600bc08dc54f01031b9c96593410f96144c35595330e4100be017800b010203e408d813f081e07f40068a31014a153c153817d1b1230f406581652f12030c284812d0626118c43890c510d642dc2c88c3882fb5e74616413f96ce0b5c5b2411b801a046408d8d891791046ebce8bdc82330b1c5aa4081805e020408c811b027e362420781650a8a30d209fc40f1b1204fc2f6859d197104fe0048c9502fa327208dc1350bda5e742ce8c888233046408d813f0236102c5c48b8102fb15140b2d71f12ee0b9c8b0413f88160c544bb854516dd046e0048b9b16f61514206831512ed04662f68b9116f2151424f4081805e00341538119081e046c6c48bed17ca17ac2a2808082372fec5ee8bf30bd615140be411996b62d4c5aa8b630a8a0594bd6402f864612b4191854f09de1bac1a3853b003e140c349802e815f061c02d4081801a5d4c8b340738b6234c4ae48d1280d30f440d681f28017002c0348baf2f3a32b2034c00b001201cc034882112065ac408c40738b5a16dc005813e80d33acc0574017a18a2414008c3092cad002e0e68017002201cc040811b186e000e20784330bda59cc0a98819019630248628003216e089c2d6831700d2002c426411bad6232fc3e594f72a0647f465d89a9194502060048c970b6e16b42a78c9501023262051c40f09fa000c4384073af3a0042035cd89026900465b2801116e100561de8014802301cc20684330bda07f40e6801106c60a1443890c5120a16dc2d690b7044e061c034818900d609f43de87bb0146219436b811a83131f2c0c4950316d506260fe83ae802301cc0c48825218a)))) (q (q (ReplayFast.packedGroup 6 0x2c02182c10091010e01780110016038400e80030bda182c45983d106520b042c58118805f004400180e1003a00bc2c680390086150c2a2813e808717ec22085ed0c16043447588b101d61b4c178402f8022000c01780378a8a34bc2d68d2c805f00742208011000617b4070800b0c16043447588b301d6206c01780298da60ca42a780df05c500460088003003a17b4070800b06520b0469885450c1622cc40d88f92d8606c4706401181c2007400185ed0a9e0044014820f04dd00a63db85ed0052182c039835e8053110445888b3218a241411394e301d61b4c965934101dd00462f683d118da09bc22090c5120a00cc11394e31c960eaa001c003029a002a001c003003900360ea81b28007038400580d3039a0b040068011014a04dc253800318f616b463f40038052000c2d6803918a900a62f6818118ed0046006800b058200a407080110a8a081c1ce808d1a81004607081cd01a600a40068043026a000c2a28ce4801b00a42a1800b065200dc16080cd0866038400880a5015e1ac409b800d091612a425581dd01521d4497082a3288200ac0c38761216e481441286bb18b1004600582c1065200a4070801100863654219840f0bda07ec2a28d09037a00fc137882510e6089c1f382df03b22192021c0e1081e067a008c0110a8a33a2008c545026a028c2198cd1037a5ab463688250022339a014c0e10bda073430588b3103642e445890c5216e23e4219840f0bda05e496b8571005100de21980e1081e17b41dd97192a0e0aea00ec00b0652002c0a6800b025200dc5f8854f05823064a86843f003a304c0218bfd011b16b401c4043a95616b447b8c15120a0b2c2db8c10803b002c094803717e20b0460c843f2a1a038413789050f761d8400e8d9500862ff200ec2c1014a02bc09b801d091612a460a81dd2d122aaa021c00b02520b04a868c190a9e03340708c110a8a182c1a4843f083a07ec45888b3120a23e43de92d72a921b4c3a286bf00861c94355968b092e40140ba835101f500de04680e1001604a416080370bd217ac13080392d62301201bc00b02520b040708037014a04dc2538bd50b5a2f5a01bc2a7040e00dc0b981ad007216c42d68c1a835b151417b41738c160a0c5e64037840e00dc2a281ac816f00fc23681e1057502362b3800b02520384160808d0bd217ac518803902e631b460281bd016e303a046c0e1001604a416082a703ae0334305808d014a02bc09b848b091a12a425581dd00621d441a2802d0ac61d840f38bcd084a1a9a0f3c3492d5a0994a5885f5181d0236153840f037a3654439846108c602340f381e10a8a2ffa0f0c40f03f6076407d81e083cf151460f41e1903223dcb3c90b883b30d341a793ec83af002c4598179050606f460286b1116a0a5a0dec00b103623e4b6190b903634b5c89c9224835b0a9c20781fb0c1609ec45888b31172206c43c90b92ce611845fa8c25069a03ea0d0c165033f032c70e82b88303005c1374179882a22ccb5588b882e730a407c8c2481c3002c19480e1022b0244b8b40fb887e08e2070c00b0582038207ac329021646741c180fb01ea1b3c0d0816f0126096a070c80700160ca4094854f029a05cc05280af095a143408a86b109f612a429a8725059a0afc95b80b901c200b422b4173900e05cc5b64175a12a134c26a8795013202a42c3417380160ca4094814d16ee2dbc2a28b6716a210440b2414d8a9e0ca4158414582b604ee06684b6824315842bd411b886617b40fe840b2e3e25dc30582df116622e442a88f910f2563c1a78f26822b143408a809281e700140b940e7889653c204bc7cb012d03962a481d681c71f4c0ba406b886601aa06ec1351995034e14c80dc80730d2401c40cd81a61202009c1cd0025014e18e805280eb10dc1bf400d881e24c2005c0dd0016003403a8a4f0bda033413790c5120a038c072890111f2225430585432c26046c54140e59bf64b5a071c0cd01ba002c0068075149e17b4bcf860b116623e496b8a7d0e8a0f643e98dce81bb5e74066c075001603347318a38819b033461b80cd01ba01d4072800b01c6108c1ec87d31e72517c8178c3d1862039ca5540e3801603942db85ad14de0bac07996b101c62e02079d6b1171103960048a7681bb03340068bc8819b0334005800907b203742118f3901ca1f4ca2f902f2dce402c20d8c7b18a60d643d88c5f01cf381447b40e5819a00345ea40dd819a01d4bce8a46819b037403a800b001a002443e87d30e8a033421184bf0ae60f342168a6314ca2934533841b0f620a140fe9188819b0374005800900ea00342d68a6f05d6039420d887d0e8a1ec4480846711ee24141ec90250ec21f4c06680e71c3259cc52540e7a9ae28da066c0cd14a5038ea55839911ed033651f85ad019a3acc537881907b20bac0de8fad1536381454840dd80ea16dc5354075900e002a02ac0dd03ed00de1618b5a801700dc0718a7b006e00340718be30bda0024649800b00ea015465694ab120223e444a860b0b6e150c65580f3029a32ca03ac03701c600345f180091926105c0058caf0b5a32b40b5818124ca076403a91f9104a1f2c47c934f23f5038e01b800d01c645a447b8905024204ec2a28a57154e17b4073413b893e17b452b4121a2d223dc48290c514de295c00891b5155e56a454e40e7a9ee) (q (ReplayFast.packedGroup 6 0x28a40e982d714450256001802f14e50216001802f155d01d6001802f146900ae014802b149901ae0a8800a805700ac03a806b011a16cc0428a1c80eb00ac03a800b042617b400b826f147102162f6818080eb000c539402b80ea00ac04280131449021600584290bca05ac10c80d50426000c54795c9150a00b42288069013a05da015c08d0056002c009806b042a288a015c02b059201d4731801300d65724514402b80ea004c510802b009e02142d88a6a810b10a403280d502d617943588e1d08220a5c3d885430e8a005c2c288710aba2374228809d077607cc0429566809f5724214806501aa05ac54e802d08a201a404e817c805710a403280d50b1a000c557809515361a9c182802b009e365204ac42900ca03540b580030236010c9048aa5005a114404e806880eb00145378075014602bc005946d012902be0028a6f002616b451740a38b5a2a2a04ac00514de572422085ed03fa02545548aa11c3a1044b69958f02ca0f443a285450a0e005c55888712882118c3b084f31b4a481204ac005043901d60028a6f00060522035c013146a000e03580af012a104403a80092c26000400180a2817b1f2c17d407580d601d4057cde3000d01d6014806b015e004c03a40af815e104405140af80d6584c549406b802636d401487cb012a102ca7b95030146002c03540a38f9647f43b687c10dce0dc405c81dd149a150c35584c312ed025601494f714de1f2caac961306ea002c1b885470b6235f2046c00514dd02260098a1e803f007c0054005800a11c400540758012002c51340738426002a035c1c522ee3fd200fc07302b60bcc035801f08a101ce1d3811d07e610a410884b308c901ae301816702b60bcc088827080cb17949b8404987d61772022c6eb09de041406f4043a36a066c0fe840b00c60ef419880748073024406d8429074e04ac0a28210806f0c8c2a784ef020a1bac29d84ad1c9500a60179613005100be00e802f000a0612017c02906560074000802f002600dc21187d311a200e40584037805200bc2f68013003a00dc56a826f2f3a431458691b505922cca01ccaef077644446cd8af080530074009803901e600a4017821b0dce5054160824910465c2201cc029249200740148005002600e458c82d705822c2a01cc01d000200a40098039026a0b5c1608b0080730074009802f005217b42058015007218040ef8b1105ae2c0a01cc2c1005300a400e804480530074009800515f200740098029005e572401c80430092062415a4049805e007400985ad042a112ca7c82950dd604142a7934106465bd49658b09038209d42c24043807200bcae48029002600741cd807280730534014c01d000200bc0028013007200a45a68b1b167a2c9c16b85ad02362c345a4854501ca2d0a014c01d002600e4017806b008603cc58985ad166e00a40c497088053179400e8013000a38ac07280c5166a058c2a2813b005223aa021c039005e01ac00e8001000a004c021804916460b5c70e811b161652ac2a28b4501ca2d02024c02f00d600e4021801d002600041048049160210440b285ad0a8a2c840728b1e80930074009802f00d600e40218209081605945758545003a004c01c80050c0e16bc0728af480870074009802f000a04d449c8b190b5a0c1c58b83130086085457f40438a9e179400e80db018a38ac0b180cd01ca04ec0968095162a01ec2a28d850a7500e600e801315fa00bc00e85ed002600e40798181159500e600e802f006e0004002801316322b441b581a0806f00bc2f6801704de00741d2402f805e00e41958036807300bcb09801d0072004c55f802f0fa60504bce968115b100e6b79802f803a010c11a96fb005e00e400e804380262b5a01cc01d002600e4189832906460ab45798db5003a0014009840b011215fc2f4804300ca07aa01cc01d0002004c01c8049158e56b4bce8b0080930404009801d2b5a01243748373070e0914111818704d21c1c039cb032f3a2b22024d5ad003a001400980890446180ca5c84ff15825e740fd85e900262c3421a96ad04de09fc3dd4039803a004c01c82ac8087001400980890bd20ddc0678431007e22d40f093ee80735bec01c403d8f96094c0854039882e007400080050026040c6c08dd52dfa153c05e812f085a01dc061822b00723524369803d167a2b5429282ba807b001400986f71212206c1068ad11596072c564403996322c4c58d81cb162100de00e96f3002600145728423076e038c468803c805f007400982ad000a153c0818d812dfa0ea40c3802f006e104c5788aed15fa05a45794037961a2c2c5828067160500be002801316322ce458583f9165e1b2c18a84d0803b201c001401183e207d404c80a88007002c0a6800301c2002c01b8011058234dc0468118802300dc00880a5000600742f680e100160ca4057813727ea12a425384ab22aa00bc20e96c304de2424412801729c63a2c68b83ef19bd00ce862890500663a2c1d694e2806f004401b80f9001603340528003003a17b407082c1015e04dc69d848d095609bc01890c5005a46d468d40378022007400580cd014a02bc09b848d091612a425581dd015200c43a885630ec2543c9a4402f803a17b407083d1006609ba008c00301c2002c008802f006e163401c82c1023100de0088003006e00740018011005e) (ReplayFast.packedGroup 6 0x600093ac82cb00045df4163800213aa0acc00109d9011e000804682a300041f0414d8002064a0a4c0012bf905160008c2a82870004b5041418002564a09fc0011a4d04de0008ae6826b0004551412980022a3208ec001191d046e0008bf88233000455641118002335a086c00119f1042e0008d18820f0004695410180022ada07dc001168d03e60008d2281eb000461340f3800234e2078c00116c103be0008c0c81d3000460140e78002305a072c001167503860008c9a81bf000459240dd8002343206ac0011a1d034e0008d00819f000468840c580022cc205dc001169d02de0008ad2815f000454040a38002329a050c001196102760008afa812b000463e408d80022e1a044c001176502160008bc6810700045cf40818002292203ac00118f101ce0008a3280d700045cb406980023382033c0011a7901960008abc80c70004679406180023312029c0b50cde0c32027c0012d862e7a021c3e926e90036006800a805f00040068d39046a00040238ce102520004b7e8d191a022ecc0fd8cb10106013c69e400d8002525c029800d0f9600bc4f58d0f18060b04a819117193633e405d80dc805f0004006949700a65b7c0218bc316c200043e582c12a06445c8fe8b8717522e5c3b083bd005d010e000800d0f96014ca4b804700860b0430086e70a9e4bd4394872701021aac36880612571010e00087cb292e01946a28c230086540c691404380021044198804300c6050c67682731979019600087cb29ae0b04a818cc117d65c146534053adf60032027c7cb01ea03a201fc00116e900ce0198870801b0004a4b803f001a5c04b50840f008e36040948235030e57f400d804f198a0e84679404f8002013c36584ed2935013e0008cc100ce329a006c00117b2006c002800118fa003401b8008807f0004a4b8b748077048cb4a402f83361462016c329012604ca015c00118e500a621483ff08a20b3a013c77108b5007e0008c630892320200ec0011875006e0008c56802f000454c401580022f62009d4c5000d003e0008c628017000463540098002312a003c00114e100160008c8080070fa41054001800e08d40028001003e0024003842500060c74005800f002643ec4848e09179d004e00780050002005400e8a36801f00140048001000e005418e800b0006007c21295c9001e43ec5b5400b800a00241888006800700140038009084a000c00d831d21f620941888bdb000a000400f801d000646d4552400580520804003800b094a004c00f85e904de00140138a93086a007c2f4800700160c7414689051c1252c437b8a910ec21b4c22583d1002e039c18696ef0056294a013c00500062a6a009c005002a2da2002c029004e00b40028a6f005e004c2f580072f3a09bc51180172b5a0222017c013002a2872016c02d004f002c00384a5004e00bc00f85b10bd2002c003803b04de005cad68a588077002c003831d004e00bc20a81fb003e17a4358803b086a36e414b96ad0f761b4c2a1858f0e4a1afc236868e8077007c01780270016001c2f4826f002e56b452b402f803e009c0058007094a17a413790c5010a001c18e85e9051a000cad686eb14be06748f68aa501d655fa016c01300e900ae0838052804f005451c401b802a000c5bb4015802600a451081ff000e002c00f828d0076129400a802b005e10d40138a5301e229543b389a7063a01ac2a195ab0036296a013c02b000e002c00f84a5002a0a3421484710006572401f80651c5600b4548831d07ae1d6c6ca86a7004e51041f9833f2ad20ff201fc01f0056572400381ff0016129400a803f01e2091a01fc5ad152d00be5498a5701e2572454e402b800e002c2528015003e00ec14681ff00062a6c52f80f1154a46d40cd882908fe0c7448685ad0a8656ac271801b803637f200ac015000e002c01d801f0056072c017802d14aa001c005801f0056102c1a48015086a00bc214816b051a0b6c0fe800f1b2223e418387b30f620c4c35f8745061e0b42016c00b0852019406a816b0bca001c146844b005a136c034831d2c0500be01f801e80570054003800b0076007c0b8804f14ad005600f85e9000e002c01d828d0852000c52f84170b5a2ae42f28e6302d6019455780d5002a0c74552844b005a136cb018068803f002c00e8212800f004c039808d005600a4017801f000e000c5438a25151e072c542819702ed00be0178073805201ca046c02b2de6007c5314073803e01cc512402f803e00a4051401f802600bc00f809500565bcc0468a1d0bd60014537979d04de288c48282c902b10236017946d001500fe2d68a6c805f007c04a802b000e023420b843f0bd6000c0178a1d145609bc01f81fb03c203ec6aa8353014d023600e800b0426025421f85eb0056001c20b808d013a072c050860b0b6202bc0fd96ad0f76163c05b40af9482065c52240a182f228e204ec08d012a10fc00e800b042617ac0158a4304de24143dd8e090ec22a74226951f03520f44016810f02120ecc1da811101520fac1fd82e101425a9402693e90f49023600e800b042600ac00385ad082e025421f85eb011a291c0e5826f007e07ecb568aa101f61eec22681a909c9023600e800b02e2084a00fc08d005600a42118447003e090c057408d805600a400f8a2b011a00ac00f8029012a001c2d68a2f0396))) (q (ReplayFast.packedGroup 6 0x544001803f0a9e08d406e803d005a006c6a6800a805f00dc001800728da00ba01bc003000e00dc05a802f802e00ba05ac01b0196000c01f841d03f608d400e800f0012027414296c0814351ecb45872a810b02842198431085e02146f194bb01dd02860a280cb0285025e2f980c8812310e4110408dab5253dc09f40858236032c0884075852202cc31840718bde56fa028c06f010900d6003802380460b0406e87cb23fa5564028816b07e60fa43c9878b296d008e011803529ee03743e580b50a9e025c04887c1096900d6ad48023076e00d46da94f7038a05341ed8fea804753dc6da807102a256a40a681c5004501c6a7b88070019014606e854f00a1008e0bf80231f9d01ae040803b8632044a009c0b30771000e01d806b0bf2178c009808d243a119406b80d102de000a035c03b034e001a01dc03b0c1e001c06e8071014201ac067901680d70eec307800700e201d400e8db500d60012050c235014201d601d800a80e300ecb83846b0182051c0a881b900e25bf400d800f298201d2070c3e928a5037607087d101b903862a680dc81ab0284005405980b2032eb7e800680b3016400383390011016600a803f2b52001c06e840f00b200440a880050196387470697890f660744061854f0d7e595ca9c813305a603a436989550e490166003803f081e56a40a2846110e60dbc15d80dd2d861afc06185110a9e40ac02c83cb26ed034e1f3887310363da442c80d480d3039403480d30ab603ca05acfdf095a14d412b40778f261e6435585170169012e0708204806b00d4072803502160efc0694029809604f403b81e5005205ea074c825218a162c438836681c30cac3ea800681bf17bc07a403380660d8a06ec0dd01be0cac16b800a81bf0c8c00440dd86520072067d6fd0281031e00e83a1001102ee075812680cb0fd41f48064805716d401540b7863a0cda046c15b011901162a78044815f0ca46d1408981d204dc6a680f0806b00d404440a3813a01d4177801a8143056400e40998c62093c1d883eb09e1013e2a792c8804301dc0274019803200840564091813246e2047c0710139022606283bd01bd02160bf8fe281070644a9c40818d9a1b6c393402ba95e00aa039c17f00de05447ea807180160f0c00d406f804602dc06f815301f5008e0b28023010501ae21a808e80cb51fc02140638822106c050406180c2034c207808280c3102c20a808880af005c0794055863e0812026c25f23f20134099404fa1b202b2023c01d2f3a00fa020c0e92a72033a01ac3c107860432016c02d00d210fc033402d886a10c40314023829e037200bc0172de6002c20881030b7e00b4023807102a20a042a78143004600d4041810d0782565c04782bb06de21cc07080c30d7e013c066812d008601340aa403580e2054400b96f30016040c2df802d0502050c6a683c3008e153c01182351b0204bc03581b50376024c1d080548047040c6c08057025d005ea918135006a04640388073005a005c6da804100ca135c0378d510202008c04040358076020401680172a4604d41758065087608d409481cf084202ba016cdb5000e02440168007020616fcb79800b02860e7c1f1806b023a0564b7f402d85b6001c1cf96f30016040c2df8143069201c407f8061010a03b40a882db08225bcc016887110e62414432881b11f219f401a823d1c1a360caa492d70272052c32487310176028c3f086c308f902ee1c986d5018e09aa042c285003901860a180850176041c03083c1062a070a076c07102a2001cb79800b00e20e7c08185bf05b603fc0768411005a21cc47c958f0f66192401a8731005a21cc40d8871108e09040a183491c22042436b86d50931042617a8315003903feb7981fb006903b620881432de621944388151005b0d8c01640a9830e4862038d51d01da06ac0fa81f1009604240c5812103b6043c05480712e06060a076d703035603b42ba892d000d03b63c881ab2a3a03b4a2286110b8a149c49040edae06001a055c3e92745027e12980ec8123033408183291baa36041fa81b5037602acadb812480f7578421280db0422058409d812b084a033474d8211038e01ec450408d843e17e42f1826302ce0db46324055a95e007201dc1f9006f5bcc003401f812a007c00e4035811a01ac16b8088805b028472e80a28023153c1948011005a04c402a8132802303340ca8203013e128c0488099014a0044403802d0652153c01b800d084a072455d83792c6a0df4160817108ee0774352872503e20af40d18456802300b406685fb006a138401d81952036011c008403b805a07d401ac02d019a137404f8035008e05b40fb4035819a137404f80d928e900b6016803507ae0f6408a800c805b00b40d781e9034a024c01a9474805b00b401ac3d7008d00b601a854f026203fc0168561047604cc06d81ef124200ec2578588807715840af85e70a6100d605280cd032a406c04c926f0ac217ec2d2804729da0d1449084af024602e40cc4011819a027c26e81f1019a065404f84dd012200442f3803b0ac2026411d80351242057449e85df0a5a1c9c3c78724807703340ca8561013e1374490851d0af20fc4201803b1279048e0918561013e0264a76855f07d600ec16a417387d6574a000c0010822526a0b8c33f07ae26da0b5c54f295105a61fa96950085) (q (ReplayFast.packedGroup 6 0x3742a7801b00260084016801d0006005c006808f02a2000401f80610012034c0444009801a003c012800300d2039a000c01d002e003400c801b000e003c06d80230d7e0004b838d348003006c003801d002e00340a8800f011e03742a78013004200940018005001200f40004023803a006c003854f01ba0c84392400d8036003c003854f001900663698017004a003c00380dd0a9e006c0098021005a0074001808f02a2011c0028009082200f422f8871120a015c06f87bc802f005c01288170efa006436986fd234a008c01381bf09bd009e00b877d0036001c06e802707f60fd414783b9036e021c049937e804f005c3be8025102e001c06e854f00360b5416881171296510a011c01b000e00740a8800f011e03742a780130042005c04580030a2a10a40c3803f03c6010200cc01d004a005c3be800701ba153c00d8019004601e48a887252d26009c21480db02d205cc1d980290421009e00e8025002e205c007805f00e5008e00b877d0026006c003854f01ba0ed40df81b70126008c05c872500860262011c0170efa1a9437a40198036001c06e854f00261e6c392807d0171004e00b801d00360094003862f06861dc44ca80230026205c28b80190f2e009a00cc7710686145c2a780dd0e523f7c3cc801900b60ed41f481bf012605a2009c02b0025003601c800c8057005c290802707a200aa013c027003a5a4c0078007002e009431789950c4e006c03a80af00b2002a013c023004a18bc4ca80170ee2007400d80070a9e0374392879b013225540704023801e001c06e80170a4200d4012862f132a006c00e86d30022008c37e802f0a46009c02385c51d360162017c6270f2e016c03a80aa8047006c00380170a4200d4008801d0ee2003c00985fb006d004e00d8007002200943178995002e1dc41a186350c4e007400180dd0046036486c851502d2004a011c01b000e00943178995002e0d0c29086350c4e00742a780dd0142008c06d8065002600a41c6402b801e34d400e80a28047006c003801100a1005e00d800f000e0b0400b40218f96094c035401d8036003c003854f01ba007400b80230f96020412980bf0d7200ea00ec01b000e03741e5859b003a0084052809b0056006c1e5833b28e2001c0668031005e047c23b87710ac500be358801b07960ceca388425000e153c00180dd0e4a1b3405983b50d2a47944db807e8057001c010809b001e009405e801b084a153c0018995241a57d4075807b007e01640c680e7054a019a010c01d0036001c06e83cb0b360ceca3880110036000c01080ad00f20ed43bd877103b90076af8801b07960ceca3880070a9e01f40ee401b8036003c012802b002e0f2c003854f0006002c00a8009003a00cc002402b8036003c01280d5000e000c06e80230f9653dc17d822f005d006e012800f0016000c00a81fd010a007400d800901aa001c2a780dd009a031c7ff82a10889003eb09802b000e201c00180dd002a02740228187031e08cc0074045800e3bb40028003002a012c00781fd004a00240038807013a00ac2a787d301ba012439486ab0e4e011400d803f01c6007492b83dd104a02ec02e402b8fa6001c06e80491fbe201c0a8802b0129012636980490096013c1dd83d500060054007800502c6139c04a404fa99a001a024c025000e0374027844311a20f3c3be83eb00920ec40df920c809f014c35b87d3000e037402795f307aa23d4368862d0cc20a4a027c007100e054402986fb0d6e00943e9800301ba013c368865d01620eec3ce8761002a003c00e8009003607f40c78518809f001c403815101c6013a029c007100e0544029804f0fa6001c2a780dd0e561aac1aa83f3016206643cc85170601014e7768006809f011401f4025804a001c06e854f00a6092c0318017009e1aac3758105268201540138126809f001c06e8053009d018e0128053000e153c06e87d30e561c9c058944d07d601da022c003002a003c00280970035009600380530a9e0374012804480ab001c2a780dd0e4e1e543924053800e0f8c02994bb0d7e015400296d3000623dc00a800701ba1eba02ac00700aa002a029c0530f360f2c1e883bb000e015435f8063000e153c05b828b0a4201b2029c3cb07a20eec00380550d7e014c031828b00db00fc0378da880c7018c00580852a61014e0038071020a01b413b85210172001c06e844b0dfa03dc3cb854f00a6197c2c380fd068d01c6003854f01ba4b12036c4ef000d00de00580370009016e3b896be80af538c486882902a21d9404a40478006039c03380e5010603ca01ec003002a0dec00d40378822000c00a808f014617cc054805a802f005c04e8003002a003c005806d000900be0a68400803f03742a7809e802f001c00b8011003d005e003801107c6001c00580c7008e11cc0a44003800e005cb798002802f00dc1eb802e800736d40028007019600dc001803f1b6a08d401683bb083a01c402b846110e6206c7068147014e1d142a7803d018a24ec0818603002e03e409f909128ca055a01ece090079015e065810b00ce382402b4071806e000c01f841d1b6a08d401683bb121e21e4230800a806f00dc01ec017012900de00380cb000600fc20e802f006e36d411a80dd001e002c0028e090ece2424038858b01a900de06e90be805f00dc0178421000e) (ReplayFast.packedGroup 2 0x3000a1f4400040058c220002001c54b0003002400d800701ba153c000813302a2003c00180db007e030c00680eb001600546c18085103243140488ddd1d160234002400d8002001c2a780dd0261002600380110035000600d80070026007c012800f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39310 : (runProg 6 (evenMask 217) (s39310,get4 s39310 0) p39310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h38 h44 h46 h56 h62 h64 h80 h84 h102 h103 h108 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s39310 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,(R (R Z7400 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4530,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),Z5241,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6172,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u65 Z127 65),Z3639,(R Z7611 u64 64),(R u65 Z127 65)⟩,⟨Z988,(R Z4808 u8 8),Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5411 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z334,Z3878,Z334,Z334⟩,⟨Z1186,Z4953,Z1186,Z1186⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5603,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2870 120),(R Z6489 u64 64),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z509,Z4231,Z509,Z509⟩,⟨Z1358,Z5092,Z1358,Z1358⟩,⟨(R Z2183 u108 108),Z6012,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3041,(R (R Z6791 u16 16) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3458,(R (R Z7429 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z745 u16 16),(R (R (R Z4735 u8 8) u20 20) u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1528 93),Z5292,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),Z6202,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z180,Z3729,(R Z7747 u64 64),Z180⟩,⟨Z1101,(R Z4842 u8 8),Z1101,Z1101⟩,⟨(R Z1787 u39 39),Z5444,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6368,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z391,(R Z4010 u8 8),Z391,Z391⟩,⟨(R u120 Z1236 120),Z4984,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u103 Z2007 103),Z5687,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 Z2887 120),Z6540,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z539,(R (R Z4286 u20 20) u84 84),Z539,Z539⟩,⟨Z1395,Z5127,Z1395,Z1395⟩,⟨(R Z2236 u108 108),Z6046,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z6938 u16 16) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3527,(R (R Z7455 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4756 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1569 29),(R (R Z5328 u20 20) u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2523 49),Z6258,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z244,Z3773,Z244,Z244⟩,⟨Z1133,(R (R Z4905 u20 20) u84 84),Z1133,Z1133⟩,⟨(R u44 Z1823 44),Z5494,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u62 (R u38 Z2742 38) 62),Z6412,(R u62 (R u38 Z2742 38) 62),(R u62 (R u38 Z2742 38) 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4074,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1292 93),Z5015,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2029 103),Z5773,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2939 113),Z6580,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z559,Z4332,Z559,Z559⟩,⟨Z1419,Z5177,Z1419,Z1419⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6082,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3258,Z7110,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3582,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨(R Z931 u84 84),(R (R (R Z4784 u8 8) u20 20) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5357 u20 20) u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3843,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1152,Z4927,Z1152,Z1152⟩,⟨Z1845,Z5537,Z1845,Z1845⟩,⟨(R u120 Z2818 120),(R Z6446 u64 64),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z491,Z4170,Z491,Z491⟩,⟨Z1335,Z5068,Z1335,Z1335⟩,⟨(R u109 Z2122 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,Z6620,Z2999,Z2999⟩⟩,⟨⟨(R u44 Z585 44),Z4427,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1474 29),Z5210,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2356 109),Z6122,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3323,(R (R Z7200 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3412,(R (R Z7409 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z692 u16 16),Z4563,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1500,Z5248,Z1500,Z1500⟩,⟨(R u44 Z2440 44),Z6178,(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨Z139,Z3645,(R Z7659 u64 64),Z139⟩,⟨(R u29 Z1051 29),(R Z4816 u8 8),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1736,Z5421,Z1736,Z1736⟩,⟨(R u113 Z2612 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3882,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1196,Z4959,Z1196,Z1196⟩,⟨(R u38 Z1928 38),Z5616,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u120 Z2874 120),Z6498,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z513,(R (R Z4254 u20 20) u84 84),Z513,Z513⟩,⟨Z1363,Z5101,Z1363,Z1363⟩,⟨Z2187,Z6020,Z2187,Z2187⟩,⟨(R u124 Z3079 124),Z6821,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,(R (R (R Z7433 u16 16) u64 64) u80 80),(R u65 Z29 65)⟩,⟨Z750,(R Z4739 u8 8),Z750,Z750⟩,⟨(R u93 Z1534 93),Z5302,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),Z6216,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z189,Z3738,Z7770,Z189⟩,⟨Z1107,(R Z4852 u8 8),Z1107,Z1107⟩,⟨(R u103 Z1797 103),Z5453,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2662 124),Z6384,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4047 u8 8),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u120 Z1243 120),Z4991,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u103 Z2012 103),Z5697,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 Z2891 120),Z6552,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z544,(R (R Z4294 u20 20) u84 84),Z544,Z544⟩,⟨Z1403,Z5133,Z1403,Z1403⟩,⟨(R Z2240 u108 108),Z6054,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,(R (R Z7462 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4763 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),(R (R Z5334 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2527 49),Z6278,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u38 Z265 38),Z3795,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1139,Z4909,Z1139,Z1139⟩,⟨(R u44 Z1827 44),Z5510,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u38 Z2753 38),Z6420,(R u38 Z2753 38),(R u38 Z2753 38)⟩⟩,⟨⟨Z460,Z4095,Z460,Z460⟩,⟨Z1307,Z5041,Z1307,Z1307⟩,⟨(R u103 Z2063 103),Z5906,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u62 Z2953 62),Z6588,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z563,Z4347,Z563,Z563⟩,⟨Z1442,(R (R Z5193 u20 20) u84 84),Z1442,Z1442⟩,⟨(R u109 Z2316 109),Z6090,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3263,Z7148,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3594,Z7490,(R u1 Z99 1)⟩,⟨Z936,(R (R (R Z4788 u8 8) u20 20) u84 84),Z936,Z936⟩,⟨Z1650,(R (R Z5367 u20 20) u84 84),Z1650,Z1650⟩,⟨Z2574,(R (R Z6314 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R Z299 u102 102),Z3852,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1160,Z4936,Z1160,Z1160⟩,⟨Z1851,Z5550,Z1851,Z1851⟩,⟨(R u120 Z2822 120),Z6458,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z497,Z4194,Z497,Z497⟩,⟨Z1344,(R (R Z5075 u20 20) u84 84),Z1344,Z1344⟩,⟨(R u44 Z2138 44),Z5980,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3020 u60 60),Z6660,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z599,Z4447,Z599,Z599⟩,⟨(R u93 Z1484 93),Z5216,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z6136,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3328,(R Z7291 u64 64),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3422,(R (R Z7419 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z718 u80 80),Z4587,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5258,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6186,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3671,Z7664,(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1077 93),(R Z4826 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1758,Z5430,Z1758,Z1758⟩,⟨(R u113 Z2616 113),Z6352,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3927,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1200,Z4967,Z1200,Z1200⟩,⟨(R u38 Z1940 38),Z5646,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u120 Z2879 120),Z6516,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z519,(R (R Z4262 u20 20) u84 84),Z519,Z519⟩,⟨Z1370,Z5105,Z1370,Z1370⟩,⟨(R u44 Z2193 44),(R Z6028 u64 64),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u124 Z3085 124),(R Z6862 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R (R Z7444 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z772 u80 80),(R Z4745 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5315 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3758,(R Z7816 u64 64),(R Z193 u84 84)⟩,⟨Z1117,(R Z4861 u8 8),Z1117,Z1117⟩,⟨(R u103 Z1809 103),Z5459,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6392,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4058 u20 20) u84 84),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1255 29),Z4997,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2020 103),Z5716,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u49 Z2902 49),Z6560,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z548,(R (R Z4312 u20 20) u84 84),Z548,Z548⟩,⟨Z1408,Z5142,Z1408,Z1408⟩,⟨(R u44 Z2247 44),Z6062,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7069 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,(R (R Z7466 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z906 u20 20),(R Z4770 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1593 93),(R (R Z5342 u20 20) u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z275,Z3818,Z275,Z275⟩,⟨Z1143,Z4915,Z1143,Z1143⟩,⟨Z1831,Z5522,Z1831,Z1831⟩,⟨(R (R Z2785 u102 102) u126 126),Z6432,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z475,Z4118,Z475,Z475⟩,⟨Z1316,(R (R Z5057 u20 20) u84 84),Z1316,Z1316⟩,⟨(R u120 Z2075 120),Z5956,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u124 Z2975 124),(R Z6600 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z568,Z4374,Z568,Z568⟩,⟨(R u124 Z1449 124),(R (R Z5197 u20 20) u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2320 109),(R Z6098 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7188 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,(R Z7521 u64 64),(R u1 Z103 1)⟩,⟨(R Z959 u20 20),(R (R (R Z4794 u8 8) u20 20) u84 84),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1656 u80 80),(R (R Z5376 u20 20) u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2578 49),(R (R Z6325 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3861,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1167,(R (R Z4940 u20 20) u84 84),Z1167,Z1167⟩,⟨Z1860,Z5576,Z1860,Z1860⟩,⟨(R u103 Z2829 103),Z6470,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z501,Z4203,Z501,Z501⟩,⟨Z1349,(R (R Z5081 u20 20) u84 84),Z1349,Z1349⟩,⟨(R u44 Z2152 44),Z5990,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3029 124),Z6692,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4470,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),Z5224,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z6148,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3352,(R (R Z7301 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R (R Z7424 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z722,Z4690,Z722,Z722⟩,⟨(R u29 Z1508 29),Z5267,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2493 49),Z6194,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z172,Z3707,(R Z7686 u64 64),Z172⟩,⟨Z1095,(R Z4833 u8 8),Z1095,Z1095⟩,⟨Z1762,Z5437,Z1762,Z1762⟩,⟨(R (R Z2649 u56 56) u60 60),Z6360,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z382,(R (R (R Z3988 u8 8) u20 20) u84 84),Z382,Z382⟩,⟨Z1229,Z4973,Z1229,Z1229⟩,⟨(R (R u38 Z1948 38) u46 46),Z5658,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u120 Z2883 120),Z6528,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z530,(R (R Z4272 u20 20) u84 84),Z530,Z530⟩,⟨Z1381,Z5114,Z1381,Z1381⟩,⟨Z2209,Z6038,Z2209,Z2209⟩,⟨(R u124 Z3093 124),(R (R Z6932 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R (R Z7450 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z830,(R (R (R Z4752 u8 8) u20 20) u84 84),Z830,Z830⟩,⟨(R u29 Z1565 29),(R (R Z5321 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),Z6246,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3764,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1124,(R Z4888 u8 8),Z1124,Z1124⟩,⟨Z1819,Z5472,Z1819,Z1819⟩,⟨(R u113 Z2714 113),Z6402,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4065,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1278,Z5006,Z1278,Z1278⟩,⟨(R u103 Z2025 103),Z5738,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2927 113),(R Z6568 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z555,Z4318,Z555,Z555⟩,⟨Z1412,Z5151,Z1412,Z1412⟩,⟨(R u44 Z2255 44),Z6070,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7080 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨Z927,(R Z4774 u8 8),Z927,Z927⟩,⟨Z1606,(R (R Z5351 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u113 Z2551 113),(R (R Z6302 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z285,Z3824,Z285,Z285⟩,⟨Z1147,Z4922,Z1147,Z1147⟩,⟨(R u44 Z1835 44),Z5531,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6440,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z483,(R (R Z4127 u20 20) u84 84),Z483,Z483⟩,⟨Z1322,Z5062,Z1322,Z1322⟩,⟨(R u109 Z2110 109),Z5964,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2987 124),Z6612,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u44 Z575 44),Z4383,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u124 Z1458 124),(R (R Z5203 u20 20) u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2324 109),Z6114,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3318,(R (R Z7193 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R Z7577 u64 64),(R u65 Z117 65)⟩,⟨(R Z983 u84 84),(R Z4801 u8 8),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5398 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3874,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1177,(R (R Z4946 u20 20) u84 84),Z1177,Z1177⟩,⟨(R Z1868 u108 108),Z5593,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u103 Z2833 103),Z6478,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z505,Z4211,Z505,Z505⟩,⟨Z1354,Z5088,Z1354,Z1354⟩,⟨Z2171,Z5998,Z2171,Z2171⟩,⟨(R u124 Z3033 124),(R Z6763 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z618,Z4511,Z618,Z618⟩,⟨(R u93 Z1492 93),Z5230,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),Z6156,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3359,(R Z7342 u64 64),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,(R (R Z7401 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4531,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),Z5242,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6173 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z128 65),Z3641,(R Z7629 u64 64),(R u65 Z128 65)⟩,⟨Z1042,(R Z4812 u8 8),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5418,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3879,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1190,Z4954,Z1190,Z1190⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5607,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2871 120),(R Z6492 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z510,Z4234,Z510,Z510⟩,⟨Z1359,Z5095,Z1359,Z1359⟩,⟨(R Z2184 u108 108),Z6014,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3043,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3460,(R (R Z7430 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z746 u16 16),(R Z4736 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1529 93),Z5293,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2506 113),Z6204,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z182,Z3730,(R Z7762 u64 64),Z182⟩,⟨Z1102,(R Z4844 u8 8),Z1102,Z1102⟩,⟨(R Z1788 u39 39),Z5447,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6378,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z392,(R Z4022 u8 8),Z392,Z392⟩,⟨(R u120 Z1237 120),Z4985,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u103 Z2008 103),Z5688,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u120 Z2888 120),Z6546,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z541,(R (R Z4287 u20 20) u84 84),Z541,Z541⟩,⟨Z1396,Z5128,Z1396,Z1396⟩,⟨(R Z2237 u108 108),Z6048,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z6940 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,(R (R Z7458 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4757 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),Z6260,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3774,Z247,Z247⟩,⟨Z1134,Z4906,Z1134,Z1134⟩,⟨Z1824,Z5498,Z1824,Z1824⟩,⟨(R u62 Z2743 62),Z6414,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4075,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1293 93),Z5020,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,Z5778,Z2030,Z2030⟩,⟨Z2942,Z6582,Z2942,Z2942⟩⟩,⟨⟨Z560,Z4341,Z560,Z560⟩,⟨Z1425,Z5178,Z1425,Z1425⟩,⟨(R u109 Z2313 109),Z6084,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3259,(R Z7117 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3585,(R (R Z7486 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z932 u84 84),(R (R (R Z4785 u8 8) u20 20) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5358 u20 20) u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3847,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1154,Z4930,Z1154,Z1154⟩,⟨Z1847,Z5541,Z1847,Z1847⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6452,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z492,(R (R Z4189 u20 20) u84 84),Z492,Z492⟩,⟨Z1336,Z5072,Z1336,Z1336⟩,⟨(R u109 Z2128 109),Z5974,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3012,Z6624,Z3012,Z3012⟩⟩,⟨⟨(R Z586 u16 16),Z4430,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1475 29),Z5211,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2359 109),Z6130,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3324,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3413,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z12 1)⟩,⟨(R (R Z694 u16 16) u46 46),Z4564,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1501 29),Z5252,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6180,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z141,Z3647,Z7661,Z141⟩,⟨(R u29 Z1057 29),(R Z4819 u8 8),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1752,Z5424,Z1752,Z1752⟩,⟨(R u113 Z2613 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3883,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1197,Z4960,Z1197,Z1197⟩,⟨(R u38 Z1934 38),Z5632,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u120 Z2875 120),Z6500,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z515,(R (R Z4256 u20 20) u84 84),Z515,Z515⟩,⟨Z1364,Z5102,Z1364,Z1364⟩,⟨(R Z2188 u108 108),Z6022,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3080 124),(R Z6828 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R (R Z7436 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z767,(R Z4740 u8 8),Z767,Z767⟩,⟨(R Z1552 u126 126),Z5306,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2510 113),Z6218,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3739,(R Z7775 u64 64),(R Z190 u84 84)⟩,⟨Z1108,(R Z4853 u8 8),Z1108,Z1108⟩,⟨(R u103 Z1798 103),Z5454,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6386,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4050,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u120 Z1247 120),Z4992,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u103 Z2013 103),Z5701,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2892 120),Z6554,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z545,(R (R Z4295 u20 20) u84 84),Z545,Z545⟩,⟨Z1405,Z5137,Z1405,Z1405⟩,⟨Z2241,Z6056,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6982,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3542,(R (R Z7463 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z883,(R Z4767 u8 8),Z883,Z883⟩,⟨(R u93 Z1590 93),(R (R Z5335 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),Z6282,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u38 Z266 38),Z3797,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1140,Z4910,Z1140,Z1140⟩,⟨Z1828,Z5516,Z1828,Z1828⟩,⟨(R u62 (R u38 Z2754 38) 62),Z6426,(R u62 (R u38 Z2754 38) 62),(R u62 (R u38 Z2754 38) 62)⟩⟩,⟨⟨Z470,Z4098,Z470,Z470⟩,⟨Z1309,Z5042,Z1309,Z1309⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5938,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u62 Z2964 62),Z6590,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z564,Z4366,Z564,Z564⟩,⟨(R u124 Z1443 124),(R (R Z5194 u20 20) u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2317 109),Z6092,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7151 u64 64),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,Z7497,(R u1 Z100 1)⟩,⟨Z953,(R (R (R Z4789 u8 8) u20 20) u84 84),Z953,Z953⟩,⟨(R Z1653 u80 80),(R (R Z5368 u20 20) u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2575,(R (R Z6316 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1161,(R (R Z4937 u20 20) u84 84),Z1161,Z1161⟩,⟨Z1854,Z5566,Z1854,Z1854⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6460,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z498,Z4195,Z498,Z498⟩,⟨Z1345,(R (R Z5076 u20 20) u84 84),Z1345,Z1345⟩,⟨(R u44 Z2139 44),Z5984,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3023 u60 60),Z6674,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z605,Z4449,Z605,Z605⟩,⟨(R u93 Z1485 93),Z5217,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),Z6138,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3337,(R (R Z7296 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3424,(R (R Z7421 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z719 u80 80),Z4651,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1505 29),Z5261,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6188,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z165 u20 20),Z3675,Z7665,(R Z165 u20 20)⟩,⟨(R u93 Z1082 93),(R Z4827 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1759 u102 102),Z5432,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2617 113),Z6354,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z346 103),(R Z3975 u8 8),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1201,Z4968,Z1201,Z1201⟩,⟨(R u38 Z1943 38),Z5653,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u120 Z2880 120),Z6518,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z522,(R (R Z4266 u20 20) u84 84),Z522,Z522⟩,⟨Z1375,Z5108,Z1375,Z1375⟩,⟨(R u44 Z2197 44),Z6030,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3087 124),(R Z6877 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R (R Z7445 u16 16) u80 80),Z35⟩,⟨(R Z773 u80 80),(R Z4746 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5316 u20 20) u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2514 113),Z6238,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z194,Z3759,(R Z7847 u64 64),Z194⟩,⟨Z1119,(R Z4862 u8 8),Z1119,Z1119⟩,⟨(R u103 Z1810 103),Z5463,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2681,Z6394,Z2681,Z2681⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4060 u20 20) u84 84),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1260 29),Z5001,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2021 103),Z5732,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2908 49),Z6562,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z550,Z4314,Z550,Z550⟩,⟨Z1409,Z5143,Z1409,Z1409⟩,⟨(R u44 Z2249 44),Z6064,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7070 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3550,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨(R Z907 u20 20),(R Z4771 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1594 93),(R (R Z5345 u20 20) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z276,Z3820,Z276,Z276⟩,⟨Z1144,Z4916,Z1144,Z1144⟩,⟨(R u44 Z1832 44),Z5525,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2787,Z6434,Z2787,Z2787⟩⟩,⟨⟨Z478,Z4119,Z478,Z478⟩,⟨Z1317,Z5058,Z1317,Z1317⟩,⟨Z2083,Z5958,Z2083,Z2083⟩,⟨(R u124 Z2976 124),Z6606,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u44 Z569 44),Z4377,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1451,(R (R Z5198 u20 20) u84 84),Z1451,Z1451⟩,⟨(R u109 Z2321 109),Z6106,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7190 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R Z7530 u64 64),(R u1 Z104 1)⟩,⟨(R Z960 u20 20),(R (R (R Z4798 u8 8) u20 20) u84 84),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1657 u80 80),(R (R Z5377 u20 20) u84 84),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2579 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3866,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1169,(R (R Z4941 u20 20) u84 84),Z1169,Z1169⟩,⟨Z1863,Z5580,Z1863,Z1863⟩,⟨(R u103 Z2830 103),Z6472,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z502,Z4206,Z502,Z502⟩,⟨Z1350,(R (R Z5082 u20 20) u84 84),Z1350,Z1350⟩,⟨Z2156,Z5992,Z2156,Z2156⟩,⟨(R u124 Z3030 124),(R Z6708 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z615 u108 108),Z4475,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1489 93),Z5225,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),Z6150,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3353,(R (R Z7305 u16 16) u80 80),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R (R Z7425 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z724,Z4691,Z724,Z724⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5270,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2497 49),Z6196,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z174,Z3710,(R Z7687 u64 64),Z174⟩,⟨Z1096,(R Z4837 u8 8),Z1096,Z1096⟩,⟨(R Z1763 u102 102),Z5438,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6362,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z383,(R Z3991 u8 8),Z383,Z383⟩,⟨Z1230,Z4978,Z1230,Z1230⟩,⟨(R (R u38 Z1949 38) u46 46),Z5662,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u120 Z2884 120),Z6534,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z531,(R (R Z4274 u20 20) u84 84),Z531,Z531⟩,⟨Z1382,Z5117,Z1382,Z1382⟩,⟨Z2229,Z6040,Z2229,Z2229⟩,⟨(R u124 Z3096 124),(R (R Z6933 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,(R (R Z7451 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4753 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),(R (R Z5322 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2519 113),Z6248,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,(R Z4893 u8 8),Z1127,Z1127⟩,⟨(R u44 Z1820 44),Z5488,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2720 113),Z6404,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4066,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1281 93),Z5007,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2026 103),Z5742,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2928 113),Z6570,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z556,Z4319,Z556,Z556⟩,⟨Z1413,Z5156,Z1413,Z1413⟩,⟨(R u44 Z2260 44),Z6072,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R (R Z7481 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z928,(R Z4777 u8 8),Z928,Z928⟩,⟨Z1611,(R (R Z5352 u20 20) u84 84),Z1611,Z1611⟩,⟨(R u113 Z2552 113),(R (R Z6304 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z287,Z3825,Z287,Z287⟩,⟨Z1148,Z4923,Z1148,Z1148⟩,⟨(R u44 Z1836 44),Z5532,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u120 Z2815 120),Z6442,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z486,Z4134,Z486,Z486⟩,⟨Z1323,Z5063,Z1323,Z1323⟩,⟨(R u109 Z2115 109),Z5968,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2988 124),Z6614,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z579,Z4402,Z579,Z579⟩,⟨(R Z1460 u84 84),(R (R Z5207 u20 20) u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2325 109),Z6116,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,(R (R Z7194 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R Z7596 u64 64),(R u65 Z118 65)⟩,⟨(R Z984 u84 84),(R Z4802 u8 8),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5402 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z331,Z3875,Z331,Z331⟩,⟨Z1180,(R (R Z4947 u20 20) u84 84),Z1180,Z1180⟩,⟨(R Z1869 u108 108),Z5597,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2867 120),Z6480,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z506,Z4215,Z506,Z506⟩,⟨Z1355,Z5089,Z1355,Z1355⟩,⟨Z2179,Z6000,Z2179,Z2179⟩,⟨(R u124 Z3034 124),(R Z6778 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4515,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),Z5234,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6160,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3373,(R Z7376 u64 64),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3388,(R (R Z7403 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4550,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),Z5246,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2424 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3642,Z7644,(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),(R Z4814 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5419,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3880,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1193,Z4955,Z1193,Z1193⟩,⟨(R u38 Z1925 38),Z5610,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u120 Z2872 120),Z6494,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z511,Z4250,Z511,Z511⟩,⟨Z1360,Z5096,Z1360,Z1360⟩,⟨(R Z2185 u108 108),Z6016,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3044,(R Z6805 u64 64),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3462,(R (R Z7431 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z747 u16 16),(R Z4737 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),Z5297,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z6210,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z185,Z3733,(R Z7765 u64 64),Z185⟩,⟨Z1105,(R Z4848 u8 8),Z1105,Z1105⟩,⟨Z1789,Z5448,Z1789,Z1789⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6380,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z395,(R Z4023 u8 8),Z395,Z395⟩,⟨Z1241,Z4986,Z1241,Z1241⟩,⟨(R u103 Z2009 103),Z5692,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 Z2889 120),Z6548,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z542,(R (R Z4288 u20 20) u84 84),Z542,Z542⟩,⟨Z1400,Z5131,Z1400,Z1400⟩,⟨(R Z2238 u108 108),Z6050,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z6941 u16 16) u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,(R (R Z7459 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4758 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),(R (R Z5330 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),Z6262,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z255,Z3793,Z255,Z255⟩,⟨Z1135,Z4907,Z1135,Z1135⟩,⟨Z1825,Z5502,Z1825,Z1825⟩,⟨(R u38 Z2744 38),Z6416,(R u38 Z2744 38),(R u38 Z2744 38)⟩⟩,⟨⟨Z455,Z4079,Z455,Z455⟩,⟨(R u93 Z1299 93),Z5036,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u38 Z2041 38),Z5838,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2946,Z6584,Z2946,Z2946⟩⟩,⟨⟨Z561,Z4343,Z561,Z561⟩,⟨(R (R Z1437 u20 20) u60 60),Z5182,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2314 109),Z6086,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3260,Z7129,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨(R Z933 u84 84),(R (R (R Z4786 u8 8) u20 20) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5363 u20 20) u84 84),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3848,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1155,Z4931,Z1155,Z1155⟩,⟨Z1848,Z5544,Z1848,Z1848⟩,⟨(R u120 Z2820 120),Z6454,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z495,(R (R Z4190 u20 20) u84 84),Z495,Z495⟩,⟨Z1341,(R (R Z5073 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2133,Z5976,Z2133,Z2133⟩,⟨Z3017,Z6656,Z3017,Z3017⟩⟩,⟨⟨Z593,Z4431,Z593,Z593⟩,⟨(R u29 Z1477 29),Z5212,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),Z6132,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3325,Z7230,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3417,(R (R Z7411 u16 16) u80 80),(R u1 Z14 1)⟩,⟨(R (R Z695 u16 16) u46 46),Z4567,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1502 29),Z5253,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6182,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3649,Z7662,(R (R Z162 u8 8) u20 20)⟩,⟨(R u93 Z1070 93),(R Z4821 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1753,Z5425,Z1753,Z1753⟩,⟨(R u113 Z2614 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z343,Z3885,Z343,Z343⟩,⟨Z1198,Z4965,Z1198,Z1198⟩,⟨(R u38 Z1936 38),Z5633,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u120 Z2877 120),Z6502,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z517,(R (R Z4258 u20 20) u84 84),Z517,Z517⟩,⟨Z1368,Z5103,Z1368,Z1368⟩,⟨Z2189,Z6024,Z2189,Z2189⟩,⟨(R u124 Z3082 124),(R Z6847 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R (R Z7442 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z768,(R Z4741 u8 8),Z768,Z768⟩,⟨Z1553,(R (R Z5313 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u113 Z2511 113),Z6224,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3741,(R Z7790 u64 64),(R Z191 u84 84)⟩,⟨Z1111,(R Z4854 u8 8),Z1111,Z1111⟩,⟨Z1800,Z5457,Z1800,Z1800⟩,⟨(R u120 Z2666 120),Z6388,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z402,Z4054,Z402,Z402⟩,⟨(R Z1248 u84 84),Z4995,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u103 Z2015 103),Z5710,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u49 Z2895 49),Z6556,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z546,(R (R Z4310 u20 20) u84 84),Z546,Z546⟩,⟨Z1406,Z5138,Z1406,Z1406⟩,⟨(R u44 Z2243 44),Z6058,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6991 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,(R (R Z7464 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z904 u20 20),(R (R (R Z4768 u8 8) u20 20) u84 84),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1591 93),(R (R Z5339 u20 20) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),Z6284,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u38 Z267 38),Z3799,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1141,Z4911,Z1141,Z1141⟩,⟨(R u44 Z1829 44),Z5520,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u120 Z2764 120),Z6428,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z471,Z4099,Z471,Z471⟩,⟨Z1310,Z5046,Z1310,Z1310⟩,⟨(R u103 Z2065 103),Z5946,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u62 Z2965 62),Z6592,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z565,Z4367,Z565,Z565⟩,⟨Z1445,(R (R Z5195 u20 20) u84 84),Z1445,Z1445⟩,⟨(R u109 Z2318 109),Z6094,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3297 124),(R Z7169 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,(R Z7500 u64 64),(R u1 Z101 1)⟩,⟨Z954,(R (R (R Z4792 u8 8) u20 20) u84 84),Z954,Z954⟩,⟨Z1654,(R (R Z5372 u20 20) u84 84),Z1654,Z1654⟩,⟨(R u49 Z2576 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z314,Z3855,Z314,Z314⟩,⟨Z1164,(R (R Z4938 u20 20) u84 84),Z1164,Z1164⟩,⟨Z1856,Z5567,Z1856,Z1856⟩,⟨(R u103 Z2827 103),Z6462,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z499,Z4198,Z499,Z499⟩,⟨Z1347,(R (R Z5077 u20 20) u84 84),Z1347,Z1347⟩,⟨(R u44 Z2150 44),Z5986,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3026 124),Z6676,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4466,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1486 93),Z5221,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),Z6140,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3339,(R (R Z7297 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3430,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨(R Z720 u80 80),Z4652,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1506 29),Z5262,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),Z6190,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3677,(R Z7666 u64 64),(R (R Z166 u8 8) u20 20)⟩,⟨(R u93 Z1083 93),(R Z4828 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1760 u102 102),Z5433,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2626,Z6356,Z2626,Z2626⟩⟩,⟨⟨Z347,(R Z3983 u8 8),Z347,Z347⟩,⟨Z1203,Z4969,Z1203,Z1203⟩,⟨(R (R u38 Z1945 38) u46 46),Z5656,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u120 Z2881 120),Z6520,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z524,(R (R Z4268 u20 20) u84 84),Z524,Z524⟩,⟨Z1376,Z5109,Z1376,Z1376⟩,⟨(R u44 Z2198 44),Z6034,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3089 124),(R Z6880 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R (R Z7447 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z774 u80 80),(R Z4750 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z5317 u20 20) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),Z6240,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3762,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1120,(R Z4867 u8 8),Z1120,Z1120⟩,⟨Z1815,Z5466,Z1815,Z1815⟩,⟨(R u49 Z2682 49),Z6396,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z406,Z4062,Z406,Z406⟩,⟨(R u29 Z1261 29),Z5002,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2022 103),Z5733,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2916 u61 61),Z6564,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z551,Z4315,Z551,Z551⟩,⟨Z1410,Z5147,Z1410,Z1410⟩,⟨(R u44 Z2251 44),Z6066,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7074 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3555,(R (R Z7476 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z908,(R Z4772 u8 8),Z908,Z908⟩,⟨(R u93 Z1595 93),(R (R Z5346 u20 20) u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2549 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z281,Z3821,Z281,Z281⟩,⟨Z1145,Z4920,Z1145,Z1145⟩,⟨(R u44 Z1833 44),Z5526,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2802,Z6436,Z2802,Z2802⟩⟩,⟨⟨Z480,Z4122,Z480,Z480⟩,⟨Z1318,Z5059,Z1318,Z1318⟩,⟨(R u45 Z2084 45),Z5960,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2982,Z6608,Z2982,Z2982⟩⟩,⟨⟨Z573,Z4381,Z573,Z573⟩,⟨(R u124 Z1452 124),(R (R Z5201 u20 20) u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2322 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u120 Z3310 120),(R (R Z7191 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R Z7538 u64 64),(R u65 Z115 65)⟩,⟨Z979,(R Z4799 u8 8),Z979,Z979⟩,⟨(R Z1658 u80 80),(R (R Z5381 u20 20) u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2586 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z328,Z3868,Z328,Z328⟩,⟨Z1170,(R (R Z4942 u20 20) u84 84),Z1170,Z1170⟩,⟨(R Z1865 u108 108),Z5587,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2831,Z6474,Z2831,Z2831⟩⟩,⟨⟨Z503,Z4207,Z503,Z503⟩,⟨Z1352,(R (R Z5083 u20 20) u84 84),Z1352,Z1352⟩,⟨(R Z2161 u46 46),Z5994,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3031 124),(R (R Z6716 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4491,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1490 93),Z5228,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),Z6152,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3355,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,(R (R Z7426 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z741,(R Z4733 u8 8),Z741,Z741⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5271,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2498 49),Z6198,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z176,Z3725,(R Z7711 u64 64),Z176⟩,⟨Z1098,(R Z4838 u8 8),Z1098,Z1098⟩,⟨Z1765,Z5442,Z1765,Z1765⟩,⟨(R (R Z2651 u20 20) u56 56),Z6364,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z385,(R Z3994 u8 8),Z385,Z385⟩,⟨(R u120 Z1231 120),Z4980,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u103 Z2004 103),Z5666,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2885 120),Z6536,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z534,(R (R Z4275 u20 20) u84 84),Z534,Z534⟩,⟨Z1383,Z5121,Z1383,Z1383⟩,⟨Z2230,(R (R Z6042 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z6934 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4754 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),(R (R Z5326 u20 20) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),Z6254,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1128,(R Z4897 u8 8),Z1128,Z1128⟩,⟨Z1821,Z5489,Z1821,Z1821⟩,⟨Z2731,Z6408,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z4070,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1286 93),Z5011,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2027 103),Z5746,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2933 113),Z6572,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z557,Z4322,Z557,Z557⟩,⟨Z1414,Z5172,Z1414,Z1414⟩,⟨(R (R u44 Z2266 44) u60 60),Z6078,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7099,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3574,(R (R (R Z7482 u16 16) u64 64) u80 80),Z87⟩,⟨Z929,(R Z4778 u8 8),Z929,Z929⟩,⟨(R Z1627 u16 16),(R (R Z5353 u20 20) u84 84),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2553 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z290,Z3830,Z290,Z290⟩,⟨Z1149,Z4925,Z1149,Z1149⟩,⟨Z1837,Z5535,Z1837,Z1837⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6444,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z488,Z4138,Z488,Z488⟩,⟨Z1327,Z5066,Z1327,Z1327⟩,⟨(R u109 Z2116 109),(R (R Z5969 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2992,Z6616,Z2992,Z2992⟩⟩,⟨⟨(R u44 Z580 44),Z4418,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1468 29),Z5208,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),Z6118,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,(R (R Z7196 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R Z7604 u64 64),(R u65 Z125 65)⟩,⟨(R Z985 u84 84),(R Z4803 u8 8),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5403 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z332,Z3876,Z332,Z332⟩,⟨Z1181,(R (R Z4951 u20 20) u84 84),Z1181,Z1181⟩,⟨(R Z1870 u108 108),Z5598,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2868 120),Z6484,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z507,Z4227,Z507,Z507⟩,⟨Z1356,Z5090,Z1356,Z1356⟩,⟨Z2180,Z6006,Z2180,Z2180⟩,⟨(R u124 Z3035 124),(R (R Z6781 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4527,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),Z5236,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2420 109),Z6162,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3375,(R (R Z7398 u16 16) u80 80),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3390,(R (R Z7408 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z671,Z4551,Z671,Z671⟩,⟨(R u93 Z1499 93),Z5247,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,(R (R Z6176 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z130 65),Z3644,(R Z7651 u64 64),(R u65 Z130 65)⟩,⟨(R u29 Z1050 29),(R Z4815 u8 8),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1712,Z5420,Z1712,Z1712⟩,⟨(R u113 Z2605 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z340,Z3881,Z340,Z340⟩,⟨Z1195,Z4956,Z1195,Z1195⟩,⟨(R u38 Z1927 38),Z5611,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u120 Z2873 120),Z6496,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z512,Z4251,Z512,Z512⟩,⟨Z1362,Z5097,Z1362,Z1362⟩,⟨(R Z2186 u108 108),Z6018,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3051,(R Z6817 u64 64),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3463,(R (R Z7432 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z748 u16 16),(R Z4738 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1532 93),Z5298,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),Z6212,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3735,(R Z7767 u64 64),(R Z188 u84 84)⟩,⟨Z1106,(R Z4849 u8 8),Z1106,Z1106⟩,⟨(R u103 Z1796 103),Z5449,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u120 Z2660 120),Z6382,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z398,(R Z4027 u8 8),Z398,Z398⟩,⟨(R u120 Z1242 120),Z4990,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u103 Z2010 103),Z5693,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2890 120),Z6550,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z543,(R (R Z4290 u20 20) u84 84),Z543,Z543⟩,⟨Z1402,Z5132,Z1402,Z1402⟩,⟨(R Z2239 u108 108),Z6052,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z6944 u16 16) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4761 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),(R (R Z5333 u20 20) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2526 49),Z6276,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u38 Z256 38),Z3794,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1137,Z4908,Z1137,Z1137⟩,⟨(R u44 Z1826 44),Z5509,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u62 (R u38 Z2751 38) 62),Z6418,(R u62 (R u38 Z2751 38) 62),(R u62 (R u38 Z2751 38) 62)⟩⟩,⟨⟨Z459,Z4083,Z459,Z459⟩,⟨Z1304,Z5037,Z1304,Z1304⟩,⟨(R u120 (R u103 Z2062 103) 120),Z5842,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u62 Z2952 62),Z6586,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z562,Z4345,Z562,Z562⟩,⟨Z1440,Z5186,Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z6088,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3261,(R Z7136 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z934,(R (R (R Z4787 u8 8) u20 20) u84 84),Z934,Z934⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5366 u20 20) u84 84),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3850,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1158,Z4932,Z1158,Z1158⟩,⟨Z1850,Z5545,Z1850,Z1850⟩,⟨(R u120 (R u103 Z2821 103) 120),Z6456,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z496,(R (R Z4191 u20 20) u84 84),Z496,Z496⟩,⟨Z1343,(R (R Z5074 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2136,Z5978,Z2136,Z2136⟩,⟨Z3018,Z6658,Z3018,Z3018⟩⟩,⟨⟨Z594,Z4445,Z594,Z594⟩,⟨(R (R u29 Z1483 29) u61 61),Z5215,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6134,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3326,(R Z7256 u64 64),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3418,(R (R Z7415 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z714,Z4568,Z714,Z714⟩,⟨(R u29 Z1503 29),Z5257,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6184,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z163 u8 8),Z3651,Z7663,(R Z163 u8 8)⟩,⟨(R u93 Z1076 93),(R Z4825 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1754,Z5426,Z1754,Z1754⟩,⟨(R u113 Z2615 113),Z6350,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3886,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1199,Z4966,Z1199,Z1199⟩,⟨(R u38 Z1937 38),Z5638,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 Z2878 120),Z6504,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z518,(R (R Z4259 u20 20) u84 84),Z518,Z518⟩,⟨Z1369,Z5104,Z1369,Z1369⟩,⟨(R u44 Z2192 44),(R Z6026 u64 64),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u124 Z3083 124),(R Z6855 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨(R Z771 u80 80),(R Z4744 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5314 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),Z6228,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3756,(R Z7793 u64 64),(R Z192 u84 84)⟩,⟨Z1114,(R Z4858 u8 8),Z1114,Z1114⟩,⟨(R u103 Z1808 103),Z5458,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 Z2668 124),Z6390,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z403 u80 80),Z4055,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1254,Z4996,Z1254,Z1254⟩,⟨(R u103 Z2016 103),Z5711,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u49 Z2901 49),Z6558,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z547,(R (R Z4311 u20 20) u84 84),Z547,Z547⟩,⟨Z1407,Z5141,Z1407,Z1407⟩,⟨(R u44 Z2246 44),Z6060,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7008 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,(R (R Z7465 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z905 u20 20),(R Z4769 u8 8),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1592 93),(R (R Z5340 u20 20) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),Z6288,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3800,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1142,Z4914,Z1142,Z1142⟩,⟨Z1830,Z5521,Z1830,Z1830⟩,⟨(R u120 Z2773 120),Z6430,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z472,Z4117,Z472,Z472⟩,⟨Z1311,Z5050,Z1311,Z1311⟩,⟨(R u120 (R u103 Z2066 103) 120),Z5954,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R Z2970 u60 60),Z6596,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z567,Z4370,Z567,Z567⟩,⟨(R u124 Z1446 124),(R (R Z5196 u20 20) u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2319 109),Z6096,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u120 Z3299 120),(R (R Z7173 u16 16) u80 80),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,(R Z7511 u64 64),(R u1 Z102 1)⟩,⟨(R Z957 u20 20),(R (R (R Z4793 u8 8) u20 20) u84 84),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1655 u80 80),(R (R Z5375 u20 20) u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2577 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z317,Z3857,Z317,Z317⟩,⟨Z1165,(R (R Z4939 u20 20) u84 84),Z1165,Z1165⟩,⟨Z1857,Z5571,Z1857,Z1857⟩,⟨Z2828,Z6464,Z2828,Z2828⟩⟩,⟨⟨Z500,Z4202,Z500,Z500⟩,⟨Z1348,(R (R Z5078 u20 20) u84 84),Z1348,Z1348⟩,⟨(R u44 Z2151 44),Z5988,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3028 124),Z6680,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4467,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1487 93),Z5223,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),Z6146,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3351,(R (R Z7298 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3433,(R (R Z7423 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z721 u80 80),Z4671,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5263,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2492 49),Z6192,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3704,(R Z7684 u64 64),(R (R Z167 u8 8) u20 20)⟩,⟨Z1091,(R Z4831 u8 8),Z1091,Z1091⟩,⟨(R Z1761 u102 102),Z5436,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2628,Z6358,Z2628,Z2628⟩⟩,⟨⟨Z380,(R (R (R Z3986 u8 8) u20 20) u84 84),Z380,Z380⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z4972,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R (R u38 Z1946 38) u46 46),Z5657,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u120 Z2882 120),Z6524,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z525,(R (R Z4270 u20 20) u84 84),Z525,Z525⟩,⟨Z1380,Z5110,Z1380,Z1380⟩,⟨(R u44 Z2199 44),Z6036,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3091 124),(R Z6882 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R (R Z7448 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z776,(R Z4751 u8 8),Z776,Z776⟩,⟨(R u29 Z1564 29),(R (R Z5320 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),Z6242,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1122,(R Z4884 u8 8),Z1122,Z1122⟩,⟨Z1818,Z5467,Z1818,Z1818⟩,⟨(R u113 Z2708 113),(R Z6398 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4063,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1266 29),Z5005,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2024 103),Z5737,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2921 113),(R Z6566 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,Z4316,Z554,Z554⟩,⟨Z1411,Z5150,Z1411,Z1411⟩,⟨(R u44 Z2253 44),Z6068,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3211,(R (R Z7078 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3561,(R (R Z7477 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z926,(R Z4773 u8 8),Z926,Z926⟩,⟨Z1604,(R (R Z5347 u20 20) u84 84),Z1604,Z1604⟩,⟨(R u113 Z2550 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z284,Z3823,Z284,Z284⟩,⟨Z1146,(R (R Z4921 u20 20) u84 84),Z1146,Z1146⟩,⟨Z1834,Z5527,Z1834,Z1834⟩,⟨Z2805,Z6438,Z2805,Z2805⟩⟩,⟨⟨Z481,(R (R Z4126 u20 20) u84 84),Z481,Z481⟩,⟨Z1321,Z5060,Z1321,Z1321⟩,⟨Z2107,Z5962,Z2107,Z2107⟩,⟨(R u124 Z2986 124),Z6610,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u44 Z574 44),Z4382,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u124 Z1455 124),(R (R Z5202 u20 20) u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2323 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3317,(R (R Z7192 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,Z7570,(R u65 Z116 65)⟩,⟨Z980,(R Z4800 u8 8),Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5397 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z329,Z3873,Z329,Z329⟩,⟨Z1172,(R (R Z4945 u20 20) u84 84),Z1172,Z1172⟩,⟨(R Z1866 u108 108),Z5588,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u103 Z2832 103),Z6476,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z504,Z4210,Z504,Z504⟩,⟨Z1353,(R (R Z5087 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2170,Z5996,Z2170,Z2170⟩,⟨(R u124 Z3032 124),(R Z6747 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4510,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1491 93),Z5229,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6154,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3357,(R Z7331 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R (R Z7428 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z742,(R Z4734 u8 8),Z742,Z742⟩,⟨(R u93 Z1527 93),Z5276,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2502 49),Z6200,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z178,Z3726,(R Z7740 u64 64),Z178⟩,⟨Z1099,(R Z4839 u8 8),Z1099,Z1099⟩,⟨(R Z1786 u39 39),Z5443,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6366,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z386,(R Z3998 u8 8),Z386,Z386⟩,⟨Z1235,Z4981,Z1235,Z1235⟩,⟨(R u103 Z2006 103),Z5671,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u120 Z2886 120),Z6538,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z536,(R (R Z4276 u20 20) u84 84),Z536,Z536⟩,⟨Z1394,Z5122,Z1394,Z1394⟩,⟨Z2235,(R (R Z6044 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u124 Z3100 124),(R (R Z6936 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,(R (R Z7453 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4755 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),(R (R Z5327 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,Z6256,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3771,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1131,Z4904,Z1131,Z1131⟩,⟨Z1822,Z5493,Z1822,Z1822⟩,⟨Z2734,Z6410,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z4073,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1287 93),Z5014,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2028 103),Z5768,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u113 Z2934 113),Z6578,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z558,Z4327,Z558,Z558⟩,⟨Z1416,Z5173,Z1416,Z1416⟩,⟨(R u45 Z2305 45),Z6080,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3237 u61 61),(R Z7106 u64 64),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R (R Z7484 u16 16) u80 80),Z88⟩,⟨(R Z930 u84 84),(R Z4783 u8 8),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1628 u64 64),(R (R Z5356 u20 20) u84 84),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z294,Z3841,Z294,Z294⟩,⟨Z1151,Z4926,Z1151,Z1151⟩,⟨(R u44 Z1838 44),Z5536,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 Z2817 120),(R Z6445 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z489,Z4142,Z489,Z489⟩,⟨Z1330,Z5067,Z1330,Z1330⟩,⟨(R u109 Z2121 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2997 u126 126),Z6618,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u44 Z581 44),Z4422,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1473 29),Z5209,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),Z6120,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3321,(R (R Z7199 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,Z7608,(R u65 Z126 65)⟩,⟨(R Z986 u84 84),(R Z4806 u8 8),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5407 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z6337 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3877,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1182,Z4952,Z1182,Z1182⟩,⟨Z1871,Z5602,Z1871,Z1871⟩,⟨(R u120 Z2869 120),Z6488,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z508,Z4230,Z508,Z508⟩,⟨Z1357,Z5091,Z1357,Z1357⟩,⟨Z2182,Z6008,Z2182,Z2182⟩,⟨Z3038,(R (R Z6785 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4529,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),Z5237,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),Z6170,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3382,(R (R Z7399 u16 16) u80 80),Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39310 ok39310)
