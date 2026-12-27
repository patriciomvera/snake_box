import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s36069 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408241) (lf 1098968476816818212) (lf 57349)) (node (lf 130854635823274) (lf 9150368773764572102686) (lf 130854635823274) (lf 130854635823274)) (node (lf 120960776290452) (lf 109963377180726) (lf 120960776290452) (lf 120960776290452)) (node (lf 139104664576181) (lf 138004547862596) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9597722763) (lf 109964249595944) (lf 936857586492899398) (lf 9597722763)) (node (lf 1107986675685277846) (lf 864786790262095912) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1663131) (lf 8265105227498765598796) (lf 1663131) (lf 1663131)) (node (lf 141303956300009) (lf 140754334629998) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5838659603) (lf 963869282075697204) (lf 8781695132953935151192) (lf 5838659603)) (node (lf 12953575607) (lf 9297969755648862617644) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 85221546704908) (lf 1892515) (lf 1892515)) (node (lf 141304224751809) (lf 828744804203675660) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 88255274414894044026257412) (lf 14362001443) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333745161) (lf 7527172397661583638574) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772246187) (lf 140747891458070) (lf 15772246187) (lf 15772246187)) (node (lf 3277107) (lf 1153003977911222292) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1335435) (lf 3375485) (lf 7969885242734605287460) (lf 1335435)) (node (lf 1466419) (lf 7896026205547059920926) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 8265105215404137693238) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440377399) (lf 1071965573368102982) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 13758472325) (lf 819749701120606252) (lf 140753059119208) (lf 13758472325)) (node (lf 1007679) (lf 1008906378532012072) (lf 1007679) (lf 1007679)) (node (lf 6510338135) (lf 139653010145376) (lf 6510338135) (lf 6510338135)) (node (lf 9445854497302812360920) (lf 828752500516749320) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 963857191810515078) (lf 1135007169977540662) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17248559293) (lf 109962706092076) (lf 17248559293) (lf 17248559293)) (node (lf 6778560549) (lf 1130537656284774412) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 1153030365653811212) (lf 3326211) (lf 3326211))) (node (node (lf 57727112241189) (lf 1117010368419266646) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769480) (lf 8265105211006091182126) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104127590573) (lf 140748495478820) (lf 139104127590573) (lf 139104127590573)) (node (lf 3506497) (lf 8560226080294565445652) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 878296495940796446) (lf 1153051257985663012) (lf 10000343173)) (node (lf 101716973740181) (lf 8265060166213724373022) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288969) (lf 8265060184905422045248) (lf 6510288969) (lf 6510288969)) (node (lf 140204444672243) (lf 1098992668690514000) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 783713206178758790) (lf 1144008871808360492) (lf 1098992666072973380) (lf 783713206178758790)) (node (lf 2056363) (lf 13690830888) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348688) (lf 698140414741495816) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050138345532) (lf 972878683709308936) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 156136825323532) (lf 1135012670153392192) (lf 156136825323532) (lf 156136825323532)) (node (lf 12027664485213765386246) (lf 8265105209906579554348) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798631) (lf 1071941932995690510) (lf 7986798631) (lf 7986798631)) (node (lf 3162383) (lf 828752500919402510) (lf 3162383) (lf 3162383))) (node (node (lf 15772016811) (lf 1144052856904466556) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871693) (lf 9297978767246163886132) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877742) (lf 17181138982) (lf 131407344877742) (lf 131407344877742)) (node (lf 3457357) (lf 1107967979624382486) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4765048839) (lf 1008895937332641822) (lf 1044949469739221030) (lf 4765048839)) (node (lf 9002857885867424645268) (lf 9298275992726942973982) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778315) (lf 123158724870216) (lf 778315) (lf 778315)) (node (lf 9372063017957968232630) (lf 1130534363923857512) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12013707411) (lf 1116988376039227438) (lf 1153049061244076102) (lf 12013707411)) (node (lf 16980123837) (lf 1135030259721961512) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 1130531058946473992) (lf 942181) (lf 942181)) (node (lf 141304358953199) (lf 7969930263337716285448) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1843359) (lf 1135017070347386952) (lf 1843359) (lf 1843359)) (node (lf 40136939708425) (lf 9371756733043346669614) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751456828358694338600) (lf 738675561106538518) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522847) (lf 140747018371086) (lf 3522847) (lf 3522847))) (node (node (lf 1062952877763674252) (lf 7379472335485979164702) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206733) (lf 136351522422836) (lf 15101206733) (lf 15101206733)) (node (lf 16577880275) (lf 134152767889524) (lf 16577880275) (lf 16577880275)) (node (lf 3440993) (lf 7969930271034297679894) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548875) (lf 3195253) (lf 936849888569327652) (lf 548875)) (node (lf 1071961176664260750) (lf 7084360459103108497438) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134155184308372) (lf 9371846809433940754486) (lf 134155184308372) (lf 134155184308372)) (node (lf 139104933028021) (lf 135250333057092) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13624500363) (lf 1335336) (lf 140750777417798) (lf 13624500363)) (node (lf 136901614297269) (lf 1008901980485435432) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389402717) (lf 9150593979034708475980) (lf 8389402717) (lf 8389402717)) (node (lf 136905775456441) (lf 8559919828922833928200) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838921751) (lf 1135006070465912884) (lf 8781713156148537688168) (lf 5838921751)) (node (lf 12819292335) (lf 100067101294636) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 85221546950668) (lf 1990851) (lf 1990851)) (node (lf 1157564759124410560) (lf 738667309266403340) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 810742502000967812) (lf 15033172035) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912455614601) (lf 9371846805035894243374) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792478797) (lf 137999715450916) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359031) (lf 101165002178580) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7969930278730879074340) (lf 7158066364012550996100)) (node (lf 12148170899) (lf 9371765731446508404766) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 9298167919530025418806) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440279127) (lf 1107994370387132486) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 1171471) (lf 918841537910636588) (lf 140753327554668) (lf 1171471)) (node (lf 1548467) (lf 918839882200645672) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 9150593984532266614870) (lf 6376054815) (lf 6376054815)) (node (lf 9445854497302006923448) (lf 9002749773083725561864) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1543675913) (lf 918839888039215168) (lf 1543675913) (lf 1543675913)) (node (lf 581699) (lf 9371846803936382615596) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 85221680922638) (lf 16443613413) (lf 16443613413)) (node (lf 3482023) (lf 8560262104693537964044) (lf 3482023) (lf 3482023))) (node (node (lf 2751766537) (lf 1144031964036055126) (lf 2751766537) (lf 2751766537)) (node (lf 15772246155) (lf 9150593962542034059310) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413930598572) (lf 10402431014) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3195205) (lf 9076861015148939018260) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 810737553727979550) (lf 127555697704998) (lf 11074183301)) (node (lf 134702859493557) (lf 117658348077086) (lf 134702859493557) (lf 134702859493557)) (node (lf 14564384969) (lf 117660629778496) (lf 14564384969) (lf 14564384969)) (node (lf 140204444672183) (lf 1044953871208480856) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1171593) (lf 819750800632234030) (lf 1098997064119550020) (lf 1171593)) (node (lf 4362575925) (lf 1135019264605519912) (lf 4362575925) (lf 4362575925)) (node (lf 15101321425) (lf 137997836402696) (lf 15101321425) (lf 15101321425)) (node (lf 141304224653501) (lf 891787497708224520) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1288063580368977934) (lf 1144019866924638272) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 127008023060679) (lf 9150593961442522431532) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 101165472841748) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 8707601871202370748430) (lf 3424537) (lf 3424537))) (node (node (lf 24741897609229) (lf 819741997224230942) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027697804) (lf 105565196386356) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449976913) (lf 108864000450630) (lf 7449976913) (lf 7449976913)) (node (lf 3244369) (lf 972878684648833046) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10134610055) (lf 1134996726899245086) (lf 1099005860212703270) (lf 10134610055)) (node (lf 65424633159703) (lf 810742494416699432) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 9150548940839411433544) (lf 1810643) (lf 1810643)) (node (lf 2039929) (lf 140753058881640) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 1144021519413788718) (lf 8560262142076933308496) (lf 7748434236364146507923)) (node (lf 1135012671898681516) (lf 7084333445201925619756) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 843843) (lf 1130534357481406472) (lf 843843) (lf 843843)) (node (lf 9445881521099734106334) (lf 8560262102494514708488) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1335331) (lf 13691543628) (lf 1335331) (lf 1335331)) (node (lf 57730333745223) (lf 100067235512366) (lf 57730333745223) (lf 57730333745223)) (node (lf 136355080093924) (lf 85222218039318) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309861) (lf 8560226076996030562318) (lf 3309861) (lf 3309861))) (node (node (lf 3154468903) (lf 8264916051025648255006) (lf 3154468903) (lf 3154468903)) (node (lf 7718232147) (lf 9150548929844295155764) (lf 7718232147) (lf 7718232147)) (node (lf 68727329415221) (lf 17181376667) (lf 68727329415221) (lf 68727329415221)) (node (lf 3539297) (lf 1153040261929697302) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3162487) (lf 140749837729828) (lf 1204357)) (node (lf 4362461225) (lf 7896017198347805163550) (lf 4362461225) (lf 4362461225)) (node (lf 65426915254295) (lf 9150503894947532996662) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549861) (lf 936857584546742342) (lf 16980549861) (lf 16980549861))) (node (node (lf 3020005381) (lf 123156241842216) (lf 1071971072872398928) (lf 3020005381)) (node (lf 1116998273120780468) (lf 819754091852234792) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1024093) (lf 9372062994310682837068) (lf 1024093) (lf 1024093)) (node (lf 141303956283577) (lf 9076437670186895654920) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 100615985488019) (lf 878307492667850806) (lf 9076870070726705397868) (lf 100615985488019)) (node (lf 17114325167) (lf 9371765739143089799212) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 972862741059141644) (lf 7852597349) (lf 7852597349)) (node (lf 1157563659344150720) (lf 1153011673955860492) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 8412526040113556504708) (lf 16644595832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107668971721) (lf 9150503890549486485550) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315497005) (lf 891802896575283236) (lf 7315497005) (lf 7315497005)) (node (lf 3391803) (lf 972878684514615316) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 9002947946860493013028) (lf 2483101701)) (node (lf 8929043885775664726162) (lf 9298023791147809767454) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061472918) (lf 9372080996614564446262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 65428660084791) (lf 972891879123910736) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1215997189164187654) (lf 13087637548) (lf 140753864425588) (lf 1215997189164187654)) (node (lf 1564851) (lf 1144019866924613672) (lf 1564851) (lf 1564851)) (node (lf 17114587351) (lf 9372062999808240975958) (lf 17114587351) (lf 17114587351)) (node (lf 1040507) (lf 936823494652772360) (lf 1040507) (lf 1040507))) (node (node (lf 153933104447496) (lf 12885450816) (lf 153933104447496) (lf 153933104447496)) (node (lf 1663171) (lf 9150503889449974857772) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 85221681168398) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 1153051256375050252) (lf 3211529) (lf 3211529))) (node (node (lf 10920940888539839889416) (lf 1144037461594194016) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 59928820162629) (lf 9372062977818008420398) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413527748780) (lf 138002668584998) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3162439) (lf 7674584207470803320854) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543577607) (lf 864780749256523806) (lf 17181376550) (lf 1543577607)) (node (lf 103915996881045) (lf 139648580960286) (lf 103915996881045) (lf 103915996881045)) (node (lf 136903762043081) (lf 139650862661696) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204310421687) (lf 1130534362850115672) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14026907785) (lf 900815593925050414) (lf 1108015258624950340) (lf 14026907785)) (node (lf 4094074925) (lf 16643981352) (lf 4094074925) (lf 4094074925)) (node (lf 15101305041) (lf 137997836648456) (lf 15101305041) (lf 15101305041)) (node (lf 9445872513899808129212) (lf 1098953083654275080) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10551960982613777367054) (lf 13422362659) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 963880284776317062) (lf 9372062976718496792620) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781959) (lf 891797948303196180) (lf 16577781959) (lf 16577781959)) (node (lf 3440925) (lf 1044913185855160334) (lf 3440925) (lf 3440925))) (node (node (lf 59926403915789) (lf 10603528222) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 7896107282434980642868) (lf 1712209) (lf 1712209)) (node (lf 909393) (lf 118759605100632) (lf 909393) (lf 909393)) (node (lf 3490135) (lf 140749837615126) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 1144001175226966046) (lf 140753461166118) (lf 1122313)) (node (lf 11437512780695877238806) (lf 918828887084204072) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827027) (lf 9298276015816687157320) (lf 1827027) (lf 1827027)) (node (lf 66528306077785) (lf 1099008061853302892) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 434197) (lf 900827139937992756) (lf 8707908152260916215888) (lf 434197)) (node (lf 4362592287) (lf 9371729710346070769708) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 1130538755527983112) (lf 1892581) (lf 1892581)) (node (lf 9408965512754617893054) (lf 8707908112678497615880) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 417827) (lf 963882483530252364) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 9297978763947629002798) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080077512) (lf 1130517865746268182) (lf 136355080077512) (lf 136355080077512)) (node (lf 3227943) (lf 8560262105793049591822) (lf 3227943) (lf 3227943))) (node (node (lf 7449468967) (lf 6641611579735509680158) (lf 7449468967) (lf 7449468967)) (node (lf 16309215443) (lf 9298167918430513791028) (lf 16309215443) (lf 16309215443)) (node (lf 13724936103172250681396) (lf 114359611818052) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3309923) (lf 1153052356557783062) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1044925280483311652) (lf 1204359)) (node (lf 368681) (lf 9371756724247253647390) (lf 368681) (lf 368681)) (node (lf 103367511432038939215052822) (lf 123157516910646) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9298276040563618513076) (lf 1044943975603830854) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11610988683) (lf 139648916504616) (lf 1108004267937939544) (lf 11610988683)) (node (lf 516157) (lf 1135006070465789992) (lf 516157) (lf 516157)) (node (lf 1810637) (lf 138552827412566) (lf 1810637) (lf 1810637)) (node (lf 141303956185305) (lf 1153002877594271752) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 118208171532423) (lf 963870386754863158) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575609) (lf 9150449846254446313516) (lf 12953575609) (lf 12953575609)) (node (lf 7315693637) (lf 1130533258238197772) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 972854491232108556) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120682653817520134) (lf 17046683715) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044953874766045382) (lf 123156980039726) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 139104127639757) (lf 1130531060825522212) (lf 139104127639757) (lf 139104127639757)) (node (lf 3375425) (lf 936830091722784788) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 136350381572163) (lf 1153040262869221412) (lf 4630618117)) (node (lf 11363464594523139899412) (lf 9298059819944828796958) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6510288983) (lf 9298059838636526469184) (lf 6510288983) (lf 6510288983)) (node (lf 113039213253971786519593046) (lf 1062963871671484496) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 11745222795) (lf 1116987276527599660) (lf 1071965570347876420) (lf 11745222795)) (node (lf 1466539) (lf 1008916274136809512) (lf 1466539) (lf 1466539)) (node (lf 53332690018385) (lf 698134917183275016) (lf 53332690018385) (lf 53332690018385)) (node (lf 2056427) (lf 140746615472136) (lf 2056427) (lf 2056427))) (node (node (lf 1302683) (lf 963877535526600768) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 123156845821996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 1130517865209397262) (lf 7986864231) (lf 7986864231)) (node (lf 3326217) (lf 828744804337893390) (lf 3326217) (lf 3326217))) (node (node (lf 11745468587) (lf 1144050655733727352) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 100067638165556) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773485231) (lf 129752774836262) (lf 140203773485231) (lf 140203773485231)) (node (lf 3342663) (lf 1153011674626949142) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617368583) (lf 10940039198) (lf 127550328700966) (lf 2617368583)) (node (lf 9002857885867424759972) (lf 9371909846634584522782) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136904298930377) (lf 9298167925027583557696) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204310192311) (lf 140754334449752) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1204243) (lf 918841538044854318) (lf 1153035867104346182) (lf 1204243)) (node (lf 8389107757) (lf 1117010363385823272) (lf 8389107757) (lf 8389107757)) (node (lf 17248821465) (lf 1130517864806744072) (lf 17248821465) (lf 17248821465)) (node (lf 14093884496544902529086) (lf 7969885227341442498568) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12819095695) (lf 1117002669690388552) (lf 12819095695) (lf 12819095695)) (node (lf 1646665) (lf 98967723868206) (lf 1646665) (lf 1646665)) (node (lf 8121032777) (lf 1044920335634071572) (lf 8121032777) (lf 8121032777)) (node (lf 3359007) (lf 891790796243107854) (lf 3359007) (lf 3359007))) (node (node (lf 130303739076749) (lf 1144001175226744862) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223433) (lf 9298077846437966217268) (lf 6510223433) (lf 6510223433)) (node (lf 860241) (lf 129754721378412) (lf 860241) (lf 860241)) (node (lf 3539291) (lf 140747555242006) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13490004101) (lf 107214061027368) (lf 118759604551748) (lf 13490004101)) (node (lf 135802102669463) (lf 1135001672419213352) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 123158993305676) (lf 1728715) (lf 1728715)) (node (lf 1693419988130267224) (lf 1099009161364930670) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 98966046916740) (lf 12080930868) (lf 8781713142954398154832) (lf 98966046916740)) (node (lf 8523341879) (lf 98967589650476) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 1130481581190922252) (lf 1876131) (lf 1876131)) (node (lf 141304358969569) (lf 1153051256106614792) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1351717) (lf 1135019267223158860) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 7896071250339426730030) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 1071941933532561430) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 9076861011850404134926) (lf 3162411) (lf 3162411))) (node (node (lf 61026049810447) (lf 7527055295275178770462) (lf 61026049810447) (lf 61026049810447)) (node (lf 16443482329) (lf 7527136373262611120182) (lf 16443482329) (lf 16443482329)) (node (lf 139104933028083) (lf 138003205521476) (lf 139104933028083) (lf 139104933028083)) (node (lf 3211625) (lf 891802890870767652) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 90117) (lf 3457393) (lf 140748494520356) (lf 90117)) (node (lf 130853629149326) (lf 9297942726354516951070) (lf 130853629149326) (lf 130853629149326)) (node (lf 1098999269854691476) (lf 7896107283534492270646) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16443662517) (lf 130852286480452) (lf 16443662517) (lf 16443662517))) (node (node (lf 13624254603) (lf 112155286634531) (lf 972886383511928902) (lf 13624254603)) (node (lf 1107989974287310998) (lf 900815587817930792) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9224371956932425629850) (lf 9150548943038434689100) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956299993) (lf 140754334679156) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 2080563207) (lf 1008905283517022260) (lf 1153049062452035672) (lf 2080563207)) (node (lf 12953575599) (lf 9371756731943835041836) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 137998104838156) (lf 1990891) (lf 1990891)) (node (lf 141304224555201) (lf 1153003977374351372) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 99517413499013) (lf 14362632278) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754527527676485877828) (lf 109962840309806) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9224444023324234301610) (lf 140747555692566) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375413) (lf 738671705299648532) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3391869) (lf 8560181053094384680996) (lf 1597579)) (node (lf 3691421747) (lf 8264961087021922041886) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 9298122883533751631926) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827109511271) (lf 1130534361642156102) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 13758734477) (lf 819749694678155308) (lf 1071986466035187820) (lf 13758734477)) (node (lf 417835) (lf 1135007169977434152) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 138555109113976) (lf 8523620447) (lf 8523620447)) (node (lf 9445854497302812360888) (lf 738665110243147784) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 963870386419851410) (lf 1144014371850010678) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17248559289) (lf 7896107278036934131756) (lf 17248559289) (lf 17248559289)) (node (lf 15906709733) (lf 140754333827084) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 7969930265536739541004) (lf 3350935) (lf 3350935))) (node (node (lf 2751782921) (lf 1135024764781297750) (lf 2751782921) (lf 2751782921)) (node (lf 1044953874766045320) (lf 9150548926545760272430) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 130307497500845) (lf 140754334023716) (lf 130307497500845) (lf 130307497500845)) (node (lf 3522881) (lf 1153035863748902932) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074084997) (lf 783715955963707422) (lf 9076897052742051069988) (lf 11074084997)) (node (lf 99517816152213) (lf 9150503881753393463326) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120967257) (lf 9150503900445091135552) (lf 8120967257) (lf 8120967257)) (node (lf 136905775538359) (lf 1107999867945271376) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 9597722761) (lf 810743601377476654) (lf 140751447654468) (lf 9597722761)) (node (lf 2056347) (lf 963882476215304232) (lf 2056347) (lf 2056347)) (node (lf 1585320401457315920) (lf 1130485978969063432) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 114852565098911132447113276) (lf 1044936277747367944) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 156136825651220) (lf 1135012667535679552) (lf 156136825651220) (lf 156136825651220)) (node (lf 12027736542807803314182) (lf 9150548925446248644652) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 1130534357884059662) (lf 6912794663) (lf 6912794663)) (node (lf 3211535) (lf 7305649321597894688782) (lf 3211535) (lf 3211535))) (node (node (lf 8633859947400709554314) (lf 774706000279437342) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323533) (lf 9371765743541136310324) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017663150) (lf 17181925414) (lf 139654017663150) (lf 139654017663150)) (node (lf 3490125) (lf 140747554996246) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9597689991) (lf 1116982328389730334) (lf 1071971067906097190) (lf 9597689991)) (node (lf 1499191) (lf 9372062969021915398174) (lf 1499191) (lf 1499191)) (node (lf 1007711) (lf 136352864600136) (lf 1007711) (lf 1007711)) (node (lf 9150697582724241866934) (lf 1130537662458789992) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161191059) (lf 1135002774548742190) (lf 9076861042636729712710) (lf 14161191059)) (node (lf 12685058221) (lf 1144037459110920232) (lf 12685058221) (lf 12685058221)) (node (lf 827459) (lf 1062934733338279944) (lf 827459) (lf 827459)) (node (lf 141304358953183) (lf 8560226073697495678984) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 15101075615) (lf 1144024267454660680) (lf 15101075615) (lf 15101075615)) (node (lf 48933703852103) (lf 7084369475098456277038) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835915977) (lf 85222217793558) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178789) (lf 7674737325460087685134) (lf 3178789) (lf 3178789))) (node (node (lf 8707709974640019669132) (lf 7527046288075924013086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206729) (lf 138550545711156) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056519836713138) (lf 138005085356148) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3473761) (lf 8560226081394077073430) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228021) (lf 1044936279626416164) (lf 77978150488493595035746308)) (node (lf 3154485289) (lf 7379508364282998194206) (lf 3154485289) (lf 3154485289)) (node (lf 1761367) (lf 112162400469046) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 17181139012) (lf 16712114405) (lf 16712114405))) (node (node (lf 7453250302387237781643) (lf 117658683621416) (lf 972891881070067792) (lf 7453250302387237781643)) (node (lf 136902151184567) (lf 1116988373152940072) (lf 136902151184567) (lf 136902151184567)) (node (lf 794717) (lf 9298167931624653324364) (lf 794717) (lf 794717)) (node (lf 136905775325369) (lf 639585916427550728) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 30238650327059) (lf 1144013272338382900) (lf 9076861061328427384936) (lf 30238650327059)) (node (lf 12819292319) (lf 7896026213243641315372) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 891797947766325260) (lf 1990819) (lf 1990819)) (node (lf 9482770506747171569856) (lf 7305649320498383061004) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1026919682631049378) (lf 15033983072) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128107668906183) (lf 112161863598126) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792478765) (lf 101166076878884) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408183) (lf 101165002424340) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3539325) (lf 8560226089090658467876) (lf 1089541)) (node (lf 16308936883) (lf 7527136360068471586846) (lf 16308936883) (lf 16308936883)) (node (lf 8191327264458147414166) (lf 9371954895824997842998) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440148023) (lf 1130538759688732742) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 25840603750411) (lf 11543085091) (lf 1099009163311087726) (lf 25840603750411)) (node (lf 1548459) (lf 12885426216) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 9298167937122211463254) (lf 8523603999) (lf 8523603999)) (node (lf 9445854496202495295672) (lf 1153011673687425032) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5972877333) (lf 918839882200670272) (lf 5972877333) (lf 5972877333)) (node (lf 614467) (lf 112161729380396) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 137998239055886) (lf 15906676901) (lf 15906676901)) (node (lf 3514795) (lf 1153040261258608652) (lf 3514795) (lf 3514795))) (node (node (lf 7046766629) (lf 1144031961552699459) (lf 7046766629) (lf 7046766629)) (node (lf 1053954476615417994) (lf 9298167915131978907694) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1067481769849749676) (lf 108862053597222) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3227973) (lf 738672804811276310) (lf 3227973) (lf 3227973)))) (node (node (node (lf 738671712145571973) (lf 810734798842003486) (lf 129754720993318) (lf 738671712145571973)) (node (lf 101716973625493) (lf 123155906297886) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711885015) (lf 123158187999296) (lf 16711885015) (lf 16711885015)) (node (lf 136905775440055) (lf 1130531064315183192) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14026924169) (lf 864786796906020910) (lf 140751984590916) (lf 14026924169)) (node (lf 4362575917) (lf 1144026463994478632) (lf 4362575917) (lf 4362575917)) (node (lf 17248821471) (lf 101165472743432) (lf 17248821471) (lf 17248821471)) (node (lf 9445872513900345131228) (lf 936823494653018120) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1288081172555022350) (lf 1144021520621748288) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 118210990497927) (lf 9298167914032467279916) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 101165002874900) (lf 15638257863) (lf 15638257863)) (node (lf 3490073) (lf 8781388847497343172622) (lf 3490073) (lf 3490073))) (node (node (lf 3020201997) (lf 864777994169024542) (lf 3020201997) (lf 3020201997)) (node (lf 8707854109071898132620) (lf 8265006135112823734324) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909421) (lf 138001998348358) (lf 909421) (lf 909421)) (node (lf 3342673) (lf 1044936278686892054) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13355835527) (lf 1134993975838007326) (lf 140753058463782) (lf 13355835527)) (node (lf 11437260579116744491030) (lf 819749693805658152) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810635) (lf 9298122893429356281928) (lf 1810635) (lf 1810635)) (node (lf 66528440393833) (lf 140754334580840) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1220629) (lf 819754099167117364) (lf 8781623070961850581072) (lf 1220629)) (node (lf 1564735) (lf 95669054717996) (lf 1564735) (lf 1564735)) (node (lf 843811) (lf 1098963530357309448) (lf 843811) (lf 843811)) (node (lf 9445881521099734106302) (lf 8707836055084459556872) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 303139) (lf 13690830915) (lf 303139) (lf 303139)) (node (lf 48933166964745) (lf 7896026214343152943150) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108541542600) (lf 891797948437413910) (lf 128108541542600) (lf 128108541542600)) (node (lf 3326245) (lf 8781587005880947834894) (lf 3326245) (lf 3326245))) (node (node (lf 3154468879) (lf 9150359766565317345310) (lf 3154468879) (lf 3154468879)) (node (lf 1761491) (lf 9298122882434240004148) (lf 1761491) (lf 1761491)) (node (lf 68727597867109) (lf 17181925560) (lf 68727597867109) (lf 68727597867109)) (node (lf 3162467) (lf 1153049058022850582) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 891802890871013412) (lf 1335429)) (node (lf 385065) (lf 8264952079822667284510) (lf 385065) (lf 385065)) (node (lf 65426780905495) (lf 9298077847537477845046) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 1130517868967493702) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5167489029) (lf 123158389325864) (lf 140751448506448) (lf 5167489029)) (node (lf 136351858475188) (lf 864790088797028392) (lf 136351858475188) (lf 136351858475188)) (node (lf 1843421) (lf 9372081008709192351820) (lf 1843421) (lf 1843421)) (node (lf 136905641238745) (lf 666607514191822856) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 118208171532435) (lf 918834384642531382) (lf 1153052362329145452) (lf 118208171532435)) (node (lf 17114325151) (lf 7527136367765052981292) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 1044920335097200652) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 1044912086343532556) (lf 3162371) (lf 3162371))) (node (node (lf 30239724216359) (lf 16912769148) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311039013001) (lf 9298077843139431333934) (lf 119311039013001) (lf 119311039013001)) (node (lf 68726792429645) (lf 1130512369127571492) (lf 68726792429645) (lf 68726792429645)) (node (lf 3506491) (lf 1071957876316946452) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 9076734923155465437220) (lf 4630585349)) (node (lf 1482805) (lf 109961766567966) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 7527172407557188288576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975162455) (lf 1130522267685158992) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1215997190170861578) (lf 963864889196724268) (lf 936857579513495620) (lf 1215997190170861578)) (node (lf 1564843) (lf 918844280247222312) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 9372081014206750490710) (lf 14967038111) (lf 14967038111)) (node (lf 2072827) (lf 972852292208607240) (lf 2072827) (lf 2072827))) (node (node (lf 153937533648916) (lf 13087801408) (lf 153937533648916) (lf 153937533648916)) (node (lf 1728707) (lf 9298077842039919706156) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 891797947900542990) (lf 7986815079) (lf 7986815079)) (node (lf 3227913) (lf 828743704826249230) (lf 3227913) (lf 3227913))) (node (node (lf 1400875) (lf 1135043456478969976) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 9372080992216517935150) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 118757658394662) (lf 1957999) (lf 1957999)) (node (lf 3211591) (lf 8560027923010472411158) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617319431) (lf 900806791725080606) (lf 108856349327398) (lf 2617319431)) (node (lf 134702859460757) (lf 8265105202209998159902) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101272265) (lf 9150548936441364922432) (lf 15101272265) (lf 15101272265)) (node (lf 135805995245751) (lf 1130537661385048152) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1712269) (lf 900815587818102830) (lf 140753326932036) (lf 1712269)) (node (lf 499765) (lf 16912449576) (lf 499765) (lf 499765)) (node (lf 17248821469) (lf 891797947497889800) (lf 17248821469) (lf 17248821469)) (node (lf 9335178535360133824700) (lf 1107960283043233800) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10671546511) (lf 13422362691) (lf 10671546511) (lf 10671546511)) (node (lf 1035937878814244998) (lf 9372080991117006307372) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 1130512368053829652) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 140747018125326) (lf 3473693) (lf 3473693))) (node (node (lf 95119232770189) (lf 1008893184392364062) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 112162266251316) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315726417) (lf 138003206307928) (lf 7315726417) (lf 7315726417)) (node (lf 3359067) (lf 891795194289618966) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4899282953) (lf 1144021518340046878) (lf 1108019656671526950) (lf 4899282953)) (node (lf 11437512784544503480342) (lf 11543085096) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827019) (lf 9372062992111659581512) (lf 1827019) (lf 1827019)) (node (lf 1693419988264583272) (lf 1130537662727225452) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3556941829) (lf 918833285130903604) (lf 8781695128555888640080) (lf 3556941829)) (node (lf 8523358271) (lf 6715425585324827770924) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 140747891343368) (lf 1925349) (lf 1925349)) (node (lf 141304359002361) (lf 9003056017858387312648) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1351843) (lf 1008918477656555596) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 9371765740242601426990) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 1044920335768289302) (lf 7449976939) (lf 7449976939)) (node (lf 3309863) (lf 9076770939857856561166) (lf 3309863) (lf 3309863))) (node (node (lf 7449468943) (lf 6715398556030482104350) (lf 7449468943) (lf 7449468943)) (node (lf 14430134419) (lf 9371954894725486215220) (lf 14430134419) (lf 14430134419)) (node (lf 13724918087124272316468) (lf 114357464334404) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3342691) (lf 1153056754604359702) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1107975676206022692) (lf 1335431)) (node (lf 532525) (lf 7379517371482252951582) (lf 532525) (lf 532525)) (node (lf 135804250415315) (lf 136351656640566) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 1130531063107223622) (lf 2023543) (lf 2023543))) (node (node (lf 13758472331) (lf 783720904101576748) (lf 140751985377368) (lf 13758472331)) (node (lf 499763) (lf 1144013269854748712) (lf 499763) (lf 499763)) (node (lf 2072797) (lf 139652339056726) (lf 2072797) (lf 2072797)) (node (lf 141303956185273) (lf 828744803935240200) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 118209782210711) (lf 1008906383028650038) (lf 118209782210711) (lf 118209782210711)) (node (lf 141300197744825) (lf 9298023798844391161900) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693605) (lf 1071941932861472780) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 1044912086343778316) (lf 3227907) (lf 3227907))) (node (node (lf 88859811120685952352403462) (lf 17047249022) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882211819656) (lf 136351119769646) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 139104127639725) (lf 1062939682415673380) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408193) (lf 1044916484390289428) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 89620801191966) (lf 9003056033251550101540) (lf 4630683653)) (node (lf 11363716799950764785700) (lf 9371846796239801221150) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 5973401673) (lf 9371846814931498893376) (lf 5973401673) (lf 5973401673)) (node (lf 113039213253971786519461942) (lf 1130533262801600592) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 10671480967) (lf 1135001675037114412) (lf 140750776483908) (lf 10671480967)) (node (lf 1466523) (lf 1117002666804314152) (lf 1466523) (lf 1466523)) (node (lf 12986944728738600517712) (lf 1130480481410842632) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072701) (lf 101164197117960) (lf 2072701) (lf 2072701))) (node (node (lf 1269907) (lf 1008913531800387648) (lf 1269907) (lf 1269907)) (node (lf 11953940559313576148996) (lf 136350985551916) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927751) (lf 1044920335231418382) (lf 7449927751) (lf 7449927751)) (node (lf 3178765) (lf 8781325797102559870990) (lf 3178765) (lf 3178765))) (node (node (lf 11611234443) (lf 1144050653250650179) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 7896026217641687826484) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203773452463) (lf 130852286480422) (lf 140203773452463) (lf 140203773452463)) (node (lf 3424585) (lf 101165136396310) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4764852231) (lf 10603749406) (lf 936857579513495590) (lf 4764852231)) (node (lf 9002857885867424759956) (lf 9150593953745941037086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1117015867454570696) (lf 9372062987713613070400) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 135805189939383) (lf 1062977065811017832) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1543675923) (lf 13087653934) (lf 8560262136579375169606) (lf 1543675923)) (node (lf 1024061) (lf 1135024762163740712) (lf 1024061) (lf 1024061)) (node (lf 17248821457) (lf 972862740790706184) (lf 17248821457) (lf 17248821457)) (node (lf 14093884496544902398014) (lf 8560181037701221892104) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14966579343) (lf 1117002671837872200) (lf 14966579343) (lf 14966579343)) (node (lf 44535120453701) (lf 7896017207143898185774) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121032745) (lf 1062934734143586324) (lf 8121032745) (lf 8121032745)) (node (lf 3408159) (lf 936826793187901454) (lf 3408159) (lf 3408159))) (node (node (lf 846771849111306380) (lf 6420241643651337650206) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513262256791060552) (lf 9371864822732938641460) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1657385143260479568) (lf 138004548485228) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 3318163) (lf 7674737329858134196246) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109960357789828) (lf 98966985670696) (lf 127555697705028) (lf 109960357789828)) (node (lf 855785096552530070) (lf 1144008871808172072) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 2056403) (lf 136353133035596) (lf 2056403) (lf 2056403)) (node (lf 141303956300021) (lf 1130537662861443182) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1237015) (lf 12080144436) (lf 9076861048134287851600) (lf 1237015)) (node (lf 4228243487) (lf 7896017206044386557996) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 698139315498287116) (lf 1925351) (lf 1925351)) (node (lf 141304358969537) (lf 1153052355618258952) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 29140078370853) (lf 1135019269370642508) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333810761) (lf 8265006131814288850990) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726059) (lf 1130534358420930582) (lf 15906726059) (lf 15906726059)) (node (lf 3260715) (lf 1153052356020912142) (lf 3260715) (lf 3260715))) (node (node (lf 61026049777679) (lf 95668115193886) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832836757) (lf 105565330604086) (lf 14832836757) (lf 14832836757)) (node (lf 16712114419) (lf 127553751547972) (lf 16712114419) (lf 16712114419)) (node (lf 3309929) (lf 936838887815561252) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 101166076166180) (lf 90119)) (node (lf 1071961176664260750) (lf 9371729702649489375262) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134154915823764) (lf 9150485880549023481910) (lf 134154915823764) (lf 134154915823764)) (node (lf 139104933028069) (lf 138004682096708) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476787339) (lf 112163272884264) (lf 1044943977549987910) (lf 11476787339)) (node (lf 1107989974220161174) (lf 11677319208) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810525) (lf 9298122895628379537484) (lf 1810525) (lf 1810525)) (node (lf 141303956299961) (lf 140754334695542) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3691241495) (lf 1116991674574110772) (lf 9076861052532334362712) (lf 3691241495)) (node (lf 12953575583) (lf 7084369473998944649260) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 101165472776204) (lf 1925315) (lf 1925315)) (node (lf 141303956119745) (lf 738667307253137420) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 125906229502117) (lf 14362001475) (lf 125906229502117) (lf 125906229502117)) (node (lf 119311039013063) (lf 7896107279136445759534) (lf 119311039013063) (lf 119311039013063)) (node (lf 1941613) (lf 140754333909014) (lf 1941613) (lf 1941613)) (node (lf 3391797) (lf 828752501322055700) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3416479) (lf 9076689887159191650340) (lf 1335443)) (node (lf 92487031301390908245950482) (lf 9150404802561591132190) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164759) (lf 9371909859828724056118) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827109511255) (lf 1098987171132375110) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 112711552835717) (lf 864785697394393132) (lf 1099008063799459948) (lf 112711552835717)) (node (lf 11585104751533025017898) (lf 1144014369366392872) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510338079) (lf 139654620758136) (lf 6510338079) (lf 6510338079)) (node (lf 9445854497302812229816) (lf 7674584199774221926408) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 963870385950048390) (lf 1144014369366499382) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1153027620231151800) (lf 8265042159511796252716) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 698140415144149006) (lf 16443580645) (lf 16443580645)) (node (lf 3416479) (lf 8560226075896518934540) (lf 3416479) (lf 3416479))) (node (node (lf 7046766631) (lf 1135024762163740739) (lf 7046766631) (lf 7046766631)) (node (lf 15772262603) (lf 9298122879135705120814) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 12349300774) (lf 139104127393965) (lf 139104127393965)) (node (lf 3547567) (lf 1153040261795479572) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 783713201077731358) (lf 114361557975078) (lf 10000375941)) (node (lf 103916265447589) (lf 9298077834343338311710) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120901705) (lf 9298077853035035983936) (lf 8120901705) (lf 8120901705)) (node (lf 140204444672231) (lf 140751448268880) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1171597) (lf 878300895061114926) (lf 1044953867785797700) (lf 1171597)) (node (lf 9224227824150015983770) (lf 1008918473160097832) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401323098192) (lf 738675560167014408) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304224719085) (lf 1062950676256882696) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 156136825651212) (lf 1135014321366990912) (lf 156136825651212) (lf 156136825651212)) (node (lf 98531217821732469624815622) (lf 9298122878036193493036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118569510) (lf 738675560972320788) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3244303) (lf 7674584203072756809742) (lf 3244303) (lf 3244303))) (node (node (lf 1417261) (lf 783713199668396062) (lf 1417261) (lf 1417261)) (node (lf 1062970472298815690) (lf 7379562419573154644020) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139654017630382) (lf 12349300804) (lf 139654017630382) (lf 139654017630382)) (node (lf 3539277) (lf 891813891356016662) (lf 3539277) (lf 3539277)))) (node (node (node (lf 10134560903) (lf 1116979577060089886) (lf 140751447654438) (lf 10134560903)) (node (lf 65424633258007) (lf 9372080983420424912926) (lf 65424633258007) (lf 65424633258007)) (node (lf 12765696389844770111562) (lf 138551887888456) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9372063017957162926262) (lf 1108013062084804712) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12013723795) (lf 1144009971319816227) (lf 1153051260267364422) (lf 12013723795)) (node (lf 16980091061) (lf 1144052852273938472) (lf 16980091061) (lf 16980091061)) (node (lf 827427) (lf 1130533257969762312) (lf 827427) (lf 827427)) (node (lf 141304358887647) (lf 9002947931467330224136) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1843393) (lf 1144024264971190339) (lf 1843393) (lf 1843393)) (node (lf 57729796874311) (lf 7379517380278345973806) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899593) (lf 101165472858134) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195173) (lf 7969885230639977381902) (lf 3195173) (lf 3195173))) (node (node (lf 1062952877763625100) (lf 94568603549726) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123159329734856) (lf 139650057355316) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007157) (lf 135252279517302) (lf 2007157) (lf 2007157)) (node (lf 3490145) (lf 1153035863883120662) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 1062950678135930916) (lf 1106053)) (node (lf 4362461229) (lf 7527082316872943042590) (lf 4362461229) (lf 4362461229)) (node (lf 65426915254343) (lf 7896125297933001785398) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641205941) (lf 17180876868) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1155085) (lf 117660831105064) (lf 1044949475108126800) (lf 1155085)) (node (lf 136902151184565) (lf 1135002771930857512) (lf 136902151184565) (lf 136902151184565)) (node (lf 8389369933) (lf 9371954907919625748556) (lf 8389369933) (lf 8389369933)) (node (lf 141303956283625) (lf 639585918440816648) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 47832446984211) (lf 1144013269854871604) (lf 1153051262549065832) (lf 47832446984211)) (node (lf 17114325175) (lf 8264961094718503436332) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 1130512367516958732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157564759124213952) (lf 7674584201973245181964) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1026915284114751620) (lf 16644333688) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125705) (lf 7896125293534955274286) (lf 119310502125705) (lf 119310502125705)) (node (lf 8389501005) (lf 138001058660388) (lf 8389501005) (lf 8389501005)) (node (lf 3424567) (lf 891813891221798932) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3359103) (lf 8707800041680603316260) (lf 872488965)) (node (lf 12282388627) (lf 105563719991326) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 9298276005921082507318) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260759) (lf 140750777180230) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 9961448981879698046982) (lf 11544059948) (lf 1108016362565845102) (lf 9961448981879698046982)) (node (lf 1548443) (lf 963875879145439272) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 9371954913417183887446) (lf 15101321431) (lf 15101321431)) (node (lf 2056315) (lf 101164196872200) (lf 2056315) (lf 2056315))) (node (node (lf 5972877321) (lf 918841539252813888) (lf 5972877321) (lf 5972877321)) (node (lf 680003) (lf 7896125292435443646508) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 101165472792590) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 1153049057351761932) (lf 3547567) (lf 3547567))) (node (node (lf 57727112224777) (lf 1135030262339436640) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 9371954891426951331886) (lf 1679437) (lf 1679437)) (node (lf 1135037413930401964) (lf 138001997414438) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3293509) (lf 828752501456273430) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 878300893987373086) (lf 130854232637478) (lf 1105927)) (node (lf 134702591025317) (lf 136350046027806) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622509769) (lf 136352327729216) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775308983) (lf 1062968269717995608) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1712271) (lf 878307492130979886) (lf 1108013059601662020) (lf 1712271)) (node (lf 532541) (lf 14362001448) (lf 532541) (lf 532541)) (node (lf 141302345474265) (lf 138001058430984) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445872513900345131196) (lf 972852292208853000) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1288081174635470870) (lf 918844280247222339) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 127007083520135) (lf 9371954890327439704108) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577847527) (lf 138001058529300) (lf 16577847527) (lf 16577847527)) (node (lf 3375389) (lf 1153011674090078222) (lf 3375389) (lf 3375389))) (node (node (lf 7315234853) (lf 900806791724859422) (lf 7315234853) (lf 7315234853)) (node (lf 1062970472097464460) (lf 9371810779537410097204) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449944145) (lf 114361558589520) (lf 7449944145) (lf 7449944145)) (node (lf 3359063) (lf 1062950677196406806) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355901063) (lf 1135014319085289502) (lf 1108015258624950310) (lf 13355901063)) (node (lf 11437512784544503578662) (lf 864785690750451752) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2056413) (lf 9371909869724328706120) (lf 2056413) (lf 2056413)) (node (lf 66528440393817) (lf 1071986464089030764) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 172051) (lf 864790095440904244) (lf 9002983999846767853648) (lf 172051)) (node (lf 4362592311) (lf 8264925065921484406828) (lf 4362592311) (lf 4362592311)) (node (lf 942147) (lf 1130537656016338952) (lf 942147) (lf 942147)) (node (lf 9445881521099733975230) (lf 9002983960264349253640) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 319523) (lf 13691805772) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 8264961095818015064110) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425608) (lf 1130512368188047382) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162407) (lf 9076734911060837531662) (lf 3162407) (lf 3162407))) (node (node (lf 7449468971) (lf 9297933719155262193694) (lf 7449468971) (lf 7449468971)) (node (lf 1990867) (lf 9371909858729212428340) (lf 1990867) (lf 1990867)) (node (lf 68727597867061) (lf 108862053597252) (lf 68727597867061) (lf 68727597867061)) (node (lf 3195235) (lf 9076861016248450646038) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597573) (lf 3309943) (lf 936838887815807012) (lf 1597573)) (node (lf 532527) (lf 9150395795362336374814) (lf 532527) (lf 532527)) (node (lf 103366625961301253300994070) (lf 9371864823832450269238) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549813) (lf 972886381565771846) (lf 16980549813) (lf 16980549813))) (node (node (lf 5167751181) (lf 136350381572136) (lf 1044953873154637912) (lf 5167751181)) (node (lf 136352328261814) (lf 918833285130780712) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 123159664394326) (lf 15101305037) (lf 15101305037)) (node (lf 136905641238713) (lf 828743704423596040) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 118209782145171) (lf 12214255651) (lf 9076897092324469669996) (lf 118209782145171)) (node (lf 1581121) (lf 105564659515436) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 1130531059214909452) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 140749837533196) (lf 3187075) (lf 3187075))) (node (node (lf 88858040197222780681601030) (lf 16912449603) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035209) (lf 9371864819434403758126) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792429613) (lf 972867689868099620) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522875) (lf 140749837598740) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1153035864822644772) (lf 1409392645)) (node (lf 64324987412501) (lf 7896107270340352737310) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 109964048269376) (lf 1777753) (lf 1777753)) (node (lf 69826975031351) (lf 1044949473161969744) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1215997190170861574) (lf 1008900880973791267) (lf 972886377069330500) (lf 1215997190170861574)) (node (lf 1564827) (lf 13422362664) (lf 1564827) (lf 1564827)) (node (lf 17114587295) (lf 9372081019704308629600) (lf 17114587295) (lf 17114587295)) (node (lf 2089211) (lf 1044909887320277000) (lf 2089211) (lf 2089211))) (node (node (lf 153937533648904) (lf 963875884313002048) (lf 153937533648904) (lf 153937533648904)) (node (lf 11953940561512800755778) (lf 9371864818334892130348) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047274567) (lf 1130512367651176462) (lf 7047274567) (lf 7047274567)) (node (lf 3260681) (lf 6051207674188580175886) (lf 3260681) (lf 3260681))) (node (node (lf 3154485291) (lf 1135043453861691459) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 7084369478396991160372) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735087) (lf 127553751547942) (lf 8523735087) (lf 8523735087)) (node (lf 3227975) (lf 8707601875600417259542) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764803079) (lf 918821190502735902) (lf 114354578554918) (lf 4764803079)) (node (lf 134702322458773) (lf 9150548917749667250206) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711950553) (lf 9298122889031309770816) (lf 16711950553) (lf 16711950553)) (node (lf 140204310323415) (lf 1130538760896692312) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1712265) (lf 900827139535339566) (lf 7969930297422576746566) (lf 1712265)) (node (lf 8389107765) (lf 17046683688) (lf 8389107765) (lf 8389107765)) (node (lf 141302345441489) (lf 1130512367248523272) (lf 141302345441489) (lf 141302345441489)) (node (lf 2089087) (lf 140746615717896) (lf 2089087) (lf 2089087))) (node (node (lf 12819095703) (lf 13423370312) (lf 12819095703) (lf 12819095703)) (node (lf 8486466154191170060422) (lf 7084360467899201519662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500754985) (lf 936833944576983060) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490077) (lf 936849887092932622) (lf 3490077) (lf 3490077))) (node (node (lf 130303739125925) (lf 1116979577059868702) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436448841) (lf 7896125296833490157620) (lf 5436448841) (lf 5436448841)) (node (lf 893033) (lf 127555698122856) (lf 893033) (lf 893033)) (node (lf 3391835) (lf 936831191234412566) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205152082650513412) (lf 94568939094056) (lf 108863999754308) (lf 9740205152082650513412)) (node (lf 105015777091735) (lf 963864884028997672) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056415) (lf 9372081006510169096264) (lf 2056415) (lf 2056415)) (node (lf 1693419988264583256) (lf 1108015261108060268) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12147925139) (lf 918841538447507508) (lf 9076843033735778336848) (lf 12147925139)) (node (lf 4228309039) (lf 7084360466799689891884) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 140754333794312) (lf 1990885) (lf 1990885)) (node (lf 141304359002337) (lf 1153049057083326472) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1400995) (lf 1008918479804039244) (lf 1400995) (lf 1400995)) (node (lf 57730333745221) (lf 7527136368864564609070) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449960491) (lf 1130531059885998102) (lf 7449960491) (lf 7449960491)) (node (lf 3326247) (lf 1153040261392826382) (lf 3326247) (lf 3326247))) (node (node (lf 25841409253391) (lf 7084333437505344225310) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443449555) (lf 9298276004821570879540) (lf 16443449555) (lf 16443449555)) (node (lf 13724936101522781798452) (lf 138002668585028) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3408231) (lf 101166075920420) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 140748494766116) (lf 1597575)) (node (lf 532521) (lf 7527091324072197799966) (lf 532521) (lf 532521)) (node (lf 122610110881991) (lf 138550679928886) (lf 122610110881991) (lf 122610110881991)) (node (lf 69827109511283) (lf 1062958374113345606) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 112711552835723) (lf 810742501865848876) (lf 1062977067757174888) (lf 112711552835723)) (node (lf 1007677) (lf 864791188308672552) (lf 1007677) (lf 1007677)) (node (lf 16980353229) (lf 136354475212896) (lf 16980353229) (lf 16980353229)) (node (lf 141303956054201) (lf 675614715459846152) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 118209782145159) (lf 1116992774085738550) (lf 118209782145159) (lf 118209782145159)) (node (lf 17248559295) (lf 9371810775139363586092) (lf 17248559295) (lf 17248559295)) (node (lf 7852564549) (lf 1130534357749841932) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 140746884153356) (lf 3293443) (lf 3293443))) (node (node (lf 2751782949) (lf 1117010366271782998) (lf 2751782949) (lf 2751782949)) (node (lf 1044949476249747592) (lf 138550143057966) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307900154029) (lf 1130533259848810532) (lf 130307900154029) (lf 130307900154029)) (node (lf 3440961) (lf 7674737328758622568468) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 774708756708950046) (lf 1153049058962374692) (lf 4630814725)) (node (lf 11363716799950764785684) (lf 112160789856286) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8120901719) (lf 112163071557696) (lf 8120901719) (lf 8120901719)) (node (lf 113038991888536552793096246) (lf 1071971070926241872) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 11745222791) (lf 1135014320024813612) (lf 972891874627551300) (lf 11745222791)) (node (lf 2056371) (lf 1135017065582231592) (lf 2056371) (lf 2056371)) (node (lf 12986944728738600517712) (lf 698136016694919176) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347548) (lf 891813890416492552) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269899) (lf 1116998271643877440) (lf 1269899) (lf 1269899)) (node (lf 11953940561512599404548) (lf 138550008840236) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927719) (lf 1130531059349127182) (lf 7449927719) (lf 7449927719)) (node (lf 3195149) (lf 1153003977508569102) (lf 3195149) (lf 3195149))) (node (node (lf 15772000427) (lf 1144052854756982908) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 8264961099116549947444) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139654017663206) (lf 138004682096678) (lf 139654017663206) (lf 139654017663206)) (node (lf 3457353) (lf 1062931982679588886) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2617434119) (lf 13087522846) (lf 972886377069330470) (lf 2617434119)) (node (lf 9002839869819446395028) (lf 9298167906335885885470) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778333) (lf 112163608428616) (lf 778333) (lf 778333)) (node (lf 9372063017957968363734) (lf 1130533264412213352) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 3422724115) (lf 1008901984982138926) (lf 8781623065464292442182) (lf 3422724115)) (node (lf 12953559221) (lf 1144031961552699432) (lf 12953559221) (lf 12953559221)) (node (lf 9445746397716005191888) (lf 1130522262853320712) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 14093884496544365527102) (lf 8707754990291166740488) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8191210140077751713934) (lf 1135017068199903304) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 48933166964805) (lf 8264952088618760306734) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047028777) (lf 1071941933398343700) (lf 7047028777) (lf 7047028777)) (node (lf 3440927) (lf 972855590743736334) (lf 3440927) (lf 3440927))) (node (node (lf 1062952877763674276) (lf 6641602572536254922782) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 123709085556937) (lf 117659824472116) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986913395) (lf 130854233006190) (lf 7986913395) (lf 7986913395)) (node (lf 3375457) (lf 8560181045397803286550) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1006739467) (lf 100066497314856) (lf 129754720993348) (lf 1006739467)) (node (lf 1107989974287311026) (lf 810743593928343592) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1728667) (lf 138552156323916) (lf 1728667) (lf 1728667)) (node (lf 136905775554793) (lf 1108016360619688046) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 2080563219) (lf 13087703092) (lf 1153051260938453072) (lf 2080563219)) (node (lf 8523341871) (lf 8264952087519248678956) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 738675560435449868) (lf 1990887) (lf 1990887)) (node (lf 141304358772929) (lf 1152999579327774732) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 88255274378863047984037892) (lf 1144026466477916236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852041) (lf 9298023799943902789678) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943819) (lf 1107970730551590934) (lf 16040943819) (lf 16040943819)) (node (lf 3211569) (lf 828744804740546580) (lf 3211569) (lf 3211569))) (node (node (lf 61027123585039) (lf 7895990176750040891422) (lf 61027123585039) (lf 61027123585039)) (node (lf 16443449493) (lf 7896071254737473241142) (lf 16443449493) (lf 16443449493)) (node (lf 136905641320629) (lf 138004279394372) (lf 136905641320629) (lf 136905641320629)) (node (lf 3342697) (lf 972867685371396132) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 548871) (lf 3178869) (lf 891813892295540772) (lf 548871)) (node (lf 130854635823246) (lf 6715425577628246376478) (lf 130854635823246) (lf 130854635823246)) (node (lf 134155184259220) (lf 9298059833138968330294) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980582645) (lf 134150821412932) (lf 16980582645) (lf 16980582645))) (node (node (lf 13624270987) (lf 327715) (lf 1107994372333289542) (lf 13624270987)) (node (lf 106115288719541) (lf 963865983540641832) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321741) (lf 9371909871923351961676) (lf 6510321741) (lf 6510321741)) (node (lf 136905775456473) (lf 630578717172793352) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5838725143) (lf 1135006073083625524) (lf 1153051261475323992) (lf 5838725143)) (node (lf 17114341567) (lf 7527091331768779194412) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 138001058463756) (lf 1925283) (lf 1925283)) (node (lf 1157564759124410592) (lf 828752500785184780) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 125906229436549) (lf 14362894422) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107132035271) (lf 9150485876150976970798) (lf 128107132035271) (lf 128107132035271)) (node (lf 8389501035) (lf 90170355662884) (lf 8389501035) (lf 8389501035)) (node (lf 3424565) (lf 7674584206371291693076) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3441021) (lf 1153030367264423972) (lf 1597587)) (node (lf 12282405043) (lf 9297978755151535980574) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 9150593966940080570422) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827109511223) (lf 1130537660177088582) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 918828891447050372) (lf 878307491996762156) (lf 1108015263054217324) (lf 918828891447050372)) (node (lf 1564861) (lf 900825483422728232) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 139654889193596) (lf 8523604055) (lf 8523604055)) (node (lf 9187586568371679461560) (lf 7969732104954111623176) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 963870386419851398) (lf 918839882200645667) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 565315) (lf 9298059827641410191404) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 738675560569667598) (lf 15638241445) (lf 15638241445)) (node (lf 3449251) (lf 1153035863212032012) (lf 3449251) (lf 3449251))) (node (node (lf 57727112241161) (lf 1135024766928781398) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980235) (lf 9371909855430677545006) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930598604) (lf 16845832230) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3178821) (lf 1153049057888632852) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 878297595452440606) (lf 118759604551718) (lf 11074117765)) (node (lf 103916265447573) (lf 9371864810638310735902) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101272279) (lf 9371864829330008408128) (lf 15101272279) (lf 15101272279)) (node (lf 140204444672215) (lf 140754334384208) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14026924173) (lf 819750793317302307) (lf 1071975465952673860) (lf 14026924173)) (node (lf 1548349) (lf 1117004865827602472) (lf 1548349) (lf 1548349)) (node (lf 15101321433) (lf 85221278269448) (lf 15101321433) (lf 15101321433)) (node (lf 141304224653533) (lf 140749837500424) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1302559) (lf 1144019869408149568) (lf 1302559) (lf 1302559)) (node (lf 12027736550504384708614) (lf 9371909854331165917228) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 85222083575828) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 8560027918612425900046) (lf 3408153) (lf 3408153))) (node (node (lf 3020251173) (lf 810734797835272222) (lf 3020251173) (lf 3020251173)) (node (lf 990906280989769868) (lf 7527136372163099492404) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1144045712696983726) (lf 16845832260) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3178833) (lf 936849887629803542) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355786375) (lf 1116999920575774750) (lf 1044953867785797670) (lf 13355786375)) (node (lf 65425170161703) (lf 783720896249823272) (lf 65425170161703) (lf 65425170161703)) (node (lf 1827037) (lf 139651399532616) (lf 1827037) (lf 1827037)) (node (lf 9372058511608756486326) (lf 1130538761970434152) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14161207443) (lf 1144009973803499566) (lf 1153052359779008582) (lf 14161207443)) (node (lf 16980091053) (lf 6715398563727063498796) (lf 16980091053) (lf 16980091053)) (node (lf 942183) (lf 1071941932593037320) (lf 942183) (lf 942183)) (node (lf 141304358887615) (lf 1153035862943596552) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15033958558) (lf 1144024269602144328) (lf 15033958558) (lf 15033958558)) (node (lf 44535120453641) (lf 7527091332868290822190) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129425608) (lf 138001058545686) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227941) (lf 7969930266636251168782) (lf 3227941) (lf 3227941))) (node (node (lf 1433647) (lf 7895981169550786134046) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 8265105214304626065460) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 138005219573878) (lf 68727597867123) (lf 68727597867123)) (node (lf 3514795) (lf 8781623039076013375510) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3309941) (lf 1107986674409717796) (lf 1138821)) (node (lf 385069) (lf 98966650126366) (lf 385069) (lf 385069)) (node (lf 48934106488855) (lf 8265060179407863906358) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114357) (lf 17181925444) (lf 16712114357) (lf 16712114357))) (node (node (lf 5167489035) (lf 123151745089571) (lf 1062963873617641552) (lf 5167489035)) (node (lf 105565532897460) (lf 1144009971319816232) (lf 105565532897460) (lf 105565532897460)) (node (lf 761933) (lf 9298276018015710412876) (lf 761933) (lf 761933)) (node (lf 141303956283609) (lf 8559928836122088685576) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 47832447049751) (lf 864791194952532022) (lf 1153052362060709992) (lf 47832447049751)) (node (lf 12819226783) (lf 9297978762848117375020) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 936833944040112140) (lf 1876069) (lf 1876069)) (node (lf 1157564758855778496) (lf 8560027917512914272268) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1026919682161262724) (lf 16643981379) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595147913) (lf 8265060175009817395246) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389500973) (lf 90170355908644) (lf 8389500973) (lf 8389500973)) (node (lf 3359035) (lf 936849887495585812) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 8781587017975575740452) (lf 1409359877)) (node (lf 16308953267) (lf 8265006123018195828766) (lf 16308953267) (lf 16308953267)) (node (lf 9076770979996205891734) (lf 9372062982216054931510) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975260727) (lf 140754334302278) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1215988393071165446) (lf 11543273516) (lf 140753461772398) (lf 1215988393071165446)) (node (lf 2056381) (lf 1116998268757737512) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 9298276023513268551766) (lf 17114603743) (lf 17114603743)) (node (lf 1024123) (lf 74771354402824) (lf 1024123) (lf 1024123))) (node (node (lf 5972860937) (lf 12886237248) (lf 5972860937) (lf 5972860937)) (node (lf 1630403) (lf 8265060173910305767468) (lf 1630403) (lf 1630403)) (node (lf 1099008067021611172) (lf 138001058480142) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3178761) (lf 9076861010750892507148) (lf 3178761) (lf 3178761))) (node (node (lf 7046766601) (lf 1135030264486920288) (lf 7046766601) (lf 7046766601)) (node (lf 59928551710733) (lf 9298276001523035996206) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298226494919463764140) (lf 114359611818022) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3342661) (lf 7305649325995941199894) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1006706695) (lf 819744752982736926) (lf 135252279214118) (lf 1006706695)) (node (lf 134702591025301) (lf 138549069316126) (lf 134702591025301) (lf 134702591025301)) (node (lf 136904298930391) (lf 138551351017536) (lf 136904298930391) (lf 136904298930391)) (node (lf 140204310421719) (lf 1071975468972752984) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1155209) (lf 900815587817930787) (lf 140753058463812) (lf 1155209)) (node (lf 8389140541) (lf 15033172008) (lf 8389140541) (lf 8389140541)) (node (lf 15101305049) (lf 85221278515208) (lf 15101305049) (lf 15101305049)) (node (lf 9445872513900345000124) (lf 1044909887320522760) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1288081174635470862) (lf 918844288233209928) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1035945575462789314) (lf 9298276000423524368428) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 85222083821588) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 936826793187655694) (lf 3391773) (lf 3391773))) (node (node (lf 7315234829) (lf 918821190502776862) (lf 7315234829) (lf 7315234829)) (node (lf 1062970472298815628) (lf 109963242962996) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 909417) (lf 138002669437008) (lf 909417) (lf 909417)) (node (lf 3424599) (lf 1107986673470193686) (lf 3424599) (lf 3424599)))) (node (node (node (lf 891795199122014343) (lf 1144003926154002462) (lf 140753326932006) (lf 891795199122014343)) (node (lf 11437512784544503578646) (lf 900814488306286632) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810587) (lf 9150593976835685220424) (lf 1810587) (lf 1810587)) (node (lf 66528440295513) (lf 1130534364192292972) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 172037) (lf 864790088998453300) (lf 1153040265822011472) (lf 172037)) (node (lf 4362592303) (lf 9150368781461153497132) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 1107970729612066824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099197104318) (lf 1153040260990173192) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 352291) (lf 963882476215304259) (lf 352291) (lf 352291)) (node (lf 48933703852101) (lf 9150404811357684154414) (lf 48933703852101) (lf 48933703852101)) (node (lf 136355080093896) (lf 936833944711200790) (lf 136355080093896) (lf 136355080093896)) (node (lf 3211559) (lf 1153035863346249742) (lf 3211559) (lf 3211559))) (node (node (lf 3154436111) (lf 9371720695450234617886) (lf 3154436111) (lf 3154436111)) (node (lf 1728659) (lf 9150593965840568942644) (lf 1728659) (lf 1728659)) (node (lf 13724936103172250681444) (lf 138001997414468) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3260771) (lf 1153051257046138902) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1138823) (lf 3342711) (lf 972867685371641892) (lf 1138823)) (node (lf 4362444841) (lf 9297969747952281223198) (lf 4362444841) (lf 4362444841)) (node (lf 103367511432038939215151126) (lf 117659958689846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547829) (lf 1130522267014070342) (lf 16443547829) (lf 16443547829))) (node (node (lf 9887797121270128132100) (lf 138549404860456) (lf 1071975470918910040) (lf 9887797121270128132100)) (node (lf 136352328261812) (lf 1008905279020367912) (lf 136352328261812) (lf 136352328261812)) (node (lf 16980386013) (lf 136353804124246) (lf 16980386013) (lf 16980386013)) (node (lf 136905641107641) (lf 666607516205088776) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 100615985488007) (lf 12214362166) (lf 1153056760375722092) (lf 100615985488007)) (node (lf 175926223028284) (lf 7896071249239915102252) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852630117) (lf 1062934733606715404) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 936825693676273676) (lf 3195139) (lf 3195139))) (node (node (lf 88859811084653856798556166) (lf 16913031292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668906121) (lf 117659421818926) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 1044925283906158628) (lf 68726792233005) (lf 68726792233005)) (node (lf 3350935) (lf 891794094777991188) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 8560262117887677497380) (lf 2483134469)) (node (lf 64324987297813) (lf 9150485867354883948574) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348809) (lf 7896107289032050409536) (lf 53332287348809) (lf 53332287348809)) (node (lf 65427854778423) (lf 1130531063778312272) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10671480971) (lf 1008900885470511148) (lf 1044943972181000260) (lf 10671480971)) (node (lf 2056383) (lf 963880277192015912) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 9372081032898448162936) (lf 1843297) (lf 1843297)) (node (lf 2056435) (lf 1098953083654029320) (lf 2056435) (lf 2056435))) (node (node (lf 153937533632520) (lf 963875879145463872) (lf 153937533632520) (lf 153937533632520)) (node (lf 11953832472922519257092) (lf 117659287601196) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047274535) (lf 936833944174329870) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 675618011981463566) (lf 3293449) (lf 3293449))) (node (node (lf 90068884478223274941366282) (lf 1135043458626453624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 7527091336166825705524) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438324271) (lf 138004279394342) (lf 69826438324271) (lf 69826438324271)) (node (lf 3293511) (lf 9076536757075279380502) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543626759) (lf 918821190502998046) (lf 118753161936934) (lf 1543626759)) (node (lf 6936804533563976614036) (lf 9298122870339612098590) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711885001) (lf 9371909865326282195008) (lf 16711885001) (lf 16711885001)) (node (lf 140204310323383) (lf 140751985139800) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 114358739894408) (lf 918829992434565166) (lf 8560226107782356140102) (lf 114358739894408)) (node (lf 499757) (lf 1008923970718318632) (lf 499757) (lf 499757)) (node (lf 15101272273) (lf 936833943771676680) (lf 15101272273) (lf 15101272273)) (node (lf 14093884496544902529118) (lf 7674737322161552801800) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14966579351) (lf 963880277192015939) (lf 14966579351) (lf 14966579351)) (node (lf 1035945575395639430) (lf 7527082325669036064814) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258153) (lf 1130522263658627092) (lf 7047258153) (lf 7047258153)) (node (lf 3522845) (lf 972878684111962126) (lf 3522845) (lf 3522845))) (node (node (lf 130304812884133) (lf 1134993975837786142) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223437) (lf 9150503893848021368884) (lf 6510223437) (lf 6510223437)) (node (lf 893009) (lf 138004280049768) (lf 893009) (lf 893009)) (node (lf 3490139) (lf 1044917583901917206) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13490004103) (lf 95668450738216) (lf 114361557975108) (lf 13490004103)) (node (lf 135802505339063) (lf 1008900880973791272) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826971) (lf 117661435084876) (lf 1826971) (lf 1826971)) (node (lf 1693419988264484952) (lf 140754334613612) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12147925125) (lf 12080021539) (lf 1153049061915164752) (lf 12147925125)) (node (lf 4228309023) (lf 7527082324569524437036) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 698136016963354636) (lf 1876163) (lf 1876163)) (node (lf 141304359002305) (lf 9076861008551869251592) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1466531) (lf 1117004870861127756) (lf 1466531) (lf 1466531)) (node (lf 48933166948361) (lf 105564793733166) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 1062934734277804054) (lf 16040960235) (lf 16040960235)) (node (lf 3506473) (lf 1153049057485979662) (lf 3506473) (lf 3506473))) (node (node (lf 61026049810471) (lf 7379481342685233922078) (lf 61026049810471) (lf 61026049810471)) (node (lf 14564352149) (lf 9372080995515052818484) (lf 14564352149) (lf 14564352149)) (node (lf 13724936103172250566708) (lf 118757658394692) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3178857) (lf 90164517191716) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 7674737337554715590692) (lf 1204363)) (node (lf 1369129474180087848) (lf 100066161770526) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 135804250415303) (lf 139650191573046) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440377431) (lf 1130533262130511942) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 11610988677) (lf 878300894926897196) (lf 1071984267011932264) (lf 11610988677)) (node (lf 516147) (lf 900819985864507432) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 138553498501216) (lf 1826911) (lf 1826911)) (node (lf 136904835801273) (lf 1153003977105915912) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 819742003734659206) (lf 1135007172595253302) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559225) (lf 7527172396562072010796) (lf 12953559225) (lf 12953559225)) (node (lf 7852564517) (lf 1098963530625744908) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 7969885229540465754124) (lf 3318163) (lf 3318163))) (node (node (lf 22542605918217) (lf 1117010363385823299) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874296258696) (lf 139649654702126) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104127590605) (lf 1071946881670430756) (lf 139104127590605) (lf 139104127590605)) (node (lf 3473729) (lf 8560181044298291658772) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9463472261) (lf 774706001822973982) (lf 9076861023945032040484) (lf 9463472261)) (node (lf 101716973740197) (lf 7896125284738862252062) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769417) (lf 7896125303430559924288) (lf 66526963769417) (lf 66526963769417)) (node (lf 113039213253971785714155574) (lf 1130534362313244752) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 11745353871) (lf 1144008874291871788) (lf 1044949469739221060) (lf 11745353871)) (node (lf 1400987) (lf 1144024264971190312) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348696) (lf 1130481580922486792) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050675216444) (lf 936849886690279432) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 156134677839884) (lf 1116998268757762112) (lf 156134677839884) (lf 156134677839884)) (node (lf 1630279) (lf 139649520484396) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1062934733740933134) (lf 7986798663) (lf 7986798663)) (node (lf 3244301) (lf 738668406764765198) (lf 3244301) (lf 3244301))) (node (node (lf 11745452171) (lf 1144052852273938499) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323595) (lf 9150404814656219037748) (lf 130306155323595) (lf 130306155323595)) (node (lf 1144045712696983726) (lf 135250333057062) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3391821) (lf 1071939182068547606) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764917767) (lf 963859941058854942) (lf 972891874627551270) (lf 4764917767)) (node (lf 9002857884217955877012) (lf 9371954882630858309662) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761939) (lf 117661166649416) (lf 761939) (lf 761939)) (node (lf 9372063017957968363702) (lf 1071984265065775208) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10134659219) (lf 1008913530592428078) (lf 1153040265150922822) (lf 10134659219)) (node (lf 12953559213) (lf 1117015860944044072) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 1044920334828765192) (lf 843877) (lf 843877)) (node (lf 115457101795695841518534718) (lf 1153030365385375752) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1581215) (lf 1135017065582231619) (lf 1581215) (lf 1581215)) (node (lf 57729259987013) (lf 9297969756748374245422) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 1130534358286712852) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490079) (lf 1044913185855406094) (lf 3490079) (lf 3490079))) (node (node (lf 1062944631225090188) (lf 6715389548831227346974) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432137) (lf 123157382692916) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 138004682702958) (lf 16577896691) (lf 16577896691)) (node (lf 3408225) (lf 1153030366324899862) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2885787659) (lf 109962102112296) (lf 17181376580) (lf 2885787659)) (node (lf 9076653869361651925142) (lf 819750793317302312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056395) (lf 139651667968076) (lf 2056395) (lf 2056395)) (node (lf 136905775554745) (lf 1130538762373087342) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3691175955) (lf 963869287243235380) (lf 1153052360450097232) (lf 3691175955)) (node (lf 8523341855) (lf 9150395803058917769260) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 1130493675819008012) (lf 1892547) (lf 1892547)) (node (lf 141304224751841) (lf 6051207673089068548108) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 88255274414891845003001860) (lf 1144026463994478659) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874249) (lf 9371810776238875213870) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 1130538756467507222) (lf 16040943787) (lf 16040943787)) (node (lf 3244337) (lf 7969669061156398088212) (lf 3244337) (lf 3244337))) (node (node (lf 104465350082702) (lf 8264925058224903012382) (lf 104465350082702) (lf 104465350082702)) (node (lf 134155184308434) (lf 8265006136212335362102) (lf 134155184308434) (lf 134155184308434)) (node (lf 16980549875) (lf 129752774836292) (lf 16980549875) (lf 16980549875)) (node (lf 3285391) (lf 1044925280483065892) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p36069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13968159283252e49fc272529b8c821432949c05524c9139694d929309c94a46362870889cb139426f901f00aa4a442a38ffb205e499c03a87370fb61dcc9275291a03e015494d926700ea3fec27284df0e6e1f6c3b9819703ce4a4294ed0310a3a405294dd02d0a32405294cc075025a04bc01590091f623e1c12785b0a5074a5c94148158f2e205a3f6c81f0fda13ba3d6c7db10291c7e38f87ac90232074408529783463fea94ac12d205149fe93f9008a527152c943529183e24a34817528f8aee16aa946c5770b814a2e0af8294a513150c8fe52878a4615a2942c42323514a0e7fd805324d21cc440f87a9202a4a061938033067549fe34d9034a4031d3c3ad463f83820b1231dd2010f51139e31f84e70c7549f6019924ca4f705b42a08269033149e62a5832f07160d4a93bc16d0a860662218c431205d49d619d9014a4e7151c2e05271805e47f2937c1ef032d49b60f380c0a4d72074397926980ea499e0199014a4cb0ca429f840d0689495e92b845aa4c704241a25261a2ee1eca92fc7970f7149763ed8772a4b71a7481a525988e60f1292bc4d92069494e2a686e124a6486292ac0330671494e28185c6a4a347a43fb524f83e2065a926c3270a3a0cea364c6c9058910c63709034885f10bc2388430a4970fac216523d84d248f2924c3590ac2491e2899014a48b14fc2098344a4871f6c39b428380ca01ea140c28105620a0a920c5250d2615b291fc05700fa002a91ec16d2459155e40a877302da13842ab8639032e1b540f385c2a47705b40f78197247302b491bc771246b204c3a2523388420d52918c011001a047a917c00d024148b629b805d033148ae2ef867f0cc50d3e197834e84c301ac1a9425d84c20aa412e4127883e0d3a091c1270032048a914c173008e06222d8c0df01f116b62d884f30b59489e29a8560a44b177c30c5223861209ea910c0df02411c2e63b81071479199635a86b30e15198633084fd0cc9487e1819188a43b20dc3cac2a50f4a1e5290dc26f10661e3640d878ca4331534370865ea42f0fb42f1521581f2100a404c81f1011484e0ba81bb005147f602a91fca423079c2e0520f80361432906c54306870ca41a1520b865201841a2480d8ffe2032904c2270589481e15682bf03b548162e2872ea40701d43b2c7652403207c398477f90261dfa8ffc5c50fed1f1e8f487c6a3fb0ca41a191fb80ea1ec440e872ea3f306e40ff45e18a1a1adc2f08482a3ef0ca40b6876d0f6206643158344a3eb151c2b4482382d645bc0c0472590461c948f9c7df097d47c61778316a3df0b3418b4819904e19d4393c72710311af624486bca3db0c9c19c51eb8ec647a640e87b0a3cf11bc24083c682fb05ac0be51e583fe17028f1c3270a260dc419c51e18e7e1d9a8efc5c103720b128eec51306ea15828edc6150d9d476625a83130ddd475e24c83c6a3ab1ad425886590dd9474e17b81050299474630885ff0a19165e16c85970d81473e3f287e70f41473618386eea3971f3c3ae46d1893a1b428e4c6b30d9e1b442ef85290a19471e0b980430a5a09340c7471980161c6438b51c58afa0eaa8dec06d2379470e35a86410dda11c42f151c189821b748dfc82d0fb91d2640d8748a37b0cbc213855106ad46ee18886f0a373149c2b551b78a2a05f23b5c32f0ed546d618686eaa36718f42708560a36314942b451af845e0b128d6c49907951a9e30786a6a357089c13e51a981be0492378c6b50de10d461978350a34f0fac241480f8372076a38fc71f101d35066a18d41090546963ed87aca347207c3b2435188420e141a851a1870e45c62a5919c8ed710841c283548e471c8c3b5408b827a022a3acd1710eb1467e1978350a33b0cbc1a9519b8a9e08028ccc49109162d2a8c6d18d0eb1465e2d98204a32b14ac2d546bd8d5e1af28c9c5770b794646072811ea31f037c08f518d905e1f728c5c5030c3146260dc8204a30f12642005185865e0d5a8c1d1730981460624a83dd078d45fe1f58406a2fb1eac39fc8130e7d323e37b86fb191d45ee24a83c6a2f31acc3685177903e1ea23e6c82f0f9945d63a787dea2e744bc3ef5171905e20823e8c7e70fa11f3e39387cea2df1eb43ed8768a2db12741e6516b85be4542375c6b50dd545a63d4881f0ff1459e2f682d50d7d45968ae91638aee16a28b0c7871036209a2b8c1b9040115be2b784f10ae1457e27e85030b79457627884f30b79456e3958828a2b302342c29150a2af153432f480381ee1022394c729100544f616b913ca2ab20b4410514b85a6452a8a9c17502ee0b128a8c1b903c1453e3b6881d0f4d453635982e70b4a1b4a899c6af2265452e35784910bda1afa8a4d135062d1de63cd874f904a1d3a38ac7150ef206da8a3c2e303b51e164128784a28b0cc41998482a28708fc89c514181d61794201513f80da0d4a89ec4910b1e1b0289dc227227306e417182c4a26f12440a15135a25e1e6a899c4910d7d1e8e3b185c5903a1db22e1c5c309f61712396c72d0f451fae38a87eb09dd44c61f58402a25f2094411512d8f3244ae4178758a25320d43afc7e70ebd20b6417882ca24f02340f05125855209f2891c2e303b94486416882f0f31447e2528a4c8e571cac3aa511d89160b340a1511b894a0bc40a644c5874a0f12261c4c508ba130a88cc3d718f5) (ReplayFast.packedGroup 6 0x407c3c98003248e3fec0b68409203e14d40d292270fee20743b6819703de4a9a3d8c16d0a6a0ca491387f7103a1db43d89263033144ee184913a8f270d7c80a47558eaa0a943f38792a48f491c204526b8812173c817854d2599496e3cb8774a493000c204806507fa40c4335903304f24a1290cd219081148ee064800282af15340ab51ff89c218e28d9c4b1237546a601d92829d4b47fc2b041278aa2049a19dc3270a260cea40bc32924b51cde193833a8aaf05b40cc41578dc21972001cea5081206bc924838102ae102c8d4901f25aa3fec29b812d1f6201b421390330cde155c0978f870e6e098c8c7814702a63d1491d800300e91cde29b816d03321dd43cb87fd102e46ca2abc4090a6e06bc39c87370f2e1f6c3fe85610b9e155c8175267881219a43389031206a177c90cd219259d46a62048381035e0ca429a8055068a1edc3d887db103a1fec3978357253240c21abc5110ce2489a0abc4091d4a49240d7815720124b540968fb100da3fec29b83570eea1e5c3fe812f1f0e46a413c90330cde49568ee901486af102429b832f035e4954933835682af10247529249086a154c80f83a1201210240d78381156e1034819840f1f6209e421a8123087a10e455d8ab902ae1a14934c49309b9496e2078344a49340a4924925b2011499e2a78ffb205e493e0b6924ea4933a94204924906f2405292ac40900d63fec9638f44a4934a548148ea524923e1c92a842124d149567529029252a49247c3900925aa00bc20481af02523ec492b9267206601d439892550e71499e0368551254609e418f8293024a48ac072825ea4ab207c3cb87a90ffa4952924d29520523a9420481af2012499c20f842120663ec4299805124d62aec9629248a4d710243359031206a093c1918296a4cf40a480492951d4a10240d792671f6201b406f812504c609e47fd903302da14dc02981990ede1dd440f87970f521ff492a8abb07fa19ac8185255881206bc9359015075a0c9c2899254a4cf10240288ffb24ce4b4e2a792cea4cf10240d7926725a601d2962d2c520294b4e20485370e6e1f6c3b9929d25a54b560298ffaa58f14dc937529d80d6461294ad0291d4a10240d7901f06da4a54804868b0d2e40cc81892d10ff61f6c39b92c70cd24a72969d26f1e894a7602a840906da06bc94e9015258a489a968c5110cd6489a967c5cf205d4a5680f8ea500aa4a52966c4090baa173c8169035205e4b2e2bb86e10b794b262bc8482a58f3e1c02a840906da06bc0178074a58b00cc20481af25871fec959c7db0e6e01d294ac4090aa60e7492b92670812407c29a832906da102c1a287b1103a1cbc0d78074a4d7102429992490cd617542e79035206240b4817913f8a5215dc815c6c50b4d1026959840906b240ac2a5832f227e402481592950d3e40a4959840906b204ac7c3926b1d4a019c3d6526ba01240ac9359294a46701b491943f787ee120a960c54b25770cbc95d513fa27e3ec295fc32f00da109c1aa52bd8932100a95dc35906a5470625191c0a5734ab42b552b3a03e1024815929520121a7c95952b78a3a17ca95ac14702414ace814835d20291d0640e8740a52b10241ac856f205549d60b69277032e098c0f3811f003e0302934c1291f611eb6020807a8f1f20bc3c782a4881340ac20492690f5949ae34f9294a4d301ac7a280671d4a01b47d88ffb009a007494a838b0a96068c93487370fb61dcc9378541024e40ca3d6c409009a40ac80f900924d601947d88ffb24ea150c334869f0d121a5481490332062103c93285dd04d21eb293acffb00c63d140f7804d00ca3ec42a1816d065249d4814840f068a1ecc3db881f0fb61ea43b9819b04c60a4c80a812b1f0e093c818924d0072033c78652759ff6018c7a281ef009a01947d8854302da033c78687171f0e4a7493a819b04c60a5419190348e2f036c01a8716a4d7102480f8ffb0a863a9495980691e8a01340d1926f24d61db2937c16d034649ba959cea51f62499c80f8ffb009a068c03a854306521ce439b87970fb61ee43b98345021249da945c5df0cb949fe291928ea4bf14ec1a148158a061702272c32f102910262728ea52056102491fc32f0a9620561c783528e8b48dc058463d8c7a20543ba4409a05649fc3a24405880a11a42044745a03e1394752902b20121d147d88ffb247e0e5c8149015019e3c3401c925ea47f1d147d88ffb00f6150c030816d247e03241318f4503de066c3ba87970f7248323a2c32900be4a2c1cb9029202a103c0678f0d007203247a2807d1ff6150c38b81ef068a03f43a287b4a51701ec0158041007e3e1c78680db01923d1438b8ffaa4bf150c030816d065203247a2807d03de4a2c14a815f023e048c06c840b00160d1492f8720a517150c0b6826304f2066c819877524be49923a2c8130e8a02b291fd28b24611c5e2a1806102da0ca403e81ef247e1c8438e87170f2e1f6c40f87b90ee61d0c1a2819b021e02b293ac3290ede207c3d4927500724052958c343255f02c491a87b4a55b13cc2e052ab88f211cc21452a9857207fa953c0c91e891eb63db87ad0c794a761fe929ca54b108c13c8122a54709e414a4241848e090416252338a960cbc1c59232a5430fbc241529f89fe14040145297865209a4922927724bb49743db528386521dbc40f87a90675)) (q (ReplayFast.packedGroup 6 0x496c2a1805b020a40ca8a6cea50f6a48d402d81ef016201f477fc0cf1dfd44fe07e80aca00f3ebc9069007204e1a6c2b7482f80b620ba811ca1b146a04146014a1b8212041c50d4faf800246dc3fa8951000248b47d78ab5242e40b402b90231d4a48643dc810524b640ce0f7819aa05b17647ff5015956e041c4e64f0983de065a3facf090fea000481690151e123d02816d13f1e8e019c8a685cd1e95405634f856e9e131fd44a88001245a405481980cf1f72015c816835b24aa1a7c22d8165052a098c784807d1fee1d162a181ef0e894956000922d24a9002e00580b0a02b48b480a8000a4bf01f440950238a6e150c811481383de204a3fac7f50001495e2a486890ad93ece34c856e9f5f3eac02c8faf1f6606944175255a00e0d6c8025249972e043c5b452478a9219f49455245845a03a291dd00b034a3fd291bc4df23d9002e91a800aa3b31004401c479078d1fd640180670fea476480b8371206d48b6033919ea41b019c3fa5025896a05727c1c3a70115364e6c88d9309052546000806505060044015803f1f060484092814704c625448128f3ea26745dc19b4f3f86723cfc8998ea50a861ee492d82130335409690c9024a3c70ecc8f6502580b63c147fb91f700fa02bc3a1923522ee1ed48f684df06852546141801100ca04840a3812512a21fd401f9024a3b7148c2b550259e863c2c03e82631ff2401c02c81ef04f202b481292350a8248327c1c06512a21fd4000880320660004813835b2039254600091b700ca0a0c0088121028e478c000803f23b60104015895112a62ad490b805b24323c147fb8f831ffe01f480f80ed0e261e9a915cab907ae2aca90cc05b1d4a1ed491a81ef0169485e81181a51ff1476e03291daa41b1dc40cd51f79e0a0ecc7fb51e380ca467a8edd19f202b40548118371202547661bd836f203147563cc8316a39b1fe48e2d1770e6d46de2ec8f46a2cf01640f78537032d45362a78354a27f3d1c1b28f42a27b059422d51339d4a449692e8f86a06b4494192503389b240c634c845aa05b40b422d8699204d40b626c9026a053148c2b3501f8766478a80ac36506b64062402c8051d4920be752854303de2012412d15f0cb9207e8af8156903b44bc3eb481b8a8e464a409c0b1246e065a402c7b924b6065a401c80320420d6c80b480386de0d8c80947458e8a066a3ffc26302451fd62a5835486af0da41ab47f3809e4b1a3f8c05324dd1fbe03092968fcf0ca492247e582d646da2cbc6af0b2d1f6e35991da8fb3126440146c38d5e1b0a0c0c16b030105fe0b5817e866b0c9c19a4337864e0cda19ec3270679066e0b6819a832b05b40ca434586520d120cbc16d032d1b6635886d88dbf1ac436f46db8d621b6a36bc6b10dad1f5e357913c8fab1abc8b346bf8d5e1afa1a0c32906810d1e19483468d831abc36046dd8d621b723d2c37520591d863d287608eaf1e943ab477b8fce1dea3e1c7e70fc91e5e3f387c28e971f9c3a547218f2e1c8239cc7970e711c763ed871c8f6f1f6c3db47c1900a1f023dec8050f791eee40d87ba8f0f206c3c3471b904a1c6a152c82505491efe41287be8f0320bc3c04789905e1e22112c7ff04491f2640987c88e7b207c39e4713903a1c4a2a2c7f50a8913be3f984ee8fa71fc427747918fde13ba232c7d908c91e063e984648ef71f5c232471b8faa1192152c791054908963c08224836f1dec0db400b8e36002a389c71300151c7638e800a8e431c8400550098a0616a27fdc54f069d3ec602d925e9f0f018493b4f4586d64a4a130c32f04c13c3635b92169d4b018490647fd86624712368c6b30da11ea635a91cc86a301b41a8476b80da1daa074c13b01d1178e35b85e2838705d40e146e98d6a1ba2376c6b50dd91bbe35a86ee87570cc41d5419182e606420c7c173031d062e0b9818a831b05cc0c645838d72160a367c6b30d9d1b3635986cc8d971acc3654355865e0d52118c177046106260b9818882bb04e40ae46d38d661b4a3bac2db22651db62a892be884f0c348ea44098d6a47621a9c49d22990ce602d80611e7d079615c82b304f90006000901f0672016c752400387d610a2000c0030eea0004334842720520e343fe40019ff610240d2840900060d4c80a838d20520d647fd853702da47743fc87f7103e20743d4876d03ca000401c81971e1a07bc0618f4486a70cbc001877500ca40d41a94ea5a4763d123fec42124ad109e3ba84090cde19c480490332062109c2a882792455079619d8408833314dc0b68ea50331077e0ef82ab03c91dd67d884091ff605b402e8f872052069489f922d0eea1e5c3fe8409034a0ce429b901523ba19bc8199035259944fe204805d034a3e1c814853702da098c134903324763d140f781970eea1e5c3fe840924ce495281ad2d308113e1e02e8f86a05f019c8ce502d80760cea7c3c00306721024967838d0f27019c218c54f23390ce6204901f0f2649ac93186690812402419c90290cde19c48199031206a09e42ef9218867349ac931900924923e1c9238409203e14d41948431206619ac81a9031202a00ec7fd81a50b9e47dc817881d0f4e0ce42ea83ad227e40b2941c5770b4d10c6804926b24c619a4204842304f219842e78430a4c349841a1526ba03e10243c98fb11ff6407c20481a5252e49ac81952638812) (q (ReplayFast.packedGroup 6 0x7fc191871105561b4a967c72f0b8a1fca95fc76b20da205c77b819f034e40fc85392f12215205627e88148ed71dac8535271805e0ddc39b5267808e06323b5cfa9102e3bdc96788171dee04a4933910b102e3bdc83681a70ed614dc93890e30a76153c7f6806d084246123b5c8171dee14ec1bf836d21f6438c2a7876b2569499e40b8ef7005e41b47bc804f261a40fc0cf92bf21c6150c78487732486499c03a530d8a4e14ec2a388171dee00bc8368f79009e068c95f812f21c644142a1869f0fe215b4985c77306b24aca984c04925e14c1e2908ff6a60b011c06b53038d2a47d2980c525102e3bdc1ac83770ace1a4c88252ff809209442d852fd809214b412a818ea5f714d40d791fca5f3145494c52f78a264b728e2d1c50e614bd63cd8316a5e700b496dc04f00e944461d691ec8a77444429d85cf2215493e40b8ef702524b6a409c24b01f114ee40988171dee493c871853b06ce4bca29dd0d12222493c871853b102e3bdc7fc803323f94bce06690faa49f205c77b924f00a641b2927c813258e43ec40b8ef725e6493c01990d0a5e7205c77b837321a1493e8888ff9102e3bdc03a872f0b8a41b429ec53d249d204e88888171dee3de402781f310261d04058807d1e5e034c2e890fa9027429c97988171dee013c7fc91110e5e1d8c03a92f51e5e01f497b8fa9257e438c29d881320d94bde97a8f2f06b2205c77b90d106c20ddc871910507fa445428e929922e240fc00692f0a5eb434440b8ef706e6034c87d52f3902e3bdc0158031005e40fc7d492f18a4e4bbe125818ea5db14943468566a5d701b48b852e9875a4b9e29091eca58f152c96352d78a7a00b496b51e38a42478a972c53b25c700b48fe4583874a160a970c22704fd4b7e88a851d25bb1cdc3d7873900e94b6e0a98feca5b301ac8b852d783f64b5603a9205032d4b4e29d91fca59f04bc88252cd8d3e0e442b752c7870e0982962c54b0d3e0e2c2b652bf902e3bdc094812f1fda48cc88252b582523fb2957c8171dee04a4853824b1f5149ae40b8ef724cf0d848684ff9902e3bdc0d1906c902f033c9338f2f1ff23fb4868832700720ecc40b80c91ef201f402b926b00ce438c836835b24c549ae7fc8fed1e5e1eb403d8fa90086036c81f816b039648fe389873b012d205e40b839724d53fe640b923f07260e5c7fc523f9e5e43441418043207e077c91f81cb24ce0f441d983c914e14a9e02c925ea53300dc0e5817ca52f0e5c0218282868f102c1a352778a5a063a787c227061209fa40bc8171e1e0e2493b8ff8a52b13c48ce4f0f902e019c787903f2517010c03d5277a05a205a937c0a30791205e067928b1e1e40fc0218f2f102e063c171926e902f4414871929522160da429a92771e1e40fc021852d21a2445401c924d0f4e47a440b82831fd949be9459151220a438c94a910b06d249dc836926f034a07bc5415295a1c6441494a835d21a14a569378f0f207e149c93b90e3019e3cbc03e8f4722224a4e2a3856aa5173c3c81f804301aa43ec2ec910b250b149c0c65277a4ce438c787903f00860f441cc852720da063c85390d106b23c3c81f91c7049644547d4851d00761cdc3d391e91d4949be0648f78a4d717648854f0fa1a200f42909105019203540678f7921f63cbc1b781cb076601f4787526781aa43ea930c0610a86493a91fc19d20d93fe67fc910aa3ef14840be916f0e6d45f615981e0a05b019c91f4fff808606227fcc5d921f53fde01e8736879f14dc0d3819687930f2423583ce903f1b8440f48058a8601840f888049f6300ec19b4fab861609fa1fbc3fb07ed205e02f88169e9b17e42864f4b86020c927a4c4bf0e361f7a7a3c05b1f6207cc9574f0b8bb20002782c22704ad3bfe1178f0c816b070428640b3816a0014059482589f6169a0d8c1b1000217642eb85d11e8e3d247a68f4b242e1a6c7a047ff8a9a20920d8c1b106b20004785805b0ffe3bfc7fe83971ffe14d478283429dff00043ff8f0b00b606c41ac8eff1f56103c1a08f058f661ed439e9235019e3c1279fc60f07fd3c167fb8f0523ee01f401c8097041e02c277fc35900ca033c782805b1fee47dc01c8f3f066e13ac93047ff9e16016c0d883591d4a1ee492d854303de066c3da9235016a0414785805b03620d6475287b924b6150c0f787b5246a02c403e8eff0ffe02d2785c1b100023c2c7fc838f2059404e28c807d0072073c787c09722fa47b2785c00103623c3c809835924c6033c785526383de01649314f0f86b20e3c06785d903de016480c8f0f24c701f401c83b301621d0c8bb873d23da025c26f82191025495625b8166a43345748fa47ff828e1ffc0cd52178a8e4a1a8dbc30d058945368af8666a067093c3488296a0471d3c88e501f80ca4882803c54f23093d0e12783fe9e7f0c9c03e83b31e7e3d0a7d7c7810e993d0e3d383369e7f1d0438980af01b24ad279ac4930801055e2ef867b02ad254624a83c48feb45dc19d477781ea03a23a5c039203d06c60d88faf241a3d0c4a88f350fea2ad479f826302120874811815f186d06c67d785530fea254403890070652016c8198fab156a033c782807d03621ddc3a5914d015e1d0c91a87b506860d04275840f02021c6401a8136a29b01f402d810706821ed491a8213016140ce4a887f5200e453490c8ea50f72) (ReplayFast.packedGroup 6 0x3c46a44fa988de11f42034da1839e01c49e282ad057e07849e493af27a214947d48da0a7a31204156846f0da629e42c683cd14e14f269d382ad057e0784240846f08fa012429383cd27924e7420353c9839e36946e281a32791404e1db90128efb468c3be53cf999e010c6c753cb872249029e2c2ad057e07849e285cb27954f362529370a7974e84240846f1a36367c1e68e03076e29c40ce8dbaa7930edc53853c7876e0cf29e2d3a7055a0afc0f0848108de010c1e685cb1c06346c67383b7039e29c40d18dbaa787173c72d53c1819a08129d0d3c12742345a9e0c1cb039e366a9dfd3bf03e607bc6dd53bf890211dc237847d1a5207c46a053bd827a04e406053b79b5207bc69853b1833a00029d3d3a7055a0afc0f0813b027a4ec40e681cf276e33f29ddc5d71a1d479615f82b523c94ee609e81390182079c96a53b7831a05cc27b8028a7630ab415f81e127614ed61788316a7674ecc1da83b11a114ece68783b71be14ec609d813d116222b401453afa75e06740d48cc6a75f361c0d18cc4a75b4eb40d581a51b0d4eb66cb819d1b694eae2e093a9819a07fa9d3c2ad057e078409d813d1a2e4e9c01481731b36072c45653a7855a0afc0f08db91a2e04f409c832f1bfe387401c854300c24ea46cd81cb0a4206740be93a70ec54ea627b818ca74f1714784819724da34fa9d2c5d51a254e8e2ea8dfaa743073467e539f820e052a3edc49b05ca1f6a9cec24d03154e6e04a8144a73314a41ff53978912452436053958d724e4e2be8482a72305d40ff538f89164c3a9c6c60f08094e2e089811900514e2625186b109161c6a9c3c3eb08654e161f5844908014e0e0df8204a7030cc41e2537f8c02184c286537d89464afc9bdd1bf097d4de625084a318ad4dde1d1839b0a96461295fc2f9257d4dd68ba84bea6e745d42605371829e4dbe8c684bea6db42fc771836121ad4dae2bc83aaa6d30c449b3c647040f12c43764203840e0acc10153658e5a11929b1c3110ddd4d861818200a6bf14b40c6535d89121f529adc2e122f14d662da935785fe12ac36e53558ab619e29a9c52b03194c660759318a6a31234360534f849e18629a6c6b10c4e088c90e86da9033189440c877482a31b7c8948150a69702a48cb51618a56062a3c5c2a50f1609aa11dd16104754d26111823aa57f128c95f4597891a165a9a3c2a3038e08ea9a2c6ff26871824367534185e64c862539320a67f0bcc36d47d18fa2105a993c49705ce12bc37a830d22f21bb4377859b264d4ce604f9338a67b06e41888204a67716d436e5339813200a299bc22704b54cd6303932ca66711cc1e5533189564b7a997c40308f20f2a996c2e70dfe125c36747978f2e0ee2995c55b0ced160616a85810d7d4ca63c6875ca64f15348e45325905a1b72991c0bd03fd4c8631286daa63f14ac0c7531d85b612442c286c0a6370fac21553198bca096a98bc0eb04b94c5605181e0a29b15348a65313a252053a988c551069d4c3e07881428b03458411e408983c202242c083aaa61b0ae40ee530387d60ffa980c2b303b90ef623083bc87eb0fd424152ff8c6a1b6a978c10904dd4b7e17c92bf8c4e1b6a95ac0bf04094ace8ae9292a55f19cc3938826a46348c409847d18fa220d293ac551205d1e5e3cb8828a4d714b40c5524f8756120a918c74f0e8d48460ed920d837a169a8d4c0490311445607d861b04fd442e145856ea20b149c0c550e380da467a868c5212531429e293906d8086063281fc38f24193fe62928fa89fdb1cbc8f483429e5f150c0cb4ef7a4064a6240bc03124064be229dc05100e90fee0298074810314ec40b8ef720da014c7fc8081207e00c403a873123460fec79792990a4243427d4c5470d1a15a21fdc0c507f514ee1fd853b06b21dac93590e28ed701ac21840818a76205c77b876b01020d6421890e306da442c2a391b881031dac29d808121c6153c21891850892429c7d492fd222a205c77b906d1fda442c28885371ff2441433885610ff245dc93e90d0a14f1dac04090e30a76153c8c288171dee04bc88284212569020685388171dee46a47d4802f0102442c293906d00a63fe486892df260614ea8d4c08122163fb602492f1214d020685383fb20da150c3b588171dee014c7fc8081255e092c7f68fa9249e49d440b8ef7005e41b40298ff90f634acc3b9408187f641b42a188171dee014c7fc87b11fda02047d4924f025e441490891150d2e0a4c13190d10aae144c8d452119fda41b42a188171dee014c7fc85112422063c91890d104c646a42ab52118a22205c77b854300a63fe429d84f109e643448d49117a422065a040c76b02e60fec02480df25fe063c0c484f70052484c04081e08f63205c77b906d00a63fe40948fa900921ec23b5c8171dee0fec83680531ff20034035806921c63fb43b5910b06da429c95787b1831e143c3d88669052e0c8c88b4f7980660cea3b5c3fb00d23fb40068527255e063a1fdc8171dee41b43b583fb033e4afc024903e87f70fec40b8ef71ef2013c868803300ea1cbc2e2906d1e120fec40b8ef71ef2013c868803300ea1cc48bb84df0e6d43ee03e8195083b02b4085871887f7434440b8ef706c2438c1bb91050a760de4885854706b20dcc87d834f083a4c043b590a70d3e159c26b83fb09e645742e083110dda)))) (q (q (ReplayFast.packedGroup 6 0x173c68d80331ce247fc68548179c821edc0ab85cf102e344467e8d1b006239c46858d0923ff01540d792f6902f173c72087b7035e055c01691ff27d6015440b80750e6245dc97cc33b1b1d47fe0d7848108ee11bc23e91ff1ce2367c40b804f019a35028ffd3e71b29390672085d91a1d39063db81af005a39042ec8e111be23c2e02a92f69c8312042378f0b078e001429587b7005a06bc0ab92f90aee169c97d91ff0e6245dc2ec8df11c8a49343628e40a7e3079c9de52fb8bb238c297cc5d90b9e38f2785c7b7035e055c97d93eb1e164be49f38769248647fa9f6c76b01ad4bee01692faa7d706bc240847708de11f46c993d9102d4f9e0d7881700a636ca9eecd4f25a34f740948d68a3ff00b403a805300a24f746b147b78f6e47162e78ce6a057033466b4f4780fa3d1a3dbd3eb000a33cc667815719b632e41ab85771ce2334c29a8f7919de1edc8158061198d40ae09d81390fce0d146608ceb881604823dbc0390a261ecc3db917723461fec8f683fb25a20eb46628ceb0a5640aa7bcc54d2595360637685bc87f706ac97c43578bb2335a0abc3fb199e00140d78d811a123de42e785d91c0637c47058577238a1cbc8f4881102ae37b42a79185259616f42058e090daa14cc8ff93e482af14d47a2835727de3824703840b02ad4d3e0b9813b08de11f409e93e7239b00a40248400a38b4bcc0668d309ef300b40d787fb248601d40298da89b0310d400286690ce219bc237847d1b8a381c7058d811c110fee21a8005239a19a4338866f1ef206bc1fd4f7988de11f46658ceb19e633bc6c0c5290bbe1b149a7840087f700148e6866f006647147bc87a723d2173c9f683fb1b0236ac21e93ee9b0336042a785511cf94fb600291cd0b9e19bc298853527d94716019851323894fbe02a8344a39b47340d785131ef245dc3fc85cf23ba4f94913853127db14dc6d58d819b7e46f46c092cb025a35e26c0c12d1b01473665c91cd27d7069466351cda39a14dc66351cd8072144c8e68560a7d303541cc53e7865e0e7a7a1c13b08de11f47a180f8a7cb14cc3378560a7c713ec2d553dd827604e42108120a7ab060c0ed53cf89b20c8c0b353a1a4824e829e5c3c70b554a7e09d813d253d4f161ef856aa7871a341ff53b3840203029d3c07522661cc29d2c5230722159a9d0c6990d9d39b609d81390241208e29684068303208c8f64005a74e0ab415f81e1000a37fc0c08ce300864e84736807901aa387471c835b164139b600293a70302338c7368079086139b60028e6d278600149d3818119c6010c6cd8dff1a2e4ecc01592c127494ece0ce8db8a74b43443b491a523c6356e06a8e388303001415682bf03c24e9c6ff8d17005606046cd80491ab6396c0d78379274a4f546dc53a5800a0ab415f81e1274e37fc0158d170302366c0248d5b1cb60de40d785131a7e47149794e71870a10c26adcdff1ce2356c1ac836122e23872738c1a31b71356e6ff81811b36149c6ad93a50e6245dc9268e71273a37629d2c12f025201d47268d7700aa48cc70e4181835243443b49243274a396c0c08e1d00aa0d8403a53a5835243443b4924306f201d40298db8830306a48688769234a490c96092f323c634fc9638e38800b4e9c0c0800508fa11bc2afc041080100169d393c5000a4e942af83b7199d157e00293c5274e0ab415f81e1274a06042af843119a6336c0e793b3199d4eee03e8096a7671204237835d079a2c7a2afc359274e4f1400293a51aaa033465e9013199d060615682bf03c24e9c9e280050302157c6aac5d719ad157e00282ad057e07849d393c503024e940e7802b0abe14641db80cd197a01f404b873f0f560cf22afc2ad057e07849d393c5000a333c0c0d3a5090211bc1e68181279e03540e793b314e206ac03c93cb1bf506062378481079a01040e78519076e06042af85d71aa9157e1db846f09020f341c98431163e35441af93bb1ab1060603c93cb163e010c0208fa9005629c40788af7067a183c3d78b310e46157c0c08d96a79701049ddcfa90a8e49029d2ccb90082175468985471f52146c1cb92408a3711bc23e8400800b00149d280050a36342c8d080052775146e00293c5274e1754689854727c2146c1b08d088a3700ac2ea8d1300aa01d4398917723464f2c67e851b27b94f2e01580491a1233ec28c91ed24e249349d98d112796347a9f0c1a31a014f769d0817d19f94e8e02a8d01034636862a193b8800b4f149d3802b000a36849d1805527ba175469d8db50346150c9dc93df86c237ea9eec5d51bf60d8480953a3a746175470c53a38a9e46741ac93a3019a4f729d1d01327454f762ea8d3a9b4336840028071278a4e9c01580d70bae38d470881af0ed60d646d793d580a614dc9dc53c786b20dfc3b58e189b43120423783cb000a073c03882ad057e078419f93c71b420d9c1ce8b1ea78f0ed46d0c5d51c6900169e293a70056368428d81a927aa001402a8ef706c21d9e1b38df0800b01c4015800506b2035c3b593c6800b06a428d92990ece1cfc0e78ef7000a4ecc04b53d59b4206a428d93a7005646849ea8ef727b701549ecc0531b554f561ac93c706c20dac9ea8df6a7af1a6c6e853d588de12041e68e0b09aa0f929e3c1a90a364a643b491a500564f1a9e9c6991c594f1e9e38deca7a338541bb8deca793) (ReplayFast.packedGroup 6 0x17e42f186810d9d2236016832f027604f4446817300520124785805300ea1cc439791770b8a14f471e8e031aba0ecc7d84f0b911a04f409d832f02e600a40248e499a8e04a40978d63246636ca446c02d111a36bc6d48d8721a235668b791e2911b00b402980750e621cbc8d185c50a7a367c8688e028f6f36bc6d48d870766072c58f47338a36055c6898cdf1c6a36d46fd8053034600b41d9837300ea1cc439791770b8a47b426f87f1032e4fc469d451b82ae1ccc28d8d131cbe337c3db888d1b6a068c029853d0ede1dcc8d192430ff634ec6ac929f009237ec6758d969ab34aec979488d82ae146c66f87b70e661fec3bf8d131a76397c6ac8dfb1b6a0c9c03e804f005a05b496b853d06ee1dbc724871906a2036c6b947b782ae146c70c81570a36337c3998e5f1a2637ec1b08f47019a34ea28dc733000a0afc1568523111a076c7d98cb90a36462c6698ce7057e0ad42b583591e8e1edc65e451ba53e012428d83911e1615ba7d9c2bf000a148c39982b5019a08147d991c5072215ac9df854b1506068c8f051c5819a0afc39982b5040a04f409d82ad111a076c0b9846f08fa47148e651e19a0236ec6d58f471a5147169df88daa3170e1c2b54fb3800a148c1ac8fb31ce2152c2b54fb3800a0d6429192cd0ad6152c6e483611b89360629182ad08de15ac2b784fb0d261a6436785a691ab00b40198d08911b1ccc15f82b52782462c6c093bd0e6622341ef8fb3277e23527d9c1a3275e15bc882828d1b492356002888d1b020f7c1f091a111aa47147d9869f23c24e94025929e9f670ab415a8fb2a3c311dc09c869f22164e9422d918f0a924e1a8e2ce711505235609d847d027a05cc8e28e7111aa00a40249186a38b0ab415a92cd1f673ecc192518b9b0204e41f081669def462c2d44d8188de360423e8ef71e8b0e441ff4ef79b02001429185ab0b5a11bc27d847d0ace39b41ff4d81819a001429185ab09f622346c081a30ad21a546d24d81857e1ccc15a8205000a16b436285230b5613ec1568569277e1a54533832504362a02446c733000a148c65c888d0b5a16a427d93c49997478404b488d999e148c237847d111a332c9ce9309080d22366738523111a3314298854b198e4ebc66981f100c243443d18196911b0ab42378ccb0ad21a6c34a86ce8e6700142bb87331b022232738d3d106d60d846fb4e6d855a11bc9d04e25806200b467e4d818a464a3c2d48547055a11dc15a846f0b7a0f7c2b386f30d9e19f43764ceb83524342446c0050e66055c6898cdf1bf600b43bf888d1b2e14846758ef700a636d2675c35906c210c470c488d99be14ac712852b251e1dfc6da83df00a610c403a8e190e5e03342a187e78b8a1fc469d4733800a055c15f82ad03b622346c08d130efe07142958e250e6600b43f3854d259639a23f3ce490a5605cc2bb8477056a0aec23e8e650fce3864197854f086214342de85e30dda1b141ef85a68fcf01548fd8f448e6700b47388e1900aa1ccc298929f009236d46ac81a3025201d46b9872f1cda47a420593ee8e6739c470c802d0e6639943bf853f00aa04ec09c80750e5e47a43f393ef19d635ca399ce711c3247143bf8733062a39a437084d50e1d1dfe0d18db48e6701540168075251a1ccc0f3877f043d47163458dd49b03001415682bf03b6151c6c0926d238a1a1c9d2526d8a8e0014295857708ee0ad48ff86ed24da1a649d2526d8a8e4f5c2b451ff8a8e16f26c0c547000a15dc15682bf03b611dc15a8435238a47fc6c0847d086a11bc9e151ff88ee151c2958577056a04e42b383df0b4e16f437686f50dee059a8e2c547000a0ab415f81db0a5615a4237847d0cfa0ffa320c6410b7922360ab8005055a0afc0ed813d027605cc237847d19be47148e691a1002a471466d8cd30a8e14ac23b847d0ad2063c8ff8cef08521034446821d12720a3466551ff8d12332a8e2c5471e164e92712c359086238946698ccf19be0d742a3856719b63c2e34c8cf29c4b0d64712836106ee386470a854727a6159a712c3591bda37ec1b585470ace37dc34c8e0a82af055c7128f0b06b210c48e2838106f20db48ff51c599a60d7c6674f0b9c4a055c1ac8f0b19ae0d949f68cd29e17055c712835906fe0db49f68e109c8339041bc837f1be1390666b8371199d38960ab91c506f234462e78e028ff70afc15a87b7827a04e49d9415782ae1edc0d78e411a2200b43fd8e25102e0cee02a80750e6245dc2e7833b1c0538963fd81571c82389415f82b5027a04e41c2820101824efc5c14e258b9e393a40bc5cf1c411fee0ab8e41102e3c2c8ff87b71a2200b4002852b035e49b497b8e710ff614c46d58053277201d49678d328ff7144c2bb802d259638a429992fb0e62490c8bb87fb23da15841d6866b0b4e1b1471252fb805a4f6403a52f782ae205c78585531c2a4d3c218526d8aee14ac0b98477056a49b470a832f0a9e14348c285bd0c9e1bb2936ce711c5947fe6fb8e711bd93c2e00285770f6e055c72088171a2200b429581af0a6a015403a87310e5e1ccc921873d23d21dfc3fd93ef08163c2c6fb91ff0a22381c705813d0272135434786c50b52169c38881c5075a0c549dd821f24da34c28ffc535027604e42b086691c16207c70487e7024235a2785c7b702ae390468881af005a3c2a688cd111a12)) (q (ReplayFast.packedGroup 6 0x2b4274810b0e2547f605e8156a3f712ac0a751e380c600128f0c367278d471671e853d1b5d45c66bc812d1c9d44ce24882db0d8140ae0d18dc09afb043c31a8d7c9f6744b418b4e7986f20e046fb4d5589221b02679c1a3035e36d265cc75710561b023dac4ab266244a48e9474589ae059a058c0b1197a1d140668d5519c51d163da8157016232f40358cc700d20afc15a85231972339c10081f10e8a33cc736c5490d0215a265cc7b502ae02c465c8cbc9b7f4b2c8e44da18a92364e34485689973151c65c4d598a464a4a65cc577017a17023dac0b1197a337c2ec902a8e8b33046638cd308ee0ad415d847d19de0a14219841304d22daa058c1570162334c15a80a9057e07fc036847708fa1d142a58cb919c6035c1c385cb19ce33cc2e085c3069e13cc37087b50acd32e60588cd30e8a152c15a80a9057e07fc65c8387251a3eca65cc7450a4602c4669854b02ae01b42b3854b08ee11f41a78cf30d021ed634c842c8e8b02c466982b501520afc0ff8cdf0baa338c2e78ce7068f153c94640b1867e32e403e80a902ae013409c8cc700de07bc2a187450162098c91a81230f6a0d1a6a8c6470851204e09d802f1c4a204c67d4d478256351a3a5c03d0a421d2c8684d2789b61b3a4b4c50509ee0f7c2d54157867203540ab48d98496101a3a5d16f23d914fe0e580008673236415f8d510a7e001415a81ff12d20ce49df87330f6e299c1fd8769234a1d2c9db4a679a7607bc6da47b79b0e07bc69347338aee49ca19cc969056a0afc0ff82ad1aa2076c19c889b012a479c46b43398a7e25a415a82bf03fe0ce41568d5103b61ccc1ac87b7275a299c0e58d8f06e2365a3dbc48108ee11bc23e8a8522e2364a399c53f12d20ad415f81ff06720ab46a881db02ae120409d847708de11f409e83c70e6600a46ac93ad0f6e0e3c6c9cd931b551ede9d6848108ee11bc23e91710f6e364e0ce8d929ab301e45414969856a0afc0ff8d5112d133f637986ce8673354415f82b511b207fc19c89699a0233dc67e819d03de2a1219cc2b5057e23640ff84811ab20ab46a881db0a7e055c2378dbf078e36841d989690672072c03c8b1e8673361c19c8d270a8601f40f792b092d304ec09e8969005136fe1ad8da19b1e34c46d481cb03de2baa6acc505055a0afc6a881db000a13dc8e24d5182ae001415f813b056a04f40b98043253e00a446c81ff11b64a349df4d0f83de236a46cc0c902ad1cce19781571a1637b41d980c9065e36ac15f82b503fe34cc0f788d88a7f055c09d813d0a7e3844197873302e6010c01447339b5e343c0ab82bf055a0ad40ed80010396067406481ff1a6e07bc533453f9b5e055c237847d0a7e1ccc0d2819d1c6a00046e6877fa612471c20347339a1e150c030813d0272030492f8d368a7f0afc15a851b819207fa0abc2bf056a04f409c851b1aa2146c29f8cd702ae068c6d741579ab200142bb81570a361ccc3bf85470b8214fc66b8e1100aa235415f82b503fe36846d74d598a361ccc29f8e1119ae0d846f84d1f83464a2229fcd1f11aa347c399853f1a160d9c28d93a301ad14fe0ab851b0e661dfc29f83b3075a001429185d11c06382c2bb85470b7a169c37992169a3f14fc65c83b3199d14fe00281570a361ccc3bf848108de14fc1e38d1f19a6333c1ad8c5d073633cc34c92169aa34ecc06b4d098a46342229fc7330a7e0d9c1b98dec9a1315dc2a385a90f9339b42b3453f8e6614fc68593e100aa235468480750e6245dc6ac91ec8a7f055c28d87330efe001424082bf055a11bc016853f02f206a467581db078e37b493f92e51c0514fe28d81570e661dfc0028481057e0ab423b846f08fa14fc0ed8d93275e4b946cf91e724fd14fe73c851b0e66120423783c70a7e04f409d81730f9229c444280290092060c6a880f115291f260d18daa8a7f120428d846f078e39e401687330a7e1ecc3da873d0f924eec09e813b02e604e41ed848b1656317451e896d073612940148435097e060c9b887df17a60a643a7930e8a7f146c0ab87330efe015401691330a7e3a941a192371b5114fe98480550f5e1ce403a81a3027604e46a38129025e358c6d992a5024236fc205853f27dd44ce02a802d226647360d18da4a2674e9c6e24e79805a146c00281570e661dfc291848108de07140e591330e621cbc8bb91e9239a0f1c93f85d11c063774926939d1cf14736240847708de11f46c98ea51b0d44ce39993db005a086403a477f9a26337c71a8e19005a0d9c02a91cd1bf644cc398877f00e947361d98dfa9ab3137c8fe4ceb86e6356467551c5a3ce16aa785cf0b1bee0dcc7184f0b86ee0df46f8488d83b616b2399c7330a960cbc09d846f08fa04f4446817300520124785838b080122360028733111a15dc28d852309020afc156846f03b64f2a446c88d0a363ece66b8d1f8ba2339a446c0050e66148c44681a3275e369498492c51a8e04bc6d9488d8a361ccc2a580050a460cbc24082bf055a11bc4468d0100a63ecc1e388d51a1201d4398872f22ee171429e8d1b0aee16ac2d381db02e649342868d1f0bf2485a8c5c075240a14f27d9c88d0a36343c1b98d08911b1ccc960888c9f6336bc1b98da89e17476c002488d8a361ccc2a580050a460cbc24082bf055a11bc15d847d078e22342bb85ab0b4e076c0b9850d242e) (q (ReplayFast.packedGroup 6 0x1ede19d8db50e2e014c6fd803300ea1cc48bb85210e6d1d966fd852100661c5c09e80751a1e1cc40e291772222029a19dc55702160cec01980310ec90cee2ec833b0aae042c3db87f50e2e013403580751b524b3c69847b78bb20cec2ab871702160afc15a813d19e60034026806b03fe1fcc1e18347014e07140ec80751a1e1edc68947f38fe636ba679c5d90676155c08587f58fea34dc6d7805319e534de15f82b5068e031c0ff4cf38a6e33ca3f9cd370f621fca679c71702160afc15a8347277207fa3fac5d90aae1c5c67993bf0fea013c03a8d138e5e17141e78dc899e702a43fac5cf090211dc237847d1a82031c71e476599c6363a19dc55706761d94015803300621764085813d19ee029c0ec8d8e8ecb17643fa871702161d9402a80750e6245dc67983ad1c9a33da679c71700aa01d439891a322ee042c09e80a7038a07643f292f88ecb1c5c085813d1c220f0c06380a71a6607140ec804f1b2201d43b287e4902f013c0628d328feb042c2bb809f0142011c02287170fea1cc49ed80748feb1c5c08591a30fea353c6c7851502fe16ac11b85291c0d0cee67988170e2e0cea688c1c5014d33de1e18df099e700cc688481383b2029a3f7c053001a00ac9dc455799ee372438b881319ee33cc6ff8d130aae00b470e455782ae013438b80750e5e17141e781f102ae013438b853700ea1cbc2e2855704c647a415a806908ee38846bc91710fde0d1473e840b1bba1a2c33092030ddd344e0ab804d1a2636d472f802d231533de40980cd021615dc0ab881300d233cc38b8cf723fa35ac70c8db51ae61fbc69f8e649ad733cc4098cf702ae013438b8d6b0ee6490c46a80749ad71c5c679881319ee47f4085857702ae01a469f8d6f1b5635ac91e8e289adf055c40980690e2e17646d78d6f0fde390a67bd1e11c6a0db4708481399e6204c67b8e189bb3375471c91c89bab11dc15a82bb08fa178c36286ec99ef34cc38b8d0b1bb24bcc39785c522ce36aa409c157009a003438b8dd506da14d4971853506da1c5c67b8fed10263412726c51323d937560ab804d0e2e344c69d802d1baa01d439785c51b6a150c3f84e398aee1b842df4e1d8b9e346a6ffcdd51c3237661bc8dec9bab0db49ef4dc99b6a173c6dd4db980d6035a409c07525e6204a6d9d1830d8133ce0858157056a01ac15f81ff0e2e33cc1a393be9b37153c2e04cf3856a055c03582bf03fe2a1238bc10b1b3633cc6cd87170162337c67181ab1989366e6cd8ce30e2e02c48e68db3240640aa6d9cd9b0a46338c0ab800d031e1c5c05891cd049a4c2423e846f0805338e0238ce29b371c5c9d74d938a46361e34d85689aef1964142471f8e3e4ada349c3910d2615ba696cd2d1b6a067c6cb4d2d834e06b46c34ce38a5607640c647178e2e019419c47179aee1c5c6718d9301aa0e5c3d6806300ce37346968da51b9237141ad8e749b2701046718d4700f6018c03380d51ba237346968da51b920d8c73a4d4780ee0ce238bcd7719c6351c6c980d5072e01ec0318067019e35246e68d2d1b4a37246828dc506b61c5c6b24d9399c635946a4812b1ba135de6bb8ce31ba935de67181a51b49358606181569ab749244fd4ce388de11f4671833900ca358c0d2819d1ae61dfc6b04ce399c6351e006803f02ad345e09d813d0a0a141c0144ce39a2e035407d8477056a0aec23e833900c6019c9d6852319c60e5c34f9257050a10cc89e829499c703ec23b847d08563d0c671819d03610ce606a80cf0671345e2958d17031d34fe2a685c09a2f092c8e38fa899c7351c6d94aeb86b21cda086c05500664b72085cdff1b262bac0268db91ab6338c01981a3021638742a18d9b021a38e407d80cd00dd042e6dc8d5b19c6068c0198d9315d601340868e3900d601b469f8d7703de01d439780d3021601f468b4d9b9aee01a469f87b10fe1364e6ad8ce306f20d8401983771cb638747268dd91b3614845758db91b36067c0368d7700d634fc02681ef1b26345c03e929902161d8a6ecc527258a37626adc10d1ab5364e08680d31c712bae0868e39032b034c0ab410d832a366c6ff8521007a0f442378481078a2bac69f810d1a2e478c6718373009e364c96e520382724f3a8f1c2bf055a04f401f81dd014d364e0ca8d9b033e36e2687c521007a20be901817c832b043468b813b027a05cc0238db9032a20bc0148dff065e387403085431a1e030c671803303464ee2687c10d1a2e04f4023813b105e05cc0148db9057e0ad469f81ff1a1d20be6c9882f1aed364e6c981951b7203ec5758e751a7d20be6c98e1d032a36e403480651a7e338c0d1882e9ceb0afc15a80a903de01bc0ff80771705364e02681951b72019c0358ce31a7e37fc01981ef0346176403a8e5b0e5e149c2a585c5032e150473a8d931bb106560ca920500ce478a902c10d1a2e011c0b9813b027a00a419791e39bfe0d6c70e4aeb821a031468b410da40a36e48f18ce30346478c6718aeb1a7e0f440468005005a014c03a872f23d21714398816d090211bc04683cb027201ac0348e1d1aee0ca42a18f87068a043c08689cf011e1c62902d1e3032b06546714ceb805a33aa8f1caeb1a7e02348f14aeb9b7202a41e8848108de02341e582bf055a0ad40f081ff03de2e2c04a8aea832b0dcc6ff410b82da1d042e28197032a) (ReplayFast.packedGroup 6 0x2c438b813908fa01b41a58cc113f6041c5cb447d856a0afc0ff8346816302c4237847d008a10022fec38b0056013c01f871719b6335c1b1833f07362ad2027c38b009d076601581d907170e2c0318d6087170e2c19c806701aa00fc20ec41d1c2a38441b78dec883b10746fb83631be110761ae835b1c610e2e01f871706720afc23b82b508fa04e4033807700ca07fc2158a83202a358c0f78d24857714842fe403f857600fc033833886af028c2d342bb80560aec01f838b19be0e141ab42bb805602c408582bb19c6331215dc02b01620314015810b007e107466f923319820cbc15f82b5057632f43208d0919ce08140f9812719de0a140638cc68c8348cc66080570216333c01e85210e2e07140be8763198e171429e8d5919cd107601580b1083a034c720441d805602c40628cbd057e0ad466381ff03de2e0a01fc02b083a02c4069841d00560d5c01f441d81aa00fc20e85d91c21107638b841d007e035455a835f06ca37c201fc03f0056337c38b82bf056a0ce403181ff14ce2a1220ecd47083917f601e8766883b00fc1ce804f8056034c058403f805600fc1cb839102161c5c02785770a8e10748f245578a8601842e29116883b00ac1cb81d9818a02c201fc10b0a464a4c0858717057e11dc15a82bb08fa080401f800d009a07640318065277e476c2b785490d3e1bc413e8433083907660158717021604f40588ce7198e14f4667804f0ede0f0c8d180a7038a0764662833b807a14840be403f8e2e00ac0858157067600fc3db804e8677042c0ab852300561c5c68b929f0f92169c1e1833a883b04e44e28a8f150e35f453f433b8676055a1a3c13b027a21dc43c80288677033c027ccd319ae339c6678cc706b62012015c02b009e39c4015804f0eca00ac19d8359068e15ba027c071009e055c03580d7067600ac027815700da042c291854b06b2159c23b847d068e1074344842d069d10766e883771b890d1e15682b50d321a7c19281390e89013e062810b06760afc15a81ff102600ac1ac833b25d60cbc9df82b5057e07fc01583590576034c7d88f0b024e0a1402783731ad23824063c26916d1013e6e692031c8900ae015810b0676148c38b82bf02760ad409e87b10fce013c197854b070e4b1c0ff8567068e4efc4688029009a01b406982b5057e07fc9df88cf11a60aec03a87310e5e17143a080c70a7a34046948d631b82107434d827b16c9031e240847708de11f468d8dbb1a8243ec6bc404f8c82042c19d802b0f6237b402787e70e2e055c02680750e5e17142fe8e210a7a36aa027c717021604f41e180c7014e34cc0ec804f0aae36423d8c7b10c82042c3f78ce31b2200ac38b8ded102e155e01880750e6245dc09e8d0f0aae4b9a3d8c7ef018a1ec4029804f1a511ec615a832f00560afc0ff813d027633cc01481731a2e1fbc19d854b0e2e17043d84cf38fde0cec085802b0e2e0afc15a804d00d607fc4098ce30f61235601993a69027152c94647b1902617446f891c500661ec2409c13d1b3e380c0188d0f00ea071439880a722ee4ba23f7c07102ae36e438b864102ae479c026801b003a042c19d85231a1600b403a872f0b8a36ac29e8e210aee151c3f7464186761904016802f1026389467d93091a09204e32080310066204c6c747ef8b7a169c3f7850c9027338c08547e7806200cc09e88d51b1e0f0c40946418fce0cec2a3810b0aee190415f82b50b821fee06281fe8feb007490747ef8aee0ab423787ee8c83042c19d802b0fce17f60ab801b0a46151c00e85770a1a0aec23e92170c82178c2fe85f9031e481c2d446418036148c2a3801d0aee1904286441d80fa10723f3c7171a3e1f9a3b3d1ed22de05f22abc3ad1a210296062815680571d9c2ab800d02ae004c00a810b0676148c38b80a51b5236ac1b0802b0fcf4b4c6dd47678aae003419d87170216014c3b38e710fce1fec9df87f50e5e171429e81970a8638823fac02b00e91fc623b82b50dea1bba3f3c00d02ae004c00a852301491d9e2ab800d02ae004c00a810b0676148c38b87670fce02962bb85470a1a02942bb8013002a0ab423785bd0fdf36fc6ea47e78056014c03a872f0b8a47a429e8ea51c411ede006815707860e446c04767801a055c1ac8765078636023b2c76506c20dcc70847658ece37b22abc00d02ae0cec08587b70eca49e4029854b008e0114015800d02161c5c78585570fce351403a8d0f0e621cbc0e291770b8a4b9c29e83ad24fe35723f3cf0b00a6011c0158717021601d4398872f22ee171429e87e724e247b46ca8e4f075a343c0e2927e8fcf011c38b810b09be14840cb8d9f03ce004c00a8523055a11bc2bb850d0b7e3764052c5a7014a16a22abc5571a9d1ede19d800d02ae011472447658a960e1c8ed4557825e4b446fb433b80e2042c2ab833b0eca0db41bf83791c8239e467b8ded0f6e003402293dc8f6f1c5c085813d014e36a406381c503b214dc6988d8f0fe200c43d187e48ecb0cec2ab8dfb06e6034c71a433b8e2e0cec6fd80331b6a1edc70c87650a86014c03a87ef0fce1cba3b2c33b1b6a014c2ab810b0eca338c6cb47b7867636d402985571bf600cc38b810b027a1edc006806b0eca34ec03a8d970e621cbc0ec91770b8a029c78483ad246d1ede197833b0aae04ec09e87b71b2e1fce0b980470051))))) (q (q (q (ReplayFast.packedGroup 6 0x1432361c49105b61b0c3d8533383c207740239276a66306ac0d48ec2a65f0ccc1ff525f808e011412b45f7a402331a2f8d25f0f3113862fb84e10be135e62dc8d78a633045c139531785ca49e4369531384b6012412c530f89560bfc0a6530d85ca185424d86d2a3f70bfc8fd530781ee461a980c499079a11e420352ff89fa15a2896c317225a39f297dc47102b94be62f29316a5ef149c292825ca5e704240828a52a5e316cc05482028a07140c27d8662a5d311241f59186a447045c91152e78a5216a20c3c18704b94b9641b86dca5c71b8413e52dda44601a410152d789621bc2969d32904d54b469ab82ff09564c4a967c25725120632965d15d03194b1e29585a88dbf18d436f463f8d7218fa962c3eb08924b0624c83fea577148c2b491c189f616a2132c82d23821ac417b912b105a47ec13280a90f1e06cc10252b7822e044401452b1893248da132c2f9095632f4132814c9b6b1adc6da4cfd85ca182467e51a78932469a938d2710f394ab624e86d10b324792952c62b25e14a7e3ae929b8e9204ca747c30b1d1d25ce4b989750051499e944926704ad4a3e41086c09c7b12ac17f912b105a38f2944c2570a5a096a93ec30b04f9351e1138d46a4f309642958dd8a4e71d74938c749026149b641a875f1025497e4168cbca49301a408f426d85ea20b43c4826d0f1d48de2259130a46b12cc0ae5231a26a1dd2907c4b302360572903c5510cbd481617a82fd18551b0e3ab86c2a40711ec2368400a3fb12d48a251118a8e44428fbc779062d479635987e7081212d42a68e48a3c74c0419251e18d660b8c6c881dd08de0934369513d85c608fc89e51db89fe14142de51cd85c6184c2d086cca38b06bc0d19048a38316cc9ab51b385b644da8c5c4091b021a143884e4185fe12ac7209356a3073bd40d58eaaa2e315dc6c8516f86be3b5a7a1c2ff1e85459e75c81a51de9450e113827a9ceb0b6c73a4fed811a3fb2714c2db092238a274cc12b1d311b0e41586c2a27b07541625129905a299a88bc065023d44568fa85692223152437850fb8ad247d42a486eaa05712a417f8a67021e3902812c2db246244da121c24305893fb639587b09f63089c324827c9f5701940924f43837207fc2b880a90b663d0c8fd47b7830a1eda7d4c5470b7d3d46075825e9e8744a49ab4dc586223712797c6490fcd3c2e2538d129e130c3c89c4e8f8c9a046c13f4e8b820a09ba73ec4ab23a5123624683b50d8134ce113860d1a6539e617683169ceb44dc3ba8dbb81d636ea36cc0eb0db1399624c932e9cbf0b3c35f4e5b8cb21bc236cc08d027d09b613686d89a67089c89d83090d7234ca698c2e31a62095a6e2c5bb0b723712727c52b04bd39268a291c89c870c442dd8200906f358441b4e41a252053271eccbd222a053271cc1771b9938d69ab934b23f538a6360915b0f61389623393329c431ae40de82c48c1b0b8c0c2860d04b10a8e110878e84db0a8c0fb826c9c3b04ec11491389c33124416d814322b61dd270ad12d029138462f286749c1312641e24e0785e23ecc4094e0389e24ab26ffc109026537ee15c82ab057e02d26fbc2b9055609626f6cc21020e288a6eec22b0bc51c7e38f8cee9bb3096412d8dd580920632597c58f165d374632391b29b9b08a40144dc98c1a1a8a6e2c2e32272454c115850c9a77126469d83fe9b830b146dc84829b7f338c12f4dbb8bca097a6b9c6571ae536e61d283a7038502d68a980b5058936d611582c49b5f13d427886629b570b148a981bd0a1936461718d909b53007c0924d9f9a7e1f9a6cbc3a30732019c8c24d9583720b8c015914303b5021604281c29b2307746c7c23f0589360625a83130de135f62f9880d0f2135e62dd850c9ae719442864d6f87da0ffa6b5c1bd0b0535a622b84049ac70bb48a44d618e5a0c5a6aec77501d617942024d5985e2053a6a7c5b90b05351e18582c49a8b043c254814c9a7711e41e24d378b1a4d42699c64304f934c615c81e28c97090c0f146438c86192c2864d298442096a692c2271f55347e35891c09a370b3c9cb4d1785a24d1a689c2fd2675013e288804e9a2312a49cf4d0b85a64c3a684c03d23ed341602c8f08844b05c4112471582de1c520dbc16f036d331e16b8cc6997b12ac65e4a6785f2299a3e4c2e50f911ec616d87b09a0300f49734cfb80c23cba67bc52d273933ce1bb927c99df00ec9264ce7834a459a093c32f024d337e17f912b105a12ac65e814d0c3603ec2164cd7890e0f5c2604cc7891e4e6a662c48f062e1de49cd4cc189160b4c22184bf22ea4e3a65ec2ff0db52a1616d84910e9e44bc0a193190ee9299e25392fe91a712bc18686ec91a3128c25f48cf894221e624584be902f0acc15381dc902712a4083814c8fe7129435884c123821f742d9912b243e02a40a747ef897e46fc36d47e7896a0c4c37647c98c121b323dbc2e3261a09623d8c49102891d9e2d286d08ecb191494d427386264092138c273053e09c21e7c053079d1d168bb93068c831524343856c8bfb17f40d781a31ea117f674581a51d1d11f609d813d0fe50e2e2bb81d98a9e16f2058c4d50e0d013e299866b0ac100fe30386ce80570afc15a802b007e0e2c66d81d9197a013c66b8ccf06de331c0ff81ef170600ac01f838b0bfa334c15a81d9057e07fc65e8cc703de) (ReplayFast.packedGroup 6 0x148c340868729bf0f8424a925909b9537621b8adb29b7126498154d985c21b32a6bc10505ee4dbaa6ac7030d9d44c624984472261534e24884bb22e61dd2964d3990b4e1ae49645201a36648040a654d19a164804409521b8446486aa67c2f3299b1304a65cd610fd14fce37993e10fce16649f954c98886130aa63c31728a61e82a19c7012865531618886eaa987152c1a754c188ae158c1cc45838b32160aa5fc59f0c221b4aa5ec2c9062d52ee37b8426a43b1ac40da921d1a2552e617e87ee9f630a247d84b1b859a2c6a302c2e70c09353e0e08d4ea71f0b4c9c754b7857e00ac2c282ad03c11fce17f87f2a69b0be49a64db3891236caa52c2cd294952d60d5819d20c152ce1768d1a8f6f14943db484785fa211a992c4a3264a12faa58c2f305de0bb45b95467a8fa519ca57cecd06e23ba2a56c44308722d0aa55c2d90d7d52a616b8144a94f128c25289d896370b5c58d4b05998e2c12a52d1f70289528e25184a509422962a50d15b0b2d527e1788812a24f2a143d882b9224d178e11586030bc552762529374a3df0bc48f7435580da0d52a4dd18d09812ca62208b28a933110c2208c72a8ff51f4766947f1dd1525e23c846b0805525616b8142a9270b943695325a64a1f72158c2b1054e0962a48c22b1e19523e0ce81a91d61520e0b99482a91b0bcc68f4b1b85b62c6aa45c011045203d4967477787de1ddaa36c22b28d952261bc90bc9a8f04e46a34cc585ae3312a43cccd035e375aa42c2cd028951f6a3e90c506c2436aa41c17503b95206a3e8ecd28ff0d7c76c547d86da0de485a547b8b0a00aa84acec1035e4252a3cc5250a4e09628e2c2e526fe1b4a3f7c4a30fdd3b0e8e28ec3034a3ab2761d1c51d8551de24e83c49d4f51dc759819d1d4d51de0d481a31ff951d617d936ea8e7351449a5471814200a23bbc2290eed51be295906ca8db180c7864c69888610e42208c68a8d7100412a83fe87f3180c6ec43f587f20fd26d5c2e31b552c666218cc7163151a63a78cc6a8cf4354874836d1dc108be1868651045d51961db8b1ea31b46340a6536f894a4dbc0a64d8f9ae61bc2122c2451b1d46de35a8227236d518ea319465034206b475954659d4e069c7fe5463a06e3ba40cf9066a8c3110c2208abaa8bf0ae4155825ea8bb01a48a1545b8912121c6224dcda2a637341625459898246340a75457834a33eaa2ac2ed16dd514e3e184c2a8a3110c33b544f8872110c6294da9802e36a2284c50909fe198a71ac82d225606e41848e3483eb0bec0fa533b8bf64cea956c31325594f8624d93e0a89b041c21e82fb28994dc617d8812a453458491483c884d7126c8e886ce8473088c078823904d6067c939423984460b4c0788e7d26e208e2135c2ff020a09aa6aac2db0e9e44bc3d88d55011a505aa26d29f1025512e68991551a6d4b4e2478d0a84d74b4c73e41f5a2561e243c7814903ea09aaa24c3eb19bd511e8aa86c0a88b12449a387d6a5e7088ca144deda5e637b2a21c52322c551062968618a87f12c4377543d82ee009400d8121050918162d086050d994ab609c86b522a64ab2087c2f7021d50ee24d83fea7b304149ec46df85f21b7aa1cc4b324954f0e18493c2a86f49ac8b0922923524c02939c2f909560414939814ca86b1934090540186025002a01c2e10602500aa19c2e1007d50c6164823ca85f0b3c360542d83d209aa2f0c5510bc150ae73e86270eba3a2e3c68e8aa85306d416882a49d17088c745526d85fe49b49905427a25e34daa12d1630aee4ff2a11cb2f191616445a54b2f8b1a2cba3b3c2e70ecd508617385f90d9d507e17382c4a83b076c2bb941b8a56169aa0cc59b0b4235ca8f2c3130d6a04e48a991e522f14fee32393faa3cb166c8f254178b0a077aa0ac0eb080d37fe21e8dfe8eab088c3aa426f85a603c41378d0aa827011407c5333a6661b329e0c30305be4f02a08c2f3280944b617f912c845f08bc13e52e585e64b92a07cee71f4604a47f2540d8a02141c2de540ba25620b471a540985924fda36fc4a70dbd09b6111826ca26f44dc3ba80eb27b9501e16a8d36a80b47dc68554038e0250061458324807f126c01f53ff994216d45cc53fd89e216fa90dc10924354fee225924aa7f320c43a78d0a84db1ac4313826ca7ef0bcc18b53f5820e04ca9f9c76527d712749f553f18bbe197a9f6c49b0d9d4fae2cf86050d95396e1868e5a9e9b127436886cf0b32167c7a653e78a9614329f0c6070d953cbe3798f2ea41f0c2c90752e385724b8a9efc6fb0dd94f762f29236a7b70c0437d864920694f6617b912b02924f5e05481fea5374a6c3a8423187de0fb411853a7a74e4e7a90dc2f90c6a486c5334ef78a523bda9e9c1db27a314ac9e253cf837245449e5c1dd008e4f1e293818ea78b010c0c753c3a25620b471e82b91c694f060dc915910621d6c71a53bf8b8642ba9dec52508094ee6292856909fa18629dbc52703bd4ece2e486c0a75b461c23c91d6a74f1d5c415914aa747182c2fd8d78a73f1244685539d8f3639e28acc2db09221d3c89791589c6b0bfc71a539b8e9a342a9cbc04101f1351617b8d44a70f20843ea51598f62456436053298e9e050a137c7510f0e08e2087c10f095209bc994814ca6e31e1c3ae53518a4a18629a7c30306494d2e248934790521cac685533b8c16)) (q (ReplayFast.packedGroup 6 0x338c1e240c7818e07eca768cbf06b215bc34c94f4997f32fc06381fb1a0932fe0638cbf06da0d7c6684cbf83f6031ca7b8cd4901703440f040c79016018c0fd80d500ca0d6416082b7057a07fc13094eb197e34d46d68d6d1c3607bc2938641050a031c7154cbf901607ec06a94eb003a1ae435b8173197e149c28682b70582018c0ff80650d6a170c6618e130ba2388a661c2b7058207fc35a85c306b2330c66e8d710ba235ea66ec2b7058207fc35a85c319ba36c42e88dbc99bb11d435a85c3056e057466e8d390ba2350a66ec6b50b8611d415b82bd08f607bc66e8e610a920a142198d5a99bb07bc23a847b13f6041c2e88dcf172e38dc92b843299870d9471f4cbf9bfa0d6c71b480b86b24a2a130c2611016385c1ad8e3290170dbc1ae8e1284c337bc6fa83631bf107ee0fd93e704c237f229bc5f3100e202c3f5873f0012025a130c1fb06b2542a0fdc32f0d720b0423f86b7058611d415b846d057a05cc6ba837904c21784286854f0a6e01b4035806719860a141048cbf199233c4674826903f62da229bcd7506f205cc130835906ea0dc49458cc90d6e1ae4197850d0a9e11d4236847f058617846788cd919ba0adc15e835119860a141348ce919920b0415b8201034a544a130cd7506ea0de41ac852d0a5613c42898327056e0af41309295009a01b40338cc3199233746728ced197e14dc2e38ce90ae607eca888cf12a1a09eca7c551182da177413484ef24b6066a6bad3e71aea33841ac806725154f9e0b9852727cd35d61bb837306b20b0415b8e371c96375ca868e6706a235d4a888db704d2171c73082010346544e0f88a7eaa23543415b82bd050953e635b86b50aa253e2a7ec511244e19a4a7e550d8d6e1ad4345950ca5031fe48bb9280aa1f11b423d83fea40f1adc35a9206aa0f1adc3599506aa1b154420f865ca503144c9404e3f8b9e38fa940c3792501542e2e395098b9e3812a20c6b70d66093434b9440a2d3144c35b86b3049a5104334873722d21582a83c24d2881541635a85c28ccb0c8c33245c78d720b0415b86b50a9e1dac0ff85c6aa071adc35a865d0cbe102c1319124aa03189474254ff89b638ca892d12518654f9e35c86b7065e4f9aa7ecdd329e237aaa7dc6b90d6a0762679ce4b22ee33caa7cc41f0ccd53de1bc8deea9eb38bc707836119e953ce1348d66a9e31acc35a84d90e0d53be31a8de6a9db53b466e8e1706c237e2a76d4ed19a20dac6f754ed86ba0ddc66a54eba9d60d941b88deea9d7384c1af8df4a9d353a41af83691bf153a670b83751bdd53562e78e80a82719bc6e953df8d721ad42e781d91bbd4d162e78e6e9a0b386c6fe836119c11e8e2a1819d1a0a1e8c19d529f85c25352939c3d70b1a36ca905c51306be489a2b0c5370ac142c624c88039006101a844c8d11e2b473c73c4ebd8b6a347a752c2d90b1e36ca6e2c6b51b89363e16f915898730c246c74bc585ca125c9a24b25860e4f7a53ac105253e474a39cc0650f591a1e34387391dbd1dc668293bb0e7e1dc2272c4e521b242ec1b790de8e7342ec1bb90de8d0f1a1c777836121951a1e1ae836b1da9139627290cb06b643ba272c33f06c62c920c0c6810d1241fc343909b0cfa42c40c08ec719e61ebc39c803314ea414419ac053034601d20c0ca750d1219f434090b120fe14742a481812126033c78a83b3066a1e9c8f48bc51872422403384e498734144619c54324152f16205903f21123a948284181830215241ca856a94eb1a24340907f0d0e426c2a4835914e92c96861835d21b1060659281808563420c83a83771d79060615885230aca1a040c08bc527c230e25e2c1810a461594340821d27c22af20c0c6810d12149c291818120fe42a4808858d0b1e0aea0c0c6810d0e19f434485650a4e148c1588181043a2f1485890a92022163411b8c331f2a11ac24c83ff079a038ca0941818466143c83f90a9202216342c7803d0301478e3a791b2995712641e64837906e4cfa592c6810d0e1a242b2907f0a92426c53ac35d06ee3b1c81790888563148c29385650d1219f4343868114ea2c941584c8b89260ffa5a0c4a5098246fc65e42b1a9b2478c1588219164d0ac665594e901aa05948f194d916820ac464583d921dd322e5a58bf1191605ec1ea8000995753640b2815f00e6110421d8cab14ba19343238405185232d40759272a9d301cc760446b88f211ac1ff54e189260ffca6ec47109b9536e76281a920192c9629186890d022c948544b4181aa2cbe06783c8964b1a043438b2f0cfa1594293852329ba163ca7394df16822c9421c94db16452d06220843b29b62d02597d4dd0a46149c2b286890d0253840b2858f0b1a2cbc8f18441163d2cbe8f18b2ea9c3148c34486812151537634486870d02426a53ac5230aca1a24343868129ba5384a6f8a74a3c70b7c8f14a758d021a1c33e86890aca149c29194dd29c2426c854858f29d2539c537843709324c0c53a54e994ee539e05181dea9c30594a70858d215153865598ac50882426aa6ec67d0a461a042b286890d0e53740b294d9157a2b8422094d915922af41f294e0a9cb164453c54e187aa422aa6ec5650cfa148c34094d9157a1a1ca708ae107b2537424c840507fe03ac23c83eb079a2b6c04684a1091605048ba84bc85630b741588324a9c7050c16b8a78a9c3) (q (ReplayFast.packedGroup 6 0x1adc0b985270162387c1d885c91c46151c286894f23ea38bc34c839a80c700ec03193e7009e0f440fd85d719f2387a031c0630076013c70d80b10ba6387a058c04f07a207ec67c4063809e0f440fd8063016233e467240b199a2019c02180b080c7031c031810d1bfa032469e80cf20263452086c5d3009d02c61c6807a80c7013c2e98ce0809f00ec058804f0b0a147403183851c3604346704385a7ce335440590a680c71474058804f0076031c1c28def1c360c9c28c85270bc24c240318d531c4e33bc3d3863b1b0e38ba31dc5310a8e15247118e2b1b5a15cc2ee816d0fd50e169f3851d1bae02c428e863b27ce53ec7308dfd018e0b0415b80631cc636dc100805303e214f4541876f070a33ca31dd3e7034636da2f0c03b1b95147605885d5009d0e4e6e986711bc5018e97e8062821b010c033838900f5013e01d804f1bde387c1c98cd528de07146718d0d0072043470d80c719f20eb472687ab0e7e4eec0658d348727338c6868039021a386c0638cf9075a36b472681d98c760cd2086c0c7021a33546d686b90d6a068c02983350e5e171429e91ff1c4504361ca856f1c5e1a6c6e5404f818e1ae435b8173065e4f9c0278dfd1cba338c2958d150a1a00e46db85310a9e39840f8810d01aa3382086c1a300a64b52027c6b90d6a076402781a5035e0354664404faa120cbc06386b908fe0b0c23a846d02e604349a285cf19c614ac68e85e1007236f49ef8e7f22d2013c73d410d8fee17143fc9177065e031c35c847f058611d423681730b9e39bc671852b1a3a178401c8dbd1cfe48f46bd83511ca21e949268cbe81631ae435981fb0a3a00ec70993e70725018ea209202807702c401d8063021a38dc0d28db08727175471b410d80c600ec058846d08f636c40d18cd90efe373a031c6b90d6a018c8ff80b103f633e408685d71cb9043605881fb19f2018c01d82c1055e1ad4320810d011a07841c9804325950e4e2e983928c830b0415b86b503fe170a086c03b021a19040d780c3199119060d2803a821b069468140638ba202c40fd8cf90bae39ba01dc0b1007607ec35c86b300c6506c7004063816200ec2eb8df4807702c40fd8329018e1ae435b86b30d6a05cc031803b021a146432085270e3e0ec45598ac9110a220c56591ed0a1a1e9c29885630a8e152456385c90b0e39fc30e87ea8e3f018c07580b119ba480ca208dce8c83018c075846d08f6208c086851900c600ec05881fb0652031c35c86b70d661ad40b986411c6e0ec4564888511062b2c8f685870a1a1e9c2e485310b8a39843f5854d1b6e399c3178f868c831754086c0b103f61ae4359810d0a3b506c71d410d80c603ac901806301d602c40fd846d08f6101c2ec80c70a3a04345688457156914762248447245504360868acd0d6a189456a410d8a5a1ae435985a70d6a3974923808080c702c40fd8d0700c60ecc56040639a0e1c7c97e847b08da0ffc05881fb018e1acc35a8063021a0ec4559845708a6174c3838e6a821b018c0868cf10a560cfe2ec8e5c821b4bf40868063086a330c6ed80c719c632ec6828d14821b39cc6718d2080c74bf419f8d2b00c633b40868ce30a3a39ca031d3090a4e031c23a82b70d6a0af423d8397252e2afc3d686410866018c13f8ab702ba2a7c50d86351afd04360638ced19c604346724d2b8a4e031c35c86b70d661ad40b983b11566221456584570892114c2868ac71586152431287071d09341e38f80b11a0e38dc9848dce9a0f02c40fd8cf90baa38ea682d28129f933e635c86b3283533b629386b90d66169c68c4cc3819e341a38fc46d08f6101c90194411a9902c60588435198602c421a950e872706bc67240b18162374c67c80b10726135434986831bcd1a4e35986b50e0d02c638f83930d2602c474246658d3a1992349c6930e3d3376236847b28291a4e345869309aa1992349d44108da11ec203868b0d26031c678824b235213c4295880b19ba33846db81a32a05337667a8dc3034e540a38fc39308da11ec72a83ff0cfe541a1c9ccf90cd60e4a058c69d016119ae35986b50646136c386439399ba0e4c67c8ced0d260f4406380d51ba6135435a86b3290e2afc55e8ab90912128c68f82990baa36ca1c9ccf90d2619ac058869d1bae33e433580b10d3a19a41c98ced1b8e1c7ca828dde8e3f079c6d38ccd079e069c2e287f7241519ae6768693067e031c35a8e4b1bf239441cf80431ba6471c72985dd0cd64574678818f1aae08cc38f4cf999da1a4c7358e811c1e33e42ea8e7699f3144c06386b90d661ad4671852b0b4e348c1d6803923da1e9c2e285c31b86079ca2b4cf180924bba676c5cf19bb1a4c7258e6b19ba02c2674ce6b0cd63a0a058c6b30d6a02c266ec69d1bad1a4e349839119a3543c661d2fd240532fe73d92fd1abd1a4e06686928ee316d4633469381a6149c94982b70582081406386931a3a33e40f98b828d27149c94982b70582081434980c708fe11d4236847b0ee2330c6a08e05202639ba3b8c02d0a4e4a4c15b82c1040a031c35c847f08ea11b4359847b197e15ac96383ad0a6207146618dbd1a82068c3b84cc39e8e34ac0d181f115051a4e06a869290170b04157880a8d2711b423d869319863d142b74cc388da11ec67a869907fd1a4e97e8693240532fe35c86b30b4d07ee23f846d078e) (ReplayFast.packedGroup 6 0x5342661cccb1985333e24b84af0dea1372230c2b108c2265a665c4f709fe15a2661c32f19864fa41cf4cc38562255265fc41d12c131ce2c6858f115131c60d5819d20cd3176256842a935f10744a2421f8396087c86849a7860647e24bac0c91ecd0cee0e6833a8efb033c78f421f8efa087a158c2b106b2007400a807a92e3033c0ef42b192e20ac2268c6890fcd0ac615884d1065e420c1b0907885630cbc268836b056225c619784d112760d6427b84ff0ace1a6c343493ba8fa0dac1c08377216d1c7e1ae83691d9d15ae303897089a30d6427f832f09a215aca40893b1dd115ae268856b065e0d6427f835d06ea24ec76d44d18ad6134428284f7065e1c7c4d3835d086e31cc4b889750b4e26bc2c68edc934f31cc1ac8c5d09a20f924b8c33328751c7e27b84ff06b2269c19794811dd2159c282833318e60ffc233849b0b4e3bac4b8871e934f15ac28284f7065e0ccc1ae89a718e60ffc24d85a70e3e3b724d3c4f709fe0d64197856b06ba0dd476d856706660ffc2338971830210a249dd2ed0d0d1c7e4b8858d134d15ae1ac84f709fe3b341978ec906d215ac76744d1865e53b449d871f18e20d741b58ccf09a132ee1ba8eda98e324ec38f832f29da31c466984d098e324ec38f832f29da39c4268493b865e53b449d8c5d09a30cc419984d098bb0cbc62e8ecd1db20d6c7704c5d865e31741b383732169317619790bd06c2435249dc32f1ce2336a449c4a505ee526a397cf15098515b624a9380883b11842b682618e5e0cbc198833304c2334426c84c7099e0d6c7168e2f09050986397832f04c2224c20e83d109b6330c1ae8e2c84c31cbc197826107a2136c65f835d1c5d224e1978331066631c427284d189a21324241472f865e0cc4199872f07a2224c27284d30996098420e84829127136426384cf1c1e382c8a2471f8e3e0cbc44948df99964a62442c37922dd20060678f188adb11841ac801d002a01ec4008461065e22142b6889390163b241b18eca90170dbc1ae8ed68adb0d6427f84f7065e15b47708ecb1dce3b5c1af880a8adb0d6427f84f7065e224c1ad83711db23b7c2b68eda91270d6427f84f7065e3b547668ec906ca15b47674885900211841ac84ff09ee0cbc44988850fbe1c7c261837306ce0dfc85d90b50ada42da38fc3770e3d2216230874f225e237c3d89133011a16141e480731109224e23080731125237e230835909fe13dc1978c5d19761c7c86190b306da42f4405d36d0adb1a642b6480188c2339406a8893100201cc00a8027004600744b9889306b21aec28284ff09ee15ac2d3858d0aba3bc2400cce508c21aec24c880b1002224c1e8850509ee0cc406980cd079a16142d4855d0bb6084c10e85b311be487c49d494f929e46ca676d4a1198d3396230835907ca33943ef912f226616140698cab866232aa672c3d108c211042614cdd8fbe130a66ac16f02e20a923cbc4910f2e44ca668c4d709b2131c2678e451c8e4512661ce3109b6395a65fd4ff1cb131be24c83df078d20be3ab882b1a6d1b0e2f28e1888c311842288c6f12a91186228882f13151146361895509221144230896d12aa1f7c3a7912f0f6244cc046858515670f7c1e4446188c22acc3ef8cbb8e9e44bc3d883b722652ace36189550922114626184c108a2110c4c84451893e11424bbc0a91a21118623086c30e5e25542488ab312ee1f7c4c58451098131ce24c932e9567127c3618491156613043ef895512ee1182559c6c30e5e262a228c32f06661284251898708a2266a4bbc457156511462288d5088c31b0c39784910662262c65d8c730f621d4c3a787570f821f7c41584c1226611842c283bb1c1225da639c08d19760cc463991d712d931ce361872f18e6262a65dc6c30e5e262c4aa83df18e625b2645d4c9132125dea64897698e70b6c24892731a6e163423087968e5f31cc26d84d10e5d31ce8618df51be231c250dc0eb23651b0e4aa86c3143631be229898a95a30b6c69b4a1b8d86124456887df14352b463a7912f07a21ec4899808d0b0a0f245634a1b886a112463784be8d870f44197839909fe13dc2b48ad107a20cbc1cc882f07a21aec28284f7004e007400a80230d86169c4b98a1b0b1a434c34d907c98e3132c269914498df12844c349a1888610e44d04c5d85b61d3c897848d0f612b461e886c3158f0f5c4b64ab38e9e44bc6ae91b294370ecc1d88e28929f456c899482f8666124c4178401110717940758e18905f0ccc64548238d6a12bc8a2480b86661d3c89791b30eea03ac2f284068eff0234714472f9c16383c26491448d870cc4199849907fe38241e385e50b0a0234361471f865e0df41b590b28ce311e4704453f8a7e3c8a332c5770af6081231dc4f127c5178602a8031105d174e16c858f09121b0228ec67b0a521b14912451987661d2a1c2c3d718b907ee2bb93fd0b4d076624b929e821b31bc6398c710946534a063c2db229244ca058c1a51b4d018e26c8664809f10ac330403b816200ec9f38063009e031c2e98dfd1b6e00cc28c83b103b247b2058c0b100764f9c72e85d9009d00ee0318071009e0f440fd803b018e37bc0868e1b073a147470f8ce31a1a0ecc1c2451d807637bc0868e1b009e0f440318071073a07ec06383b1070b06bc559410d80c600ec6f78071009e0f440fd80c70d72)))) (q (q (ReplayFast.packedGroup 6 0x1416082889289ef336c95f432f81d6050a0c8c6f70f51008e45881651316122c01183d10a0a50cc44087df0e9e126c27b832f002a0ccc16b94a90286023407584071a7235440c888bd1336128c44f83df1956219c36280d503963aac81383612039227e282848b05ae050c0758d39086a0ec444f48bd85c2008c0b280050dee45e43d4896919a1220601183d102ca322c4c545058916141427b85a9083a22f4440874f0fbe532426088f1094623f44e04881998e52a44bd808d19551bae14392e08a131224a5544ffa47606ac0ce9048878b0bf490e4331800a0c1c377850905630c1c37540239162008c44082b102ca262c046832f019e057c1cd84351b96122c16b937502890ac64aa8023056212744cb42b18046350c69582b10a0a13dc19883c50b520b8427f4d2b9a56382a27fc4ff09ee4e842b34d438046033c440c331078e22041e44d2b82ca0f644c54d038946266a011c4f7002a340c011818d0001008e28284f70b56340c0118d2b039a22c2695c50509ee16ac6818323211d22a687c85cf21e1008e00a802321fa029c69588a91e4d340e0b28ac713151c9639286c09153074445441dd85820772639c36506fe3b2246dc5b511b526bea47800092db06a40ce81ab1d6924b601d81da908f3fd40d18ea0908302fc9074823a6ae211c36e46e5a11a41dc1af90808adb0b746ae44cd839a3c4225dd03d034a400a228c2f91a3d0ec6681938e82173b546398ede803b511c9ab40058662118421a91db000a0f4400e898b0762265c24e9477136e0f1c2d2808d1b96042a1d8c01d13162b1c002410b891612fc3ef874f028a0b5c458401d800a0f448ed801d092a15b4a3d8822803b1184229800512aa0f544b64005800a350c22891db08c200541988023003a0ec408580a707c225421d8c4971c9a0ab48bc401d8762350c25d845108c210d44c584c30fd21cb400e88a723de210200ec4c30fbe1074266874f04360cc400e82d70916394c0a244cd935e086c45e43b1800a11448ed8461086a05844c589b7093226dc24d83b0800b350c25d845123b611843728005099a262c436c8fd09361c4200ec8a7198e24b2002c6b5003a0054011914510da029c002486d803a0cc44364d4388a2141427b85a90b0a476c6a1898b005639326a1d1db08a222044db84bb24a931ce1af8ef49103141427b8e230b55042e35a84af099e141427b85a9066245141e68c73021512ee8ed84510d6a118428284f7003a0cc44408d430dfa1bdc2d4815f097645140858c7310db06541e244bb893212144c58435083a22f44bd886d094a35d425d4c7398e622f42c8897a9a8722048ed86b508c239546a1849b28f64d6a72ac4510a0a13dc2d48461086a395424984990762262a72ace5502ca262a72ac4511102476c35a914508c210d400e8331032a382472a4881a3b612bc4c586e508ce114423084351102395628284f70b564d6c1d8488189fe476c257898b11fa1184258845b09ee0cbc19883df23ae033c4404cd18962116a28dc5570ec60cea228d1db0a0a13fc7318cd102ce399c8ed83111caa33444c588fd09fe13dc19784510a3622062b4839c8a3703248fc445183720c444c588fd09fe13dc2b384510a36382a228c8fd12b6114437b90f70ab62202733c50509fe1702731c3130b8239860dc8e5d817e07fa72ac50509fe17040dc91db06224ea24b0c0d303b5114622889609ca702348b64e4d892e208a719c6f70ecd3346668846083bb00ec0ee4e3185fe4c9244fc50509ee16ac986889e9c5b0b949a14d4386620ccc1fb83f51a8538ae16b81cf028921ce25184a510e5389e17086f70649388e24e85a891fb23f468a89b69bb70b2473c4b258912535a47ed255060e1bec6c386fb060e2c9419282e10a0a13dc16f85a9002a009c07c8dcb0666122c7118ddb080210d425e87df0e9e342c47e4e2389161bec1838b25064a372c24c8ac711fa4dcc6854ddb86620f441e28ac6964b009c00a80f91c462c9423383331bb61002711c015004e03e4345867f0809387e37d83071b0f0b746c34e1b8df6500270bc2cf094249ca705c32f1c164db41af8e1386da3b2a705c32f2166221486b4e01862a059a6fcc439020e4dba6f8c107130d37be22184be9aeb51a43ef49b7827235d2478c41d136d219e4ad8def11e121360af8dcb10ce21346f7c4431b8d376e013801506660a3434b868b01f2376a6efc31326cd376e2038467164923d60d5908c913f23d4663889e918b4e3c4624509896214226e5c4a510b9371e25e8dbda2ea4e3a6d6c44329ad361e14683249aff10744364d7b844609ba6bac6b523f916062c0882b053e35826b8d135276935b61648e069abf0c442b84d5d850e3d2a6adc2cf1c0d355e3158fce9a430b746904d5385ca096a6a8c3330c2a350e24d84069a83088c315810e9a7b0cc42d280a322d934e61998d35893610023bcc779028534ae86183b71e4d3486113828704b534761678e789a2b126c4cb4d0d859a47c2683d06f03463be24cbc41d132d3416113828719bb0c0413d43b1883a25ec28284f7002a008c05385af117a02546638f1d1e621d3c1d88cdc9a0745d42614cf98ab65142679c2fd264932fe1308453197d33be17987ee91fb0b7447e4ce5861a3ec266dd1bf0975330e257926888c311842b58cc299a70b4ca084ccb891e) (ReplayFast.packedGroup 6 0xf3e1e7858f0b1a2bda1e7cbd90b222c0219ec33d00a20f3c28d4535999a00ec0d48d8c8a370144031851a8a670594383451b8d661adc28d85192a1d146e01d82af057a0964346856e8a331a349a84515807636346f182371a9913be29185a8879f1a64a784351833a369a19ec0631bad0aee2e78e5106ea38120fdc03b035606946c4406380c619ac02840d19076210c105883c818700ec061833d1b39030e0e681cb1a31018e068803b0186366471b8dfd00c607140fd8ce106e606a468780531b6d07ee16082af0076033c0ed406381a2030c6fe8e3700a213bc06880c300c600ec0bfcd99033a36da031c0d1018637f401d8d990a4200f41a880510d721adc23686b308f6018c0fd85af075a34043d7872302fe08cc1ff86910c3107ee236847b2731030e1a8803b0bb200040d58e3f1bea00ec00086b30d6a030c66c837903f607142d69425075a079c68087a70b8a0f3a0fdc3790076000401e86b30d6a0aec3f283ad0ec607ec2e281e7079f0f3c6d840c3818600ec160847f055e11b435985148187030c3204515878e22321a8c0d106a217542eb8e3689df0dbc0318e4a86a30cfc71d433d839e33fa19dc19d03523322068c0d100a1098e64d85b5172d06663b88b8281a31acc35a869b06461c22028c8c501a239ac6f580511c5e0664707835b06ba391c9668e588333370c0028deb00a238bc0688e6b03320d4435c86b70d6a098c74085470676143419e896286a31a2434f8e85081a396219ec40b0d6e1ad432e950112b10cee2a3803b1b461ae42918e0f0a3639da131c051100a38ba0ccc0511c5e098c74081990f72496c9308dc284c700140688e6b00a238bc01d8da30d721adc2a3887f0a1a143c707866f0f6606666198dc281a353540288e2f01a239646e183690076368c28a81a100c2066474293e524a249920ccc0610076368c0d083690a6a14542a695030cd215840cc87f704c647a446640d180a238bc19e8deb01a21a2c6e1833b00a238bca81854d29a903460288e2f01a233d41b6803b1b4600c4742833b0a6a14542a9832902d61acc35a8dc306a2489c674853304c614647c391251cee1dbc92d86250c3e468c2778c750b161f92299c0511c5e0db401d8da3006214d428a86b50a66155c315853b27de47ac0be4557a24a1894604453b838a154c674866906da00ec6d180310a6a1454194816b0d6618ac31093ef0f66468c3f6817f0b1608cc77b8e768a671acc35a8c750c4e301a28cc03b1b461ae435992e7038a3424707435186da00ec6d1805500624b0a068c0511c5e370c19d803b1b461ae416082af06a2173c7408e0f0a32391c0688d2303b621e43a590d1075a1d8c31d855686a30144717833d86be383a19dc03b0356368a028c8c50a663964707833b067a33d4028853b06a2361229dc7450076368c01e853a8e8b00ec6d185210e6219be8bb8ff680a30cf467a833b0076368c70785331cb219bc73592331b0a014468781cd1cee14cc72c8deb0d3e152c814466f8bb2391a19ec66f067a39aa28cc03b1b46146446d433b9c1e0cec735837919ea0cf63c994d4867700ec6d18e0f0a4200f42998e591bd6152c34f866f19ea0dcc72393a51cee0cec3b491a5067a0edc0698d228cdf152c2998e5908da11ec03387ad2482101a299c8e91d0a11d415b82bd08f610d470785331b0a10b42088dc3050a09a4601837506ee39ac81f8cf48a6723a4742853325d639aa299c03b1b46383c299866f06ea47743a287f891d31544474902f19e923a63b68d851bd654340968e5891b7033c69148cd8a9a1adc35a91570cce102c1a28369030239aa462c03b114f368c0ce8dc290f3383c73b803b1b460b0423f82af08da348c0f183cd03a25192439c3eb088e0ffa436c005061206e4113913b1c3a04f4a5b925f005251740ff485d860e4b5a426c005013651c22b5c00508fa055a1e9c011245d08be002822f1af10e161d683d3070911861668e78883b089c71e43338f324ed2130c70f0fb5056e24588d10047473c1984015a0461f7a002c461086a09840b0898b083a340c245937b04c205844c5848b000a345420e8d0302720ccc4cb856b0c0e10d4225840710f203ac3ef874f223a0052002cd1504c205844c5841d1a0604e401189970d66451425989a110f21f743f48005105a1cb40ad894b1a1a23a20adc0231266261c9a08990800b00141308d150272265c359914502b6080a20ec98b00460014204886d136d0986130802302ce118420e8cbe84c3098423084470046059a130c26110b91fc6a6584be84c3261c23087f113161154229826112b649b44b347f18046495220ec0050fe23932013c30f2569005620e8023004e0054199893912962514359849b080e03ac07c8a6702863c2c48882d7119a44ec4534823895e1ba2198c2cd27ed008e4bd884d02ca262c0af833110e613043ee882d0046208c689899a8047008c0028866904720b447488db10450cc6198884d82ca122c4c5433182ca262c0af80050662127c25281911afd0cc619886f7132d0cc64bd8165131613043ef874f0fba44ac47e8023000a1ea419884b10ada213443388c505f637c40a6497b804605944c58ac71a7a265a4b4c4b503212556245889e8dd70c0437548f1850e46aa45ec4a31a2522c622183b0913f0bf475e4881860e389a433c3030ae1)) (q (ReplayFast.packedGroup 6 0x5940b08025002603e40db81e9090a250442884912366124c3a6912b03921be470c89470bca0bfc91b94d11269072622a8401039224d43c9881305fe251a242c2d302c21214434888d236621bc3a786f90f261e6c73c884e890b0bc41698161003600940fb84550802268c090949f020e53443ad8f7f091e1d3c21d8979027e257404689628803124c1f5840083ef0bc443f41e9836e23b44248907092646cc3a6912b293e23fc3619236836f11540db41d187ba13720e4d473121d06de37f8497002600940db84dd08e2181c90a41b78c0e1bfc24b850709f21b2c99683e10b550566303923682ab19ec0ba8173180e06dc0e488ed05da05548a986b31b1a241c24880c7294a161404681d103c622720aac1e9036e301c012801301f20c3c461815502b207dc08488ff089612140958f8903de3cca242d04703de3d5a0fbcfbb03de3ce20f4cc07036e0724012801301f205d400d8173023e21240828f7d1f5a059c22a8fc9025e3a6c06781db1e02072c55d41c9980e06dc012867b02ea006c0bb81c9058a0c1408f8849020a0c747e841c982be006c012811f109204146b341b781e200940098c0701f23e5411180250026301c07c867b0cd205d40bb817318720b141758c3301e20b4c6a58f851f12322c0f48cab111a0cc422e87990f3620b43c7874f0f0a1b6c36e813f286218bc0fb8575039201fc28f85ef101a06da0f4cc8b243603c47c48d4b05a6088c18e893503d21d343c18d0b047a12149ee41e9863a0bac895878f1cfa214418781e91195322e1758c8b19560c744a34cab85a65012645c48b092226c437f89bc98670c1c6194c398a2a1a3c9014c3386261be40b34a8389624fea33dc0130036009409c8c0701f22a0c08f8c330cf621240828d648cf7009400d81391506047c0b98da51b1635946a48269046e37946f0867b1bd130ce0128a830026301c07c93c911d52a0e15a8139003600940bb8a82980f05dc0b9860f04b12b1e45c889d0bda22ea55dc0f111392a9625284ab19412a0e13d8a7da86a09f24e0c5c5236926de32a86e89317152c94e413d827604f401480a527211fee18181b913161feca5b49a1894a49ca4c8cfc71f1e04a475f498b9322262c181913903720b740ed818313421b5c05c81fe93430c0c05e91f8901724eca33880b13371c7c7644997a662402c0d78ea0932303144d3498b85ba0af401d825906060c9435986b502ca183c383498789fe21d24bdd29b2365259e7d9814c92c7124c8c0845308f210024adc4a5091611046e349598a9e0f8c8ce45838382160a4a5c439097d25160b186ec92730fcc089842c9267195432780b0922310e446748fd85e623a699091210661234624588d091b716149864779859a1de419848cd8e9e44bc89b48c581d6478a374c4b10dd12236179887f85921244a0248798e9e44bc8d991410d7d201617286ce83af12bc24b86ed02c61bba0eac1d503ae0b123fcc6cf08ce11bc37691530b5d14f60d1853c8fef36843448dae8e6f00e439b47e5839e025a3dcc61522fd1ecea3783c88f5b0b9ca10860522f2166c05841638a9a45e42bb81628f271924469477180d6467a3b2c5770a9e02c2001c4ad000512f6252918d09791d2e33191b70cb9020e2bc80830755001600293f28e8b001461c4725800a36aa382c00523891b5e0028e388d7b00146e6426b800a09aa35cc00526751a7e00294188cdf001495b466b800a3d32321c0051af1190600293a28c4300146e240b5800a02d230fc0051bf517360028d328b8b00146b945af800a1d9223ec00508f9162e00286428ac300149c54557800a4dfa286c00526710cf60029326856f00149094267800a47420b1c005239102c6002850c805300140144063851246aa028d4f31b4d013e027855700c60cf402880c9199a0dfc6e74051819a013e0b18063067a02c4027843500a200ec16082af056e1acc35a82bd0d061a3c13e825903fe099c6d38d2f09b207bc5478a8d151229f453f8a8109120b54844426785820adc0ff82bd04fa02c438285611b4e1acc35a8de71a5e099c0f78a8f151a2a2424485cf2649158601d82bd055e096435986b515222a8c5528aa105aa17542a9455780c60cf4058804f00a2155c35a8063067a02c455f86b3157a013c21a82b7057a122425184bf0fba20b42b0861b04fa2a7c9be8a671576112c55b45618d6a018c19e80b1157e128c02784350d662af424484bf0fba20b42b082c1056e52e436b91971505158635a8063067a02c401d8abf0d662af4027843500a20b0415780c503b629bc06182d90b0a154c2abc4d91571154e24484a30e4914ee8d183fa82c70144a78804f867a018c02781631ba60e04666416388da11ec0b183fe87270b3c6b18e5e82c70cf403186b501622afc15e82b700a2058c55d867b04fa2a7c17c85e507262a9c3598abd059e358c3ba43938d6a2afc3598abd067a01441578705157212241c985d30d7a29bc2c281dc8727128c4108829105a1f0c36e85cd0981058e19e80630d6a02c455f86b3157a0144334941307261794384870702c627343ba851ba2aa32f215dc8290e564e3a027c063056e0af4028833d0a3609ec058950f009e14eca7485c70575013e23a86b508f619ec903804e8a771ad455f82b7057a09ec54f847508f610b4a778ab68a3711b423d87390801) (q (ReplayFast.packedGroup 6 0x226c10d88ca8103083c10a88a480a30144180808101860a9c14681550635030e0288303060e07642858051060e0c04280865f06360c0c18282eb0036009408f80d10956030c43b88950c4e04147e081ef03e20542061c1730186189c082817f9f6e06747e040c39172082c47040a782e6238443b8627209e0674807408180a20c0c18081c700a20c0c18381d909f2142c0bf86bb0186186402883070602140432f808106060c140b980a71136230c470887702f6189c82140a789f2142c35d861903da20ec43a889510f612ac16c80a683db064c839820b0c4e22e2061c17f0d5e02040288303060e0c1417581b70636030c45f889d107a226c45b82d5044612ac24486bf104220b43c781ed0db9030e0288303060e07ec0bf82d9063606dc04080510606030c461887711ba088c0bd823b0a11030e105831b00a20c1441d80c310f50c6e02883030602071e0e388a085a30b642c783d91b65030e02882eb018505fe028830502fe0c0c068417f82fe0144183830303b3239c10788be82ff0204028830302fe226c18083031192230c358810503b21d6c98741d986020c0c464822305a20bac3c28d17054905fe2558051060205fc0ec831b11d624740b28cc112350c6e012830100360c1408f850b060e140432f82eb06362414313810506323f3a18dc6b1044650a4a1588b883b305fc358805106020bac0ec943311764bcc48341d9a866247a0bfc051095620c4175875b029e02a417586dd063a0d42040c05106060c04183830505d605fc04088bb137a241c434891f0186238a040c08100a20c0c180830705d61abc18d84a503b2242c45f892311ce0b540da8223054a1d6c8e941d986360764028833f06020c0c46483050036009408f810506323f4219fc0810636129419f8d1286a307cc0f88f52868f1104a6b433f863602040288301106a1d7c19d8e7d11d50cee418831f8e9e4e3a18dc051060a21620ecc31d00a1020604081b700a20c0c1808307060a0bac45b89b110c2246c46e80c3120505fea1980808187088c35894290eb639f2040c5e500a20c04183830505d602040ec80c3117e227445c883d114222dc31392bf1d1620ca061c0810a16014418383010a02197c18180c3041e2382061c5e5054e4fb4182830706020c0c2f281d901860c6c0bf81fb841e239a0bfc17f038f083c464417f894605cc0bf820f118505fe31382d1269a071c80740c39362218448d88dd0186240a040c05106060c041838305158e05fc0408585060e0c041828339067607ec2f6890b09564b7c418912f226507ee18f89048103142c18383010a02197c1818305067e0b6419c833b0b1e02040fd89051372238411184ab07890cfe10788e2867724742f688ea8673218c2f68848863f17b44c641fb8bda242c31388ea82ff26f44d9890710d2247c47180c385a212ac053c1b52699014618f80a700a2009400980f909f2142c359861908da11ec2034051863e030c02881fb10e9014618f80c3014e06dc028828b02fe07ee0b988a682ff1ab435986b502e621ec44b8899112221f416a848904460be46d181c7039a1e3c94740c38646014605381b7063e0abc35986b50a0e13e419285a900a205fc19c889711322244251858f067e3a92028c50709f21acc2d480130a1605dc28c868104fa07ec061833b10f621f428a8de70b62014219dc0cf0a6907ee0b9887506a23632053c31f055e05dc0b980a703f60a34192868d04b107ee053850109f215a20bfc17303f605fa053c31f055e1acc28384f902ee05cc2d480a704b20a1c146816502be0cec061883d116e466445c8dad11410cee04686b302e605940af80cf0eaa07ec19d8d98814f0c7c157860f068e0c942b6824f02ca057c02785010d6a4fc427c86b30bca141c2d4847f0026008423a84350892120406180a701a63822240c6b30d6a22ec45c88bf103222ca23ac0250036047c28384f90d6616a423a847b002600848c3842d014e030c41e88b723322284a5694d6868f1acc35a8532863f05d40bb831f05c20b1401585850026008400d8157014e12040ca9476863f0c7c456433982e6261a18fc31f068e05d400d817706720b121a3c321063e1e8c0678173039e133218fc7a3068e0c7c16e85ef10ea257444e45ef8bde05cc0e68846868f19ec0098175003605dc0b982c5064a04e40ab93af027a059404683470eab20ec44b8895112212443d8844329390d1e09c801300360a2c146883b112e21d41a3887d10f60b5c35787b1036a0bec3aa467b82ea05dc19082c50646006c0ab808d02e64ebc09c81651076225c3d8867b11221294248874f112a1f7c6f747a380561e8c8a949359ffa069481b47a385ba004c00d81730bde0c7c27f893514fa035406480cf00f60d641c78025002603e4619817b15763e2c7998f890f463e32619c17300023d047fa8f0724c6401253ec2dd0bde24d44aec31f05ba05cc4238025002603e40bd819d03522aec7494935843222723c9c4910f074d1c89945ef912e124416e887b063e057c0b2883b1122342c252874d0eae44ac41591d3229621f42f788948db7169417394828d87006c0128177024249f409245ef803600940bb830114fa17ba317cd55273917be0bb8cdc8aeb1be46ef448585e20bcc43741e985da32aa0e4c1770616046c3268284836f06dc07888f8836f) (ReplayFast.packedGroup 6 0x251c0b387b5036e24f213bc2db105e04f6248817502e61ec4685808d228e23b2012c05102e60b3401282f104ee4ed43cc879b0f4244ac3a78d550f860ba409e848b094a446c88e812b097d0ba60ba817702e61acc17386db2906076c2c2808d00560924162831112f90096105885880430c44162401b818a076a009c0130036009401094a50492122c4b9427b859a18ba028c051114a087443a42778a664ed212ed1fb03e64d5a129c50709f205d40b981db06ae520a01bc03711bd092624794a4848306740d5906a8477211c0ce81a91d59085e251937283c71f7c66b41b7978a06da0e4c2cd091e050a0bfc5b51c8104f604089ac81a303440408e0081a323e40e480d1111a4e3c4d481318e9e1f7c48840d183920c2c47c831502ee1924068828505d203ec09e87e9026205a618f879a8263122c1668173062e0a7c6aa874701e2244413781310352222a09ec757271d02060408447010204f411d816902fe05dc0b981e3042e0904153827d0cb220f445f424182e6090410d88a084830b341768e7904ba19ea0bfc17f0c3105a60bf808109f2004c012850b067208ec09e8168847705fc09e808102ee05cc13b85350476095c0758241059a05d40b983170f361d3c419813e848309dc166850709f222ec18b8cc50f3625e43a7813f011a0f842d483c8847702040bf853505c622ec15782ad010209dc2568cc512f212541f58253090505fe040813d036e301c15382e302fe0c5437c827a82ff0c549b3827a827b05fc09e861b0102092411d417f810213e400980250a160ce40bf8161010204f430d84ad0a0213e400d802507d610b407d811f04ea15a412082f1043a20ea120c6b5059a05d40b983170f361e743a78749080203ac12091b3026234b444b417f82c202041668485062e1e6c3a7817f137a091e33d833f236505fe04082cd062e1e640b084ad07d6337c3618868827b091c040817f027a09260db8289036e124425682cd0036124c1f5860f246e233421680eb231e1e6c3bc85751cf2248a09ec08109f2004c012850b067202040bf83c505de0bc41758247095a004c00d83eb085a117435a824901a2454c09e884288bb0bb417984850236248a1e2c2cd062e19ec3cd85e50e9e0f120bfc247010208ec0bf827785e20bcc1768869137a142448f417f895a0b3418b879b0e9e0fac21680fb04ee046c434896708ba05fc0a1833f8bca0cfa13bc4ad07d610b400d802502c2047a11dc2cd036e0a2448f82ed062e06dc040840b059a1e643cd912b0e9e183c11d865c848f020413b81b70c8e19fc4c98247043a2262123c819048e44c213bc993010213e400980250a160ce4166817702e609dc32c824901a2133418b867b0f3617943a78a1b04bd09de18a85010a161c2432f82770ce61b0e40c8249848e092489846738a0213e42b4801302ea006c01089b9113220f42ad88bf1cd639a417186bc8c33020429ac4f90026009428583398c3203e4898417f859a0c5c33d879d1366225c393855b0ce505a6171821681031b0c040816102d21244166817f10561afc19c82f11c0e501447f417f859a1cb43ab93b5236603c4424416982ea05cc0bf87b1011a451c0b4417f8eae20ac899858502ea05cc891816982d20bc429a4169859a0c5c3cd912f02fe381c29a408182d212bc37c845501021bbc283850102ea124c9d584dc81030c44153831508aa1be4257817502e649a406981db010120e637c8cc2906702340ed46c393460b34703865d82c221a213dc17501025034100425d8bca1e6c462825c842f05dc0b982591106095a0bfc7d7116505a60b481b70a02006c012850b02ee05fc3338289180e0a9c13d81610241078e17982cd092219720bfc169036e009400d81e3024a05cc10b82e30d86247c4d189bd112e18d4084817e8d8706dc0b086c290330bcc40c46c382ee05cc24288191352248c437810909524804075860f04bd085e0b481b703c60b343618161090a085c18b8799105a299c703884e90330b340bb8173092219ec6dd87788d8705a40db81e3059a24644d4912d02c2217a32ec67b25f21de210bc8bf042e22620f1c2890d8505a616681691032078c179865d107226cc4ce84a7111a0cc4063867b0f32145c41686dd267e15cc319862d1af91b0e36182808cbb078c179865d11d2268a32ec1e305e6142c280865d059a05dc0b9849111fa19ec3bc85e50bda03ac47f825f054e0584a1e41e3937a26e4248817502e620f445f88330e9e44bc3d891330faa02342c281e3121520ce1668832907b0b3440e88338f364ed44194819903226a449184610f3244ac6a2883382c221ba40cc2f306621e6441688192642260a40cc99d14ce2472129c013004a461c235825301f114ce3cc912b105a14ca3d1c2cf2769078e17181e28eab12948e946ad8912397a345d4490f3119ee91883168c4f110c9be45f18886056a2f7c43d0c5619d2068c13901a114d610d883c8a6747ec97893568a2b3bbc7f481291f4914261858177023635da266c2f105da213a240c4ad088e137223dc58f1a3511d62528443091212fa236c44316490f168d9833f81d644c218dc49310e508ee48f89a323a644c422e832e841705d41878e5c83f70fac22583fe83db0bb42458caa83b320b40e3c4a30db9054634587e681a31ad41899152818717c419840818102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcf424786ab064e0ca4434816110d621c442982f31956212c5e288650ab211143cf8330867b0cf435587bd87aa0eee0b08852867b0cf41898311042a211219ec869091e0c9c19587bd00a20cf4173888b0f8a0eec04a8161107d222e166872d0eae331c73c88a290d30c9c195888a867b0cf40b0821b107d1ef60b0886a877321a44b586ab059a26541dc88970f7a2244358896507aa136c1938df28f7b1bfc17886ab064e0ca4255896513760f542ac8317088a1e7e3cf87bd0705225e178848f0fb6225c44a8890912f1ac4655890c8773123c1668ccf07a21bd4193889720fe1f6c18a832706560a449da93e10f3616141dc48978dea1aac1938329084e234c98890ba9123123c166889690d31aac3cb858d12d51e5e4a9896b064e0cac1ea87968d571aac409c16110b51efe3cd833085370a6c952477f844e3a3a381c8690bca34ec23585850efe475a37ec5e50d82161469d46ab8dfa114c35583e3199d1aae4cc86fd0d561c0c49886ab09961bf437f84530d17263c47e83310d162612355c3e308a61bf424b84dd095a224417f896b130a1d9c45782d710261d6c3a786aa87731efc1dc489188a61bf445083e3092e137425681651121228637e870309561ac4196832b091e1e043cc83311261224644884ab0d620cb419589370662123c9b2489189560bfc3588107091e1f3a37ec3e3132a124445088a50dfa114c4ca849309ba12bc4d58107093e1abc3e782f11121229645088a5020e2612452c4ab05fe265435784910f9d228637e84808f9f0cb419584650ec2053238dc4a9293e10f43ae87cf08291bf64ca86fd112a1bf438d47a38f321e8a38dc6af08a60cb4195849105b61e0438d874d0f3220843ad91b31a161afc8e980eb0bca22844528107276a44c449b48a5a61e05341788948914303ac450930f121a348449248a182560c8c19390788dfb1abc196832b09220b6c37e83e306660bc422984a905b619ec18b80c70bca1e6c2c2874f1a7646cc07591310b1a25ba37ec6fd1261227632c924a9133124444c489b8b0a45aa0e8c49503a1226616786af112f0cb419583338f020cca44ac4ab133122460b28948911716343cb4889895e1be426e4415865a0ca40838414910b0b74904487d98e224d20e9c1d3048921ee2218c4c90ef4c3430a8dbe86f30de4867836121c10de61bc836d21750976895882d04b921d61138d5290e70cac196871a90df47dc09f486d85b636ca434c4991c321dd407588291fda4762431c5990161218624d817682e70c1c170849d02e510460928282881b10442068fc490bf06fc045485980924f1a428c0bf0405213e37d82b090471be4411484d9f8a3f3c2068fc88ce714a42bc80b08027004c3394173802605ca0bac01302e905de009817683af004c0eb420b8026082a424c01313811d960098764908f004c49941638026058a3d6c0130f59014600980509087004c436483d80262132117c013045d001600980048e8b004c3a2470580261c12135c01304d51ae600986b88d3f004c34f466f802619ba335c0130cd5190e00986428c83004c320433980260ce22e2c0130b89100600984008b5f004c2d7458b8026162a2b0c0130ac1155e00985568a1b004c286433d80260cf2133c01304cd02c600980b08053004c014483b83aa063202ec05d24f520ce0d48eb8905f068c75540139112086400948198c8e36023eac42705291ede30392c4856b0ad423b86ee8f3b01f401b471f8b1a031a36dc3eb088e10b236cc04908091b0e24e86d28017015c03e800a8d5711cc23891d70db2461a33fc6a503021aaa092c011001a049226ac4d5072240c2339c13b0a1a52da32fc4a325c9197654d8ae315ba04c6098938e8c5f1284566461f91ea000230cc30923f1173616687990f3644ac3a7911b0256050a2dfcf9102523b022bac309255114f618692e283ab00ec0ea453582723c22299c36b0e3d142e1b888848903124c240450980a614f20acc49b02b1000e22380028a0f12cc49c450185be4d3a27cc30111e1011602285b0899b1274a5f42538566094a041c3c101050abe29393c483bb0abc0ee44858b3a35aa22ec2db226d10063598e48878b0c240ff435785ee50aa1a8c03b22790ce614485cc85d3148c3db42458076091213dc2e723c909de14593da84a70b0430f424987b22ad2105c4b12376160c49941d7896224cc3764177896205d6170830702e71bdc4a2819082ab1bcc01f40d1860e1bec9b340a78e22109a040c48915a5014637a81d6804b0b9c2d2931480270144283850102ea05dc0b9802500260b7ca4181db0b0a00ac0688081036e16fc18c8301063a029c062813d86a23dec0f79070814f0b7ca41858500560344280850b11ce23240aa865f014d03460ba81770d6a0c1c162408185be094a009c02500a205d40b9813d2906077c89182e7125e23e4046808101a20bbc051801281a302040b988e311ba09ec24887b111921d5c068882b0faa238209ec02500a205d40b98585125e082c15382eb03b6023409e86db042a092446b420b8b0a00ac0ba8177027a06de359941e827b094c17188f9042a020447188dd057644ca012c02500a205d40b9813d05be006c4d3413d82e6082c0db8941027a09dc3ab89291056028ca0b9132836f21440ba81770d660b9ca41858500560b141848311121e) (ReplayFast.packedGroup 6 0x2be1da87ba80130e0c19383290de61f9c6ef8645114242ea003c79b0e9e1eec1dc911d01d61e843e18669091624446858007001205644ca40098b92269424d8796800f1eec3d087c312222614274866909da1eec3d087c312221724271879b0e9e122c685912f0eea17cc40388110c721d04195832d0f321abc3c083b9223a0e0c1238009000e191c541844b02a602bc7b984b9025e3db406a8e9087731e843e1879b225e1d3c15687bb122224dc1f5844b10ea250c568845d093224aa1dac4a113090e0e123885a856b1eec19383290ab20f643558382855b091c0af885a848f1eec24584a5048e0ab415a879f097e1abc15087dd0fbe4dbc895874f01f621944a181071a16474c4d2890912420cce32c86ea856b0ad43578332856b091c195832d0f76122c252877b10520ed415a85e50eea26521dac7bb094a122c43987df06560cb42328757055a091c07583b9223a2444221881313690ad63dd848b094a0cac19684650ec2091c15a82cd05a60b6c4a189091a42474c49042b5856a0cac19687bb091612943bd88290b0a44cc199c24713290ad63dd848b094a0cac19684650eae05140468435292e21cc3ef84c107a21dec4148247235a0ad48998994856b1eec24584a506560cb42328757028a21cc3ef84c1076a0ad4495833305ee244c690938f11e50cce3dd848b094a0cac19684650eae050c09587ce856b0cac19687bb0916129419942ad848e1eec25285c909160cb419589bf0d5e0b6c1dc84650ef621cc3cf80eb0eae20a43ef8435028a1dd436084c1011a12342f2858507a239944bf42478f7612942e4848b055a1e7c25f829d0fba1f7c895874f028603ac1238d0b23a62434492868b0c2a34844a44247828e1b7424d8177048d0ab636e83eb093610d438d843f09621b2c9cc82ad0d9e17fc3b286e9136e0ad23b2c1630eca10a2156c4b1054e0ab4377939503ad1b2e25883eb09361acc36591790c220a9c15681d727261bba21fc71b09361b743dd84a50b92228c4dd843f12ca22b40759384915b17243ed890d05a61eec2458327065a0cac0a1874d1c1a1e02451c5c9286600fc4a482e70436230238dc71b10cb0c540a38247848e059a38dc5c90e36228c49f86f713751b7645686dd0f76219445684350f7612942e4848b065a0caca1988b308ca1d843ab88b71292527c4d548b78c0e1eec2458155058e050c075840491671eec24582a11bf22612456c6dd0f7612942e4848b097e1f7c3a7849b115a4e3c3cb48ad8f76122c3cf82a11bf11b760a385c90f76122c12388a30f3e0a849b781670dba041c4d548a388861eea36ec3270dee38322e4c7bb0946122c196832b0d623d24221898f0f76122c45187571a161b742e447bf8c9a1baa36ec7bb0916228c3ab8299028a02340a180eb0f7e128c196832b27121f7c26083d10d623d2421a877b105250cc9d686dd114a242424688f28dbb1eec24588a30eae0a640a282f909460cb419593890fbe1304358877b1052248424689128b930cb419587bb271220c425186dd09161ac43ef89110f7e13043bd88290b9244cc4569433134922b63dd848b065a0cac45187571a161ac42518f49115a1104422860f11f522be30792c4915b1eec251832d06564e240f147bf92621eec196832b27121efa453c49b04ce1b2a452c60f1a41228e3dd848b065a0cac35884a308c922868c291bd00d609ca44cc2870ff50ee6196832b0771225e31d928c912b126c36786cb0552167c2cc85c510923c34321440185c21bdc36743f187e2377215ac6b50dde0ad41538401090615e48bc484b9b020fac25a8273109610b2448c4b30ac20572445c1bd0376493a43ac49b0c0e0ffa438c439130921ae1ef886988d60f1a432c439133d160616784890b021ab242bc5e51a41214e25883eb062615846c0815d2872212e21984490ed521164b592c512a5204e4d280d112851eee12389888f3f0cb419584a51e911c6e38086f312911aae26187bb0fc102de05d80b700511a2e196832b097e1a2c3ee829d0f011a5e2d2926e8d170cb419587f105423d220bac49b02e9105634b869d0d9d0eee14488748327064c1384247848e059449843b9a36612447d7433d825646ca123c79f067a1aac123894d077205841f0885305e21c6c166831712ae1e643cd84ad07d60cfc66f83bb12bd0cfe897874f23660cfc3ba43bb999e25921dcc79f048e1aac22389570e360eea123c81307720bc43cf866907c20b342228415130a12b4223868b062e26643cd8ccf0e9e091c4ca46db895a1b6a1dcc3b9086a0cf422388448f3f1e7c4c747c58c2a0d4a3cfc33d0f3e058422a87c509262224425897e8f8b0f843e2484b87c212543cf81610d562594438884b087626ac24086ff137e225444c484b90e20bc416684151356120437f89bf119a4bd2422c41512dd20fe37f84808f3f204c422883f1096120437f879f1329212e20a8984908b0584249885b0f3e20fc21a8845095a137437f8994908b1aac42289528f3f12ac248879e908b10ec4c2483f867a0f844b547c5867a0ee442b47bd891e32aa3cfc2cf06560cb435883328f2f26ac4808cfd133d0cf619e83ad07721e5c21a841509b2123c1788cab088e1f6c4804415895210548e5949e8f2f1aac19e8797059a0eb41dc84471c0e26923cbc3ad0b1a1e5a19ec6ab0f7a)) (q (ReplayFast.packedGroup 6 0x252616687f088f70f5c23d494781e248024a2ccc71629250e2219324928311ec1eb8c3c927f12f40828c1a8b27331c58e45898b1a50ba23dc47b24a9023e3d891330126023c2c485930db924f610d8ae69273036c0034937837606f41d5493181fa001a495c6e1239a211a492cd0b1411236e2528a2c91772c746768c468f1b3dbc0f790648dcf122c26187dd0fbe20b43a78b190dce311c9be8bf88dcf331c58292bf1639192e6638d0b15e911ee492878d125611ec3258b95172622ec17984a3059e130449787e917221cb4a5e8d1d16ae1dfc5b3464b84222b0223dc92b171624ac492878d05de192c595847b18f9192e495878d11b60bbc259813909160b34655892f17a631ec17183eb0c8e377c40c860f089610a42a786e7251a192c202492b8f1a2494498848712560bbc24382cd0e3e329c25194cc926b0b8c3294933967633b46514931842a2e740ac88830e3d24be22194c6924b1e344948487124a1e3410a892b973e008e2518023098124a610a8b8a924b21943c6821517360b3445894c916b21fa408d872d11060c5a490c7e9059a35823c6c78d28b6248461e8923989e0b6c69b88290e56112c8d98d0b01d64e345e449218f1a30f443d8c4f0986247e16d94270fbd236e189809f01320314448478d8f1a30f208dc313023619643e7478d96ee1e344328487113e31423c6cb7711b6121c3c6889f18b51e3646d85c3096e1c3c44290ff019a483c22184c311621f7441684b70e1e1e343ed8bcc923b0b9430986cc91b7313443d94c911621f8c3f08bc90e521c9c48e88db0b66360430d867691b7236c2ed491d8ab62aaa48dc44309ef128c27b49198b1a2d4a442cb770b6a314238ed2f70ad1194e897871c856f0b7c11388851c420adc08e865325c1245e16d9272922741440d18ec6921f04a40d78fea921b52d4000471da63a1c72485c5b519e524260d781a320d5241e0d781a9207924162ea90fc920711042218b8691db23b42b44901856e076a2bbc5771f5107760ee82df1b220c9247fc2df0b861ad41838325040e0a4c0de917083af0c1c0eb42078b8634fc10348fd89621b84219446d994a329c2368c1e91f7474c60446c78d8e166c927406980d2464247cc24503b523d632c84f891e727143aa8a7e91e30fac69a48e191c22e6a477c523276d23b61a48549085d23ae233925891d30ae407482b690b74a3442d48e78962396a471ca4729ae3052470cb9f26fa2da246fc1bb0115216e42d85c08b4f078446185a691bb4f2c0f048d7a1423b1c0d39050904b13c441248d3860606e416f916b118619942d348a99152232e2e585d521e5232690881de834b3a240d28e86918b276444f89c49187078429581da918341940d18ee6917f002c3c848bb8912121c5c9423d844603c411e48b987020dd47654255a58209548c348b78886316a310c4b10b361684310884723751ba642386e8916703d48c344858dc21212456c6172581228e1f5842900da492a450c2f305da28a2441c2ed05de2da2382c49d0e091216242884690e7190c1054871a58a220c9744813883e204a432c6f31bbd1aa617d8832813b1aa404e802890b706f40f040218d6a06e401048459d7e068c82246e78d6a1b9c71091de90671294a2c48139b021dac13947f58c22211a3f6c62104011fae08e811500511f4e6fb81da8eff0a243bf464b8572192a3e7c22705091e462d1859d01611aa63c880288ca7196c32987f48d1f1a3c34e825a8d431a8412786a8848700ec12147bba6da142c70990b28ac7158c2b280b08f3f426c7e8812d1d8d0de693b83fe82170de40854797a72a12123c8c2b71f051e3662692bf17f51e0611681b68ef7076c0ef852324191d9641990028ec30f74229839a807f0b9c01f475d8b5e53123a5c5a10b3602c2397c4f520111c862528a488dbb1a2c36e471d8e9e449a38dc58d0b1e2cb238cc3dd08a634ea35bc2f305da3092005c6b7235d001e003800a8e27001c39046fd800e1c4a36ec0070fa51b6600387ec8d97001c3c846ab800e1faa345c0070e39191600387188c7306ec33745c9a30a0e722a8c2ef195513b62218c9689d336d43a544e385aa49ca25cc6fd0d7d12361138a8488cb342c5dd445d81f6186c3758b5a887f0a1c9e187dc877302a44d342a58eb61d74152878d285901461738050876b18542024393852e0a021c1c28d0ff50cb621a8702865721b42e5948c8653015c05583278e9e44bc00382db092246cc0a28d3701b600d491f42b5831249ac36c42ad8c361baa14ecd7519ad091e3ad8831197a4c3c0a9c61b01f61baa004c499107a4762003c0090f76110c003898e815f15444504009800e263c0a982ad0f76122c196832b00123d2435782a1053a1fc44a1400982a60ab43dd848b015e265449882db0012245c73c82ed0f361e8468d8393294a1d3c89787c30b0a179404691b3098603ac246930112d5054e3dd8247064e0b3415a8153015e0024422891707ae1cba0a9c153064f0ab44984247855a1eec12383270c2a330447743278f76122c3458247855a24c41938247015d0c9e3dd848b05da185465588fa848f245c004c0090706056632c811b1095054e3dd848b0d1500262e48998800f17244cc8009132a001c1c181531506046c15689311a3a245a0a9c009132a1abc3dd848b065a0cac05788711e91) (q (ReplayFast.packedGroup 6 0x49c06891d3032a227c60f41958c9a0a2c1404127824e07f423d82b7090e129426087dd22560bec41980a9029a03ec271889d086a06540cc84b124961c94929878c832b121c25284c10fba44ac17d814d01f6138c44e8435033212c41f5842b06960e1c1c4819511f6110c49948fb91fe3b0c4c7489d886a0664258889c91e7121c4b2859711f50ade0fe847b056e23cc4b5893f05ba121c25284c10fbe44bc4b2859711f6194c1918e4511fd24fe23d81fd11e6121c49f496b91e60adc24384a509821f7c89789650b2e23ec49f82df0fbe034ca5b865311ff12c419188ff0f512596a6b8c1c91f7535c58448f3856e129424384c10fba44ac17d814d01f6109c32c832305010ade0a384b70e0e25920ccc4431949049e23d82b7024e23cc093847b03fa0adc261815f0fbe44bc5688a02824f11ec09382b701a223ec0cc84411711066624384a509821f74416819926ad23ee24384a509821f7c897847b03fa049c15b80d111f62b445d948fb890e07f415b88fb0e52121c252891f098123ee24384a509821f744168cbd0c3644ac98780fb08f607f415b86eb090e129426087df225e25aa479c15f119311044fb441d86020a2ca0082a91c790ade23d812701a20adc243898508392306252844111f51f8e2208a3a8c3b4e3c507441d8882319a15bc47b024e07f426187df056e138c89780d102be23f215bc2b708f6049c06881fd083a0a3416e84c30fbe121c271861c883b121c27194d70839138e243889e856f11ec0fe812702be130c3ef874f01a2013c27187e30c9a0a2c18092e1022a047411382dd02be0344422860d002614344648183056d1f8e26187df225e121c44f876b94ca501c50c44e3824e11ec326848728ea03ec37584a503fa034444f8ca709c62f92394d4d716e1187630e8677a9ae30c230ec4870e9e194ca6b88e08bb7110c2208a3688db44bc5d98bb10b2e4d74578865316c1049e243847b096e049c0af899108da10d4481898712de0fac25887a901f61dac215446d88da11ec183812709621bb430d87a90b66264426187df225e12dc0af81fd090e176c30e838507ca1e3406488c08c3b12dc17d8833015225f22edc4c30fc21c9c3f1872911e6264c33b85db0b1a2eba236c4c30fba264423d812702be07f44b9846d09861f7c897874f0fba20b4895848712e625e4a6b91fb197a4d5c9878b6f118e2dc402b85390c3a03f4047499188f6121c0938427130e130c3ef912f02be07f42b6896b12cb121c44f89648ed71dac4bec3e50f1911b612e846c92e7130c3ef912f090e25f447ecad114c921164b98982824f07f4243847b096e1c1c093843528c223f442280fb02be25ba422c4b124964c6c1f2832324ea211247ec3eb0962196447388a311f925be2218441146e224c60248fd886210a2392c96f03e607c47a7412788f6057c09381fd08f61c9419188fc91e71f7489588f291fb12dc38383eb0ade130c4c7890d108a010c141807b00ce23f24c7c7df225e2b445694725896e0f921c2cad113ad049e4ca84b703fa1c1c473856f090e049c14983851d860f944c743858762271ca6b8a90824f265425b81fd0e0e11ec18384b10de21954327856f05ba0f941c2812708460c8c4c78777009e26644ce80c5296e264415c89370e4a0fdc9444991a96e076c1218990933b035c037850c933316b44544997939a535c54f41878c2e03dc0c34995896e07f4383847b11ce15bc26187dd225623cc4c983e5064642324c9c55d0ab62e1a4c7c0c912de07cc7aa493f85f6535c49f8bb9274e30724c6c3b1142d26262c6859113d925ae1d88ad116bd0e1687581f120bd07f623d943303fa25ac243838507ae261e4819499130b0bf468f81998882066227bc2e1090e28044b984f7076227cc4f88301261a1854143822712ff09642c2802b03a9256e1d88a1891c3331c588441d87622f0a1c2c1fd12d611ec243838512b6057c44f841d07621f6c5ac441d87620c8c20e830111c1107626187dd11c227ec20e8b5892b707f44b5847b02be0e14243896512b61aa425e495b870a0b84359848712fe2e24502897912b60c045b08323261a185411385850b423484989802b01ea0ada4c1ccc713dd25f644f8a0109ee22c44f9856d13e125ce24384a3113e0a744ed44bd940a2bc4252829c83fb0f5c23d943312d611ec0fe84bc92cb2944a6b83b1183e15b45f244bd897a110c0af848711c215b44b2889f07622d624b2c3b117c907f64b5847b12ca07f2354c20f167d07f625e844306460c740fe44bd890e25ca0fec98312fa130c3ee848712e607f44fd8b9f1c7a0ec41138b5883fb130c3f08727090e1aa42da81fd14a212f41d880fb17ca1bac56a861b19f1260e2e18449212d25fe243889f04262b524bec48711c1231610988c492e72e6c44f8ca48d53227c3548a5091c3238444f897292f32dcca6b8a0492e72944a6b8c1e92df418c0f78f6a92d7218423d49678dee1d2c70894d892cb057c23d486b893221aa43bc2e510ed20ee295883a8b9b122c2e648cb8646265a409c5d7119509462108812847b0b4c11e424384a2090a450c2f11141233616d88cc8ff31bcc3fc467b859a19ea4afc2f112cd210e171884292bb0bbc1768b6692af290c2f88a4692830bbc17982f1140924a622187f088f711ec494894092a70b34972494d8916) (ReplayFast.packedGroup 6 0x85e89788b117b652ec5ec87d71b1e2bda0cac48b032a085c2e9889916611d4e4f186e785ae1d4a21fc12700461b9c51e91190f6a302c22184a30916330425f843f17a51b9e01186e714791d4e0a186eb81d6185469046e798f6110c26187dd225620b49878cbd01f61b9c3da861b0dd6302a373c8b117a5164e9c78bb68597342c50642179a162f5a0fed12f16662cc49ae848d15ed06465068cc11485008e1eb80230322049c05f920f03fa085c432892f05960bb466289731a362cf2165c6e71611085e0fe8191024e261410d80bf241e2cec22184c30fd21cb42308b0883fb06440af821703fa224c62642178322057c0118865090e248a0fec19102be2c544978126812b128c628402387ae049c0c88095125e085c05f920f004607f41f5844b10e907f610d8919162252cc5a94023890e008a04ac3d7024e0644497815f090e0b2c58e85930b220a7404a81fd0ea50b2e0938191125e121c25184c10fbe1d3c663815f1629085e0c88127061e02fc0af920f042e26141eb82ca930b049c0c8892f861e398210bc48723f20f5c10b46e799da3072165c4870dce0b2c4c2892f185e025417694a4930b0b2c24384a3299d1b9e0118b5116220b344c242178dce110c45b82171631261e25182f3125124be221892f09860bb43ef874f11c12616176892e92fb2b947528a7a92e7163459e496f86464f0a4b5c3092411259e10e89d692b7086c4f2493f817202f40144933843a2a8a495c21b043a29a20c8c19124a9210e1448f0e8fdb0a24421462195a2313a2e6c2cd0b9a4ed2237c31109624d8c376864f0b7606e4173846f0e964cca237c2e7062206e4310846f0056161489186d30402061430086428c430c440dc8621224606143f6491f949e33b44f2476b8bca4d5215dcd0b198e2c020c8c19101a20aec093876b123e50cc532491f8ed60c7e251943311ea335c1c187df063e285a3b5c0d10ed61294a198487053a335c5a987df07061d3c6858bf68ed750cc25283030ed644aca0591d3057206e448f893e8ed712943b545f78fba1f7c895874f23a623820f1cd0b198e2bfa0c8c2bb024e078c18185f7032224cc495844307ae53243ef87e10e9e1c9c4c18cc709621bdc376861b2656270a495d11f125524ce53089ed07ae224e4998cc6832317dc18181b9149e1acc4b3844307ae53243f087270322224c4ad496790c2298a499c74f0fbe53222fbc487094624cc2fb89651256110c9be829d13bd259635984a30606121c0dc8a4d08864df46608893140d17de2438a270bee2982499c4a3090e14144958443097e1f7c3a78cc713c924ae14e89ea91eb0a744f645058606121c16f81b91132141430c80bd002606dc110822d0a1a076c0bc88f51982283a47ac26f1429141650b8cc114c1109e1eb850483c7129415d81270606121c49581e311ea24cc213844329ae12fc3ef87e10e9e1c9c66388e109621bdc3768a6b0c364caa213c4a510c2109a499c4a5090e24cc22194d7127f0a7458748f5894a121c47a94bb127e110c25f87df0fc21d3c3938cc7123652ec143830314f6156ca28861b235524fe14e8b5091eb1294243893f1266110c25f87df0e9e331c5a988f5160124ce14e8b4e83c712940938303090e06e449989650d66078c22184bf0fc21c9c0c888fd11271fec23dce1d23c216146ca93230a19064618184b10dee064437685bb0c36193c4b341e3890e078c685847b020a4464449447b985e2efc37b847a83c712940f14965824e24cc243896b088625924b5d1190a0a30b249fc4a5127d078e3a781e2926706e416f8303090e226449994bb0c3202f400981b7044208b428681db02f209bc5f24933894a24cc2218bf5127f36f466b4933894a121c25f87df0e9e342c5f1492b894a0c0c243892b0fba1f7c895882d28161d3c8e9930f197a06e46858cc701f6186c57c86eb161124ae2528cd69067342c66389dc857720cc15d81268ed71f7466b42bb81a21aec67688fb057627bc25183d7131221b215dc8fb01a21aec1c1891709461dac15d8a18923f0a2c71e491b9a16331c58148ff820a0bdc4a348fd8fba1f7c895874f23a623066858bc29067049c41988c091f70b6c4d048c1918233b448b84a513d5230624382df223e446426091590fbd20ce221891f10652276221883387ae130a3d4d40b270d17de1eb891a88f712c418386ed0caa193c0bb846f0f5224ac3a581bd03b9109e6178b510bee474a1decd0b15ed06566488c8f084e3042093c12717160654093847b077a12243e043bd832a049c23d83bd0f1b034463f43bd88f6049c0ca878d077a1f0663e886118fd0ef617d8c7b18fe110c23a94d726de1f7c60580fb225e19641de4195824e2e2c093847b032a1e360af8a3c832b1e34093847b0b6a390407d8105032a302a3c6c1271716122c17e8c7b0e5316d44a147259a162d5a215d43318f90ef6375935d17a50e1e46084be824f0f5c09341fd8f820ef2093c1fd024e11ec0af89fa83fb11ec1c380d1024e07f40af848708561304271c4a314a110ae24387df225e227c47e4387824e07f423d838702be110c530858d223e21b21c3c12703fa11ec0af84c30fbe44bc5688a4e856f2b444c64127824e07f424384a509821f7c89782b68697121c5688728856f2b445ce4127890e129426087dd225611ec17d814d01f6)))) (q (q (ReplayFast.packedGroup 6 0x44bc17186531406084c1c244ed890e10e425084bf0fc21c9c3ef8df906720a643a7828705c6194c0a18baf01d634842f29355151912f618f8287011e008c236888102be12f427684a50a0912f601187df225e12f4171865304262b6a25ecad117490c7e2aa8023063e31242438439094212fc3ef874f0fba44ac30c80a9017e3444492431f8aaa023c011831f02be023c250861d0d7612f230ec4870872128425f87df225e1f7489581b9061a0adc9eb8d10856f0f5c15b431f863e057c390431f890e13b43ef874f063d155604780230aaa18742aa815f1792121c25084390c5336f425f461d82be31222aac555090e128421c84bf0fbe1d3c30e8487094210e425f87e10e92117419c80f116b115561d7872109d9141644e8a5489db121c25f84ed189211b616f8e1a875f1f7c3a78487063f342c5ee42eb928252f2150c4390fe1084610d89ee811f141418f8023011e084416682a112221f7c3f4874f0e5a39e447042a18d6e09166628b468423141418f8023011e326c24384a1087212fc3ef874f062a12dc48d911d01d6091418f8487094210e425f87df0e9e1414663912f0b122d4a047c487011e0844250843912920baca588e611141084624382a105c61adc61282cd1cf252943cd87a1011a1d3c89787c3223a03ac1d78cb30d8208442c29151174d0ebe1eb84c3086a0ed2108c21115b90a8615084a1087212fc3ef874f12920bb446042a18d6e1f42047c4870cba326c2508439097e1f7c3a7808f062a12dc88e80eb048b0eec130408f890e128421c84bf0fba44aca4f87f30fbe1d3c11382cd028a023404789d9048a2a3a047c2cd090e128421c84bf0fbe1d3c0a2808d0fba44aca4f87f3044e0b8c42282451766023c1448a84848b0b8c0dc892d0a69023e1718487094210e425f87df0fba44aca4f87f30fd21cb442282cd0e9e051404694b7062e0a84175911d01da03ac3f08727225e2ecc472846d17621ab43608d550bce0ebc0c182451e9206ec1f3866f11d2013404786290aaa5142422ca6522b228123f9c2ef1291197625b821d0cb91f466558bec8d970ae4155825a844b08943654639859e49ca282c505063d17de31c8d248a0b0cc425187a10f86335a1ddc609077513de31a87d088bb10e49fa4451a2521f7220ecb1704322ab218fc023096e0c7c20e937902ce0a7458e892f16fe084c558441d8046121c0af94a3083a10e425f87df225e1d3c22e845115a213dc28286770bee260a33bc7fb06461f6a282c7df0e9e342c47e8a1889ef19dc532445182be121c20e843908a225e222ec4872946107421c84bf0fbe1d3c6858cc7225e11740f38ad113260b8425e891b09ee260a25ed403090e10e425f87dd225618644bb850488bb121ca51841d087212fc3ef874f07ae117425e83391089117624394a3083a10e425f87df225e2b443a78d0b198e0b7c22e8a0516c2264c27bcdf9050e0a640a180eb0c2a4cda22ec48708a30f5c19c88c4883b528c2438a5919ae0a743ee87df168e44ac3a791d31a1630945f68899174e084c56e431f890e008c25b84a3063e059c20e8439097e1f744168a6717f6121c2518439097e1f7c3a78cc708a202fc30c8b1488a3121c1eb889f16ed1076251848707ae227c14e8b79162e0c3c05f91890b6618642288bfc863f128c243815f083a10e449184bf0fba1f7c416874f225e299c22e8cc707ae227c56889df13e6289c18f896488bb121c2518439097e1f7c897874f1246331c568845d063e14144f2445d890e128c21c84bf0fbe44bc4918ad107ae227c501940309ed10760af84a3090e10744c7844307ae335c44f829d0fba1f7c895912f08ba2b444cc87f323a62c2a22ec9fd1322109a20ec15f0946121c22e8cd7053a1f7c20e89e70e9e22644c2441d8fba1f7c4b793c31c6a1d3c20e895688bb128c24383d719ae227c3ee87df13fa44ac3a78b41261e342c22e499397ee2ecc44c8b52884f121c2138992931f121c4c786bb132a28841eb889f26fa27f44ccc31f14a9265624384bf0fba20b417f94d7279a4d5c05485b307ae227c14e8b6b243e2c2a4c7c487097e1f7c897899329ae263a4c9c91718452646a198ba2931f2b4452b498d95a2289a4c2cd0b1421165e6278597162925ce2218cae92af121c6858cc7295a2d0c57d937d050e2c2a491c2ff1bf11fb6a198166867b1f7c3a787dd2256474c987833d18451b9e2508c9a86730bec6fc42c386720b0c3f6442b843a2b22093c2ed05e2287208ed45b29ae2fe2011c12708560474011892f0dcd224e166848b094a0bc42e687f0823b04740118c3c90eb342c5e3484381f6210a3e0ce7904362c1a3c6cc3d0dcf086c595453d8916535a21fc957145510ae08e9254842f1c04716411d82be008c08e878d004628f408e848b0946049c0118217087e302c8e9810508561d6c72082db225e4eca21fd403051631f49e193c110421f5c5954217894613043f987df165644bc3eb842a83fb11d40cad1730ba5047621f81952232110c0118a3d0916535c60591190886008c2458a3d094a12fc3ef912f024e1f048a5811d17a5065621f8023147a008c09384a5091613043ee87df2256474c605912f0e9e065410b811d913215b43a7848b023a1bdc3738b34823b22642b6828705ba1d3c25b870703fa239c19994a90a7a04740468157236d) (ReplayFast.packedGroup 6 0x1302282c4a30e9a1d3c3ab882d0fbe20ac9ab93b30981140e16d8e310aa616d438d93c1171913de815926d182113b6533810909ed135626a8439046233bc3f486250e5a50245eb44d597aa320c1648986897b1ac417e94b90f2a18b43198224891b06fc014448782be30fa232c2890919054e17f844326fa33043f7936f181a054c5ea43af81e24a6a149c4a511fd090e171813906160a24113933726260964710860d0486162c2fb42318942252a0f1c21b166d023e149823103c6023c01183af0de60b3424384651e5e12f448887df0fd21d3c3968cc71a1639e43ed8af2897b0b3459b8cc70e9e1e6c73c8c1688cb224c2438a4912221f7c3a787db10650ebe0f1823100460ebc48887df0e9e331c10e823114e50ebe59b8cc70e9e1f7c44e8c96870b4a242e2429383c608c40118293090e10e425084bf0fbe44bc3a78cc70b120aee10e8a788463008c04781e305760e1410a83af046210e4250845d090e12fc3ef874f039203ac3f4872d059a39e45b4818585ce061213dc31303fd08c604783af096a04e4243802303c60aec1c28439094212fc10a87df0e9e0b9c35a9485011a119401084bd093608c405f827b22a209cc6d486c6897b06e4189813905ce002c8a88e430e95119624384bf0fbe1d3c6858b5885370bb414d8e78830b1854113818504bd0e1610a838508ba0874543445d862639821c2c89314910aee0f1808f0d6a121c01182bb094210e425f87dd0fbe1fa4895912f0e5a527c70b845d05c611940dc83851a8e0b3473c8932870b08741c24465843a0854546445d890e128421c84bf0fbe1d3c10e8d0b1531109e3f4872d0fbe1d3c1668d0b1cf22f021d7c1e3062a495215dc2bb0626398410a8b96863f06146aa42bb8e4218e44498a5684d73f941918fc683c709ac047802303c60c7c1d78c490576121c25084391aea12fa15dc2bb05ca121c2508439097e1f843a487df0e9e1f743e681550c2a126c58c8427160a04246ff862b01d6105c1f38406884f4c3417286b51a8e15ec2d5852b0d3e06fc536821315d10ebe92a831f82be023c0f1826b075e0adc0478307063e0f3e37d8d86863f128418f891711e90c7e2438439094212fc3ef912f063e121c21c84a1097e1f7c3a78cc7090e37e414c8439094212fc3f087270fbe1d3c9398b4f14f2050c2ad80eb10ae19e21d7c1e304d6023c15b80230e42335c3ef874f075e331c47d8b44875f331c4f342bb890e128421c84bf0fbe44bc2cb429d86b24b6a0f1c26b090e008c0f1815f1892128421c84bf0fbe1d3c32541e3896e059c135808f00460aec0f1829c869706a481c41e3890e10e425084bf0fc21c9c3ef874f198e342ca19849b03c610043b58a688577008c14e84a1090e10e425f87df0e9e44bc15d8d0b079e44ca14ec721053a2cda18fc8f3123d0a4e59b8ced193109ae18f826b0526023c243802324aa0c4c1a583e5075e128421c84bf0fbe44bc31043e585c61ad437986090f9218142cd87f88697023c92a83131cc2008ca27808f24aa12d418982e31892121c25084bf0fc21c9c3a487dd0f120a541f2810906962a0455782f51bfe17bc95280eb0bca34a21a5c135026601c4075834a87cb2d8c1098a9c87af140c69f43af8a0a31521a5cec322221c72149c15f0526008c091834b0cee1fec2438439094212fc3f087490fbe44bc25b83af0212535c0998135070a0f5c1918fe51fd2243c1c883e4875f121c21c84a1097e1f7c897874f0fba44ac232898c8697023c15b80230246121c1498439094212fc3f087490fbe44bc1a5898d02120ebc09a838503463f0a1d7c293090e10e425084bf0fbe44bc1a5898d0212008c09187e10e920f5c1918385026a3f247e381af09aa3f2a149c15f011e008c14982b78dee1f6a149c42714ae0f5c56888290e561f0c8d994c9098603ac2768a5484d70c7c047802304d6121c62482b7094210e40dc8311097e1f7c3a7829329ae397449242b79892121c2508439097e1f7c3a7938f16aa084c5494293a71e2ed2135c31f05260ebc24384a1087212fc3ef874f0fba44ac16f808f0046057c09182b70dee09ac1eb845d02123f9406689a684d73444054933d0b7216ec13542b782be121c2508439097e1f7c3a787dd22560adc232cdf91a220a6405488d3011a05121d7c02302be1c842438cd70fba1f7c895874f08ca474c4c24293863e023c1d7888128660a4a22ecd0b140d0ebe01183af0696057c15bc4870872128425f87df225e0ada1a5c4870872128425f87df225e0ce41a543af82be0ebc3908cd6884f1294213431f811e1ad425b831f044e117444c853502cd117625e831f00461554171808f0d6a187422e8d47030a06ec34fc2270c2a197412f445d811e18742438439094212fc3f08749061a4c3434f91ab0c2a089c17186b704be03ac22e89f50426272a35bc24b261a21dca5b81d48c3b121c21c84a1097e1f7c897822705c60c3435a84b70c3a04e46a381851c4206ec113865d04ae0a248c587111b3d1ab6897874f1ce918762438ad10c39197607b80f50cde02dc13941858d6a0b8c6a381bb061a089c09c8e21030a060c2e2866f0f9d18765be8339146115565bc8213155914161eb8ad110521cac3e191b32992130c0758c5309db10d49c644bd863e12f4143808f08da22040af84ed090e10e425084bf0fbe)) (q (ReplayFast.packedGroup 6 0xb6c43c419383260d3a185c5c50de10be626d908c85970b9c2d085250da50a6e85f90e906ee3b8a149c29712d60a520c9c771032509c62e890ae84b306e4184878083d351fc49d899a8327153c10141918746152c1cd4185801a0302093c6f926d1023e323882280eb03ec36d4055875e342a017c191005e0b9400a8155024e140c08e802f0d760644119808f021210e425089110fba1f843f487890f9a1d24393872d08c2310c31585ef1bfe1064a28841704e204d40778055034e14441b683e900ea17d44068734824f140c2508127023a064401782e5030a00540478bf9059a122c48887e90e5a055460889290f8211744ae4127a4aa04760c8802f056e0052017c5030916049c0178185011e08c43ee87e922561cb408e81e9032611846224193821208c43f4872d0fbe44bc3a787dd0f1219a40c88233002a023c68e89270f6246cc899877501de145c29b858f0b0e11745ba8aa905f2064a0f4c08f030a049c281848b04621f7489587e90e5a04743ef912f0e9e10e42508c1317f250bc0c28015011e096208ec439023a0a641de911b1a3a2872093c02f0322387c00a402f811e008c0f48c77024e042424582310fd21cb43f087270e921f7c89787dd0f9a1e2421c84a1026604d401782930bde0a6c3158c45124e1064a2882712266179c2f582ca85270a4c6214127811e061424581e90046005463b812704621f7c897874f087212846098bf9285e09664a6895d1c561174583412784621f74895843909420ef419e811d059e049c49441e982be122c011808f030a07a411887e10e4e1d243ef912f0e9e1f743e687890872128414c825929ae21545228a4305b646cc35f91330c5603bc2f385eb04e21064a2881350597150c030836d034e01d439885870db1096624582310fbe44bc3a78c13143a304489983390f6216145b3808d22d607f458341e9981a320c22194d704b106460c2808f004606440af81e90872128409882ca83d330342458bd503d230fa165cbb7178e0a4e176894c83230a4c0c28023011e12dc3f682cb094210e40c8830b01e229d46608c10861714f45db42cb947e2f5464184a519810a4e2458293030a023c16582310fbe1fa43a7872d02be21d42138d1d0b250b2e011808f030a0a4c6428c0d17aa4e3c3a7879b1a3a121a14cc109020e287208ec11d14550a4e0c2808f0046122c149843904621f7c3a782cb29ae164a149cc85181a28fc1498bd4839f1224a174185802a023c01181cf05320c2c21589110fbe1d3c18f911d01d6087410d818514e10c7e3ef874f09160c7c35a82e51a8e089c21f8b1305ae050c075930d0c2a15ec72785aa887f0c7c11386b50a6a2dd41098aa8885710fc18fc6b505ca351c37b8969050e1f9c2bf86570b8a155c48e852b1bed0c2e0e78015053212d404780230616122c26a430b82ea005214cc1cf096e0a640b380150dee15b214cc08f0046122c14c831f04621f743ef912b0e9e342c185431f987e224c51f42998916073c00a830d0d6a023c01186f705c231dc11887dd0fbe44ac3a782cb0672344439280a902ea126c23b840126b617fc30886190aea18ec05a41cf8916008c0478015053231dc118845f09da10ac3ef912f063e14dc3ef912f22661d3c3d881cf043a29c229bc5d3162513b62458023011e0a6426acc7704621f7c3a78d0b178e087454a445f853249521deca45293e311219ecc43293e290a185cbc7293e0b2a14cc15f0916008c0478c770532089c14382dd04621f7c0478a85148a0ce45c988991666086456442998916008c0478c7704621f7c897874f059637e419c82990e4a342c0a28bd9011a174c360889b077909660af8a3e802b023c00a8259188e087456542598046023c00a8c8704b210e4245815f11c50be631886370a6d096600a808f00460be41858a4702720b843598301190e122c48887df0e9e342c5ed8287044e09646a3430b990e122c4888df90fbe0a643a78d0b02861bac5ed42f98046023c00a8c871926122411887df0e9e44bc3ba91b31a1617940758d2117b5005600a808f004631dc0a9808f1815054e21c84a305f218d4276845f0fdd005628184d502a60cf4359808f002a04e4185855505ca089c6a3828904b11556047848b04621f7c3f4874f0e5a21d4a048bd2802b15541dd80eb0916248c11880151455155624589231456334c50644d582a60cf40478023096e1c3c3ed848b046213548ba88748a07023c0118c7684b34c3430a857b04b207548ca44f78936114630a931682a7057c19e808f0046054c281808f0872128c228845f09ee13b450e44f7a86613da228c9230462114450e4503947e30343da94331905054e19e808f02a6122c49182310fba1f7c416874f117a0b2c4fc88990ea5054e04784a30046122c51f81532806320a19ec48b0046023c19e855504621f744168a670fbe44bc21c85890856162c2818bf8885710ac622458ba25e1d3c09c88bd0ba6140c43a8b751626089c89d82e300761ab22c4c15f0679155664284a302be30fc179832b0bae031a281c2f3285e172c992443f987e0874561433d8916023c19e8923046229143ee87df105a1d3c8978a67117a0b2c3eb8a1d13f2278c44c82e308ca10fa19ec48b0946023c0118c85147e0b6c4498c3f02a6320c28185051a1646cc5ea80eb0256229419e8e410ba2) (q (ReplayFast.packedGroup 6 0x2c8206ec2fd0d6206d416b848b119e4c94a5c85530fba1f7c3f485b70c6a16543c7874f19aa12f406e8142800b001410a8b5884a317042a78428836f1f7c05bc441097d001610a8005016e00ba05dc0bb263102de0db80b7090a110c12887df0fd21d3c396911d08c203ac17283130272185498683530b3224f411391b704be070c007883a890b02dc0db82cd0cd20c5425b871108121f9c2a6848b0932073c69f928d04a215f43ef874f028a02341e643bba206175488341b7816e06dc004c6b5096604e4004930d077e469a0dbc1b7016f17c45cf4005805e085427680b71736339400281cf04a21fa4396848484a3233c5cb41cf8a0e0f7c21c8536816f2e6c166848b0c1e094425c8435016e1f7c3a7912f028a447404680eb07762e740e785558b0a4c0225cc60f04a2090c144822709ee183c18a8251051212dc386867e84a312e488e80eb1ad2094405b89110a6f11045c24507886a10e43818ba48a071ddc07a80e7257913b610a84ed08de2e6a276c4ed0efe2e6a276c2cd296213b4a6580b689db12e488e80eb07d24ba448144b98e9e1e6c242c46116d10946a588920816f23445cf400985ca12d418986b50272185498684cd234e121496280090b320e9c07b8251108e02da242c49d0f7111ee05182e30fce10242a6885a836f0c5425b86690e2211ea012c353036e184c17292ad07ca12d4189811b090a0a546c080a30b4a0b946988183004a216c0dd854f016d12a617286090de61b3420492ad112d11ee20484b506261ad409c8207a34e0e94103447787be1c0a237c1390d6a12d43238819234e22bc22588a308624aaa219c4a1192d10ae0888776801312d435a8139234e0e9c1d283eb115a211c42988a30a0e03dc00443f38c1e0fbc07a868f257902de448856108660fcc05b442788ae12e2201c441087231d44578cb287cb0c4c1f243e98c1e4ac2152c8af18c90a864578b6483d7128417682cf09120a820a4c105054a05240f781eb0f150a8e1518e3c84db094c10041a5834a068c0d78f12835b4a342789162834f475c1d283c925ce21aa0cfc19f1d5240ec0d3900083430d5c136419f833e06840d68eb6833f41a40cf8ef286af0d5c45c829a86af0dbc1bd837d1d9d09b6a578ee084b327a42548a12830b003c0c241f580f201dc0144175a2021764875410f8856043c2d2930d0856043c0ba8767064610ac087817505ce028c2d291511c664ffc2e18bdf0aae10ac08781b78b4a539c97e835282eb10ac08782e7014616948a88170821f10ac087892f021e057c0b8410f821e10ac359816702ea06e43fd830308f505d608787db02ce05d438086f703ea06dc4ff41f583ea15d45d6821315c507d65b68213154106de10989d282eb10ac087822702ce0a1c18082e70c2a25fc986410f8b16057ca19858b085607d417381b704b22ef45f78a130f6a2fcc37b846f17ce18ac087822102ea11dc010425984b206dc2c581f5060610ac0dc8ca104da0d5c6448a5b091e4f649cd435786ae292a136cc0f1446123ca05939a84b306dc0fa842b0b161bdc2378ded149609646448c2704da32a212cc537181e13b461041b78b1607d4181842b0372079c17386b30c32100c05e8013036e109c7a18bf2836f10ac2c581f508060c0c0dc8619017a004c0db822105ce096428681db02f2140c7a183e91481140e64683e9891e09ba0fac58b286607d2136c48f05ee53420fac5970b16140c0fa8bbd17e6057c2ba8a1283eb165c2c581f502be0fa41368c9c87d315544ff426d87d20b4c13683570e9a4b4c52043e9981e17ac51141f58b2e140c2c58bad191a30ac902848f02be088c1698a5f1a1604143a6912b07d207d2281c5970b16057c4308ded17be03c42c9848f0a06015452d843d14a5165e2c5815f0b2e2f7a2f5c48f27f24d622cbcc791496165c24785eb0b2e32822f5cd0b0e9a20b49ff93568b57003407c45978b16057ca5d8bdf01e2164c2818a4a8b2732245c78a41289a3202281c48f193a140c64a458b82e2059c497842a8113120c363808882e305c462544ed891e13b22c4c0b92705160e41e83c88aff0a1c11394790ad2152427c42098afe049430a930d099a160c14a818d1bee08222c1cf792922190a2bfc4b505ca1acc6a383cb83820f2a2bace7d0ebe20d43da93591751155e0788f928aab2db45ae8357175110ae2158b388a6f350464a4503820e13b621e8054887f10fc44a85990b3e17fc321884889ab185496243f1818a033435e849d0c2a03dc40143cb87e21274a4987050c2616ec3a240859b7212741398085018a03342cc83ca895305ec4e9443f9a9e225445386110b7621221f8c4b50b32167c21f87450fce190c3628efe8417082c2cc859f10e6211c30083f084171274a498d4f0e0a184c2dd820a890f184496044638952325222fc3110de64fac22f866b0552118c32185830161118e37985f92385117e27d85bb0eb910fe2cc859f0b8910ae10c8ace884f27fc4b58a1288373d440994285a5520a1220cc17b1541024e16682f30d620cc43cd8cd509560b3424782f3066252944af87790f32024c06d912b000e053a201c1b906220b9c30c80c5017a0294461800b0c86357a1f4c463029905c610e8215151105be0b781710f1d0ef62da801c875f1bbc37688150a9a34fc331841b27290cf62498402863f) (ReplayFast.packedGroup 6 0xe94973917e849b07d41e492bb0739043621a8023096e1c441e880d507be130c02787e1234e126407b8727077e45fc02585e5049a15bc085810d0cf2175485441e3841208cc00484b70e22098422e81e2805b0eb41ef8c691eea437c02d80d301aa3cac777807d005a02b43a1873d012e1f940e59107258e40e20f1c1e31891098605f82730fce10242dc8023084610944568846841300bc25b820904c1085e6248c9b0be2325a104c21705ca08cc00480bf061e4ab4139845d041100560368014842f08cc00484b70046082c1304207837e3e0a0cac3eb260d02de27a84f10ccd002605b8085033200240028085016e065410b82a5044e00bc057828d08720b742458231040e2a143ef42a585ba386a10bc02f0012001404280b7032a02bc14682170542122411887df225e10e416e890b0ba6194c4f742a1944e054c53242179c3e06560ca819989160ce20cac02f096e06640ca82170f8a0a8210bc195033200bc25b821705431c1c2b64217850e089c24c8450832b066421c840b096e048c33082a1042e1c1c0ca8489121628a4084862b1fe5085e01787c5042d0a86512815314c5085e21c8217041e27ba0ccc199091208c43ef912f0e9e00bc0dad13323661ec43ba858501d602342f2930083330adc52741958426275a0bbd36f01f632cca6b87ef055a308a05bc085000a002405b8195036a292416e802f054a05dc1468c9b117a0a844184177891612dc38381990ada242c0bb42a59c3e066464c898101550a863298c98836b1f140174195810a02dc0ca4199886a31a41ef870312e506561078b3682ef32c46d68c24816f00240bb8085032a02dc0cc802305f6129422081b5065e05348e988af01f61efc60041c38a0a050a0dac75b086a12241f58499063d066624484a5097e1f7c15082dd038502de01180b7036a1f140cc42518886100c65b41b5816e0c4c3e28022816f008c12880b70333110c22082a5194502de21a8023015e06d40cc883107d61854245874f257a03ac0a182d7016d0c4e10b8ca684a3122c48586a8836b008c05784d526b252620cac0230962065405194b704a206d424482fb26de03ec19982a1a9ae245405541b5886a0fac24c87970369094601184b102e60bec1f584990f2e06d421a848b054106d61f584b1115a211c128885c832b008c25881730626065445581b501550656189802301a20654197c443064f11044388c62832b12242528195097d0c4e2458023096205cc06882fb1946110c150d36f29ae03ec1998c1c844316d4528417780120214002817701a2008c05782210916090c44f88af0289090e0118243115e1f8a121c499119a138c8f942218916008c1038441115e28e20bbc009010a00140bb80230916088412188710bb6242c528424394c2110c103422182ee0884011848b09620fac24c8a4f10e2176c0a284c30fbe0c7c0a284c30fbe44bc3ba85e50e9e46cc0758d210f62023418382dd13ca52dc3298323075d08860bb8023149e29342e98871088620a40a2945282ef083c0bb42178916242a0bbc023093a05dc26a87c5028a25544f74207921629920e7c5d313ad06b62c782d9077902ae24582fb094a4dbc9e684bf00ae02ac3ef912f0fae0c9a0a2c3d9146502165ac8005010a002408e80af1c3e27ec0a281cf088204740578b9d040e110408e828d05ba06b41508227150a091a103c871171106b63aa875b093223320a2c28d173a122425284bf028a1f7c16e8464828b129424484bf0fbe0b743298489094a535c25f8ae7103a1f7a08dc4650fbd02160028009173612dc4fd811b010a1c1c2b684430916535c5b44085823a1f140428227050e13da042c4a50886122ca6b84bf010a231c5b987df05ae0bfc3a78143028a4dbc9e680ed01de001a08dc9fb08860b7415b81ad091211d4a6b87df02362da41438652823711d43ef84430912535c16e811b0387089c1438a84835b0adc5ce413585ae0cba08dcb7103fa2b9a004d255000b0014004815f16ed02be24e8216810b2bc4577862715cd00260af8009000a2f22012c4ff1ffe3b0a00ac0af200e3602004c015000a00bc0af84b700120b8c042802504861f143884025804a1c4423d4085801200bc1f28ce5010902ee21a8439088221ac61b408582be183c2378bfb189e31245558109087224444bd87e101d61d246b4813500e630d2004c02f02be04e425b83e70012089c08d944f085602ec1728615261a13348db8599010a070c07d8417001e1f843a4818d083502ee05d883d0932057c38884090fce06b469f857d079900261f3802f02be12d418986b5027212dc24c82070e220b9400484170fba1e243e6944f17f6313462484a10441081e25a83130d6a04e420487e7040e0f5a20bc91118910f9e0af84a907ce313c624848904621f7c89787d716290f9e237802e84870c4c09c84090fce34fc2a681bd09d1088617a862b02124a9420b822107ce370206ed12f0e9e0b6c3d891b30d8202340758554802b001400a848b005e127423082fd01ba38b438085b5113e4c941ec8439186a22bc62440dd896e057c13040b785fa1ca459d4015802a0014230848502be128c3078c4f016e31240a980dd17f6090c58a40b78932122c46688af0fbe02dc61a40dd88720372242c00508c2122c0af82fd0e523132230c15f18a106d659e844110e2))))) (q (q (q (ReplayFast.packedGroup 6 0x69400a8233001212dc0b383030bca02cc84a80c9019e03540f183c8816718bc04084bf0fba1f7c895912f01661dd456d8d451545056e2c483df03ea05740ad81a5845637620aec569222a13ec2d488ea82b70e8c1fe822b0402095c93381c1258e0f2205bc233001212dc00a816705ba0c0c191819f041612640888617258a45fc2b780eb01ba02dc0678ec281bb020406e87df097e12944e840dd8e9e0374a71411182b60574a368110833f1a4c38384f7261a161401582b9255202e405e83f0832b0f4c967415d86221b84327826c82b716ec32a885c82a313142de4147a58a093c9744143a6be050a092d0fb0fee4b3429188eb0dd9044e74d81af1f950446321885c816f3b0c27f80d50f6502ce0e789c2806f090425d4015846600244978014804f115c9604015802a00ba011d3290fbd005601180270166005434d84d0802b08cc0048023022602fc0598273004e0a2430781250a063eac0af8037002a04cc05b868502321a1c55b8a9f154e07ac55e40b78466002405f80b304e6008c0898015004e0494099830f0512183c05b8503022201347d5815f096e00dc8c58669028e079ca3686430a1e1014125852f0b0a05540a880d7011a0f2c0ad843928c5056e7148abc82a30f44069815082ab51fc0f4893b0a6632ea0a8c1510bfa067c4b681a500fa02b43a1917710121cdc2f985dd20350546317886d157904ce1ef8398824b1a740a840b3846600241dd82330012008c0138289061e044c05f802d016600dc092841102ba080c06780d522ba0ab2092c2330012008c0138289061e044c05f802d016612dc0af80370e1a183c05b8139024a0f440a183af07b204ca0a1c499047e092c41d8671080d049611980090046009c144830f022602fc01680b3096e057c01b870d024a034c86c8ee721ee0db40d78132824b009c011823300120c3c08980bf005a02cc25b815f006e1c341198009061e008c3078289016e04e49548125075e042c0994125849620ec98040b7893203dc09292fb080d02ce22b83df07760e6201bc023004e0a241198009022612641d6815f017e183c334830f028e04e40f386bb0d660b943ed930d02aa10541f2869b005a4aa43ec8111058a20eca2f80eb017602cc03780d500ee033c0d88037016e0f64099843910f902de1ec8c5e806f243409980b7086e3d9c87490ed0a7e3c8c03e8511006d02de5568add0882056a059c0fb1f560e7c05b83c3101604cc2fe819f09c2201c3a080b282670efc55b40b781ae0f4405b40bb89461b9a05bc0b70916130205bc7df0fc21d3c3a48133223a02ea013c2330012008c089815f017e183c18784b7032a085c05b802704e609ec119800903fe0aac1c2948b04b649e47d580eb1d8602043178b1b02861d3c3ef84bf098210d41e88d3a804f0c3c30780bf032a02dc10b81130932057c3868026816f02fc113842b2446081c014402784be009c15c82ab016d097e12f8292842f0c3c30780bf032a0b942668216832b0d2c0ff4113889606540894293a29a1a8a05bcdd9052602dc6e443e584520fca1ebd0ef1fca103c86c43cda3364a721e5ce2918d50efe54f8153157d0ef606787b2877702fc187885103fe151c0e085bc875f241c8c141199212459a089c0bf061e48d408c81131122081e41e82068723080c0ff854704a50e1615c82ab05250d2e15c82ab26250ab68b18e24852751e46ec425f8a8e510c959914d0b7a1a941c884c4842f06346fb81fe841307fc08882b9262508161a58eee822f010c9824111891a07fa086c2b924cd03d616b848b028500b61048202804708cc00480bf005a09cc14987e702be4a8c1198009081216e4011840b04f616ec35a8535061e07fc15581bf01ea19741c240f59b5e0fe4331402d8466002405f802f0466002418780f502ba11cc011840b075e057c149892f005a04341558116821b1ddc205830f125e00b40ae847308ce11c410b8139096e0444113863f040a16a49cc810d08b508162c191ad019e01ba088c473052a044415c8117840a45748b18e088223044493c88ea8223078c47540f5805e08cc004830f01ea0aac0ff40f584660024011840b05260ebc497802d061e04e410b82ad044e045c088863f0b0620f40f192c701ea035c39c825e805b12dc1ef845b00590ab611980090046102c10b829302be0ebc497830f052a0494954948b259e3eac0758913040602048ae9219163637640a183fd0eae00b4272839f10560ab21d7c7db05270a4c01743338c860fb4199427b857209ea149c233001212dc0af870f096a1c44172869302720ebc14a83cb05250ebe25b870f0e221274172830f0c2a13343e2931704570ae4115864304010cce40f85e30c850cbe84a87b310f90c4e1918ec28047057c01142ad957a1f5c53742a5a762419210fc00121863c9c87b81ab043d085e05f830f10a208260ff915f22ba153c129402d817e0c3c0a381e707be064c634802d09e613ec33285670775078e33292e6804708240f18023042d03d610391d707920e9497385a92162148c07b80f5073a19bc7d5410d87be11cc47583c7019e1994277839c804708cc00480bf061e04e42598023246a0464089883d040e22440868194849b48e40cd410d84660024011883d04c2081c210810d049909860dc82e327a9093641e824d009e469c24c858301ee) (ReplayFast.packedGroup 6 0x12c45ee8199141d04760559433015604740988173093e12c40d2ccc1192d02ae00481a5000a021424580ab01a2070c5ee811d036b24443ef874f225e06d20e1ca1706722faa055cbe317c2110c50788f7015506960af81c1036e4e3c3ab882b226616143a787df091204c408e87d701a2069459b84c101460f441e441c1836e04c408e815f271e1d3c3ef93a7037f122488f8c97064e12fa0dbc131036e034464c41b782be293c2528cc11945069e1ef81a6833f01940904187819206c20bbc0a30b4a0b9c8a8415d87b231920adc21d1581055e2b790f682a70f44213414785ba15fa0a2c43506ad050e04f8260828312942314135810a2d72004c23300110496245832a8197032c0ff411b8bda4d22088c4cd07be06442b483a2821b08844fd4023894a008c25f40f5a786208206ec58f19250246252848b097e242c04840db87b230d2048c7dd22564c3c3ef874f09160b5c07a94a90122036c003d12b0d620bfc0b78006816f251461e40b389423122057c9191669001e987800723f5028625284e2809b1c443f340218d6a0c4470e82e301460134a5b8020809b028c04d826101ba00a200ac4b70466002400a804d005e059c17181b906061fec05194b711f1020629c912f0eea177489786af05b644cc3ba8cd50f1e145c2b98224809b00bc00a84b702ce08cc004804d01020c0c1e7408185ba020402680a1015e02cc05b8b4716a610e4488848929ae1f7c2328b10816f183c17f80b70912248c08580eb114a35a45858347164502de5a2848b1bf102ce05780a10102013405b80b30912174c41487c30462326a059ccb304a2122c11894d70fbe02cc61840b7815e02840268081016e091c059c8a50e9e02ca05bc2ff094a08cc0048303016e12242e982d105b2163c6fc88210aa6099421a8477180502de245860f05fe08cc00483031bf205dc611844105ae0994635874d1ad202ce07580f4815f02842528081009a02cc0578b530912183c24c92c507d6112c18f8b2923e502be026828d05ba02dc11380ae816f0134040860f258a0fa407580b70217122416d81c2816f2c3c593848b068d02ce02680a1016602dc252860f258a0fa4075848b01ea1d343a7912b0fbe0e1a059c04d016602de32684f88167013404083e901d602cc24482d9038502ce24580b30e9a5252059d12b0eaa3072050c2dd0102013400a848b014202dc05989e713da046c11840b3a946122c0598a5704621f7c452874f026902de0508227009a0a3416e80af815e183c6ec40af8c9a089c14682dd28f2112c35340a1802a020424580a1294602bc05989e713be054c4f740b38ba63a9441483d10f860cb425f40af8542295a050c0150102122c02680a1094602bc4f6860f09324b141f5844b063e06dc4f040af8946013400a860f258a0fa40758145091613043ef874f2929028600a8081091601341218a64810300bc02680af002a4952026c04d005d01be1f788b2809b02dc24c804d0ade01bc21a8c6928c20faca35803680df08cc00480b7096e00540b3804d0ade0434037812308b63fa488180811dde03542ec90ee810306bc80a836d0326437a037c233001202dc25b801502ce01342b7810d062a1f6c0f3806f019e03543d980370102087c1ec899680df0fac1198009016e12dc00a8167009a15bc086830305ba0c9424c806f287e12c42dc86ed03ae185c4568407083e092c08583af153e14f44e6406f809a02dc2b787db00de033408c856f049243dc2e785d521fe459487e406f8466002402683eb016e12dc00a816706060b74192806f0ade12641e880d7014209241d7818d0a5a2362037c56f0fb60054119800909861f744168203023216cca5389d126ae25f2026c233001202dc25b801502ce043418182dd064a026c1ef814702461ddc0fa804d086a06441d185690a4a148c69d404d802a08cc00480b7096e059c086830305ba0c940a381230eee1f6c04d81f5022220f402680a107be0d641d6806f1cae3bbc8658143040a2352037c233001202dc3ed84b7002a059c18182dd064a051c04d810d02461ddc0fa81110142031404683df00de04940d281ff02320afc059814302821794075945e80df00541198009016e12dc0b3810d06060b74192814702461ddc3ed809b03ea044441e80c5005a01ba088c3df23ae0f2406b83a50b52148c05e84f10b91043618482dd050e0c9205bc4b70d260054119800902ce02dc08683230221029605e80a48223089c18182dd0136522c27c86e10ca2195c96e883d02ae00a40c380b4821b12dc00a8167016e089c19184f70e0d02de25b801502ce0c8c119800906060b7404d80b7086a04346348123033e0f7c3bb82b703ea069c1d180c503fe080c15c947906650436191830305ba0fac0cf88ad0221026e0df80b9074e026c04540dd817a4aa205bc4b7002a059c119800905ba0c0c19180b7033e0adc0ad8617021a116c2b7840501d6037484a80cf01aa0cba086c15b0c2e13c400a80b70466002425b816705ba0c0c1918123033e069415b877707be0574086852325ee0f24075808d0283122c25f87df0e9e05020d2c4a10e4105760648077041104361ef84b7002a059c191823300120c0c16e839d06264a7406e80d703fe03ac086415b896e00540b3823300120b741818323016e048c0cf82b70eee0ccc0ad845b0ade)) (q (ReplayFast.packedGroup 6 0x2c4a004c4191619001e6508005802a001c0af80310946001416d808100122f22002c00702be00245f1802f001200140bb802304362f22011c00915f1001e0038009141d001e018802309460b6c245802f000a079c085850501d603bc07687b1000e02343ee84bf098210d41e893ac804700245f1802300120214221943317c1021601880850012024457c4085805e0024002817717c500c6018800917c9020609285d10cbd008e0048a0f0012224c5e44009804600bc0048435087211040788e190bca126423b9303271e0b4c245803118da22342828c3702be28d2011c0230012122c21c8443271e1d3c3ef8085094613040ae938f0e9e1e6c04294090e9a00bc00283df19324b14627830302be328c040860b0bf6094ca058a4e810b00c4653408186925302011c0232866008c017800505c20c0c00484350262110c2208c9718c6133404d86b325d24b1408885ff03ea04ec06f80e1016a23b41a481328047008c2458cd3000a00bc0bb848b0046128c004887b0c0e04c49c7874f0fbe130420e92c501b5008e0048005006200bc0bb808108724e3c220874f00461e6c6ed821b16210206017800502ee10e422080230b9a256c42080aa804700c445b8c3b0f6e315a004c009004600c4245938f0e9e1e6c3ef84bf183e376c040815f0141020601880948047008c004c4a300110156051916a80470b4c245800500624e3c078874f00461f7c25f80551082294202ac031017500262458628800b02140048005010201540b4940880ab01545bb40818102015602a8009000a0bf49c7874d0b6a0762042c15f00110156004815f001200140d280a6801300c401780550012021450284a309164e3c660874f14021e6c3ef82eb097e27d421a88c9286611dc501400980aa002450780bf05fa0154018810d0676071a05fc0550062294202ac02f00aa021405f82ff0272122416a8df901e2008c5cb844110e22e0a09cc055010a12944498cc116ee2e6ca198b9c817f0154040c031173d01562528009005e0bec05f848902720b6c491805517ba21c45e7844100464c9425f94d729724f3407687dd0fbe07e40404055827202fc25284891246224c16d86af05f600bc9c780f119821d343a79201004644ac41687df020a10d422091fb26ae06fc23b8c0103f2015461a4139817e12242528009005e00c416d833902724e3c0788cc10e9e1d5c01187df1056110426081bf02a6319a09cc03117c902fe05f84a5001204e4689833b17c504e6449848b05f604e45e494330b6a250c5f04139a71e09743a640bf8062329c25280090062224c628943300622f946608ca4815700c464d40a78062314202ac28b06020a8a026c7eb085900c600a8055006224ac026845d006201544498a0e80ab02ac0188bc8809b013401882150109013601880ab00122f22018c055014e04e42458cab053e09bc9c78757105644cc0e680f10ea21e1ca1885e90a3e05ac3a7879b1bb6224c098804d0cd21b5410e85cb0baa161c2eb83b10882274405f827301f6409401885e102fa1d8c3b488110d56490c27383350a8904e602a848b19560bbc0988139110605645cb413980aa122c65582ef112627ea053c055005e013410e80a708be2b4a053c48b00aa32ac449804d05de220c5ce8f2f13f5015601780ab00aa013422f8c4f093203c470c85e5026207ec6244055826200bc02680ab014e015462440a7814e4e3c3a787df0262122c01780ab11b63124260887101b5029e0988173009a02ac62788651891015625a81390d6a191c40c91a708960e946cd92aa809b013401780a700aa06d40bb821b167506d605380551736069624585508167086c4f540a783820156026817300aa04c401788b107a20f640598159014e11240f68c00816700bc10d8697166d029e25a81390d6a0fac8d38487074a211c6c092ab08d6153c1334055805e05cc02684b5027202ac35a84431162036c2458cc100aa02cc07d91a7258a212c1d287f4809b00bc05584b7014e06d40e081a502e6073c02680bf04e6108c212813909621ad48d3846b0386461a0e7c1c10912056465582ef28a9070e07585e50b0106960da8433034907060558c4c836b029c22185ed26ba209c41487270f8619e42ec84c2814f02ac25b81b50382122c0988cab195e0bb40538c2c838312dc05581b5026232640b984430466056414881c1009a02fc13984230e22426a0e0c48b110632aa0dac0ab189d05ce92a80ab815600bc0af817305be028c0108e33033206dc0da848b038245643ad8a0f0eaa2ee20e0cbf5178236b450b41b7814606e416f81e10b3a230c18386fb0b5e1bb4233847327520f1a0dac173015600bc05181b905be07842c28e3309160b4c9c78cb9036d0666183811d0b76219a0b9c0ab02be00bc0cc86f708be05cc25881c1002a122c0da8be91422110ca6b843f177506d624580ab02be00bc0cc82e10dee117c36881c1093a10042cc8015087224443f08727036a2854a6b843f177d07060cc802f02e612c424f80ab08be06920dac5e50dee19d430d94c50b76099a0d2c131034906660e080d10386066400a8bdc833300bc0da81990387070406881b702624e3c3ab882b0ba62cda0e0c0150382057c5078af917c607f400a8be0833300545f1411d83720b7c8b594b7117d02ae055811d000a0214017800902e6) (q (ReplayFast.packedGroup 6 0x12c1178fff04a600da0bdc219040a078c8a585ed0ab64aba08ec00b0dc61b8432c8649016a02941818321064604742b88323021e012c0fd9161031205eca1b825c83f7043c0258323119603540c3861f04ca156c0aac5d1213d047608791150a4e148c9e7804b023a428ca6d80d50ba2423a08ec11d274e0554102411d8b1e078a05ac10f037e043c113802580160c0c16f81b9134e15c4062854d22d6230c08e92828017059408780b5004a057c09881fb03d60c0c191800b05273d0c08541fb843206fa0c5c497021d02d605a8025014a0a2c35d8707092207ec0c5804a84a71aec145910b27720e5c23b840504ba0af211bd3a70275062e0c58203019208be08c9105045b1d940ce882e831748648ae818b006d07ee052828b0d761c1c184815f037207ec1008309243207fc064811883f7073c0e181b50f5205f205ac025064602d20fcc0f1274e0a4c0f140b58d76009414580a50016012c05a81fb288a078a05ad3a704320812005c1b905be0c2405a801300160ac41e28643018a230a012c0a502ca04ec0b2810f02be00940fc822c81eb03d4899422d845a4e7c3a687571056452c3eb81e903c64f0c42780ee845b06fc113c21903d507e60b2810f243e0b7c06291510b0a03c44a78172804b0c240129034832b07a472080ee82ab163c0fc402583ca02d4190802481ef03dca728ac881ef163c2c68a70816b0c24991402582ca043c0f280a5016a004407b80250b5a046c0aa825d02f742740d581af201a010c7624155823616b409d8ff9220a097480690a502f608dc4a781ea823706fc0e38ced0349009601283c4809706fc0e39445039d009605a8011107a03dc0b2810f014a033406492290b061614a21802500960af40df40f782ca043c0af85b3061202940dc850d22a2230c8fc8585045e4a0c054802125a20c3c08540b5861202d415c822d127e07fa05ac30904f9029627c80a502ca043c0af856d050e0c248a180b50dc203dc910901f00da1c1c341868102a903de370810f0c9a1c1a05ac227050e057c05280f70a9a196c96e9220814b057c14382dd11320c2427c819505ba089c27c828704b6177c944811b061202d412980a503fd0656113865b032a450a07bc227050e4b7416e83090626089c14392dd02be0c242c4922101ee1faa0aac39f02a90c4e08d8f0504b64a242b5860301690a1618482848343167c43141718342057c0b8430f8f2607b2186c0a315650686186892f043a0682186c15f005d0b6616d82d90299024e10a8092861716d49ac8e4125a20ca4418414d89561ac40a642fd8ad206442b741299fd63bd40948fa685df3f1c75f812d21150bb626c90f685d70c342e287cf07250b96206908685c30c34185428387a60a0a0ddc1bb0f76142c63942d98956512a16bcfe31fba0d6c7eb42d18532041451f42bf98fe16d45c541bb8f7606ec1b9835b1db506ee7678367216d026615f888a811706ec04c808b0752169a001c493095e023c32388891146256400142bd81d6253a15bc2cd1c0d0ab631282f3106d0aae24b88048547183c89842a1821e05ca14dc209042a092a149c58f129d0a4610a81588513024410d802e84f7084c10781c684e7058406f42678ab2156c55b414d8b1a0532132c1e302f607ea12bc1c70b22163c0d286c3037d082e27891c082a33a6c7e4812f1ef903768c98150815f02bc2c880dc833326244f1858f1489046e15e803b04ad0086087805502621614248802107061e0c10f402183720b7c05181db02f2043c09882db00aa16141059133104e1e1c13287070042066410f811b044109960dc82df0146076ca5b8055021e0c0c1928351043e04c49d3820a8343086c0e3415582aa3b0c0d0416f821e1c420a7c58d129d053616d8ad1129e38a44108035225605bc0a68939029d098640988a90ba21764884422582622b441124005800a4ffa0b8c00502e1043e002810e84bf00146f6425d800a508a12cc005116909460028aec849f00144ff424b800a2eaa124c00507b5091e0028b6c848700145de4241800a2ffa11ac005185108ce0028c2a84630014529422b800a32b2112c005148108860028a22843f00145094217800a28ba105c00514b508260028c58840f00146204205800a2bf20fec005179507ee0028bee83f300145f841ed800a2fca0f5c005169507a600289e883c700145a441d9800a223a0ebc00515ad073e0028a96839b001454441c7800a29da0e1c00513a507060028aa0837f001457041b5800a2b8a0d2c005158906860028ab882fb001456f4173800a327a0b5c005183105a60028ace82bb00145d04159800a2e620a9c00516f505160028ba8827700145ef4139800a3272098c00514b904960028a5e82230014646410b800a32d2079c005175903be0028b4c81bf0014630407585fe12ac19f88310eb632f40a6861b00e9036e7cc8fa106be3e72063c1b9283a4542026c659009902fe04581f48177148c94140ab892e1bfc26e40a79f76068c74d40a188b20f8c41c4023892e008a04bc2a722f9025638987ca80ff124416786af23de529433d80c70f321e6c2c3858d0e9e46cc07982350f1e01fc04b873b042a1c52048c005167102160028a4a810306840a2808105360dcc862408186fe5222018c00504b100be0028c4a80471bfc3d64009800a002200ac58f0b1a) (ReplayFast.packedGroup 6 0x217a15ac87d121a058c0259059033a4062124c35904910ac61ac8336855b0d648f642ab86b20d12154c35906850a861ac834080a30ddc028429f8aba014214cc37500a109f61b9805084e70dc4028427186fa0142137c43b00a109961b6805084a70dac028422f86d20142113c36700a108161b2805083f70d8c02841f786c201420c9c35f00a1062e1ae8050830f0d6c0284177870201420bac37f00a1058e1bd805082c31564028415585c61f4a0a4c791061902661608098809b12c4026413b81aa061a05ec49b0179049e155810e81f3062ca4940d1978a043a047c2f50291006600c85aa805f0f4c2d84003800600ba025c36f00a100be04780d1005e374415080f903fa03c4225864107d6253c1ff858d009503e60b880f9043a070a07cc08f054207dc09d402f82b20854068802e811f03440a586470df2113c15186a10142023c2a381272571000e227800281b70794031827d0552237204fc6ff021d00fe2938dd4806f00dc06a803e81131a542b7403f821e00dc1f18051007e027c04484db0fb61a1c8cf90e30032003407c8150813f043c01b84d7021e12b401b83e103160b9c35983eb2876026447892fd12c100fe087803703160b9c6938037021e062c173803f09b645e201fc09f0d8a00fa04fc6c5045e1f6c14b4089821e135c01b40878022006403d40838a1a240201bc083044e021c01b83970add00de043808305ce062c08784d90d9e1d9c8bc859b098e033ca5b81610d6602240b1844708a60fd49168051126e0eac0ed8017003e471c0908281006d0226173818b021e021c26c86cf0ece131c04180cf296e1acc04481db126e0fd201bc6e5006e0f54012408985ce062c087808709b21b3c04191c7021e021c26c809e810f043c667808301b6021c2d2817706a6539c2e187c5238e0abc0aa4087810e036c08784cb0106033c0c582e70d660fac04c81b703c1021e0878ccf02ea03ac0438083021e05840b28071044e3134526820524e247ba043c083010e185406780db021e132c04480c9044e11ac46f81f500a248b422285590ade07ea0bac3b5010f020c06780db021e132c0448ccf02c2089c1739397010e101430886c5031e077a044d4b703160b9c359801f07de022206dc10f03160b9c8bc85a1035a333c04180cf02ca089c2af87db052e063c0ed81b90b86027e1389092810f027c03c804307a6076c028922d0ade06e406d80370b8604ac13281748107089c0c5808301020b2c043415182a216fc095812d1d2902f62ff8d6e810f0bf404040838316043c17386b3010e035c26c84c722f21b3c2c2808300560fd2043c087017a02e40878697044e062c223845303260624165856709f60eac26380130316043c17386b307ea094a043c10f088e114c3b8818b021e0b9c139801302c21acc060808709b2131c137427383160624165810f08a6089c2b384fb0d2e0b9c35980170756031426c84c7296e09be1fa86ce84cb0434083826284a713643674243803e00640604185813e203c0c2422f82ca043a113d335021d020604083a300a1081e7f085d11fcd08160838c8318a6024c658420187aa01420aac20102aa0be2100c5d90b9e42420fdd0c521d20d6c86d41b786361b14240414b82e2059a063c1cf11fe0702004c1fb027204ec06881710402002c12f810f018e002410c81e88013050400440c7934e06dc06280c6801312449cf88ff128e1d3414f912b04de052c1dc8008840303440b882770426093c123814111fd07ee1838d87027107e60f680f105ee04145529200818f06e418182df018e08020f1c1a9038d01ce039805083770e84405805083130e740dd805081bf0c7419082c480a3037c0288c3481bf059406f407f87d64b22028c215170601440e2818880a307e4028821d157d014618880df00fe0144590407f80fe1e6c13991ef146501fe6328273031202d40fd81e305e201fa0f1c273031202d40fd82cd01be0cfc0f141fb8e9e4e7c50541f9843607e40fd820501262c7a102c1fb059a08148968c00840b08140fd82cd05e638d48ea420583f608540fc8093170107ee1398a3283f3086c1668273164228cc896821518022e0c0bb8e350f4631920f1ce0717a1040e16782f3062e1e644169357095644ac6ac895f0f3644bc3a791b322661dd43d885170bce00d4061810301fa01f431185730db906ce22a8404835b11a4a6e40db81b606b47cf835b1f3506b61b281ac806f00dc7f18fd506be3f6a0d6c3711f2d06ae25382ac8313086c590417b8bb2443208ec16102e1044684985d92141042670191f481eb12440d6830a80d701ac80340b582861ad41888e1d127e47e2052c21d15a50026004824280ab0bdc3c781b327b1012e24c8206805b0f34016403785ae0dc41b28fd28063041c0848a1e804b0b4414c8c0c801705940128031016a029400581ed01e2253c2c2858d00aa0442005c0371062057c005861b197a021201bc03105be456405a4031804a02d4005861b0062071c0da82db0922057c2c786c10a36070a018c15f014a00dc145800b030200c485081af03563b1c7ff9010806302940058037051606043268025016a1a0c15a88cb019203540d8861f006208642eb80f501dd00de05a80a503f204ea012c0b5021e002c30d80a50c920474012850102f6012a012c10f023a009405a80a5021e)))) (q (q (ReplayFast.packedGroup 6 0x52c16f940106020a2c34081e523560abc0ed40618012001c06788ef01aa032408791f50ad213ec2a480610122239c170884908ce11cc0b7832106460f1c0e3877a8123080c0878707029604f427c825280c3002400380cf11de15a42a484fb019247d4101856f072e035408780a700c21c1c04840a7840605c412f8123040e07c40ae843d0289024609e81e280c31ba442e816e801305c404880070012029c091840b0ade01dc8c78397071e0e5417d90a7021e0a2413d80610e0e0c1c25893bd2229018603085d7054a0692030d06f21ca41040ce854300c233ec92e82aa814f001c004856f05f6024485380a7019b033c55940a7821e09740b58fbd1f6a067408d409180120244144810f0016341413d825281230024048816f0016043c383800702e215bc0a383972772029c80f8404814f0424473409180120a24087856d027102160b88065231e1012004c2890cd2001c8538171021e09ec04880850b0a172c0d2821903d60944004800b02d60652042c289012206040b8810f010a09dc001884f04be048ca218fee810b09ec0b88169043203bc0f482510606002c0b58084812309ec1448007214e043c34d8091014e40340b48523288616a410c857b26c20942048c007214e02442c285d7034a067406a9044812309ec087816904320674128904b0606148c04840a78bae0c32003c0070295024610594430e5e09b2034cfef0d363f32003c171021e029c0668007001605ac04880690216000c37d81231f863a7c0d181be80d3029c0668007001605ac04880db02e203cc11980f506461a64346832100aa07b41c180ef0b1e253c07586cb04b6054403481fe80ab0b6c357822300aa4e7a07acd8703f103ce005866900061bec0048d87018f050406340db8cd205c40878131024a1bec00481c281230d1c042c10f1e864c3c3ad912f02e61f5c0484007814e001c13b828b01e61a0414080fb01ea021427c8135019a03c44a7858501b6441209ac171043e07b40bf813481eb05c4087817d026103ce13b828b000a4efa003c0a7019a05c4087800700061bec12f81231b06361c7e18e9f0346073c0e681c303820ca40df4007814e03340b881d7036a0c8c003820f01e5021611d80f4800f075c0b5800703b205e411d822a800f075c49a875b02e20214987800683b312440b8816b05aa0764255817f046204d20ecc2331af607b207ac1710386076407a81cc836b075c6c380050b8641c477d81a30455033618c8303060e0c0418e80cc81e7093c079824704a239f43ac87d681eb03d40da41d782e2043c098823502fb042c0bf824a819b244c0e68171000a170c09e8243249205ac7f840a7819a029c1838301063a0b9a053c0cd014e05c408781bf038605f49d381cf05ba051c17a816b03ae0ba4292852325ee095c15e41d782fa07040b891f504b24b5c0eb81231aad029e0668171021e244c11d831d0e0e149c88a82590962071c12f8123014d071e0b8814705020f4c9e340cd821e0c8c18c81c7045a149c87d80cd047215b41098252819b149c2b484fd23ea043c1c88571019a031417d83c904ba341a11cc171042608e20f1c1710471071e18c832302e2071c1a9828703860bd487d85230a4e06947148ef92082023447781e286a7043c09c41c7821e06fa0d2c10f037e16342c781a529ce071a1a0c22d0d3608ea17dc10f257508c64a388ff05f6091a115c171038607040da8341039d08860b8825f04564c3c11086df04610d2e048821902d10d1e0b880848617216404042e782e20b9a154c30b05510d16138804b1d4606747574327864e0cba1a1c27103f6012c764432784e2012c768431f863e0c9a07cc1a101f10b6617f82d8868312ac47f431387ba12541cb84dd019e11cc8c0405580aa1d32047c223011d08e6123814501e61ed4127415f839a091c09a80f302be08e412742d5844235ec10f414d85fe0532129c24b062604d20fbc253219607dc777420985920b5410440538346014c985850883c7072c0f14339a0ee422c0288ebe865f0ce48604327865e430a129c32704a6014485d41f783ee437a02ec54100b90cee19d90bd1d96094c859433b867601440fb90d486773b5c0c58ee086733b9402890ec866f07ec0258ec91d2e4bac0958e9c85db18541ff42d18402058417682d0866b11641cd43338dfe4f8218fc31f030e089c76a431f9dbe09f485d4015802a313a132c08125160ad2031c64d00c508de8469077032642020b5c171010a04140b542358262041411a4139827208dc0b941778376136c18f817704a60994881432f9dce07dc86c417b8bae05ea0bbcedf21b2438426b817721bd0cb622b86b9093221a2195c51300722baa194c22305aa023a193ced503163b7a18fceef1dea08bc76f43179ed20a647ad43159e2e3c9414c8f2286274e9c0a2430f806e2092150c05b06160a82134c1ad18b9017602e82690c790c3606a800086171f1c12442fd82c20a7c54541f183e207cc0f78fbe83e33cdc0f88f3a85cb2134172908308264262172c40f05c90be6166886e85ef2544671917a85cf0b9c48982f582fa06d43da81c085cf244c0e142d780963b0212cce6d21f5083e107825901de0c2c0f4422b845604949b880f285a308040b090e884cf099c14f8ad8812f0acc9e980968597058414f89d4858b0b8c0f042c1927e) (q (ReplayFast.packedGroup 6 0x33c0d940b981de0fec862408980160174009902f03250176009902d002601748dc801b00a2022480b90b5033a150c95388008113002c009805d2372010400d8051030e06540ce80ef0ef90176020801b0a96151c2e890dd030e431a020c01b0016017487780410add0176005801b0026064c817800b21d2153c2e790ea8083002c34d908a8027002c04081b50a96004c0058081298606d200dc0510016006c040807b009609c419b826f001602040da856f0cd2010474e81ad26121a2434a81af1da6068c2ee805c80f7002c04081b50ade0104177869b00cb1a540a140418a96004c1aa401b8036010403d80b90112002c7cc812b20ee3f5408e80650add02e6816807a8113062c00d804100f6022408e812b001615bc81680b91fb6019634d806505050226005902d1f3901ee020801b0016064c07b806702564a2c0008089053201ec3b68fe28113014400590bf19ce033c3b7853b062901ee005801b0326019c945800100a209940f78059053243d42a080cf032e0c543b791a321a101060058041011201ea00dc01b011340b400580b9011215bc34d81428037006c020800b00f7064c033807a8037058c0258051001603540c9801b00ce1db486680cf04ca15049538f1a81ab07ec02580d50a96151c2e890b881ab002c202817125da0592028c00b01aa014407f804b02c607ec82c80fd20a503fe005805120aa0a640c5906120b603f62a58013207d014607e905500a23ac207ec04b04e23aba07bcf9905323e8206ac00b20be415c139906701aa415c13e902d1d6503be29081cb0371035682b80d5030e417206ac00b20bd034e7ae8f65030e3d9a056c0ad01fa03fc12640ad82da1a2c32287730e86066c08280ac810f1d0489f86fc80cb04e40da808702ca05e42148065023e09e405c40cb910e24c44e84017837640da009c15525da052a005c10f0026032c00580172342530c0a588a30cfa15ba00bc0d501de004c08781f68017002c06a80cb00260494069810b021e070c7fd85c708620fac00b81710ffa0064241946b05da00aca5b93af01ed070e06580ef00260494085810f0386071c01580a7233a0d3c00b807f07d64dac3598482839b43842e790e6838f07340e181c6839b070c88641c78b9e444a0e1c5d50b96443a005c10f0026035400541c19fb2061c7f2417580e2503c0ba8128830b05548cf4083830a020a0dfc2a7012d001e08e83d3000d06ee139901683730ecc3ce41b39e3209cc79441938366064a0dbc11d050506d619d8343067606d476681871db106d619d822704fa42d20d9c1b502c606ca0dac1b503f6012c85b41b5a17e062c86b41b3832608bc14c90b2835f26bc1a28ea680ff04e403f41ad867206b413e82d6835b3aec138907883470cbc1938eed04fa432203fc12500fd02e60d181ad03f602e20d6d077031642020d2c19d2099068e841908b030e41e20c9c193217a42d410290c48327068c86a819321d1068e0c3827321b50656000818720410016189800483031c64002417f85a200120bec333000905ee19a800482f309a4002417785ee00120b9c1b3000905c679a800482df06dc002416b854600120b4c33d0009059e0e8800482cb06b4002415f907e0012050c0a1000902ae055800480eb01d40024023804600120aec33f00090566444800482ab1204002415392c600120a5c31b0009051e6678004828b44c40024143a9c200120a0d4df000904e62568004826b111c002413188aa0012097c453000904b62268004824b124c002411b895e0012089c6f50009043e1f1800482170f84002410987ba001207ac6f9000903ce26e800481df136c00240df89a6001206ec4cf0009036e26580048197132400240c7892a001205cc04b20e9029e187863a813705ec48290f68123131c002408fa53a080a045c1650009021600284950a8e1ccc26285c080c3001424a854701b90156002849306f100ee28a803b1d323a7a01dc12f025a3e02010c4d90009006e7cd8fd702564312009c4d70009002e00281bb07a205da004c761000b004c0a58009069605c408780050262087c010934b044900160a58013060600141a5810f0526052c009800b06060014004834b278207b402a8232800b0d2c002801b08da052a002c009000a0d4a00dc00906a50016004800502e2043c001825f0246006c37d8feb0bb209ac06a8e9f035e070c06381be803705c4001812304be00241a58005003606e4188828f1f9617647e380cb022605a200dc291021e0a6c357800902e2085c0a9824103fa082404740098012004e0b4821302b100261a582e3021e002404d80b9011500261a5814b060606e4991834b016a043c0a583830e0e0c0c0a181b905c6004c36b81ff03ba075400d40078d321a6c0a8400582e2059c04880610012001c06788ef0192269c002828d0646368415781df0e66213c09e815e800b002400380c9134e0b7c0488061019e00140ef81db05660c9437d86990d1a15dc0aa808502be05ac0f840058012001c06489a705be02440308071055e001415c82b31b0e1bec34681d704b603ac0b59024800b001c00480c9134e0b7c06781e1000a0c941838577027a0562002c009000e033c81682af007603244d3809100c252dc0b886fb0d321a0406f81d7045224d488b88310eb6001421782208123018400380cf0012) (ReplayFast.packedGroup 6 0xf44040803b0f3e4c247dc8ceb0a4206a478180c51e7a0a743989177002900fe16c8bcc8053049441e83c12541009e0ae879a803702641624017a76a0bc470a400d80aa00340138008801b04740058055004e00fc006807b00250036014800d0016033c1e491d7072e031c23980f3074a158c0428017064601349488868802f00340058397018e033c8eb847301e639b41d285630052005c1e491e7008602c423c8085004e022c172801b006e1c2488882a70566025c12a81da803716a408986c50036325c84b90ab0cda42b2021c3a508fe11cc00580850246067c06480e505c2022c00d87090b4a429c6dc8043034a06c2021cd9304ea1b2410540178016009c02180170026003409c80c701e639b406792ab23ad010e00b8013004e04ca014c055004e002c014803f802e0e62014c00b007e00a40648202807f148c59740298c860182013c055007e010c01480470a9e005c27f8c6f08e60e94278816702120c8c0268ab308f2031c01386c510d1013607a82e10529009e3848691004d011e02a803f1566010c01481090342011c026838d025a4a7406b404d98de0e9c2398479021202040b38d9709fe0c8c384829500f20132023cc6f074a042419640438a9631bc55983a50ac64a1a01fc03f019e018c02a803f019e0424040403f80aa152c014803f0ad240b41a0403f8a4a148c0c0402980aa01a4021810900ca13c41a4834d19e200fc2c28ce30e2e31bc23c83a70052020483681f527a2047411480e906a209d4091402989e20d241a6803f19e20424098802919ee48a41058021024d00a66718c6f074e11e42c2871701160a5c14a818306a209d49228028807f33c40848ab31c1219c4023803f08fa0e9c0c7818d026200a411f81d301d209d4027829480cb0154084806500d202c42958ab3007e0e340314065818e0192034c109018e152c29380b100cb0e942628ce323ad010e02a810900d201ac761804300ca49bc98f847904a901ae1de808080d301541c6802111ad0196084817680c7008408c4055802e004a01fc0cf0101007601e813505924ed43cc803d0272512401f8c91003a00dc5958219159500fe01e800b02be000c169803f05e2015443f8c9280ab4ed43cc84ab225a4b9415f878d1c6a302a01fcc4700ea311201ecc3d1ada31da018c12f028d00b6098815880470e6c0da401da74e324a00acaeb007a00cc755401189ea4bfa007c00f1302326c6248c9902062922007c00f18a249b4516400f801e329c6ad8a50801f49b40d582cf149d003629180cc800f001c2b7812f0016051c90c8007800e008c93f817c800f008c00a8007023a0662003c02324fe005409880130142047400e868d01be00940038079019e05cc1ff847901c602242e140078d360474098800b29b64414942803f001e00440068117000e054408f80c10612018a012c9d7139e33b44e1401d8262002c03290a8802b04c400980a10116008c2d98015003a01cc057401d80e6329c16684911ae21b0200ac5b3002a313c16d88bb09220072011c547004602ec0988013024a009401680791e7e01544b8402d8262004c0058547004602ec012817b024a04c400980a10016151c79f83ff02e20c2c35c8ff9102e06f4020802d0b8500960988013023a151c01180bb01421594005847902ca0fac1f783ed0d021a6c05881bd015601ac062850d017201b417785c3050a079c01285d700d100960128031193629240a68c98817311e400583ef015605ea035c00b01ae01ac0bd40ab819e032405f4089858207d2039c4ab12a501c630a80eb0289017609880aa80a307047ef404f860a048a025c12f0285010609c812d01e5005e02780210116002c098812f0096005c3ed8297008208da00bc12f0262002c045804f009601cc0288135036e01c402e801723ae0e941e4843501120bac2d185290a5642c409d80eb026e1d1c3a780b9059a04fc8d981cb057502e68d98c4e811304bc09a81310116008402780510192012c044800b00e606dc2e187ff05090226005808880e70a5403982368113080c09e82fd039a43dc0c390ce80f704c42b740518016013c010812f063d013e00b8021001604d4097877100a2035a00bc135025e01ec00594c3002e01ec005812f004204d4048805d29860614036804f019e16141e0802b07ee503c094817504e63b5203dc04b019e002c0c44073852a010202ec021011604c409a812f00ba01cc03d829f02c22aba03dc12f0262002c02e802102ad01ce2b7811d001643dc13382b705950176097813500ba087408e8201059a2b0c70389ce80bb04c4097856f0116002c21a805d155e05fc554405d811604c4097856f0042047409a807304020a7c61f8a2b020e3bd40db8fea80a3019c0c2404b826204bc2b740418082061c1399084808341ec10290748037022c0868885056e098a00bcffb04c1004e020801b002e002c00980c9205a034a020c04100f6006c8168041002e002c0da80c91ec6062c7ad40418036005c005804b04e201040da92d91d1901060fd804b0036005c064902d1eb1006e00b800b0102006c020804b02c603247af40418036002c040801701920c5a00dc00b0102005c4ba800b0102005c0648f7104e63d7200bc013001601740c9806725160144020801b00ba07bc009800b00b2005c15a80890a62065c3b791a30172))) (q (ReplayFast.packedGroup 6 0x4166800d276a1e640028055025a04e40458013003a5124002800b17b605bc9864013806e000416693b50f361d3c1788093198a1ef40e4807116050046006800b02be000c10e8001000a0044572809315910046000800f859a009c9da400d801a003c008800d00020b340458709006e381c10d8001000a2d1c0498b2a8023003400082f1059a381c00880370026024c122401380020014045803d0fb62f52008c001059a00147038011012631da007c001059a381c009800f0021004e00082cd276a1e6489580051c0e022c10a80c3012644b4987861b007a30345ea88431719004600082f1000a321c38f8cb2801f00041788005006e03440078245190d003e00082f1000a086c59a8ccb1605003600082f1059a0014703800d0e3e31da006c001059a0014703800905e2321466287bd168a2fac05a8adb04262e92004c055001600c2003c70902a9000602a812f000a002c004800702fa057c068805d013e181c0538471000205a400c91850045001e002811d147a002408e800f000e0034198879b0e9e0bcc16681ab006e086c3de81c913ce01c44ee400f80aa04bc0058009028e00dc003811d04210036004811d006e02cc0034009824a002c02a808b001200343848041011604740078a4c801b04740038005001a0474527811d000e001451e811d15a2053c41580f10e5a087468e82150022271c08e82c31391004608e89c4801304740028009000e003610e80248013047402a812f001604940ac8007000a00245218a45274e283405a821513f100260038009023a259a004c11d000e16344a780f1043a08544e3811d016a2712003c08b023a28b2002c0050116001c0098c4e800b0014003c00700aa002c09780bd0342064400080cf0d8a21aa002c0150026102c15b8055025e001c063800b000a21a406780810a460022002c055025e001c08e800b13ae003400285fb0022365a004c055025e001c08e800b00120644040898b01ae028c4f69163041a023c50140158026005400b82f1003e00a401080db00aa022c037802d0c1e180c38486b5005e01dc03c80c9019e02740d3402f800e002c02a85850056064433991a7193100b6063800b080a21a4075808d05f100a600f8021002a001c063805500161b1405e886901f2033c0c8401f802a1f6c00580550002001c097804b03220204307860302924aea00bc0150026047400b8a570296180c00689d6802f015408e84d51491005600980070b0a00ac063811d00aa002c00b812f002a00b406d8019003e295c35986c5005221a200fc007023a002c0b78a4e802f004c003811d00aa002c097801501b600b400c801f02de052c1f5851d085a03ec8c785b1022a011403c804901ae069c0548083058e005a016c01500aa04bc003800b02a6461c20280cf07da1b1428c8080803f0154097800b00324ddc08e802f059a005402a812f000e022c00580cf272e475c43580e1276a15e42f286c50a521474819879b0b522fac3c281bf047a09fc611401580aa04bc063800b00020104021801926ed004e02a812f00161c0a003c055025e002c02a8ab3019e02040c8814103021a348d8400589fa003405340018002002c0b2811d00c20004009802d000a002c1c780cf011600540bc8007009e014402b840f008d001e0058001002600b41c78179002a007c067811d0116001c79390c307ae43fc01c81f30076032a016c00b0002004c0168033073100b6005802d21ee0004877801f023a014c7d190c320ca1e948a78ce6805b002c0008013023a013402985d91f4e033c7968035003e01f486783b305621ebc835816d00b203b4389401f819200b400f8f76805b002c00080cf01923bf47b78013071e3d841d98062803f002c06485d91edd0006005802d00ca01541cb800b005a43dc8618e471c8a017c096807900ee047406780dd01220484793801f01ce00041db8483075a4dac87e402d819e017c0338055025a0e5c03b811d0192048403480d900b617648678f2d00720ecc03e802d00d6092202fc0c900ce005402a83970016033c02f90f721863dbc793806d0f5e0caa036c00b21ee496c6739064800301f401c851300160ab43d587af0e7e1c8c9dd87e507f6071487e93530001017e02f80690bb2433c7968039076601f4150802d04920404035c4eb012901a62ec8f7680cf01541c68397001643642ec90e080cb03247b7406380c60e5c02a40638026002c002811d02ca0144030c05302e1015e86c8f21076642ea029c155203d001e7938055000a430c0288007076e02ec87e405182f204743858014809f015402690cb006605e400a80cf023a001479583b30e15013601981790bb200cc00a910321c2103c0458047959a00ee10e8c48806701541c4838f019e00cc79385d91e5900ce02a8389071e0054064803321ee433c7bb8039076601f4835805702da07bc05684df055a021c3d3403380aa0e241c78111011600cc2ec85cf21fd00ce033838f0712026c2a791850716000c3ea4015802a002c7f24015802a3f62016c05b0551005601d80150bae3fbc06383d100663fc490b802d103500ce01d8015008e001474f803300a63f0a023c03b07a209f4028902d1d3d010e0978165230d005600a80cf1e060ecc045815b187900562eb8fef002a04c401d85d1242e3fc201dc5d91fd5005674f803304fa) (q (ReplayFast.packedGroup 3 0x22c61e8c51091e0bfc16c926d29a2313c62680d11791002600180070002001404580550016002462782db187a04940978159189a34dc67693a710422c545e4912b016a4dc45bb40038006001c002808b1879000e006811b000e00140458055001631240968003028e313462793a70b1a33b45e4802b1c522c5409283eb00fe023400d400d800e003c06d8021001a00440008005000e022c01b8c5107d6337c3a680b68023001c00080050116313c3848011188e053c07580f102d600fa008c0750001003e003800b02aa00360458c48800f0034000800f00aa0034096800b000e051c052400780220034045800b000e) (ReplayFast.packedGroup 0 0x12000c0038001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36069 : (runProg 6 (evenMask 217) (s36069,get4 s36069 0) p36069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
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
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h39 h56 h64 h72 h76 h80 h83 h84 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36069 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3827,(R Z7498 u83 83),(R u1 Z3 1)⟩,⟨(R (R Z1196 u83 83) u88 88),Z5232,(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R u106 (R Z2184 u98 98) 106),(R (R Z5664 u39 39) u103 103),(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨Z2979,(R Z6552 u98 98),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z221 65),(R Z4276 u84 84),(R Z7697 u28 28),(R u65 Z221 65)⟩,⟨(R Z1410 u83 83),(R Z5329 u84 84),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u109 Z2326 109),Z5802,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3083,(R Z6700 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u12 Z516 12),Z4447,Z7819,(R u12 Z516 12)⟩,⟨(R u93 Z1580 93),Z5441,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),(R Z6050 u83 83),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3303,(R Z6921 u28 28),Z3303,Z3303⟩⟩,⟨⟨Z908,(R (R Z4625 u39 39) u103 103),Z908,Z908⟩,⟨Z1838,Z5542,Z1838,Z1838⟩,⟨(R u113 Z2726 113),(R Z6290 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3559,(R Z7187 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,Z7532,(R u65 Z29 65)⟩,⟨Z1254,Z5252,Z1254,Z1254⟩,⟨Z2224,Z5693,Z2224,Z2224⟩,⟨Z3003,Z6586,Z3003,Z3003⟩⟩,⟨⟨(R u72 Z286 72),Z4322,(R (R Z7722 u28 28) u64 64),(R u72 Z286 72)⟩,⟨(R u29 Z1476 29),(R Z5358 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2383 45),(R (R Z5831 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3099,(R Z6795 u28 28),Z3099,Z3099⟩⟩,⟨⟨(R Z560 u76 76),Z4507,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u80 Z1648 80),(R (R Z5465 u39 39) u103 103),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2532 49),Z6092,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3327,(R Z7008 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z993,Z4684,Z993,Z993⟩,⟨Z1869,Z5572,Z1869,Z1869⟩,⟨Z2778,(R Z6398 u64 64),Z2778,Z2778⟩,⟨Z3618,Z7266,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4196,(R Z7560 u64 64),(R u65 Z63 65)⟩,⟨Z1336,Z5280,Z1336,Z1336⟩,⟨(R u12 Z2260 12),Z5720,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3026,Z6618,Z3026,Z3026⟩⟩,⟨⟨(R Z352 u103 103),Z4367,(R Z7745 u98 98),(R Z352 u103 103)⟩,⟨(R u93 Z1497 93),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5966,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3182 u64 64),(R Z6832 u28 28),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4546,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R Z1787 u39 39),Z5494,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2590 49),Z6154,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3382,(R Z7084 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u93 Z1083 93),Z4732,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1960,Z5596,Z1960,Z1960⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6446 u64 64) u83 83),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,⟨Z3675,(R Z7330 u83 83),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4234,(R Z7606 u83 83),(R u1 Z104 1)⟩,⟨Z1359,Z5310,Z1359,Z1359⟩,⟨(R u45 Z2303 45),(R (R Z5763 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3048,Z6660,Z3048,Z3048⟩⟩,⟨⟨(R u65 Z440 65),Z4410,(R Z7786 u64 64),(R u65 Z440 65)⟩,⟨(R u93 Z1530 93),(R Z5410 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2492 49),Z6008,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3242,Z6856,Z3242,Z3242⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4584,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1822,Z5520,Z1822,Z1822⟩,⟨Z2652,Z6238,Z2652,Z2652⟩,⟨Z3467,(R (R Z7136 u64 64) u98 98),Z3467,Z3467⟩⟩,⟨⟨(R Z1145 u88 88),Z5212,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u72 Z2071 72),(R (R Z5629 u39 39) u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u113 Z2933 113),(R Z6522 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3760,Z7370,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3843,(R Z7514 u28 28),(R u1 Z14 1)⟩,⟨(R Z1200 u83 83),Z5236,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u106 (R Z2188 u98 98) 106),Z5671,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z2985,(R Z6562 u98 98),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4282 u39 39) u84 84) u103 103),(R (R Z7704 u28 28) u64 64),(R u65 Z239 65)⟩,⟨Z1443,(R Z5335 u84 84),Z1443,Z1443⟩,⟨(R u45 Z2332 45),Z5808,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3087,Z6725,Z3087,Z3087⟩⟩,⟨⟨(R u12 Z522 12),Z4463,Z7833,(R u12 Z522 12)⟩,⟨(R u93 Z1590 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),(R Z6062 u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3312 u120 120),(R Z6949 u98 98),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4631 u39 39) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1851,Z5550,Z1851,Z1851⟩,⟨Z2742,(R Z6352 u83 83),Z2742,Z2742⟩,⟨Z3572,(R (R Z7216 u28 28) u83 83),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,Z7539,(R u65 Z34 65)⟩,⟨(R u93 Z1286 93),Z5257,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2236,Z5700,Z2236,Z2236⟩,⟨Z3007,Z6594,Z3007,Z3007⟩⟩,⟨⟨Z300,Z4336,(R (R Z7726 u28 28) u64 64),Z300⟩,⟨(R u93 Z1485 93),(R Z5364 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),Z5854,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3103,Z6803,Z3103,Z3103⟩⟩,⟨⟨(R u12 Z567 12),Z4518,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5472,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6118 u83 83),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3335,Z7016,Z3335,Z3335⟩⟩,⟨⟨(R u24 Z1001 24),Z4690,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 Z1917 109),Z5578,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2782 u120 120),(R (R Z6410 u83 83) u98 98),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3633,Z7285,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4202,(R (R Z7582 u28 28) u83 83),(R u65 Z69 65)⟩,⟨Z1346,(R (R Z5286 u39 39) u103 103),Z1346,Z1346⟩,⟨(R u106 Z2270 106),(R (R Z5726 u39 39) u103 103),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3032,Z6630,Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4374,(R Z7751 u98 98),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1501 29),(R Z5388 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2470 80),(R Z5980 u83 83),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3199,(R Z6839 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4551,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1799,Z5500,Z1799,Z1799⟩,⟨(R u113 Z2603 113),(R Z6190 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3434,Z7090,Z3434,Z3434⟩⟩,⟨⟨Z1101,(R Z5196 u84 84),Z1101,Z1101⟩,⟨(R Z1973 u98 98),(R (R Z5600 u39 39) u103 103),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u56 Z2843 56),(R Z6498 u28 28),(R u56 Z2843 56),(R u56 Z2843 56)⟩,⟨Z3691,(R Z7346 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4246,(R Z7620 u83 83),(R u65 Z125 65)⟩,⟨Z1380,(R Z5314 u84 84),Z1380,Z1380⟩,⟨(R u109 Z2314 109),Z5776,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3052,(R Z6670 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z455,Z4420,Z7797,Z455⟩,⟨(R Z1552 u78 78),Z5420,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2497 49),Z6016,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3258,Z6863,Z3258,Z3258⟩⟩,⟨⟨Z830,(R (R Z4590 u39 39) u103 103),Z830,Z830⟩,⟨Z1826,(R (R Z5524 u39 39) u103 103),Z1826,Z1826⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z6254 u98 98),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3495,Z7146,Z3495,Z3495⟩⟩,⟨⟨(R u24 Z1149 24),Z5217,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u45 Z2095 45),Z5640,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2953,(R (R Z6530 u28 28) u64 64),Z2953,Z2953⟩,⟨Z3764,(R Z7382 u64 64),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3850,(R (R Z7521 u28 28) u64 64),(R u65 Z21 65)⟩,⟨(R u24 Z1206 24),Z5241,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2199,Z5677,Z2199,Z2199⟩,⟨(R u106 Z2989 106),Z6570,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u14 Z264 14),(R Z4294 u84 84),(R Z7708 u28 28),(R u14 Z264 14)⟩,⟨(R Z1462 u76 76),(R Z5340 u84 84),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5815,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3091,Z6746,Z3091,Z3091⟩⟩,⟨⟨Z550,Z4472,Z7844,Z550⟩,⟨(R u93 Z1594 93),Z5453,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),Z6074,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3316 u120 120),(R Z6958 u64 64),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z934,(R (R Z4640 u39 39) u103 103),Z934,Z934⟩,⟨Z1861,Z5556,Z1861,Z1861⟩,⟨(R u56 Z2750 56),Z6366,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3591,(R Z7241 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,Z7543,(R u1 Z38 1)⟩,⟨Z1304,Z5266,Z1304,Z1304⟩,⟨Z2240,Z5707,Z2240,Z2240⟩,⟨Z3015,Z6602,Z3015,Z3015⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4340 u39 39) u103 103),(R (R Z7731 u28 28) u64 64),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1489 93),(R Z5372 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2420 109),Z5861,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6810 u83 83),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4523 u39 39) u103 103),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5478,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,(R Z6130 u98 98),Z2575,Z2575⟩,⟨Z3352,(R Z7030 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z1013 u28 28),Z4706,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1936,Z5585,Z1936,Z1936⟩,⟨(R Z2786 u120 120),(R Z6420 u83 83),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3642,Z7312,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4210,(R (R (R Z7587 u28 28) u64 64) u83 83),(R u1 Z90 1)⟩,⟨Z1350,(R (R Z5291 u39 39) u103 103),Z1350,Z1350⟩,⟨Z2276,(R (R Z5731 u39 39) u103 103),Z2276,Z2276⟩,⟨Z3038,Z6640,Z3038,Z3038⟩⟩,⟨⟨(R u72 Z392 72),Z4382,(R Z7761 u98 98),(R u72 Z392 72)⟩,⟨(R u29 Z1505 29),(R (R (R Z5394 u39 39) u84 84) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2476 80),(R Z5992 u98 98),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3208,(R Z6845 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4557 u39 39) u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R Z1813 u103 103),Z5507,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2615 113),Z6198,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3454,(R Z7101 u83 83),Z3454,Z3454⟩⟩,⟨⟨Z1114,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1114,Z1114⟩,⟨Z2030,Z5611,Z2030,Z2030⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z6506 u28 28),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,⟨Z3722,(R (R Z7352 u28 28) u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,Z4251,(R (R Z7629 u64 64) u83 83),Z141⟩,⟨(R Z1384 u28 28),(R Z5318 u84 84),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2318 109),Z5786,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3066,Z6678,Z3066,Z3066⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4432,Z7803,(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1556 29),Z5430,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),Z6024,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3263,Z6869,Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4600,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1830,Z5530,Z1830,Z1830⟩,⟨(R (R Z2680 u84 84) u120 120),Z6264,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3501,Z7152,Z3501,Z3501⟩⟩,⟨⟨(R u24 Z1155 24),Z5222,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2121 109),Z5645,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2969 u42 42),(R Z6538 u98 98),(R Z2969 u42 42),(R Z2969 u42 42)⟩,⟨Z3773,(R Z7394 u64 64),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R Z7525 u98 98),(R u65 Z25 65)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5246,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2214,(R (R Z5682 u39 39) u103 103),Z2214,Z2214⟩,⟨Z2994,Z6578,Z2994,Z2994⟩⟩,⟨⟨(R u72 Z276 72),(R Z4310 u84 84),(R Z7716 u28 28),(R u72 Z276 72)⟩,⟨(R u29 Z1468 29),(R Z5350 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z5826 u39 39) u103 103),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3095,(R Z6763 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z556,Z4490,Z556,Z556⟩,⟨(R u80 Z1638 80),Z5461,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2528 49),Z6084,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3320,(R Z6994 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z960,(R (R Z4647 u39 39) u103 103),Z960,Z960⟩,⟨(R Z1865 u98 98),(R (R Z5561 u39 39) u103 103),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2768,Z6380,Z2768,Z2768⟩,⟨Z3614,(R Z7249 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3963,(R Z7551 u64 64),(R u1 Z42 1)⟩,⟨(R Z1328 u28 28),Z5275,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u12 Z2249 12),Z5715,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3020,Z6610,Z3020,Z3020⟩⟩,⟨⟨(R u72 Z329 72),Z4358,(R Z7737 u98 98),(R u72 Z329 72)⟩,⟨(R u93 Z1493 93),(R Z5377 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2440,Z5954,Z2440,Z2440⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6817 u64 64) u83 83),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4532,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1735,(R (R Z5483 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u49 Z2586 49),Z6140,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3359,(R Z7057 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u93 Z1070 93),Z4726,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1945,(R (R Z5590 u39 39) u103 103),Z1945,Z1945⟩,⟨Z2828,(R Z6430 u83 83),Z2828,Z2828⟩,⟨Z3651,(R Z7319 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4222 u39 39) u103 103),(R (R Z7591 u83 83) u98 98),(R u1 Z100 1)⟩,⟨Z1355,Z5302,Z1355,Z1355⟩,⟨Z2285,Z5745,Z2285,Z2285⟩,⟨Z3044,(R Z6652 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z406,Z4388,(R Z7775 u64 64),Z406⟩,⟨(R u29 Z1509 29),(R Z5405 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2480 80),Z6000,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R Z3233 u64 64),Z6849,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4578,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1818,(R (R Z5513 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u56 Z2645 56),Z6210,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3460,(R Z7128 u98 98),Z3460,Z3460⟩⟩,⟨⟨Z1140,(R Z5207 u84 84),Z1140,Z1140⟩,⟨(R u56 Z2047 56),Z5623,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z6514 u28 28),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,⟨Z3741,(R (R Z7361 u64 64) u98 98),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4260 u84 84),(R (R Z7690 u28 28) u98 98),(R u72 Z180 72)⟩,⟨Z1396,(R Z5325 u84 84),Z1396,Z1396⟩,⟨(R u109 Z2322 109),(R (R Z5791 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z6690,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4438 u39 39) u103 103),Z7808,(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1566 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),Z6032,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3296,(R Z6877 u64 64),Z3296,Z3296⟩⟩,⟨⟨Z883,Z4614,Z883,Z883⟩,⟨Z1834,Z5536,Z1834,Z1834⟩,⟨(R u113 Z2713 113),Z6278,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3517,Z7165,Z3517,Z3517⟩⟩,⟨⟨Z1164,Z5226,Z1164,Z1164⟩,⟨(R u106 Z2174 106),Z5654,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2973,(R Z6544 u98 98),Z2973,Z2973⟩,⟨Z3794,(R Z7492 u83 83),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R (R Z7500 u64 64) u83 83),(R u1 Z4 1)⟩,⟨(R (R Z1197 u83 83) u88 88),Z5233,(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R u106 Z2185 106),Z5666,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u106 Z2982 106),(R Z6554 u98 98),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4277 u84 84),(R Z7698 u28 28),(R u65 Z227 65)⟩,⟨(R Z1411 u83 83),(R Z5330 u84 84),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u109 Z2328 109),Z5804,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3084,(R Z6708 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u12 Z517 12),Z4450,(R Z7822 u64 64),(R u12 Z517 12)⟩,⟨(R u93 Z1581 93),Z5442,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),(R Z6052 u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3306,(R Z6931 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z926,(R (R Z4626 u39 39) u103 103),Z926,Z926⟩,⟨Z1839,(R (R Z5543 u39 39) u103 103),Z1839,Z1839⟩,⟨Z2731,(R Z6291 u64 64),Z2731,Z2731⟩,⟨Z3563,(R Z7202 u83 83),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,Z7533,(R u65 Z30 65)⟩,⟨(R u29 Z1255 29),Z5253,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2225,Z5696,Z2225,Z2225⟩,⟨Z3004,Z6588,Z3004,Z3004⟩⟩,⟨⟨(R u72 Z289 72),Z4323,(R Z7723 u28 28),(R u72 Z289 72)⟩,⟨(R u29 Z1477 29),(R Z5361 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),(R (R Z5835 u39 39) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3100,(R Z6796 u98 98),Z3100,Z3100⟩⟩,⟨⟨(R Z561 u76 76),Z4510,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u80 Z1651 80),Z5467,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2549 113),(R Z6100 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3328,Z7009,Z3328,Z3328⟩⟩,⟨⟨(R u24 Z995 24),Z4686,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1870 u98 98),Z5574,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2779,(R Z6400 u64 64),Z2779,Z2779⟩,⟨Z3619,(R Z7271 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4198,Z7564,(R u65 Z64 65)⟩,⟨Z1341,Z5282,Z1341,Z1341⟩,⟨(R u12 Z2261 12),Z5722,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3029,Z6622,Z3029,Z3029⟩⟩,⟨⟨(R u72 Z380 72),Z4370,(R (R Z7747 u64 64) u98 98),(R u72 Z380 72)⟩,⟨(R u93 Z1498 93),(R Z5384 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5968,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3183,(R Z6833 u28 28),Z3183,Z3183⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4547,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R Z1788 u39 39),Z5496,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),Z6156,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3384,Z7086,Z3384,Z3384⟩⟩,⟨⟨Z1091,(R Z5193 u84 84),Z1091,Z1091⟩,⟨Z1966,Z5597,Z1966,Z1966⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6448 u64 64) u83 83),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,⟨Z3677,(R (R Z7331 u64 64) u83 83),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4242,(R Z7608 u83 83),(R u65 Z115 65)⟩,⟨Z1360,Z5311,Z1360,Z1360⟩,⟨(R u45 Z2304 45),(R (R Z5765 u39 39) u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3049,Z6664,Z3049,Z3049⟩⟩,⟨⟨(R u65 Z441 65),Z4414,Z7789,(R u65 Z441 65)⟩,⟨(R u93 Z1531 93),(R Z5411 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2493 49),Z6010,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3243,Z6857,Z3243,Z3243⟩⟩,⟨⟨(R u80 Z813 80),Z4586,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1823,Z5521,Z1823,Z1823⟩,⟨Z2662,(R Z6242 u83 83),Z2662,Z2662⟩,⟨Z3488,Z7137,Z3488,Z3488⟩⟩,⟨⟨Z1146,Z5213,Z1146,Z1146⟩,⟨(R u72 Z2074 72),(R (R Z5630 u39 39) u103 103),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2942,(R Z6524 u28 28),Z2942,Z2942⟩,⟨Z3761,Z7371,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3845,(R Z7516 u28 28),(R u1 Z18 1)⟩,⟨(R u24 Z1202 24),Z5237,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2189,(R (R Z5672 u39 39) u103 103),Z2189,Z2189⟩,⟨(R u106 Z2986 106),(R (R Z6566 u64 64) u98 98),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z244,(R Z4290 u84 84),(R Z7705 u28 28),Z244⟩,⟨Z1446,(R Z5337 u84 84),Z1446,Z1446⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5809,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3088,(R Z6735 u83 83),Z3088,Z3088⟩⟩,⟨⟨Z524,Z4466,Z7835,Z524⟩,⟨(R u93 Z1591 93),Z5448,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),Z6066,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3313,Z6950,Z3313,Z3313⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4632 u39 39) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1852,(R (R Z5551 u39 39) u103 103),Z1852,Z1852⟩,⟨Z2743,(R Z6358 u28 28),Z2743,Z2743⟩,⟨Z3574,(R (R Z7238 u28 28) u98 98),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3879,Z7540,Z35⟩,⟨(R u93 Z1287 93),Z5259,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2237,Z5701,Z2237,Z2237⟩,⟨Z3009,Z6596,Z3009,Z3009⟩⟩,⟨⟨Z314,(R (R Z4337 u39 39) u103 103),(R Z7727 u28 28),Z314⟩,⟨(R u93 Z1486 93),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),Z5855,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3104,(R Z6805 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u12 Z569 12),Z4519,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5473 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6120 u83 83),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3337,(R Z7021 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u24 Z1002 24),Z4691,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1920 u103 103),Z5579,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2783 u120 120),(R Z6414 u83 83),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3635,(R Z7307 u83 83),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4203,(R (R Z7583 u28 28) u83 83),(R Z87 u98 98)⟩,⟨Z1347,(R (R Z5287 u39 39) u103 103),Z1347,Z1347⟩,⟨(R u106 Z2271 106),(R (R Z5727 u39 39) u103 103),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3034,Z6632,Z3034,Z3034⟩⟩,⟨⟨(R u72 Z386 72),Z4378,(R (R Z7753 u64 64) u98 98),(R u72 Z386 72)⟩,⟨(R u29 Z1502 29),(R Z5389 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2471 80),(R Z5986 u28 28),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3205,(R Z6840 u98 98),Z3205,Z3205⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4552,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1800,Z5501,Z1800,Z1800⟩,⟨(R u113 Z2604 113),(R Z6191 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3437,Z7091,Z3437,Z3437⟩⟩,⟨⟨(R u24 Z1107 24),(R Z5197 u84 84),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1974,Z5603,Z1974,Z1974⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6500 u28 28),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,⟨Z3696,(R Z7347 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4247,(R (R Z7622 u64 64) u83 83),(R u65 Z127 65)⟩,⟨(R Z1381 u28 28),(R Z5315 u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2315 109),Z5777,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3054,(R Z6672 u64 64),Z3054,Z3054⟩⟩,⟨⟨Z459,Z4422,Z7799,Z459⟩,⟨Z1553,(R (R Z5423 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u49 Z2498 49),Z6018,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3259,Z6864,Z3259,Z3259⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4591 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1827,Z5526,Z1827,Z1827⟩,⟨(R (R Z2677 u84 84) u120 120),Z6258,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3496,Z7148,Z3496,Z3496⟩⟩,⟨⟨(R u24 Z1151 24),Z5219,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5641,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2957,(R (R Z6532 u28 28) u64 64),Z2957,Z2957⟩,⟨Z3765,(R Z7387 u64 64),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R Z7522 u98 98),(R u65 Z22 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5242,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2209,Z5678,Z2209,Z2209⟩,⟨Z2990,Z6572,Z2990,Z2990⟩⟩,⟨⟨(R u14 Z265 14),(R Z4296 u84 84),(R (R Z7711 u28 28) u64 64),(R u14 Z265 14)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5341 u84 84),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5816,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3092,(R Z6751 u83 83),Z3092,Z3092⟩⟩,⟨⟨Z551,Z4479,(R Z7845 u64 64),Z551⟩,⟨(R u93 Z1595 93),Z5455,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),Z6078,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3317,(R Z6965 u83 83),Z3317,Z3317⟩⟩,⟨⟨Z941,(R (R Z4642 u39 39) u103 103),Z941,Z941⟩,⟨Z1862,Z5557,Z1862,Z1862⟩,⟨Z2751,Z6368,Z2751,Z2751⟩,⟨Z3595,(R Z7244 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,Z7544,(R u1 Z39 1)⟩,⟨Z1307,(R (R Z5269 u39 39) u103 103),Z1307,Z1307⟩,⟨Z2241,Z5708,Z2241,Z2241⟩,⟨Z3016,Z6604,Z3016,Z3016⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4346,(R Z7733 u98 98),(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1490 93),(R Z5373 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),Z5862,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6811 u83 83),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4524 u39 39) u103 103),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5479,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),Z6134,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3353,(R Z7042 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z1042,Z4722,Z1042,Z1042⟩,⟨Z1937,Z5586,Z1937,Z1937⟩,⟨Z2787,(R Z6422 u83 83),Z2787,Z2787⟩,⟨Z3644,Z7314,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4215,(R (R Z7588 u83 83) u98 98),(R u1 Z91 1)⟩,⟨Z1352,Z5298,Z1352,Z1352⟩,⟨(R u106 Z2279 106),Z5740,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3041,Z6644,Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4383,(R (R Z7762 u64 64) u98 98),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R (R Z5395 u39 39) u84 84) u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u80 Z2477 80),Z5994,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3209,(R Z6846 u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4559 u39 39) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1814 u103 103),Z5508,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2628,Z6200,Z2628,Z2628⟩,⟨Z3455,(R (R Z7106 u64 64) u83 83),Z3455,Z3455⟩⟩,⟨⟨Z1127,(R Z5203 u84 84),Z1127,Z1127⟩,⟨Z2041,(R (R Z5617 u39 39) u103 103),Z2041,Z2041⟩,⟨(R u56 Z2852 56),(R Z6508 u28 28),(R u56 Z2852 56),(R u56 Z2852 56)⟩,⟨Z3733,(R Z7353 u98 98),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4252,(R Z7630 u83 83),(R u12 Z161 12)⟩,⟨(R Z1385 u28 28),(R (R (R Z5319 u39 39) u84 84) u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2319 109),Z5787,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6680,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z476 14),Z4435,Z7804,(R u14 Z476 14)⟩,⟨(R u29 Z1557 29),Z5431,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),(R Z6026 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3291,Z6871,Z3291,Z3291⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4602,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1831,Z5531,Z1831,Z1831⟩,⟨(R u49 Z2682 49),Z6270,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3505,Z7156,Z3505,Z3505⟩⟩,⟨⟨(R u24 Z1158 24),Z5223,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2122 109),Z5646,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2970 u42 42),(R Z6539 u98 98),(R Z2970 u42 42),(R Z2970 u42 42)⟩,⟨Z3774,(R Z7397 u64 64),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R Z7529 u98 98),(R u65 Z26 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5248,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2218,(R (R Z5684 u39 39) u103 103),Z2218,Z2218⟩,⟨Z2999,Z6580,Z2999,Z2999⟩⟩,⟨⟨(R u72 Z277 72),Z4314,(R (R Z7717 u28 28) u64 64),(R u72 Z277 72)⟩,⟨(R u29 Z1469 29),(R Z5351 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z5827 u39 39) u103 103),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3096,(R Z6768 u28 28),Z3096,Z3096⟩⟩,⟨⟨Z557,Z4494,Z557,Z557⟩,⟨Z1639,Z5462,Z1639,Z1639⟩,⟨(R u49 Z2529 49),Z6086,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3321,(R Z6995 u98 98),Z3321,Z3321⟩⟩,⟨⟨Z962,(R (R Z4648 u39 39) u103 103),Z962,Z962⟩,⟨(R Z1866 u98 98),(R (R Z5563 u39 39) u103 103),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2769,Z6382,Z2769,Z2769⟩,⟨Z3615,(R Z7251 u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4190 u84 84),Z7554,(R u1 Z44 1)⟩,⟨(R Z1329 u28 28),Z5276,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u12 Z2251 12),Z5716,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3022,Z6612,Z3022,Z3022⟩⟩,⟨⟨(R u72 Z331 72),Z4362,(R (R Z7740 u64 64) u98 98),(R u72 Z331 72)⟩,⟨(R u93 Z1494 93),(R Z5379 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2456 u64 64),Z5956,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3158,(R (R Z6829 u28 28) u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4536,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1736 u42 42),(R (R Z5485 u39 39) u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2587 49),Z6146,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3372,Z7064,Z3372,Z3372⟩⟩,⟨⟨(R u93 Z1076 93),Z4727,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1946,Z5592,Z1946,Z1946⟩,⟨Z2831,(R Z6434 u83 83),Z2831,Z2831⟩,⟨Z3654,(R (R Z7321 u28 28) u83 83),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4223 u39 39) u103 103),(R Z7597 u83 83),(R u1 Z101 1)⟩,⟨Z1356,Z5304,Z1356,Z1356⟩,⟨(R Z2293 u76 76),Z5751,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3045,Z6654,Z3045,Z3045⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4392 u39 39) u103 103),Z7776,(R u1 Z408 1)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5406 u84 84),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u80 Z2481 80),Z6002,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3234 u64 64),Z6850,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z759 80),Z4580,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1819,Z5515,Z1819,Z1819⟩,⟨(R u56 Z2646 56),Z6214,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3462,(R Z7129 u98 98),Z3462,Z3462⟩⟩,⟨⟨(R Z1142 u88 88),Z5208,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5624,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6516 u28 28),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,⟨Z3756,Z7362,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4262 u84 84),(R (R Z7691 u28 28) u98 98),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1407 u83 83),(R Z5326 u84 84),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u109 Z2323 109),(R (R Z5793 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3079,Z6692,Z3079,Z3079⟩⟩,⟨⟨Z512,(R (R Z4439 u39 39) u103 103),Z7810,Z512⟩,⟨(R u29 Z1567 29),Z5437,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z6034,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3297,(R Z6880 u64 64),Z3297,Z3297⟩⟩,⟨⟨Z894,Z4616,Z894,Z894⟩,⟨Z1835,Z5537,Z1835,Z1835⟩,⟨(R u113 Z2714 113),Z6280,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3522,(R Z7169 u64 64),Z3522,Z3522⟩⟩,⟨⟨Z1167,(R (R Z5227 u39 39) u103 103),Z1167,Z1167⟩,⟨(R u106 Z2175 106),(R (R Z5655 u39 39) u103 103),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u106 Z2975 106),(R Z6546 u98 98),(R u106 Z2975 106),(R u106 Z2975 106)⟩,⟨Z3799,(R Z7493 u83 83),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R (R Z7512 u28 28) u98 98),(R u1 Z8 1)⟩,⟨(R Z1198 u88 88),Z5234,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 (R Z2186 u98 98) 106),Z5669,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z2983,(R Z6556 u98 98),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z232 65),(R Z4280 u84 84),(R Z7699 u28 28),(R u65 Z232 65)⟩,⟨(R Z1412 u83 83),(R (R (R Z5332 u39 39) u84 84) u103 103),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2329,Z5805,Z2329,Z2329⟩,⟨Z3085,(R Z6712 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u12 Z518 12),Z4458,Z7825,(R u12 Z518 12)⟩,⟨(R u93 Z1582 93),Z5443,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),(R Z6058 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3309,(R Z6946 u83 83),Z3309,Z3309⟩⟩,⟨⟨Z927,(R (R Z4627 u39 39) u103 103),Z927,Z927⟩,⟨Z1849,Z5545,Z1849,Z1849⟩,⟨Z2734,(R Z6292 u64 64),Z2734,Z2734⟩,⟨Z3564,(R Z7204 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,Z7537,(R u65 Z31 65)⟩,⟨Z1278,Z5255,Z1278,Z1278⟩,⟨Z2231,Z5697,Z2231,Z2231⟩,⟨Z3005,Z6590,Z3005,Z3005⟩⟩,⟨⟨Z292,Z4326,(R Z7724 u28 28),Z292⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5362 u84 84),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2386 45),(R (R Z5836 u39 39) u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3101,Z6798,Z3101,Z3101⟩⟩,⟨⟨(R Z562 u76 76),Z4511,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1654 u88 88),Z5468,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2550 113),Z6106,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3331,Z7010,Z3331,Z3331⟩⟩,⟨⟨(R u24 Z996 24),Z4687,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u109 Z1905 109),Z5575,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,(R (R Z6406 u28 28) u83 83),Z2780,Z2780⟩,⟨Z3620,(R Z7277 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4199,(R (R Z7580 u28 28) u83 83),(R u65 Z66 65)⟩,⟨Z1344,Z5283,Z1344,Z1344⟩,⟨(R u12 Z2262 12),Z5723,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3030,(R Z6626 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4372,(R Z7748 u98 98),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1499 93),(R Z5385 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5974,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3195,(R Z6834 u28 28),Z3195,Z3195⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4548,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1789,Z5497,Z1789,Z1789⟩,⟨Z2600,Z6178,Z2600,Z2600⟩,⟨Z3385,Z7087,Z3385,Z3385⟩⟩,⟨⟨Z1095,(R Z5194 u84 84),Z1095,Z1095⟩,⟨(R Z1971 u98 98),Z5598,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z6494 u28 28) u98 98),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,⟨Z3679,(R Z7344 u28 28),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4243,(R (R Z7611 u64 64) u83 83),(R u65 Z116 65)⟩,⟨Z1376,Z5312,Z1376,Z1376⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5766 u39 39) u103 103),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3050,Z6666,Z3050,Z3050⟩⟩,⟨⟨(R u65 Z446 65),Z4417,(R Z7790 u64 64),(R u65 Z446 65)⟩,⟨(R u93 Z1533 93),(R Z5417 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2494 49),Z6012,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3245,Z6860,Z3245,Z3245⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4587,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1824,Z5522,Z1824,Z1824⟩,⟨Z2668,(R Z6250 u28 28),Z2668,Z2668⟩,⟨Z3489,Z7138,Z3489,Z3489⟩⟩,⟨⟨(R Z1147 u88 88),(R (R Z5214 u39 39) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5631 u39 39) u103 103),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2946,(R Z6526 u28 28),Z2946,Z2946⟩,⟨Z3762,(R Z7376 u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R Z7517 u28 28),(R u65 Z19 65)⟩,⟨(R u24 Z1203 24),Z5238,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2197,Z5674,Z2197,Z2197⟩,⟨Z2987,(R (R Z6567 u64 64) u98 98),Z2987,Z2987⟩⟩,⟨⟨Z247,(R Z4292 u84 84),(R Z7706 u28 28),Z247⟩,⟨Z1452,(R Z5338 u84 84),Z1452,Z1452⟩,⟨(R u45 Z2337 45),Z5810,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3089,(R Z6738 u98 98),Z3089,Z3089⟩⟩,⟨⟨Z528,Z4467,(R Z7836 u64 64),Z528⟩,⟨(R u93 Z1592 93),Z5449,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),Z6068,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3314 u120 120),Z6951,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4638 u39 39) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1853,Z5553,Z1853,Z1853⟩,⟨(R u56 Z2748 56),(R Z6360 u28 28),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3575,(R Z7239 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,Z7541,(R u1 Z36 1)⟩,⟨(R u93 Z1292 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2238,Z5705,Z2238,Z2238⟩,⟨Z3011,(R Z6598 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4338 u39 39) u103 103),(R Z7728 u28 28),(R Z321 u8 8)⟩,⟨(R u93 Z1487 93),(R Z5367 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),Z5856,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3105,(R (R Z6807 u28 28) u83 83),Z3105,Z3105⟩⟩,⟨⟨(R u12 Z574 12),Z4520,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5475,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6126 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3339,(R Z7026 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z1005,Z4702,Z1005,Z1005⟩,⟨Z1924,Z5580,Z1924,Z1924⟩,⟨(R Z2784 u120 120),(R Z6416 u83 83),(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3639,(R Z7309 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,Z4204,(R (R Z7584 u28 28) u83 83),Z88⟩,⟨Z1348,(R (R Z5289 u39 39) u103 103),Z1348,Z1348⟩,⟨Z2273,(R (R Z5729 u39 39) u103 103),Z2273,Z2273⟩,⟨Z3035,Z6634,Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4380,(R Z7757 u98 98),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2473,(R Z5988 u28 28),Z2473,Z2473⟩,⟨Z3206,(R Z6841 u98 98),Z3206,Z3206⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4555,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1801,Z5502,Z1801,Z1801⟩,⟨(R u113 Z2612 113),(R Z6192 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3451,(R Z7094 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u24 Z1108 24),(R Z5198 u84 84),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1975 u98 98),Z5607,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u56 Z2846 56),(R Z6502 u28 28),(R u56 Z2846 56),(R u56 Z2846 56)⟩,⟨Z3716,(R Z7348 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4248,(R Z7625 u83 83),(R u65 Z129 65)⟩,⟨(R Z1382 u28 28),(R Z5316 u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2316 109),Z5778,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3055,Z6674,Z3055,Z3055⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4426,Z7800,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1554 29),Z5426,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2502 49),Z6020,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3260,Z6866,Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4592 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1828,Z5527,Z1828,Z1828⟩,⟨(R Z2678 u84 84),Z6260,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3498,Z7150,Z3498,Z3498⟩⟩,⟨⟨(R u24 Z1152 24),Z5220,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5642,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2959,(R Z6534 u98 98),Z2959,Z2959⟩,⟨Z3767,Z7390,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3856,(R Z7523 u98 98),(R u65 Z23 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5244,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2211,Z5679,Z2211,Z2211⟩,⟨(R u106 Z2991 106),Z6574,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4302 u84 84),(R Z7712 u28 28),(R u14 Z267 14)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5343 u84 84),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2357 109),(R (R Z5823 u39 39) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3093,(R Z6753 u28 28),Z3093,Z3093⟩⟩,⟨⟨Z554,(R (R Z4481 u39 39) u103 103),Z7846,Z554⟩,⟨Z1606,(R (R Z5456 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u49 Z2526 49),Z6080,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3318,(R (R Z6991 u28 28) u64 64),Z3318,Z3318⟩⟩,⟨⟨Z957,(R (R Z4643 u39 39) u103 103),Z957,Z957⟩,⟨Z1863,Z5558,Z1863,Z1863⟩,⟨Z2752,Z6374,Z2752,Z2752⟩,⟨Z3596,(R (R Z7247 u28 28) u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R Z7545 u64 64),(R u1 Z40 1)⟩,⟨Z1317,Z5271,Z1317,Z1317⟩,⟨Z2242,(R (R Z5709 u39 39) u103 103),Z2242,Z2242⟩,⟨Z3018,Z6606,Z3018,Z3018⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4349,(R Z7734 u98 98),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1491 93),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2424 109),Z5868,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6812 u83 83),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4530,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R Z1733 u42 42),Z5480,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2578 49),Z6136,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3355,Z7054,Z3355,Z3355⟩⟩,⟨⟨(R u29 Z1044 29),Z4723,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,Z5587,Z1940,Z1940⟩,⟨(R u56 Z2796 56),(R Z6426 u83 83),(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3645,Z7315,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4217,(R (R Z7589 u83 83) u98 98),(R u1 Z92 1)⟩,⟨Z1353,Z5300,Z1353,Z1353⟩,⟨(R u106 Z2280 106),Z5741,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3042,Z6648,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4384,Z7769,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1507 29),(R (R (R Z5396 u39 39) u84 84) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2478,Z5996,Z2478,Z2478⟩,⟨Z3211,(R (R Z6847 u64 64) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4560 u39 39) u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1815,Z5510,Z1815,Z1815⟩,⟨Z2637,Z6202,Z2637,Z2637⟩,⟨Z3456,(R Z7120 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z1128,(R Z5205 u84 84),Z1128,Z1128⟩,⟨(R u56 Z2042 56),Z5619,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z6510 u28 28),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,⟨Z3735,(R Z7354 u98 98),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4254 u84 84),(R (R Z7688 u28 28) u98 98),(R Z164 u8 8)⟩,⟨Z1392,(R Z5321 u84 84),Z1392,Z1392⟩,⟨(R u109 Z2320 109),Z5788,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6682,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u106 Z495 106),Z4436,Z7806,(R u106 Z495 106)⟩,⟨(R u29 Z1564 29),Z5432,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),(R Z6028 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3293,(R Z6873 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4604,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1832,Z5533,Z1832,Z1832⟩,⟨(R u49 Z2694 49),Z6272,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3506,(R Z7157 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z1160,Z5224,Z1160,Z1160⟩,⟨(R u106 Z2165 106),Z5650,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z2971 u42 42),(R Z6540 u98 98),(R Z2971 u42 42),(R Z2971 u42 42)⟩,⟨Z3786,(R (R Z7490 u28 28) u83 83),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R (R Z7530 u64 64) u98 98),(R u65 Z27 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5249,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2220,(R (R Z5685 u39 39) u103 103),Z2220,Z2220⟩,⟨Z3000,Z6582,Z3000,Z3000⟩⟩,⟨⟨Z283,Z4318,(R Z7718 u28 28),Z283⟩,⟨(R u29 Z1472 29),(R Z5352 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2363 109),(R (R Z5829 u39 39) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3097,(R Z6769 u98 98),Z3097,Z3097⟩⟩,⟨⟨Z558,Z4502,Z558,Z558⟩,⟨(R u80 Z1642 80),Z5463,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2530 49),Z6088,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3325,(R (R Z7000 u64 64) u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u24 Z990 24),Z4682,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1867 u98 98),(R (R Z5564 u39 39) u103 103),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2770,Z6384,Z2770,Z2770⟩,⟨Z3616,Z7257,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4194,(R Z7556 u64 64),(R u1 Z45 1)⟩,⟨(R Z1330 u28 28),(R (R Z5277 u39 39) u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u12 Z2252 12),(R (R Z5717 u39 39) u103 103),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3023,Z6614,Z3023,Z3023⟩⟩,⟨⟨(R u72 Z332 72),Z4364,(R Z7741 u98 98),(R u72 Z332 72)⟩,⟨(R u93 Z1495 93),(R Z5380 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2457 u16 16),Z5958,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3179 u64 64),(R Z6830 u28 28),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4542,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1737 u42 42),(R (R Z5486 u39 39) u103 103),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2588 49),Z6148,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3373,(R Z7067 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u93 Z1077 93),Z4730,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,Z5593,Z1948,Z1948⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6436 u83 83),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨Z3656,(R Z7327 u83 83),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4224 u39 39) u103 103),(R Z7598 u83 83),(R u1 Z102 1)⟩,⟨Z1357,Z5305,Z1357,Z1357⟩,⟨(R u45 Z2297 45),(R (R Z5753 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3046,Z6656,Z3046,Z3046⟩⟩,⟨⟨(R u1 Z414 1),Z4402,Z7778,(R u1 Z414 1)⟩,⟨(R u93 Z1527 93),(R Z5407 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2482,Z6004,Z2482,Z2482⟩,⟨(R Z3235 u64 64),Z6851,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z776,Z4582,Z776,Z776⟩,⟨Z1820,Z5516,Z1820,Z1820⟩,⟨(R u56 Z2647 56),Z6218,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3463,(R Z7130 u98 98),Z3463,Z3463⟩⟩,⟨⟨(R Z1143 u88 88),Z5209,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2067,(R (R Z5626 u39 39) u103 103),Z2067,Z2067⟩,⟨(R u49 Z2895 49),(R Z6518 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3758,Z7364,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4266 u84 84),(R (R Z7692 u28 28) u98 98),(R u1 Z195 1)⟩,⟨(R Z1408 u83 83),(R Z5327 u84 84),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u109 Z2324 109),(R (R Z5794 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3080,Z6694,Z3080,Z3080⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4440 u39 39) u103 103),(R Z7811 u64 64),(R u12 Z513 12)⟩,⟨(R u29 Z1568 29),Z5438,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),Z6046,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3300,(R Z6900 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z906,Z4618,Z906,Z906⟩,⟨Z1836,Z5540,Z1836,Z1836⟩,⟨(R u113 Z2719 113),Z6286,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3546,(R Z7177 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z1168,Z5229,Z1168,Z1168⟩,⟨(R u106 Z2178 106),Z5657,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2976,(R Z6548 u98 98),Z2976,Z2976⟩,⟨Z3800,(R Z7494 u83 83),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3842,(R Z7513 u28 28),(R u1 Z11 1)⟩,⟨(R (R Z1199 u83 83) u88 88),Z5235,(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5670,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u106 Z2984 106),(R Z6558 u98 98),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4281 u39 39) u84 84) u103 103),(R Z7703 u28 28),(R u65 Z233 65)⟩,⟨Z1440,(R Z5334 u84 84),Z1440,Z1440⟩,⟨(R u45 Z2331 45),Z5806,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3086,(R Z6718 u83 83),Z3086,Z3086⟩⟩,⟨⟨(R u12 Z519 12),Z4462,(R Z7826 u64 64),(R u12 Z519 12)⟩,⟨(R u93 Z1583 93),Z5445,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),(R Z6060 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3311 u120 120),(R Z6948 u28 28),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z929,(R (R Z4628 u39 39) u103 103),Z929,Z929⟩,⟨Z1850,Z5548,Z1850,Z1850⟩,⟨(R u56 Z2736 56),(R Z6350 u83 83),(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3566,Z7207,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R Z7538 u64 64),(R u65 Z32 65)⟩,⟨(R u93 Z1281 93),Z5256,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2235,Z5699,Z2235,Z2235⟩,⟨Z3006,Z6592,Z3006,Z3006⟩⟩,⟨⟨(R Z298 u78 78),Z4328,(R Z7725 u28 28),(R Z298 u78 78)⟩,⟨(R u93 Z1484 93),(R Z5363 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2394 45),(R (R Z5837 u39 39) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3102,Z6799,Z3102,Z3102⟩⟩,⟨⟨(R Z563 u76 76),Z4517,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5471,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z6114,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3333,(R Z7015 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z999,Z4688,Z999,Z999⟩,⟨(R u109 Z1906 109),Z5576,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2781 u120 120),(R (R Z6408 u28 28) u83 83),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3632,(R Z7282 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4200,(R (R Z7581 u28 28) u83 83),(R u65 Z67 65)⟩,⟨Z1345,Z5284,Z1345,Z1345⟩,⟨(R u106 Z2269 106),Z5724,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3031,(R Z6628 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u72 Z383 72),Z4373,(R Z7750 u98 98),(R u72 Z383 72)⟩,⟨Z1500,(R Z5387 u84 84),Z1500,Z1500⟩,⟨(R u80 Z2468 80),(R Z5978 u83 83),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3198,(R (R Z6838 u28 28) u64 64),Z3198,Z3198⟩⟩,⟨⟨Z724,Z4550,Z724,Z724⟩,⟨(R Z1791 u39 39),Z5498,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2602 113),(R Z6182 u83 83),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3433,Z7089,Z3433,Z3433⟩⟩,⟨⟨(R u24 Z1096 24),(R Z5195 u84 84),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1972 u98 98),Z5599,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2839 u103 103),(R (R Z6496 u28 28) u98 98),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3689,(R Z7345 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4244,(R Z7612 u83 83),(R u65 Z118 65)⟩,⟨Z1378,(R Z5313 u84 84),Z1378,Z1378⟩,⟨(R u109 Z2313 109),(R (R Z5767 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3051,Z6668,Z3051,Z3051⟩⟩,⟨⟨(R u65 Z447 65),Z4418,(R Z7793 u64 64),(R u65 Z447 65)⟩,⟨(R u93 Z1535 93),Z5419,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2496 49),Z6014,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3246,(R Z6862 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4588,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1825,Z5523,Z1825,Z1825⟩,⟨(R Z2675 u120 120),(R Z6252 u28 28),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3491,Z7145,Z3491,Z3491⟩⟩,⟨⟨Z1148,Z5216,Z1148,Z1148⟩,⟨Z2083,Z5638,Z2083,Z2083⟩,⟨Z2947,(R Z6528 u28 28),Z2947,Z2947⟩,⟨Z3763,Z7379,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3848,(R Z7520 u28 28),(R u65 Z20 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z5239 u39 39) u103 103),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2198,Z5675,Z2198,Z2198⟩,⟨(R u106 Z2988 106),(R (R Z6568 u64 64) u98 98),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u14 Z256 14),(R Z4293 u84 84),(R Z7707 u28 28),(R u14 Z256 14)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5339 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5814,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3090,Z6742,Z3090,Z3090⟩⟩,⟨⟨Z531,Z4470,(R Z7839 u64 64),Z531⟩,⟨(R u93 Z1593 93),Z5452,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,Z6070,Z2522,Z2522⟩,⟨(R Z3315 u120 120),Z6953,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4639 u39 39) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1854,Z5554,Z1854,Z1854⟩,⟨(R u56 Z2749 56),(R Z6362 u98 98),(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3589,(R Z7240 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,Z7542,(R u1 Z37 1)⟩,⟨(R u93 Z1293 93),Z5263,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2239,Z5706,Z2239,Z2239⟩,⟨Z3012,(R Z6600 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4339 u39 39) u103 103),(R (R Z7729 u28 28) u64 64),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1488 93),(R Z5370 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),Z5860,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6808 u83 83) u98 98),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4522 u39 39) u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5476,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2574 u98 98),(R Z6128 u28 28),(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3351,Z7029,Z3351,Z3351⟩⟩,⟨⟨(R u24 Z1008 24),Z4704,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1934,Z5584,Z1934,Z1934⟩,⟨Z2785,(R Z6418 u83 83),Z2785,Z2785⟩,⟨Z3641,Z7311,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4206,(R (R Z7586 u28 28) u83 83),(R u1 Z89 1)⟩,⟨Z1349,(R (R Z5290 u39 39) u103 103),Z1349,Z1349⟩,⟨Z2274,(R (R Z5730 u39 39) u103 103),Z2274,Z2274⟩,⟨Z3037,Z6638,Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4381,(R (R Z7758 u64 64) u98 98),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1504 29),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2474 80),(R Z5990 u98 98),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3207,(R Z6842 u98 98),Z3207,Z3207⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4556,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1812 u103 103),Z5506,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),(R Z6194 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3452,(R Z7099 u83 83),Z3452,Z3452⟩⟩,⟨⟨(R u24 Z1111 24),(R Z5199 u84 84),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1976 u98 98),(R (R Z5609 u39 39) u103 103),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6504 u28 28),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,⟨Z3719,(R Z7351 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4250,(R (R Z7626 u64 64) u83 83),(R Z139 u83 83)⟩,⟨(R Z1383 u28 28),(R Z5317 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2317 109),Z5780,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3060,Z6676,Z3060,Z3060⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4427,(R Z7802 u64 64),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 Z1555 29),Z5428,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),Z6022,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3261,(R Z6868 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4599,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1829,Z5529,Z1829,Z1829⟩,⟨(R (R Z2679 u84 84) u120 120),Z6262,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3500,(R Z7151 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u24 Z1154 24),Z5221,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5644,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z2967 u42 42),(R Z6536 u98 98),(R Z2967 u42 42),(R Z2967 u42 42)⟩,⟨Z3771,(R Z7391 u64 64),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3857,(R Z7524 u98 98),(R u65 Z24 65)⟩,⟨(R u24 Z1212 24),Z5245,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2212,(R (R Z5681 u39 39) u103 103),Z2212,Z2212⟩,⟨(R u106 Z2992 106),Z6576,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4306 u84 84),(R Z7714 u28 28),(R Z270 u8 8)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5347 u84 84),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2358 109),(R (R Z5825 u39 39) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3094,(R Z6754 u98 98),Z3094,Z3094⟩⟩,⟨⟨Z555,(R (R Z4483 u39 39) u103 103),(R Z7848 u64 64),Z555⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5458,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2527 49),Z6082,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3319,(R Z6993 u98 98),Z3319,Z3319⟩⟩,⟨⟨Z959,(R (R Z4644 u39 39) u103 103),Z959,Z959⟩,⟨Z1864,(R (R Z5560 u39 39) u103 103),Z1864,Z1864⟩,⟨Z2754,Z6378,Z2754,Z2754⟩,⟨Z3613,(R Z7248 u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,Z7546,(R u1 Z41 1)⟩,⟨Z1327,Z5274,Z1327,Z1327⟩,⟨Z2247,Z5711,Z2247,Z2247⟩,⟨Z3019,Z6608,Z3019,Z3019⟩⟩,⟨⟨(R u72 Z328 72),Z4350,(R Z7735 u98 98),(R u72 Z328 72)⟩,⟨(R u93 Z1492 93),(R Z5376 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,Z5872,Z2435,Z2435⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6815 u83 83),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4531,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R Z1734 u42 42),(R (R Z5482 u39 39) u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2579 49),Z6138,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3357,(R Z7055 u83 83),Z3357,Z3357⟩⟩,⟨⟨Z1065,Z4724,Z1065,Z1065⟩,⟨Z1943,Z5589,Z1943,Z1943⟩,⟨Z2802,(R Z6428 u83 83),Z2802,Z2802⟩,⟨Z3649,Z7318,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4219,(R (R Z7590 u83 83) u98 98),(R u1 Z99 1)⟩,⟨Z1354,Z5301,Z1354,Z1354⟩,⟨(R u106 Z2282 106),Z5742,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3043,(R Z6650 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4386,Z7770,(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5403 u84 84),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u80 Z2479 80),Z5998,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3232 u64 64),Z6848,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 Z757 80),Z4567,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1817 u103 103),Z5512,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2641 56),Z6208,(R u56 Z2641 56),(R u56 Z2641 56)⟩,⟨Z3458,(R Z7121 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z1139,(R Z5206 u84 84),Z1139,Z1139⟩,⟨(R u56 Z2044 56),Z5622,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z6512 u28 28),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,⟨Z3739,(R Z7356 u98 98),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4258 u84 84),(R (R Z7689 u28 28) u98 98),(R u72 Z174 72)⟩,⟨Z1393,(R Z5322 u84 84),Z1393,Z1393⟩,⟨(R u109 Z2321 109),(R (R Z5790 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6688 u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4437 u39 39) u103 103),(R Z7807 u64 64),(R u106 Z505 106)⟩,⟨(R u29 Z1565 29),Z5434,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),Z6030,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3294,Z6876,Z3294,Z3294⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4612,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,(R (R Z5534 u39 39) u103 103),Z1833,Z1833⟩,⟨(R u113 Z2708 113),Z6274,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3514,(R Z7162 u64 64),Z3514,Z3514⟩⟩,⟨⟨Z1161,Z5225,Z1161,Z1161⟩,⟨(R u106 Z2166 106),Z5652,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z2972 u42 42),(R Z6542 u98 98),(R Z2972 u42 42),(R Z2972 u42 42)⟩,⟨Z3793,(R (R Z7491 u83 83) u98 98),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,Z7531,(R u65 Z28 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z5250 u39 39) u103 103),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2223,(R (R Z5686 u39 39) u103 103),Z2223,Z2223⟩,⟨Z3002,Z6584,Z3002,Z3002⟩⟩,⟨⟨(R u72 Z285 72),Z4320,(R Z7719 u28 28),(R u72 Z285 72)⟩,⟨(R u29 Z1473 29),(R Z5353 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,(R (R Z5830 u39 39) u103 103),Z2382,Z2382⟩,⟨Z3098,(R Z6778 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R Z559 u76 76),Z4506,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u80 Z1644 80),Z5464,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2531 49),Z6090,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3326,Z7002,Z3326,Z3326⟩⟩,⟨⟨Z992,Z4683,Z992,Z992⟩,⟨(R Z1868 u98 98),(R (R Z5565 u39 39) u103 103),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2777,Z6386,Z2777,Z2777⟩,⟨Z3617,Z7259,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4195,Z7559,(R u65 Z62 65)⟩,⟨Z1335,Z5279,Z1335,Z1335⟩,⟨Z2259,Z5719,Z2259,Z2259⟩,⟨Z3024,Z6616,Z3024,Z3024⟩⟩,⟨⟨(R u72 Z334 72),Z4366,(R Z7742 u98 98),(R u72 Z334 72)⟩,⟨(R u93 Z1496 93),(R Z5381 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5960,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3181 u64 64),(R Z6831 u28 28),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4543,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1765,(R (R Z5487 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z6150,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3375,(R Z7082 u83 83),Z3375,Z3375⟩⟩,⟨⟨(R u93 Z1082 93),Z4731,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1953,Z5595,Z1953,Z1953⟩,⟨(R Z2835 u120 120),(R Z6442 u83 83),(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3672,(R Z7328 u83 83),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4230,(R Z7605 u83 83),(R u1 Z103 1)⟩,⟨Z1358,Z5306,Z1358,Z1358⟩,⟨(R u45 Z2298 45),(R (R Z5762 u39 39) u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3047,Z6658,Z3047,Z3047⟩⟩,⟨⟨(R u65 Z434 65),Z4404,(R Z7781 u64 64),(R u65 Z434 65)⟩,⟨(R u93 Z1528 93),(R Z5409 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),Z6006,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3237,(R Z6855 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4583,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1821,Z5519,Z1821,Z1821⟩,⟨Z2648,Z6220,Z2648,Z2648⟩,⟨Z3465,(R Z7131 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R Z1144 u88 88),Z5210,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u72 Z2069 72),(R (R Z5627 u39 39) u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u113 Z2921 113),(R Z6520 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3759,(R Z7369 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4274 u84 84),(R (R (R Z7696 u28 28) u64 64) u98 98),(R u1 Z200 1)⟩,⟨Z1409,(R Z5328 u84 84),Z1409,Z1409⟩,⟨(R u109 Z2325 109),(R (R Z5795 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3082,Z6696,Z3082,Z3082⟩⟩,⟨⟨(R u12 Z515 12),Z4446,(R Z7814 u64 64),(R u12 Z515 12)⟩,⟨(R u29 Z1569 29),Z5440,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),Z6048,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3302,Z6918,Z3302,Z3302⟩⟩,⟨⟨Z907,Z4619,Z907,Z907⟩,⟨Z1837,Z5541,Z1837,Z1837⟩,⟨(R u113 Z2720 113),Z6288,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3547,Z7181,Z3547,Z3547⟩⟩,⟨⟨(R (R Z1195 u83 83) u88 88),Z5230,(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R u106 (R Z2183 u98 98) 106),Z5658,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨(R u106 Z2978 106),(R Z6550 u98 98),(R u106 Z2978 106),(R u106 Z2978 106)⟩,⟨Z3823,(R Z7495 u83 83),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36069 ok36069)
