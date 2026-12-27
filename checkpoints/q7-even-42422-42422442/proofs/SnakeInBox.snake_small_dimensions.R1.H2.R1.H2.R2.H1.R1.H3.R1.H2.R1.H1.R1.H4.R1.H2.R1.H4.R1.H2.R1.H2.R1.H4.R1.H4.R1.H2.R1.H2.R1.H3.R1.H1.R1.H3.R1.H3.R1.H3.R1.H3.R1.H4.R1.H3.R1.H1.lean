import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s34006 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 57349) (lf 57349)) (node (lf 59926403915789) (lf 963880284506996808) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964805) (lf 8855355989767643299894) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 8707655913298387664908) (lf 1876069) (lf 1876069))) (node (node (lf 598025) (lf 3408225) (lf 598025) (lf 598025)) (node (lf 106114751783085) (lf 963865983540641822) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132676) (lf 1135024762163740750) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 7969786154746709934100) (lf 1941613) (lf 1941613))) (node (node (lf 12147925125) (lf 107215269134366) (lf 12147925125) (lf 12147925125)) (node (lf 135801968418983) (lf 7895990184446622285868) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151174) (lf 1130538756467507222) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175194321) (lf 1044949473900167206) (lf 16175194321) (lf 16175194321))) (node (node (lf 15369412773) (lf 1080959579020197934) (lf 15369412773) (lf 15369412773)) (node (lf 516127) (lf 7896071250339426730030) (lf 516127) (lf 516127)) (node (lf 1126021967398977738) (lf 1130534362850115672) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 206716105818200) (lf 1071971073677705284) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 1008918479804039244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 110514274869385) (lf 7527172407557188288576) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 9076861010750892507148) (lf 15906676933) (lf 15906676933))) (node (node (lf 5167489029) (lf 3342697) (lf 5167489029) (lf 5167489029)) (node (lf 16308936883) (lf 918834384642424862) (lf 16308936883) (lf 16308936883)) (node (lf 123159329734856) (lf 891787497707888648) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507057823949) (lf 936845489583030294) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118209782145159) (lf 123156241842206) (lf 118209782145159) (lf 118209782145159)) (node (lf 105565532897460) (lf 8855256905078282829868) (lf 105565532897460) (lf 105565532897460)) (node (lf 122609976533143) (lf 1130534359494672422) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662515) (lf 7969876242132420296752) (lf 16443662515) (lf 16443662515))) (node (node (lf 15503646887) (lf 1008905283517022260) (lf 15503646887) (lf 15503646887)) (node (lf 12953526449) (lf 1008901980485697582) (lf 12953526449) (lf 12953526449)) (node (lf 1810637) (lf 6493920521460625080328) (lf 1810637) (lf 1810637)) (node (lf 210014640652382) (lf 1098997070293794904) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 1135023665269669972) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443769540) (lf 7896161332227578953792) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6912794663) (lf 936845489046159374) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154370575) (lf 3408249) (lf 3154370575) (lf 3154370575)) (node (lf 134702322573477) (lf 954873077803057182) (lf 134702322573477) (lf 134702322573477)) (node (lf 46734814781461) (lf 1130522263121756172) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584211047) (lf 936839992964333604) (lf 7584211047) (lf 7584211047))) (node (node (lf 221195) (lf 864785690951942188) (lf 221195) (lf 221195)) (node (lf 2056383) (lf 8265060173910305767468) (lf 2056383) (lf 2056383)) (node (lf 6510288981) (lf 138001998348358) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576181) (lf 9003074054247129382960) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15637815461) (lf 963870381587218467) (lf 15637815461) (lf 15637815461)) (node (lf 46734412128261) (lf 7822284277342989189172) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348696) (lf 7305793433487435923464) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3187075))) (node (node (node (lf 4765048839) (lf 3457359) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959783715651726) (lf 864785690750451742) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551661581) (lf 963882476215320652) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404873) (lf 972891878251495438) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 149536802701320) (lf 3441023) (lf 149536802701320) (lf 149536802701320)) (node (lf 1499191) (lf 963886874261880862) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 1130534357884059662) (lf 134704738771093) (lf 134704738771093)) (node (lf 131957436235950) (lf 1071971071530221604) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 417827) (lf 810743601377476654) (lf 417827) (lf 417827)) (node (lf 12685058221) (lf 7896017207143898185774) (lf 12685058221) (lf 12685058221)) (node (lf 761939) (lf 1130538759554515012) (lf 761939) (lf 761939)) (node (lf 974903) (lf 1044953873154637912) (lf 974903) (lf 974903))) (node (node (lf 11745468587) (lf 107215269249088) (lf 11745468587) (lf 11745468587)) (node (lf 8412634141899923931268) (lf 9298167918430513791028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 936826797213990924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211543)))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 1080973869248479299) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933166964745) (lf 1008906378532208694) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258149) (lf 972878683977744396) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 132504104607919) (lf 819754091852234782) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854107422429315212) (lf 8855446078252865290324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722662957) (lf 936856484565254164) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 954862087049461892) (lf 112161125400606) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505322647) (lf 7084360466799689891884) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748167) (lf 138002669273124) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057856721) (lf 8781623047872106397734) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 125906229436549) (lf 1135002771931029550) (lf 125906229436549) (lf 125906229436549)) (node (lf 105565935550638) (lf 7527172397661583638574) (lf 105565935550638) (lf 105565935550638)) (node (lf 8389402717) (lf 1130534364192292972) (lf 8389402717) (lf 8389402717)) (node (lf 2056435) (lf 9076861041537218084932) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 1409359877) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 116553870327875) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906183) (lf 8265042170506912530496) (lf 128107668906183) (lf 128107668906183)) (node (lf 15369543845) (lf 8781316789903305113614) (lf 15369543845) (lf 15369543845))) (node (node (lf 13758472331) (lf 3211631) (lf 13758472331) (lf 13758472331)) (node (lf 8929043885775664726162) (lf 1008906378532012062) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1080987069898653896) (lf 1130522262853320712) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104127590605) (lf 114361558548502) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963870385950048390) (lf 131948912074782) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499739) (lf 864785691690139692) (lf 499739) (lf 499739)) (node (lf 9076798002144061571222) (lf 138001058758704) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056519836713138) (lf 8707755012281399296048) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8486322024707295297670) (lf 1135006073083625524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 9298113871936450363438) (lf 565315) (lf 565315)) (node (lf 6510338127) (lf 828744803935240200) (lf 6510338127) (lf 6510338127)) (node (lf 1720439936224313406) (lf 1099005866386817128) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 13221666949) (lf 13221666949)) (node (lf 131403519221931) (lf 1135024766928781398) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560262142083443769480) (lf 9298122889031309770816) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 9002803819577788989454) (lf 15638257831) (lf 15638257831))) (node (node (lf 95667109314694) (lf 3187075) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973625493) (lf 1135017065582231582) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 1130537656284774412) (lf 64327135043605) (lf 64327135043605)) (node (lf 7449960527) (lf 936845490522554404) (lf 7449960527) (lf 7449960527))) (node (node (lf 1548429) (lf 94568939372588) (lf 1548429) (lf 1548429)) (node (lf 1126004373065187498) (lf 1008900880974069804) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510288969) (lf 138004548485228) (lf 6510288969) (lf 6510288969)) (node (lf 139104664330421) (lf 114362364133444) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12416589961) (lf 1080963977066709046) (lf 12416589961) (lf 12416589961)) (node (lf 97926681115941660810297348) (lf 8265042163909842763828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 193520556818520) (lf 936857583271591944) (lf 193520556818520) (lf 193520556818520)) (lf 3326211))) (node (node (node (lf 13355786375) (lf 3490133) (lf 13355786375) (lf 13355786375)) (node (lf 35737416622125) (lf 954857684640038942) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082885) (lf 8855392030659290234956) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241481) (lf 9002983963562884136974) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013707411) (lf 94568939094046) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 1008923970718318622) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002018649834406084) (lf 1130500273425743892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946225) (lf 9076770951952484466724) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1466531) (lf 900815593925050414) (lf 1466531) (lf 1466531)) (node (lf 16980091053) (lf 7084369475098456277038) (lf 16980091053) (lf 16980091053)) (node (lf 778267) (lf 1130531063107223622) (lf 778267) (lf 778267)) (node (lf 135805189939383) (lf 1108004267937939544) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15772016811) (lf 1080969474624847936) (lf 15772016811) (lf 15772016811)) (node (lf 47834058006599) (lf 7822284278442500816950) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 828744804203675660) (lf 1876163) (lf 1876163)) (lf 3522841)))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 1138823) (lf 1138823)) (node (lf 130303739125925) (lf 1135017070347386952) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 8855392018564662329398) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 936857583540027404) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3228003) (lf 13624254603) (lf 13624254603)) (node (lf 16174817457) (lf 98961281417246) (lf 16174817457) (lf 16174817457)) (node (lf 12322920488879339946054) (lf 9298239994716249522262) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68726792429613) (lf 972891878654148628) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2080563207) (lf 5235040286) (lf 2080563207) (lf 2080563207)) (node (lf 9076653869361651925142) (lf 7822230229749414133804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881943) (lf 1130538757407031332) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175145169) (lf 114361558761520) (lf 16175145169) (lf 16175145169))) (node (node (lf 10847144912193109418018) (lf 864790088998453300) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 175926223028284) (lf 9298059828740921819182) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101305045) (lf 1130538762373087342) (lf 15101305045) (lf 15101305045)) (node (lf 1711436585663037500) (lf 1071971073811923014) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060971) (lf 123158389325902) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107132035269) (lf 7896125303430559924288) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986815079) (lf 828744804337893390) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552835717) (lf 3408241) (lf 112711552835717) (lf 112711552835717)) (node (lf 11363464594523139899412) (lf 918839882200645662) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16309199059) (lf 1130538755527983112) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007368016167116) (lf 1107986673470193686) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5972877321) (lf 138551552344094) (lf 5972877321) (lf 5972877321)) (node (lf 417835) (lf 9298023798844391161900) (lf 417835) (lf 417835)) (node (lf 1777753) (lf 1130522265537675312) (lf 1777753) (lf 1777753)) (node (lf 8389566565) (lf 1062963873080770608) (lf 8389566565) (lf 8389566565))) (node (node (lf 15637733541) (lf 918834384642424867) (lf 15637733541) (lf 15637733541)) (node (lf 1614019) (lf 8855446057362144362542) (lf 1614019) (lf 1614019)) (node (lf 778327) (lf 936839991085285384) (lf 778327) (lf 778327)) (node (lf 16175079617) (lf 1108019662711341172) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 1543577607) (lf 1543577607)) (node (lf 131403384971407) (lf 1135030262339436640) (lf 131403384971407) (lf 131403384971407)) (node (lf 7181279307) (lf 954873077803106376) (lf 7181279307) (lf 7181279307)) (node (lf 16577781959) (lf 972878684111962126) (lf 16577781959) (lf 16577781959))) (node (node (lf 11678113926) (lf 3416479) (lf 11678113926) (lf 11678113926)) (node (lf 134702859460773) (lf 1008918473160097822) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974708232082422267924) (lf 1130500273023090702) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7449731119) (lf 9076590807967389319204) (lf 7449731119) (lf 7449731119))) (node (node (lf 10551960982613777399830) (lf 963864889196724268) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389140541) (lf 8855401020266358947884) (lf 8389140541) (lf 8389140541)) (node (lf 119311441764553) (lf 1130512371275055172) (lf 119311441764553) (lf 119311441764553)) (node (lf 1135041812513849524) (lf 1062958376059502662) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 828759099600830600) (lf 1135007169977540662) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112713432342661) (lf 954862082686828596) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843423) (lf 1044949471886901256) (lf 1843423) (lf 1843423)) (lf 3482023))) (node (node (node (lf 11208417415) (lf 3490135) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446959) (lf 1135001672419213342) (lf 62126769446959) (lf 62126769446959)) (node (lf 112713566560397) (lf 9298122895628379537484) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960523) (lf 9076870019049658892302) (lf 7449960523) (lf 7449960523))) (node (node (lf 945853788350218387) (lf 98966985670686) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101717107957911) (lf 1135030259721961502) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 1130538756333289492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1657386792662171696) (lf 7969786164642314584102) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10773348927599370608674) (lf 95668451000366) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362592303) (lf 7896026214343152943150) (lf 4362592303) (lf 4362592303)) (node (lf 1810635) (lf 1130538759688732742) (lf 1810635) (lf 1810635)) (node (lf 1112522164304265398) (lf 1108015263054217324) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 59926672416811) (lf 918844288233209928) (lf 59926672416811) (lf 59926672416811)) (node (lf 118210990497927) (lf 9298023804341949300790) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 7969732107153134878732) (lf 1892547) (lf 1892547)) (lf 3473695)))) (node (node (node (node (lf 1204363) (lf 3195187) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 963882481382768716) (lf 130304007577741) (lf 130304007577741)) (node (lf 12101532535098123517960) (lf 9298122883533751631926) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16443580645) (lf 1062963870664851468) (lf 16443580645) (lf 16443580645))) (node (node (lf 909820592747806859) (lf 3178857) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 3557187603) (lf 1080962874132037662) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556937) (lf 1130494775062216712) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057873069) (lf 6493992586751244533782) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 47832446984211) (lf 116561319460894) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719541) (lf 7527091331768779194412) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164807) (lf 1130512369261789222) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913395) (lf 1071957878195994672) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282355879) (lf 98966985883700) (lf 12282355879) (lf 12282355879)) (node (lf 12953575601) (lf 8855355985369596788782) (lf 12953575601) (lf 12953575601)) (node (lf 14832804045) (lf 828740405888663560) (lf 14832804045) (lf 14832804045)) (node (lf 16980549869) (lf 9076861042636729712710) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 9463472261) (lf 9463472261)) (node (lf 34637904994319) (lf 138546787237955) (lf 34637904994319) (lf 34637904994319)) (node (lf 128107668971721) (lf 963875879145553984) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927751) (lf 936838891976294414) (lf 7449927751) (lf 7449927751))) (node (node (lf 2080497675) (lf 3391859) (lf 2080497675) (lf 2080497675)) (node (lf 11363716799950764670996) (lf 1080969471201902622) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16309182611) (lf 138001058463756) (lf 16309182611) (lf 16309182611)) (node (lf 9298226494919463764140) (lf 1107999867609726998) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 153937533648916) (lf 878300894926897196) (lf 153937533648916) (lf 153937533648916)) (node (lf 1548459) (lf 8855337969871575646252) (lf 1548459) (lf 1548459)) (node (lf 6510288983) (lf 1098975073886666779) (lf 6510288983) (lf 6510288983)) (node (lf 7852433461) (lf 8707836077074692112432) (lf 7852433461) (lf 7852433461))) (node (node (lf 15637880999) (lf 100066497511478) (lf 15637880999) (lf 15637880999)) (node (lf 1613893) (lf 8264961099116549947444) (lf 1613893) (lf 1613893)) (node (lf 778271) (lf 114361558433800) (lf 778271) (lf 778271)) (node (lf 138554573062336) (lf 9076861061328427384936) (lf 138554573062336) (lf 138554573062336)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 2617368583) (lf 2617368583)) (node (lf 131404458745999) (lf 1135039060579942512) (lf 131404458745999) (lf 131404458745999)) (node (lf 15772246155) (lf 1135017065582280776) (lf 15772246155) (lf 15772246155)) (node (lf 1908841) (lf 936856484162600974) (lf 1908841) (lf 1908841))) (node (node (lf 3288440841) (lf 3539325) (lf 3288440841) (lf 3288440841)) (node (lf 9002857885867424759956) (lf 117653516173342) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319253) (lf 138002669092878) (lf 134704470319253) (lf 134704470319253)) (node (lf 131957436268774) (lf 936857585150640164) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1835200) (lf 1080971124496269356) (lf 1835200) (lf 1835200)) (node (lf 12953559221) (lf 6715425586424339398702) (lf 12953559221) (lf 12953559221)) (node (lf 123159866687700) (lf 1130531062973005892) (lf 123159866687700) (lf 123159866687700)) (node (lf 2023543) (lf 129756332228716) (lf 2023543) (lf 2023543))) (node (node (lf 1044936280432230536) (lf 918841539252813888) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 125908377247941) (lf 8265096207105371308084) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101272273) (lf 1107999866670202888) (lf 15101272273) (lf 15101272273)) (lf 3375377))) (node (node (node (lf 1122313) (lf 3440987) (lf 1122313) (lf 1122313)) (node (lf 7583703085) (lf 900815587817930782) (lf 7583703085) (lf 7583703085)) (node (lf 130306155323533) (lf 1080980466318344270) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 6493992585651732906004) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182981059645083369476) (lf 107214597963806) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107859607) (lf 7379481350381815316524) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1130522263792844822) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194349) (lf 1062950678270148646) (lf 16175194349) (lf 16175194349))) (node (node (lf 12148121765) (lf 963865983540641827) (lf 12148121765) (lf 12148121765)) (node (lf 4228309023) (lf 7379562416274619760686) (lf 4228309023) (lf 4228309023)) (node (lf 2056415) (lf 138004682899566) (lf 2056415) (lf 2056415)) (node (lf 7986913369) (lf 8560181070686570725444) (lf 7986913369) (lf 7986913369))) (node (node (lf 59926672416805) (lf 954873077803057219) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035937878814244998) (lf 9298059833138968330294) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925283) (lf 828759097855049740) (lf 1925283) (lf 1925283)) (lf 3195173))))) (node (node (node (node (node (lf 90119) (lf 3162407) (lf 90119) (lf 90119)) (node (lf 90671650296583557193433100) (lf 1008916278633300040) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259987013) (lf 9298077847537477845046) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 9002803818478277361676) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490004103) (lf 3440993) (lf 13490004103) (lf 13490004103)) (node (lf 132503030849709) (lf 1008901980485435422) (lf 132503030849709) (lf 132503030849709)) (node (lf 8117504253868195217548) (lf 1080987063388209230) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722712109) (lf 9002803822876323872788) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 14295408773) (lf 109962102112286) (lf 14295408773) (lf 14295408773)) (node (lf 135801968418967) (lf 8264925065921484406828) (lf 135801968418967) (lf 135801968418967)) (node (lf 103366625961301253300994070) (lf 1130500274499485732) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175194289) (lf 1062963872409681958) (lf 16175194289) (lf 16175194289))) (node (node (lf 15369281669) (lf 1080959575597277230) (lf 15369281669) (lf 15369281669)) (node (lf 12953575607) (lf 8265006131814288850990) (lf 12953575607) (lf 12953575607)) (node (lf 1810525) (lf 1130538760896692312) (lf 1810525) (lf 1810525)) (node (lf 206716105719896) (lf 1098992671441977412) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 7158066364012550996100) (lf 3506485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 1080976068271767619) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311039013063) (lf 900825483825446976) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676901) (lf 6493920524759159963662) (lf 15906676901) (lf 15906676901))) (node (node (lf 5167751181) (lf 3195245) (lf 5167751181) (lf 5167751181)) (node (lf 12282388627) (lf 100060793061406) (lf 12282388627) (lf 12282388627)) (node (lf 131955422757064) (lf 1130512367248523272) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057823917) (lf 7969786155846221561878) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 100065692762246) (lf 123151745310750) (lf 100065692762246) (lf 100065692762246)) (node (lf 516157) (lf 9297978762848117375020) (lf 516157) (lf 516157)) (node (lf 135804116066455) (lf 1130537658029604902) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 8560172052492199690288) (lf 16577880275) (lf 16577880275))) (node (node (lf 15503515783) (lf 1008905279020490804) (lf 15503515783) (lf 15503515783)) (node (lf 12953526449) (lf 1080959575597367342) (lf 12953526449) (lf 12953526449)) (node (lf 2072797) (lf 828743704423596040) (lf 2072797) (lf 2072797)) (node (lf 210014640652350) (lf 1108004269548552280) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 91276186993368266130636814) (lf 1135023667417153620) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7969930299079227113608) (lf 8265096213702441074752) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 7969786151448175050766) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301854223) (lf 3424633) (lf 5301854223) (lf 5301854223)) (node (lf 134702322573461) (lf 963880277192015902) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610181) (lf 1130531059214909452) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584211023) (lf 828759099465662500) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220749) (lf 900814494413422636) (lf 1220749) (lf 1220749)) (node (lf 1466539) (lf 8855355984270085161004) (lf 1466539) (lf 1466539)) (node (lf 6510288981) (lf 16846028984) (lf 6510288981) (lf 6510288981)) (node (lf 134706483601589) (lf 9076861030542101807152) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12416491657) (lf 963877534855512118) (lf 12416491657) (lf 12416491657)) (node (lf 97926681115943860034904130) (lf 7896071253637961613364) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585320401457348696) (lf 936856483759947784) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195139))) (node (node (node (lf 9597689991) (lf 3539279) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715618958) (lf 900814488306286622) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249124496039062568972) (lf 1008918473160114252) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175145191) (lf 1071971070053826574) (lf 16175145191) (lf 16175145191))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 65424633258007) (lf 1008922871206674462) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206597) (lf 1130537656418992142) (lf 134705007206597) (lf 134705007206597)) (node (lf 131407344877742) (lf 1098992669294493732) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1351843) (lf 878300895061114926) (lf 1351843) (lf 1351843)) (node (lf 1548469) (lf 8264952088618760306734) (lf 1548469) (lf 1548469)) (node (lf 761931) (lf 138002669551686) (lf 761931) (lf 761931)) (node (lf 7986667575) (lf 1062968271664152664) (lf 7986667575) (lf 7986667575))) (node (node (lf 11611234443) (lf 954868679756505152) (lf 11611234443) (lf 11611234443)) (node (lf 8412670170696942895236) (lf 9298239976024551850036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 7969633027961332547596) (lf 1892581) (lf 1892581)) (lf 3408153)))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 1204357) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 1080973874818842696) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259986953) (lf 1080963973643878454) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 1062950676525318156) (lf 7852630117) (lf 7852630117))) (node (node (lf 80396297311661228071944203) (lf 3539297) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12953460909) (lf 864790088797028382) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898083468) (lf 9298167936022699835476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930637) (lf 9002893894868871446548) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1237015) (lf 112155286855710) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 7379508371979579588652) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 1130533259848810532) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175177937) (lf 9076861025044543668262) (lf 16175177937) (lf 16175177937))) (node (node (lf 8412526040113556504708) (lf 1135014320159031342) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 900815588220796974) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 1130537662727225452) (lf 6241820749) (lf 6241820749)) (node (lf 2056427) (lf 972891882009591878) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488437388) (lf 117653516173347) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119310502125705) (lf 8855337980866691924032) (lf 119310502125705) (lf 119310502125705)) (node (lf 9003074085041038983332) (lf 9002677718788222386190) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552835723) (lf 3285391) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 1080963973643681822) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1130531058946473992) (lf 1728595) (lf 1728595)) (node (lf 139104127590573) (lf 972878684648833046) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117659959222406) (lf 131954482479134) (lf 117659959222406) (lf 117659959222406)) (node (lf 516147) (lf 7822284272944942678060) (lf 516147) (lf 516147)) (node (lf 9076770979996205891734) (lf 1130511270421233712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 8781541988576371720240) (lf 2007157) (lf 2007157))) (node (node (lf 11879637157) (lf 1135006070465912884) (lf 11879637157) (lf 11879637157)) (node (lf 581699) (lf 8265105211006091182126) (lf 581699) (lf 581699)) (node (lf 794719) (lf 936831194992132104) (lf 794719) (lf 794719)) (node (lf 16980517089) (lf 1108013065641574504) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221903) (lf 1080987066810892384) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443753096) (lf 9298167925027583557696) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577847527) (lf 9076590795872761413646) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597698182) (lf 3219847) (lf 9597698182) (lf 9597698182)) (node (lf 134702591025317) (lf 112155421147166) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632900) (lf 1130538755796418572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7449960495) (lf 7969786163542802956324) (lf 7449960495) (lf 7449960495))) (node (node (lf 1810573) (lf 107213927071788) (lf 1810573) (lf 1810573)) (node (lf 1548349) (lf 1080958476085739564) (lf 1548349) (lf 1548349)) (node (lf 794713) (lf 138004682702958) (lf 794713) (lf 794713)) (node (lf 134705544077493) (lf 1062957276547874884) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15637881009) (lf 1080963973643788342) (lf 15637881009) (lf 15637881009)) (node (lf 97926681115943859833552900) (lf 8855337974269622157364) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 193520556802136) (lf 7969885227341442498568) (lf 193520556802136) (lf 193520556802136)) (lf 3350935))) (node (node (node (lf 10134610055) (lf 3359063) (lf 10134610055) (lf 10134610055)) (node (lf 3288719405) (lf 963864884028997662) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323595) (lf 9298113888429124780108) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145161) (lf 9003056021156922195982) (lf 16175145161) (lf 16175145161))) (node (node (lf 12013723795) (lf 107213926793246) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 1080981565829988382) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8117540287063797563540) (lf 138001058529300) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856913457) (lf 9076861023945032040484) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1351717) (lf 900827139535339566) (lf 1351717) (lf 1351717)) (node (lf 2072765) (lf 7527091332868290822190) (lf 2072765) (lf 2072765)) (node (lf 12765570287955020955674) (lf 1130533262130511942) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 135805928259798) (lf 1062977067757174888) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 8633859947400709554314) (lf 1080969471201927232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217785703672605851654) (lf 7896071254737473241142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 936831195260567564) (lf 1876131) (lf 1876131)) (lf 3359007)))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 130303739125901) (lf 112155421147203) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745161) (lf 9298113876334496874550) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564517) (lf 8781541968785162420236) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3260771) (lf 11476787339) (lf 11476787339)) (node (lf 1080969475564880044) (lf 954862082686615582) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12322848423038629232654) (lf 9298240000213807661152) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68726792233005) (lf 1044949472692207636) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3691241495) (lf 13086867486) (lf 3691241495) (lf 3691241495)) (node (lf 9076626847213796245654) (lf 7896017206044386557996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 1130500274633703462) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175145137) (lf 972878686393663536) (lf 16175145137) (lf 16175145137))) (node (node (lf 10847144907794593103878) (lf 918833290969448500) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1441187619047702576) (lf 918829986730311726) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305037) (lf 828739306377019400) (lf 15101305037) (lf 15101305037)) (node (lf 1711436585662906428) (lf 1098992671576195142) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 2483200005) (lf 2483200005)) (node (lf 34637904994343) (lf 131948912164931) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912455598217) (lf 8855355995265201438784) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274567) (lf 936831195394785294) (lf 7047274567) (lf 7047274567))) (node (node (lf 13758734477) (lf 3457393) (lf 13758734477) (lf 13758734477)) (node (lf 11363716799950764785700) (lf 105558351282206) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14295916691) (lf 1130493675819008012) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368016167084) (lf 936856484699471894) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5972860937) (lf 783720904101576748) (lf 5972860937) (lf 5972860937)) (node (lf 11584834534455200006170) (lf 900814488709169196) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 53332287348821) (lf 1130531061630828592) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566549) (lf 1071971072335527984) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416589991) (lf 918834390481076278) (lf 12416589991) (lf 12416589991)) (node (lf 1630403) (lf 9298167915131978907694) (lf 1630403) (lf 1630403)) (node (lf 6376054815) (lf 828759097586614280) (lf 6376054815) (lf 6376054815)) (node (lf 16913400032) (lf 9003056061838852423768) (lf 16913400032) (lf 16913400032)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 2617319431) (lf 2617319431)) (node (lf 105015105872015) (lf 1135030259721961539) (lf 105015105872015) (lf 105015105872015)) (node (lf 99740291179273090748661770) (lf 963880277192065096) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781927) (lf 1044936278150021134) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739465) (lf 3441021) (lf 1006739465) (lf 1006739465)) (node (lf 134702322458773) (lf 1080976068271767582) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400518164) (lf 138001058480142) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 110620845065368920025317422) (lf 114361558663204) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10551960982613777399822) (lf 1008900885470511148) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 9298122878036193493036) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509769) (lf 138002669535300) (lf 123709622509769) (lf 123709622509769)) (node (lf 1103514964915290292) (lf 1107994372333289542) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1044936280432230564) (lf 1135014320695902262) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125908377215173) (lf 1008905279020580916) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101305049) (lf 1062963870396416008) (lf 15101305049) (lf 15101305049)) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3539287) (lf 13355901063) (lf 13355901063)) (node (lf 7583703087) (lf 810743593928343582) (lf 7583703087) (lf 7583703087)) (node (lf 130305886871693) (lf 8855446073854818779212) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 6493929535256949604372) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 98960543219742) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 1135039055815114782) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834291348) (lf 1130500273559961622) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1657386792662138928) (lf 9002803832771928522790) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10773348923200854310916) (lf 95662746656814) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592287) (lf 8264961095818015064110) (lf 4362592287) (lf 4362592287)) (node (lf 2056413) (lf 138003206504536) (lf 2056413) (lf 2056413)) (node (lf 135805122822326) (lf 1108019661100728436) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 24741897609229) (lf 109962102161480) (lf 24741897609229) (lf 24741897609229)) (node (lf 127007083520135) (lf 900819986267308086) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892515) (lf 9002749775282748817420) (lf 1892515) (lf 1892515)) (lf 3490079)))) (node (node (node (node (lf 1335435) (lf 3277107) (lf 1335435) (lf 1335435)) (node (lf 130304812884133) (lf 963882476215304259) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614661) (lf 8855446061760190873654) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 1071971069919608844) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 3211625) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 1135006070465789982) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178579145) (lf 1130500272620437512) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127639757) (lf 936838892513165334) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 47832447049751) (lf 117653515821086) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 819749695416352812) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 138002669289510) (lf 118211661586583) (lf 118211661586583)) (node (lf 13651122103080490516530) (lf 1098979475960266800) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 11745419399) (lf 954862087988478004) (lf 11745419399) (lf 11745419399)) (node (lf 1581247) (lf 9298077843139431333934) (lf 1581247) (lf 1581247)) (node (lf 16980353237) (lf 936826796945555464) (lf 16980353237) (lf 16980353237)) (node (lf 16980484317) (lf 1044953874765250648) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060943) (lf 138551552344142) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311039013001) (lf 1008911876090347584) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927719) (lf 936839991487938574) (lf 7449927719) (lf 7449927719))) (node (node (lf 5301723147) (lf 3277173) (lf 5301723147) (lf 5301723147)) (node (lf 101716973740197) (lf 1135012667535654942) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 1130512367516958732) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007367613317292) (lf 9076770944255903072278) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 153937533648904) (lf 819749701120606252) (lf 153937533648904) (lf 153937533648904)) (node (lf 2056381) (lf 9298059827641410191404) (lf 2056381) (lf 2056381)) (node (lf 6510288983) (lf 1130537658700693552) (lf 6510288983) (lf 6510288983)) (node (lf 68727329169461) (lf 8781623053369664536624) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15637733513) (lf 100060793167926) (lf 15637733513) (lf 15637733513)) (node (lf 46734412161093) (lf 8855256909476329340980) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321431) (lf 972878683709308936) (lf 15101321431) (lf 15101321431)) (node (lf 16107962560) (lf 9076870070726705397868) (lf 16107962560) (lf 16107962560)))) (node (node (node (lf 4764852231) (lf 3490125) (lf 4764852231) (lf 4764852231)) (node (lf 7010555477762724118670) (lf 783720896249823262) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1053954476615417994) (lf 8265096218100487585864) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584161893) (lf 9002893891570336563214) (lf 7584161893) (lf 7584161893))) (node (node (lf 149534520999944) (lf 3359103) (lf 149534520999944) (lf 149534520999944)) (node (lf 9002839869819446395028) (lf 123151745400862) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510599237781) (lf 1130522263255973902) (lf 121510599237781) (lf 121510599237781)) (node (lf 1080995317913796782) (lf 972891879727890468) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 303139) (lf 1135001675037114412) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 7084360467899201519662) (lf 12953559213) (lf 12953559213)) (node (lf 123159866687688) (lf 1130533261996294212) (lf 123159866687688) (lf 123159866687688)) (node (lf 974963) (lf 130855843856494) (lf 974963) (lf 974963))) (node (node (lf 1044936280432214152) (lf 105558351282211) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 117111747289221) (lf 9298113875234985246772) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101272273) (lf 8560262102494514708488) (lf 15101272273) (lf 15101272273)) (lf 3457297))) (node (node (node (lf 73735) (lf 3539291) (lf 73735) (lf 73735)) (node (lf 7583834161) (lf 918829986595848222) (lf 7583834161) (lf 7583834161)) (node (lf 130306960629957) (lf 1135023662652096590) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 936838892378947604) (lf 16040943787) (lf 16040943787))) (node (node (lf 12147925139) (lf 105557411520542) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669479) (lf 7527055302971760164908) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 1130531059885998102) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107217) (lf 936856485773213734) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11611185285) (lf 963865988708352046) (lf 11611185285) (lf 11611185285)) (node (lf 516151) (lf 7527136368864564609070) (lf 516151) (lf 516151)) (node (lf 1728715) (lf 138005085552756) (lf 1728715) (lf 1728715)) (node (lf 7986815065) (lf 972891881875374148) (lf 7986815065) (lf 7986815065))) (node (node (lf 59926672416781) (lf 954873085252239432) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466154191170060422) (lf 918834384776822838) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 7305703363693911605260) (lf 1990851) (lf 1990851)) (lf 3227941))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 1008916274136809539) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 40136939708425) (lf 954863182198456374) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 9076590794773249785868) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490004101) (lf 3473761) (lf 13490004101) (lf 13490004101)) (node (lf 12953460911) (lf 1080959575597105182) (lf 12953460911) (lf 12953460911)) (node (lf 8707800064226900869260) (lf 1135030259721961550) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792478765) (lf 114361558532116) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14295670933) (lf 109955995164702) (lf 14295670933) (lf 14295670933)) (node (lf 105015642742935) (lf 8855220876281263800364) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 138001058660388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507191877809) (lf 1071971071664439334) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99517413499013) (lf 1080971124630487086) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 8855301942174068244526) (lf 12953575599) (lf 12953575599)) (node (lf 6510321749) (lf 1130533264412213352) (lf 6510321749) (lf 6510321749)) (node (lf 206715971502168) (lf 1107999870696734788) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 1089541) (lf 3359031) (lf 1089541) (lf 1089541)) (node (lf 8707655931444491223180) (lf 1080976073842098252) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035271) (lf 7822320312737077985344) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 828743704826249230) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797121270128132100) (lf 3244397) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16308953267) (lf 954863182198259742) (lf 16308953267) (lf 16308953267)) (node (lf 131956429430988) (lf 138002669043720) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104396091565) (lf 9002803823975835500566) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117657878806662) (lf 123158389325854) (lf 117657878806662) (lf 117657878806662)) (node (lf 499763) (lf 7379562415175108132908) (lf 499763) (lf 499763)) (node (lf 9076798002144061571270) (lf 1130538757541249062) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880243) (lf 936857585955946544) (lf 16577880243) (lf 16577880243))) (node (node (lf 100617059360903) (lf 1008913530995081268) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581241) (lf 1135002771931119662) (lf 1581241) (lf 1581241)) (node (lf 1826911) (lf 936830095480487944) (lf 1826911) (lf 1826911)) (node (lf 210014640521278) (lf 1062977069367787624) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122169870) (lf 1008923977362178134) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560226109437932765320) (lf 9298113881832055013440) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 8560081961807954444302) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301985295) (lf 3449251) (lf 5301985295) (lf 5301985295)) (node (lf 103916265447589) (lf 1008916274136809502) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 1130533258238197772) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584210991) (lf 7231916400593078714404) (lf 7584210991) (lf 7584210991))) (node (node (lf 1548437) (lf 900827139401121836) (lf 1548437) (lf 1548437)) (node (lf 2056371) (lf 9298077842039919706156) (lf 2056371) (lf 2056371)) (node (lf 5973385289) (lf 138003206307928) (lf 5973385289) (lf 5973385289)) (node (lf 139104664461525) (lf 9003083061446384140336) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15637880997) (lf 1008906383028650038) (lf 15637880997) (lf 15637880997)) (node (lf 97926090784102505085681668) (lf 8855301945472603127860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457348696) (lf 7969876220142187741192) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3219847))) (node (node (node (lf 10134560903) (lf 3391829) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 918828887084204062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124504285601153036) (lf 1080976068271784012) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15638257865) (lf 1098992667818098702) (lf 15638257865) (lf 15638257865))) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 1080980466318344222) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 1130538755930636302) (lf 121510330671253) (lf 121510330671253)) (node (lf 1974385) (lf 1107999868549251108) (lf 1974385) (lf 1974385))) (node (node (lf 1368227) (lf 819750800632234030) (lf 1368227) (lf 1368227)) (node (lf 16980091061) (lf 8855247898978539700270) (lf 16980091061) (lf 16980091061)) (node (lf 778323) (lf 972886377069330459) (lf 778323) (lf 778323)) (node (lf 7986667575) (lf 1071975470918910040) (lf 7986667575) (lf 7986667575))) (node (node (lf 15772000427) (lf 963875879145463872) (lf 15772000427) (lf 15772000427)) (node (lf 8412670172895966150788) (lf 7379562420672666271798) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 9002650696090946486284) (lf 1925349) (lf 1925349)) (lf 3424537)))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307602444) (lf 1135017068199903304) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57730333745221) (lf 1135007169977630774) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 1098979473544347660) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3162467) (lf 9597722763) (lf 9597722763)) (node (lf 16174686381) (lf 900818886352863262) (lf 16174686381) (lf 16174686381)) (node (lf 61028197556295) (lf 8855446079352376918102) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930605) (lf 936857584076898324) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2080563219) (lf 112163272884254) (lf 2080563219) (lf 2080563219)) (node (lf 7010591510958326464662) (lf 7527082324569524437036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881991) (lf 1130534359360454692) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175177905) (lf 882806693846089776) (lf 16175177905) (lf 16175177905))) (node (node (lf 1368103) (lf 878301994975412276) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702576) (lf 8265042160611307880494) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8389369941) (lf 1108015258624950299) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 1044949476047650886) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 117653516173379) (lf 1433647) (lf 1433647)) (node (lf 128106595147913) (lf 9298059838636526469184) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 6124994650483552600078) (lf 1892455) (lf 1892455))) (node (node (lf 11610988677) (lf 3309935) (lf 11610988677) (lf 11610988677)) (node (lf 29140480991253) (lf 1135007169977434142) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 1130534357481406472) (lf 5839167571) (lf 5839167571)) (node (lf 130307497500845) (lf 1044936278686892054) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1543675913) (lf 138549404860446) (lf 1543675913) (lf 1543675913)) (node (lf 516139) (lf 7896071249239915102252) (lf 516139) (lf 516139)) (node (lf 9076798002144061472918) (lf 1130512369932877872) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852679253) (lf 972891880533196848) (lf 7852679253) (lf 7852679253))) (node (node (lf 12416508069) (lf 864791194952532022) (lf 12416508069) (lf 12416508069)) (node (lf 614467) (lf 8855401021365870575662) (lf 614467) (lf 614467)) (node (lf 6510338079) (lf 6493992579054663139336) (lf 6510338079) (lf 6510338079)) (node (lf 16980517057) (lf 1071986467645800556) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 96218744414351) (lf 1080987063388209219) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 7822338331533634011208) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 882806691564388366) (lf 16040911047) (lf 16040911047))) (node (node (lf 95667109314694) (lf 3375485) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025301) (lf 954875276826345502) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762089264516544363790356) (lf 1130493675953225742) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7449927759) (lf 8560081973902582349860) (lf 7449927759) (lf 7449927759))) (node (node (lf 120958896734348) (lf 954857689941966892) (lf 120958896734348) (lf 120958896734348)) (node (lf 4362575925) (lf 1135001672419491884) (lf 4362575925) (lf 4362575925)) (node (lf 729161) (lf 138005085356148) (lf 729161) (lf 729161)) (node (lf 1135041812513980628) (lf 114362498351174) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 15637815433) (lf 1080971125167358006) (lf 15637815433) (lf 15637815433)) (node (lf 117111747322053) (lf 9298059832039456702516) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321433) (lf 8560181037701221892104) (lf 15101321433) (lf 15101321433)) (lf 3416479))) (node (node (node (lf 11208351879) (lf 3408215) (lf 11208351879) (lf 11208351879)) (node (lf 62125695688749) (lf 1008900880973791262) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724082829) (lf 8265105227498765598796) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080992019110461640) (lf 9003074035555431710734) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14161207443) (lf 95668450738206) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503480342) (lf 1135024762163740702) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002018649834406036) (lf 1130512368053829652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695729) (lf 828759099599880230) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 29140078338053) (lf 918829992434565166) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564735) (lf 819750794927980590) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 1130534361642156102) (lf 1827037) (lf 1827037)) (node (lf 135805928259766) (lf 1099005864776204392) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1417261) (lf 1135012670153392192) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 8265006136212335362102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 828752500785184780) (lf 1925351) (lf 1925351)) (lf 3408159)))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 112163272900684) (lf 97318390243469) (lf 97318390243469)) (node (lf 12101460469257547055112) (lf 8265105215404137693238) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 6778560549) (lf 972891878117277708) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3309923) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 963869282075574302) (lf 1466419) (lf 1466419)) (node (lf 12322920488879339945998) (lf 16845832219) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 110016382146554406048989228) (lf 9003056024455457079316) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5838725143) (lf 116559171977246) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361651826838) (lf 8855247897879028072492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 138001058676774) (lf 119311441649815) (lf 119311441649815)) (node (lf 16174948529) (lf 1044936280431722544) (lf 16174948529) (lf 16174948529))) (node (node (lf 10847144912192639614982) (lf 918841538447507508) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 175926223028272) (lf 7822338317239982850094) (lf 175926223028272) (lf 175926223028272)) (node (lf 16980386013) (lf 936825697433911304) (lf 16980386013) (lf 16980386013)) (node (lf 1711436585126035516) (lf 1107999870830952518) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 4630683653) (lf 4630683653)) (node (lf 26941189316623) (lf 131954482479182) (lf 26941189316623) (lf 26941189316623)) (node (lf 119310502109321) (lf 9298077853035035983936) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 8781325797102559870990) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891447050372) (lf 3482023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11363716799950764785684) (lf 954868679756480542) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16309215443) (lf 1130494775330652172) (lf 16309215443) (lf 16309215443)) (node (lf 8855504637150434525356) (lf 936857584211116054) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 153933104447496) (lf 878297596391964716) (lf 153933104447496) (lf 153933104447496)) (node (lf 1564861) (lf 7896107278036934131756) (lf 1564861) (lf 1564861)) (node (lf 5973401685) (lf 1130533260654116912) (lf 5973401685) (lf 5973401685)) (node (lf 8389566517) (lf 1098992670099800112) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879637129) (lf 918841538581725238) (lf 11879637129) (lf 11879637129)) (node (lf 1663171) (lf 9298239972726016966702) (lf 1663171) (lf 1663171)) (node (lf 778319) (lf 936845488643506184) (lf 778319) (lf 778319)) (node (lf 16913400000) (lf 9076843038133824847960) (lf 16913400000) (lf 16913400000)))) (node (node (node (lf 4764803079) (lf 3293515) (lf 4764803079) (lf 4764803079)) (node (lf 131404458746023) (lf 1135030264486920288) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772262603) (lf 1008916274136858696) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 1071957875914293262) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288457229) (lf 3473789) (lf 3288457229) (lf 3288457229)) (node (lf 6936804533563976614036) (lf 1135019264605519902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470319301) (lf 1130511268139532302) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192090799) (lf 1062950678135930916) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 86441664369572064459407374) (lf 1008913530458210348) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107765) (lf 8855446056262632734764) (lf 8389107765) (lf 8389107765)) (node (lf 123709622493385) (lf 972885277557686299) (lf 123709622493385) (lf 123709622493385)) (node (lf 9298262528114529304756) (lf 118761215950936) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1044931881714614408) (lf 918839888039215168) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 117111478853765) (lf 1080962874132250676) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305041) (lf 1071971069651173384) (lf 15101305041) (lf 15101305041)) (lf 3490059))) (node (node (node (lf 13356032135) (lf 3359067) (lf 13356032135) (lf 13356032135)) (node (lf 4362477613) (lf 819750793317302302) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323589) (lf 9298167931624653324364) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 828744804740546580) (lf 15906726091) (lf 15906726091))) (node (node (lf 5704425491) (lf 107214463729694) (lf 5704425491) (lf 5704425491)) (node (lf 105015777091735) (lf 6715398563727063498796) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761367) (lf 138001058545686) (lf 1761367) (lf 1761367)) (node (lf 1657386792527921200) (lf 9076590809066900946982) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 10773348927598900822020) (lf 107214061289518) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 532543) (lf 8855256906177794457646) (lf 532543) (lf 532543)) (node (lf 1827027) (lf 138004280246376) (lf 1827027) (lf 1827027)) (node (lf 1112522164304265398) (lf 936857587298123844) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 59926403964965) (lf 109956397858883) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575462789314) (lf 8265042165009354391606) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990891) (lf 6494001588452941152268) (lf 1990891) (lf 1990891)) (lf 3522847)))) (node (node (node (node (lf 1597579) (lf 3375413) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 1008918477656555596) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125765) (lf 9298167919530025418806) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241445) (lf 1098992667683880972) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167489035) (lf 3228009) (lf 5167489035) (lf 5167489035)) (node (lf 12282405043) (lf 864791188308672542) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353741) (lf 138001058430984) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127639725) (lf 9002749780780306956310) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84023517546408279781031942) (lf 117658683621406) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 7896026213243641315372) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164759) (lf 1130522264866586662) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577896691) (lf 1107986675215024176) (lf 16577896691) (lf 16577896691))) (node (node (lf 15503581351) (lf 954870335466537012) (lf 15503581351) (lf 15503581351)) (node (lf 12953559225) (lf 954858784151945262) (lf 12953559225) (lf 12953559225)) (node (lf 1810645) (lf 7969633025762309292040) (lf 1810645) (lf 1810645)) (node (lf 9335178535360133824700) (lf 1062968273274765400) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810471) (lf 1008922871206674499) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035209) (lf 1080969471202017344) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798663) (lf 7969741115451901263886) (lf 7986798663) (lf 7986798663))) (node (node (lf 2080497671) (lf 3252619) (lf 2080497671) (lf 2080497671)) (node (lf 101716973740181) (lf 918844280247222302) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 138002669076492) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 9076861016248450646038) (lf 1957999) (lf 1957999))) (node (node (lf 153937533632520) (lf 878301994438541356) (lf 153937533632520) (lf 153937533632520)) (node (lf 1564851) (lf 918828887218683948) (lf 1564851) (lf 1564851)) (node (lf 5973401673) (lf 1130538758212337712) (lf 5973401673) (lf 5973401673)) (node (lf 112434676543674628493180980) (lf 9002983982254581809200) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12416589989) (lf 107214598160438) (lf 12416589989) (lf 12416589989)) (node (lf 55531042054213) (lf 7379562419573154644020) (lf 55531042054213) (lf 55531042054213)) (node (lf 15034212566) (lf 1044936277747367944) (lf 15034212566) (lf 15034212566)) (node (lf 138554573062336) (lf 9076897092324469669996) (lf 138554573062336) (lf 138554573062336)))) (node (node (node (lf 2617434119) (lf 3359055) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959783715651750) (lf 810742494416699422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679437) (lf 9298113886230101524552) (lf 1679437) (lf 1679437)) (node (lf 7584161865) (lf 7969885230639977381902) (lf 7584161865) (lf 7584161865))) (node (node (lf 149536802717708) (lf 3383707) (lf 149536802717708) (lf 149536802717708)) (node (lf 9002857884217955877012) (lf 131948912164894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771141) (lf 1130531059349127182) (lf 134704738771141) (lf 134704738771141)) (node (lf 1080995317913796782) (lf 1044949473765949476) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 319523) (lf 1135001672419401772) (lf 319523) (lf 319523)) (node (lf 1581245) (lf 7379508373079091216430) (lf 1581245) (lf 1581245)) (node (lf 123159866671304) (lf 1130534361507938372) (lf 123159866671304) (lf 123159866671304)) (node (lf 974951) (lf 134154378739828) (lf 974951) (lf 974951))) (node (node (lf 1400875) (lf 105564055650368) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 8265105214304626065460) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843417) (lf 9076861008551869251592) (lf 1843417) (lf 1843417)) (lf 3522833))) (node (node (node (lf 4899020807) (lf 3318163) (lf 4899020807) (lf 4899020807)) (node (lf 11216124835161333678124) (lf 95662746484766) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 121509793800333) (lf 1008923970718318670) (lf 121509793800333) (lf 121509793800333)) (node (lf 15772246187) (lf 828759098391920660) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295408787) (lf 105564055535646) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669463) (lf 783720898397323308) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003847) (lf 1130534358420930582) (lf 65426781003847) (lf 65426781003847)) (node (lf 16175194345) (lf 936857585284857894) (lf 16175194345) (lf 16175194345))) (node (node (lf 15369347237) (lf 1008901984982138926) (lf 15369347237) (lf 15369347237)) (node (lf 4228243487) (lf 864786791201767470) (lf 4228243487) (lf 4228243487)) (node (lf 2056403) (lf 138005219770486) (lf 2056403) (lf 2056403)) (node (lf 7852597337) (lf 1044949475913433156) (lf 7852597337) (lf 7852597337))) (node (node (lf 33538124849165) (lf 963880282359513160) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035945575395639430) (lf 7896125297933001785398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 936845488911941644) (lf 1990819) (lf 1990819)) (lf 3260709))))) (node (node (node (node (node (lf 1106053) (lf 3309863) (lf 1106053) (lf 1106053)) (node (lf 90673421184014633310388236) (lf 1008916280780783688) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57730333745223) (lf 963870381587415094) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258181) (lf 114361558466572) (lf 7047258181) (lf 7047258181))) (node (node (lf 109960357789828) (lf 3490145) (lf 109960357789828) (lf 109960357789828)) (node (lf 16174686383) (lf 1135002771930857502) (lf 16174686383) (lf 16174686383)) (node (lf 8707854109071898132620) (lf 8265105231896812109908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722662989) (lf 972878684514615316) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 117110136283269) (lf 109964249595934) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 9297942734051098345516) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215052822) (lf 1130512369127571492) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16175177961) (lf 1098992669428711462) (lf 16175177961) (lf 16175177961))) (node (node (lf 125906229502117) (lf 1135002774548742190) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 9298023799943902789678) (lf 12819292335) (lf 12819292335)) (node (lf 6510321741) (lf 1130534363923857512) (lf 6510321741) (lf 6510321741)) (node (lf 2072827) (lf 8560262135479863541828) (lf 2072827) (lf 2072827)))) (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486540) (lf 1135019269370642508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455614601) (lf 7896107289032050409536) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 936830095883141134) (lf 16443547813) (lf 16443547813))) (node (node (lf 11610988683) (lf 3309933) (lf 11610988683) (lf 11610988683)) (node (lf 16308920467) (lf 963870381587218462) (lf 16308920467) (lf 16308920467)) (node (lf 131956429430984) (lf 972852292208517128) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057627309) (lf 891813891356016662) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117659959222418) (lf 131952334995486) (lf 117659959222418) (lf 117659959222418)) (node (lf 499755) (lf 7527136367765052981292) (lf 499755) (lf 499755)) (node (lf 8191327264458147414166) (lf 101166881308699) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16309182643) (lf 7969885249331675054128) (lf 16309182643) (lf 16309182643))) (node (node (lf 127005875364007) (lf 1080962874132160564) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581233) (lf 8265096203806836424750) (lf 1581233) (lf 1581233)) (node (lf 6510338135) (lf 6493929528659879837704) (lf 6510338135) (lf 6510338135)) (node (lf 210014103650366) (lf 1071984268622545000) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943849737030778894) (lf 1080981569252753494) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8560262138234951729288) (lf 8855401031261475225664) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 8781442890692871716878) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863667727) (lf 3539321) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916265447573) (lf 1080973869248479262) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995510293) (lf 1130534357749841932) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856700463) (lf 7305703376888051138596) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1810581) (lf 918841537910636588) (lf 1810581) (lf 1810581)) (node (lf 2056363) (lf 963864884029276204) (lf 2056363) (lf 2056363)) (node (lf 729173) (lf 138004280049768) (lf 729173) (lf 729173)) (node (lf 139104664461493) (lf 9076870037741356564528) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15637717129) (lf 1008913531129298998) (lf 15637717129) (lf 15637717129)) (node (lf 97926681079912863791333380) (lf 9298023803242437673012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556818524) (lf 8560172030501967134728) (lf 193520556818524) (lf 193520556818524)) (lf 3293443))) (node (node (node (lf 11208302727) (lf 3424597) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 94563234840606) (lf 1450033) (lf 1450033)) (node (lf 12249124504285601103884) (lf 1135019264605536332) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175145189) (lf 8781623034677966864398) (lf 16175145189) (lf 16175145189))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 1135023662652096542) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 134704470204565) (lf 1130494775867523092) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946281) (lf 8707836070477622345764) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1400995) (lf 864786796906020910) (lf 1400995) (lf 1400995)) (node (lf 1548461) (lf 9297969756748374245422) (lf 1548461) (lf 1548461)) (node (lf 778315) (lf 1130522267014070342) (lf 778315) (lf 778315)) (node (lf 135805995245751) (lf 1098997068683182168) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11745452171) (lf 1008913531800387648) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 864791189248278582) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 6493929530858903093260) (lf 1990885) (lf 1990885)) (lf 3490073)))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 1135017065582231619) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166948361) (lf 8265096208204882935862) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 936856484028383244) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 3195235) (lf 11476770955) (lf 11476770955)) (node (lf 132504104607917) (lf 918833285130780702) (lf 132504104607917) (lf 132504104607917)) (node (lf 61028197523471) (lf 9298167937122211463254) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722466349) (lf 9002902902068126203924) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3691175955) (lf 10939383838) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925158) (lf 810742496161595436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653084887) (lf 1130537657895387172) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507057660081) (lf 891813893100847152) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10846928735012479320070) (lf 864790095440904244) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1441187619047702576) (lf 8855337970971087274030) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8389369933) (lf 1130537662861443182) (lf 8389369933) (lf 8389369933)) (node (lf 1711436585663037532) (lf 1062963874557165638) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 2483134469) (lf 3473723) (lf 2483134469) (lf 2483134469)) (node (lf 26941189349415) (lf 123151745400899) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311039013061) (lf 918839882334961728) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449944167) (lf 6493929531958414721038) (lf 7449944167) (lf 7449944167))) (node (node (lf 13758472325) (lf 3375473) (lf 13758472325) (lf 13758472325)) (node (lf 64324987297813) (lf 900825483422728222) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 1130537656016338952) (lf 14430150867) (lf 14430150867)) (node (lf 139104127393965) (lf 1062950677196406806) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5972877333) (lf 138546787147806) (lf 5972877333) (lf 5972877333)) (node (lf 516123) (lf 8855301941074556616748) (lf 516123) (lf 516123)) (node (lf 9076798001593970114710) (lf 138002669371440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852679221) (lf 1044949474571255856) (lf 7852679221) (lf 7852679221))) (node (node (lf 11208532105) (lf 900827140072210486) (lf 11208532105) (lf 11208532105)) (node (lf 680003) (lf 9298122879135705120814) (lf 680003) (lf 680003)) (node (lf 6376054863) (lf 936838891573641224) (lf 6376054863) (lf 6376054863)) (node (lf 16980385985) (lf 1108015264664830060) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971431) (lf 1080987068958376032) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302231115) (lf 8265060189303468556360) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 114361558482958) (lf 16040911015) (lf 16040911015))) (node (node (lf 11678113930) (lf 3391869) (lf 11678113930) (lf 11678113930)) (node (lf 103915996881045) (lf 963882476215304222) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 1130494775464869902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449927727) (lf 9002803831672416895012) (lf 7449927727) (lf 7449927727))) (node (node (lf 10551960965571011592206) (lf 954870334929666092) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575917) (lf 7896161321232462676012) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509781) (lf 138005219573878) (lf 123709622509781) (lf 123709622509781)) (node (lf 1135041812513980596) (lf 972886383511928902) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 15637880969) (lf 1135007172595253302) (lf 15637880969) (lf 15637880969)) (node (lf 125907840344261) (lf 8265060178308352278580) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321425) (lf 972891877848842248) (lf 15101321425) (lf 15101321425)) (lf 3449251))) (node (node (node (lf 13355835527) (lf 3424599) (lf 13355835527) (lf 13355835527)) (node (lf 4362477615) (lf 1080958476085461022) (lf 4362477615) (lf 4362477615)) (node (lf 130305886871749) (lf 8855401037858544992332) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 9076861011850404134926) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161436819) (lf 107214061027358) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 1080987063388209182) (lf 101717107957927) (lf 101717107957927)) (node (lf 9002984002601856041108) (lf 1130531059751780372) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488510992432) (lf 936845490656772134) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 55528894341157) (lf 918841538044854318) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592311) (lf 7822239238048180518958) (lf 4362592311) (lf 4362592311)) (node (lf 1810643) (lf 1130537660177088582) (lf 1810643) (lf 1810643)) (node (lf 135805928128694) (lf 1108013064030961768) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 26941055131685) (lf 1135012667535679552) (lf 26941055131685) (lf 26941055131685)) (node (lf 127008023060679) (lf 8855301946572114755638) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 936838891842076684) (lf 1990887) (lf 1990887)) (lf 3440927)))) (node (node (node (node (lf 1597575) (lf 3244337) (lf 1597575) (lf 1597575)) (node (lf 130304007577765) (lf 954875284275494988) (lf 130304007577765) (lf 130304007577765)) (node (lf 12101532535098123534344) (lf 8855401025763917086774) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906709733) (lf 1044949472155336716) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624500363) (lf 3342691) (lf 13624500363) (lf 13624500363)) (node (lf 3691421747) (lf 1008905279020367902) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644899552838074382) (lf 1130485978969063432) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057873101) (lf 9076861015148939018260) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5838921751) (lf 116553870237726) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 9297969755648862617644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 1130511269750145062) (lf 135804250415255) (lf 135804250415255)) (node (lf 8892402629997261095088) (lf 1062950678941237296) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88859811120685952352403462) (lf 98961281417251) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 175926223011888) (lf 8265060175009817395246) (lf 175926223011888) (lf 175926223011888)) (node (lf 1843421) (lf 7969624018563054534664) (lf 1843421) (lf 1843421)) (node (lf 14020088509751603462204) (lf 8560262136579375169606) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060967) (lf 138549404860494) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595131529) (lf 954868679756595264) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986864231) (lf 828752500919402510) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171471) (lf 3506545) (lf 1171471) (lf 1171471)) (node (lf 11363716796102272647188) (lf 963875879145439262) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14430134419) (lf 1130500272888872972) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368015970476) (lf 972891878788366358) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1261056275651919880) (lf 810742501865848876) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1548467) (lf 8265042159511796252716) (lf 1548467) (lf 1548467)) (node (lf 5973401685) (lf 1130534360165761072) (lf 5973401685) (lf 5973401685)) (node (lf 7852564533) (lf 1107999869354557488) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416508041) (lf 100060793061411) (lf 12416508041) (lf 12416508041)) (node (lf 1728707) (lf 819754093462863924) (lf 1728707) (lf 1728707)) (node (lf 6375989279) (lf 7969786148149640167432) (lf 6375989279) (lf 6375989279)) (node (lf 16913268928) (lf 9076861052532334362712) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 1543626759) (lf 3391821) (lf 1543626759) (lf 1543626759)) (node (lf 131403384938639) (lf 1135039055815114819) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 1080973869248528456) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 1098979473678565390) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288457225) (lf 3506557) (lf 3288457225) (lf 3288457225)) (node (lf 9002857885867424759972) (lf 116553870327838) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 1130512367651176462) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192058031) (lf 936856485638996004) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1843393) (lf 1080958479508570156) (lf 1843393) (lf 1843393)) (node (lf 8389107757) (lf 9298167914032467279916) (lf 8389107757) (lf 8389107757)) (node (lf 1008925627905638600) (lf 1130522266879852612) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1135041811574325428) (lf 127557308973160) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1044936279761125512) (lf 918839882200670272) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 125907571875973) (lf 1135006070466002996) (lf 125907571875973) (lf 125907571875973)) (node (lf 1843421) (lf 1098992667415445512) (lf 1843421) (lf 1843421)) (lf 3244301))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62126769446957) (lf 864786790262095902) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724033677) (lf 1008922871206674510) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 936831195797438484) (lf 15906726059) (lf 15906726059))) (node (node (lf 5704687637) (lf 100066497314846) (lf 5704687637) (lf 5704687637)) (node (lf 135802505339063) (lf 7084333445201925619756) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426915254343) (lf 1130512368188047382) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192107241) (lf 114361558679590) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88255274414894044026257412) (lf 954870335063883822) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 9297978763947629002798) (lf 4228309039) (lf 4228309039)) (node (lf 1827019) (lf 138004548681836) (lf 1827019) (lf 1827019)) (node (lf 7986913385) (lf 7969885260326791331908) (lf 7986913385) (lf 7986913385))) (node (node (lf 26941055082509) (lf 109964249645128) (lf 26941055082509) (lf 26941055082509)) (node (lf 963880284776317062) (lf 8855337975369133785142) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925315) (lf 936839991353720844) (lf 1925315) (lf 1925315)) (lf 3178789)))) (node (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (node (lf 130304812884109) (lf 1008918473160097859) (lf 130304812884109) (lf 130304812884109)) (node (lf 128106595147973) (lf 9298239977124063477814) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 8707836057283482812428) (lf 16443613413) (lf 16443613413))) (node (node (lf 3020005381) (lf 3309929) (lf 3020005381) (lf 3020005381)) (node (lf 12148170899) (lf 900819985864507422) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353737) (lf 1130511267736879112) (lf 132506252353737) (lf 132506252353737)) (node (lf 130307900154029) (lf 828759098526138390) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782145171) (lf 117653516083230) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526453) (lf 8264961094718503436332) (lf 12953526453) (lf 12953526453)) (node (lf 135804653068487) (lf 1130533259983028262) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662547) (lf 936856486444302384) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282290311) (lf 963869287243235380) (lf 12282290311) (lf 12282290311)) (node (lf 1581245) (lf 963865983540903982) (lf 1581245) (lf 1581245)) (node (lf 16980353229) (lf 9002650693891923230728) (lf 16980353229) (lf 16980353229)) (node (lf 7986864191) (lf 1071975472529522776) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (node (lf 61027123585063) (lf 1008922877850550356) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107668906121) (lf 1135012667535769664) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798631) (lf 828759097989267470) (lf 7986798631) (lf 7986798631))) (node (node (lf 5301723143) (lf 3375481) (lf 5301723143) (lf 5301723143)) (node (lf 99517816152213) (lf 109956397858846) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135158341) (lf 972854491231772684) (lf 64327135158341) (lf 64327135158341)) (node (lf 7584211051) (lf 6494001601647080685604) (lf 7584211051) (lf 7584211051))) (node (node (lf 253979) (lf 864785697394393132) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 7822338316140471222316) (lf 1564843) (lf 1564843)) (node (lf 729175) (lf 138001864130628) (lf 729175) (lf 729175)) (node (lf 139104664576213) (lf 9076770958549554233392) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11879620745) (lf 954870335600754742) (lf 11879620745) (lf 11879620745)) (node (lf 55531042086981) (lf 864790089736650804) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 1062950676256882696) (lf 1843297) (lf 1843297)) (lf 3162371))) (node (node (node (lf 4764917767) (lf 3440975) (lf 4764917767) (lf 4764917767)) (node (lf 8781442908838841073806) (lf 819749693805658142) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551710789) (lf 9298167929425630068808) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282160193960349040712) (lf 8781541969884674048014) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 149536802717704) (lf 3408255) (lf 149536802717704) (lf 149536802717704)) (node (lf 9002857885867424645268) (lf 138546787237918) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307415701) (lf 1130533258372415502) (lf 119311307415701) (lf 119311307415701)) (node (lf 131957436268718) (lf 1062963872275464228) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 352291) (lf 1135014320024813612) (lf 352291) (lf 352291)) (node (lf 16980123837) (lf 810743595673223214) (lf 16980123837) (lf 16980123837)) (node (lf 778333) (lf 1130537660042870852) (lf 778333) (lf 778333)) (node (lf 974935) (lf 135253890367606) (lf 974935) (lf 974935))) (node (node (lf 3154485291) (lf 105558351306816) (lf 3154485291) (lf 3154485291)) (node (lf 7822338331541218279556) (lf 8855446060660679245876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843409) (lf 828740406157099020) (lf 1843409) (lf 1843409)) (lf 3277077))) (node (node (node (lf 73733) (lf 3375457) (lf 73733) (lf 73733)) (node (lf 11879702701) (lf 954858784151683102) (lf 11879702701) (lf 11879702701)) (node (lf 130305886822541) (lf 1080981565829988430) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 936845489448812564) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283283) (lf 105557613084702) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617327796375) (lf 7822203208151649861676) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 1130537656955863062) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192074449) (lf 972891879862108198) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12148056197) (lf 1008913530592428078) (lf 12148056197) (lf 12148056197)) (node (lf 516143) (lf 7822284274044454305838) (lf 516143) (lf 516143)) (node (lf 2056395) (lf 1130533263338471512) (lf 2056395) (lf 2056395)) (node (lf 206716105818216) (lf 1062963874422947908) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 59927477723173) (lf 963880277192015939) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646665) (lf 8265060179407863906358) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 7969786150348663422988) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p34006 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6a288c5f50dc5142e288850b0b01452e11b81928aeb1acc296c5f50e99130e1d4861109860f22295c52b0aea14b282bc07520ad45262578528a28f1c7431285fea28b13141e451438c4a137486c4fe787623f9a8a0c12d01b239ec89fc1431bdd44f61729132a2771df476982cd1dc544e631e84ff07d90c56328806907f50c4e189833d062944de01c9100a26b1d3415086baa267057489551318a2a0fea897c00b000e048a896c007024944ae31a805d03290fe61d983f485bf01bc1fc42db85be0cdc16d47578a260fd23a8c4310c3619b2095c351069a0d3c58b41278256004c09346bb8eae179c3a846b78d76179435b51298932164c24551278b1e028c85b86930412449646a880d916a2032622c7350e723112891c6290315448618582fd03a5135e26b8580a23f1c743a7511d8e3a18943a7511b85ee0bcc1a451198146386288bc387061944560738124a227178c2f286da9ca73944729877d1cad44468858f56a21f3d5c7ad86e71eb11b1e06286c71cc544367cf8f9b0dce3e727f0cfe10489442e7aa877d1eb9442638e9018a20f039c0845105820a0b62881c08d0191440604680b48ee71e1c3db476f8ede17bc3b950ff9e623ccc3738f2ea1fb05940d4c6530351119e1c28466a1f73cd4797877d1e5943e617488e1104f231441350f78762179c25c83e50b3a03f427650f58eda1dac1858526a1e712c439450f1811a032a853d0a71e2943be0b381e3004543b600a85fea1d71904874c3ab07d53dce7b9877d1ed122ee1d5806107d91cf630981770e7a1ff445588baa1cf0a741a44f618ef23d8245ec1650c9e17fa40bc8bd102d439632f819321c73f9444c48139192204a870c0132131437e3bb8d7ca1bb078412d50db8996234c433c8c510cd43661d88435007e0f8a86bc5ff0f121c8c2c050d587560574401884b032a1d8c1f648cf919e1f363e688810b89230e46987810f9f1f3c46150d386a21e42868c5890f1d433e1d483c6a19b2324425417382b605ca865c065010d43260e981db0336021a863c3550f214316321866ca1871e2438f8580a16b42d42e250c18b320f3424150bf827e0de40898150a17b04fc1be80c702a542361b8908ca1771d1439f85fea1731d7c3d050b786ae1a4c3ca50b5872642ce44388891079119e0f0828104c1118e231856308cd42c628290310fdd1f1602483de8f8700143e287c2a15f19e422d43fd80e60ff2856c5c721571e9c854cfc910fd1f9646287e4a12b176c28a909487fb0ecc291865107f9429e789877b1e39429630d83dc9ce318bc3188e70a14718240b9506f876641ba850c4e10ab1427e38286de89c713542718580a13b024c12680c8a137049484cc0190195425e2cb8158a12b108c2ad5093854a0d22848c29d061d422684480c8a11f0124084508d86a20e4a845cf551eae1dec7af508980320492843c5dd02b142160738128a1070e9c2ef8158a1030ec40b1804b004541fe2578580a0fb33842c0507b8ff2226a83cc62900960f82423c87d108d41de091801901911fe646587f8a0eb1c743b8507385560c82838c64720d141be28a842307f541b607483489003039c02382d302111f2e3e58800a0d7025406550338b020cec0a647eba0661faa1fbc3b307ed41a61d983f8a0cf193432a825ca0af0ecc82b506582f6008a826d04d0fd5418e35e8260a0c3124c82fc7d10fe141760658fe38032048a430cfe310c1416e33986d8a0b30e9474f50578caa0fe282ac1650351414e39a874f1e3541460758122a09f039c091504d91ba21fa825c10301fa008a824c1e104c1411e2cc84eaa08b0ecc1fe5043a06a171a820c3b30caa0ff281fc1650caa06a281ec5930932120a81dc4af09e11f5e45e87d690bb237442e47df91561f7a452c8bd114940e62c98482a06f232c422486b91ba21aa3e8c7d110c1202e468880aa06b3f5c440503391ba2332438c88910e140c63e7886ea05f211c43e87fea05b167c244502b86b6402a814c8451196226a813c73506aa1e4a812c6730d6522be45786f0a047078412e50218c8a19b280fc5e30ed940762f785f50db1406e2f185e50db14066325876c91b71b0c80a86f3115f236c46e88aea02f0e0454f48b38fa222ca80ac5b50d861e82809c31720230d0c132500f82ce05a41a4500d8b6a0dd43619009a0120e42805c1e1044d40267e087a69f8b1b0c7e2500788ae1602802c78706d21abc3ce500380d6032a800cfed07213ffe7f6838e9ffb05e41b082209ff70d441a78b3a9ff320dc40fc8d1103d3fde1da83b70b013fd629a84ad099d3fce14e8ff08fc7233c46887e29fe307841b083489fdf1cd41c787911fdb3f5c41b4feb895616027f4c29705d13f9e31283e29fcb232440146e19f820e5236fc6df0bda1b82068c0c31f99033e067801101a120fe1c787d38fa620fa446c5b50f4d1f063e0888d0bc13f867f087a69fc722d44714fe191c6203e45a880e9fbf0e143da4fdd81ce008a7edc0a9015e008a7ecc4af09d93f5e46888ce9fab018c0654fd3827e09ec1b9839302a63f4641a8fcf91ba1faa7e6c5b7027e1b0c1c087a702a63f2e47287f391121fca7e4c8dd11b53f1e1b082229f8b0dd42da87a71f870e4c7e0c8db11ba20d22e5ce191bfa1ba470d43978b52171a1cac39706460e522e4c5cb0abe17227dfc36f0729) (ReplayFast.packedGroup 6 0x16dc85e47c587621f1276cc3b121493b5e039906e9da701b484e47298f121ca20f5c16703d5116e1da845a8317058c0c543df87620f7a1f2c3b107c919fe3c5867e87f70ecc1fd42a982d20aa225dc3b709751e763c3879c87c30ec41f043dd87620f72764c65123393b0603a903e9c730ec483c4daf8b3e40121f1c47707c10b1e1a1833f061d08ae6d78ed9058e0184760805b1c720f8c115806520ba3a6e0cc80ce9cf712bc2924daf87c608ac6d78edb085646126d7c22b1dba1dec3be8ed31dca3b8c291865105fa41d2404c0e722a508ae4048ed2844b089419c822a90130f8c0db88089143108483448099d360f8c76e8ec102ba017416380691da6227c76d81c91d923b7c89588091066228473d8edd058e18d41f183ff08423b5c303865f1b5e450276fc05d058e227c76d82e105ca3b9432891ac9cf741a46d7cedd0ca246a228fc06920d113ce01a914487eb193483443c788560ecc2898314858f0f8c76e8ed907ea0b1c1ff840708063b6c76b91431dc61ddc8af42c787ea3b641f18edd1da60b1c76d877b0efa3b9477181b705fa1c746d78ec0858f3b4c1638ec903920f8a163c3f51da6455473d91a11dba3b6431983ab07c60b1c77287771dc6450c76b8035234e3b0426090d51dc223244218899078e147c32f845d1dbe1b9427950d98ce61ac2163ced3058e0fd674d83f51cf604bc7698edb113f177443743f587ea3b241f181c91da50fd676c8edd07ea0ffc203840322ea3b6a1face9b1db23b748d38ec123123b941fa86010c0a181c86c8ee31dae3b6c273871d22761d4a1faced91dba4624772863307561304770864b07ea20cc4049165022e0fb4427887d113e453a8d3d1a71da546be1848122a30f18848c34ff3870e3fca8d3c1b707c546861f18edd0c0a181c77191431dad45d676b84df22e9453e76e86330982197c77086e50c96453c1fa916d906620228aac3e300763b7403280e722aa3b8c3bb8ee505fa45b28adc03b2195439622b8486a1c70bbc1a450d987c63b74300860721b136be1f18edd20323b846d781c91d9136be0ae8633075608dc0c98809106621441f684f50edd21be1d281589097018c043484580120332263c64b0ed50fd676e863311420fd2260c15d046e1bac87243eba1c6197a1e4c0350756226c44c88cb1192211442583c707920fb41f584c7098216bc227856b10de1412272c06521350fd68a0865e87c736bc76e84e508223b5c1d884131db6102c76c83ff22b6137c02483e30bc6189477183f50a2646828adcdaf1dba13942098edb08163b641ff915b230b14548ae515ba30a36ba3abc6510ead3426440886591a22192272d15b09ca342476d91af1b5d45161d486072289456e76984e509ea342476d8daf1dba3b641d5863300aa0fb442688cb108a1df477181331cf63b743bd8ee522f23b5c303802d0a8e0f22272ced31a123b6c6d78edd0ef61df47728ee30e3a1394760863500a604c474d82fd20ea40643288ee11db20c2c71c806b210a456a8c9c3ab234d139632982fb20e9135e27284d6a10f0ea41e4419582ba0652684ced31a123b241d19086a2c70d941a4430b82ba464c1209162835301c40b2830b035145ae30f916aa35f3b740988e9b0a4646a28d6cedd0efa3b8c8d5c71d0ed946a63bd8ee4a34f13e41f6514b82ba452a43cc5010ad621be43788c510f146960379044a347181c31786eb0cbd1f363e68864a3431ddc77251798e3a18948bc51419dba1b9437686eb1dbe416c7704def8cea1602684c2671dba19640ed91411d3607546d782f900e2342406b80d91c7237bc83b9051213a094c0a48348a2bf457c772504180ea41028a0d1411b5d13ce30f867309e5147e376865e8a33147c28c519f9012178441988968ba701cc2e9519d876601cc29183fa911f1b4c2f088a91196223a8cdc59909d942b62d590aca3331bf433648a39196228a8cbc1fb0c1a118489851859cf604b474d517f87fe021a8bec03f010d45d62ee855c905323744148332a27f191c8ba4edd9dba3b4c0e7913ea1b345fc86c8ed6a27f3b748be8daf1da644fc8c2806b01ae38e289fcdaf1d3604b473d8ed303963b2406c913ea32b1c743b551938c72123c87451918076021a8bed17d1b5e3b740e78ed289e71e6435844ef89de15bc279518f87620f8a409c57b0aee1492401c8131005463619c825aa31700e4043517da2fa3b728c3c3b1008a461a8c2c1cb1d9145fe26f84e122fe3b5a163c51723090af616382bd069144c633786948ba7191c1d9913089b7174c26d855ca26310a4898518987560b9489c916522a34544427517da2fa035c06c8e3921e237ba8c3c47f07c111f623e84710b0145d630d91748a3314642c0518585fa049a8bed17d1d91460e11680cca30306643b7517f8c223b8a31ec0550c790c1e3cc87b486030c041838348a2fb072c769517b9196223c2f0517989ce0b343a951778ce61ad28bac41f0cd945ce1d4802d07911b7632186dca2e30b84094516f8a5a1ac28b6c517210945ae38e87990e9945a60f48348a2cf00b4261516582ba19040ca5163909e45440c9463d875618f427b83eca2c30a343de515f8a2e45762ee855aa2b704cc73d5159a06e21328abc007002645562709153859a04228a8c87d100d453e0ae8195227a064c1708ee5045a453632590190bea)) (q (ReplayFast.packedGroup 6 0x3eec31c805522ca3c2c11b8193100a201c81b884f07da13d48e2845d078a12f429b8fb70bb6155a8e2c0051bba050c2508e970bb612128e1c61b08620f8a8a5c35d02994276024909c87c701141f1463b8c76452a8e0d1ad1e8646fe0028ddd01ae39ba838c07320e146f630a90ce84db191c13651bb88aa19fa8d9c29d062146c60359182809b00146ee804d080a01147c451ad83963dc28d4c06b0191469e03590f0804b009475e448582663eda136c42505bd01360028ddd07fe10148d94025825a3a5a002c26d000a00947cc80690856462a012cf71004a18cc02640259ee20094026c1cf1f710096002803904da3dc42428f43004a004403380631e1639bc82e88050ff23ebc21d81c31dd601342018f8908ee0f7c05a84df03da3a5c0198874809b09b42428f43004a019c78580631cde41747d7843b100e213c02683ed09ea469a012c0050072021c136843b1f5d00167b8826d090a3d0c71080251d7a070c0e781b71dd63ee478581f7005e18d402e88750fee3f948628e6f00c646a41ff842b000a3e628d4cf71036e3c2c2428f43004a3af402e81cf1f7218d40e18eeb1c4200bc0fb88750fee3f948628e6f00c6064c1168845908a021a012ce211ee212147a181c3039e06dc7758fb91e16182431a8fbd0fee3f9482e8e6f1f5e09b421d8025212a3e628d3c5db0ab545d686790290cbd3ef601781f702e500960308065090a3d0c0438009004a00f401c8eeb1c4207dc0b991750fed23462ec84a6918b1fe444d865e84db3edc46288d11f3246c413691a71f7120260308641229509b6775880904da3dc2404c4851e86009401f803b00723e2474b8e21098a07dc8b8426d880e18cc03284851e86021c0db8f0b00c21df47de826d1f1210cc7d7426d84da12f426288091d2d09b601b860922e2421c42190371fca226c0c9826d0cbd468644c90cd011213d41f6516583723dc2468c8c500ca3edc2428f4311a2009401f803d007600e47c48eeb1d2e388426281f722ca07dc8b890711f7145c620691b6a2cb0ffc8db48d1918a45c486548c5918a3e6403491a11c4200e48b88086918b3af48b28e6f234238847db91a9235a13e402b8039090a3d0c11a8641118a3ee446884f907da10048d9cfaf1f12186c1f148c58c82101c46283eca3533af427c8e6f00ae12147a183ff23663ee431983ed10a245b48d490c51e1546ce21e8faea2cb46847108ebd1f6e46ec8d683ff23660174046806309f219041f6885122da45928ddd1a11c4246d6031918aa333190c8cc51b183863dc28d0cebd1f6e46c473791b5234146e601e8086a343018c8d051b78c2a05cc8179086a36b46c473783ff00c63af42428f4323523c2c7b881c3039e3bac7dc802f03ee21d43fb8005236745c47cc51b1890a03547a151ad9e1646a60db8f70a34f073c7b851a1810e00ec0978e96a33b0cfc113519780d241c28c9c019021146262ef84a6a30b11dc2545171884e3eba245c24b220512160e48f70823312142b8848a81133f948c18ee5003245c2002c64100c205741d58fe5219a460c77283ed0112046400251838c8201848bacfe522cb460c0c9515f8d4e1c5a8acc05f2325455610986772271454e2e2882b1101454614e82d4a29f07a42ff514784761b4a8a2c4e707c945062f686b0a27719ec89cc08f03d544ae2df8158a24f13a40845097a12e0532891c065222943de3269044a1eb164427550f381fe03c2308c611210d43ae08b83eca1ab3b2c27d8ed0a18b08d40c950bd807e186c1f050b9807e42be0348086a0df131483750a58c8a4652851d15907d93f1613b8fc4a13b139c7f3508980d20fda45cc069117141e622b8098a0270e1c809507786860c5a2e6c5cd0b0141d604884711db941be8028607006a226c81b9086a0bb016411a903f8c6a064a802c6070cbd3d868a88ee49dbf231476f48dd8c420f82468c2351189232e80d90c49193407426348c590a245b40c943fb8caa0fea45cc64707f522d632990f48e7b056c39e44c18c6a1302185c639061522ae1ab9126912f002c87b489580d641da449c06b21112246035905c87c70ec41f148898dd2465a443c3b1228d21f6030918890f70eac89c48778eee3d8243ac15b214521062d890b882a704fc0a9417182b605c20bbc15b02ed05d60ad817487870ea41e143c587520f121e5c3a90795055609f815482a304fc0a8414f827e053a0cbc15d032d063e0ae818e87db0eac1f6419382ba064a0c8c15d032113ce20684f28feb21043fa47e990821fa23eec8410fb9022e444808a90d32224443485b911221a2419c88910b51f9e44487e68f9320cc3e4445390fa114a3e3c87d0f8d213e43e884e90b322d442c4853916a214a3edc8b50fb5208646288208e37234438d482b91a220aa3eac8d10fa9215e4688856905b2374416482591ba20923dfc8ab0f7d0a6e465829a800b2324002471b91721c6a2f0c8970bc1215644a85e09063224c2f0482f912217822b5c87b0ad520b643a856a905721dc2b5445390aa114a199c8310665206e4168332903320bc19947d590560cca14dc81905351efe40d829a81171f5404540058f7e00123e3c7c700091f263e480048aeb1e6430f85749dcb01848b2431587660c5231ec4090c790b7e1d982de9dc7058c8914ee18f1243ca76fc06121d53b761da90ae9db7) (ReplayFast.packedGroup 6 0x185c38484390cd949d6383866c87eb108c1fa52738c66197a938c4610822433a453c8a7108e433a937c589064f16b4193526d80a618ea935c373072149a6210841f03a923164628874a4cf04540a752658d2e1a842ff52638c42187c2745261a0021e5292fc78b0cf2160292ec16702ca096a92dc49b07a2112a92cc52b0a5e12bc2ae5257895e1544275525585a6098a929c1e704c149461d883b50901493e3a087470bfd49362d58ebd215217127f0c1df018a3f82925c5ef0bc61d4a7f0c26b06fe1b447f04ebd86f63af2924c0c302a6491e82685c88fbb1f744455245829a427408c46618cc20fbc22052438c4a42748c79241815e053291fc57b0aee14a2193c153041b41342e24207841a0c9c103523d850e48e291dc4a7023145de7be8dd1080a3e3237dc6fb22ed48e60cc825ea46f19d422d52359dba1602131c6270315097e131833f04bd42de2c388cf216d48ce8e681d0a4630664189522f833248b6163825ca39b18740c54f898f4a3e248e645058ebe1412915cfc10f49317639a873918b948a635e818d070a0972913c589204d48960ef826b1155488e25b80f0a3ff47fc46952218d8a487e1c085b90f4d487678b87991e35486e0748108a433163c3ca52178e4a092a90ac7811f121e92831c0b720c520463f98810a4271b143d1521183320972907c5850a821702906c6270c461e7275ec5ab1d79482e349858f0f2d48262c790b6a407202c40f9202a40f0cc40f782b2a40b0cac15a4465889e1192282c4ad0a6a1412901c20906620ad2900c5b5115d47fe43384cea3fb069488b51fb8f8e21528fcc6a30d3217fa8ebc5b123ad47de1ba87a4a3b716d48ed51f586aa1cec3c9516390e214122b3c8af0de2159c8b188b0a3e705e414f82d4a3e30f9c29251ef8b6e0e048ed51ed82f20b528f5c6c50f4d47a614e82d8a3cf15dc24351e58c42463a7ffcfff0f25478e3ac810b06253fb62dc8eea9d2f16343c08e970f250e3e1c78fed0f2947862bd8486a3bf209c3f751dd8c4a0f82463c7d3118d476e36187a6a3b33f5c3c951d78ebe1e920aac5b7018e05528eac17923a2474e3cc8222a3a305e416b51cf895e149a8e6c7390f01471e39582d8892b113c24a51bf80da008a8d6c6c5115d46163b08eeb0e66151c7cc5165859a1aea457c8af0f4d458e42b8464a2af417c24a50e387021e94839cfcb02a53f762da844f1f6d3eee36887a69f733f5c8134fb78f4e218424a4faf8b1a1ccc3c94f998f023e263e788e09ee30e14130450787d2141a7a1c7650f493c2e08b82e89dd70dec75ec7610f493a5e3e788d290e321c44724e218ca2147a6eec83311ad36363e7878491a3116c2c048b98092237240cc4e10d751ef6085875906211bfe0cc825a8aaf028c060826b02a60f1606e82458fb61fc2014c38721c60992012c42d1171001601283c5048a00146ee80291d7a04c437f40298aae3d0c014806b000a377406c90f11c411bfe7db8faf0dfe2342284c06b1fb9122e320819287931d4c3a6829d22c50f1612283c5235a3d0a1e2c029078a01ac75e8245000a37740988fb708723eba1e2c0051bba036440c8e20849703a41544245848a092c77543a180d60492125c029000a37747dd8f4301b2388440c806b078a3af2122c029000a05ac122806d03ae07540128029049601ac75e80051bba04b40988e971f6e0e848ab87030bba0a4c3de8367028e1e72122c0051bba3ee42848f99081618cc02a80290916388406c83c91e1609143fb8fe5219a3b941f684f5022e022475e43c9800a377406c83c8891700140b5802909160092284c16b00520094002806f0a123884245c08d0916075412b80cc903343c40144509800a14246ee42459f7200146ee802b10ea07cc0fe81ed0c1205d401280291e86092c0b580b70d7a36340c6863503ae09147f288990cbe1b941d08292848b18d4029903f032a0a5c1bb8245101e2062737c04101691c1603783f48c23132430844858c5210bc1f14029800a377473780d31c42050c7b88e97000a37740148484809f41cc0ba4029a38e3ee48df8f43000a377401491651e1639bc027802501a638847d783a10bb61c148c28f89094a181c208845d0166433c1498843045a3f9481f5185885e4612136c62904d9471e0028ddd1cde072c8e351cb8e420aa28e4c04507bd45960028ddd22ca39ba8e3c0d71e853ef63048fbca38b18a402583e49dbb024476e50958cf607aa841c5f50bca1d4a76bc6090c5e1bac4628fbc8a1b1b942524025800a37740128e210a130364841426d8096463a026c50d0a121602012c04d1f7200146ee826d07fe102c20984111f5e3e647db8f89008a11dc8e083df0bc6137c76b802484db3ebc1368f99000a37748e28ebd02863a5c09990951f6d47160028ddd078b04b41e251c3848240fa8e0c41b07c5459606b83c99e8606cc7b8426d800a37741368f891f5e0f240a18fb702663a5a7ddc1bd1ee10f2621785db08ee1282136c26d02863a5c0268fb90c0e00146ee80551f7618bc6c6812d0792197c37590839e86155e8418fae84db01347dc8fbb0c5e00146ee826d09e60f160a18e9684db015442190cd0a7e0fb2026c0051bba46b47a191c101b23ebc710808d009a10e47db813120063af2026c0051bba46b47a18faf01b238848e18f89005a47041368f99009a))) (q (q (ReplayFast.packedGroup 6 0xe0c1458af114aa29449da8bb30182438c3ac8311061e4ebc03881a1020243bc9e753d595e24f5460e53d786c2050c053934705a94f563b090e3018632129e9c1431ff94f466ff8db701a6390a9e7c22306921e248fc53cd83b6074c03390fca7971b1499393c99f96487a9e3c38b0f6d4f160568220a787044c17453c19ffa0d0c16a53bf8102153409e53bd81664e7298ac59d26294eee2108526a7731d640858316a76f16e485f53b5870e07841b081790636066411190230dee074a9d9c36f07214ec606185b725994ebe14f80e705a94eb61a88792a75715a43d253a994da4c9c58153a7831a0c4a9d2c83507290cc63528330847b08f43d153a38f4a16d45d053a18b6a1e929cfc7590d7a1ea29cec179051a08929cdc0c101b94e663538224a72f1cac3bf539582fe0b529c9c79905b54e467e793169f7716d47dd538f9dd62aa29c6c199061d4e2e1b99316a6fb4df458f538987e214aa969c33d06864b4a9c3d1f5270b3f2c0a847bda3ea1ef40a8538382d24d1a831d21f20c64a7a8f3c56d23cd4e063c581e506914dfe7a18ae8a6fb3fb453653278b724c9a9abd35717614dee0599340a6f3018c0e84331851a4b1211ec331047a0b9a9bbc37d02a54dd67eb8794a6e70a7c7f84e978e66151c74b4ddda41237749895371820249029b7c5710299457e24d915ea6db0f3492b52f186c2083c978536b84521c34110533796e64cdc13780dca46b052c0599234a6d31d3416c536781f6040401153658b6e42fa9b1c59926314d861b9929b25954d7e1e68118a20b0d8c882535d9fa2054a9adc6810f214c4e2c7869326254d661b08343057e08829abc0c115dd4d561a18339229d4d4e1a1833905ad4d4660a811515514d3e1508728a69b1f9c41e4a4b9496293c2ff534b8d1a2d029a4c489085e121a9a3c29f00454d161b08ff1201e0a842ff53438b320f3497e84e8a68316840a6533f8e560b7299ec7e502754cee22a845703d5453e807914f06914ce660480c315514cde60480c516e54cb61b8932ca66b20dc7eb92c0a66709d441f51dfa3be0baa998c77b1c954cbe0bc81d4a65b0dbc5b9532b85420d22994c3b107661102993c0c102a54c961e9874b0c554c8e2ce814ca6434c845d080c315054c8606080c515b54c7e7e8838ca63b01141f247238e4617fa98dc09b01c14116225844100d2411298cc3cd09014c5e06185b702a54bee2cc92fa85770aec1a45315820a0532846c26f21194c4e0518464896312c4274531181460372987c1e523754c360a18488a6171f4c1c853098cd60a1c38b530786e6054a455c3670166089a41fc351241222ac46c832d107d4c161468179258a0b52981c10b02754c061b08179051a4b1416e52ff91b21f4c1ca52fd8af6120297dc361020a02cc0a652198d16486297cc18103b54bde1e7862aa5eb06042ff52f382d6081a978c14305a94bbe21d81daa5c305e40ed52d183c2088a950c6d50dae17fa922c5a12489155e1be855685db100c176529d8e1a4a82933c635253949262d49248a40f0d4c9035171806e45c2921c625248547ae1bf91eaa4170a0c9684fe18b6a3f828e8c5b324cd438e2dc90e2a3870d848e851b780a6470a862c037236d050602c90c48117050404547bf82c21efa14dc1610535114e1d68452a3eb16e49704f4386f63d0a8dec0372379122e030848aa2cf16348fa4611881e459a01ac0350c213fbe1ab920a8eaf0ecc3ab487b80be21ea7b9c3511fdd3d9e7b987770ef63d9a95dc62325754ade16192b6a28b18948a250bd886e42f21fdc07507f53b8e0258ee2a5db1e1c1b5879d0d521a6c2c084b50bfd4ba61c08fcf1f924ba2975d1ef21520e5a974c5b925c205443ac810b0a514b9e71c918704414b960cf806303a94b8e081814ca5c30e043d252df8332445a7a1c5b11e854b762d883750ebe48ac1ca52db869e09d41c6524387ba168492152d99e5a04c475052d78b56171296ad2d10bfe1e241508ff0a5a70a7c8df52d1833a1b5c81152cf99821602858d0b102a14b360a9824501bd4b2e2d9811502a1405e1bd9016a593171485487a48dff0e1c37f456b889e162c2b552c78ac2157c1ba875f22c61e92962c343066e4b0e0bc8222a37f0974130808d237d4b061a88faea57f012426b91e4a57b0b5407d90eea577010c10e818a88f711bc23d858085db18cc01686070a8e14fc851908685d70bb419582eaa57316dc830814ea56f03a48e5503f80a640fa8a2c04922894ad60329084a567144c3b752b18ce64abe32686d8a2df187c8b752ad8bb21eca955c00720d10fae1f58192a0df103483747cb8c2a1f2a76fc0611dbd0c2e030830aa55300dc30a8172a54f01b487850ed802e43b276fc6411dbd43ae7f290cd21d63b92952c607219d4a8e20d92a2a087410c3ca52a388ea38e2950c79910930e8c3da410f821e1f0a3e5c037237a21243e58172a53f16e40a9529d8c06197a94dcfd107214a662dc8fed1f9642fa94bc2e516e14a5654080c515b149f6310803f086649f2949c4210e094a4611086b6a51f185c35a85ed0cd949560239254a51b190c36c46fb8c421bea945c5f50d714a2603084c0a50f1be4325905a8df711d437d528580aa0fb2941c67311794a061d883b3088d49fe310842f24fb11d41f0527b8e0e1ad293ac61724e949e62f686b8a4ef) (ReplayFast.packedGroup 6 0x5ac0b1943106620e148b4872b06ae50fc23681dd0f224494105537f8136028c0a685a1284111b6198838506c645a4a1882d502c650fc0f3914d0e56061c84a83570d021a4ca1085a1029a510c2ff874308da23343c9858d181e4a64571446d8e3e1c740b18fc926fe008c06580f104be042c0d8871708da430c2d2938f1f9e0b8c99c814ea6ff3f240cd825f016e2244031806f03b219ac2ae852b288a4dfc55454459f9e0b8c8e88c14a887198c0ce825f03b2510603190f0a87f0d8c995825d033a17fa9e4cc1b15de4f249db543d8c461acaa1dc19d04bd50e635e87a0a2d31e2c8b45437849e0c3a88bc24d222d50d61c0921f1f964c5a900c6c3240150ce25785510b320f3427442e39f924fdc1bc813f1f9e3f2494f82e3016e20a40ee8260a83b4cdc12f53ff83324fea7b6cf671ed90b8e1bd85b923ea0b8c0a853dd8cd2129a97bc6fd0df24a840c092f721914cae3c4932aa12b29b45a480c321294ebe020804305b542569f38b1ea0ff166483f4093812642529d4cdb51c82034c6fe4c878a8e321a9b8c5a106c64dc2198c86f06614e5638e901f0e99081634082049e171d8c785532d895e13c42768551230d4c864388500a5e312dc2c0514d86c604049ca433186620562408c34f07250cc69d4818710221eb4996837f25e20e9c1cd8331264245329abc10b031a0c328a6d3dd0d8a4532198d3a9030e20443d6932d03be0dfc9788aef26ae0cc4871876127b94ea64088a830f5a50745d84fdb8e924412510c7ef0fca04e250eca1d1442008a29bc5b10eca3d0c29b84ad022e458a408c15910223f6a990c1df1fc20cc456d4fdba642033c1d38e3e8663030419847bd8b720e043de4bed8ec23a5c5714811830e50cc5f693af102209ac1bf8b4927523f2c7dd4811a6420a741b1818712fa25fc5818a8310224ffc1ab8381253e438c0cf87ed0eb21d7c7eb831117563ebc08f8ba71fb64c529d7cb5704d62eca3decfcf1f921ef25f6d3af04d60dfc5f6543386da0e0c5f6826b275d50c616a862705b150be3ac8656a85b01cc094420585ae0d240b581dd04094bd6082910505b60a8497a43338fe60ccaa15c3571f5d50a63f794278fca04d2a12c1d303b6019c82a5423a6760d22a10cbff25322b42a0fca83283b03445d0541b91ca1fcc965540f831a0c3aa06c66b03b1500e1ba8392847b0ddc7e48825047a20a29d1c599090104de03c8136a6fb19443b653378ca61db2996ca6d27b62d52978c27304d62d52198d3fb264e06341984beda7523f2c9be481197662c0c5d08ddd172d0cc64088242830f061c1b085a306621e743528bec866305e40c3836106621e64a0c4c898a8e3222621c7db01c130ee2b28865099d0cc61988beda8061eea198c1870e921cac352939d01362fb4198831b265a30ec1ca8835107620e47e487db0f9e5034a07933698774cb4137940d16e622fc3b08fc927452fb60c387490e56500c6218b830a8e0dfc198831b17da1d843c088bf1f9230ea198c179030e1a941b0828d04464e7419892f0a16316cc858541983c209fc11154178c86074a2b3c27306fe1b142b354158dbe195aa09c54728231f9409e4fdd8da23f727dbc5b51f6d5036a068b72a81f1d847dd87810a8e31daa06cba70a8e501aa05c06300ce096aa04c0d31b65501e3b08780a80b050c1125403830e0a2c18f817928061e649a993d305b5500e1b0828b063e05e4962822325e208920c2c361030a4f12a00c5f10bee1b627e6d0e30ec23f328a6c7611e3a453478c53ffa7f62a0a9feceed04823c629fdc5b907020a741879301270f1d640859386a7f316343c753f78d7a487a9fad33d0fdd4f3e3af90e2830f061c3db53af96e64a6454141878736061c3db5385870216e49c2921e830f0e949e78165030e0a040f0817903323ff40cd93af27e7271c94c8924a7df1d7c60a4fcd9552306c60493391f994fa67548db9025a3a129f1c4031b914ed61c093b4a79f061c1409023063e05e40e986fd0f654c0614e830ca57b0e943db516b8102153409d4c3b9f7630ea0c3c1870f6d45860a19300830f0e940c34c4b888e12820c3d16118960d849f78179030e0a740cf91c305aa1cac9e38143020a051c07d8ffd044a0d1c877868122d625fc4928ff7147e0c4406085a50b1a042c0a787eb0f1d061e0bc816506c24af40ed864920aa005c036807127c60b540c39381028617fc11287890e0e4c849e78b7327d22a0a9e7d3cf04e6306c9f48aeea7c705e495e81db0c9241540368343258a3ff438380b32642129472752bd82f205941b0806727c641542f893af1ffa0d0c95e418786c2061a9f8c74d05ad4fbe8b0817903a2074c9f1817906c24fc48e182d50c32050c08280fb1ffa08943a6816703c61c1c2f785fb27dd4fc69f1816906860a7c9628ffd0c2e1c1c05980a70d6217dc2f693ef8046020c33653ed80ca048a9f5c6630bfd4fa60898e30a7cf1d8487153e5868608829f1c17927830d8401d80392781061e0c3861905ad4f86322876ca7bf197437953dda7ba2dca08dc5b307023d0c08d9384a7bb306c55493db86fa4f2a9ecc37f23ad4f5e15f8348a78f0d840c2810105a94ebe05693d6a2c30a2c8b04c4ba78e312c1d293aea79f38fc7698348a76b078412d9023016e1af49e4929ea75f1ecc0bc836127aa0a7416a93c71896)) (q (ReplayFast.packedGroup 6 0x17e436c547b82f60752831cfcf1f92418aa3cc27301b951de1a69466847b0a5c11e547582c605940e954738bca1b8aa38c1e50dc53c661d28f18a8df05ec0588224a8db1b0c5d0546b8bc61b6a87cc11721f151a61518310847b1d8411e5409a81220d2a33c3750721519641a8fc923ad518e08a8138a8c33f3c7e4929f243e02dca30544d9f9e5132a1fc1d3287e07628e8c0c323a1518635e8264a8bf189c021818aa8bb1af412e545b850a097aa2cc7390569515e32385fea8ab010c0e854538e3a492c3b6481b9042206aa27c1992025513641a92daa45b0e1c0cc8285063a51343f988e523ea487c3ac86bd2459513618e8285070216e494f8151016e042ca22c6ff06864b7a1b7c36f25b5024e128809283df07bc414543f807a098a87cc37b0eca43e47a154099f9e4a7a9fdcfcf1f921ef41a19062a7df1fac813535f89364d7a9e4c3d90c554ebe253822aa51b12bc94650638702418a946c7590a510ba614b88df11c2207c41387cf056a0ba40978780a4ef178c3a750cf919a409a84ac75923ed37e607582a89a4f18643a74c89876e0ec427446ef8ec24fba0c3c18702b11a267038db901a6393a341c37523b5184e7d187771f350cce6fc94091c7d0cc6339864f0db1082e3b08f98830f0e940c341ffa1e201bc0318444830f0cc41c2820b06ca1e1c8079445030e0a741a481e70b460a1496f8199229a0c3c0ff8333029a03ec011907302422322199c331033207fc14e830f229a082c1b287870692079c8b4900f02860b6492783330c96004c878825e86670a74011924f0c9641ca0ffd3fb124907f67308e1501a6373a0f9c2d9008e0b5a0c3c331070a082c1b28787201e51140c382ab074e168c84a81ff0f3a1a04344829506860a84377814d262a0afc34182791a4e48746fc94531d86028c04f83ff0c2607f40f9817506661ffc354869b108e433c78683b10bfe50fc0ce94168ddf1a2414f82a10686082c1b285a303fe1e743408187212a0e9c19883850f0e403ca22809b02864ebc16d816b191209e490e8207101622c489286bd2032513c3774c89949e4f2435e91be8d13082c1b285a303fe1e740c39095074e0cc41c28787201e51147ed916906920b648a681e701f61a0c13c94531912066c04186891f9b4a340ec4c898196008c71f8925018628c2344c19b0106097c6d981d900d6199474f8f1124ee04c478946839f9a2bba0ffc187041642542d183a706620e141b28787201e511439587490f321a0c14a8343053e0b0c160814d191209e478b8d2728a63b0c34781ff03ea0ccc0549371224a5004011819b01060742341c20b0f321d1c3a087490e56061c84a85a3074e0cc41c283650f0e511411691690692322413c8f17289a1a24341814305aa514ca2a824f22121b643268eed1e3a18b4787815d0756122c402875b22f5515678c86e71e2a06c4332825f21da43c2a29c55d286e3c4a644cc1b15de32243b093b70f021f3c3f7545186f64802a27c7771e390cce5688bff06f20ccc9db544d829a4954171544b8022001c05a4fcd9906030c7e654498b720e040a8544786ca1d242cd879ca53f0e0494f54458f5a082a823c3db020e411aa21c3ff237950de2a6854718b550861c893ff9fa24eda9f9c69318e5082e10587b6a7ab0fbc224538f83ce02a483c420b874e082c3db4fbf86de3efc3b0922b8b6a48aa9bfc3750b6a0e447e08eea84170e94105533984ba097c0f38fd4a5ef045c0898ae8a5a703cc0a652a78d7a02dc12f525d8aa212bc89ac3cd208d432630f86b28313062416d446d80e2097a105c7b7041644d43d98363053a0b5c0b182d906620e1423690c90dfa066496f8181061e076495087672245432614e9073219144d63d9833106c60e14105913524ba0a748b486fd08da4a9c95088bd02c6074a953c3310c4e06640e9525d853a1c74a1b932aa26b44d43d951fd82ce059412e51358662082c14e9073070a43260cc923d04ba079c0655073834a47f4035825e88db4ffc492420ba7aa082c3d942e39e2e3b0c1008df884170cc41c28187212a4fcc105846d05c650849b8907302d20a8497b507386c60cc41c28187212a11b4171942126e2168437e87010df24fcc88282d905ae03ec0a181630302121c08c92f7231e115c9958023049e020c0ec446d86c64fcc0c3909506620e14236816906860a84130825d00da067406590f120d6002498a82e32842168493284870912126c388826d21910b8e1ab92091bba233460482e315b511b61b193f3030e42541988385220a45a416c82d7020203ec0a18163030250fc0f380230336097c03181d90e0e19ac388918f0232508405186931c31082e1b193f3030e42541ab8331070a082c35e86d70daa41cc23693150e961d0c95090ed21e24972839caa926722fb690f83810b7241ca236d29917d9082e1b18187212a0cc41c2820b06860b0c9bf846d224a4c5489a861f1c15449613092a704b911b61a1826104ba01b414f816927e61a0434994210b424dc48dd92d32249082e1b193f3030e4254198838522d24534105810501f6051c0a1925508da4e3ca2185fd0bd61d32a21c36322d2008c0f38349287e187c69a8cc503ee342a9c7d3f30d021a4ca10912500364de6065925ca24b008c0f38457287e1894244446d83364de412f420b86c6061c84a937f05aa) (q (ReplayFast.packedGroup 6 0x58c1d886290bfd49f63c5857f0af215cc0b1927d0766562c31490d72b01562e3c58d151a7e18d48d190051a961b9495755859b12468c6ad527da4fa5614ac387871a7e40143728d432b13177c3d955878c6618d468c55858f161e240b183b10c5217fc3259581ab02560e3bd8d4eab0335146a791432aff1ddc6a6527d9a82352c31986eb2346197c3018d3f1dbf352493e8d429ad308dc76f4d599ad235642028caaaafb181c3028d5eaaf707e40b955798022116a6f8c1f91be14c2e321864f03a90fae31a83eaa5af0dd42c4930a8a8315042c292d6aaef1b1485654e38182538aabac3570d1a555aa71c5ad0b12538aab9c113144242fa401c061046e18ec401827c9177190445d48a788c200c4453888882ef00dc0bb55718af615c42744ff58b76473a3e6c5850b4e1f347fa556f82260de49ae556d8b2e05327ecc5910a9e3f626f7c78b1bdd55ae14b90f8a81350241ca427784ee2042985c35125ae4c2c445445f8a821ccc2c784ad0b4e483c43f888110ca3f5c26587930f1e0ca422f882caad31b0c1cb86f111662212ab3c8692acb152c2e455638c8e0fe2a8dd51b28cd46ee34d91baaac31aa43a2879caabf0e048eb555d869a0e428abc0c722ad556e2d385390b8947fe8b3873b23fd55661bf92c885db01541764fbb86fe3eeaa41c2a729054bb6015822aa3fb168c976408980d602228dfd1fd237d480e1a99202a3ab0d848ea55578b12410a7c4c3751f1155561b1936727060b72aa9c2f5247d2da61bd8b68aaa30dfc47750ab8b5642ac2e254eb85ae427416a4f099e1253ac778554f86ae1e4a9bac35126e9553643f8fc91d79552e75e8aa6aa9301c488a537781824ddaa7cd3a901ae03546ca54efa9f2171a9e8c6550bfd378ea778f2c9b3b0e048564d97a7a2365c6ce80d91bc54c7623f931ca9df53bc73055479eee54be6e2952f1bb5365e06a80d71b2d55162bd857109d9550e1b2879ca16742cc1ca55418032002c05a553382c654caa9fc5a30f3954f68e28444aa770dd48565539a49a2a7aa9bcec103b14c561b19314853f12cc14f5535810204eaa83c2a12a0d3e5e2088f7a9f0f16ac2e34f779eee3e1c2028f96aa67059c11155319eee3714a97c4031b953dde20584111eed2e562c38585172954b62c485851485500e1a89402a9bf0d8c9b3938329bd40a6802902925492bee1378afa9c3307e40fb8e189f673d9c43b8fb2aa57036470455299982036465455278cc64152296c61f0a5a1ae2a92c6190c3a0b5aa91c585249954863039288aa3f0c7c3db551d86a20d3c538551b9f8247daa8cd0350f25216e42d883caa2f0e0c1c28ec0aa2b0d94927879ca59316ac964528b8bce4a2aa89c36327060b6416b816326cd54462d08480aa1f058c0b281d6aa03058ca80550d87c200342ff50f384ea09bc499429f853e43caa85c5eb0bf21ae293cc5e324f1541671c9504aa131d2c16b55078e863b82a82c4eb05a613a2a81c6210e2d54060b281d0a9ff3e2c7cd840b1b9d53f631083dca63b188498e54fb867a0cd416e54f9a09a05429aec5ad041a0542162c37326b90aee16282baa9db18943a654e7a9ce53b2a7bc06b00da4c02a7ac5890b0e2b52a79c34f06a2256aa78c363268f403c9a38348a9df035c6e754ed94c209ac53b4f09847608d478454eb84823ceaa74c5ef0bc61d329f8c16302d24fc27ffc3511ffd4fc62fe85eb27e1400696083512001539e13a826f14b5539679c8dff9bfe080476554e38b8e41340a954e1921a23ac904893098d716242c3858518d5537e0a680230ade03c2a6ece5101ae36ea9b4c2d90e3a50c49b44db79d4636dc0968e80a9b721a42e454d98a961e0aa6bcf131b6604cc73e44158a92020420a54d58b4e1402a69caf706ae2e1aa68c5fb0bd21d4aa67c4af25d1503e395940ea6a306840ec52f7a5ee4d429e1c3792785322e1a88fd297c3189c3a74bd997b2322c5f04bd98e6a2f62a66ced306015316a4894c50bfd532e311818aa78b05ec9e254c98b3a13aaa61c3032985531e004800701951c8e7fb87230b015316876801d0191530e07594c18e4a0aa2a4ec5b5018a52729bdc36726f54b8e2ce8367015a4b8aa5fc07120a14c9e1bf9326a97b417c24a53fb870e4fea5ecc73317b152ee7e792caa8530dec2dc811328520542a5cc34d056952de1c58158a96b011c110519f82ba467c0c854b386a21e5211ecfc9047a15a477554b1896a1602a57c0f70569435e32890d6a95b1d643c054ab807a432aa54c0f71fe951ce2f19472a94f4edc3b093c38fde209c9e154a583be0d4c3ea54a38b1e409aa50c6a711554f0e14b93c2a93f01e409d549d8da212523cbc3550f2d506e2f78510a81f03cc15a53f38702506c8eb51938012464a9c3c0ad02994d2e1c38199070216e496f9387061d4096812867328d5324e3f687f10faa203c14a940f04852d5e9a58c7516ae1a3c649534ba7e61a2c9a553f3a7e62d529bcc01b002a4de2a4dc6bd290952661b48348a92f05f4112549582fa074a9f5c66727d5524e11086730c461ac2a48c01b002a0322a47c09508b5322e39c8c8a8e431c843a7548d8e4e12dc154542187025082a45c2a5061d522613f8199070e4ed2a43c43b03b1521613f8199070e408a804c3752011520e25c8728a9030c840e9547f8f120a9c1a4547d8be6) (ReplayFast.packedGroup 6 0x1e2c1a383410c9a1c1412d86e2a13f121493f822699df04b40a18ceea10b433445d84f5024d35a6035908489871e243b5876d09ea0b842614d49a1c20e823bac78727c21ecc2ef8d728a2f1d844d744c39ec222ea1e3c5170ed508563c587890766515a0e0c3b321ad02260998ce6804f009c0008341068a327468a82151a7e56040448d41078e191c326830f1a9e07646a38d4b24e256043268d4b0c8e351c31680530986070210bc7870eee56446a684dd29d10706ac086471a8e55fc10b4089842a34fcac08001193a0f9c0448d470382198c32286431a52353caca8807109e18f4185d3e11a89022610a8d3f2b0218b40008c9d1a2a009c32c81d90eea02246a14217a4ce3524386958e8113102c3c587870112499c6a482170e1e50f2044c40b00a622647f290cd03260fb411684f5213e352c185808919a51dd6372958f1a921b9c6a58d430c96353c3c392ad2b21085668a8001193a009c10a8d410c8210143ba81d91a8e35a46a5830b19a6565c03584050c82014c8d04d698c0e000464e840500a635a41f5822d213e350a6b4c001193a0bb46a287870dca350c2ec87b9050a1b7a3bac001193a08546a084051a2a0d1c1a081630382187469487750cc61994321825d1a9608dc6b4959b8d862e3a3bacd291a2a1e2c1a38789068217fc3ba825d1a9608dc6b4896b0d8619ac4c247758dfa500210ac78b0f12058c1d982151a8e1874a2b42159a2a009c0008c9d078e353c31f834506820c3c1d986590822076410a864d1a961dd4acbd00524e31b94373958f1a911dd602984c391323f940c991b7045a130a10ac78b0f12058c2ff818104290f1e3c485230ca21daa013c0010f120d041a2830d078e070464e8d151a8e33d431a80271a9e565cacd8d3f24e243ac6a0865102621dd42898d44a4e31e2480286e52b1e40649388d48a1d718d402990eaab37000464e81c11a8e565c31a80530f1615fc2bc857302c60ec431490d71a82566c875d0eb1131566eac0864b1a96012c0008c9d0382351cacb87890f0e56746a6959b02f22f82acec6350c0a1df432f8d451a861b9c93f8d48ab373b8c19d8787068a49540988d4509ba4da2acbc411081634fc6a086512b01009e0008c9d19ea0f1c0e08d47004e1ddc6a69255025a33aa10ac7890f0e1ddc5f08d4c804f0f1c0e08d471a2a33d489e8805206e000464e828d042e08546a48cb9004e34fcacb957f87fe104c1368d4509ba55faacbc6031a2a33d489e8fe511321d6431a91430cbe565c938c6e71a95009e013860324e1566626e874cab1f1e2c3c3958eab2f1e2c95755939ace355c6c0864d2b01563e10b943c9387102c2088d50878f0d141a0830d000215e42be81d900b60f1c32186470a5e270c6a74ced8ebe2dc24e1c347068209741a2830d1a52345467a8d411a960b9427f958e878f058c1a28341061a00040ec861d00b61e2c3c495810bfe076467685790afa0ecc297834506820c34ac983c72b2e270c6588d71080a35824e1c9c305ca33d2acbcc991a32101468b55938cd64f824e1c75f13854f863c385dd0f65450e68a8cf51a8221f46a74ced993a33d40988d44878f15e42be83b30a5e0d141a0830d135e28043b28d4e832306446548d67080a355a0c8c191193e10246a841918802103c651405b8f124f82000c1af037e070c00083ff00b606446768e21078d3b7eac98d72878f0f1c1a28341061a15e42be8d1f8a4e1dba1e3c3ff007a0cec1a283c72b3218a4136914309be0b640c583c72b320ffc1a3833b1dbe350c3408d1eab2b34546a595970c75449e270874c99db016c00083ff038633b489395952b3335042018d3eab2b00f419d83450c5209b41f0914309be0b649bd818aa24f449cac18d66ab2710346a9558f846e2dc2a55c7870f6949f624e8772a373358c2018d52a24f101c6a24d1f87c6089a676c00100d20ffc8dc48018f16564a0c8c00107fe52aa000c00100b7071c0e18d468003563c7f281c3037e1e2c6948001032218d467a805d227a064c31d8d4b1a9e08b4ac54001835e06fc0e18d2924fa226c81b80010c5a18d402d9586800306fc0e1958f1a523f94000819120ba064c0ca822d05c2070c261c89519a506460d781c31a29016e1a28341035e070c02d830f076600f43c587890ae615f40b195810bfe345c31381811a4600d467392b501ce1454893405b9d92109c68d4001835e06fc0e1958f1a5249f444d90371fca1e2c2bf87890af215cc0b180012b2a016c1d98651078e148c86b95810eea189c17081911a3a345c2618d22832341740c8822d1126336c66a84c319c5016eaca8001035e06fc0e1958f1a5249f444d90371fca1e2c02d80612b32200467682372b1635b2676c19105c22252400c3470f120d04116825d0322192c17095810eea354428b8607210e359c25e84f3098633b44008d6e80b706bc0e19595000206fc694927d113640dc1a383412b36097432595811a2e4a9432595811a2e346402d8ccf00ca1e2c3c4816321e2032c36c8cb5003a4a8423086231a3d566e68c805b019e333aaccd05d00c2335aacbcd4100c23452acad595068a0d040d781c3061e2242acac1af037e070cac78d291fca345482e8cd2ab27193437155918ef63512ac7c1c3037e34a444c81c3035e071c93e8d46ab1b178c3b5558b8c961b8aac0c78b0f12))))) (q (q (q (ReplayFast.packedGroup 6 0x34fc01381ad0112102c01682ed08ea4a9401a84bf013a2264205863300aa433487492850b5e13d40258c951a9e15ac43d87e90271012e3c4804a813b18cc80286e50615022620586330f12210c86692850eee13d46a7804b8ca61daa013c001004e32ac0258c990112345c208810f2b0e34641768d1d037a226c81b809c837b1e1c8028d1b0dca4ab204ec04b1956000464c80891a2e104401381bd1a26137404e8d22821f043c68e84dd1a460f8c3bb8d2487c71e24228410f87661e2c2bf85790ae6058c3bd8d2521ae189c087409d806a339c0a1809c821f1df469140898096009c0de8d13000232640878d1d01b232d40a18088821f18a468d842f07c6027606c8cb481171e249be404b809622647f28001004e06f40458c9b1956137465787770efa32c4654809d05c20bf48998c96813b1e24959901919462024656404b8002009c0de808b19561e1c04e8c9f09ba32bc3be8ca9194a1764a8f804a813b000401381bd0116326c6558635013a32bc3be8ca90f121ddc658810f0806328c228c6510a261daa087c7890f0e40148d186e5195a1ed418e9018813b1374013408b804e1374655808b1fca226404e840b004e06f4087845119de036431a878b0f0e55f432f86e5090a1ddc66484c31b151216655808b1fca226404e840b0c6a197c3728053004e06f40878451098233bc40380d9109e22ec27a84850df61dbc325831b2b0a4aec66346fb8f161e1c0028ccb09870874a1e44858f161b642618d9088a3102c31a84dd08a1043e655809d0816022c7f288990c6a009c0de84dd021e11466708d3a821f009c655808b100e3f9444c809d0816137442788bb09ea0364677810f0efa332466d8450821f009c0de857f0af215cc2be8485021e35fc95d92ce890b56041f38cab004e071418d817919b61dbc3bb8657000a1bec6be410f8096043a228d2bb1b15043e6bb92bb197902760458fe51132201481b8cab004e06f43c48787013a11443e084850c520ec40b1810e88a311443e0c4dd0f8234ac69886111a751f06abe86350f8200b42089087200a468c67785470dca36046b392b11afd1f066af877d1aad11d6303841122e511463c48787090a1f042288475083634b23e0d2a31ade1df46b3447588a20ffc20d8cef1ad511463148347067615cc2be826d07c613b41139456813b32ac01381bd02c6137404e83b10c52043c025842f063e1142087c78b0afe15e42b98d631af6435c86f409d804e13740458fe5113232ac0de957d013a043c117c4111aa5043e31a865f0dca014c6978d63098233bc6bc92b11aed027601384dd01163f9444c8805206e32ac0de878b0f0e02741ff84231a5a354406c8cef005a4a9465d8d6b08ba188c10e86b8813b55f404e841122e612f42ed855c813b1e1c6a88d5f0eee35842ec92b3063a1eda045c0531956009c0de808b07fe104c208840b013a08bc18f84751a56354431d810e88eb014c2288d2f20ba18ec07144519c7249f4a55422f845e34ac0258d2e845f417431d80e300963544087d1a11ab9012e0258ee281c735e46b1870519b1012e02583470676427a04ecd310c76564a045c0270f121e1c2428053004e06f46558475013a18ec82e8635032a0b8481f822d0f86022c6c78ce3100235bc44a90eb19fd022e01381bd195611d404e80530f86036444d9037113255f481f822f0c76417431a819505c20ddc0ae87770efa038c1d4802d254a45cc01a872d0f82114404588e50f45022e3f3808b021e04e23e1d57d0c6a197c139903e81c71e246b090191ab9027631a805302ba34ac26e8d3b19c2181c01683a9113640dc9529173006a12f467480470592042407187c3013a050c65b44dd8f121e1c24244759956009c0de8475198618d467084dd1a7533863c386050efa197c69886e50f66176469744dd8c521e243c382cb0eaa139c26e8ce9026634c2661d5810c6a014c0ca82e11132330c69b864d0c9634b469e913d210a33ca661d1b719a222648668629076218d4029819505c240fc116878b0afe15e42b98163112a33cc89e81171a7a4a1486b8d2c88eb014c31d84751af211d46559581004e1e243c3864b01b235f46618cef0eee336c67092bb17c23322670c7890f0e2f846c54cdb8c521e2c3c382cb02f2362c664847f0d71330e65580270c6a014c0ca84752b02192c6618d7d113243343b188ba99875604325864d0f121e1c6b887771ade12161658be088eb014c31d8cab20ba560481f822d0c6a11d444c80d919861934325848519ae35c465d913d011a46a467b4485ab0232ac31a905d00a618ec23a889901b2330c32590cd032a0b8400088bb19c2336c24287631995336e82e8d832a52336c89e808d236233e2670c8bb09ea18d48ac81330c7a34046788d6919c9330e866862919c2331c24291c1011a36046b6918322b201ac67e447580a618ecac08629009632ac01381c5037a00043c587890f0e33bc661864b1b1249fc23a8d810d721df49978be11b1d330e67780530c76560467d864d198533eeac0865725463622677c6ed24cd330eac0903f045a195c38086de9957009c0e28001195606f46998cc301ae3372661c027038a000465581bd1a6633bc06c91a7198533be01381c5000232ac0de8d3319de03646614cef804e07140008cab19de33eaa2bc2c91dc549c61d28772a343) (ReplayFast.packedGroup 6 0x281e1408ce0938f167c35949a59fa249aa4bfc0c3147525561d983b112aa45dc201840b8816370a4aac3b307623dd46578f8c924b14ec08a935c8e770ffc39d489d9f722202437c5890b0e289a411c5a90b5a244a40bc0f72ae51fae2d08ff68fcf0ec41db859909e11e5e8269564819328c406487558f5a056239dc55d032107be09e87e510720e42064c7b7146217a400789a5124a0aac064895503160a440f7873b05220aac52a85e90bf6414a39dc95504d6292a0f7c925027e29541aa82ab10de17a401080170bf60c743a789c702461cd414b837902260ad47528e9d03de2072064c7eb14620a3c52a89a506aa0aac492838b10de17a42fd80c90b3a1e5c0008ff70b4a1cec0a1874f0e6a322415c8531104655cc3f389c7027a0c7478d80d91c191cee2ce8a310556293a064c1ed0556249452a86e510de17a41d98021002e003c2fd83b1003a28fc3aa81090e764dec7418e8f1d1628741dd83bf140e19ac74a86330cbe227440b827d045a03040648e2a8fd707b44d282ab14aa28c4372886f0bd20ecc0108017001e17ec1d8801d02d61e5c51f875502121cec9bd8e8f1d16287430a92a907761fe4503889b0cd649cc74a479794622694155892507620edc2ce8797028629123cbca31051e0d740108017001e00741108225068e078434086a71fee25fc50e85a506fa03042c7873502a61fac3cb4a4f87620edc522ca4509e1292e94c897f245a271a518ca4f146203444924a458bd217ec3d6874e9037206c15849e78d4a4b42437c86f0b3a350a437c15901e60edc1d889a501ee28fc27881870bd217ec3a780f3124a0ec44d280f7147e21bc2fb85f10bd217ec3d68a4b0cba281c92b8d5090df03cc0108017001e21bc04389a501ee28fc6a0843f0aa229146af89e7074a249409281151d593586463878490df03cc4378d411a8521be4378081134a281c07b8a3f0aa229149f989249abf34ac4d2486f934a357c4378dbc9a570dd46954d5f81e617c42f485fb07620edc15580f7147e1674278874f02b224943d6866d0aa235469f98a449a8728fc07b89a49a830ec41db94c89a7f0dac0a642d986b20b6269ec3b1076e1d242cd84f09a570d34692d46528cd348e2cd84ea9a2f1e1c2d18ff685b30a7418c82d89a270d449d94d01853a0c641c1830c94030dfc85549c386ea4b222ebca011386175a67fc53f1d7533f6498922d2532274a67dc34f26c1175e67987870bad33e6782848f1c7533de140902a99e7055c3da4cf18002342c6c28d89198a3b5c69a4cef8bbe1102500c19113ee0ecc1db89070186438c3ac8a010b761492500c75f1401261649580c1130933a66748a250d262562674c68b0d1a251a403c8071e4d339e2dd852699cb3ca476382011bf533861c290dc879711741e54cdb8c1e55ea43dc20110f5332e00b801d0195327e2478a348323327c0c84cb183ee387a43dc461128d06461d883b30322330c43d871119613326a6d88d699630ec41d981911962330a266cd090999330e7bb84090826103c7bc419190f606443888cc907660ec46618cbb8802101c6e3487b90f632ea664c3b3076254ba0c8c3b107660ffc2f885e9032254c43368dda933b1324157899c832317a42f883ff07660644200840d0cda37320c8c3ff0762371443d8191094d330e6e085cf881a37320c8ccc310f60ec41d981910b9d330e1d883b3032232ec2e7c3b5076e173a65dcdcf07660ec47bd84051f15082e1058eea997316b41bc94ee996b471caa745d58e66285a2e7c5d50b9e1602658c3ff195717c42f4866c90f721ec1d983b1195532be20893e29957370c2008dc890f7103c43d4ca9853a0d848f64c9f87fe326a64ec27b0729326e00b800f010d32660af81610fa9325e1be94e2992b030c94f49c387660ec424f89af8cd611024d2c1871349175e2e885d71fed225648390bf135d21ee1d983b108123dd2427c49b2651201e79f84ff1d45201670a822b03ee3cb2400c6730cee09823f4c6090cbd1f0e1ab868d0b121e523e0c61f0f32447a3dcd14b02b11dd627591dd09d91bee339946b0d611a5601b90868ad7194444344dd8e2a5622261d5912b06360a260cd6d1b2213dc6c044bf9a5a34f427b8d30890b177493844758b7e1eca172c78705c911463c387b287eb35ec1f1c7770efa35f41f18d7286171e2c1a383410db21b7c327825a85db193c37142e5874e1ed210bc4f71a4906f6246882c832f1e2432982fb0ed905fe3c383a50bbe1ee20aec7872559043e36886c518ad02763c385db0e221eca044cca5081235ca03ac9c31946100c64f404b994a102c6b140359aa635cc2008d62805b19bc3738694804f057438c82e50bc245b40cb4001804e00041ff9057021d000601a8027035a350401381ad035634a40b180270112060c0be8627013a00040d68d43005a009c0d8804a805b01d46a6802d23461df46a583f51a89027604e8027035a34fa04ec035004e06b40b1809c821f00d401381ad1a8102763148d4101131e2c3c483b327a1000601381ad0002327201ac027035a000464e8027036200d4025c1ad1a8d00d601380352b02194c0d682171a9d00d62058633004e06b40d580351a5234fc6a682ed009605fc0bc802d200a1b943ba402d805a226c81b92a508ba036406b8cb92202334a025c7890f0e2f8201ac027035a)) (q (ReplayFast.packedGroup 6 0x1f6c44a80dd016e0664a2d41bf837e06442f885e90cda25520dfc005032206d400b918a836b0ed41d88483138e04620c8c005076a0ec4a88819119361c1c4aa41918bae032400287ad076a0ec44a28a110b5616241ab95110d02410a066c5890b8d00161d880cd037e3dfc1d98f8f032206d42f885fb0522073c18e8dd30eda101428b8004852303347ac81bf832217dc2f4927a832317dc2f481910d721eb435a4191819a06d41d983b11f1e3dfc7d2840313e22514007801d016a4462066c1b5032203343d68ce9037d03360c88a4f052203320c8c1b50bae03242e587ad10de123c0c885310aae257c2d585c110fe22047e48fd71dd6409c49e893907060c7414e87bd11d5155e2eb80c90b961eb40da848f032214c44378557144e16ac2e0887f11023f247eb8eeb2a9e409c4da872b0baa2654384c31d053a44122abc5cb0f5a175c06486930b5633f42ab45cb836a32aa0dfc94513e21a3c50541b58bee17a41d9800f076200741ff81b50d6a172c222870f045606bc0df80b510f624d44868f7d1c2e1c24797493591ea386c79981fb12692436301800f003a02d41d986e7144a25640518e111bfa4a246fb487b91ea0ecc1d88f8f1f5a3dfc7d28f032a423cc2387c5cb036a23d4387887b1f4e24344ac86c312952436007801d040202d470b487b8e1e06d447a887b121a0e9c799493591ea0ec47c0800f003a251c23080b51c3524360fc86ed12b121ee38783b30762172c22281b50dce256410081f9074e37f47929137193e3902387c5f70bd206d435a83a51eb1172e0da85d70192172c1d883b3088617dc2f486b507fe003c00e81cd016a152c387484f840207dc79845cb887e14c4007801d016a175c06483a70b9221fc7e78fc90bee17a40da86b50bae032442785cb014628942d58ebd23d626d4486922d12dd172e47a85cb1bfa365406b929f1255213e0da85d7019225642d588239d7a47ac49e8935245a23aa387c8f507623dec7ce8f2d1f3e3854384c60d114d06d6148866b019905761c08326819b23d42fb85e90e2e1eb435c40758bae03242fb85e90f0e01d40ae86b9019a152c6bf40cd819a21ec0aec8f50bae0324066815d00ea06441a0857307620ed424081b50f0e27dc50885890d0225141ab8795119a3f247dd896b05120d1c6658260836b19ac427415d8ae61e1c2fb85e90d66494452140cd80ea06443c385d701921c240ae84a5076a0ec43c385f70bd21c2435985730912026c22e85d70e1e01d406483b7250201e40da8143104613ac4bb85850b8e21fc4428fc90fb6038406d8267130a03343748d5e836b332c1a3834111ea09840da826482bb25140ae8a108e13332c1a3834111ea1c2414482608e131c3c03a81910f0e1c2c38a870919be33544278a151aba33747f0898a9abb251c49a8d5b889e35661bf86d1018a3eda66ec6931fc225ba66ac94513ee3f844b5470f8e221e1c31cc5d70f6505762d595751415033600088f507660ec469a8d6b1b12342c6ad8d850dd618e4387407580ea356400b801d02ba03346ac815d0e220e94668843b1935334600081da891f27c44a286931421033614480cc80eb35642eb8075094a175c064878700ea21bc2fb85e90d7223d46ac853100020d1c1a083b10dca1c2404e871504c2337c50a85a90b8221fc42e8d5d0c72123c6668cd519a233740fc8d829abb000447a83b11aba34346c38d37080618cc0fc8a591b07527449a4cdf91ea0d1c1a082611b12337c69a848f047625d2384c3b31b0635aa03ac3b31ab201d466b87091ad605746c1c715076600046838cd711ea35b41a3834104c234b40fc823b126901d66ac807502ba0edc47a83b50af215cc83e86390762335422e8cdd8dca0004666809d19ba1c3e2018a5880eb0ed41d98d590a6215cc3c385d70192005c1d8870909121c3c51d894b0b5616242e088811fae1f0c51a849b13ee02748c580748e1f0ed41d885730e1212246ac815d076223d42478d5d002e126c3878405231632b2387c0c3120d1c261d988f51ab20d1c1a087870bee17a41d886b30e121c3c24d8261193601d44fb80c512d5356629885730f0e175c06488f507660ed41d88d5909021a046bc8d63199633642478a3b129616ac6b7c58906ae35a646787949ab31e1c2fb85e90d7235dc43dc00f003a02d400083b10456354c43d8cbc992f000411581f91a5d285651d8a150d26252a521c5f70f0e17a435c8a4f1aed28fe1a38a42946335e42478cd891eb23d44ecc0c90baf17742eb48f591ea325c51885871ad22762518c8f50d7a35622abc98b144e257c2ab893091eb16ac64b94010d7a1be43d6886f215a171c1c0837b10fe22047e48fd71ade28fc518893111f2409c7f988f49adf16ac6af4a3190de28c26b4c6bd0b560dd43d38d67aace23926afd21f2aa21e9a518ca310b8d267679a899d1cfd3566a9d8d9d12013546084814c9a87449c16a4ce999362552621cc43110933862d587a0992f50041da83b1192e1be4a884c978e025002644c1f90f952966303803722e929561b98276938f17dc2f489c70d69170e2d485c2949f33a452c895f0d1e289a4bbc9771231292e19683230411291613c86f094870004111407580ea356251fc86f143a28c441185c6946321fc4408fc91fae487ca704a1d80020d1c19d8281044525de4bb8c971485) (q (ReplayFast.packedGroup 6 0x32920bfcd53000208ac3c587870df2065c6528411042a07b435b9025219211741168d7b237a210c7f2903f02fd085620886f9000208ac01b878b0f0e1f2c43a845d0fee1bec3588fe5045a187c81f8d7b02ff1ddc0bf4197832e00041a3857f067615cc3c384832521065e8c580630615038e6a98d7702e6038c318863502ff35f40cb8d1a82e702246ba40e38c1a15cc2bf848100020d1c133833b04461bb40b98403082208ac64b8ca5006e21d43fb87fb1fca22940718461197a44dc66c8141036e346a071c267192e44c40db80e30282346a0b9c00104561bb4306803703f22312044c1b90111043e0fd8cb281131e2c1a383410f0e02240bf810f02e505fe32387050dfa1b6c3da828504b505ce000834706760d043c381cb10de0974111817f1af200041158d1b1aee07e411b86e9160a24cc0b9417f839634ba0b9c66704290226242878701121bf4411410f8e2205fa044c7e702e6073c0e587870af20d1c43784c1068209742be852501121ed408784bf063a0c7c10b44c180020d1c19d82230afa15e42928d37195a3604260860f08122cd225fc4bf0da21b0c5d644bf973e1b1463f4217897e0fa436e8237042e347236ecb6d2ad62d7a087c10f2b362e2a044c0050afa15e4292878b0f121c443318667011217fc4fe89f312d21b44260460f800234340fc8d8882e71f9c68c8d710c7e0004683878b0f0e073c0e58ca31a5a00ac029886f1ad6183c0fc81730fee3f940c9863b045a35b437e86dc90df1c1c411c3a50f691f9e2bc857d00b61cec17e84850a4d1cee3c486450ed518e6034918a878f1e241a08345061e0c3432283c68bf700043c4833b0f0e0d1430c8d431a4d17de257854f09d117c60a684eb09da0114312847107c117a68468fd1264d175e00282270446023483245d586860ce416a45c1800a188c9414557801644b22a0c71d29150a6e7ce8e1508c23dea0decfbb1f963b6a0adc15b0c2a00dc8fd41b5853620a20c8c75f1f1101d62d884ad0b0a170443f8fc910d61e943d08501065e06f2002c9d90a960012010c5bf0f6d00162e4802110fe3f3c0024021a5ae1724010836b0f0e16ac43f8fc923ee1d641ba888b0fa63f3c1ca855725b6099c13d80750baa06442a081b48bab0a741c3834903320c6c163402191161f4c43f8fc906ea23d4010839525b609bc4af94851315155e1ba88f510fe222c7e487d31d7a0e541c892db04de0d3449c8963290a2632002c005120232544f0454182f2279a1e4c381259614ec92343b784e603261bf91ac800b175c064854b000a17221dac54b2ab1003e1c1800e87670c6484843b18b5647aa0aec37f2aed00761c282812045005e7258ef504823d1a002c87f1f9e3f2400288f5002e0074065846700eb01d4489932712e901d664a8fbb11dd008675e89d2801f0c648d9400582ba175c3d685f106ba05742d180050f3a0edc03a85f7003a0ec4010800f03d50ec60ae8d170bae1eb41db83b2804317a42fd83830791003e0ae85a3000a0edc1da83b10912345c2eb87ad11ea005c14290f124720eca002c00502ba345c2d185d70f5a0edc1ae807511ea17dc010800f003a11e40a68ccb02120e9c1cd83b3053a0d2491c81ea876703241d985310b9221fc7e485d5032105762eb80c90c720edca9680050e7615044408fd70fce126ca70952d0a9605742ab897f06ae48247d78a168fcf2514508942b13f515062e385410b5a24622f8c4a500090ede3f385f100ea16747fb800f003a02d498a85d7000a17a42fd83b1076e12842de85510e9e13a23f5c381259517c63f380050bae1eb425243b38be217ec3b683b28fcf00142eb87eb094e1f9c03a859d1fee175c1da83b1076e16f42a8925709d2050c3cc902c8fcf1fac2ce85d7019217dc2f483b507621acc24481430fce3504395853110de495c2e4887f11023f3c7eb88950b12208c3c988eb12960c8c9244895926228ec8e88a4890df00142eb84a68fd700142eb80c90f5a126c44a853110de1faa44ac7ad0b3a17a42fd83b1076e13a4275887b820a1d3a437c5c911023f5c4118931037e28ea411c59d076a0ec41db858906ae553c3ca872b0d024c3427847eb91d625144a583810a924922387c5892a9d0ece1d98021002e048c29585bc8bab03242a585c910fe3f242ea85851d7a26f497588f88bab3af44df45cb874e0e940ed45578186252a28bcebd2152483a247c0c124dd06d675e893c83233af44e64005800a01d42eb80c9036a06444ac87eb0b4a559443f8fc90bae208c0644191800a06d40c885d701920ed41d887ad12be16242d595110d02145c29885c5249a220449e8fd7204e434449c872b0e660a7418c9105129d0a462d08482836b06440da82910a2e175c06480050f5a0ed41d895110d0201d43f585a50a62123a28bc3b3076226ba247c48f1ade28ea247c5c910fe22047e78fd7192a24c42c483570f290a462eb80c9146a152c49581bf870249220dac00500ea1fac00286e5036a026c1d883b50ada12040a181bf045617dc2f486b30522123c3cc87e6891f53441d382790762267478f42918bee17a4359831f05b634f42ba41bf8d02175c064816b2aca22044058279040d06460028075032206d404d81bf128a282c3f585a5120e09e414885d72aca0322148c88505221f6c9cd896a852323d443f88851f9e) (ReplayFast.packedGroup 6 0x41341cb48eb8b4e1ffa462c01900261f2a45ec5ad26ed0e3e1a8838e917749ac45ac8352722302a450c36b0b46040c920489b8b56161446791668b83078412d900b0b82088220bc4ff082d225613a940291170e040ab8bef2aba20d47e78c95181521d635e846690df0dcc51081509093045427a812709ea1dbc29f875f1d75211e8ab8eda8437084410d83488e4b191439283c690871d249969446904719cc32683c68fff16142e2448387a202bc24147fb8186113c95c47e98b7639ea3f3c045263a0f94312879c8a1319d4048845a800b001428447d7800a54323e5c0052a251dce00295548e770014a8a4715800a4e0a389c00529bd1c0e00293468df70014a7846dd800a4d9a31dc00525e918c600293448c5f00148a7460f800a4d52306c005237d181600292d48bff001494145fb800a47e22b9c00523f9130e00292a0898300149324485800a493a240c00520950fd600290ee87d7001445e43e3800a42ea1e3c0050bfd008e0028022876b41a42f6845a8747116c271430f80d2228210ac98112ce25ec052c27b25b900962c485ab2592171419195188007085405280250cb2000c00081d30bba0e9c0ac42e58b1216ac6b4422fa322462c0a64215800600940528659000208540ed80670afe15e42b9857d2316464481942158bba0e9c3b941978b1a47fa0cac03f07bd05fe7e48fba814b0294012800302fe1e242bc857d116a130a0bfd057014905ce2ef8d7a814b009432c80030002075c2bf85790ae615f40528063232246d481940a5800600940b9819502fe1c0c38686e51a2a00040cb8d0d1a16333430180a4832f334c30480a51a9505fe38a8edf007e432c1a0834502fd06560018001021e00920b9c02500060b940b9417f861a130c2bc857d0116347a0b9c001021f19640e940898f1215cc3c3857d0e9e1aec31284ea80571aec88e84ea804b00ac012871305c9009601580250111038e002950127d502263c380030112199c04ec7b502ae1eca044c00500021e2c3c495010bfe016e32481d0809f00046828d4d055e33aa025c617009d00d6000810f1a0632dc1008d34804b00ac0dd8024805f2b541ab8a64804b1e1c04480250dfa33ca012c0890bbe0094001804b00b60d141a0830f0e76047c7648065068e0cec000802f04421e2c2bf85730f0e0974067809d0bd6013c24390bd006a240c4b481bd13e5027600283470afe02642bc85730afa008c01d90328113001401280030096016c1a28341061e3b243228759005e1e2c1a3857f0f1215cc3c387b30dfa1c1c388825d090e42f401a80890cce17fa044c787140628344b485890769016e03285790afa016c83885250252002c043404b80ca00bc2bf85730afa02742ee93e10bf615743838487217a13c40dd80e7078e048a012c0030af20d041a2857d004a45740dd830d00b6465c2974025800615e41a083450afa009402d873b061a415c2934025837615f42bc8529004a000c3c3804b00c6021c01f80890e225622044c0352285012e2bc857d0a52000c025404f8e0e1aca017c57906820d142be80390376021c034806500c60c34017852700b6012e1a08345061a33d41a3834104b6353c6698d451a52345427d8235252d00be2bc915d0bba016c92c402b9a8e000e00183a50bbe1dca001c001000605cc01586090c0605fc681929d1a1500ae0448003005e012c0b981951a360b84000819701c6226c44c87f9219a0e94027802b1a21013e000808b0ede13d445d8d07005700ac02740e38c6a1e1c071865e832f1d840cac08902e6012c001802f032e00043c382151a6e343469083a30c6a014c0ca8fe50f6a226437287e8842b02240b9804b000600041178053042a08aa117c02f1a35085631781951fca22643c387e901c71b944248d2e811332940018088814b090402c83ea81130724697404b8112000c0258d33090a038a025c00300960294697404b9a5e07240258215045e3292025c3f5009508563c487870c4a56620cbcd2f0f0e0e8c38187b482ff000430486051a1d038e6ba80a5839232942098d72805f000c0d98d2e800702243c5878704ce038c0bf8197007e0854310918711ba1acc22e86f9036e32f40008d79045635d468d8fbd0ff61f5c3fb8fe503ee00bc31d800301490c2e87194e6842b038c0cb826702fe0d1c1a0830b00ce018c68d825b19b208d410a83cb95fa030c52d430b81c645f40cbc0e3011200040cb830b079608ac6ba804b07c6226c3fc8875005632921f1cd771ac61bb431987e887970c2c133817f0f161e1c31091870d661ae437c8d75000a0f2c372826700021e240258943166649940ea862d033a1fa457c889b0da21fe47de8cc687970004115430b80020c2c8c3822b03ee32f2185c2670429085e32782570dc5065e0448196842b325c6bb419784ce000482b81d4821f00040cb810f1a15065e0fc81f7198905fe0008347067608848c38a3e81c702246ba80e304ce00043c587870456354c01b861502fe35e431786eb032e08548d18a591136117481b87f90d721a540ba861f097a31746bd421584ce0004115817f1af2065c6a991b90822329403482151f7a462c65e4215800208ac30a80370f161e243c387ff108e0f8c6bd861f0e9a1ae425e83ca832f00041158d53006e099c1a3833b03da088443a87f91136468c8dc84110c72)))) (q (q (ReplayFast.packedGroup 6 0x5a40b1836305ba1caca0344d58d660d44094842d047e05a40b184d5127609d441f8395136620d441b88391f923f5c3e7836305ba1cac9d687910f0a162434089850cb2061c24e871727ee23da26ac42d12621acc1a893b310721f3c41b8fd7106a3f3c094842d047e0594006801502d2058c1b182dd0e564eb43c087850abe16243b18659217e061c0ea8087123a15544784129885a17ac2fe816902c604a448089350f56135249ac42d025205cc11f85f90be6059400a801b12621e1c1b2900f0db2032c12f8388926317ac2fe816902c613563a684d490fb151c4a6477186c655b2094c42d120210b40b48163025213561b182dc825314c411f85f3002a007c2fe812909aa1db4091894489ab14fc2a689fc825310b43a485910a6208fc2fc85f3001a006c4788931025215ec26a9315016a1264a88804b208904a63598275047e007c2168015025217cc2fe877107fe1d240b98165001a058c00d84eb226a49a405a950b19ca24d40518df51bce21f470249318a7e2542478c5910be605942fe816311e2495a359c23f0d6523c6934876d0fd11ace0b989ad253223f2216c23f085a05cc190423f885a05cc2f585fd063623c449f898f12d2251c4f6874f0e6a08fc9bc8966847f251c1a985f90bd605940b3816902c609ac0ef8ef31d9e34e469d8349029205144bf89311d06431c35986f9055a23347a2823f105125a61c388fd12ce06f44ee493192fe3d02478c42d063623c22e1c54b0b12170a495c5b5201123c6478896921e523c62f585fd1256251c095874f11e20dcc1c6883512f624c24c6c0c11c9125ee0b98947025617ac2fe874f11e20dcc1c688351f9e0564006801b131a050c05a8149201e15f469d85dd233625ea4c6c373262e26641b9931702c628dc39a897f1ee523c64a3816702d2058c47488f1125a1cd41ca8d3b106e0d247eb814912fe431a495c36d12564b6c41a8fcf070e0db44c688ed262e25c24c6cfe1264e243a34acfc128cd10b64c6950128ea05cc0b2800d002a058c043866b087e10dc21689531e1a3c3c7618eed1e26185432080610a8e14fc8518694931b5404006801522fd255e2d18d3e92a7255c4f48279127d24f678d8ec3055e39f20b9c39b02e524de39a89929207126c98c41739206000c49b8157131a15e43c3857d02e625ec4bb85890e6a23c42a585ab27e617144cf887f0aa24ba20b9c173131a17ac2fe89030f0e1d3c2fc81631a1e34ec0fc83a51b16012ca3a49379206055c3c38a51125a152c1c09249146d05ce4c685eb0bfa240c3c3874f127a05cc4c689030f0e256c001893712a61ecc2c485ab0cd6409ca3a88cd063a3f24775893a931b240c19d878702d2058c18f82d5020a4fc24c5c761139d26164e7868d139125fe4bf820103f63b3a4bfcdf303f2380a4bdc97b13521ce4520497b8e6a1ccc4cd41f79daa3c5c0fb8e0a92ef268439a8a5092eb20d42dd94ce92df005400f812492d71ac4a99495784ea09ec4ab495f82ca059c00a801b28fa032c132838712be23da4b4c38726f1258e060898092bf272406889b892b301e409a4955a26a050c860494f8b720dcc1a6816502ce5574a1088b5106a273c4c3838728c123661ba88d922cd252ea26931692934c5c4dc48d991b21f4caae49478f0e0dac80749198f0e0dac4898919201d25162f9801520d214aa4a1c5b9116924f649b873512b524e6a308834926b286496e89d4858b0b141ca493186e63f3c98b894892570e1c474893321e60304a044919870e0a4a489c38312070d7480748a7870e0784130836706920a8c15285c1014e02b401147038c8e4692339c199212118169d494f91b3603646f040b1914e0e147f892c512260e144538359201e240c10e82db0c3e02c434c86048163240c489821d05b61e6423a80b08bff09842ff825a8163244c48180b10ce608749c94673870a229c9628ff081630e144538ff1258a244c1c281e106b2229c4819373043a0b6c30f8673015602c434f87030c1a18c4a05930a8ce7240c489821d05b6187c48c8385114e07849b986b10ce602b430649198f62061a489c1e11ff9243635787b2920707844538359070a240c9ac83489207078448181791f8d241e65d8dc09207240c1c281e10082229c9b9860d0df2406a481c385114e07841ac932b00824dcc306821d0ce618c41f59416914f055c1ac834500020b540a187870f660d641a2800105aa0b5c3c48787114e00ec083874d2a4a076a453c359068a000416a80fb06b20d1400082d70f121e1c45393150e99229e1c28359068a00041a3857f0bd65494668940b004602640e9825700060ffc1a2800105aa0b5c3c48787020a1d3430086252a4a187c38b8cf125f210ec45389018a96061a453cd311982355c4538d8091f34a6c0a848f58b220f3481e85550af613aa477c6af115522ee2c6882a916b0dcc137931f26ed222e0f491ba909323bc0c28158908742ccab24185955617740c28849182d061645d8c1f0b2e222c5dd8185182204144219314830b23bc5f7888b17762aac1b988b51176307c2a388ef17de0dac55583730bba27241ca92db04ce09bc5908b7502f207840c28fc70442050c05388f50e560b743b9833d03364ed247ac5df0f323e82445c88b155522ee4778bef06a22aac1b988ba91df2aac0ab8c1b18161e5c64a4397992a) (ReplayFast.packedGroup 6 0x1b8441a88371f923f5c869887c86df0c7c1b788fc92a705cc094816727a5231e0b3817302523ff40a188c68faf05cc09487d7128705cc2fc85eb06ce02cc4b547d782e604a40b381630fad24fe39a898e921f1a44447417382e60a1c48749338b5a55d2487c3a7002e1ed2476c0c30b6e0b120b9c3a7002e05cc3da48e986ce403a0b9c28d02e508a605986a7045105ce1d3801702e624fc474895a82e7005c133890f12ce23b42dc81730589243e48789ed125a53cc4a1490f92663f842f4890e92673f844ee48e9926617a447449518b5a22d24a6c5b71169251e2db80c3191524c67e48fcf0b7224c40a84945852e1f5249dc351266a0e4a114c16702c60d9c11449359f9e3f24a248931a3c647d2493c4af0a9e14a2490c5bb251924760be94189233167c3ce491391561a04aab403d83b200f40e94305860a0bfc1a449098f3245ba481c2a3244523de141900a91e312649d148c586d654fa437c5d90872156a427ce87025a36ea3f4c38706860a942ff476b909e37f2392c5991205086e000821a890716842414615869a4d82301c409197500b6301802c8c1f05a439245f78a9e1fa2284c00b11890ece1c183b286f316442fb43098b3e55820bbc61502ed0aee30c911e82cb0cfc0b2423b88e6142211cc33b147d08ce34f930e843f0004681421586f2529a0c2c001057505961a3860e809f0a94394401f86e64b6a00dc54b249100560f094a0801b06140b381690036003400a839b0d4900561ad82672a661a040b38163044202cc10f8015130e25844b683550b1e1e5446b886902ae3e1c4be4015802a244c2f581650bfa055c0a194910e9e013c00f892112ee0304671404f846608e4667401f8bd617f43a785f90d62013c00f8992809f059411d401f863a013a00ac5f90bd61ac40b28015003e055c0919491042a0c244d989c506fe08ea184c5f90bd61ac40b2837706122424490823b8b0e08ea184c11302ca03049c282371c5908564c3896d12ca08544be88ed0b1e32e210fc26702ce058c1ad822102860e94463400d830a099c00683672a65003600d8185001a087c137830913011a963c39498843f1a0435286a7043e09bc4b6421f86ea09bc4c383510b1e4982006c01b030a17e42f5896710de087c00b89ed01662754358800d201e1dac36889dc8ed71be43858d78801b099c00680150ed6021c335947512ce163c47e8389264e0c6c3f68fb9131d08ee856823704761c2c71d486f830a059c0b182670faf0d9c110401b802e06142fc85eb02ca059c00a81630036099c1b39533044202cc35886f90196097a3b5c16502c61c1c0ea46e1925a242447b8d130b1e4dd441b46958b1e52ca20fc86f24d50e6694f823b243d0dbe18d894484e309c4370922082e705cc06280c311d905ce4b880c1121d005e3c3817306d2403c1cd8016861309ec139896682e7251c00b839902e506161338128802f05643d58931128e005c1c38309030a4a64493430986da09ec1ca88351f9e3f2449d895f2532243a10ac8ed0226259200bc931128e0db4184827b072a20d47e480170eb247d490988ec802f24c41c5894706da0c241c48165002e08541894309924e26042dc8963043309bc162421584f60e5441a8fc91f9e042c8ed9449121d005e4a3893107160e2418d894706da24c410a80170bd617f43a982190aaa153c8ae4215871616942dd821504de0e5441a8fcf1f9247ac4784219802e17ac2fe8753128e24c41c5838905ea4524498838b128e085400b83890bf217cc36d82190f3224c4137839510761f6c41a8fcf128e0db41b5816702c608a4a9985df0136072c4789479221a030429f891c84332464094401792620e2c4a3836d06d61654006801f0f3a1a0400b826705261abc10c85d10bba05341c489510612107c49a8395021220d441d8fcf11660dbc47886c50de10dbe1b5859506de17da20fc5f90be617ac0b2800d003e17f40b4816305ae0c4c084896f0bee107c3f443098bf217cc2f5800d003e17f40b481630ed60bdc18482d7021217dc8e7841f8fae0c3c20f950e802f17e42f986db12620dac4a3816502d2058c4a69491002e1d6417b82d712a623b44b091f5069a1a524a9c26f27fa38fa00bd491126217e42f986db02ca17744a8826f002e254c49389632811254e3628f450ef23cea4a8c8ed130203444b8494d92620e2c1c4894692631ebc3d5894706da23f494c8931070e26b24a4c2cd0641251694c89ac92774c5c3418926926b0c6c1c4493192ce27a49e588fc922b22f406083c49203030416248f1924e4b2c52348c782d2058c1b082d490fb262c8fa4673863619ca437c8351f9e3f242164843a06a556a3b1c5ad217d1ace2a5924c89ab14fc3b18780885b4a7c953921e819b16b4066436f82ce1e1c4a384d72236554a11fc24104763bba094c23f085a1acc09480f3020a0dbc49d887d11d2044c2dc886e86df041426a827510860dbc41a8fc90be617f43b6876123ea24542ee85471e7d210e47b837325b620d47e7894889ab061c08284d504ea24ec4a6887d2a4513564218186825313543c3842d06ca403c1b686b3047e04a449d92db106a3f3c4a488f682531354216836502d2058c16e872b02521acc0b988c70ec220fa463c9530f56056241fc781118e0e5226ac6b3047e13544e7895b06de20e43e7842d0252)) (q (ReplayFast.packedGroup 6 0x26ea497c92f070225ba4c0c049213a479446247ff87f20562266c3a9075e161426687fe92ff06840b14977895e16744bb8749288e041498a918709e1218e1fc892307f20e044318a2e92171eb4526890b145d25f698e88c48a070d3439c8503072125ee4ab85a3265a23124bbc5a3095e1d2408289678aa213b24b1c3af075a04fc2d6915290c3218424b493787560eb42d48492918f5374a6b487987f216242c78a1e8feb066449845018fea1402421c5891086409a3fac3ab10f21fd446348738ebe1e023fad03111061722280c5b107f20ebc1d5875f0a0221cc3fa87eb12451f9e1b585a30fce255c024914507ca188446248b7869a22da47fc8ff1aca10d465048ff883a1084653487990f20cbc49b4879875e0eac1d685b10ebe21e2436c3a9075e258a1fcc15707f223fc4ef838110c5216e09083128a07216c26843f990da0fe4281896713e921b62ee850307f228241fc850306ea21b44ff85bb0f56283c1a89001072227e441a84af25d224121fcc5dd0a9a020428185df07f1249e2dd892687f30ea41d583f892eb000c2c043f99b9e3e2c85c8f7a87ef0fe41fb85e3000e0f824b8c3e106f11f163e291c92ad925be4978a3910c7030c431496d8b7220b24b5c08103dd25a63e98c9c92bb1a0439588c491af0e549a6916a916f03dc0f74833906622da436c53f12b9140e46b850310da24bc48889670f5624a24b3c37512150f561ea925692cb072c0e4844a92bb0dd449bc3af075616c43af932123ad21b643685310aaa235c4b28503122d242e8ed886111e921b643688d711e70dd41a88d2490db140c48f88d706ea21b446b85032002245a436c8d706ea0d44479858f072220dc7eb84af11ae0d44281890b10da44d2479c8d706ea0d442818391106e3f5c3c9872b1fb2409c08288f291f31cac3ca86812685235e0ab88d691eb16d41d583ad0d86124246bc50311fd218e1d583ad0b6e41840a9483d8d022312281c83d0f561ebc1c083ad0a06030c43189eb037a4c5c87189831f9e1d643b08835139651dc1c38673134d218e3618fb68a0720f43d58a3327b625cc3d789df04f6140c46b85b9070217742e893f3072a28b441a82c525d23f3c7e480b70af612dc0a891f5271e120c08587592712008a281c83d0f56140c43148d7907a1eac281849910c7284c0688a228a0720f43d585b907560eb446b85030926218c3fa929e91af030c281ca33107a177428187af13bd140e13d88d70b1628a4281839512ea28b246bc5b9027e0ebc1d6882d274920f641e8a39107a235c4f787b101a2295a46bc83d07020e2c46b8fcf0fe620d4472955d243e26ac35e8a390d8606f452b898925320e5493589d104ce0d3c1c3895d126e078489248d7907a0e0498b8a38907b16e441e4871820a3f6241ec1571079140e1d5853f10e2140a41ec83d12ce0dcc1a888f9027e25a446b858f075a0ebc45d8fd706e6042c08a85b3106a3f3c98b8fc90bba28a41a888f510da28b24b4c8370b65259e09f83af075a259c7eb88bb11ae278c2c7810513ae26441aa886d27e62792436c3cd06f21cac0a187910d0244a241ec13f075e0eb441e838110da20ac4b3c7ed192a277a436c5970bba163c2c689d713c621b49b688cd2976279241ec83d027e0ebc1d6882d124320d42d9483d8b1a20f42d98921106920f62c7859706e6177441e87f302a24b2c08585b3106a3f2447a936d262e28b241ec83d0b6525061b988f890db278c43689d709320f3489a80b309de15ec4a0872b26c60d5c9ad49219f9e325451448f5943624848fb486d93c623d44eb45b386a249aa281c13f075e0eb42d9853f105621b4281496587520ebc399858d21b64b02438c8c710e2557a4b1c7330b1a132a281c3af0756045428144d386b2439a268c4d10ac2134a4b0c961018a030456e49619746030c542495f828652d4084495b851a05f433381da92a70c6c8f448f783c20cdc151822311ee010c011494f8332107a4a1c2f905f648fa1cccfcf1f920e6249fc73b0ac6356249bc1e106c20a0c11080011fe24d6484b492da2c24e7247ec28d02f24f32474c58f1f0d235e1d683af1055231e2b0855f0ebe1402453c69b02c5065e2a19167032e235c2b28869241d221e2ca879c8ed738643b5487d8c8a0bf48d5482384fe1bfa3ebc387050a0c74917477387060a1496f923103320d0c3ac943904b91cee1bf86d121591c8e2c38f868e2713ec27b8ea68dc3061c5e446dd83ce026231dc33d202117f67538eb109ee3aaa02cc23500b2063a2fdc61f0cea058a006c00d104517e600688a68baf00342eb456b801a15aa002c00d000917ce00687728bd7003439d4573801a1c4a261c00d0e45130600686dc838300340e04485801a18ea240c00d0bf50f8e0068572878f0034261436f801a1302114c00d090905ce006848082d300344434167801a0f8a0b1c00d078d008e006802282531c942bd9134802f04bc0998da6801b05cc0b1816702520d9c1109533001a005c4a18707257a51d2006c01702ae17ac2fe81690e9e00340b981290bf217cc11489ed127e34ec78d832111d223f41c38967298a2632114c1690fae05cc0948367045254cc340836f001a4bfca5990d30b1e24da1b7c92d129e26a20b4c7d7001a05cc094816702d2058c7e383610d021a9c463831b12a60b74395836f072a) (q (ReplayFast.packedGroup 6 0x52141ba801506a2263c1c9883512433f247e7837506e22614477c68315b1229624e815b114a0a0c0f088ef13222482477c35115b216d4477900929362a9a4c8cfcf130a0e1c83148a586ea0d44452898f84f62baca109489109122961a88393106a20dc7e78fd706e248646309317159d0dc663f931715d5056e24e837102fe056a417c8a5105d037e04080de82b717a456c40d381a6056a013c0d3004d2636069919e8f93034c3e4482f81a620ba42ac0d310a9178606985e09063034c41847c781a61f1a1b8c37106a22a045cf89a5262d0dc61b983711501262e64a8b46931319743c14987874a39524c2d3b7192a301a4c1d377217e2dc24c0c1df04d6082224ec1b502ae12724bec0c101862e7a4b9d29f048b091406d43c5878a4a7a24ec1b5156e25b44be89731872260455b838118724c5c3f988e50fda3f5c00a8b2d06ae127490f91f50d7a1d847d78beb188215541e68387050e19ac91e819904ba4114225844121c2079c1f98085004526061c093170fe21f6c3f68fd70186005459683570b72309c04092cd01b607ec04d87950f22163462093150e6a2f0a268c0f3077213424bec96d12e62adc1c08c310b1e30e40618ddd262e438c59687ed06ce0a0c7eb8761204e2f0c43c8bea92e72adc5c081bd187125b66238ab701a230e24b3cf9d12123e82489c759289d05fe1a8837104de0e340bf8834921f1a9c059935e802b0a0c00a48f981664e62474c09b262922a61e6855b2a8906d60da8158911f078414190628e7723e43c9460b81a60d5c1c085890b8e42b443f88811f9e3f247eb8c9523ea553c3ca87190c6e182c342888e8b87030c64043999f9247d43ac8fcf2892042c18981a50f7a0a8c280432781820df4121c54b064d06d60da8243191e2ba41cc8c8d01a231f21ccc18717ba2ba41478399175607841c2801518da163c1d6d063219d0e664878ae8848706d41d68243050207841c288a90732418c43f85c28733078414085ab15d6170c43f88811f923f5c39d832306aa1e9454a80b106320e6239dd21912262b3a121c2430b12123c2e1887f1f9e4c9c64a8b9e8b8716247c3448f9502057457543ad836a0a3c39d81e1070a00544b383ad20c621fc47485c318c10eb62d58acf11d221fc7e483ad1dd62a9a1d6c28f075a123a4b3c28f002a0e140f08aed18e2418c43f87228e77258c39d896d12e63f3c4b34973a64e4edc5b8496d8b12033443f88811f9e3f247eb9327289247d4813810b0eb2003c5b0473b92c61624540873b15b1258e5768baf037a32020dac1b515d2258c91692991829258e5748bab121f06f463e41b5836a1eca454caed19220344640424395da2ebc9ed8c90836b0e9c0da41f1870204fc99380c103be438c3ac8c92836b034c0f8822d0dca25cc1218381036a049c4b6896f0b120d5c82c81131382152c92490ab25920b943ad875d0d0a243a0dac381027e0e1411686e505c2258c4be858906ae152c066924926ba42ac96482e510fe2204086875b0eba1a148318fd70da6077481381b5115125f61c0854b249232024b1cb5312c6033418c8979a7f621fa4b9c6e5048648b44b6896f2532034c1ab8589070227042a5832721564b2492482e50c6e1d6c342869122f622a48a3496fa53230624b6d2991639258e5a98b13113b162444e80cc848716ac5768a6b091e152c2c48357063e1714926891f11022a9c5708fd7053a4414395870e83e307c45408baf0a964a641c08589019a4d749648b711102042c3ac8fd7001e409c5b041f183e2090c093876f074a3a7c78e8399264e044c7e7896718310e663b08aa684870dfc1cc81df03e20e944b1932701821fc48718e3f101e1d6444993a70485258e0f88d2907060dfc1cc85ab15da123c2a5922506ae134c7898acf05ca4cec2ac855b0d021c92247caed152a152c2c488ce87332d4c2a5848f14d507c60698963027e0e041cc8979175e2c04066854b0b120d5c43f888126ba42ac96482e51fae043431b875b0d0a07c43489027106220a494c87be873309ac1cc8b5312cf21fc066496394d609ac540494b8dbe3d9249bc00f2a920eca497d18709dd23de24088f692534f0c85f492383c2521437f86bd016e1252134c375069e3eec1348fc2919f233c813491f9f5e40d4907490b853a0c6c9a548ef86a23bac7e093b290f307841c38ff3276a4cac11c81a709011ede0f0827f11dd0fe607e9134875f0cfc3de43ad863202c21d4c4b5269d0ca6048802281a70fe40ac83f90652248c0698a530702242a069c32907f2248c19483f901a61e343db854d140a151c51e87b307520e940c389a3075a21e424d83cd1e910eb6867813f075e0eb44b6491781e6255a488c5f10b0124161b9894a91ff417c24b486d83ca078c46847f584ee1fd441a4863a09e255a3ffc36b1302490c4be89568a0302a40578022882b186430b88c4875713a493183e08653152c069c50110c61ffc48f85890b560ebc1d6896322a6162419485c511023f5c3c9872b110a214c432887f10ba0ea41d580d3082a2414266886d122d13362ce84af12cd034e1d483ab01e613340a18415122e24142a88d55197e23fc48880d3126d247e48f858912c523d613a90b48fff218c3ff892f12de172443f885d0f5a24a447a891092df1eb41c085ab249228cc2e493db10fe25cc7e790bf245a) (ReplayFast.packedGroup 6 0x62c059820f2aca0d2443f88831f9e3f243e78213117a418c5d6921f0a961bac3c242138b561b34aa583710ee60a8c1d0415b82ae04041af8213057e1b3c9168d6702b50afe1af82bf04271b34a0c88a481bb055c08080bb118a1cac1cd895701360d7c3c3821302d6010c313818b0166083cab2834910fe220444282951f9e3f2440f87db01c2037405b8371122a0e64411892087332d8415b812d28910dc624788232a95084e0ab8101074a084a15fc15702020e941cd835f0166088ca0c9565068612fc3de887e8427152c7888f130ab610e4977408f813e028405f80e902ae040405d83a50736255ca23855906e2172443f8fcf1f92084c1a1808f0baa453410780b51e261b3c452839902b5084e3c384d3057d04060c38ae911de48b440240bb8f321a044ab809b042602ec95d956510fe3f2408086cf114a48b40ad4101910a1f6c2d583a5020211ac070807903a2066443f88851f9e1f6c45990bf01c2305c03c86f50cb2172a235c93d152904063488915127a2d8205dc15712ae0e943cc821308d60e6c7ed82d902021b3c05d41018686040205dc76f0d02026c34884bf122a11e405d8f3688d71a0404d855906e2172443f88811f92202c263846b1e261b3c0cc922d105e12ea263c2db05b205ac28b954b02b6081a109c7990d020e941cd895702ae0d7c05986ab0d3a0874109956505b621fc2638691097e264c0b18381034224c2263c6a5125e0a8c49040e9874e028205fc0a1074a0e9c05f8143013e03a43cc8cf724aa131c0cc81d103a6448c8529230898f03a404f80a102ae050c05f8385074e0e943cc90a119ee49541af84c71236139c39f87450f0e4adc40283490c5e079c0ce817303a2020c031923b1225246e1b8891b12c62012263c78705860d248b481e7098d258e28b85c910fe3f24aa5815b29c9131e2d185eb098206740e881d300c6190c12f40e981420e941d380bf070a050c0ab809f06be2314074931501fa040c49794cb12c606640e89123061a48c41a182a5098e09724b1d315100a152c2e4887f1f9e3f2415fc9852a95056e15f815b23e924be0f08921290a208c4c983a1098e48c2490c8050203559443f8fc920c6552a074c09f01420e941d380bf070a055c1af810101d211ac48dc199123607640e88415008e062a48dd1230076486c186446b86e21564235880597ba2ba410a8c1488d7172428b887f1f92552c78982bf84f21f248fa40e983c2257c07486a4820302840ab83710ab2027c4628681074a0e9c05f838502860d7c3c3818701f60404058846b057e0d240f387cb0336246c2e4887f110a12ec459880492374b7ca7b80651b2d20163b7851704f23d9c37a44bb9f923f3c2168aea88d70284058809f118a168c1af878705ae0a8414e84bb0b7a160423588050a2d11ae23584a4897f16ac2478797130502fe0508157013e02fc067891b097e1b7c47783a71c8e1b3c6d790a10a96399a48dc0cf017e02840ab84a5097e1b7c731448f959e161c24749138952152c2ad89019c2a3cb406a8e6091df32345d593db15d11a462d58aeb076e2a021b8c54b190d028604f81590f5623bc04f80a112da2bac63f837306e23f3c41a80c30b6e4b6c5a887b70d220b12477c96d04f60dd41ca88351f9e3f24490899111de1af425f9409289247d405b810b12251b261b58daf01661abc2ef9244814324040508c7f18de113c6ac8aeb175a030ca0490e30d9252243e440a1814231840688ace814324041ba827b072a20d47e4868311de28ac050485581860b123e3c1a52025196ea238749262a04142ee892e814316e41ca9409106a20ec05e80b91f9e3f243ed88b328921e9c8fa865b021a1b0435f875b10aa1f1c03f80a101c124066238c31156e30e406185b7192a1b0ca5e45038a8e03dc28144b384de24020b7c0ad004505b60b6816f0b850fe625983f88413028c347820891af1aac34e816290df21bca4346878e7203dca5c465b8cb61a1c37a48a595d620be13c8a6a90231d845f546cb870e4842364c6cb0d911f263b08c168d9f1b3c5d6827916011b3e139826b16a11b36540827315d51b2e13a8279188d1b26596827b16a11a463488b8104f62eb2348c26f04e6311a2f0c6cf0d9620bc8984517969e2c742d585168b871f1c42a41b58b12171c81a920882b71d8458e4129851a525205fc97d252902ee3b08cec813f027c05d8c4915da02fc13a826f16a62ebca44896e817f027c05d8c4915da027c2e194088177027c5768963245a25ba04fc995114a056c24e81b506ea262c13a8811106a3f3c4c886bd131e0dc404f929f130a02dc91e409f86a209d440888371fae3ebc41a88390fca20ec3ed880b1f92246c56c8ae10b6a3efc36486cd23ee2a9c3ad89990d021a442f0809f15864d7c2aa81430251027e13a808101be235c9df80e1017e02ec072809f0f9126661a88faf15c2434c7b9872b152a0d8c0829315053a026c97982dc931f0e2c37287b493170d444c7899b106a3f3c4c54995914a056c24e8995133620d47e7899893370dd4a01955d04ea2c4c4858a6a9333262c9998c61192a2b3a4c5c98b14d526561a8898f26662ff4a108ace931f2c74a108a6a914b12740ad898f114926467e487a7243e16d456c498f86a200541ba898f072620d47e78fc913221af41b8921f11dd264e3c490929323)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ecc36f86af28de08cc4d9842b0ece1da40b18669086910a614586af28de36bc1cd80b326f602ec4c182252496274c0be88fc8847137410685bf084610a424d843b084e020c042862726f603ec8278a168853108c26e820d225616fc14580b3094e1a9ca37939d010e004c9bd442389ba08344de849b13e644ac14585bf01662714217842308724b843d98daf0b3e1abc81694530aee10a449049c5a2561374059828b0d2126f626e912b051616fc059855d0d23152c6cb44dd841a44ac4f985bf0d220e6c145835b09ba128421d8083010a2864252870b143e08941a183f5035e047c18644dd87360a2c1ad84a50f5a1c2c388895b047212ec0ec81a1033e0c1450c84dd133f0d0c0f2831111fb1d9c0b1404f896a013a348c20d0b7e267c348843b0ab91a4689589f3041a1a44388870b0f5a23f49ce8143135523f663586bb0a9623f47d98a02933f44ac34887ad18d6083438889f3051616fc2e581d925c247147608c4b0a6227c42e4489b8352149a348c5bf094a0832214c9bd12ad083689585bf142610a4106442b862610ac188443582fa172a215c2a3033e189a214c28b0aba02cc302843502321a9c1458605086a243408c43b188521a421ccd057141d0836509912b073627cc145835b0b7e15741d8866b041a0e642158a2b0106286444d87670ed2120411394710e2d226e1898311035e267a215c3f1085615ce50c860487330a2c1ad85150242047c5158a19010a0fd47fe895f26de2732106ca130b7e15741d8866b22561eb429889f305160d6c44d88fd0ae6050c3488a2b010605bc8f9807918d617244e28883041a1f944d3839901ee04f2348c42b2a6d15ce2df855d0a6218142158083010a1a442b981e31ff91a4663586910a5e16942e289f1910227145018fd7041a269c3b09227155923f6635875911fa280a44dca130b7e157489583b10cd6145451587ad0a6227cc041810b18d60d6c82793ed23e627144f8820d134e493444d8aac8763284c2df855d144e0ec450c819f0242020c1f880768763289c04d8a130b7e157429889f322560d6c51481430b9221fc4428fc90fb6276403c80830c5e036c0b7896123e609cc5ca8a2314420ec407b83989453289c5098a29225528aea9e85ca94534f840a5850b014e0a2c1ad84750476116c0f292c31305289e509912b0516181403c853108ea255c512c0f314471724a08888294430c9c4e44a1fa6d6089c4c991c51375286e1f8819f00ed1ba63748f9e943305bc0a18903823e240a50bc52b0f66514c6d74a1581661812509c9f30a963d52508d0551341283e4d0864703b1013e3b3804e934307644d081d0941b07640e8861d23310ec61d88b5f23de269a4f8c5c911023f5c4f8820d1526409c5734a0b86f62a8a015c02b09d9282620790c4940b14ac25a9018940755644e249ed818227b24ffcdcf1c2a036479649a393463cf24fed0710a4927ee036806303b127e694f8a8493ef271c54249f58bc645024f9c3a5225527c653f8cb916dd27be87f89ef1f4a1bac7d649ef8dd21bb47d349ed81862e924f5c17926a63ff24f4cec121fa14aa422c0631089279e0628ad6938b172443f8fcf138a16b485f8b5916de065c5bb49c5938a29fa106c5ad041a22f24f2d16907d5278e09989e19cfe035c71349df83ca008c22c89cc93bb18144ecc14327d1275e7488dcf025a3ada36dd25f0db5275611386230441274e08489b328d11a7e4c9869e93a341449c049cf8afa52341a449cd804605bc04c49cb8b12161c5cd49c98b5a171c43f8fcf217e0e5c5b649c7927e2b724e2ca87032e29ca4e0d38102c50c1608f83f5060904a63338128937f104c2068dc2937b004c82749bb8e16198424049a59376269455949bb8186031453b49b9888200fc22444e78452139a4dac56f25f926ce090811f0c4d26be0f28162935b1b7c11949ab86c24c124d4c4af0a4a01cc8a445eb8b3e17aa4d3ca91127e29ca4d2c0c116f9268e74084c91e41268630e866c933f0d0c9b5499d807e237238fc7530e3e1492313c6270156008a4cdc4490886186c1f2499981661abc08c499586e655724c8c227044a011c1fa498f8182030c5ce498b91ae402a4c2cea9025e3a124c1c69d210623124bec679291d25be13d826f150925b6090811f0045258e5d280c3150d24f621c81d89263089411381ad20ed24be6228bc70e662f02490c52f0a5649642bd93488d5b0d9c1a4938103c21b8a34fc6ad0d3e058a313c6270045246e00a80ce922b1da43b390ec9227115c0b948ef83c209fc11048a58ed2195a447d23f0cfd20be39984ce900b0fbc33284408d9f00049eb44dd89ba1c2c113440ba2ee32bc2058f748d9b0dd41bf8b688d2315bc25b8d50832f03dc0cb462f988617221dac3b50b01189e1fa9078891f078413f848e8bab00ec4ab45178212008c053895689cf12d439444c7803212dc46844bf8212255a25dc0ad02f60892247c367278911ae75e8c0c873329fc1b8c93f15ad05be053816e85b70e1c44742bf85461a92109c45b0bea17b43b6415b83c20a0c11041018b0a161c56640e980de008a06ecd67076102fe0bc85d523a60b6a05dc1791ffa08943cc9352811f027c04787ad0141004e00980070211023e050809f02ae04041d2839b01d202fc4ab835f0f0e02ec462872b011e03740ad80430c4e) (ReplayFast.packedGroup 6 0x1544888460fa5ce41a420584e90a62172443f8fcf1f92183c348901723b51a465f99299157d183e4248ac726ca315a125c05b22560a041d280b10b7e183c12590e10552407437c86fd19ee193e4fd90f0849716fc895805b0502183c1d281e106b6281ca5f824b0df21c0467b822302861a42125ca070c9e0a0430794bf016207841ad87b3094a407412588d704461a460d793e88c4f1e6c34e88d08c1f0e140f086a50c1e1b5c3d9460f870a07841ad916906921b6437c8a1c8af30e940b781a510b515de353890c8ae70a940d388f68adb1ce457344e185e6270226fc4af1a4513361f786450a5510d672780d51c0d10be39c8fa08857035c7324429896a11ea1d5c095246d0e8e2f3901e860b089c38b81e52b1508ce9268b6c841b393c78880d71b71068e2e487dd01b503f63b48312811312d43b6405b819e083402d808901fa1544041808507f2189a07ed12b0516022407e86a728de1eb4106859900b60e6c4f9835b071607b42df80b3010e4e74113806500ce01a41a1830d26f6068c29884df091215dc2e4892110fe22043ac8fcf1fae183a0d1c06900ce019437281a30a5616948f387590e02152c21a8f091c86397473388031c7903f6044805b041a16fc05984a70b3203f4094937b09be26643d94129895e08cc0d1808681fb24348f3408980b60834895839b13e60a2c1ad8089074604a404180850cd628642ce814d02e603f44c881e313be1be4351899326d6058c0d783ef114904a63d684af07360a2c1ad83050b3a4b8c043819f26020c34094831306860f8448a87210d3213c40a182268747022402d820d095e44ac1cd828b06b60e8c2a88083010a28642ce814d02e603f44c881e313be498c4c9822102c606bc0e383ef0ed250521d1c08900b601e410684af22560e6c4f9828b06b616fc2548305074614c42e488850b3a4b8c3ed8087033e4c04189830d0ece1da428783430f661b6c46b879d044e1a4404d896101b50e8e9718087033e068c189830d0aee1d9c3b483430f661b7c3a743058852456c991408980b6083489589f305160c143d680890a621544971808700ce172443f88811f9e3f5c1d5810507450eae1d1817913561c1c0e943a38ae6272c21741a98b924cf444140898f5a0e6c145835b0756020c33580890ada15dc2bc81a913d204a40e981790746050c43143a3829a13340b78721244506a604193ed209e41448f9814d24ae0d241e9820f0352074a044c3ab095e022429491cf0b3a10aa044c3ab0736020c1ad859d27da413c828801923e6133492b938101120e8a1d5c7ad095e4b8c043806500ce01a40d181290a5615b41f084eb09d2041488f430580b601e410689f322560a2c2df8475060a14c42a884a909c2289436f897b0e561e644f786590b9236344414305a25611d42df89f3041a016c36f84a50b360a2c18285770756020c270888f028625ec92b8799217a27ba447c95710c705cc3e0c1e301310eae4bb84af0b3608cc043806500d214ac270869107562312348c7c10e8a40844f744e192c2393a26ec8dd213a1e72182c4af0b3608cc0d18087060a14a48e7842b8ca210848d584e8860b166c25787870b02068c1cd835b10c602444e8845a846700fc01d84ea8347019403491ce80b70834895839b13e60a2c2df805b034608cc353895b28de26cc2158769133e22aa119c7b31b5e1abca3789b308561da44d681668347016c059805b0b7e44ac4f9820d060a1374380823305161c4497081d90d4e256c3d6835b044e0d0c0f186910a62172443f888126f605cc7e78fd709c2068c8768ee10eb2183e2b984350b5a108a2b9c8bd134e489c289c93f15bd10d621a858916ee2d9c4948a8689bb44ac02d828b14290c16257839b05160d6c0598605094e1544a1983cd226a4adc9c087b302ce0fbc332844680b70834895839b13e60a2c1ad85bf00b613743d6895b0a26154433585cb03b200040bd81a1033e0c142b9870b0e02267c4c98301111e058a289c51309421812289c4290c1e28640cf83130a2601da307c00312b6183c0d090570a561d9c4d783008c1f256c980831303b20744506830d223e1c1c71c820f0c1e55c433f44dd85160d6c26e84a5051618142148a1b1431195e0d086568e9f166c46b879d0cfe059a26ec003095218143d9842909ba0c4c0cf8a1889bb166c3b3876911ae26843ce830103ca059a214c1211431016e10684af225627cc14585bf00b6154421487ad12b619ac0ec92e11d8206a48e7852b0ada447c27681430d2110d62e388811fae10be4e4842283533b0425781a900e2149482a856d0bde413c3a784ec88530a2c25286050f661b7c0a1859b0aa212bc27684eb0f3210a4224866502ce46ac0f288130cfd10a6760913f03b1016e2df84a100b5108e543922714e5016e895828b13e62774895828b0c0a27cc02d842312b60f843d68003041a0e6c1ad84af0b3a050c05384eb09e2142c11d845b13561c849c044238516001c0bd85cb2a4e074202dc20d22560e6c4f9828b06b616fc254805b13ba12a43028003095e1ecc2cd8143014e25dc4bd87450e7e0f84275850b08b637e49c0405b8516001c0bd8a1100b6172a106c9f3225616fc10684dd084610bc214937b086a126c3d944358166129c353939d00264642217c42309ba0834895839b13e60a2c2df89bd0936)) (q (ReplayFast.packedGroup 6 0x223c03a838503c203f4556812708be210c4208aa515121af498a92e3053e183207ec1e1070a0a3c43f8fc906ba086c42086bd003a069c2408cf7143a029c07e40758b0e023c02bc53b111e16ac2e2887f1f9223444408fd700ae0dfc3af8a87084629f4012807506320a74395910514fd245614580ba91ef00bc047482b8a76518a27ec3a51d61124622786c3202a476c24884fd065e20aa468cf4327b229d2447c381124920b69ec8a5a81a714fc3af955880af42b48eb8ad90da22a02017c5bf02b2016c017805701a616fc2d5882d15a629942a5957504f22b542e487870b4621fc7e482851d7a2a8418e823f024212940888f2d20d6142a416c38101a600bc02b882d2532559443f8fc923b648b45fd482d803631923b9d299180500be2d580d30f5a015cab2887f1f9e00bc2c494f5217e2344601402f81a61eb42d5956510fe3f3c02d86e500ae08b4017882d217e223a017c8811fae21fc069805b0f5a015c1448773005e23461448914911f300c4d8860b163100be56a802f0a96553c384c72b0e1120b63598aa08ee722047eb887f168a299491393fb06322c3237acdef0d711256255882c84ef25f447b845a847f0c743b94207850e1b5ca1d41b586ea09da069c7232256034c44288b30fb6220442b880b0b0e015c11f81b501461a3c13c8465040e1bd4070816b0cb201e44cc831d0332075a0dac23f00ae016c0da80d310fe21742c3889b063a0a1453381110d86125211fc05700b606d444080d30b563f5c43f8fc90b0e16fc11f854b14de1e1c2d1924d01462aac18e82850ee60484252811121e241ac2858e148223066437f825f03d20b1c3b486d881a716fc0ac81b510fe3f2402d8057243e47d44c8863710fe3f3c94f80b92892043408885ad217e220446886bf10ae202c2c380d3111d26461d283a727f506d639185bf02b2015c0da88830fca22047eb887f1f921eb44c849998a9608da44dc54b1135264602d85870a9616ac4c8924d121926462d58289070a256c18c829d0ee606642e1914d023e04843ac802319c2079ca2e495b8b56161c4ad90b7063a06641448773021604eca9a8079281a2b224adca71204e29720dac5bf036a0562490c38721cd06d63d6805710fe3f3c64a82891f9e16b485f805b074a4fec60681b5163524561d293fa921b297c0da8aac91ef07a412e48f1833241dc37f48eb800203f20aec5ad02b9125605b849491a321fc7e790bf1091223e9758b1a82bb150c40b405780ae057453d83810a9649245c9415d80ae44ac0ae893f00b616fc2528c6527b623420aed12b00ae223c2c4893f02b91f0e66487c28e1316ac926891f244e2a845668709151d23460678ad31596299413c80c5074e3902452c357123d223e1938057127e2b2a0aec7ad18cd015e02b888f0a96161c2d585c710fe3f3c0ae90b7174a3254543415d80b6057244dd24d14bd223e02b854b00b6172443f8fc91f76161c1938a67244a2b7a11fcaf3241229ba11bd24d154508d611a823f1c8208dc71d4189911e116a083c74b020e0622231c89b0a490f2e13c868f0146292a0aec3cb253e296a02bc05b0b0e44ac2df87ad0dbe12942a585c910fe22047e78fc91016215c0ae846300ae0e9c452446392c227e202bc8630d861afc3609449253e47d405c8afd00ae0434069c75b014609e4347820701a6118a452d21f1e662a1413c8a5a82bb057499389c6911f19f41a443d58b360f52431c6c314f908d67998f05046a398a367c34f06a22d1226ec04909b915c61fa89cc841309e4104405d8af615c2013c05d004d0b3e16786ce8a6714cc475449d8f1a1272269c38309a5216e1a78fc490470f3447842ff85fe52fa3e6c05b011d19ce21090b88be3078441145c3870e19ca058c281016101d629980748ae315c42f840278c7e009a1e0c53b0f990efe1e083bf0b8507960f181e508b51ea61bf86d10f5212443ac91f0900755342e447dd8d8a30f23cdc27b04de09d4582474f807242ba2eac4c112ad010e0c580470086255a01cc0390ba9060e0c1862b007e075207ec1e101f91b6e2a891488d23191c292406782f24b849e081d300ce1f2c05389ea8c1f00fc1f245f98d8a28022e0c16f0286488a2d4c767291515e620a866c8aef377c06c8d988ae7120411c44e18ece1da42704089811214aa24ac5a909291446744812d1d650c0e80c864b0a21086e1c1899281fb06942b9834880b744ac02d828103c216fc07e8577115503f602d821b033244ac02d821b050207841ad838513260c0c07e83a5003a1be43808cf7028643c4a05812127d10c0e1c2828106b6119c50385c1034a286207ec5bf2256016c10d81e106b60e144c983a50f6612943c385a304960c0c3cc88d7034e03f400e897d0c86142c8884303a25616fc0f083850f661e1c12586a50546129414083a519ee15e40a190f10606502c9f4424b8502281c0d285f881fb069c07e421ba256016c140838503c20d6c1d280b10496119c00e9125016e4384448806d19ee08848358001043606c40ce81af2396530430787ad0e161a4436d852b0aa228aa36dd111009a051c9f44691a5ce41a4205852b0a62172443f8fcf253e53d4a9c460f80b644ac14083a50162092c23390e1070a07848928cf706b6088410d91cb003a531c0d7819d036201b42df89cf0f6612942d185170c1e) (q (ReplayFast.packedGroup 6 0x11fc24284ef0ab60ec410743f3822e09ac08040d387e61eb41e080d287e717e4299887f1f924f621b8c87f1f922342193c7ad013d00be0478371225608141f9820508ea00bc3d685ad26ee3f3c43f83270b1215240de8c59020a497223ac2050f5a08ce119832687e711d44bb83270b0a4f6c1f945058da21b121b8d12b040a1414102802f0f5a144c02d882b06ae16242d5854b0b8a21fc4408fc91fae553c48f872b06e250cc7dd8abf04d60204474862e905724fc53345058a0a11d2362c6c515b91e7e1d38f108a0b25dc2fc85850a0917e606e8ae48a0b152c2d585c510fe3f247dd85f915b9118e7608462846706f411943f3837a31e21e0c5890b0a2b9a119c5890b0a31ea102c20514e608cc1e087ad16ce16241cb8b5e878308145398b6501a22d7a119c20516b6152c1028a7306e649245af4205a25608141e083f3019a21fc1198383053a0c643de423387e6152c2c4839704650fce2a587ad070249245d243c1840a00143d68a8707e6296c3e692fb26f629fc07983c087e716242a5835906ae16ac92685c5123e29d44408a7f053a0c647eb810519690816002820507e61f3497d937b0a96169c28580f30b8a220444188650fca20ac543882f14fd0fce1f9854b253214141c1829d06321ef443f85c88a1716242c28ba88a0b2ddc57a893316e90fce5438a851332296a102d3710f0e0d642df82050e92511c1848977262a041434d839b08f2455423f80a90df64cac27781630ab60fcc107c66501061112102c54b0b9208143c3887f1f9e1d8c107858516de0c641d784d2841f08142a5831f041e21fa108c76903420eca107cfcf0ec608441078b7484230e0c14e87bc841f034411942058a96172443f8fc9041e08442d5820484230f2c4bb88d1011d083e18f80b31229081653f85850a962a142e4831f11061f3c44288b31102202c43f886b0f0e0d6452d8279249a29d41c1829d041e0c8c108808f0a0a042c0078d010342465410288c484230d641c1829d134e2a1452d82790422246439587870706167c3c087590f3e46cc285894a84231a0443186f0841f218c85541a38422083c08c40df81be07ec0d147278bde49da154c727055126662a587c2807b074c01e94ca89e315ec27848a983025422278c599115213c23eec6d10fb920463af88108a7314e44cc49ab8a024b4a1e0c7330781269e2bf94229343078c83c499f84de4b724ccc75f2591206e35393bc8a9315242e4415586fa05521bbc29706ee206a4c8cdcf131b26fc397498b9ba253fc2038dc8931301241f040179b6e005c73981311b41256e32581628d571aac3a288c48f3b0d343ce839081c7058c0719350928b19e41f545618ac241a2478c3811f9e3f2494f9449016e042c91e939f11e12496771811892470ba43d245078a7a141a467c53f119d2436362946c920f11540b348f78a7a26221d4c741075123c61c388f080870dac2d1920d0085233e3af8f9927b1226e1a182a10bfd0ebe1a183ae82c30a5499f415f82be0584414482f895a20ba43cd1c524d1210e9f79326892b16e409f849525d120c62c884ec86c30d8443c482da98e212a3dfd3ff28ed1e767fc82b8834b07841af82bf0436069c0d2816f11ae33da2b3c3b70abe159a3b2c5270a5612d480c941c8e6f0da435586190f391cbe7be8f9b081e3742391c3690d56247215fc1e1070e0afa384d5471986241a2b0c64d051f415c12f426586aa251203ac361051d008629d85ab06f61d9403a85612591001601088f7000a099429d93f30b92001443f8fc90ebe40545654265a7e62b4a080c3a720b100861328021005e0014047853b02021eb4384872307964fcc963811715411c8e9f98d2b151d04069f981008e134fcc5584265800a00842c4856104ca2b5203acf43022e01d2132c02f000a31c429d811507021d7c858402180421c2413288f68e130014017808f111e1eb4558402180420014017808f0a76556c447887f11023f247eb8ab115aa475c3af83230e120092306c54b119d17560f38022871b0d341c6458789820532248c117022a2a7222fc31b2601108e0048007015a1752058c3a501610f2e14e831b1fb50c060f3892080430e2c01042a38f7e20c2147c17911dd099629d875f138508de13f8922817f06641324005800a44aa05dd10728d2042202bd06d021100161478057017600bc047872310fe3f247a188811016161c4478005113602fc5554005805e023c2c3888f0e4621fc7e4888110164f6411b85ab0706210435e823f0332155c142825d04be079c880800512ad08de4168a85017f0f2c8eb40bb851e00bc02b808f0e4621fc7e48f4311061f3c42e88810b0e223c29d85ab01762aac248823681771e1c047835d070602ec0f0828104961a9410d82a310821af400e806d034e05bc4c540bb911e4f647a187870a760d74542875f10820a2c18e86c10d7e0c0453980bb028602fa180c78129b21cdc39786590dd619744c68f131e223c7453c8eed0876533418081db041e0cca147c7ad00ad03f655280f7078101d63b2916280af16fc3d98587005e023c44785ab0a76171443f8fc91e8601d448688830fca22047eb835d00ae0a244ad8319053a453411f81990b861d643d086bd04be41cc8809115262a4da202bc58700ad01d623a802f051e023c2c385ab0a76171443f8fc91e86) (ReplayFast.packedGroup 6 0xaa2055c0ab1341114e1b3937b029a16748e2822088a316e430543c18b6a1ea2182d00b06090ece3c3862686e30bdc27043598ed608aa197c50510c50c6656487c3158d0b6616c8dff03f637c216ccee719623ce216bcebd15490b4e14388f0859f4c5c59e42c38ce21b4c22988ac85473ebc54d42519f4a3df42308e1684533a441578fa08423430408c87992ae1083e32891a483e73ae47d184f91f2907c67ac81f91e2107ae36186f083af059433f41bf9186553a0d4c26b03e1041e5568f4315d9038e280814c81a701ac23640b18336075a012c5bf02b2009415580b1001d0096012800480ef16fc3aa4025a256152c06980770556003c01280e305120c642c485ad12f21712071c0d3004a01dc155800f0b1255bc144838501c60e5c58d40e38b1216b42e2887f1f9247d43ad88811fae55bc1ab954f05ca1cc43428106804b4dc403b82ab001e0a241c2835903520a7418c9169004a4c540829105015250c43a192df01c611d44b684e4804b034c2c485ab0b8a22047eb887f1f9206a418c829d26e201dc155800f05120d64012954f037e1cac04782d70a1221040f380230d7a41ca012c2ab001e29a439980250eb2170a0dfc1a900ee0aac0f5800e8353034c2c485ab0b8a22143ed88811fae21fc7e480770352041498a85bf1d7a297c1ab954f05ca1cac34081bf0ede023c278875f0e4a156c27784771f4506fe98a809b020a16843d682ab001e0a241c285bf095e497481d919b00062a7c23e80810a1e036ca8380b72a3e0eca0d4c0d30b1216ac2e2887f11023f247eb8ebd154a50ac52f41079f923f3c09f838120c6512490f91f503ba043431b8c99054620a2069c54b00ee034c08382ab001e172418c828912f1041e3d6854b253206fc60640d380ee1eb4155800f05120e141ac80d3053a0c648b481f30352041488294310e864b7c07184e5020d06a6576875f0b56152c1e08ae7035214e4256887f065e454c7e4886b108253542468ade83e701dc3d682ab001e034c18c829d26e207cc98a80a912da4b7a0f9c0770f5a0aac00780d314e207ae18c8289053a4dc43d6838506b208440cc85c325be16a49b4811f12da050c1b7938f006a0b4a069c0d3155a1acc75e83c111ca0414434925d0a922b22069c0d315d906a6907955b15c101de03b800482234934555407780ee16fc155800f02b20e141ac83a5074e1ecc98a80a926e20414a238749061225dc7ed869b08fe13bc3e582a11136156c16c89fa80ef16fc0ac83a70b7e114403b81110556003c9b8837121c20b4a03bc3a70b7e1ecc22882ab001e0e1418f937100ee066c0ce820f271e0ec43e581e9045101de088808f0a9601dc05b875f04a101de088808f0b7e0aac0079371063e1ecc3b781270a9615641c2938f03d6097c403901d203606a41f587cb00ee129c88841a98352045408b84d282230e9c2a582ab001e04442df87b303e6083e1c283591da6095c0ce932b1116083a0f9c1110556003c2df84510f66167c9b8831f21c20e141ac81f300c6008c878808703ce05349958349059e0b0c0e989190d360b620f9c2ab001e04442df845126e21ecc2cf90e105a6224418f80b7070a07640e881f304ba222c1a181e7004601bc273875904a3172443f8fc921c616ac1288a0b0f49139e295855d053e139c16c4251a02a1e941bd884883e70e141ac82510c860d2482d81f285a70e141ac831929ee175449041118556003c18f81110556003c2df938f26e20c7c3d9838506b20b4c48c87cb0a1220040cd825f1f9a4fb403480830aba4a1c29542d38b7e1ecc155800f0e8e1d041698f7104be06740b242d38b7e1ecc3a087470556003c18f8451070a442429982d30a961662299c24f03361bea169c25b07d60d0c0b281d30c9a0b4c29592230aba14cc01145998e821d1c155800f063e0e141ac810b03520bfc4f241a98e8e0aac007874107d606a40ec45338336020c1f581d889a7212413c8a5e85af0a74490800105ad1216aa387091986180c2e743f38ade47821f5c25f04b6190c0b243b3840e0d8c1f9825b04c21b541f5874b0909041e1ac820707660fcc12d826103361be41e3818125f2041c9928086898707a413044799d6e13fc7c5447586b2081c1d9836f07e6096c13086d507d61d2c0c093c887e70d0c454816487670d6437e8f7104be0d0c0f486492a4a058a1d8d3710df501de0cd808300ed0dc62e181991192097a16cc6650cd2058a0f5d04103d6097a14fc19d0cca0762107c5eb0d52058a0d4c079035107ce16095428113022429341eb84b6407480d864d02c904960f3907881ff12bc823400f805e44ac007820481a70084556400fa7e6001406992fb041e001407f80d309ea16fc18c829d070616641ac9315020a07cc88289a70152454400084d3227645540f587250bda156c8ca800f076606c40388717024a11dc07684ea841f001406992fb09ea049c07f87ad041e16241b8955a841f2ab41f98a7081ff034c00292fb041e034c00284f50b7e03fc3d941f386320a741ac9315020a44140549151000206ac26983b303d617b48ca40ff86320a742cc83590f0e511c3a483090d360b640f980ff126e0a7c6809115002207ac269429f833e068401184570b7a130a107c5bf0f66034c27a8127053e00142df93150a02041498a94470e920e9c1d2869b08f2)))) (q (q (ReplayFast.packedGroup 6 0x5643d68bd680b7003c002801d002a00bc01280fd00b62a4c52e85ab06ea16142a1834f11e903f60078005003a0054017802500b62a2c5498a5d0f5a16ac9078a9b11020d5c7eb82a280b7003c002801d002a00bc01285ad00b616241cb8bd1114a2c3a02dc01d005e009489587ad17b616141cb8bd6803b16fca5b80fd005e0094002800f0b5600742c4802f004a223c1cb87cd17aa24cc587401d95322a2caba8a5d0f9a016c010801d151103f60178025020e001400787b72256152c07e85c8820f2f8c54d80d117ad03f644288b310fe3f240128043005e003c75e80fd14ba2a645488a8904f2081207ec87f1f9e32549168bb681a72b943418ad6819b1c949af814309e100be066912b001e00bc3d6800506ba16ac2d080fd01a6152c2e4887f11063f243f28ebd155a08fc0858121023e26ac09c40d381fa44ac01787ad011e55ac556912b011e14ec007802f051216ac2e4887f1f92210411f86bd01a6426c91e40fda25600bc07e854b07021eb42d592490a0e1d8460640fd801e48b4895402f819a152c01780fd1006212207ec00f225600bc2d5802501fa016c0838af30086172443f88831f921f94142823f063a0664085949f03a1041e916800e81fb003c002912b005e023c00e93f315e61d7c89580250086003c2e488830f9e0a1418e8199021e1e0a017c0fd0b9222144598881103e21fc7e4802f22560094083805b02220344086804308d5044602d80051d7a2a8c52f86c323b60d4c13c93df0656069c80b410d80b6172443f8fc91f9e003c2df80d1253e51243b1921f23ea2c6c4db80bd0172043436086bf0eb609e40b6822b050a129c2a88eca820f023c1e4956b0b9221fc7e4875f202a2a8a07ec02f0b7e03f43d9800f000a44ac1ae85c910fe041c02d8881103e3f2401280430612044413c800f0b7e0a1418e859e8223299c8ed901506460cac3ac81a7050a1f5c18e81992332074a083cfc91f9e168494f9449243e47d405b810b0d7a1d649c787c702e6240c07140fd801e00bc002912b0b92220c3e787e5110a214c43f8fc9011e00741e480fd04f2041c20b85990631041e007912b0b9221fc7e4888510a6220c3f287cf000a023c012801d079203f413c8043114208ca07ec75f082e21043c18a630dd61662017c54b02ba003c89585ab004a03f402d802f15e62b94021858501ee483c09b8110805f03f40ae815f0b92220440f887f1f92016c16b80f71d7a041c5518353005d057e07e805b02ba1724440881f10fe3f2489580250b7e041c12182790b922214459800f02be2b5c102c6c30de60a1418e8199021d057e2e485ab001e03dc09bc8830fca21fc7e48285063a08fc0cc810b026e0742083ca6714d2476c07b87390646481207ec15d22560014007808f2ad60a042e4887f1f92041c0af8279040a03f45528aa3155a1cac2c2883d2ad10816895815d011e0a0400780050b9221fc7e48107040a057a140c08f09ce2b92102c279225600942df82050487010c3d942058b7e15642e4887f1f9216ac102800e82bf139c53441078f6e0074083415da256003c1c0924907921f340af8c7902ba48b4424415f8702492409f912b0b9221fc4408fcf1f92207c94f94490ec6487c8fa80bd0172043436086bf04860d4c0af8353001e48b460280f70eb61ce40b682b88487003c9168b1a834f4974a079432805f1ce401740df8102037a00ec38706ce07844c9937b01660a0467b855b044227540d380010bfe007483683a1063a4a1c918423389ea16ac0078285047e0c740cc81d103a614ec0328205087e021a102c285047e0c740cc81d11e5a155c865843d03a5065e142831d288903760f0838713260f1c14181e1070e264c27681a711d61204111407785060d82017d20523b5006e5c286c316f9003e007801b00ee2a1c0668204801f006c49f800f005e2a44066c5890b561832017c0dd003644ac3d68512803701dc0178381040a227400d8ba4805f173c01787cd011e22f47e7887f019e01dc0cb80cd117a3f3c43f81bd0a9203042708b4d17ae14142a8854b04d630fc1d38e42832f01dc119850b072e2e741028197174908ce119807780ee037612189f7075e1f3412186df065e037452d827922560e9c78c43af848614ec2e4887f1f92139442042438baa0e04121801b1745090e1c085d501a20f243e683af048616245d24243848627b44998afc875f171c06885d5000a0dac18486df22564a64ab28b6d10fe0e0c18e87bd075e24d415291bb12fd171e1e480d10baa17ac06885ad0b8e21fc440881f0f9a08142d685bf02b22bf45ce854301ee205c1a98b6d063a0e0c3de829528b117ae2c28b9c8bab1e5c45e45cf917a1fcc472837d23ad16f61b3816f201516be46b94188b5309d413d8a6e8b4f14049af459f9e223c4c2a884a68b330a1418e81991e2221bc789455b83c20d6c34f8cf6882f02048b5865d082e23da29cc963018a030456f453586de126c2434245818609149b245339592143e64a8c588a13279c53f450795be24a46064505869a2b7c4a88ba489db0a0c81144e78b4e483c2c287391a1252a2272c505065e2a1226ec59b09da137427444e19722134e0de8c58895b430ca4141918a6a0642246c5af0a0d11de2db884688eb14c44c6446d8a9650da154c20516c5003e155800e805f0aac01740ef81de) (ReplayFast.packedGroup 6 0x48c8708159073a545c1a481e105735504302418d836e06e415c905705f201c417581ad05520634085912f02460b9c00c8759083e055c19091ab0be5107e2b685c50b72477c85f42eb836e0aa40dc82f900e206349ea86550ca61bc4173c10b024603b429285a50b7615b42e290bf0fde209c39282ea8573415c37842a985f2049a10dcfe70c4a05a4271845507c1053e2fc92990b9e1e343d984730bf2016c1548381253e1fb47e78fd7106a557423587ad0bd617e4239814f0eb2438a0a7d0270b1e12342af858322ce16241aa87350f2217e40a7810b019e4a7c34087ed1f9e207c41a899508d60e9c1c1831d062238fc14a8343056622ac0fc85fe829f12342fc873506aa0aac3c6841f029e11ac3f687ef074e0d7418e881f0fca45ac18c83cd019e393472b8e3f19120ae471b80f317c24dec10d814c847b1d841bd82971f92209411e88290f460b9c2fc83a703ba48a226ac3a50f3d058626a81611e151ef62dc89408b3f1d842cf47a988e617e406284168f2f141c13585f88ed716d4a8d447588ea056204bc097069116fe8e281d488eb11d421f87ad0791150e051855888e70304061847288eb056421f87ad253216fa21fc475087e4a642a1447588ea0562272c06b222911d62a184e5245a11d2272c1bd09c91d8e06b8e248ebb0d0c88b4283850641223a5c1e724a6026412d901b203a2512171c5e72b1907de0fb82e28e9338246f481311b251d1e4b8874386f201247ec47418a9e17dca6191ce8e630d9c9c3472f865e1cd41d747258ec21712389c30904d60c62387c6a9114d1c261909424807b00f478b46e78d021b9c9cb88c48dfb0c6c65446fb9d5236e40988f548de7315c5c780c7158d1bc64c594ff082610247c646ef8e263d4a324d1c505ba188432442a5854a38e2228cb7f06fa2ad208dc625110d01fe03f8c3302ae114203fc07f18de046c4cf8b9882372b4c03f8c6f0c2a046c172890b180101fe56985b900fe12bc228854f0b7612cc94c92e91732300441a801f29122d0a03fcc690dde300456985b900fe1bc4172407f86ea151c07b834d28ee1ce47c4850312d607bc41c875d00fe1f3c81487848de32b4c2dc84b312162e62377d29915a519c63af951a8a3b12bc25b8108883f1cd41a885b3128219c441b43eb83760faa109c51d042616021c6c75904931af4a2740fd870e09ec2dc837312160664585834d071a03f44a0841f106a09240858fc9212a513a370c37523b625a447346d38b720e049fa81508d8b1cd43998b108d6703441fa46ad8a7e21ca10dc5f52272086a34fc2430b011a6e6d48eab026639d2342c115022e2aaa33fc34500020b52338c55f23b113b6139826b09d9193639a88ce8c9301241f24337866e4f92317c5b702a110de21b803f231d0b961728a98800b00144864627800a2f62306c0050dc1182e00292f68c0700145ab45ff800a2c0a2fcc005150517ae0028bb28bab001463145cf800a2dca2e4c0051771171e0028bfe8b8b00145fa45bf800a30722d6c00518b516ae0028ae28b3f00146074589800a2e9a2c2c00515d115b60028ac48ab30014568454b800a2aa22a4c005152d150e0028aee8a7700146144513800a2f3a285c005163d141e0028a6c8a0b00145a444f1800a2d02276c00516a9139e0028c8489cb001464144e1800a31da253c005181112360028b9688eb00145d84473800a2e82235c005170511460028c72887f001460d4417800a2b6a1fac00517a50f260028af0875f001462f4397800a31521b0c005189d0cbe0028bc8863300145c64309800a2cda172c00517be055c18485b9178a12cc1728b6504ea522458a4309a5322eea172c5b9178a21545ea42d7a08a0fc422042a388920a94222409d84fe027406e948506ce0a8a152c5552389037613f809d070e521406e83c72416090c15286ac81bb1a8ca4b409d8be202341b3809d05ae247406e42d78d460372151c1e12926402a147c8ff029d05961e3816504c10a2607b8e90850b185c86c428187be472401f8d9484871e243c58162847f0cd48ce4233851a1a9ca37402f800a00bc5b94205800a507a0fbc26703ee07e40fd8dec8207040c55d41a7834e2a4c3998a9a834f1cd42b641979eda1cac43b8f671edd06463478ab0830f231423983e282db00145e48ac50f7e2fd20afc99108ea3e5c397415d85be0a3a09bd1a704bd04461b383f502de0882087c005176631d47ee8c84821b3c543be8f12820f00145418ad11ab62b6a081cab11566377453040fd86e609ec49c839281bf00145368ad11bba2b6a066c3750fe9016e0028186805f00146048d5b17fd00962d8819080430014377401b8fba006a00ec873117e23047e4881f240a1e92007c123011100162df854b02b2003c002801d002a009401780fd14ba1eb454d83570b1216ac02d82e50b8a22044428fd70fb61c3c3958021011e50cc54680df016e4e3c01780250b56171443f8fc906ba00142d0800f249a2a24083814d02060332083c0af019b25b411f4021801e001400e8015004a00bc07e8a5d0f5a2a6c2d585890b8a22047eb870f0e5622143ed887f10d60d5c172868100b616fc27a802115121d7c54880cd151a037c24680b70216065a07ec00f000a007400a86e5005e009411680fd0b120e5c587899708a103f62a58381003a00bc01285bf2492)) (q (ReplayFast.packedGroup 6 0xa421f816706c106ce3d683ae82cf02c429d856d0c1a1eb41d7858f108500a60b3805b02ce0cbc1b08029016214ec2b6868b0d1e0ebc184821527b606cc18c83a7070606949da402982ce15b41b086e5095200a42d687390aba11b44b3416782ae033605880cc82a30c048c940cd955e034461140b18162059c06691f521c6239c06187d3003e2cca066c0b102ce0dd45318abf24564b6a058c16706ea02c45318abf25b616d441a8fc9019a3bac0d940cd86ea02c455f85b505ce059c53192db106a3f243d386bd02fe29e40668ac70eb20e1c0a88287033248441a181e720060c5a0a8c0cd247a2b1a058d4b70eb20b9c0a881671ff603341ba813f0b7217a41759333112a241441a883717163f3c7e480b128424a7ca2487a70b7606cc05b80b902161af431b90130586249c82b8c510a5e12ac45d42eb85ce17a40a881671ff62ccc57c8c9528423f3c0d988352806099c4a742e782a2059c7fd8375167609d41c988351f9e31649c58ac882cf0b9c0a88ac902ce2f3400182eb17223fcc0da42eb82a20b9c2698ac885cf0bac173835102ce03345e58a8d002a16e445a8b5c85d723cc21642e780060dd4173817905d606cc7f9829d06361bf49e391c301f6041439582f9275a3ffc466826704de044453c819f12690be62c6858f18990bae1738d13106a3f247a1842c85cf0d440b382eb05ce06ca175c16703da033417c85e915190b9ea108a8c82cf05441ba955d106a3f3c29988d902ce0b9c53c817f157d0b9e46c8167019a2b1c1ba955d106e3f5c00a94a31579059e1ba955d106a3f3c1a694b7073a0dd4aae88351f920e2c2dc861523ea059c4a0420387160aa40504151819a080c0a88ac68407080ca5b834d069e1e1c06685b9253212cc0d987ab16720b947f98b8e840703340a88ac70b724a6445a81b3171e315c066890529122ce20a8c7ab296d033606694b704061b2417380d102a22cca173d4b70d920bac531415186ea4b6c41a8fc91f9e216c2dc93db276e4c1c0a891f5243e2e2c1c681b28407080c56480d118b1080e10181b304f6500c41a8fc91f9e0d4480686e506ea2afc2dc85e9260e05448fa921f05ce0e3605b827182160e32101c351201a508455f40cd86ea09ec0668395106a3f248ed8abe819b4a640d9820304e203345c44203a91216e41ba83871216066410188351f9e3f24a30815123ea0d0c9dc446b837a0e5a216c2ab0c1a0dd41a88391106a40042cb836300060e2c05085bb085a2b04082854f095e2442216cfcf071605b41ced29f0186314216dc761280e4854460855f1875080e9359477069e2c2a058cc950fd6314a014c02902ae02c2014c029036b4a640d94029816200a40b688cd106a06d4101947727b630ac3d594a31859080e2dc80c121c61d643af80a10b76153c4d484b3177a2c9450c9314836b02c4014816d106a06d45bc8af9132a2d740efc1050df906d60148003036a077c5de8ff31649077e22e80cd12160be20dac0b1005205b441a947729122c920b6c5b907023f3c7e494490f4a557c0b3c10b0eb2249c05040b1805216e4184860d055602c429d87bb132a0d340b688b5106a0b6c18c40b18c1a16e410a81b301620ebc2c79027119a3f3c7e4929f26ee487c05b8875063102c63d6843f27b6522418c40298052237c3f6883701621834a3b853b074e16e49bb83191fda10b40cc81b2816300a43f694490216237c2dc83812abe1e943ac8927013e1ebc050402988ba3f5c90480291f9e20d405881ed02ce1834a3b80a30a7608540d981b512ae512c3068353101607b41c0813f063a48b418c8713220603040ef94a504060ab471241b588ba00a47e7883502ce1834a3b853b042a06cc051814309420c74703416782ae00a47e78835003e1fcc47285b90702557c3d2808f0eb2249c2fb810b07ce1fec61140b187020ebc0ab92db185900a60148fd72412143a014c1b508ba00a464a839680530dac3c3944902164a7c05b859d03da196c02187eb276e023c0d985bb095e153c49387690b02137409491cf0e8a059c3d590210cf219f43799069005202c20dacfd724120e7447188b3036a107e3478a44836b0e7447387d3036a107c2358157185911ae36187af1845107e372845d0a7612a413c84d4873b5124085838123de47d48eb8759072e249c62942f9865e0b945ae8b0b0f560272175c85b157d03f608984a6819b1b941c587b506e609ec1ca88351f9e512494f80b727b64c5c1b587871716044c0d985f101fa16e413d8373069e1a3c52a80cd1fa622bc41b80b70d7a202c01481dd04110b9e5c88b8f14f2251c5c542b984da53aa154c5b10ce106ce0d98be502ae17120d9c37503662fe454f85b3106a3f3c98b8bf2836717143d58bf704f60dd41ca88351f92476c5f9418d97ca4a64557414b836e06e417c807105d606cc0c6844b0296090c31083cf0472048c87082b882970be4038904f05ce06e40db818d08920aa428d85210896052c23e83a50ee20c820a5c1b9036e063422482a905f201c409190e1209e0b9c29082eb035a06cc82a814b0032165cab692f1066a0e720a5c14b2a820524978823b28310b9e0dc81b7031a1124154851b0a42112c173847d05f206cc038812321c21812173c1b9036e063422482f900e20bac0d982e720a90e7622d867909850b9e17c807120a2) (q (ReplayFast.packedGroup 6 0x9ac5bf40e98b2212bc8e780e90b01045e21f84ed04f217fa02ac64724e9014e6da840f1e3d01462788ecb022e36b402884130812103c766822b1d8e3b1432387110ea1014608b8dad09e23b2c0998e791d86014c76380511da21dec3bc863d1d9a3b3c42881b9074a45b475f894905c23b92028c053022e36b42788ecb1d8604cc73c80511d9a111c3be821e80a3045c6d684f11d963b0c0988e9900a221f4767405180a2014c76384f909e23b2c08b8dad1d8606e475f864107da213481b86111d8a10c4115405389e23b2c08b8dad02623a640998e7901ce3b0c0298ed10a460bf4a16405389e23b2c3bd8ecd084a08aa028c1171b5a13c4765805100a6015474c8ebf1d8e3b0c0dc8ecd0ef60c521e1cf6107d90c561fe8ed0843f45e4767411784563b0c2ef8315036e3afc286821f084e3b1c030843d1d9a10cc76286070c6613c476583ff20de226473c8fe5219a3b941f682e1022e13d495a8e98862b087c22e843d1d9a10cc76284271d8e06dc75f84f909e23b2c303877b1da2018431983ed109a214481b916d078613cc772877d097a39e41708ecf059a514a10fc4f11d96166c76384071d9a08ac38893af09e23b2c2cd8ec7080e3b342008ec5217a10dc1158469043e112c18a808e889716ec83f431589e23b2c2cd8ec708023b1401f83150895166e28f806909e23b2c3238ecd081a45f4762431589ea13c418a8eca89f313c429f8eca89e3227c761444ba1963a62167c2cf09f201fc13d8395106a0b3c27c807f1f921a0c59e42cf967e0dd42a39001168a13c445b8b0d089620d47e782cf14c9112e1ca844b14ca4a644858b1889e313c447288e70fe61f4c1ca80d7253e2992278c4f10f562cf4341807e89f313c43d584f889ff05b441a44f98d9e13c41ba838b072220d40b68a64871f17f41c78f4f09fe3da21c7c4f90ddd0c5e2d580d302ae2ad2069c17f15ca09ec069839482ff05fc14385ab071e2b343d58ae706a2166c1ca88351f924b745708ad712563efc2da86bd154a47dc1c38199247a1b2c3ac94c70686079c4b6831682ff16ac3d5817e8b3709d41378a69002a29fa1c7c5ab08ba0e3c13a826f14d229fc3d5809d15ce2a941a8937f15ad0e3e1ba8395106e3f5c2cd8ae72666163c1c7902714d23ffc3408a930e5624b20bfcae714fe05fc56b459b8f5616aa069c8351f92034a2c4c04f0e1d161e7dd850489c316247dd84e082d343d40b488308b071c744ad41698c9605a22b6c66f004d15a62c88774843716ec10d91ce862b13e486a83151d8d0ffe1ff865e87870ffc1e1441987fe421a1f6c3ff07d900a620c8028881f103c0144411882200a2206c40d00510ef61de80288a9b1534014407d80fa00a229ec53d005110262048028880f101c0144405880a00a2201c4030051100620080288827104c014455b8cba00a21cfc39f1ead0e5e83383968a8b0d1c436453b870a156a299c5bb0e810eee2cd83ba850b1bdc14245218cb6016a287c33b0cfd10de30d8436847f08fc49843b38d5e0eca169c5b905a509de04a827689d7090c31844dda112558c0af421b8b2216ec49384af1fb219442759069000e086a269d149095e27f2261c545005112c617582e70aa6153c1ee44a983da24940fb423d86f61d847e493ab047903fe07f855f0ad21e4c11e88cc891b07841ad8385069106260c48580890b177c1754081810200a223bd32f064110760278767218648fc22b896c88370fcc8f384870a52115447e430f8a36148423d41aba0ae106c0d68655061e06ac23b841d234e083220ed057083610740d68655061e1bea23bd057083606b432a830f03560c261848f1088db535c184c3091b7111ae0a183e8889709d457d44499ac251da222ce25025e38c2216c03f0235102e2bd85190a360c5a1f4c69b109e04bc0988da287771cfc25843af8262282475943ad93ae0eb409781331b550eb67488e77026236920afc15f089600a21cfcf110dd63d6a08dc8dd02360f821cec57b096e1f04011439b837a14121cbd041234a096a1c9c3e900510e361c3825d04be079c801875c829f053c2f5436186e607ba197c6a106de090ca58431988520dba184c0d91c0d0be6383811885d71124378802885cf1114205802885b712140144215877600a2074c09501d106d61b18586836705cc3dc418d87360e7c1a4416783ee141a07fc37b1245007629f875f0b620072066c37b05b500a601481570ada03342358318819b15b40da8029245a15b2058c5a104c6495492040298162308c0b387f311ca2abc1c0802923ae023a014c0b1184600a40668b25155e059c3f988e523de30ac00a81bd16f10336058853b0b76308c01480cd18561eac00181b3184a153c83f8aaf08ae063406190e30eb217dc91f89a912da41a43a180ff0e4d06ce058853b019a30ac3d58c2d184650ac4668fcf02cf02c464a8aae805302c40d98c210052308c22780b116f21b4423b8aae805306cc0b380b1005230ac6108c23042a2c943d58c2d155e163c64a87ed1fae02c46169027000606347f98bbc842b02c40d98c2302ce00a46158c21155e32543f6885726261eac61641b382ae059e058853b02ce0c641c283a70ada0d8430681b30b1e085418482c383c20eb210ac05b0d26028c2c7878d0e5e3fbc46a885908ca0e5a0d9c0b10a7600a40d9843e82cf) (ReplayFast.packedGroup 6 0xa5c25380c312e61cd40fd90c684031b9423a881f00b6077410080fd0e6a481a100c0df01020e042dc83a7259a02dc3d487011ee107de113822509760d0c0d790cb061907c62e781b9837a129a0b8c60902e1064e78f840d1e5d06262648028830b42f4a81860e8283009c8cc40f9812e0622072c339066a07540c281d880bf164c87240319c163d6406c8dbf087a3dac2198f4b08763d8c018853f084e3d4421e8f6b0c660fb402f80611d5e3be474d88908063213481b8547006100de01b8e0680fb1ba4796403788c208041234027859e186c334802720ae06ec01b807c804f0b3c01b86171eb2199c80d80e5059e00dc30d86190cd2178c30080f90a3e0b7c8388f491eba3bdc6dc8f5b1c9e3aa4207866f0482009c7aa87571ebd03e601b861b0cd23c440e6807c81cb1874167822b006e186c30b86670cd2178c13381d10a3e03943fb8fe50326050413380e50fee3f9407c41938bc6147c889822d01f303e477b4141845a211411a40f989163d32072cf4903e24aa203ecf491e9a10146dc40598aae432a029c539134a40044c780d2809b43c48358488806f00dc2ef82b7006f014c0dc81cf0c3a186c30b86670cd208ac01b804d0326336c3fb8fe500f9013602c804d039e186c2e980e50a22370a072c0590ba60394334808081cb0164026861d039e186c01b822b00a6185c30c8dd31bae36946d58cdb055e132407287fd0fbe03e202cc61d039e186c01b822b00a606e430b86690bce01642a68dce80b307dc0c7840f1dfe3e7466d87f71fca49b47cf87051cc201640a082e10c7e40647d141f7831e3dec7bf8dc31df6336c0fc87f71fca49b47c087051cb2050431f84c31f0a3b241d7418f831e3dec6e184091ee9063e0c7840f080a3e2a0c7cdc90802373a026c04d0c3a08ac02981cf0c3600dc33486170326336c3fb8fe5031d064e1568f7e831f014c0dc81cf0c36199c334807d856219a433381cf0c36014c0dc807d056a49b40fb9113045a064c0c7863f05c20acc17e42b59df6101477e42b38bce49b480c81f783ee3e02158cdc31b9236c4159848b045a444a026c66909b6186c30b804d02860462026c669000619a42f285e30099014e30d81cb039e19a416780531e5a3c7c30c8f350562174c75086010cce185c0dc8f310bc61d5c16f8f3711960ad2167c6690cce462215bc66727b90ad677782350ada3cca026d56320d255e402642b3856637246d888091ba90ace20281f724da3bf2158cdb5080a3c92156cf8f080a374a123c2cf164d031e2f180c7002241a2025c15f0096046211ec547186d08de74682af1f2508167a48db908223d5a025d0390cea012a0fbc4051f2107d62ee815e8367405455941a58cee02620c8ca6103222ae204bc0970b0100de11592ed006e370a0aac75f0f91031e2f283d908b502c606f8080815b0df406386d11f76238c472880f0fe6091c9ab8154814f1d540ac843f015a029c02d83a701621acc2a440b1887e069491680b0834b10fc02d8043074a03f4058813f0702059c13c835300a23c5c0fb820103ea050c73e82ad10521f543ec87ed289204b40704167a532142a07ec4f10b9102b63aa8205087d029e3aa8159087e081421f83a7070a078467b836b118a449435e80ad014e1edc07e8559034a059a07ed38501a2522407e41a58eb21d7c3b085850a960c740d2896d0625059e2fc81e10e56016c2a4878702b20e9c2468223052a105c0b585b5202a237c47088e3103e209c3e787d1056e0acc3c08237025e0c8c7f4854a81ff152c02d8549017611d41d283c90f0e55ac2c28297047a207407f872b0e720c5c4bd80f302860ad4158850702d60cdc24640ff80b615242a5823d117e02ec23a83c90ec20dec17483110efe1e8c375921c81771d8439a835501fd02c61d2850704f202ec1e4868d01621cd47a040b18a0e02ec1e4868d06a61cac3c888d5101a02c404d8981036502c61af82ab06ba02c40b340bb855602ec02181668177141c05d81b286bf141c13c85590a861a3c70085670367141c13c83a71e2e17e41d3850706a60aac346868f079215641af89190e560c44a2f81b28623152c1bd823d0ec222fc17486e70f4506ce1c281990a8250fc0e8861928820faa05dcfe1082d01c61a180bb058e0c4403881b2819b151c06642b586f6016c2a4829706a609e411e881d056a1cac46286812402105a27cc5310aa6156c3c14125893215541e683f90882057c03480850a02008c86080950249015e0f083871fe6015a27bc799136913ce19a918c8943037c25044e38f52033c20cc3a51c7d0e3625385c72626142a06fc4f7093e126c1d380df0e021eb41c640df893e126c20c86e508ea037c37284752532129c2e38ddd0a15106614684f708321c04279441989ee127c24d84e30f5a041a018c607006210621c6c05b020e043e18e81990719041e0a787a9020e0dfc08785b902a61fb47eb84f9204e158c2c78d590ba913e61fa8d5b0a2513de24f815889e70e140f091250e1633da278d2990a9113b6257854489c7127c02d447f89c653b223cc0ed27d911a62ef815e83e707cc23c84fb09ee3ad221bc9851ea9104e23f841287fb03541fe443182b60cd414144138e0e057a1fece0f1c2e103470a431581a2141208bc199022d0bf67c28f95080a376210fc21f04ea09bc57f421f9656))))) (q (q (q (ReplayFast.packedGroup 6 0x27c3d4831d017608cc2d0937b11f202cca5080ab014e05f40388605223e02b46cf85490e6a0f2205dc02f006205641d3806d013e001402d8106814f08cc9bd88f9294206bc1a1830d1366448a04fc38306b652140f0824b0dae264c2b9406d82b200bc002803112360a52023c4351e2100860ac84f50c16049c010876f09f900be01780310dca11d40ac805b01fa0d543c683a726f623e400a94a101e605ac0a781dd008e0ddc09f80ba808f06e42a5402f82b200c4372847500b603f41d380470a96171c017858f070a0b0a023c05b01fa010e01886e508ea056494c80ba807b064c796403182b200143d9401d874e010c00e8127074a00f200ec157063a0074021808100f2001401e806d03760c24023889301be16840a3809d0d6e180c01894d680db0c7401e801d008601e40a194d701ae352472881331c49011e021835d037613940a6403d807a007403c810108d603643a4403d803a055c02180790216182c098831d074e11aca958f12803b055c0218005013e00f4023812d022a016c1e485070a920d5c39a801c808f01b41d3804702ae0c7401e8043010201e46a480a7041a10e406f811703b1029e18e8531010238fc2cc87a880db0e9c0238157007a029c18e808100f2040408b893d00d9029e18e808101be029a023c1570086020400281270c161ecc3b7802101be3ae201ec3a502ae0204002803d0516020403c80470cd6038e106864f0611011e1458079008e042c4ec8308808f010c0238127014f0404036c07901b227646f540478516055c002843f008601e41068309016602740a7889304e63a7a021c15700b6011c0368043008e055c03c80050c4e1aec1d380a70aba10e406f843f0b960e9407180d71e35038e7248e6b01b21bb46f292bb1cd9029e2158f348087011c021806d8aa20202021c15700b60e9c03c8043014e16841ae937b029a02bc878806d074a08b2021c15700b6001435d86270085029e8c980130195010e0ab83a5074e3c6c06c80a700863872026c06f20d5011e0ab805b074e02040b380e300f2001418e804d052e08bc74d81d103b2011c8e6422f863a0e9c0408079045e535c09080d9053e440c880819928a90a7e23680df0c061adc705429780f2038c0b3808102ae0e9c02d804d000a0a5604e80ce809b0c7402680b3019e0a7c29d404d8b420d7418e804d1206053428080af00da08b691989fa809b0c7411680471dc64734a6589fb009908b618e8e9b03a1059e0718157074e0e940b381bb0286240c11781210a02029a071c157074e038c116422f80f20e941f4422d80f2029c0b38891031a050c96c89ff01b204c46f5418d80f20eb2071c157000a1ecc0c690e102ae016c03c835d045a020433585a105d6057c03783cd211e038a116c49b010106361d38079074a06346cb8143118d06361d283a70376050c0c641bb80f20ccc06b8576831b01e4099876329ad059e03c86051bc6050c4f1410d80f2278c6f140a78942129201ec0df0f6500163c387af0f5a00141d38295045a029c3cc803d0d5e12341d2843f094a3d740218309066e071c1cf8f57250e1ddc7af4043a34e050ca2093e8807b1ebc02d8043052a08b40538681070a0e9c00287ad087e168c1ae83a5021a1524283827906a603fc0cc81d1007a018c117866520b64ce2086c2950f5e1eb421f810d04f2059a086c3a70f5e016c1d28295045a029c3cc8681000a1eb421f85a306ba3c6c0c68063045e043401e843d09a9043612b81bb073e10ec086418d8f5e0a5411680a70f320e9c1d28f1b00b6010c02880050f5a1e1c6d981d104ae09340c682ff02021b2c2e5819d01fa15e41578e7d028604c418484391e250a56067800484cb123c0cd802282cf48b40b340058f5e1eb421f8005045a029c1328295052e09e434083a7070a0ab420b86c328a23c642a59287063a1fa49c642ad852e09e41d382ad253248b425342ad8186106214bc3150a0d0a562338331140d09963d7822d074e029c3d6843f0d52406c20a84a5074a0e7a002c7af0f5a1b7c21f80050f52261a122c095011a40f2120c081259908c625b8ce6844f09bc13d8bb484033ea47c1840d1f4107ee16c829b048d07de2ba858883e3009c81041a98bb60b9a0cfc48707e6046491f84550ad6339a0a9c54706ea1ce428188b708920ee403c865902bd043e27f9476815b1eb42dc81f1021e02b43f69377245a053a087c1f100b61eb41fa80c321c62fb40de87590d7a1f5c0a740ad89421eb406f80ad09ce02040618c950a9a25cc3f7809b0fca089c09e40ad9fae02b41a1838102a502b61c080ac81631c0408740ad874e1284a5080b103e21eb42dc80ad0e02043c3d4814f259a08c45f640ad827e0d543ea8295063a0e0c916814f015a06a4282415381be02041d381f10f5a16e40cf8701021e1ea40a78153259a1fcc13588e50b0d067e19c83470b7212340f187a902a61fc43f987db11ca036c04d84a10d4e07c41c183a701be0c74388916726f607dc27081d9033e05ca0f8c05b094216e41d3813f0dca11d41c082010fda07eca5081dd03c203f413281f083f716e41c082010fda037c04084a103f6141428582452852026c113c0f306ba4d02100d317217e129a0fdc6e508ea0d5c06f80810702016c2dc813f1fae08043ea81fb259a030c253829707e907ee372847501fa) (ReplayFast.packedGroup 6 0x4401d805b266e01bc82784b5033a46ac13f848f19ce01c4088810903560de2038c01d001a0664008803b00b64cdc3c485f50b7600542cb84c680df00743c485f50b7600541b385972ada131c0b7405b803a00ec2dd8011002a00340cd8199091e0d9c02d80632ada05bc25b852500de00740ce827f090208e491a9057093e4c22037c01d06ce55b40b785bb0b2e17d43c484c680c700742dd904f0195016e00e803b00221eac006819b091e0d9c2a780630d76520c0b781092ad900ee00e8011002a003413f819900da0d9c01d815b036206b40d7806f0bb60a9402d406f81b2038c06f83fa8077003400891810332049c0cd806d06ce05bc01d806f064211aa037c199024e06740d79419090212e4153814301e100ee00e87ab0076018e0ce827f090250640d8891d003a0f1c2ec8716807712e41538729103203c2008c00d033609fc0cc848f00da0d9c0f083210076018c2bd857d0692094c2b884b70021018e00e806d04fe00340cc819d0336123c031876f074601bc959854f0aa6463c0438043035101be00e800d033201b4247827f0336067403193370f121dbc2dd85f50b2e01bc293904f02464dec263406f801a06643b7806d04fe00ec190819b06ce148c05880ad0f6a170404e88ef0362057a031c01d06420d9c0318127209e048c2dd956d26f601bc29280b100e21ed2058c1ab0ce644fc0ed4071803a1e1c9bd85bb0b2e137c4c184c680df00742a78553219614542ed91c900860b9a031c01d002216ec294852f0aa6021c1cc403b803a00340cc806d064206740cd827f06ce07842cb833d068a03bc17f803b20da485c132816f12be1d2c49380952082173406c403b803a09fc24783672ada4dec0b782a70eda00442dd8529124e176c2a98063010e010c102401180de0282006c00d00da0c8401d8071016219ac03680110f6902c6006806d064200ec038827f00220d9c0f080d7141a09747ef87070161035e00e800d017600ec036832107d209fc1b3956d141a04da026c01d0b76165c673804d0b01032e28e85288163050c805403b817600ea031d31d238a506201dc27f00da00ec006836700c602c4a0c81c301b201a487b40b180c60034008806d06ce02c447780b3050a5202058c01d00c601b401d80a1001a02c40659089250e177c0f940cb8386018c036803b001a020c87b80d880c70074247803b06ce078412f825d28820d04ab682210386071c2e8801d00c6032c8c9884b20d6165c26b858109b233bc10781968077007400680b106ce07842cb85bb01ae00ec28e85270a5201a490b85c104fe08848058001250e1604835825e81af09fc00e83672ada165ca20937b0b76003405881e104be096c76e833d068217042c08069140902c600e836703c2049c23c93ed04fe16ec07390e12ada097c12d83412469004600e800d06ce165c3c387b7002202c42dd827f0176027423c93ed00ca1604073956d21e23b7412f409d803a1edc058827f0b7600e404e874f10961d9204ec01d0072020c06b8ff508420fbc04e40d7803a16ec3c3859701ad02c600e806d06421eac050827f00df1dbc093875f1d623c74248827b0d09004605d801d00de003403683210f6e0d9c2cb80d90b7602c439b848f04fe074407480fd0bee12bc322876d23560eec44b8887024600441d940fd803a16ec1b391072ada087446294530e3d03a600e85bb04620fa48e7810881b30284093876f071d02c600e85bb0f0e165c05887e70bee3fd410980111fc501be00e800d00da0c843d5806f227e01c2037c00d00da0c84037864700e101be037800d00da1edc05d809f091e09fc2128321013a1c0c106409d803a1e1c2cb85bb07e2027406bc983098e145a04fc0d70039027600e85bb0f0e165c35584af0776495c2c0816308b205ca038c27f03b101be00e800d00da0c843db87ab00de02742bc8070813b007403783210f56191c038406f803a0d9c3f392e30235003600e809d057e0e1c0f086a50f6e0d9c4c99485091e17c413f8723001a027c4c187e70a2e17740b1806300de190c058409f803a0afc24785f1290a1edc13f83670f561e1c0f083871326027c1cb88c9062603f4074836701b103f60e286430b5d036600e806301b24b92074c01d06ce04440e281c301b3177c00e82e70546046a006c01d06ce01ac1d085d70a2e003429940d78bbe07d205dc5dd003902c622382da815b177c00e40ab88d2007204ec06d013a00543da40a7803a1774242801c813f00742dd854f01d101c6251820480db055c00e405ba0820b9a021c0270cd900c62a389a2805f0d443de402183aa3b04175401d806205641d3806d004202c402d80710a92010c39a8159004200bc0368385003a0e9c0cc831d1eba1504693943e80e30564010922d00d9010e010806d02b248b4038402180b600842a4801d0a0e0d4c0368159074e03fa010c0310dca11d40ac838b0042127402d80fd013e0e0498b87ef0f9e1fb47eb8857018602b400e83a70e6a010c871850b071a2fb486391670d7a1a042cf8717074a19642548785028649742a6409f80b60fd404f8043094d027e20b806d245a0562036c06d02b20e9c2714071805e0f22036c06d003a1e5a036c0cf08e605641d3802f074a053c036826b1c7d01b600e839a805f00140ac401d82b200bc00e800500620e0c02d83a700da)) (q (ReplayFast.packedGroup 6 0x2b41d6429b815a3e6a14bc70d03550a561b9955d12162f6a145d06b0b01075e2bd81d6836b02740da42858aae0eb2141cb87037a2aea135cfbb14f5099605d8dce84c315fc2bd847d2a820114194403d87fa00f2125c4a3000d092604280830045071625780ef010215342ad8129038a376a01bc03712ca0d6201bcf49006e3d620c4c395107620e442987e50f9e151c040855b027a06243c24245884206aa118c06f21ca121c4b6841b0ed248fa01dc4810d461a6401d41758c820f0a073c4af01b20064073811f24ba00ac2878212812f0bc404b41518c1205d202bc02f18790106020815100ae39ba03ec05500f905fe0bf8393005d08be3af8e96845b16d401741958186069a0c7c0bb1ea905fe19380a0803b00747ea416380de058c22a853482b702c40e8415384860f3c00141379f9e325401740c58886063a060c0c10189044e4f08da4821f02b47964077815a3c42021c647008501ce03982ea805f036406b802f014201dc069d3f3156501de9f982a906a22b7a017c0bb00ee034c017854d01020dd40898351021d044e001839103de20e407987e52606056a017c02f00ed034e03b80bb01b202b4089807706a20dd4800839101a620d494c85e9180a0b4c5ce407781ae01dc06b80b101762acc0a991f521c6239405b89a50fe6512408591cf02fe0fc409b417f815a153409482871bc5054e05880bb0eb245244d4810b026e153404086d2826f035c06c8c3f25322f9c25780bb015a05fc61791351226255203bc23d186e2acc94c8be701ae02b405d8ab301b230fc3998137119a459ca158bbf165201dc06789a51cc104de55985b9070248543ac8fcf1f92512494f921f021602dc12489a4805f02ec06c80ad005e04dc089cc7b02a62f5c56f92990b7230342598112826f00bc087c0d901ae2b7c94c85b9021e30342598bd70227242c5d2402f86a20dd41c888351f923f3c80080b1017600bc085813702264a7c97491f5243e02dc25787590d7a3014a278194826f0dd4800802f02160d441c888371fae20d47e480b10176036406b80ad062e45243ac91f70abe1cec09b402f86a20dd41c888390fca02ec06c80d7015a00bc18b84af026e0f3489a890f01e6050c4ac804a83af12d40eb4225813a40ca10ec28304c2494c19c821b816a0402094c0ef0251001e0af800705d503f6559929917cd003e07e800e841f057c17581ab02960c3c2df420da06e510a100c08305d507ce23d83e4826736e40998f5483bf181421081f2818b2b2c0628a7a83bb01bc24341c786ea40020bac17520f60ffa0bfc157119a4824a518b2903be2efa09bcab315962b7c1ba83510b1e40041c8817f106e3f5c81393ad15221cac09b41b18d0a305c0898aea815703bc0554195931e14220bbd443205e05da0acc46f29f9050633a86b8818f02b47d140a7a88a562ca2282ed0625021e027816280ab02ec02a80a70c2e031c04380ad022a3b64102408780aa023c29e814080ab056402a80ad01760654043879900aa027405d899d20ae147c4fa870d29d21c9c25781c12a0a0b340e9415980aa02b405d90890329021e02a80ad0176021c2f186210a3e057a043c0bb015a027402a815901b20654034808723221cc493c851e82b3015405680bb02b20656003815e82b3388402a80ad017606c435886b506d205640ca8200836317b428f41958a9a184a0a0c0ad0176029c30b8707251e031c02181ed1f4627d43c687991f421c640a0818f1b9e38e4a7e88b925da08ac25e82290e79050685e81b0814f02b405d819f133a029a03ec0ad017601f414d820d014e00fc1f08625053600fc107407d83ba086c0e68141015a02ec7ce807d00fe035c0e381948437077405680bb033e00fc1f08625041f083c4258900841f02b405d81c92221065616c8194841b42f40eec0ad017602046e74195844a091a063c7072041001e0ca83f7000612bc07e80df0b02031c1f08989000e07720caced907ba06541ef85e325560baa102c205033d07c610a84c31ef504a607e80df0251067e0f8819e835306a47964205831e06c60e781b082d728140b541d782c60f1c0eb41fb81fa15ec33c92af0a4d07d611281fa83e307c40fa8f7c8183030c0608b9283eb10047c641f1833e101c2068f7483bb037c0b380090769076e14681aa83a301bc80341c581fa010c0f88690838312bca6441ab83b206ac0ed41bb82be1e1c07e81b908521c3a0dcc4cd27a906c67aa8f4908023d320d4cf2508023c7a0cfcf7b1f16100c7cd401d848a00720cec2310039043e087801c8327067c00e405f80be0072025c04b003905a60b4801c82e73fd400e4125824a00720b6c4f9003905ae673801c82cf15a400e415d889600720adc21b00390566216801c82af05b400e414f8d9200720a6c4b10039051e3a3801c826f21c400e41318f8a0072096c9270039046e411801c822f1dc400e41158bee0072084c3790039041e7ec801c820355b400e40ffa252007207ec5bb003903be2a7801c81d3155400e40e38aa6007206fc591003903663d5801c81af1ec400e40cb89320072058c5d1003902762cb801c80e3165400e406f8b26007202dc01d12da08c201dc1c109590046323815c801b00740068597091e06640cd8011002a00ec2dd805b266e17d43c4806f00e2153c263810880e30074006819b0332) (q (ReplayFast.packedGroup 6 0x4e542f98320807b000c33580bb015a1104041808501ae01a408a9121279a048c82783212a82045a010c0b10006001c041808501ae0274056836700220084166811101da03ac08f85450712088c07c86f900aa28c42108d6c804302c4003801102160d9c0018083010a01e405d809d01b200040bc817d002e15ec01d80210d761c8416994c901f203cc1b6888d284e238201dc0b1013a000c04280830002005c2bd8179038600441b380bb0842204ca61803b238a03e407391ae807702c405989b308f600f2008c0b10006020c04280bb013a0364008800102f205f400b857b247e447c9dd80218af602ec001822f004202cc118402181620274001866b03ca008400c84c7246e19e415b402186ce05bc4af8100802f02c49788570802302c41b380030106021405d809d059a044400c84b7033a15141f78223246e00ea003c0b101760274001866b015a0ba4175815f07e206ac0038367002e00fc16681d500420bec17789431432452411f803b0022040201fc0b106ce005c001866b017602b4175815f03560fc406b817b035a18a423b8a1906e20e7429440178162000c33580bb015a0bac0af81ab01ae027428d814b03aa51ec23b800105ea025c4b640078162000c33580bb015a0bac0af81ab013a005c28d814b03aa0004771803f0b0211c4003401781b2005c49594352a39005e05d80ad00fa005c0a1860480fb035ca7389a517d901a61f294730309016635d819680ab000c3c482ed047100fe16582c9020e471201ec0bb000619ac05682b703ba0c0c409402981b2035c7f08b3080234514324908e800f000c33581d901ca0b2418f90968007035c04080030052001c18b85b901b204dc41a92990b6612cc5d482951825000e01e8707016200a4003831725322fa49f980a10a9a00f433186670006016401780c3037a2fb4871897316fe1af43ac809b0022075c91e807d0a5e0744801403d8052001c18b8059007a0adc35e8bed018600ba01ec0b1000e02ec00180ad007a05648f292bf01b600fc142403d815a001c05d80550d4e0164014819f013e18e4034803d052241ac2b0821f1c81036e0588059015a05648f292bf007e083c1d6405980520e9c143800700b20c5c13386e501024ec415a4059862e0dcc228404b816202b41979510805b02b422a869703b900a606c81a302ce012c03686e5005200b4a1588cd1f9e4c5c02b402d8346059c02584c300da12f494c8bf10006020403680ad005e4ec4061828304ce2fb402c838703321af435d892f2672375a014c029034601b40168b31002a0a0c017402d83460204261806d005a0d9c1b18147161100b639980290346059c025806d0dca015c04084c3015a4c5c06187ed0fe221947eb87db27f2036c340809b0232134408040298346059c025808109861b9401793172762030c0de87ed0fe22fb44b98fd710a608b4140827d0e663ebc40a93f90696228c444817f005a00a2140c06d186a2cc41b3817e845b068c040806d097a02b4a158c35014608540bf82810292383a0fac11903e907de06c81f683270a34116402b81be00aa037c06f03250bb607189ba808b0e1c0224185815a06120f8c57d03e105961438164830701bc29a4027804e060a0bac06102e906e607181b880b7006402d42e981c64f52173c0e310090b7e335915e85b7038c33042d98cd6496a0cfc441033d0b4e4878006859f03a41fc42cd851a23e2161c0cb09050afe07491348577037c93142b9805e2b7215bc0ad0e2d0ad60178c78856700bc5a5426f805e2e8a0e0c0ef038109b6077817284631a9c07f422f81be13a2116c0ad060907c62b7840a8347068c13a826f0986059c0258081116e07c41b1817f045a206c800800301022c1c94c8059164508b68008b9b12161dca0f8c1f1001a40045b341f1a0022c5a0d1c167009602049d8802e82cf012c0408007062e130c0b381a3040a09d445b822d06c607c2116c93b153507c600383170346081496d883b0fb609d4a8e84c301024c6c08080f303dd068e0038317015a0a341b3817f03e223e4a50826d034508168008a7083e3400456a417f800e02b422e813103e1059e0368007062e130c0258081015a1b9447d8abb028e2a2c1b1816714ee05fc54e831b053a0ae40df8a6110362ac40f8c0bb03e106fe7f0802e82ff163439984c3280e1d848c288bf11823a5c0df85651f9221947eb832509961c6c3d193f9042a0ef42f0416780da001c18b84c3028e2a2c0018059153a08b48c2405983320e1c2e1845f008a3b2405d817f00b2372a0a3c58d01ee409c3f1813c8097001c036836d06460cac1c0831700060dd455d837b06fe08bc3998faf153a29dc05088d310420114a578a8a808b06641b1845f06360a74180914d12d9001e05d80ad000e023c0bf853d1f1602040568007011e14f402286731b9d011605684dd015a0812003c0ad01b204a400381c102be04240a182b2800f012c2578007028601140b34007809604a405680070096036401382b3028d012e05880ad013a12bc4ba812900060204036804b056a0f641ed847d04624c541908db8856b02b40e0815f02860be2025c0ad01b2104c353846f00950ace05880ef262a0aec26942b19c6a399c0978e28855f111472842ad845e049418b42a7a2ca045c35d42a583960baa151c29f020a0c8405686fa853f) (ReplayFast.packedGroup 6 0x204c2938021008a17c47719120804302c42bf800700221b5410380170176027400a84c7001d005e05d80030cd602b41f88200802b000c3358007024a4e3c00a845d0af6113400886f90d7a00bc05d80ad002e00840af844101fe01e4042824907ce050c01582ab0e2a03c40858523006200cc2da803b062e125c42f87e50a8e04ea01dc5b7051d00ce01780c3062e02ec00180ad006608ac2a38f7b1f3a07e40bb4033800619ac0288033007600f42628f228067151c05d80030dca3a0477880330c6a0542018c0030cd602b405d815f038600c201ec0bb000619ac14d403b800619ac0568e92806302ec001866b015a422a015c003015a19ac05d815f010a036406b83210d76074c0c583a3032d008606b80030cd641d41e883cf036a062ca404017800619ac092938f0afe036406b80ad04aa093c1d883210d76005c83a8046802f093c12a86f90176000c33580ad02be03fc0d78249029218aca3f83c68023001c05d80030cd602b415b825f0022057c0db80170476011a00bc00704be02b4001866b01760adc008815f035e06dc04284410336081c04e80d90096005c0a181490382087419e834105aa146402c40178162000c056866b017600440af8085247a081c06c86dd086209240da928b096e1db40318224802302c4103809d0c42090c18c80110b0212bc25a83e5263a059402483350201004606c823b028201d40064007805e02c400880ad000619ac05d801702be0b6c00386bd056e027406c8021038200ec025928b0a5a00c472981c3007a00ac1b182dd12a60d143b68feb007d00f6001866b017602b4220809d0dca338c7348e5b1cd638ac28c8e7120dd00ae06c80d7125e069c482812b005500ee00b80210382004400180ad0cd602ec0af808505b6001c35e82b701b2035c11d8101022e0d2c35d94cb00d2027c01e892f034e2414015c94d0d8a2c1a010c011000602b433580bb002e057c04282db05ae001c35e82b7013a050c010804b00d2115c0da94ca804302c40088003015a19ac05d801702be021400386bd056e027401081090056464c28e92370b02336406c80ad032a35ea015c0b1002e000c33580070d7a0adc00880210212051406b8143017602b422082db05ae027406c80fb098200ac311803b01320d0c19f834726a603e428c831b09561b34029803f81ae0184a7385b7037a4a6401f844f16d5018605d80030cd6390c9988e44807f036406b94e7027e4a7c0de92990fda2ddc45d8b6e807b02b4732403b802202b4001866b0176005c16d82d7000e1af415b809f00fa0c6c729402b8d7205040d2402181b24a2c296861f10f500460588003015a19ac05d801702be021422082db05ae001c35e82b7013a0b7c34c801100aa131c29181110386422a00bc0b1000e1af4001866b056e1884340803d007e008404e80d9015a005c18c802b084200ec2c084af263a181201dc621047648dc0a081e308a500ae05880070d7a000c33582b70c421a0401e803f06320084056814d0c1e041c030826d022a46ac01d9120802f02c400386bd000619ac15b86210d0200f401f80210176036405683ef1372005c2bd8813047607cc08b802a802f02c4001866b015a0ba404180bb07de26e42f780070d7a0adc3108681007a00fc04e80d908fe005c7298097036e50ba01fc003015a090c51883ef19ad00f606c80d7000614e44d2837506a20e4441b80531fae0f3434a80c0804302c4001866b000e1af415b862101ae02ec04e80d9015a050c0248145004200fc03083e508de0cbc1f782e929d200f42958759012e030ca7390fa812f035c056830b1c8101860588621013a036400183cd095e1bd201fc0b1000619ac15b8621013a0b7c11084ed07c90086001866b000e1af415b8021007600fa010c04929960b2405a40078006001c041802100c2070c04b8ee301aa02d408b40d58162000404e826125e2160428084af238902d600180bb0cd602b406a4097800e01840e180210006020c04280bb0cd602b404b80b501ab495488840b58176036406b80030cd60704061803129ce1aec16082d126d2429a04bc0ad00060b6c04b81430169025e04b86e30bca19e433d818b013206d205ac0b1000619ac05d80ad08820b6c04e8e55055e1b8c28d925e80c302c40108003000e021405d809d01b219ac03083ef084201a406a8143016a070404880db056e14b4018907d0a360ac206dc0b101aa0084003800300c20fbc21080d70286070404e80d928361b8c2f2925f0e9a146c01880db17da539a06dc0bb1c5e390c0978e22806302ec06b80c30a12539c01840d58162001c001806107de008404e80d50dc61e2c33c867b25e2026412440d581ae02b404b8f330186539a04fc0d90a724a2c05d80d70af605042fd82bb01861424a7385470e663cf204bc0ad1cc501f605d8123074648fa034c0b10006020c04280d701760274335804b08ae115437182b706de08ec20e81b50e11018605880210006001c041808509ea02ec33580ad088200f4293826d0a5606742bd84b500d214040c1862d0c96194c03e8cf900c20fb4428916d046a122a03ece5f1e560354709403d8162000c33580bb015a11040418085013a00f41e683cf00fa047c4b69121083a140402f81630df2195a03ec0b10006020c04280bb01b2035c335812308f2118c00c852503a6)))) (q (q (ReplayFast.packedGroup 6 0x12bc33a82bb060e021a00ac0b1095e03bc36d937d0a4d0046000817900ea0b9c484814329f613aa007c215015a02ec7bd4009879a032c3c3943305ce241c0ae4007815a02ec7cd400381c604849c44001800600041a88006800300240018001011e036469593f31535002600183750002023c2d8853f05521d7c9f99215064a1cac87c800906360042004c0d91559001e00082028007000404780d901ae000c9f98aba800700241468001011e02ec001866b015a001c353823305a60d9c059937b1036246c0c98231220e077a005c8e10f9e1ab2003c00906ce001c000808f01ae4f641bf93f30c9a237c4708ab115163f5c41387cf0b1e05e40058681273a050c37e81611539002e004828d0002023c06b80030cd61e543c783250e563c2c033831b15390026000808f01ae003c0df8007800e0024000808f01ae14fc005800fa7e62982005c287000202ec06b80030cd61b94005876f10223cfc7da827d102a1fe400782ab02f205c4774400f80021dbc05d80d706423da2005c0d901b9002601781ed0002023c06c80d7000619ac00380091576040c1ab82ac8013030c00093cf011d001e000808f01ae4fcc53b400181b2035c000828d050e001c0178009001e29dca698af707024c5c6ee87ed16f63f5c0058faf16fd003e017800700020a3406b81bd1fc22982004c02f000e0004143828d01b2035c0148b86800f001c0008287051a099c06c802f11da2a1c1348a70800f02c41a880010006001c01780090db61d643b5400b80021c3400b8003059e169a004c02f04ce23b40044007821600041338395106a3f247e7870d000619ac1ba802f0c5e00240038fff0b1e002c08d82cf079a02ac22b824880170a1c1354009838e0c5a003c72b0002099c1ca802f10721f941a8810701e61dac3bc81388003001c0008891016200242578001000e02ec001826d0db6022c0264009800e000c004800b001e108400e400f8162002c0038001112202ec06c816b011214aca7486530eb2003c008c0bb000619ac0569110801f02dc06781c301ae0c8403c802f26720db4a7d80f321c64e8418b941311c1002e058800b000e005c000800921e2224406b80bb000619ac05682e905d6057c0d582d902a60f3c190831902c60adc02f83f328360a8412c809300460af4078400b8012001c00b800121e200b444880bb01ae000c33582df0462085c0b5929308ee076a004c007019e02c4003800f0002224400b80bb000619ac05680090df21b5c12b816b004e002c1d1815f0a52021425b81ff0b7a00440c0826303860082004c001000e224406b80bb000619ac05682b700120fbc00a815f052e002c3108321049a094c12182bd07590056001800907de19ac15b8007001e000406c8421002a4a2c296876d005600c4001866b015a3ea405d80ad0ef63e82018c0ad1f6100ae05d80030cd600ac3bc8777053500ae05d80030cd602b47d5877d1f45008605d80030cd6065a00ac0b1013a120402a94b0801f000c335897d07560ada000c0070002033a005c8790005002605d80030cd602b4220818505d5000600380170332000404a800b0012008a005c0b1000215ec2268199070e001c05b80bb000619ac005805b023e0f9c1f78529005e09dc3ac876706de0adc35e85b510c21e82000c007002e42640588199070e001c00b80bb013a000c33580ad0012008c04681e704ba1af437c86d7004e16f402f800f02be110400880010386160428c851b2461004605880d70176027406c80030cd602b431581d303ea0a9c25e84af0b0200d412382511aa645c4115400f800e0234056805f05c202dc27a80bb000619ac0108625238a49a40e9831b23260d64115800f046e08a40ba8f070efa3c02007cbed14b9002605d80030cd602b4004808502be42040ea40078162005c05d809d000619ac0568007002a003c1c381990dfe0d0c1a381e70b024bc40f889b90045003e0588007040e004437c8015004e005c05d809d000619ac05683a3001e057c02580850056048c2b8802303ce1b740a186db015a000c33580bb02be00cc0db825b06da00c405d80ad1c4e38cc0978e60806300bc05d80d901ae02b40618317020600c410282751e5900ce05d80ad086d00ae0588003015a19ac05d800f02be021404e8015000e081c02580110df2009c1d18017003212dc9788529067608e4827821a801f001c10380110df200540138003079e02c4003820700221be400a80270c4a000c1eb80210746005c05d80d70cd647140078019096e17cc29283210489003e0038207002a004437c802700060f5c00b80bb015a003c091802308421b740a1810d1bc636ac0978112804f02c404e81d70d3d0086058809d00060f4c257869e802b02c400380110daa005c05d809d01ae000c335857b0afe0084013801508b6131c004812300fa14a4015842107ca06ac0b48105064100ae05880bb0af6009c00b800700221b542bf809d002a131c091852900fa160c37c8edd00420f9c226802f0d7a035c0568109005607d401885b7018623fc64a40318a8e0c5a015c0ad000619ac05d815f0386011a013c0b10afe15ec00380110daa1be405d809d01b2000c33580ad008a0e1c0cc86ff09e60d0c0f380f9024a1aec02783c7079e18ac013815f038625b40534021816215fc2bd80070176000c33580ad0882) (ReplayFast.packedGroup 6 0x2acc0f5883308c9003e00280290006002c0178a77001e07843f3827f02f21c8c0088fc6801f0014014800300160c5c5588365001d00be0028025156100a60028003005200c4017803f1ab60ae2018c005000600a402f83170312151c3f392dd011e038c0184029800a002c3c38029004e01d496e8045011d00a6002831700061f9c0058365005200cc017800f0a6e023c01b807502f21c8ca0c80118d3a02b40084037800a0142019cc9d10721f3c13d81890a8e14dc3b0808f02da00c60568036805300141ba8049193a20d47e4804e804b356c5594023815a063a005c005062e151c005802301ee1ce41ba8025019a51dc3ce88b70a06023c41b8839010201ec40f87e50d0e04e414c810b023a00cc3f0858b0419008e002803b0dc22a42005c005062e2a2c39c80f700060014545803d15622acc01486c3001a298404480a304f2107c90188b0800700143c3800b008e0c5c02a8547072a20e43f292dd011e02ec0568031000603cc0a18139027a042c03c81b903fa013425a870f07e5000e02a8957120602a4057802300061d643b4883f0e5601fa018c055072a20e43f2883b0fb602040208030808f002c0238055800a01d43db805e808f00140058395106a3f241ba80470092013e8ed8aa2808f0014005839510721f3c05680bb062e013c02385470f0e1d84a0387830e56196488588c5021e07244b282a5061e06ea023c005029e01d40c4804700a33efc15c404f8142001402787b700ea4b72027c00500be4b72005c005062e151c55985b50016023c02a872b009e082c54e404f809e0014014803c809f001402a803d15661b0c3c380bb015a3e7c0278051008a1d4a02ac005007a2acc2da8317118a36bc3408a61076e09e453b9451153a07dc3b485c3017602b42178a8a8017001401e8ab30d86210447188b300161cac4628daf0d022914530400b800a00f455986c300162102029c0cb01d20f3415f84f709dd010e3b7881101763e8a01cc27914c100ae3c3807100d600aa01bcf5512ca3cb2019c0e30f9e219c26784ab295a014a018c54d012d006e1e680cb01d20842002c005018601b40688c9527ce3f3c02488350062006c1ca8063132a242c01d401b80da00c400280c3279e023c871875917da1af406883810b6e006c0198387121606640168037007202fc12f9013058e099c0e481cb023e090405d8064807300e42a68081105a004a01cd4c721c2000c00490f1097d00de0028c950fe21f443ed80c30b6e00bc22793110146124c133897307ce097c99c8081022a02b405d94c7133500c600280c317da00c400d8095004d00c60028c951f9e20d406193cf011e438c3ac80d1072a16cc4ca8267007600dc0188179280a1bf201bd48900f900c614e82670752235c18d81a1058e475200fc80b0411004e0568264800f156c00340058132004c002801f27e6023a00fc01f00620acc594827b193a4a642dc82c5106a2c6c05b8fcf1f9251248fb8271243d00c63c380270f6e00344bb8423006216e494c80fd180a2fec13d8c9d0312162c162883501c601a405b8fcf1f920164226944923ee12dc2b8810b0eb24e22018d2990091007e2dc801f0062015c02d821904dd00c694c85b9019e4f6c5be8b6d04f6327441a8fcf1f92055ca2491f7173a042c3ac81890a8e000c0718059247e12dc2b8816f007202b40fe401f85664f6c57e401380da026401880130102153401b834f04ea007c41d83610fb60106079931b12ad00de018801300ae09e42ad80010ffe02ec2a6829b008601ca018c08f19f6034a009c03100ae038c3c38037019603f49ed8b7d002615ec25782c3047a30dc0228bbf0a3a0a22009c03100ae00dc9ed8b7d01fa09e43c38071006a010404d895701c6032c3c38009008a08f40098f2d20d63d540e481fc8083038c06587870012011411e8c37177e385407b81431d2100de018836b00ae09e4071878700e230bc051868f015a16e41c080fd01920f144578b7d016e02e405e86bd0d821afc1c38037010a0d0c05f403781fa30bc1b589db0f0e12bc11e8c370fce3dec70a803700820efc07a8e90806f0e042dc872d0eb64852018c0e304ea007c41a883b1f9e3f243ed809d0b720164a24929f23ee15ec25b84b5021602dc3ac852b07de0fc402a87e7015a00c404d8143031a0382018c1ed006e1e64018810f0ef23cd2018c03112ca1b7412486fa806f255c0f688c524aa00dc115405581c6032c02a870f0a0201ba04ec01f02ae20d204cc06d0059025e040813c812b1e1c0164073815a03140e681a880cb032c032815f05d60ba41e8851b02a6056c011406580ca01ca049c0b112e9000600081c480870004021408d800206c2045c00103f502260008190810f00040aa4085816203e2041c0b10425006e000801a80ff02c40c3407d8002089a03ac0010b5101a6058849480cf02c436d406380021e6a030c0b10781017e000896e80b700044b0405981624ba202ac0b107c5014e058852880a3000480e404f8002406a025c0010d6901260008848808f0004555403f80022a1201ec001157100ee00082e4806b02c42c0403380022cba018c001052500be000807e805b00043da402b81620a2a014c00114ee033c36f8ab3015a1b1a007c1310986003a013cff30019008600083ef0c8e04a4125401d800219e436c40178002)) (q (ReplayFast.packedGroup 4 0xd4c00488df03650026002803d1016082419692011565001e007827b000e000c0168011001212bc4bb878701d2037c0568013064201dc00a802b002e04cc34481431d09005e9f681cd0032020c84540158006003c00380e902e6005415184210775004e001800f04f6001c07480df015a00b43c38011095e00d41b58009193a20e43f2801d00ee004c033808b0df61da40e68017221d004e3c3836b0012007406f84af006a042c015811f002601e412481350122245a009c0130d11007625780df003a04b417a82f10109007617b82f30109004e3c380df095e00d4074814301220f544b6829e80230284052800f8006037c016836b001e00ec1a680110a9a02041ba82a903de023c07980ef095e01740494011800a000c074802d001e00ec1a6836b0f0e037c1ba9477055220d40478fc910ba12bc0048035089a004c0088115057200ac010806126fe007401f8049070e021417f863a802300140084013800a019c008c75927420ae2007c0030a4225dc1e580e90142049c3b78087011a33fa005c00500ea00e2003c0810a9a001c00981cf0045000e016800500160d940018787062e151c014802f14ee003c050875f0a6e2a74490802703d2022405d80ad018e3e74171804a801f0014014803d00062ac418b858b001e298404480a304f2) (q (ReplayFast.packedGroup 2 0x6a004c005000e2ac40168003001225dc545800f001a009453b400f800a2ac401e8a61001602241a98ab3240207ac196801f11610026050853f000e00b40018009079602b40214009800a028400385b1007a00b43c38a8b2ad62a74004802714ee09cc467895d01910026002875f007a2ac4530800b0112) (ReplayFast.packedGroup 1 0x3680050006001c01e802d00120034000855b029e0284005875f11b62aca006c0530286)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34006 : (runProg 6 (evenMask 217) (s34006,get4 s34006 0) p34006).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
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
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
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
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h60 h63 h64 h72 h76 h78 h79 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s34006 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,Z4568,Z1114,Z1114⟩,⟨Z1820,Z5676,Z1820,Z1820⟩,⟨Z2522,Z6977,Z2522,Z2522⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3759,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1229,(R Z5229 u79 79),Z1229,Z1229⟩,⟨Z1971,(R Z5826 u103 103),Z1971,Z1971⟩,⟨Z2734,Z7231,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z502 78),(R Z4212 u79 79),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1401,Z5425,Z1401,Z1401⟩,⟨Z2210,Z6288,Z2210,Z2210⟩,⟨(R u128 Z2874 128),(R Z7606 u40 40),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u84 Z924 84),Z4406,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5536,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6640,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7744 u40 40),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1142,Z4604,Z1142,Z1142⟩,⟨Z1848,Z5708,Z1848,Z1848⟩,⟨(R u113 Z2554 113),Z7029,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3800,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u93 Z1287 93),(R Z5249 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5993,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2772,(R Z7335 u40 40),Z2772,Z2772⟩⟩,⟨⟨Z558,(R Z4234 u79 79),Z558,Z558⟩,⟨(R (R Z1462 u76 76) u124 124),Z5450,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2233,Z6436,Z2233,Z2233⟩,⟨(R u113 Z2928 113),Z7645,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z971 84),Z4450,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u80 Z1649 80),(R Z5561 u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6752,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7800 u40 40),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,Z4666,Z1167,Z1167⟩,⟨Z1865,Z5732,Z1865,Z1865⟩,⟨(R u49 Z2591 49),(R Z7110 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3859,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1342,(R Z5270 u79 79),Z1342,Z1342⟩,⟨Z2145,Z6076,Z2145,Z2145⟩,⟨(R u63 Z2792 63),(R Z7493 u40 40),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4327,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1492 93),Z5476,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2254 60),(R Z6500 u28 28),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2979,Z7679,Z2979,Z2979⟩⟩,⟨⟨(R u84 Z1028 84),Z4489,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1730,Z5601,Z1730,Z1730⟩,⟨(R (R Z2456 u40 40) u64 64),Z6839,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1198,(R Z5211 u79 79),Z1198,Z1198⟩,⟨Z1943,(R Z5790 u103 103),Z1943,Z1943⟩,⟨Z2660,(R Z7145 u40 40),Z2660,Z2660⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3883,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1360,(R Z5292 u79 79),Z1360,Z1360⟩,⟨Z2178,Z6156,Z2178,Z2178⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7542 u40 40),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4370,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),Z5515,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2298 45),Z6564,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7712 u28 28),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4524 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1761,Z5645,Z1761,Z1761⟩,⟨(R u49 Z2505 49),(R Z6893 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1119,Z4575,Z1119,Z1119⟩,⟨Z1827,(R Z5682 u103 103),Z1827,Z1827⟩,⟨(R u49 Z2526 49),(R Z6985 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z194,Z3763,Z194,Z194⟩,⟨Z1236,(R Z5235 u79 79),Z1236,Z1236⟩,⟨Z1975,Z5843,Z1975,Z1975⟩,⟨Z2747,(R Z7249 u40 40),Z2747,Z2747⟩⟩,⟨⟨(R Z509 u76 76),(R Z4218 u79 79),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1405,Z5432,Z1405,Z1405⟩,⟨Z2217,(R Z6372 u40 40),Z2217,Z2217⟩,⟨Z2878,Z7614,Z2878,Z2878⟩⟩,⟨⟨Z929,Z4415,Z929,Z929⟩,⟨(R (R Z1604 u79 79) u127 127),Z5542,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u45 Z2332 45),Z6676,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7761,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1146,(R Z4623 u103 103),Z1146,Z1146⟩,⟨Z1852,Z5712,Z1852,Z1852⟩,⟨(R u113 Z2558 113),Z7049,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3820,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1304,(R Z5253 u79 79),Z1304,Z1304⟩,⟨(R Z2082 u72 72),Z6004,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2777,(R (R Z7345 u28 28) u40 40),Z2777,Z2777⟩⟩,⟨⟨(R Z562 u76 76),(R Z4239 u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1471 29),(R Z5456 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2238,(R Z6452 u28 28),Z2238,Z2238⟩,⟨Z2942,Z7655,Z2942,Z2942⟩⟩,⟨⟨Z988,Z4462,Z988,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5570,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2384 45),(R Z6768 u28 28),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7805 u40 40),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1178,Z4688,Z1178,Z1178⟩,⟨Z1869,Z5741,Z1869,Z1869⟩,⟨(R u113 Z2605 113),Z7115,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3866,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1347,(R Z5275 u79 79),Z1347,Z1347⟩,⟨Z2156,Z6092,Z2156,Z2156⟩,⟨(R u63 Z2801 63),(R Z7504 u40 40),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4338 u103 103),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5483 u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u12 Z2260 12),(R Z6516 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2991,(R (R Z7689 u28 28) u40 40),Z2991,Z2991⟩⟩,⟨⟨(R u84 Z1032 84),Z4498,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1736,Z5612,Z1736,Z1736⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6848 u40 40),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1203,(R Z5215 u79 79),Z1203,Z1203⟩,⟨Z1951,Z5798,Z1951,Z1951⟩,⟨(R u84 Z2670 84),Z7155,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4194 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1383 u28 28),(R Z5298 u79 79),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2183,Z6188,Z2183,Z2183⟩,⟨Z2844,Z7550,Z2844,Z2844⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4382,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1535 93),Z5521,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2305 45),Z6580,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3045,(R Z7716 u28 28),Z3045,Z3045⟩⟩,⟨⟨(R u93 Z1083 93),Z4538,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1770,Z5656,Z1770,Z1770⟩,⟨(R u113 Z2509 113),(R Z6921 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,Z4584,Z1128,Z1128⟩,⟨Z1834,Z5689,Z1834,Z1834⟩,⟨(R u49 Z2530 49),(R Z7001 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3769,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1245 84),(R (R Z5239 u79 79) u103 103),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z1998 u40 40),Z5858,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2752,(R Z7265 u40 40),Z2752,Z2752⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z4223 u79 79) u103 103),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1409,Z5436,Z1409,Z1409⟩,⟨Z2222,Z6396,Z2222,Z2222⟩,⟨(R u128 Z2883 128),(R (R Z7635 u28 28) u40 40),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R Z958 u20 20),Z4427,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5549,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2356 109),Z6696,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7772 u40 40),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1152,(R Z4632 u103 103),Z1152,Z1152⟩,⟨Z1856,Z5719,Z1856,Z1856⟩,⟨(R u49 Z2577 49),(R Z7057 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z292,Z3827,Z292,Z292⟩,⟨(R Z1328 u28 28),(R Z5259 u79 79),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2115 109),Z6024,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2781,(R Z7351 u28 28),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z574 12),(R Z4248 u79 79),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1477 29),Z5462,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2242,Z6468,Z2242,Z2242⟩,⟨(R u60 Z2957 60),(R Z7662 u40 40),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u84 Z1019 84),Z4477,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5577,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6810 u40 40),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R u128 Z3310 128),(R Z7815 u40 40),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1190,Z4702,Z1190,Z1190⟩,⟨(R u45 Z1879 45),(R Z5761 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2615 113),(R Z7121 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3875,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1351,(R Z5280 u79 79),Z1351,Z1351⟩,⟨Z2160,Z6124,Z2160,Z2160⟩,⟨(R u63 Z2807 63),Z7510,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z747 u16 16),Z4346,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1504 29),Z5495,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2270,Z6536,Z2270,Z2270⟩,⟨(R Z2995 u124 124),(R Z7700 u28 28),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u84 Z1036 84),Z4507,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1751,(R Z5625 u103 103),Z1751,Z1751⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6857 u40 40),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1210,(R Z5220 u79 79),Z1210,Z1210⟩,⟨Z1957,Z5805,Z1957,Z1957⟩,⟨(R u49 Z2693 49),Z7168,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4202 u79 79),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1389,(R Z5305 u79 79),Z1389,Z1389⟩,⟨Z2187,Z6228,Z2187,Z2187⟩,⟨(R (R Z2864 u40 40) u64 64),Z7571,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4390 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1555 29),Z5526,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2315 109),Z6596,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3049 u124 124),(R Z7725 u28 28),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z1099,Z4556,Z1099,Z1099⟩,⟨Z1800,Z5661,Z1800,Z1800⟩,⟨(R u113 Z2513 113),Z6952,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3555,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1137,Z4598,Z1137,Z1137⟩,⟨(R Z1844 u40 40),Z5696,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2550 113),(R Z7011 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3793,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1260 29),(R Z5243 u79 79),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2067,Z5980,Z2067,Z2067⟩,⟨Z2764,Z7308,Z2764,Z2764⟩⟩,⟨⟨Z528,(R Z4228 u79 79),Z528,Z528⟩,⟨Z1440,Z5445,Z1440,Z1440⟩,⟨Z2229,Z6416,Z2229,Z2229⟩,⟨(R u49 Z2895 49),(R Z7639 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u84 Z967 84),(R Z4438 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u80 Z1640 80),Z5555,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2360 109),(R Z6737 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3195 128),Z7789,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1156,(R Z4643 u103 103),Z1156,Z1156⟩,⟨Z1861,(R Z5726 u103 103),Z1861,Z1861⟩,⟨(R u49 Z2587 49),(R Z7087 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3835,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R Z1333 u28 28),(R Z5264 u79 79),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2128 109),(R Z6060 u28 28),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2785,(R Z7375 u40 40),Z2785,Z2785⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4320,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1486 93),Z5469,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2248 60),Z6481,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z2962 60),Z7668,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4482 u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1712,Z5593,Z1712,Z1712⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6831 u28 28) u40 40),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R u128 (R Z3314 u127 127) 128),Z7835,(R u128 (R Z3314 u127 127) 128),(R u128 (R Z3314 u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1194,Z4716,Z1194,Z1194⟩,⟨(R u109 Z1917 109),(R Z5766 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2628,(R Z7129 u40 40),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z365 8),Z3879,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1356,(R (R Z5286 u79 79) u103 103),Z1356,Z1356⟩,⟨Z2172,(R Z6140 u40 40),Z2172,Z2172⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7531 u40 40),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4356,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1527 93),Z5509,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6548,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2999,(R (R Z7707 u28 28) u40 40),Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1040 84),Z4520,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1755,Z5633,Z1755,Z1755⟩,⟨(R u128 Z2478 128),(R Z6861 u40 40),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3392⟩⟩,⟨⟨⟨Z141,Z3737,Z141,Z141⟩,⟨(R u8 Z1217 8),(R Z5225 u79 79),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1966,(R Z5819 u103 103),Z1966,Z1966⟩,⟨(R u113 Z2719 113),Z7203,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4208 u79 79),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1394,Z5421,Z1394,Z1394⟩,⟨Z2198,Z6268,Z2198,Z2198⟩,⟨(R u128 Z2868 128),(R Z7583 u28 28),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u84 Z920 84),Z4397,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1565 29),Z5532,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2320 109),(R Z6616 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3055 60),Z7735,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z1108,Z4563,Z1108,Z1108⟩,⟨(R Z1814 u103 103),Z5670,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2517 113),(R Z6971 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1116,Z4570,Z1116,Z1116⟩,⟨Z1821,Z5678,Z1821,Z1821⟩,⟨(R u49 Z2523 49),Z6979,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3760,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1231,(R Z5230 u79 79),Z1231,Z1231⟩,⟨Z1972,(R Z5828 u103 103),Z1972,Z1972⟩,⟨Z2738,Z7235,Z2738,Z2738⟩⟩,⟨⟨(R u78 Z503 78),(R Z4214 u79 79),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1402,Z5426,Z1402,Z1402⟩,⟨Z2211,Z6356,Z2211,Z2211⟩,⟨(R u128 Z2875 128),(R Z7607 u40 40),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u84 Z925 84),Z4407,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1580 93),Z5537,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2329,Z6648,Z2329,Z2329⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z7745 u40 40),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3569,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1143,Z4607,Z1143,Z1143⟩,⟨Z1849,(R Z5709 u103 103),Z1849,Z1849⟩,⟨(R u113 Z2555 113),Z7041,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3811,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1292 93),(R (R Z5250 u79 79) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5996,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2773,Z7336,Z2773,Z2773⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4235 u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1468 29),Z5452,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2235,Z6440,Z2235,Z2235⟩,⟨(R u113 Z2933 113),Z7646,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z972 84),Z4451,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u128 Z1650 128),(R Z5562 u103 103),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6753 u28 28),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7801 u40 40),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1169,Z4668,Z1169,Z1169⟩,⟨Z1866,Z5733,Z1866,Z1866⟩,⟨(R u113 Z2602 113),Z7111,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3860,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1343,(R Z5271 u79 79),Z1343,Z1343⟩,⟨Z2150,Z6080,Z2150,Z2150⟩,⟨(R u63 Z2795 63),(R Z7501 u28 28),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4330,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1493 93),Z5477,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u12 Z2255 12),(R (R Z6504 u28 28) u40 40),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2982,Z7680,Z2982,Z2982⟩⟩,⟨⟨(R u84 Z1029 84),Z4492,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1733,Z5602,Z1733,Z1733⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6840 u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1199,(R Z5212 u79 79),Z1199,Z1199⟩,⟨(R Z1947 u40 40),(R Z5791 u103 103),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u84 Z2661 84),(R Z7148 u40 40),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z406,Z3884,Z406,Z406⟩,⟨Z1376,(R Z5293 u79 79),Z1376,Z1376⟩,⟨Z2179,Z6160,Z2179,Z2179⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7543 u40 40),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4372,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5516,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2299 45),(R Z6572 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3009 60),(R Z7713 u28 28),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u93 Z1076 93),Z4527,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1762,Z5648,Z1762,Z1762⟩,⟨(R u113 Z2506 113),Z6894,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1120,Z4576,Z1120,Z1120⟩,⟨Z1828,(R Z5683 u103 103),Z1828,Z1828⟩,⟨(R u49 Z2527 49),(R Z6987 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z218,Z3764,Z218,Z218⟩,⟨(R u84 Z1238 84),(R Z5236 u79 79),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1976,Z5845,Z1976,Z1976⟩,⟨Z2748,Z7254,Z2748,Z2748⟩⟩,⟨⟨Z512,(R Z4219 u79 79),Z512,Z512⟩,⟨Z1406,Z5433,Z1406,Z1406⟩,⟨Z2219,Z6384,Z2219,Z2219⟩,⟨(R u128 Z2880 128),Z7625,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z934,Z4416,Z934,Z934⟩,⟨Z1606,(R Z5543 u103 103),Z1606,Z1606⟩,⟨(R u45 Z2334 45),Z6680,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7769 u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1147,(R Z4625 u103 103),Z1147,Z1147⟩,⟨Z1853,Z5713,Z1853,Z1853⟩,⟨Z2574,Z7050,Z2574,Z2574⟩⟩,⟨⟨Z283,Z3823,Z283,Z283⟩,⟨Z1307,(R Z5254 u79 79),Z1307,Z1307⟩,⟨Z2083,Z6008,Z2083,Z2083⟩,⟨Z2778,(R Z7346 u28 28),Z2778,Z2778⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4240 u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1473 29),Z5457,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2239,Z6456,Z2239,Z2239⟩,⟨Z2946,Z7656,Z2946,Z2946⟩⟩,⟨⟨(R u84 Z1016 84),Z4463,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5572,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6771 u40 40),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R u128 Z3304 128),(R Z7806 u40 40),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1184,Z4694,Z1184,Z1184⟩,⟨Z1870,Z5745,Z1870,Z1870⟩,⟨(R u113 Z2612 113),Z7116,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3868,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1348,(R (R Z5277 u79 79) u103 103),Z1348,Z1348⟩,⟨Z2157,Z6096,Z2157,Z2157⟩,⟨(R u63 Z2802 63),Z7505,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4340 u103 103),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1500,(R Z5484 u103 103),Z1500,Z1500⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z6520 u28 28),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z2992,(R Z7692 u28 28),Z2992,Z2992⟩⟩,⟨⟨(R u84 Z1033 84),Z4499,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1737,Z5613,Z1737,Z1737⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6849,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u8 Z1204 8),(R Z5216 u79 79),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1953,Z5800,Z1953,Z1953⟩,⟨(R u84 Z2673 84),Z7160,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4196 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1384 u28 28),(R Z5299 u79 79),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2184,(R Z6192 u28 28),Z2184,Z2184⟩,⟨Z2847,Z7559,Z2847,Z2847⟩⟩,⟨⟨Z883,Z4384,Z883,Z883⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5523,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6584,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7718 u28 28),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z1091,Z4539,Z1091,Z1091⟩,⟨Z1788,Z5657,Z1788,Z1788⟩,⟨(R u113 Z2510 113),(R Z6924 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1131,(R Z4591 u103 103),Z1131,Z1131⟩,⟨Z1838,Z5691,Z1838,Z1838⟩,⟨(R u49 Z2531 49),Z7005,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3771,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1251 u72 72),(R Z5240 u79 79),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z1999 u40 40),Z5864,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2754,(R Z7266 u40 40),Z2754,Z2754⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4224 u79 79) u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1410,Z5437,Z1410,Z1410⟩,⟨Z2223,Z6404,Z2223,Z2223⟩,⟨(R u128 Z2884 128),(R Z7636 u28 28),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R Z959 u20 20),Z4434,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5551 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),(R Z6720 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7773 u40 40),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1153,(R Z4635 u103 103),Z1153,Z1153⟩,⟨Z1857,Z5721,Z1857,Z1857⟩,⟨(R u49 Z2578 49),(R Z7060 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3829,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1329 u28 28),(R (R Z5260 u79 79) u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2116 109),Z6048,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2782,(R Z7354 u40 40),Z2782,Z2782⟩⟩,⟨⟨(R u12 Z580 12),Z4314,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5465 u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2243,Z6472,Z2243,Z2243⟩,⟨(R u60 Z2958 60),(R Z7663 u40 40),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u84 Z1020 84),Z4478,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5579,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2395 45),(R Z6818 u28 28),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 (R (R Z3311 u124 124) u127 127) 128),Z7820,(R u128 (R (R Z3311 u124 124) u127 127) 128),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1191,Z4703,Z1191,Z1191⟩,⟨Z1894,(R Z5762 u103 103),Z1894,Z1894⟩,⟨(R u113 Z2616 113),(R Z7122 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3876,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1353,(R Z5281 u79 79),Z1353,Z1353⟩,⟨Z2162,(R Z6128 u28 28),Z2162,Z2162⟩,⟨Z2810,(R (R Z7514 u28 28) u40 40),Z2810,Z2810⟩⟩,⟨⟨(R Z748 u16 16),Z4350,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),Z5497,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2273,(R Z6540 u40 40),Z2273,Z2273⟩,⟨(R Z2996 u124 124),(R Z7703 u28 28),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u84 Z1037 84),Z4508,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1752,(R Z5627 u103 103),Z1752,Z1752⟩,⟨(R u80 Z2474 80),(R Z6858 u40 40),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3724,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u8 Z1211 8),(R Z5222 u79 79),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1960,Z5807,Z1960,Z1960⟩,⟨(R u113 Z2708 113),Z7176,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z459,(R Z4203 u79 79),Z459,Z459⟩,⟨Z1390,(R Z5308 u79 79),Z1390,Z1390⟩,⟨Z2188,Z6248,Z2188,Z2188⟩,⟨(R (R Z2865 u40 40) u64 64),Z7575,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4391 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1556 29),Z5527,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2316 109),(R Z6604 u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7730 u28 28),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z1101,(R Z4558 u103 103),Z1101,Z1101⟩,⟨Z1801,(R Z5664 u103 103),Z1801,Z1801⟩,⟨(R u113 Z2514 113),Z6956,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3559,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1139,Z4599,Z1139,Z1139⟩,⟨Z1845,Z5698,Z1845,Z1845⟩,⟨(R u113 Z2551 113),(R Z7012 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z3794,Z247,Z247⟩,⟨Z1278,(R Z5245 u79 79),Z1278,Z1278⟩,⟨Z2068,Z5984,Z2068,Z2068⟩,⟨Z2768,(R Z7312 u40 40),Z2768,Z2768⟩⟩,⟨⟨Z531,(R Z4229 u79 79),Z531,Z531⟩,⟨(R u84 Z1441 84),(R Z5446 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2230,(R Z6420 u40 40),Z2230,Z2230⟩,⟨(R Z2916 u61 61),(R Z7640 u28 28),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u84 Z968 84),Z4442,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5557,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2361 109),(R Z6740 u40 40),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 Z3198 128),(R Z7797 u40 40),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1158,(R Z4644 u103 103),Z1158,Z1158⟩,⟨Z1862,(R Z5727 u103 103),Z1862,Z1862⟩,⟨(R u49 Z2588 49),(R Z7099 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z304 8),Z3847,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1335,(R Z5266 u79 79),Z1335,Z1335⟩,⟨Z2133,Z6068,Z2133,Z2133⟩,⟨Z2786,Z7381,Z2786,Z2786⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4322,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1488 93),Z5471,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u12 Z2249 12),Z6484,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2965,Z7669,Z2965,Z2965⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4483 u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1723,Z5594,Z1723,Z1723⟩,⟨(R u109 Z2409 109),(R Z6832 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 (R (R Z3315 u124 124) u127 127) 128),Z7844,(R u128 (R (R Z3315 u124 124) u127 127) 128),(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3677,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1195,(R Z5208 u79 79),Z1195,Z1195⟩,⟨(R Z1920 u103 103),Z5769,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u60 Z2639 60),Z7134,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3880,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1357,(R (R Z5287 u79 79) u103 103),Z1357,Z1357⟩,⟨Z2175,Z6144,Z2175,Z2175⟩,⟨(R Z2835 u127 127),(R Z7539 u40 40),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4362,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),Z5510,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6552,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7708 u28 28) u40 40),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u84 Z1041 84),(R Z4521 u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1756,Z5636,Z1756,Z1756⟩,⟨(R u80 Z2479 80),Z6863,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3395⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3741,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u8 Z1221 8),(R Z5226 u79 79),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1967,(R Z5821 u103 103),Z1967,Z1967⟩,⟨(R u113 Z2720 113),(R Z7207 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4209 u79 79),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1395,Z5422,Z1395,Z1395⟩,⟨Z2199,Z6272,Z2199,Z2199⟩,⟨Z2869,(R Z7589 u40 40),Z2869,Z2869⟩⟩,⟨⟨(R u84 Z921 84),Z4398,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5533,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2322 109),(R Z6620 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3060 60),(R Z7741 u40 40),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z1111,Z4564,Z1111,Z1111⟩,⟨Z1815,(R Z5672 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2518 113),Z6973,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1117,Z4571,Z1117,Z1117⟩,⟨Z1822,(R Z5680 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2524 49),Z6980,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3761,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1232 84),(R Z5231 u79 79),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1973,(R Z5830 u103 103),Z1973,Z1973⟩,⟨Z2743,(R (R Z7240 u28 28) u40 40),Z2743,Z2743⟩⟩,⟨⟨(R u78 Z504 78),(R Z4215 u79 79),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1403,Z5427,Z1403,Z1403⟩,⟨Z2212,(R Z6360 u28 28),Z2212,Z2212⟩,⟨Z2876,(R Z7608 u40 40),Z2876,Z2876⟩⟩,⟨⟨Z926,Z4408,Z926,Z926⟩,⟨(R u93 Z1581 93),Z5538,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2330 45),Z6656,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7746 u40 40),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z35,Z35⟩,⟨Z1144,Z4608,Z1144,Z1144⟩,⟨Z1850,Z5710,Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R Z7042 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3813,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u93 Z1293 93),(R Z5251 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6000 u40 40),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2775,Z7340,Z2775,Z2775⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4236 u79 79),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1469 29),Z5454,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2236,Z6444,Z2236,Z2236⟩,⟨(R u113 Z2934 113),(R Z7652 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z979,Z4452,Z979,Z979⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5564 u103 103),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2382,(R Z6756 u40 40),Z2382,Z2382⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7803 u40 40),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1172,Z4676,Z1172,Z1172⟩,⟨Z1867,Z5736,Z1867,Z1867⟩,⟨(R u113 Z2603 113),Z7112,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3861,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1344,(R Z5272 u79 79),Z1344,Z1344⟩,⟨Z2151,Z6084,Z2151,Z2151⟩,⟨(R u63 Z2796 63),Z7502,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4332,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 Z1495 93),Z5479,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u12 Z2257 12),(R Z6508 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2989,Z7682,Z2989,Z2989⟩⟩,⟨⟨(R u84 Z1030 84),Z4494,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1734,Z5604,Z1734,Z1734⟩,⟨(R (R Z2458 u16 16) u64 64),Z6841,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1200,(R Z5213 u79 79),Z1200,Z1200⟩,⟨(R Z1948 u40 40),(R Z5792 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u84 Z2664 84),(R Z7149 u40 40),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u1 Z408 1),Z3885,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,(R Z5294 u79 79),Z1380,Z1380⟩,⟨Z2180,Z6164,Z2180,Z2180⟩,⟨Z2840,(R Z7544 u40 40),Z2840,Z2840⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4374,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1533 93),Z5517,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2302 45),Z6573,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u63 Z3018 63),(R Z7714 u28 28),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u93 Z1077 93),Z4531,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1763,Z5653,Z1763,Z1763⟩,⟨(R u113 Z2507 113),Z6898,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1121,Z4582,Z1121,Z1121⟩,⟨Z1832,(R Z5685 u103 103),Z1832,Z1832⟩,⟨(R u49 Z2528 49),(R Z6989 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1240 84),(R Z5237 u79 79),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1989,Z5853,Z1989,Z1989⟩,⟨Z2749,(R Z7257 u40 40),Z2749,Z2749⟩⟩,⟨⟨(R u12 Z513 12),(R Z4220 u79 79),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1407,Z5434,Z1407,Z1407⟩,⟨Z2220,Z6388,Z2220,Z2220⟩,⟨(R u128 Z2881 128),(R Z7633 u28 28),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z936,Z4424,Z936,Z936⟩,⟨(R (R Z1627 u16 16) u28 28),Z5546,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u45 Z2335 45),Z6681,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3158,(R Z7770 u40 40),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,(R Z4627 u103 103),Z1148,Z1148⟩,⟨Z1854,Z5715,Z1854,Z1854⟩,⟨Z2575,Z7055,Z2575,Z2575⟩⟩,⟨⟨(R u78 Z290 78),Z3824,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1315,(R Z5256 u79 79),Z1315,Z1315⟩,⟨(R u45 Z2084 45),Z6016,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2779,(R Z7347 u28 28),Z2779,Z2779⟩⟩,⟨⟨(R u12 Z567 12),(R Z4246 u79 79),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1474 29),Z5458,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2240,Z6460,Z2240,Z2240⟩,⟨(R u60 Z2949 60),(R Z7660 u40 40),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u84 Z1017 84),Z4470,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5573,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2386 45),Z6794,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 Z3305 128),(R Z7808 u40 40),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨Z1186,Z4695,Z1186,Z1186⟩,⟨Z1871,Z5754,Z1871,Z1871⟩,⟨(R u113 Z2613 113),(R Z7118 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3873,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1349,(R Z5278 u79 79),Z1349,Z1349⟩,⟨Z2158,Z6116,Z2158,Z2158⟩,⟨(R u63 Z2804 63),Z7506,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4342,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1501 29),(R Z5486 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6524 u28 28),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R Z2993 u124 124),(R (R Z7697 u28 28) u40 40),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u84 Z1034 84),Z4500,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1749,Z5615,Z1749,Z1749⟩,⟨(R u128 Z2467 128),Z6850,(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1205,(R Z5217 u79 79),Z1205,Z1205⟩,⟨Z1954,Z5802,Z1954,Z1954⟩,⟨(R Z2675 u124 124),Z7164,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4198 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1385 u28 28),(R Z5301 u79 79),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2185,Z6200,Z2185,Z2185⟩,⟨Z2853,(R Z7567 u28 28),Z2853,Z2853⟩⟩,⟨⟨Z900,Z4386,Z900,Z900⟩,⟨Z1553,(R Z5524 u103 103),Z1553,Z1553⟩,⟨(R u109 Z2313 109),Z6588,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7720 u28 28),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z1095,Z4546,Z1095,Z1095⟩,⟨Z1789,Z5658,Z1789,Z1789⟩,⟨(R u113 Z2511 113),(R Z6948 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1133,(R Z4592 u103 103),Z1133,Z1133⟩,⟨(R Z1840 u40 40),Z5693,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2532 49),(R Z7009 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,(R Z5241 u79 79),Z1254,Z1254⟩,⟨(R Z2001 u40 40),(R Z5910 u28 28),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2757,Z7280,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z519 12),(R Z4226 u79 79),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1411,Z5439,Z1411,Z1411⟩,⟨Z2224,(R Z6408 u28 28),Z2224,Z2224⟩,⟨(R u128 Z2886 128),(R Z7637 u28 28),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R Z960 u20 20),Z4436,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5552,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2358 109),(R Z6723 u40 40),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7774 u40 40),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1154,(R Z4636 u103 103),Z1154,Z1154⟩,⟨Z1859,Z5723,Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z7064,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3830,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1330 u28 28),(R Z5261 u79 79),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2121 109),Z6052,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2783,(R Z7362 u40 40),Z2783,Z2783⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4316,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1484 93),Z5467,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2245 60),Z6476,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z2959 60),(R Z7664 u40 40),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u84 Z1021 84),Z4480,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5582,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6821 u40 40),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R u128 (R (R Z3312 u124 124) u127 127) 128),Z7821,(R u128 (R (R Z3312 u124 124) u127 127) 128),(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1192,Z4704,Z1192,Z1192⟩,⟨(R u109 Z1905 109),(R Z5763 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),(R Z7124 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3877,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1354,(R Z5283 u79 79),Z1354,Z1354⟩,⟨Z2170,Z6132,Z2170,Z2170⟩,⟨Z2817,(R Z7517 u28 28),Z2817,Z2817⟩⟩,⟨⟨Z750,Z4352,Z750,Z750⟩,⟨(R u29 Z1507 29),Z5499,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2279,Z6541,Z2279,Z2279⟩,⟨Z2997,(R (R Z7705 u28 28) u40 40),Z2997,Z2997⟩⟩,⟨⟨(R u84 Z1038 84),Z4518,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1753,(R Z5628 u103 103),Z1753,Z1753⟩,⟨(R u80 Z2476 80),(R Z6859 u40 40),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3368⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1215 8),(R Z5223 u79 79),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1962,Z5809,Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R Z7177 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z463 12),(R Z4204 u79 79),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1392,Z5419,Z1392,Z1392⟩,⟨Z2189,(R Z6252 u28 28),Z2189,Z2189⟩,⟨(R (R Z2866 u40 40) u64 64),Z7576,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4392 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5528,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2318 109),(R Z6608 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3051 u127 127),(R Z7733 u40 40),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z1102,(R Z4559 u103 103),Z1102,Z1102⟩,⟨(R Z1812 u103 103),Z5667,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2515 113),Z6959,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3563,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1140,Z4602,Z1140,Z1140⟩,⟨Z1846,Z5700,Z1846,Z1846⟩,⟨(R u113 Z2552 113),(R Z7013 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3795,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u93 Z1281 93),(R Z5247 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2070,(R Z5988 u28 28),Z2070,Z2070⟩,⟨Z2769,Z7317,Z2769,Z2769⟩⟩,⟨⟨Z538,(R Z4230 u79 79),Z538,Z538⟩,⟨(R u84 Z1444 84),Z5448,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2231,Z6424,Z2231,Z2231⟩,⟨(R u113 Z2921 113),(R Z7641 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z969 84),Z4444,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u80 Z1644 80),(R Z5559 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6741,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3209,(R Z7798 u40 40),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1161,Z4655,Z1161,Z1161⟩,⟨Z1863,(R Z5728 u103 103),Z1863,Z1863⟩,⟨(R u49 Z2589 49),Z7100,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z305 8),Z3854,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1336,(R Z5268 u79 79),Z1336,Z1336⟩,⟨Z2136,(R Z6072 u40 40),Z2136,Z2136⟩,⟨Z2787,Z7390,Z2787,Z2787⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4324,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1489 93),(R Z5473 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2250 60),Z6488,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2971,Z7670,Z2971,Z2971⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4484 u103 103),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1726,Z5598,Z1726,Z1726⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),(R Z6833 u28 28),(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,⟨(R u128 (R Z3316 u124 124) 128),Z7846,(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3680,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1196,(R Z5209 u79 79),Z1196,Z1196⟩,⟨Z1924,Z5772,Z1924,Z1924⟩,⟨(R u60 Z2645 60),Z7138,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3881,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1358,(R (R Z5288 u79 79) u103 103),Z1358,Z1358⟩,⟨Z2176,Z6148,Z2176,Z2176⟩,⟨(R Z2836 u103 103),(R Z7540 u40 40),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4363,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5511,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6556,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7709 u28 28) u40 40),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z1042,(R Z4522 u103 103),Z1042,Z1042⟩,⟨Z1759,Z5638,Z1759,Z1759⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6876,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3399⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3756,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R Z1223 u20 20),(R (R Z5227 u79 79) u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1968,(R Z5823 u103 103),Z1968,Z1968⟩,⟨(R u113 Z2726 113),(R Z7227 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4210 u79 79),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1396,(R Z5423 u103 103),Z1396,Z1396⟩,⟨Z2203,Z6280,Z2203,Z2203⟩,⟨(R u128 Z2871 128),(R Z7597 u40 40),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u84 Z922 84),Z4402,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1567 29),(R Z5534 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2323 109),(R Z6624 u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3066 60),(R Z7742 u40 40),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z1112,Z4566,Z1112,Z1112⟩,⟨(R Z1817 u103 103),Z5674,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2519 113),(R Z6974 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1118,Z4572,Z1118,Z1118⟩,⟨Z1826,(R Z5681 u103 103),Z1826,Z1826⟩,⟨(R u49 Z2525 49),(R (R Z6984 u28 28) u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3762,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u84 Z1234 84),(R Z5233 u79 79),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1974,Z5838,Z1974,Z1974⟩,⟨Z2746,(R Z7241 u28 28),Z2746,Z2746⟩⟩,⟨⟨Z505,(R Z4216 u79 79),Z505,Z505⟩,⟨Z1404,Z5429,Z1404,Z1404⟩,⟨Z2214,Z6368,Z2214,Z2214⟩,⟨(R u128 Z2877 128),(R Z7609 u40 40),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z927,Z4414,Z927,Z927⟩,⟨(R u93 Z1590 93),Z5540,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2331 45),Z6660,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7748,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1145,Z4616,Z1145,Z1145⟩,⟨Z1851,Z5711,Z1851,Z1851⟩,⟨(R u113 Z2557 113),(R Z7045 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3816,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 Z1299 93),(R Z5252 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6001,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2776,(R Z7344 u28 28),Z2776,Z2776⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4238 u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1470 29),Z5455,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2237,(R Z6449 u28 28),Z2237,Z2237⟩,⟨(R u113 Z2939 113),Z7653,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z980,Z4455,Z980,Z980⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5567,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u45 Z2383 45),Z6767,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7804 u40 40),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1174,Z4678,Z1174,Z1174⟩,⟨Z1868,Z5739,Z1868,Z1868⟩,⟨(R u113 Z2604 113),Z7114,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z320,Z3864,Z320,Z320⟩,⟨Z1345,(R Z5273 u79 79),Z1345,Z1345⟩,⟨Z2154,Z6088,Z2154,Z2154⟩,⟨Z2797,Z7503,Z2797,Z2797⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4336,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u93 Z1497 93),(R Z5482 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z6512 u28 28),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z2990,Z7683,Z2990,Z2990⟩⟩,⟨⟨(R u84 Z1031 84),Z4496,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1735,Z5606,Z1735,Z1735⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6842,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,(R (R Z5214 u79 79) u103 103),Z1201,Z1201⟩,⟨(R Z1950 u40 40),(R Z5794 u103 103),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u84 Z2667 84),Z7154,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1382 u28 28),(R Z5296 u79 79),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2182,Z6184,Z2182,Z2182⟩,⟨Z2841,Z7547,Z2841,Z2841⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4378,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5519,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2303 45),Z6576,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3041,(R Z7715 u28 28),Z3041,Z3041⟩⟩,⟨⟨(R u93 Z1082 93),Z4536,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,(R Z5655 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2508 113),Z6920,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,Z4583,Z1127,Z1127⟩,⟨Z1833,Z5688,Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R Z6993 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3767,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1242,(R Z5238 u79 79),Z1242,Z1242⟩,⟨Z1996,Z5855,Z1996,Z1996⟩,⟨Z2750,Z7262,Z2750,Z2750⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4222 u79 79) u103 103),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1408,(R Z5435 u103 103),Z1408,Z1408⟩,⟨Z2221,Z6392,Z2221,Z2221⟩,⟨Z2882,(R Z7634 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R Z957 u20 20),Z4426,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5547,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u45 Z2337 45),Z6692,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7771 u40 40),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3594,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1149,(R Z4631 u103 103),Z1149,Z1149⟩,⟨Z1855,(R Z5717 u103 103),Z1855,Z1855⟩,⟨(R u49 Z2576 49),Z7056,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3826,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1327,(R Z5258 u79 79),Z1327,Z1327⟩,⟨(R u109 Z2110 109),Z6020,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2780,(R Z7348 u28 28),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z569 12),(R Z4247 u79 79),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1475 29),Z5460,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2241,(R Z6464 u40 40),Z2241,Z2241⟩,⟨(R u60 Z2950 60),(R Z7661 u40 40),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u84 Z1018 84),Z4476,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5575,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2393 45),(R Z6798 u40 40),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 Z3306 128),(R Z7810 u40 40),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1187,Z4696,Z1187,Z1187⟩,⟨(R u45 Z1873 45),Z5756,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2614 113),(R (R Z7120 u28 28) u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3874,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1350,(R Z5279 u79 79),Z1350,Z1350⟩,⟨Z2159,Z6120,Z2159,Z2159⟩,⟨(R u63 Z2805 63),Z7509,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z746 u16 16),Z4344,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1502 29),Z5488,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2269,(R Z6528 u28 28),Z2269,Z2269⟩,⟨(R Z2994 u124 124),(R Z7698 u28 28),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u84 Z1035 84),Z4506,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1750,Z5620,Z1750,Z1750⟩,⟨(R u80 Z2470 80),(R Z6856 u40 40),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1209 8),(R Z5218 u79 79),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1956,Z5803,Z1956,Z1956⟩,⟨(R u49 Z2682 49),Z7165,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4200 u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R Z5303 u79 79),Z1388,Z1388⟩,⟨Z2186,Z6212,Z2186,Z2186⟩,⟨(R Z2862 u64 64),(R Z7570 u40 40),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z901,Z4388,Z901,Z901⟩,⟨(R u29 Z1554 29),Z5525,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2314 109),Z6592,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7721 u28 28),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z1096,Z4547,Z1096,Z1096⟩,⟨Z1799,Z5659,Z1799,Z1799⟩,⟨(R u113 Z2512 113),(R Z6951 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3547,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1134,Z4596,Z1134,Z1134⟩,⟨(R Z1843 u40 40),Z5694,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2549 113),(R Z7010 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1255 29),(R Z5242 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2003,Z5968,Z2003,Z2003⟩,⟨Z2763,Z7285,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z522 12),(R Z4227 u79 79),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1412,Z5441,Z1412,Z1412⟩,⟨Z2225,Z6412,Z2225,Z2225⟩,⟨Z2889,(R Z7638 u28 28),Z2889,Z2889⟩⟩,⟨⟨Z962,(R Z4437 u103 103),Z962,Z962⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5554,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6724,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3183 u61 61),Z7776,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1155,(R Z4642 u103 103),Z1155,Z1155⟩,⟨Z1860,(R Z5725 u103 103),Z1860,Z1860⟩,⟨(R u49 Z2586 49),(R Z7084 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z300,Z3831,Z300,Z300⟩,⟨(R Z1331 u28 28),(R Z5262 u79 79),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R u109 Z2122 109),Z6056,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2784,(R Z7370 u40 40),Z2784,Z2784⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4318,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1485 93),Z5468,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u12 Z2246 12),Z6480,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u60 Z2961 60),(R Z7665 u40 40),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4481 u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5590 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2397 45),Z6822,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),Z7825,(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3672,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1193,Z4715,Z1193,Z1193⟩,⟨(R u109 Z1906 109),(R Z5764 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2626,(R Z7125 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z359 8),Z3878,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1355,(R (R Z5285 u79 79) u103 103),Z1355,Z1355⟩,⟨Z2171,Z6136,Z2171,Z2171⟩,⟨Z2820,(R Z7523 u40 40),Z2820,Z2820⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4354,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u29 Z1509 29),Z5501,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2290 u76 76),Z6544,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z2998 u124 124),(R (R Z7706 u28 28) u40 40),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u84 Z1039 84),Z4519,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1754,(R Z5630 u103 103),Z1754,Z1754⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6860 u40 40),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3375⟩⟩,⟨⟨⟨Z139,Z3735,Z139,Z139⟩,⟨Z1216,(R Z5224 u79 79),Z1216,Z1216⟩,⟨Z1963,(R Z5818 u103 103),Z1963,Z1963⟩,⟨(R u113 Z2714 113),(R Z7180 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4206 u79 79),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1393,Z5420,Z1393,Z1393⟩,⟨Z2197,Z6260,Z2197,Z2197⟩,⟨Z2867,(R (R Z7580 u28 28) u40 40),Z2867,Z2867⟩⟩,⟨⟨Z908,Z4396,Z908,Z908⟩,⟨(R u29 Z1564 29),Z5530,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2319 109),(R Z6612 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3054 60),Z7734,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z1107,(R Z4560 u103 103),Z1107,Z1107⟩,⟨(R Z1813 u103 103),Z5668,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2516 113),(R Z6963 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1141,Z4603,Z1141,Z1141⟩,⟨Z1847,Z5703,Z1847,Z1847⟩,⟨(R u113 Z2553 113),Z7017,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3799,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u93 Z1286 93),(R Z5248 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2073,Z5992,Z2073,Z2073⟩,⟨Z2770,(R Z7332 u28 28),Z2770,Z2770⟩⟩,⟨⟨Z554,(R Z4231 u79 79),Z554,Z554⟩,⟨(R u84 Z1450 84),Z5449,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2232,Z6432,Z2232,Z2232⟩,⟨(R u113 Z2927 113),(R Z7644 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z970 84),Z4446,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5560 u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2363 109),Z6745,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u63 Z3229 63),(R Z7799 u40 40),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1166,Z4656,Z1166,Z1166⟩,⟨Z1864,(R Z5730 u103 103),Z1864,Z1864⟩,⟨(R u49 Z2590 49),(R Z7107 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z307 8),Z3858,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1341,(R (R Z5269 u79 79) u103 103),Z1341,Z1341⟩,⟨Z2144,Z6073,Z2144,Z2144⟩,⟨(R u63 Z2789 63),Z7489,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4326,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),Z5474,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6496 u28 28),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z2978,Z7671,Z2978,Z2978⟩⟩,⟨⟨(R u84 Z1027 84),Z4488,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1729,(R Z5600 u103 103),Z1729,Z1729⟩,⟨Z2435,(R Z6834 u28 28),Z2435,Z2435⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3683,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1197,(R Z5210 u79 79),Z1197,Z1197⟩,⟨Z1930,Z5781,Z1930,Z1930⟩,⟨(R Z2651 u20 20),Z7141,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3882,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1359,(R (R Z5290 u79 79) u103 103),Z1359,Z1359⟩,⟨Z2177,Z6152,Z2177,Z2177⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7541 u40 40),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4364,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1530 93),(R Z5513 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2297 45),Z6560,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7710 u28 28) u40 40),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4523 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1760,Z5643,Z1760,Z1760⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6890 u28 28),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3417⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3758,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u84 Z1228 84),(R Z5228 u79 79),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1969,(R Z5824 u103 103),Z1969,Z1969⟩,⟨Z2731,(R Z7230 u40 40),Z2731,Z2731⟩⟩,⟨⟨Z495,(R Z4211 u79 79),Z495,Z495⟩,⟨Z1400,Z5424,Z1400,Z1400⟩,⟨Z2209,Z6284,Z2209,Z2209⟩,⟨Z2872,(R Z7605 u40 40),Z2872,Z2872⟩⟩,⟨⟨(R u84 Z923 84),Z4404,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5535,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2325 109),Z6636,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z7743 u40 40),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨Z1113,Z4567,Z1113,Z1113⟩,⟨Z1818,Z5675,Z1818,Z1818⟩,⟨(R u113 Z2521 113),Z6975,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34006 ok34006)
