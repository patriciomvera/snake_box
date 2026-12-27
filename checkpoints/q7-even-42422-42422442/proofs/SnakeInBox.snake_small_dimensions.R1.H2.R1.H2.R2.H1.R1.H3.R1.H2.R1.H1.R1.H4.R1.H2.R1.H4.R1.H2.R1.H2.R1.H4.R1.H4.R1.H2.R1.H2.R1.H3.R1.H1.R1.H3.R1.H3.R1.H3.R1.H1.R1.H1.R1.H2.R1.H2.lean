import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s30576 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473729) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 7379481341585722294300) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 614467) (lf 972855593964519432) (lf 614467) (lf 614467)) (lf 1892515)) (node (node (lf 13422895238) (lf 3424633) (lf 13422895238) (lf 13422895238)) (node (lf 91276186993368266130636814) (lf 900814488709169196) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 8560027918612425900046) (lf 59928551661581) (lf 59928551661581)) (lf 7315742765)) (node (node (lf 5704425491) (lf 878297596391964716) (lf 5704425491) (lf 5704425491)) (node (lf 134702322573461) (lf 738675560435449868) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007239381) (lf 936849888569327652) (lf 134705007239381) (lf 134705007239381)) (lf 2023543)) (node (node (lf 10478164998020038606868) (lf 123156845821996) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564851) (lf 91269867536422) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 1044953872617766960) (lf 1728667) (lf 1728667)) (lf 3178761))) (node (node (node (lf 1597587) (lf 3391821) (lf 1597587) (lf 1597587)) (node (lf 3154468875) (lf 1008893184392364062) (lf 3154468875) (lf 3154468875)) (node (lf 118210990497927) (lf 972874285662470152) (lf 118210990497927) (lf 118210990497927)) (lf 15906709733)) (node (node (lf 42334217805837) (lf 10469531676) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458746023) (lf 9371846805035894243374) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523106831) (lf 7305649324896429572116) (lf 44535523106831) (lf 44535523106831)) (lf 7449960495)) (node (node (lf 810733704834072708) (lf 117653516173347) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424633159703) (lf 747682759824424974) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038389123694614) (lf 972891879727824932) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 135805189939383)) (node (node (lf 14966579351) (lf 116560312827956) (lf 14966579351) (lf 14966579351)) (node (lf 1581245) (lf 1071953478740197424) (lf 1581245) (lf 1581245)) (node (lf 14832803997) (lf 127557845844072) (lf 14832803997) (lf 14832803997)) (lf 3490073))) (node (node (node (lf 11074117765) (lf 3440987) (lf 11074117765) (lf 11074117765)) (node (lf 90671650296583557193433100) (lf 918828887084204072) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120437257) (lf 972891877848776712) (lf 44535120437257) (lf 44535120437257)) (lf 16577798375)) (node (node (lf 7527046286980775231620) (lf 12885450816) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362477613) (lf 9371900852629469298742) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412365) (lf 7674584207470803320854) (lf 53331750412365) (lf 53331750412365)) (lf 7449976881)) (node (node (lf 84023517546408279781031942) (lf 10603528222) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135801968418983) (lf 936833944576983060) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 8560081975002093977638) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1941725)) (node (node (lf 417827) (lf 117660629778496) (lf 417827) (lf 417827)) (node (lf 8523341855) (lf 130852286480452) (lf 8523341855) (lf 8523341855)) (node (lf 15101321375) (lf 8560226107782356140102) (lf 15101321375) (lf 15101321375)) (lf 3162407))) (node (node (node (lf 11208302727) (lf 3359083) (lf 11208302727) (lf 11208302727)) (node (lf 103915460010125) (lf 105558351282216) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262142083443769480) (lf 936849886958714892) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 128108541542600)) (node (node (lf 95667109314694) (lf 17046986878) (lf 95667109314694) (lf 95667109314694)) (node (lf 12282388627) (lf 738675560167014408) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 828753601907441700) (lf 5839167571) (lf 5839167571)) (lf 16443662515)) (node (node (lf 18790662164) (lf 12885426216) (lf 18790662164) (lf 18790662164)) (node (lf 12886417588) (lf 747687708499165220) (lf 12886417588) (lf 12886417588)) (node (lf 778315) (lf 936849889374634032) (lf 778315) (lf 778315)) (lf 2089153)) (node (node (lf 1026915284114751620) (lf 15033172046) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 175926223028272) (lf 1107999867945271376) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101272273) (lf 1071984269159415912) (lf 15101272273) (lf 15101272273)) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 819740899323330588) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 7674584199774221926408) (lf 1728707) (lf 1728707)) (lf 1990851)) (node (node (lf 2885804043) (lf 3539321) (lf 2885804043) (lf 2885804043)) (node (lf 91277957943850287122137102) (lf 9371864818334892130348) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114897932) (lf 828759097989267470) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13429720636300764741676)) (node (node (lf 3556941829) (lf 107213927071788) (lf 3556941829) (lf 3556941829)) (node (lf 101716973625493) (lf 85221546950668) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 891802890871013412) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523800631)) (node (node (lf 14832345237) (lf 105564793733166) (lf 14832345237) (lf 14832345237)) (node (lf 1466523) (lf 1044926383417786406) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 108863999754308) (lf 6510321749) (lf 6510321749)) (lf 3326217))) (node (node (node (lf 1409359877) (lf 3244369) (lf 1409359877) (lf 1409359877)) (node (lf 11611234443) (lf 7379481342685233922078) (lf 11611234443) (lf 11611234443)) (node (lf 963880284776317062) (lf 936849886690279432) (lf 963880284776317062) (lf 963880284776317062)) (lf 15906676901)) (node (node (lf 9887797121271134789636) (lf 13087522846) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8781442908838841073806) (lf 9371900848231422787630) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197556295) (lf 828759098391920660) (lf 61028197556295) (lf 61028197556295)) (lf 8523735087)) (node (node (lf 954862087519248516) (lf 94568469331996) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11437512780695877238806) (lf 891797947900542990) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610110881991) (lf 9002947946860493013028) (lf 122610110881991) (lf 122610110881991)) (lf 1112522164304265398)) (node (node (lf 15100797085) (lf 105565330604086) (lf 15100797085) (lf 15100797085)) (node (lf 12684992669) (lf 108864000450630) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 1108015263054217324) (lf 1826911) (lf 1826911)) (lf 3440925))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 90673421238059478307602444) (lf 810743593928343592) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035271) (lf 9076861008551869251592) (lf 128107132035271) (lf 128107132035271)) (lf 16040911047)) (node (node (lf 43433863536651) (lf 13690830915) (lf 43433863536651) (lf 43433863536651)) (node (lf 105564995961004) (lf 9371954905720602493000) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223439) (lf 972868789043773462) (lf 6510223439) (lf 6510223439)) (lf 7315726417)) (node (node (lf 100615985488007) (lf 100066161770526) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968320663) (lf 1071941933398343700) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509769) (lf 1107986674543935526) (lf 123709622509769) (lf 123709622509769)) (lf 14093884496544902529118)) (node (node (lf 1466531) (lf 13422411848) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 1044943975603830854) (lf 17114341567) (lf 17114341567)) (node (lf 1144037465621446814) (lf 1071975471858434118) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3309863))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 8707655931444491223180) (lf 1008922871206674472) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7181279307) (lf 972891878117212172) (lf 7181279307) (lf 7181279307)) (lf 1925227)) (node (node (lf 1204243) (lf 85767142006812) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 85221278515208) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309215443) (lf 972868789983297572) (lf 16309215443) (lf 16309215443)) (lf 7852679253)) (node (node (lf 237595) (lf 14227767336) (lf 237595) (lf 237595)) (node (lf 499739) (lf 891802890870751259) (lf 499739) (lf 499739)) (node (lf 1007699) (lf 1071957878195994672) (lf 1007699) (lf 1007699)) (lf 3162371)) (node (node (lf 30239724216359) (lf 139652204838996) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575601) (lf 1062977065811017832) (lf 12953575601) (lf 12953575601)) (node (lf 843843) (lf 9076897092324469669996) (lf 843843) (lf 843843)) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 1144000075715428380) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115941660810297348) (lf 828753600028393480) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852597349)) (node (node (lf 11476787339) (lf 3359103) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155303) (lf 9371954890327439704108) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062970472298815690) (lf 972891878251429902) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 15906676941)) (node (node (lf 83418980840616371454885892) (lf 107214061289518) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322458773) (lf 1044920335097200652) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 1071946878650187812) (lf 65426781003847) (lf 65426781003847)) (lf 69826975031351)) (node (node (lf 8117414155484147122316) (lf 116559910174766) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575917) (lf 1107976778201088038) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 936857586492899398) (lf 6241820701) (lf 6241820701)) (lf 3162383))) (node (node (node (lf 2483134469) (lf 3359063) (lf 2483134469) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 8265042151815214858270) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 1107986672530669576) (lf 1646665) (lf 1646665)) (lf 7986815079)) (node (node (lf 95118293049477) (lf 11543273516) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 7822338320538517733428) (lf 1450033) (lf 1450033)) (node (lf 61028197523471) (lf 1062950677062189076) (lf 61028197523471) (lf 61028197523471)) (lf 140203773485231)) (node (node (lf 2080563207) (lf 105563585773596) (lf 2080563207) (lf 2080563207)) (node (lf 135802102669491) (lf 1062934733740933134) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441649815) (lf 1071975469576732708) (lf 119311441649815) (lf 119311441649815)) (lf 25233899636)) (node (node (lf 15033680028) (lf 116560447045686) (lf 15033680028) (lf 15033680028)) (node (lf 4362592303) (lf 129754721378412) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 118761215098948) (lf 6510338079) (lf 6510338079)) (lf 3440927))) (node (node (node (lf 1543626759) (lf 3473761) (lf 1543626759) (lf 1543626759)) (node (lf 130303739125925) (lf 1144009971319816232) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 828752500785184780) (lf 128106595147913) (lf 128106595147913)) (lf 15503777959)) (node (node (lf 9961593097067773902854) (lf 14227767363) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12886352046) (lf 90170356359204) (lf 12886352046) (lf 12886352046)) (node (lf 12396644407632502292552) (lf 118759605059606) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 1657385143260479568)) (node (node (lf 819742003734659206) (lf 10603839518) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 101165472858134) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866687688) (lf 972891879862042662) (lf 123159866687688) (lf 123159866687688)) (lf 115457101795695841518534718)) (node (node (lf 88255274414891845003001860) (lf 139651399532616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 1107994370387132486) (lf 12819226783) (lf 12819226783)) (node (lf 193520556818524) (lf 1071975472529522768) (lf 193520556818524) (lf 193520556818524)) (lf 3375405))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 7822203208151649861676) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 6051207674188580175886) (lf 13758980235) (lf 13758980235)) (lf 15906726091)) (node (node (lf 10134659219) (lf 878301993499017246) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950764785700) (lf 1044920334828765192) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 46734814781461) (lf 7305703376888051138596) (lf 46734814781461) (lf 46734814781461)) (lf 13724904574675183108148)) (node (node (lf 1302683) (lf 95669054717996) (lf 1302683) (lf 1302683)) (node (lf 516123) (lf 118758262923300) (lf 516123) (lf 516123)) (node (lf 1827037) (lf 936845484885573680) (lf 1827037) (lf 1827037)) (lf 3227907)) (node (node (lf 88859811084653856798556166) (lf 6715326497336932417564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559225) (lf 1071986464089030764) (lf 12953559225) (lf 12953559225)) (lf 1892581) (lf 3359035)))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 57727649128457) (lf 900806791724859422) (lf 57727649128457) (lf 57727649128457)) (node (lf 98531217785703672605851654) (lf 828759097586614280) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315693605)) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 7527136368864564609070) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062970472097464460) (lf 9076861011850404134926) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1067481769849749676)) (node (node (lf 99516339626117) (lf 1144021519950659638) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 1107970729880502284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12617996332616565440534) (lf 8707755005684329529380) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 135805995245751)) (node (node (lf 10551960982613777399830) (lf 100067638165556) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 936845489918836784) (lf 4094009373) (lf 4094009373)) (node (lf 1843421) (lf 1062963873617641552) (lf 1843421) (lf 1843421)) (lf 3195157))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416805) (lf 9371900839435329765406) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874311) (lf 1044909887320522760) (lf 57729796874311) (lf 57729796874311)) (lf 7449927719)) (node (node (lf 774704907278172292) (lf 13087703092) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719401) (lf 8265042165009354391606) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929465358) (lf 6125057705276382412822) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 131407344877742)) (node (node (lf 30238650327059) (lf 116558702215196) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107859607) (lf 792718756500865044) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 9076861023945032040484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1007731)) (node (node (lf 15033958556) (lf 109964048269376) (lf 15033958556) (lf 15033958556)) (node (lf 4228309023) (lf 114359611818052) (lf 4228309023) (lf 4228309023)) (node (lf 8523604047) (lf 127557845188676) (lf 8523604047) (lf 8523604047)) (lf 3195173))) (node (node (node (lf 4764917767) (lf 3162467) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577765) (lf 100060793061416) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044953874766045382) (lf 8560027917512914272268) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 860233)) (node (node (lf 96217938911371) (lf 15033172003) (lf 96217938911371) (lf 96217938911371)) (node (lf 7717969971) (lf 698134917183275016) (lf 7717969971) (lf 7717969971)) (node (lf 15034097868) (lf 972891878788300822) (lf 15034097868) (lf 15034097868)) (lf 1657384043480219696)) (node (node (lf 963870386419851398) (lf 139648580960286) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105565532897460) (lf 118757658902550) (lf 105565532897460) (lf 105565532897460)) (node (lf 761931) (lf 1108004266729979942) (lf 761931) (lf 761931)) (lf 17114718431)) (node (node (lf 125905692565637) (lf 123158993305676) (lf 125905692565637) (lf 125905692565637)) (node (lf 1441187619047702576) (lf 1044949473161969744) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101321433) (lf 9076843033735778336848) (lf 15101321433) (lf 15101321433)) (lf 3408175))) (node (node (node (lf 4899282953) (lf 3252619) (lf 4899282953) (lf 4899282953)) (node (lf 25841409253391) (lf 8264952087519248678956) (lf 25841409253391) (lf 25841409253391)) (node (lf 42336231399437) (lf 738668408778031118) (lf 42336231399437) (lf 42336231399437)) (lf 15772246187)) (node (node (lf 7748434236364146507923) (lf 100059182333987) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 1107970729612066824) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262509879316) (lf 8781442902787499622436) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16443547829)) (node (node (lf 33537050976269) (lf 112161729380396) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564861) (lf 1098968479434702884) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 972886382974910512) (lf 1827027) (lf 1827027)) (lf 3449251)) (node (node (lf 127005875364007) (lf 954848888546983964) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581241) (lf 1108015258960576620) (lf 1581241) (lf 1581241)) (lf 1876131) (lf 3350935))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 90119) (lf 90119)) (node (lf 1035927981061849222) (lf 783712102304301084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 680003) (lf 828744803935240200) (lf 680003) (lf 680003)) (lf 1990891)) (node (node (lf 13422895236) (lf 3449251) (lf 13422895236) (lf 13422895236)) (node (lf 91277957943850287122169894) (lf 918828887218683948) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947140) (lf 8707601871202370748430) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315693645)) (node (node (lf 46731190509587) (lf 918828892922937388) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916265447589) (lf 747682759690207244) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771093) (lf 118759605174308) (lf 134704738771093) (lf 134704738771093)) (lf 7986896983)) (node (node (lf 10478164998020038606860) (lf 139649520484396) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564843) (lf 891803996086911014) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 1071975470382039088) (lf 1663131) (lf 1663131)) (lf 3211529))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7181033515) (lf 1144001175226744862) (lf 7181033515) (lf 7181033515)) (node (lf 127007083520135) (lf 8560081958509419560968) (lf 127007083520135) (lf 127007083520135)) (lf 16443580645)) (node (node (lf 9887652997285959254020) (lf 13087506460) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403384938639) (lf 918829986730311726) (lf 131403384938639) (lf 131403384938639)) (node (lf 61029271347279) (lf 7674584206371291693076) (lf 61029271347279) (lf 61029271347279)) (lf 7449927759)) (node (node (lf 954848892909928580) (lf 1144030866671910996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437260579116744491030) (lf 792718756098211854) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441748167) (lf 8560226089090658467876) (lf 119311441748167) (lf 119311441748167)) (lf 1144050111280365782)) (node (node (lf 14966579343) (lf 117659824472116) (lf 14966579343) (lf 14966579343)) (node (lf 12685058221) (lf 1098975076504469552) (lf 12685058221) (lf 12685058221)) (node (lf 1810637) (lf 129756869099628) (lf 1810637) (lf 1810637)) (lf 3522841))) (node (node (node (lf 11074183301) (lf 3473755) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 94563234840616) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259970569) (lf 8560226073697495678984) (lf 57729259970569) (lf 57729259970569)) (lf 15638257863)) (node (node (lf 918828892453707908) (lf 13087801408) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362477609) (lf 7822338327135587500096) (lf 4362477609) (lf 4362477609)) (node (lf 5436465229) (lf 972867689532129302) (lf 5436465229) (lf 5436465229)) (lf 7449944145)) (node (node (lf 100615985488019) (lf 94568603549726) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 118757658886164) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 936849888703545382) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1941693)) (node (node (lf 1351843) (lf 123158187999296) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 135250333057092) (lf 12953575607) (lf 12953575607)) (node (lf 17114587351) (lf 8781587036667273412678) (lf 17114587351) (lf 17114587351)) (lf 3211559))) (node (node (node (lf 13355786375) (lf 3391851) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 918844280247222312) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874766045320) (lf 1044936278015803404) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 128108541542600)) (node (node (lf 95668115988618) (lf 17046683715) (lf 95668115988618) (lf 95668115988618)) (node (lf 16308953267) (lf 747682759421771784) (lf 16308953267) (lf 16308953267)) (node (lf 14430150867) (lf 747687702660694052) (lf 14430150867) (lf 14430150867)) (lf 16577880243)) (node (node (lf 18790662152) (lf 13422362664) (lf 18790662152) (lf 18790662152)) (node (lf 516157) (lf 792723704772952100) (lf 516157) (lf 516157)) (node (lf 1007711) (lf 118759605272624) (lf 1007711) (lf 1007711)) (lf 17114603713)) (node (node (lf 1026919682161262724) (lf 17046683726) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 175926223011888) (lf 127557845606504) (lf 175926223011888) (lf 175926223011888)) (node (lf 1843417) (lf 1108015265201700972) (lf 1843417) (lf 1843417)) (lf 3522869)))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 9371765730346996776988) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943860034904130) (lf 972867688592605192) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1990819)) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510375) (lf 1008900880974069804) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323595) (lf 7674638246268285353998) (lf 130306155323595) (lf 130306155323595)) (lf 15906726093)) (node (node (lf 5704425477) (lf 1144021519279570988) (lf 5704425477) (lf 5704425477)) (node (lf 134702591025317) (lf 891797947766325260) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364884) (lf 936838887815807012) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 7986798679)) (node (node (lf 12684861581) (lf 109962840309806) (lf 12684861581) (lf 12684861581)) (node (lf 1400987) (lf 1062940781927301158) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 114361557975108) (lf 6510321741) (lf 6510321741)) (lf 3178765))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 15772000427) (lf 783713201815928862) (lf 15772000427) (lf 15772000427)) (node (lf 1035937878814244998) (lf 118759604944904) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16443547813)) (node (node (lf 95118293049483) (lf 1335336) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959783715651726) (lf 7822239241346715402292) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 43435743043599) (lf 972874286467776532) (lf 43435743043599) (lf 43435743043599)) (lf 7449731119)) (node (node (lf 1237015) (lf 95667980976156) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503480342) (lf 936833944174329870) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804653084887) (lf 9076734923155465437220) (lf 135804653084887) (lf 135804653084887)) (lf 1144050110474928310)) (node (node (lf 15101075615) (lf 109963377180726) (lf 15101075615) (lf 15101075615)) (node (lf 1548461) (lf 114361558589520) (lf 1548461) (lf 1548461)) (node (lf 6510338135) (lf 936857579513495620) (lf 6510338135) (lf 6510338135)) (lf 3473693))) (node (node (node (lf 1543577607) (lf 3375457) (lf 1543577607) (lf 1543577607)) (node (lf 97318390292645) (lf 900815587817930792) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614601) (lf 6051171644292049518604) (lf 114912455614601) (lf 114912455614601)) (lf 16040911015)) (node (node (lf 43433863536647) (lf 13691805772) (lf 43433863536647) (lf 43433863536647)) (node (lf 105564995961004) (lf 963882476215320652) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436448841) (lf 828759098526138390) (lf 5436448841) (lf 5436448841)) (lf 7315726385)) (node (node (lf 118208171532423) (lf 105563719991326) (lf 118208171532423) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 738675561106538518) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493385) (lf 118758396428326) (lf 123709622493385) (lf 123709622493385)) (lf 14093884496544902529086)) (node (node (lf 1351717) (lf 116561655005256) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 1062958374113345606) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 9076861042636729712710) (lf 1843297) (lf 1843297)) (lf 3326247))) (node (node (node (lf 11208417415) (lf 3375473) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488486540) (lf 1144030862041055272) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7181295691) (lf 8560226075896518934540) (lf 7181295691) (lf 7181295691)) (lf 7449976939)) (node (node (lf 1543675923) (lf 1144000075715338268) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412517) (lf 891797947497889800) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 8560036937906308562980) (lf 14430134419) (lf 14430134419)) (lf 7852679221)) (node (node (lf 253979) (lf 14362001448) (lf 253979) (lf 253979)) (node (lf 1007677) (lf 891802896575283236) (lf 1007677) (lf 1007677)) (node (lf 1007691) (lf 1098979475960266800) (lf 1007691) (lf 1007691)) (lf 3187075)) (node (node (lf 30239724199943) (lf 123159664394326) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581247) (lf 1071984265065775208) (lf 1581247) (lf 1581247)) (lf 843811) (lf 3473719)))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 774706000279437342) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115943859833552900) (lf 7674593206973476683784) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7047258181)) (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 7527082325669036064814) (lf 97318524477583) (lf 97318524477583)) (node (lf 990906280989769868) (lf 8781587005880947834894) (lf 990906280989769868) (lf 990906280989769868)) (lf 15906676909)) (node (node (lf 99516339626131) (lf 900819991971561526) (lf 99516339626131) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 1062934733606715404) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 47834326425623) (lf 7674737337554715590692) (lf 47834326425623) (lf 47834326425623)) (lf 113039213249465437307715638)) (node (node (lf 1302559) (lf 117659421818926) (lf 1302559) (lf 1302559)) (node (lf 4362575901) (lf 101166882185264) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 118760544862278) (lf 6241755165) (lf 6241755165)) (lf 3211535))) (node (node (node (lf 4630618117) (lf 3408215) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 918821190637289502) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 891787497708224520) (lf 44535120453701) (lf 44535120453701)) (lf 7047274567)) (node (node (lf 112710479093893) (lf 13087637548) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416622125) (lf 7896125296833490157620) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644900102929465414) (lf 1071957876316946452) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203773452463)) (node (node (lf 3691241495) (lf 109961632350236) (lf 3691241495) (lf 3691241495)) (node (lf 105015777091751) (lf 1071941932995690510) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 1108004266595762212) (lf 135804250415255) (lf 135804250415255)) (lf 25233899624)) (node (node (lf 123158188507292) (lf 117659958689846) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592287) (lf 130854233006190) (lf 4362592287) (lf 4362592287)) (node (lf 6376054863) (lf 1044949469739221060) (lf 6376054863) (lf 6376054863)) (lf 3473695))) (node (node (node (lf 2617368583) (lf 3490145) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125901) (lf 918833285130780712) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668971721) (lf 7305649320498383061004) (lf 128107668971721) (lf 128107668971721)) (lf 1908841)) (node (node (lf 9961593105863866925062) (lf 14228676692) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12886352044) (lf 129752774959212) (lf 12886352044) (lf 12886352044)) (node (lf 123709085556937) (lf 1044936278686892054) (lf 123709085556937) (lf 123709085556937)) (lf 1657385143260479536)) (node (node (lf 963857191810515078) (lf 116558836432926) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076653869361651826838) (lf 85222218039318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866671304) (lf 8560226090190170095654) (lf 123159866671304) (lf 123159866671304)) (lf 17114783983)) (node (node (lf 88255274414894044026257412) (lf 13690847308) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 118761215098907) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457348688) (lf 1098997070293794896) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391789))) (node (node (node (lf 1122313) (lf 3178869) (lf 1122313) (lf 1122313)) (node (lf 26941189316623) (lf 9371729710346070769708) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053954476615417994) (lf 6125057700878335901710) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 15906726059)) (node (node (lf 12013707411) (lf 1144021518340046878) (lf 12013707411) (lf 12013707411)) (node (lf 11363716799950764785684) (lf 1062934733338279944) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 51132995510293) (lf 7674638258362913259556) (lf 51132995510293) (lf 51132995510293)) (lf 16443662549)) (node (node (lf 1269907) (lf 98967589650476) (lf 1269907) (lf 1269907)) (node (lf 1007679) (lf 1044925283906158628) (lf 1007679) (lf 1007679)) (node (lf 1810643) (lf 118759067516976) (lf 1810643) (lf 1810643)) (lf 3293443)) (node (node (lf 88859811120682653817520134) (lf 783712100156768284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581245) (lf 1099008061853302892) (lf 1581245) (lf 1581245)) (lf 1925349) (lf 3391803)))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 1204363) (lf 1204363)) (node (lf 10920940892388331929636) (lf 918821190502776862) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 98531217821732469624815622) (lf 792708305771692040) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7852564549)) (node (node (lf 24740957888523) (lf 3506559) (lf 24740957888523) (lf 24740957888523)) (node (lf 96218744414351) (lf 864786791201767470) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472298815628) (lf 6125057704176870785044) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 1957999)) (node (node (lf 117108525670533) (lf 918844280247222307) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 698139315632504846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672278) (lf 8781541981979301953572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140204310323415)) (node (node (lf 10551960982613777399822) (lf 105565196386356) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559221) (lf 118759068229680) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 1071971072872398928) (lf 15101304989) (lf 15101304989)) (lf 3277079))) (node (node (node (lf 10000343173) (lf 3539287) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416781) (lf 9371909846634584522782) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120453641) (lf 7674737322161552801800) (lf 44535120453641) (lf 44535120453641)) (lf 7986798663)) (node (node (lf 918820095354028164) (lf 12215148598) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362477615) (lf 9371846809433940754486) (lf 4362477615) (lf 4362477615)) (node (lf 100949364644900102929432590) (lf 6493992586751244533782) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139654017663150)) (node (node (lf 47830836371475) (lf 117658213859356) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669479) (lf 101165472841748) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 828759099599880230) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007723)) (node (node (lf 303139) (lf 112163071557696) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 14496784452) (lf 8523341879) (lf 8523341879)) (node (lf 6375989279) (lf 130856380121156) (lf 6375989279) (lf 6375989279)) (lf 3227941))) (node (node (node (lf 4765048839) (lf 3195235) (lf 4765048839) (lf 4765048839)) (node (lf 103915728511117) (lf 954863182198259752) (lf 103915728511117) (lf 103915728511117)) (node (lf 972891882211819656) (lf 8781388846397831544844) (lf 972891882211819656) (lf 972891882211819656)) (lf 860201)) (node (node (lf 96217938911367) (lf 15033172035) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282405043) (lf 698136016694919176) (lf 12282405043) (lf 12282405043)) (node (lf 15034097864) (lf 1062968269382451222) (lf 15034097864) (lf 15034097864)) (lf 1990771)) (node (node (lf 7896026205551422750854) (lf 11543085096) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565532897460) (lf 1044920335768289302) (lf 105565532897460) (lf 105565532897460)) (node (lf 1007709) (lf 9076861025044543668262) (lf 1007709) (lf 1007709)) (lf 17114718399)) (node (node (lf 125906229436549) (lf 139651667968076) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702576) (lf 1062963871671484496) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843423) (lf 9076861048134287851600) (lf 1843423) (lf 1843423)) (lf 3457327))) (node (node (node (lf 9740205152082650513412) (lf 3309943) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049810471) (lf 819749695416352812) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 7305649321597894688782) (lf 59928820162629) (lf 59928820162629)) (lf 1071986469458493610)) (node (node (lf 1220629) (lf 112163272884264) (lf 1220629) (lf 1220629)) (node (lf 134702591025331) (lf 698136016963354636) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544308434414017740820) (lf 9076590807967389319204) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16443416757)) (node (node (lf 51129237020685) (lf 11543363628) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548467) (lf 1107975678689460260) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 8560181059691454447664) (lf 1827019) (lf 1827019)) (lf 3482023)) (node (node (lf 127005338427527) (lf 1008892084880736284) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581233) (lf 1099009161364930670) (lf 1581233) (lf 1581233)) (lf 1925351) (lf 3375425))))) (node (node (node (node (node (lf 155659) (lf 3522881) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 9371729701549977747484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 6493992579054663139336) (lf 1630403) (lf 1630403)) (lf 1925315)) (node (node (lf 1138699) (lf 3473785) (lf 1138699) (lf 1138699)) (node (lf 91277957880799342247591950) (lf 7822338316140471222316) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827885064449117683724) (lf 8781388847497343172622) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7315693613)) (node (node (lf 3557007381) (lf 918841537910636588) (lf 3557007381) (lf 3557007381)) (node (lf 103916265447573) (lf 792718755963994124) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269854716114) (lf 1044936279626416164) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 7986896951)) (node (node (lf 10537312397) (lf 98967723868206) (lf 10537312397) (lf 10537312397)) (node (lf 1564827) (lf 936839992360697894) (lf 1564827) (lf 1564827)) (node (lf 999920077649821850) (lf 1108004267401068592) (lf 999920077649821850) (lf 999920077649821850)) (lf 3227913))) (node (node (node (lf 1089541) (lf 3359055) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 7527046288075924013086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127008023044231) (lf 101164197117960) (lf 127008023044231) (lf 127008023044231)) (lf 15638241445)) (node (node (lf 9887797112474035109892) (lf 10940039198) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7010555477762724118670) (lf 963865983540903982) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232238784527) (lf 972867689397911572) (lf 52232238784527) (lf 52232238784527)) (lf 7449927727)) (node (node (lf 954862087519248530) (lf 86871887822876) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11437512784544503578662) (lf 101165472792590) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804250415315) (lf 8707800041680603316260) (lf 135804250415315) (lf 135804250415315)) (lf 1144050111280365750)) (node (node (lf 8191210140077751713934) (lf 123157382692916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058205) (lf 1107982275759226928) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 135254427238518) (lf 14832738461) (lf 14832738461)) (lf 3375389))) (node (node (node (lf 738671712145571973) (lf 3490139) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 90673421184014633310388236) (lf 1008900880973791272) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729796874249) (lf 1044953869933412360) (lf 57729796874249) (lf 57729796874249)) (lf 15638257831)) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (node (lf 11215908654132681343016) (lf 1144019866924728384) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 53331750412361) (lf 8560027923010472411158) (lf 53331750412361) (lf 53331750412361)) (lf 7449944113)) (node (node (lf 118208171532435) (lf 95668115193886) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802505322663) (lf 1044920335634071572) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509781) (lf 118759605190694) (lf 123709622509781) (lf 123709622509781)) (lf 134156258083004)) (node (node (lf 1368227) (lf 139650862661696) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 936857584546742342) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 9076734941847163109446) (lf 14967038111) (lf 14967038111)) (lf 3227943))) (node (node (node (lf 10134610055) (lf 3457387) (lf 10134610055) (lf 10134610055)) (node (lf 6936768500368374268044) (lf 1144024264971190312) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 1062950676525318156) (lf 1663051) (lf 1663051)) (lf 15638249672)) (node (node (lf 95668115988614) (lf 17047249022) (lf 95668115988614) (lf 95668115988614)) (node (lf 8929043885775664726162) (lf 792718755695558664) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309199059) (lf 7305658340891777351716) (lf 16309199059) (lf 16309199059)) (lf 1108019665060905138)) (node (node (lf 18790645768) (lf 13690830888) (lf 18790645768) (lf 18790645768)) (node (lf 499763) (lf 101166076878884) (lf 499763) (lf 499763)) (node (lf 778267) (lf 1044936280431722544) (lf 778267) (lf 778267)) (lf 1843393)) (node (node (lf 8412526040113556504708) (lf 117661971955796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691389105) (lf 129756868862060) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843409) (lf 9076861061328427384936) (lf 1843409) (lf 1843409)) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 7527172387765978988572) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926090784102505085681668) (lf 8560027915313891016712) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8929278100447367282850)) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510351) (lf 1144008871808450604) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724082829) (lf 118756785815566) (lf 114912724082829) (lf 114912724082829)) (lf 15906726061)) (node (node (lf 5704687637) (lf 918841538044854318) (lf 5704687637) (lf 5704687637)) (node (lf 134702591025301) (lf 936833944040112140) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269854716052) (lf 118758262210596) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 7986667575)) (node (node (lf 14832345229) (lf 112161863598126) (lf 14832345229) (lf 14832345229)) (node (lf 855787295240175770) (lf 1071947981182058534) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321693) (lf 14497022020) (lf 6510321693) (lf 6510321693)) (lf 3195149))) (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 11745452171) (lf 819741998834958366) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 1044936277747367944) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1892455)) (node (node (lf 112710479093899) (lf 1597480) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959783715618958) (lf 7527172400960118521908) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61029271330887) (lf 936849887495585812) (lf 61029271330887) (lf 61029271330887)) (lf 61030076637231)) (node (node (lf 2080563219) (lf 98966515908636) (lf 2080563219) (lf 2080563219)) (node (lf 101717107957927) (lf 118757658837006) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 1044953871812460580) (lf 122610110881943) (lf 122610110881943)) (lf 7986913385)) (node (node (lf 15101075613) (lf 112162400469046) (lf 15101075613) (lf 15101075613)) (node (lf 1548445) (lf 14497022107) (lf 1548445) (lf 1548445)) (node (lf 6510338127) (lf 118760543928388) (lf 6510338127) (lf 6510338127)) (lf 3522845))) (node (node (node (lf 2617319431) (lf 3408225) (lf 2617319431) (lf 2617319431)) (node (lf 97318390292621) (lf 95662746484776) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906183) (lf 6125057699778824273932) (lf 128107668906183) (lf 128107668906183)) (lf 16577781959)) (node (node (lf 43433863667727) (lf 639043) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879694508) (lf 1144030862041055310) (lf 11879694508) (lf 11879694508)) (node (lf 6510223437) (lf 972874286601994262) (lf 6510223437) (lf 6510223437)) (lf 7315529777)) (node (node (lf 118209782210711) (lf 109961766567966) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 747682760361295894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905638600) (lf 972886382303821862) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 14093884496544902398014)) (node (node (lf 29140078370853) (lf 117661166649416) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292319) (lf 1071965573368102982) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 1044953874765250640) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457321))) (node (node (node (lf 13355901063) (lf 3441009) (lf 13355901063) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 1144031961552699432) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214667) (lf 9076861010750892507148) (lf 5302214667) (lf 5302214667)) (lf 109412288176133265261412394)) (node (node (lf 3422724115) (lf 774708756708950046) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 936833943771676680) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 8781397866791225835556) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7852564533)) (node (node (lf 221195) (lf 15033172008) (lf 221195) (lf 221195)) (node (lf 516147) (lf 891802894427799588) (lf 516147) (lf 516147)) (node (lf 614427) (lf 1107986675215024176) (lf 614427) (lf 614427)) (lf 3195139)) (node (node (lf 56628540203047) (lf 139652339056726) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557171377) (lf 1099005862830047336) (lf 106115557171377) (lf 106115557171377)) (lf 942115) (lf 3506487)))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 819741997224230942) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 972868788104249352) (lf 1630279) (lf 1630279)) (lf 7047258149)) (node (node (lf 13624500363) (lf 3408255) (lf 13624500363) (lf 13624500363)) (node (lf 131403519221927) (lf 7822239238048180518958) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062963875027697804) (lf 1044953870336065550) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 130307497500845)) (node (node (lf 117108525670547) (lf 107214598160438) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 1071941932861472780) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 972886382169604132) (lf 65426780905495) (lf 65426780905495)) (lf 140204310421719)) (node (node (lf 10551816850382935736334) (lf 123156980039726) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074925) (lf 96767425675312) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 118761215950928) (lf 15101305045) (lf 15101305045)) (lf 3244303))) (node (node (node (lf 4630683653) (lf 3424599) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 963857187447881758) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 936823494653018120) (lf 57729259987013) (lf 57729259987013)) (lf 7047274535)) (node (node (lf 112711552835717) (lf 11678277678) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719405) (lf 7379562420672666271798) (lf 3288719405) (lf 3288719405)) (node (lf 100948774286038799349235726) (lf 1071975468502990868) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139654017663206)) (node (node (lf 5838725143) (lf 112160655638556) (lf 5838725143) (lf 5838725143)) (node (lf 105015777091735) (lf 1107970730014720014) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 8707908128071660404772) (lf 118211661586583) (lf 118211661586583)) (lf 25233883240)) (node (node (lf 123158188507292) (lf 123157516910646) (lf 123158188507292) (lf 123158188507292)) (node (lf 8523358271) (lf 135252279517302) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 1071971067906097220) (lf 8523604055) (lf 8523604055)) (lf 3490079))) (node (node (node (lf 4764852231) (lf 3514795) (lf 4764852231) (lf 4764852231)) (node (lf 103915728511141) (lf 1008905279020367912) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311039013001) (lf 7674584201973245181964) (lf 119311039013001) (lf 119311039013001)) (lf 860263)) (node (node (lf 9961593105864873598982) (lf 14362001475) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1466419) (lf 130852286586990) (lf 1466419) (lf 1466419)) (node (lf 123159329734856) (lf 1062950677196406806) (lf 123159329734856) (lf 123159329734856)) (lf 1657385143260282928)) (node (node (lf 963870386419851410) (lf 117658348077086) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653868811560468630) (lf 891797948437413910) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 9076734924254977064998) (lf 778333) (lf 778333)) (lf 17114783967)) (node (node (lf 99517413499013) (lf 116561923440716) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325151) (lf 118761215713360) (lf 17114325151) (lf 17114325151)) (node (lf 193520556818512) (lf 1108004269548552272) (lf 193520556818512) (lf 193520556818512)) (lf 3457325))) (node (node (node (lf 2751537159) (lf 3195253) (lf 2751537159) (lf 2751537159)) (node (lf 61026184060967) (lf 7527082324569524437036) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 6493992582353198022670) (lf 1679437) (lf 1679437)) (lf 16040943819)) (node (node (lf 12013723795) (lf 95660598951971) (lf 12013723795) (lf 12013723795)) (node (lf 11363716799950764670996) (lf 1071941932593037320) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 64327135043605) (lf 972874287541518372) (lf 64327135043605) (lf 64327135043605)) (lf 16443662517)) (node (node (lf 1269899) (lf 100067101294636) (lf 1269899) (lf 1269899)) (node (lf 417835) (lf 1062939682415673380) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 1044931877553078320) (lf 1810635) (lf 1810635)) (lf 3326211)) (node (node (lf 88859811120685952352403462) (lf 819740897712603164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953526449) (lf 1108015258624950299) (lf 12953526449) (lf 12953526449)) (lf 1990885) (lf 3473723)))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 86866653413406) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768159698950) (lf 7305703361494888349704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7852564517)) (node (node (lf 24740957888517) (lf 3539327) (lf 24740957888517) (lf 24740957888517)) (node (lf 131403384971431) (lf 900815588220796974) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523139599) (lf 6493992585651732906004) (lf 44535523139599) (lf 44535523139599)) (lf 8523735147)) (node (node (lf 117110136348821) (lf 918844288233209928) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 698140415144149006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419007622332438) (lf 9002902910864219226148) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 140204310323383)) (node (node (lf 10671546511) (lf 112162266251316) (lf 10671546511) (lf 10671546511)) (node (lf 12953559213) (lf 1044931880975925296) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 1098992670636671056) (lf 14832804045) (lf 14832804045)) (lf 3375385))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (node (lf 33538124849165) (lf 783720896249823272) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259986953) (lf 972886380290555912) (lf 57729259986953) (lf 57729259986953)) (lf 6912794663)) (node (node (lf 918828891447050372) (lf 12885426211) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416605737) (lf 954863182198456374) (lf 35737416605737) (lf 35737416605737)) (node (lf 100949364644899552838074382) (lf 828752501456273430) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139654017630382)) (node (node (lf 47832446984211) (lf 123155772080156) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802102669463) (lf 85222083821588) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 7674638259462424887334) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2007277)) (node (node (lf 319523) (lf 12885540928) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 127553751547972) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 1108015258624950340) (lf 8523603999) (lf 8523603999)) (lf 3309861))) (node (node (node (lf 9597689991) (lf 3309923) (lf 9597689991) (lf 9597689991)) (node (lf 130304812916909) (lf 1144014369366392872) (lf 130304812916909) (lf 130304812916909)) (node (lf 1044949476249747592) (lf 828759097855049740) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 128108541542600)) (node (node (lf 783713206178758790) (lf 15033983072) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12148170899) (lf 698139315229851656) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734856) (lf 9076861016248450646038) (lf 123159329734856) (lf 123159329734856)) (lf 7986913395)) (node (node (lf 1543675913) (lf 11677319208) (lf 1543675913) (lf 1543675913)) (node (lf 12416630964) (lf 1062934734277804054) (lf 12416630964) (lf 12416630964)) (node (lf 761883) (lf 101166881472560) (lf 761883) (lf 761883)) (lf 1148553160883421374)) (node (node (lf 810742502000967812) (lf 14227767374) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 175926223028284) (lf 1071971070926241872) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101305049) (lf 9003083079038570184784) (lf 15101305049) (lf 15101305049)) (lf 3244337))) (node (node (node (lf 9195012228) (lf 3375481) (lf 9195012228) (lf 9195012228)) (node (lf 34637770711055) (lf 7527136367765052981292) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 7674584203072756809742) (lf 44535388872717) (lf 44535388872717)) (lf 1941613)) (node (node (lf 1946329107) (lf 13086867496) (lf 1946329107) (lf 1946329107)) (node (lf 99517816152213) (lf 698139315498287116) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262509764628) (lf 101166076166180) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 134705544077493)) (node (node (lf 10478020865789331144716) (lf 116559775957036) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548459) (lf 792724804284579878) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 972891880533131312) (lf 1826971) (lf 1826971)) (lf 3547567)) (node (node (lf 819750800901554310) (lf 1144000075715117084) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 565315) (lf 1108016360619688046) (lf 565315) (lf 565315)) (lf 1990887) (lf 3408193))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 7379517370382741323804) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 828752500516749320) (lf 1663171) (lf 1663171)) (lf 1925283)) (node (node (lf 1006739467) (lf 3506553) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 7896125292435443646508) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 9076536752677232869390) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315497005)) (node (node (lf 5704491029) (lf 94568939372588) (lf 5704491029) (lf 5704491029)) (node (lf 134702859493557) (lf 101165472776204) (lf 134702859493557) (lf 134702859493557)) (node (lf 990910679573217428) (lf 1062950678135930916) (lf 990910679573217428) (lf 990910679573217428)) (lf 8523800663)) (node (node (lf 12684861589) (lf 100067235512366) (lf 12684861589) (lf 12684861589)) (node (lf 1466539) (lf 118758397141030) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 9076861030542101807152) (lf 1810525) (lf 1810525)) (lf 3293449))) (node (node (node (lf 872488965) (lf 3457359) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 9371720695450234617886) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789314) (lf 891813890416492552) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16443613413)) (node (node (lf 9887797121270128132100) (lf 10603749406) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781505959783715651750) (lf 1144009971320078382) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028331806735) (lf 8560027921910960783380) (lf 61028331806735) (lf 61028331806735)) (lf 8523735119)) (node (node (lf 954862087049461892) (lf 10469310492) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503578646) (lf 85221681168398) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441748119) (lf 8781587017975575740452) (lf 119311441748119) (lf 119311441748119)) (lf 1144050111280234678)) (node (node (lf 12953313437) (lf 139650057355316) (lf 12953313437) (lf 12953313437)) (node (lf 1548469) (lf 12349300804) (lf 1548469) (lf 1548469)) (node (lf 1810589) (lf 1071984267011932264) (lf 1810589) (lf 1810589)) (lf 3391773))) (node (node (node (lf 1105927) (lf 3539291) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 1144008871808172072) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311039013063) (lf 1071975467697684488) (lf 119311039013063) (lf 119311039013063)) (lf 16577847527)) (node (node (lf 43432789794827) (lf 13691543628) (lf 43432789794827) (lf 43432789794827)) (node (lf 106114751783085) (lf 8265105225299742343240) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465225) (lf 828753600967917590) (lf 5436465225) (lf 5436465225)) (lf 7449747505)) (node (node (lf 118209782145171) (lf 98966650126366) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 1062934734143586324) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441764553) (lf 1044936279760633894) (lf 119311441764553) (lf 119311441764553)) (lf 2089087)) (node (node (lf 1400995) (lf 112163608428616) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 118760544624710) (lf 12953575583) (lf 12953575583)) (node (lf 17114587295) (lf 1044953874094161990) (lf 17114587295) (lf 17114587295)) (lf 3260711))) (node (node (node (lf 11208351879) (lf 3195245) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488486564) (lf 139646433083432) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302231115) (lf 1071957875780075532) (lf 5302231115) (lf 5302231115)) (lf 15638233288)) (node (node (lf 783713206178758790) (lf 864776894858919964) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482805) (lf 101165472743432) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 7674593222366639472676) (lf 14295916691) (lf 14295916691)) (lf 2007157)) (node (node (lf 1269787) (lf 639016) (lf 1269787) (lf 1269787)) (node (lf 499755) (lf 90170355908644) (lf 499755) (lf 499755)) (node (lf 680011) (lf 1062950678941237296) (lf 680011) (lf 680011)) (lf 17047486656)) (node (node (lf 1368103) (lf 123159530176596) (lf 1368103) (lf 1368103)) (node (lf 12953575609) (lf 130856380489838) (lf 12953575609) (lf 12953575609)) (node (lf 843877) (lf 9076870070726705397868) (lf 843877) (lf 843877)) (lf 3408183)))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1335429) (lf 1335429)) (node (lf 57727649128487) (lf 7822338307344378200092) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 6494001586253917896712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1876069)) (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221931) (lf 8265096202707324796972) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323533) (lf 972886380693209102) (lf 130306155323533) (lf 130306155323533)) (lf 130307900154029)) (node (node (lf 46732801187861) (lf 95662746656814) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 118757658820620) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1044925280483311652) (lf 1761367) (lf 1761367)) (lf 65428660084791)) (node (node (lf 121506572181645) (lf 11677581358) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575925) (lf 1098969578946330662) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 127555697705028) (lf 6241820749) (lf 6241820749)) (lf 3244301))) (node (node (node (lf 1409392645) (lf 3539285) (lf 1409392645) (lf 1409392645)) (node (lf 15772016811) (lf 9371765731446508404766) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575395639430) (lf 1062950676256882696) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7449944167)) (node (node (lf 112711552835723) (lf 11544059948) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 918833285265195060) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232104501263) (lf 118759605043220) (lf 52232104501263) (lf 52232104501263)) (lf 69826438094895)) (node (node (lf 5838659603) (lf 100066027552796) (lf 5838659603) (lf 5838659603)) (node (lf 101717107957911) (lf 1044920335231418382) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 1062968270321975332) (lf 135804250415303) (lf 135804250415303)) (lf 206716105818216)) (node (node (lf 12886196380) (lf 12214452278) (lf 12886196380) (lf 12886196380)) (node (lf 4362592311) (lf 127555698122856) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 1044943972181000260) (lf 8523620447) (lf 8523620447)) (lf 3359007))) (node (node (node (lf 4764803079) (lf 3440993) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577771) (lf 954858784151683112) (lf 130304007577771) (lf 130304007577771)) (node (lf 119310502125705) (lf 6493992581253686394892) (lf 119310502125705) (lf 119310502125705)) (lf 16577781927)) (node (node (lf 9961448981879698046982) (lf 1597518) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 105564995961004) (lf 85221547401228) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223433) (lf 936849887629803542) (lf 6510223433) (lf 6510223433)) (lf 7047094321)) (node (node (lf 118209782145159) (lf 112160789856286) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925142) (lf 792718756635082774) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866687700) (lf 8560181054193896308774) (lf 123159866687700) (lf 123159866687700)) (lf 14093884496544365527102)) (node (node (lf 88255274378863047984037892) (lf 123158724870216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325175) (lf 1098987171132375110) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348688) (lf 1062968273274765392) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309867))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 783720898397323308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772262603) (lf 6051198666989325418510) (lf 15772262603) (lf 15772262603)) (lf 16040960235)) (node (node (lf 5570207763) (lf 878296495940796446) (lf 5570207763) (lf 5570207763)) (node (lf 11363464594523139899412) (lf 118757658787848) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1744981) (lf 828759099465662500) (lf 1744981) (lf 1744981)) (lf 7852433461)) (node (node (lf 1286299) (lf 17046683688) (lf 1286299) (lf 1286299)) (node (lf 516139) (lf 936838892849070116) (lf 516139) (lf 516139)) (node (lf 104576584825608356753915930) (lf 891809487940780080) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3219847)) (node (node (lf 88858040197222780681601030) (lf 139653010145376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559225) (lf 1108013062084804712) (lf 12953559225) (lf 12953559225)) (lf 106994141370981130044981282) (lf 3522871)))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 864777994169024542) (lf 57727112224777) (lf 57727112224777)) (node (lf 47834058006599) (lf 8560036922513145774088) (lf 47834058006599) (lf 47834058006599)) (lf 7315693637)) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458762415) (lf 7896026214343152943150) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898132620) (lf 1071975468100337678) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906480301)) (node (node (lf 117110136283283) (lf 954870335600754742) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 1098963530625744908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672326) (lf 8560181053094384680996) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 140204310421687)) (node (node (lf 10551960965571011592206) (lf 139649654702126) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094074909) (lf 891809493645049904) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 1044949475108126800) (lf 15101305037) (lf 15101305037)) (lf 3293455))) (node (node (node (lf 4630814725) (lf 3473751) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 1144001175227056158) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 118756383162376) (lf 40136939708425) (lf 40136939708425)) (lf 7449927751)) (node (node (lf 112711552966797) (lf 13087653934) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416622121) (lf 7896107283534492270646) (lf 35737416622121) (lf 35737416622121)) (node (lf 100949364581849158054887438) (lf 9076861015148939018260) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 1144045712696983726)) (node (node (lf 5838921751) (lf 10469621788) (lf 5838921751) (lf 5838921751)) (node (lf 135802505339063) (lf 747682760227078164) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 9076843009546522525732) (lf 135804116066455) (lf 135804116066455)) (lf 1040507)) (node (node (lf 15033958558) (lf 139650191573046) (lf 15033958558) (lf 15033958558)) (node (lf 4228309039) (lf 108862053597252) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 1107999865461932100) (lf 6376054815) (lf 6376054815)) (lf 3178789))) (node (node (node (lf 2617434119) (lf 3539297) (lf 2617434119) (lf 2617434119)) (node (lf 97318390243469) (lf 900819985864507432) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906121) (lf 972867688861040652) (lf 128107668906121) (lf 128107668906121)) (lf 860261)) (node (node (lf 81605370723245044522893318) (lf 14362894422) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3691421747) (lf 135250333098102) (lf 3691421747) (lf 3691421747)) (node (lf 14027423944) (lf 1107986673470193686) (lf 14027423944) (lf 14027423944)) (lf 1657385142991847472)) (node (node (lf 963870385950048390) (lf 123155906297886) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719541) (lf 936833944711200790) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 1044953871946678310) (lf 761939) (lf 761939)) (lf 17114783935)) (node (node (lf 125906229502117) (lf 117661435084876) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 118761215451216) (lf 1581121) (lf 1581121)) (node (lf 193520556802128) (lf 8781695128555888640080) (lf 193520556802128) (lf 193520556802128)) (lf 3359023))) (node (node (node (lf 2751537157) (lf 3277173) (lf 2751537157) (lf 2751537157)) (node (lf 61026184060943) (lf 7822230229749414133804) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388921925) (lf 828752500919402510) (lf 44535388921925) (lf 44535388921925)) (lf 16040943787)) (node (node (lf 14161207443) (lf 107214061027368) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 1098963530357309448) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544200348022960848916) (lf 8560081973902582349860) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16443547861)) (node (node (lf 1286173) (lf 105564659515436) (lf 1286173) (lf 1286173)) (node (lf 94905178124558540946620442) (lf 1071946881670430756) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 7674737344151785357360) (lf 1810587) (lf 1810587)) (lf 3350935)) (node (node (lf 100617059360903) (lf 918820090991149084) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953526449) (lf 1108015261108060268) (lf 12953526449) (lf 12953526449)) (lf 1876163) (lf 3506491)))) (node (node (node (node (lf 1597579) (lf 3342663) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 954849988058611742) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 7674638242969750470664) (lf 127008023060679) (lf 127008023060679)) (lf 6778560549)) (node (node (lf 42333143932933) (lf 10940022812) (lf 42333143932933) (lf 42333143932933)) (node (lf 131403384971407) (lf 8265042160611307880494) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028331806791) (lf 828752501322055700) (lf 61028331806791) (lf 61028331806791)) (lf 7449960527)) (node (node (lf 117110136283269) (lf 112163272900684) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 738675560569667598) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248573974) (lf 9076689887159191650340) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 140204310192311)) (node (node (lf 12819095703) (lf 12080234548) (lf 12819095703) (lf 12819095703)) (node (lf 12953559197) (lf 1062946279485440048) (lf 12953559197) (lf 12953559197)) (node (lf 1810645) (lf 1107999869891428432) (lf 1810645) (lf 1810645)) (lf 3424537))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 819749693805658152) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 8560181037701221892104) (lf 57729796874309) (lf 57729796874309)) (lf 16040927463)) (node (node (lf 918828892453707914) (lf 12886237248) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3288703017) (lf 1144014369366589494) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 7305649325995941199894) (lf 1712209) (lf 1712209)) (lf 7449976937)) (node (node (lf 47832447049751) (lf 139648446742556) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 891797948303196180) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 972874287675736102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2007229)) (node (node (lf 352291) (lf 116561118134336) (lf 352291) (lf 352291)) (node (lf 8523341871) (lf 129752774836292) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 972891882009526342) (lf 15101321431) (lf 15101321431)) (lf 3326245))) (node (node (node (lf 10134560903) (lf 3342691) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577741) (lf 918839882200645672) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044953874296258696) (lf 7674638245168773726220) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 15638249700)) (node (node (lf 86871016292486) (lf 17046683683) (lf 86871016292486) (lf 86871016292486)) (node (lf 16308936883) (lf 698140414741495816) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 6494001601647080685604) (lf 1728595) (lf 1728595)) (lf 16577896691)) (node (node (lf 153933104447496) (lf 12214255656) (lf 153933104447496) (lf 153933104447496)) (node (lf 12886417590) (lf 1071941933532561430) (lf 12886417590) (lf 12886417590)) (node (lf 778323) (lf 891813893100847152) (lf 778323) (lf 778323)) (lf 2089185)) (node (node (lf 1026919682631049378) (lf 14362001486) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1441187619047702576) (lf 1098992668690514000) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101272273) (lf 1062977069904658536) (lf 15101272273) (lf 15101272273)) (lf 3391797))) (node (node (node (lf 109960357789828) (lf 3408249) (lf 109960357789828) (lf 109960357789828)) (node (lf 61026049777679) (lf 7527172396562072010796) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 972867688995258382) (lf 59928820162573) (lf 59928820162573)) (lf 7315742797)) (node (node (lf 3556941843) (lf 783720904101576748) (lf 3556941843) (lf 3556941843)) (node (lf 134702322573477) (lf 698140415009931276) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771155) (lf 891813892295540772) (lf 134704738771155) (lf 134704738771155)) (lf 1103514964915290292)) (node (node (lf 10478164980977407000588) (lf 117659287601196) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548443) (lf 101166211096614) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 8781587024572645507120) (lf 1728715) (lf 1728715)) (lf 3383707)) (node (node (lf 1035927981531652258) (lf 7527046286976412385308) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 581699) (lf 828740405888663560) (lf 581699) (lf 581699)) (lf 1892547) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p30576 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6f40278f5d0f0e3d5c424831f0f9207ca7abc6411ead3d9613981f09ec70ffc0de863d03e6106c18f850f0e513d8613880e69eaf18f40de83ff0f061e243c3888d0ff2212442d881f0f92106c0f8850f04e23d5c3944f5f91161e047aec07b1eb700b46854f59903a3d140f84f578c061b6c35c85ef0cd6349a7aac31f06bd3d4e0ae8ca29ea3178c2a7425b84b609341c64f4f8bc615427a6ce3f102d3d2e00480151e93140c18681269e8f0fd41af4f4590921f22744c3cd1d113d0e0de81f31e7607c418f8d2b04e215e632387531e02180c35b452d8a5a149c2c2454184ea07c229fc53f0af215027a0c06f1c9d3cfe271853c9e7b00fc0c28efc9e770c847914f3987ea06ba79bc02b004e315279ac63b0a2a106a1a9c8490f0d0d461a8838106a53cce31186629e63014404380069e4706f47914f2f837a09cc0f880cf1e5b1f14795c8790f293ca6298842c9e4f003400481509e4b00240a94f238c6a015c0f94427880a109a790c45701010c76034842a86330c741bd83189c7b01bc71e4f1f8b8a14f278ec52f084d056601c807d002602f20aac159002a055278dc1c30082077278cc4d30b2e126a3eac8710fa93c5e10f82869e2b022c05c4f13828603d418d835a9e230cdc198838c9e1f0f2c1a5460b8c16008a786c0f102a53c2e6e88dcd0d7e373a0e7c1bb006208fc0e74f098dbe3c02783c08b01b91cae04580bc8e4f1c9c2fe872a840b193c1024489878a1222782c0e10452022c1364f03912e1fa644187e89e03191c3a987249dff1c9439183490a753bf604580ba9df705d40b780ba9df313943724875911a21d277bc08b01bd3bd60e3822900453b7e0278ede9de709c435c4ef18c7a1d6e1ff8418852f0a5c3ad86b69ddf0ffc02d841a90ef21a443b4eed85b60e32775c37f07160992774c1c50c9618326a7c04d009e353a773c6bd0f013b9607b852709d93b8e325806104013b86139898e8f7301ec3dc888d0f051f7643c87dc9dbf0ffc20c8edd80f6205444587809d2300547484edb844e0a9276cc4a113913b5e2648966905b220c4164ed587fe06f43e0881503e61c3420d4ed38c7e197a440c3b107b51de63bc88809da30ff42074ecf91162052766c5770b06124a3bbc77710253b2e0dd81ce9d93017c03f4ec7854a1ae2762c63f0cb93b0e1fe8613087e103a760c6b9044e0e3275fc24f07193af6113809101b9030e0788122817f02fc00580c29d5f3abc2e84ebb8b3a124a75cc16b077204cc0cc4eb782d60ef4066819a9d6b1bdc379860c9d671cdc38387489d63174c757c3df1d5b214c42a88028913089c16382aa890b12142ac84888edf146c71c87b0824b0494006812880030014000847d0149020e0e1803d0c560c2c0f1408181060024040476d800e1dbc3b64eab8cea11ca754c5d30e9e3a9e6fc884a9d4b220c3cf4e8f8bc214c47474ea387a61d72750c6250cc13a7e30a81ce9d3b071474e4e71880a39c274ec33904053a6e297842c9d33071432282009d2f024414d80dc9d2b188c32f4e93833a054c748c01b01bd3a3e22385509d1b0b8c1c64e8b85b60d32744c5e3036d3a1e07881569d0b0fec2f281b69d07138c2c24799911a1e62740cb330b0939fe42488109cfb067473dc1510036037273cc88d0f7139de36f87289ceb1124739c6431cd139c62988447085939be079838c9cdb010c18881269c0b067470247bf8eee1efa04bc175012d0a2e148828b071939ae04980de885310142144e69880a10aa733c6491cb719441534e4f880a396a3d7ce4f0f5d399634d82aa8f671dec3d94e638c521a62702c0df00360542413ce05104d398633786b49cbf0fe46654e5d840a192c327875c9cb719442154e598c9e080a72bc1c50409395607a81509ca703c40a84e5182ee06e2412c8251c9f224c4254e4d823604540114e4b8b3a141a217c405085d39262028651085d391e0e28651040939162cb84d30925390e271850a9c8320343c7c8790f1d1f8e44988248efb1df43f14e3f911a202a71ec651040520c644988309c771e9c426477b8ef6209a3e9c88f0fa520e642a88389c731de441a4e37907221543f64e35902221243de4e338b461262718c39d1c3d1f863f088830f5138be0b8817501bd38b632d81cd19ed21ae43586d48ccf089c15346658cca17c43334e2b8bfa180c35a4e298be217cc35a48918c8e1c92435c891112621aa286c11f0a1921be3bd886e9c4f1cdc2dc86a70e9138961aa8e23870e0aba710c1c703920e3270ec7370b720ed43538e1d07b9387e113826a9beb1cdc6fa4e1d9be21d3a6fac6a71be9386e3e0888b101138661d586970e89385e32d86d69c0f0ebc7034e158ffa1e9e44787a68fbf223c3ef4e13880e10242c24e1189c213e2707c4e10a35383616d8e0b844e0e8c1c64e09939203344a6477f8efe20c428d4e0785ae0c9a42cc7b70d7b222c3e046bb9be20f82072c6bb0bf61af2071c0e300260392402c77d10091dae3b588590bdd381643888988fb721c43ed47d791261f5a701c0f10045380627185089bff1fec6fec8930f5d37ee44d87b590aa1ed26fcc893112137de1d182669beb0ed42dc874f1be70f7c6f8c89111261fea1f1c4c90b5a174a1f0c3e306c60f826f7c1690b1a0e4c0c04ded85761aac36b45d788de12422eac5d70aaa17526f5c3af07c1) (ReplayFast.packedGroup 6 0x3f2e03b865308ba3d3a7e4c0770d961b146928d271f8f19bc3a986b49f8b01bc7244fc380ee140c7e0c72d1a513efe7a78f5b00ee344c31983ff087a143c20d881511161e0410c807a9f7b01dc7ddc72d0d9634a439e8d249e5301b47944fb98c8610ae202843108553aa62d78ea89f6f0f5c0d74fb58862198a433c88d10cd348e0c981528f23222c3c840779a4601dc7d9c4310cc939ee0de8f7103e20c7c1388e7a9f63057466047f180163d1a3e0c8930fe20dda03bcd230f8201da7d2c3f505a51f0669086dd889a199203bcd231f4a01da147c3f906bd04be2fd865e80ef348c6048f5b00ee34040978ce71a2618f47d887c119e6019463e81bd008e2dbc1fa836106be0b6c18f83350dba0c141c68fb303ea1f2c3fc881f1f5e349c14782d09f67348c138827f1a4e18fc33b86b88dbb18f40de83ff19463ecc0fa87c30f9622343fc880b103e3ebc693863f0cbe183c68586dd08213ece138827f1a4e18fc32f82cb0c460e8c18d47c180ca31f4023820d0f823d960de820d1ec93ec66048cc11a0205746518f5b025e01c46898ce70c7a06f41ff80471f66083467983f506c20d7c17c831f1f62106c40e88490f9207d413882d09f6334041fa835f06c2344c5b785151a560cdc7d84fb380f618f41ff87890f0e1fe4424881f0f92106c09b8f70866306f418f833106ae07d413882c89f630b4406d828d035e0e941c6487b8dbe1c8a36ec62310f6342a097cc09025e3482334c4b11f3e3eba097c06718fa01ac6608d010c8a344c0238017001200547ad815d19463d2c7d88d2907fe0c7c19d8d2b1e6a1b7440b85d9111a1d1c4058669024e0d5c0974fb187fe2dbc1ae835f03fe0be418283c504e20e3414e8d2709623ebc40b8819111a21e440587950cd2034c0918087030a31527b5c6211f0519a63348f6a9f5f18dc258875a9f5b180c35c4fab807601fa7d4c4050c8611442154fa7838a38f203bc0771812348c7d2c08108ae34827d1c03b00f93e863ad8f9f81a63cac40c4f9d8be61ae27cdc6231da93e662bf857b0a713e5e01c807c9f2b00e403f46698a0619a46854f93860a0d827c8c533067a05527c7c30d0a061bfa7c6c33d06bd3e2e1fa8f87030a06bc1b0835f079a3e2618282f907193dd60c280ba86630cc419b825a9ee706140d74f298c8610142268f289e8f067406f4f4585263a62779c5ff0c02008a772c3ff06423cd47b88ebf9e8a207274dc19d1ded21ee27a8d2884bb1014320844d1d3501de03b825d1a16186c39e8d2890b70a34127809104611c4e18f8f468cd3186c694434586820d141c6425d9a4a185c68540779a4619a403b862104ba190c32f425d80ee04a46898f850bf61914673825d1a4119ae0de831f03ea09c414bc3f505a109761068cf31a023d1c6858f5b037a34ac31d804f07fe18845b7831f052e09c41e581f50f861f2c44687f91016207c2078f3508ea330434c832f04ba3afa2eec88d10b617ba2ecc63b07fe3cd428a881d0e26212443d429796de0fdc165836104ba093c16d8e89071904be2f187668253188476a40779a423ddc689804f1a4a34040948ce7041a33cc09780771e8e3484692863f1a4e19ac3208d2b0c7a06f41ff831f052e205c40e888d1092216c40587c90bde07d41388d0b082213bc7ba835705a10a5e31f86410bf617fc2fe863d07fe106c2878d0b1a4e3bc46958f3519820c7c332863d037a0ffc14b881110921f2435581f4852f2dbc7b9840f0a9617642ee847509023b942c28c55011e11ca097cd250252339c1068cf31e8e34947ad812919ce18f40de804f07fe0c7c0978d2b0cbe17dc2fc85f30c46342c69486dd052e2044424885d0f9217bc0fa866b1de50a5e6958d290dba0c7c673863d037a0ffc692840f0822120427a8c5519460a5c2f7885b111a1f0c7c481f51de73bcc69342979a4a2dbc3358d27007e0a5c1fb836105b60c141aa838d01e202340114f898c7a06f43e181f504e209fc63e8f3181160382097c31f1eb618f40de804f07fe2dbc19e8331066e33040ae8ca307ea0d84182838d1f0e31546858481081e2044404884911161f243b4881503ea106c138812f000e3cc404280e118f93e1e01f8185011a093405c46ad830a048a094c04f07fe07143228e9d04060804660833b066634ac79a8817111a202c1ff8f5b02ba328c7b58d0b16de103c23a848118aa00fc0c281290246383400d80c08cd3348c33486ad0c863e16310865e9f0719bc34c4f818676080a7bfc3fd005a10427afc66f0d711ab669186691a263df46738f5b0d593b56320865e8d5b18f40de804f1ebe07c413883ff00f63b7c3c187890f0222343fc888b10b6207c76a8d2b0c823d8c30186db0bde1ab435c8d269ebf013c3e0cf5f0f813df63108f7b8c8a197a334cd230cd23ddc6904f79845e0e327bbc643080a11342154f758db61b7469486230dfd19a66928d230cd2344a7b9cf6b0a9d3dc60de863d03e53dbe3228e9c9ed31d4c6934669809e3d6c03d87890ff2207c1ff866919ce3da46958f351982191474e8d009edb3d447b5c4ef0822342a7b4c66919ce3d5c19d8d009ecf223c42685ce9eaf1914387c1c5040519a60278f5b00f63d5c695863d037a0ffc3c187890f0e22343fc884910b6207c3e4841b03e607c438782710bde19a43358d271ebb18fc35c4f578c7a)) (q (ReplayFast.packedGroup 6 0x1ca610180571a42113c394426f8f222022134c26906fa09ba02bc20300ae0184690881b0fee01da40dc2031a42015c0308cc100b2344c3fbc651089e39a202bccc119ce015c690479f8ade0ddc3fb884480af080c02b8077089e0204101479b830a048400d80b8866f1924734414180c6393a03bcd211a02050403b8cf307ee0d841af832f066a2dbc706407780ee0cdc7dd8d2a866f34040a080770a660cf439386c51ed1050603b8d131a163484680883519e60fd41af836105b6050419b8e8906a910467a6875a866f2dbc680883519e60fd41b0835f05b60cdc706414199821e7c6518d01040620d467983f506be0c7c69080eb1a261044604881b1a5621a428a879b0282178c441483599821e7c6518d211a0203ac6898203106a339c2088c09103634ac43485150f36178c1fc835f063e0504441c193036d1e7e6908e5919e6080c68080fb00e60fd40b2879f11061ffc42785d507c2178c4e14e7780c201f272ccd1300ee3964685c4351a1539666608e5919ce20d66898077041e3b9441a8d2a9cb334041018c091f810d1e1a3819f02a138361688e0b05a5349e02f807c9a4b0b4c62ac3cb1c191fde42a87f68823080c6048d2b00c201dc689863307fe106c79a850f19820ce42084c0980c21dda41ac0770d8a349c3238fc88f971fe43e548118ea61c9a405c3f706c11e5601d8ec88eaf01f4279c00b01c110663238fce8823080c207c157001a01f21f7c03507fe1f0c3e5888d0ff2202c40f840f0822106c20c84f309e216cc233856f106a146a1a4c1c50692396212dc05f1d25080e6048d010406013c7c68d128407302403b87571a020fbc6798b6f0422339c101806f0ca220541f68787198205747c98ca28407302403b87571a02080c651821119ce0fbc67983f51cee34ac7de8d008407302403b8d130c660ffc21e82030a1e106c40c88790f2a1d5c1088ce7038a34041f78cf316de2044660833900d63a740fe864b04e20a441498d2718fa12c406a80d30326021404383f51e4e395462a83590516096c1d280b8840701dc6048d13087a1d5c1088ce7038a34041f78cf31a4a0ce4035820303fa192c1498fb11a4e31f440c84b110f21e541f78cf300ee30243ab821119ce01ac0e28d01067207f41498c7d1a5309c40aa819301a93496690807718121d5c1088ce71a4a33044088ca31a020fbc6798f4b1a520fd47e68e7786760d7a71ec1c50676193c0ff4d259982344c03b8c09087a1d5c680821119ce1ddc69585150ca611744e6485b825a0342415c09101c120560e2820304020cb4145481182ba30223bbc1c51f011d5e6048077030e110c68547298a623d3a295c64d1e390c1e0378e6885f7223c4154187830e3482126c18507f606e20c3c0771812061c126852f1a5614c46608d0107de33cc5b7872d1a520bec6738f3b0f862234405815d1946140c18681250e7a06146858d2518aa3cdc1fe86130902103a17dc3f7038a01bc3288e3d04020cb4145830706c1061e1268c091a023e341268187198201b468083ef19e6302403b82fb1a5618c43968d2907ee3f5467381bd1ea2328c29580290c92349c2f18e930a9e31f4277827f1a1607c41fe86130f961ddc208452b830e3304126806d085d0bee1268187198201b468083ef19e619347c8833d1cee3a1c0ab83f706b63c4c2f183a503710be61fe8410830f061c6958c0900ee1cb4694815d1ea2328a0c3c18719ce3024126864d00ee342c1fe8613005a01dc31a81bd1eda2044424885d0f9207c4791831f0e4e1ca43a986db1a4e1a842f741879812340412683ef19e62dbc0e2806f0ca238f4100815d06760cb41458ca31a56061c7e18305024907ce0de81f2849b3024689804f1a0201dc31983ff1f96143c20d881511161e0440e88490f920fbc6798b6f05f214cc695872d1a520fdc7ea8ce7037a07cc0f8831f04e20d6c18382fb0bc606dc0cf838d1f7e093416742f99812340403b83ef19e6330417c8d2b0e5a34a41fb8361061a3d4a17cccc11812344c0278d0100ee18cc1ff8fcb0a1e106c40e88490f920fbc6798b6f0a563f5c67381bd03e60c7c0ae8ca307ea0d6c17c83050bc63d0c3b38d270eae3d6435f8e21071a31f4692867310b53f5e6608d1307de33cc5b781c50676193c10181ff00ce0a4414a8c7d034a349c2588a59026628727eac33906bd3d660de8faf04fe3d627e8c6471ebd3f3e3a987229f7f3cdc03d420580d607141a482049f630a4c14a8c7d1f5e349a7adc18502411e1e0e28fd48a8306f42a043ef9f7e34846048d0107de14bc2988d2b198205747de8ca287df34841f784311e9d0fbe7df8d2118121e1c65183ef0a623ec21f7cc091f7e1e1c6518d0102ba33041f78f5a9f1b01347eb81c519cd0fbe036864d1f1a0cf41f7835d02ae39dc07a831a9083145c2b78835906a220c42047879f7e348468087870a5e3f066958fbd80ee1cb4694830d1f1f0fe41b047879a4234047df8c090f0e330403680f102ae0cf47adcfbd1a551e1e03b804b1f8a339c3c385fd0be219347c78fc11a551e1e03b82191eb601ec03b86350f0e21243e48fd11f9d3f5e026804b19ce33047eac3391c793f4e31a8f649ea3140c7a84fd180d210ba7dfcfbf1a413f3e7b28c7c9ecf3d9c4154fcd8e5a34aa7dfc0771a263024027865308ba3efa7c0c64f1f01) (ReplayFast.packedGroup 6 0x20a40528c5700723e5c00980151e8609bc7a98ca484df38fc01a8ed10c2e34bc12f8fa51a050006040843100ae0004250805504de33ac319875b102e206471f878d1e5620a46748ce30c26029462685e3049a153c64d84ef006a0be2137c05500ae128404084311a26205c40c8e3f0f1a3cac414826f1a5a343c0528c5900723e5c00980151e9634d412f8159017211d40c28ca7006a1034277854f035a0b4a137c43100ae0b241fa80551a26207c3e5863d04dd0b262188d13102e38fc02a84a1082233f401c8f970c2600541648ec3081600d427786ad193d0b2623a847b1d120562137c66b06bd000602b8081086200046758ce500c633b2000c057010200041378d17089e34b2137cd0900a609bc19e844f16d632fc67f83f51eaa34646508f8b18a63a7c09682c89a3318d41fe8053037a03ac01a8e9f18a6346476188090d7a1da406481f4867b34540318d3084df342419e844f16d632fc67f83f51eaa34746508f8b04de314a68ec63500a603ac01a8e9f18a6346476188090d7a196c0f9433d998634540318f9704de315a000cd01000233942278ce8800334241fe805f037a014c7ac844f1a2e314c73880870066348c74f8e9701d200040ab8cff00760cf47a48d1f0e5a34727acc053037a34b462b8d151a62348a684cd0d089e34227a9c185024602e4277825f0816185c6974f518c463b4a7a7c3cf07193d2e23d861708163b4427780350d5a329a052c087006611f406880a509a2064c0bb8f458b9606c275bc3fb05a50b260438e7d006611f4404880d0f221e3c06780a704e208cc164426f80a609bc0968e9e9a3311d423d815904be346274fc3fd00a606f474f426f810e09bc73e4e9780a606f40c980cd02a60554074831f0ee61f240fa4ced99da338c7cb8c4d1d2e021c73e80331d6e20342e5878f014a0fec7284eb799c6313474b8eb69a63129c21786491a61348e1fe80871cfa00cc69188089d13097c6834d238f221da406880e91a4539762ca850699f7014c72e4cf180a210c467884a110a621c47448cfb1e8a33e267dc0531a3e397467d4f45863e2042676c4a7085e19246764f4388ea11ec05e825f1a5d3a7e04380331d3d05ee0bd80d288233414628841119f93cde08b80f89cfb00cc73e4f359092321a797c61b05f132e665f84a119713cb613981f0800f001c0694e718c6a18f468b4d3384e6391a40ec81d083b04d420e4cbb8a2a34ca65cccb900a632fc6628cbb041e39c278ec2dd01f13c4e6828ce1041e33ba74fce9f1cf93bfe2f38ed0800f3cac0034ef1806618cc73e8f4d08353b962bf8492882300cc73e863308213b8e0308e049d6f00cc73e84d110522032759c2c11be93896031842896db171c0d24b6988e2025a3cfcb6b0b0912961e58e24893b11f4768417b8f263cac71f88191da2179c3ad417981fa1db2000c4a1093a129468b8b6916da314c6848ca119ca021c1fe8e7d037a014c404880d0ed21e443c780ef01da0004067817b02f209e413e879e9d571b3c3618c751c0a321274fc769101109be13780d09d3b015468988191e56034406a808704e6313a74bcc4d08fa338a749c05304e618d40f84e8999823a1e75f8cf29cfb11f47614e718c7a09cc70cce19198100be017876c9cbb344c31e82731c31106671584189cb3128424f8c849c8f034c79681f09c33207c3e581f09c0b0a54695c64b0401348667886cf1a2d224e18f8154885b1944216488f80b63d8a446c64f1dfd222e02e8e6890f3014c797479b807e1e6a438c6371eb1176602c85d890cb019473e486380ca3812430c1c51cb9217e02e807c90bb01247e94855809a3d92429c05b1dc921261ff8f34908f06ec74f48078b6a3aca286c59d0a1906060b48180832b05ac0ca419b82d6066a0e9c1bb03a507460dd81d0830705a40c1417d82d205f20bfc16902fd102e1fe840a881b0ff4206441387fa104a0ccc16b0331065e0b5819683eb06f40fa41ef837a07ba20dc3ff083507c60de81f08e971cdc3a547518e6e1d423a6c7370e991d2639b8748883b0ffc20e474f8e6e1d3a3f7c8070fdd1eb640387ac8f47201c3d147f990aa214a3d0c8550f411dd63fc87748f131fe43c4477390921dca40ec84910391e5e4248796908721c4421482390e2208a3e6c8710f9920fe447883e8f9f223c3e74771911e1dc2410c88f104119b6449866c8fe7224c3f947e591261f92414c87910511e36446878c8ed3222c3b4466d90c219b2421c8650cd920fe431866c8bdf217c2f7483d90ba17ba2b7c8470add1fd6421856e8fe720f42b747cf907e15ba1bbc7f506ed1dc63f98376844b1f3c11240078ee2001a3b4c769000d1dce3b980068eeb1dd40034d138c7a016c250875a9a1701547d74d0180be3e5a679c05b1ee10c76202831c99cf071477141cf8c32073a660c05b1de1328e2038eaa98fb16ec75b4b6f80d63a72434c06d1ce121163228ea0906b019c74b40f982e603e2118c1c7046108060e2820083ff07140ff4473880e11ca0c8c16f032107960e181e483c7070c0f141df8386077a0f0c1c303c107f60e281fc885b101421642e583920b92276c40909d907760e181dc834b05c40d2434980d60d2240dc06b1edd1fde0338f448e5301bc72342038b46386203bc05500b631ca02bc7291a2601dc101805700be015463e87f100f9))) (q (q (ReplayFast.packedGroup 6 0x10c0208dbd196e31b422183e51b96013c42d8cdd067207f413882931932021c334485b8282057462443e5828231246d482111ab61e1c145c15d19b9092e6f3814118922fdc6508c6d04960a2c69c8fb31bca084410c843d1ab636a46c38ce51b950c163228662851705046248431042e08246f28d5b1972372c0378e7284970504624802717ee01d41458de5049634e40dd82090426356c6c38da90c8a1fdc40d8c9919ba021c0ae8cb707ea36f41b083fd060a20540378dcb0962342c40b88190eda3cac42d424b828231245fb862503c607841d1830319ba339c6ad820d1b52361c12583e499cf01ac4e643e5860633745fb82f7071a0f9419a835e86070504624815d1b520c2465b428b828231240138bf70422086410b8d5b1b52361c69c828b002a01bc03580671b96337464c815d010e342c65b881706121e340ee8121046605dc051428b860620542f881e303c20bdc125828b071a0ccc0fe4ce580de194440a830384aa0c0c0ee4ce38ca20802662c1e303c20c0c125838c994305046248ca11a72085c10482131bca330e6ad8d871b5232fe40d8cdd197705046248bf702ba3e2c65b4cb982823124653c4371b79329609989ae994305046248da91942356c108820d1b0e379412b8c82994305046248bf704c232846c3426184c2095c0f08f1b0be217cc17b88150516004c0ff823106660e32650c2191bca189440d81e319ba0c2462cc15d196d098618182608283378c0a08d870102115422b8c58993f10cc67d4031806208dc7654c9d8bbe136a64dc62b03c5321e2f881e0990b0e8c70f4c838c4a0782640c6131b7931fe40d8da884c309840ee4c79807a09a2639c61f1d9638d417c4c599bca1b3c6ed49cd8c8a189414bc70f0402078c62a81e082b3273409a894c828331640ac8d5b1dc6379c0308297193205046e580551a1612c440b88191c7e3cac6398c6d010e31e46ed80d304e23a646f28c7b9cfa36f263ccde318ef11540404c7382b2356c0308f96828305042258080828305646ad8ee31bce376c0a084510d8637920acc1591bc5315e0318fa884df211c62b8da882b3316414b8c9904de32dc040844f08aa115c6de8dcb1bb6379401a8d13102e38fc73c8ec31cfa11d46368c7302b131d60e88d3898e708cc12b8d390416211a638c03d03b93166218808084df09bc6e580631bc6113c7d5426f807639dc6ad80811bc636f422b8de508aa376c14b8c9900aa18cc21884a10eb6205c71f8e7d18da00ec6d4826f041634e412b830903b909be02a86330eb6207c3e5826e852f378c040845708aa379414b8dda98af0fdc11982d2989f177c26e466b8072217a14bc6c30d9e379c6c38299052e36a22bac47d12c9126e01e807c892b18d410881f085d31e0c3c08e790d7a074476581f103e60e54174821f076e1dc43f3832688ef12542ba849a88331d4c20c44118c7a016c13a849f1c310b26151864b1cad094e1518d2a82f732ec66140a5879a0d3a029c2e702490006029800100ae020463f8457190201847554053800202940308f970c8a0804138808108ae10c402b8053094201546868c57010e11f4019817a80a70294040865300a502960008061010210c402b866b094201542088c09014a34dc31d875b10323cac23b8cc50a2a277a052c0570cd6128402a8081086218cc3ad881910523cac40b878d000201847cb86c304a6381416480a51a21094e3678c59189e339c043827101a50356129867301a931be2e887cf1099316e02a8d0b04ee3e7a62cc6cf0d8633e2208c66b00aa015c250800100c202042188f970821314e16d8312989b193c100466b8002020402b866b089e014c69080611c0a1b0c68d466b80020184335808098970b8c77c4811845e1832335ce4908b111de19c8d2903f90fc619c8154867b09dc4c742c980c238147cb8c5a851f0fc41b041f58cee0356046823080a7014c19e8d1680a7113c2288d2c805f11dc3f94001805e015c0008c750d9e1b343638c811906097c642402f8002020402b802f19be33a422b866a805f014c02a80810862015c689881f0f9618f4017827303ea0c7c25088191e560b2406a8133051e32f2017c001010200bc22b8cf48e2704b43b6402f810210c402980571a26207c3e588191e5618f402a84a1082a0004017827301aa07d41648133197100be00080810862014c02b8cf7082a00bc65c865b19e103a62e581b6805f344c40b81bd00aa12841ff805f1a023a746278193010e3c340a98c9d01d200ba164c2c901a9014e000808100ae014c66f8ce508a219ae3678cea80a70004040805700a619ac69046ad8c2e021c019823b014e3904768466b81020cf622b8d1480a7014c227845100c63e5c62b8d2d19ea0cf40438635041e34ca198ce291da50b260c9889303e9097e31f8f8480030204218805700022c7c63986ad18f601dc31e8c7f08ae320463c8c7707ea0d841af871318e2097c1648e590cd63e2c63780351d86202435e8ecf06623cd2335cc71163e312c77885150cd6321a12fc47d04be312a389c3f506be0d8416d8b1f066a3832356c44f18fd19ae1fb8297102234941b042c998ee330440f87cb0591097e23a847b02b2097c64142c98cb609be38981f280030204000845719d20204000845108ae10c402b80531a2a34342508d13102e206471f878d1e56) (ReplayFast.packedGroup 6 0x9840a08c49193201241258d87043201ec3c18e3f19ba0a3c1508de90c220214325804303ba36f417c84ef024a049c1d480150402061470f42a19bd218440a08c4904320b9c1f487831cf20ccc0e882a0866705041998c4887d30504624807b066700ac150c3031a710986042864b02820984624428f851e0c346d4428f9932092c6c385291a720ccc14782a0866705046248219007e31b46de82cb08861ef41a9880a8543049c2818de2851f02143258bf7002a03cc100870f05420a741a7838d061a0a3a196c5df0a9d0b2e30a8030811f023c651424b8596092a183c67704610b2e04282950c963e7404282950c96080400481ff028231245fb82cb1bca085c6d48d3906660cb466242cb9da60212125c085052a192c1258de504ab3b4c7ce8084849702143258c9902823124125825504c310c421e83071b9509560a08c490092202c63682551a7200ac03d425597ee0104130424b810a0a543258bf7049634e410081ff0012039435c83cf0be619dc0f081e304aa3bb2125c24b1b51093630185f30dfd092e3c18e790282312401588470466021414a864b17ee07fc199832d0d720b2c33b83ed071902160a08c491bce092c0428de5049a31b41f4852319ba1b146c38c7b1ab61e6c64c880b0f0236a476787870fe11e6e0428de51bce1b143cd8d8698f705046248de7049601341f4824d18da205464c879b9bce02146f286c31bb6148c3cd8cdc9017009c024807a8fe3342c6e5479b833a3a12291c3e9028231241268c6d004e092c025807b010a37943c18e3f049a31b42918c7b1bb5148e2918de28a53010c1888c9a8a471e0c71f85e1010a379464083e9028231241268c6d004e136423a8ed11b790fa60428de502820fa462444ad8a52148c2c2424d810a37940a08c49049a0fa62218dbc84af11d4768424d810a37941268d390c2a12b46f3824b07d2095c3c18e7903a20b9c3628d87101636a21f4c1411892011c025804919ba3a6c64c4257895a092c0a0807b18910936256824b028231241268c99009201ec1268c991bce02146f287f10d8a361a126c257196e09346e580691dee0c3e0a08c4902ba32ea12bc30f04ae361a187cde7010a1b146f2425797ee095c0c28f870f360c3c17e8303071a33741f4819f035d1fc60a08c49009201040428de51bce1e0435e87f11ab609fc24a44ad82823474624426f86120482126c24d004a01046de8d391bce02146f286130d86376c1378e7f1da2378c23a85e109b109be0428de51bce1b146c3824b0f7a09ba126c24d09591fc65fb826184c236a2256cde7193212c412589668953184c68f424d8282312468e8dbd028231240278de7010a37943178de3095a2024767875b093e12a43628ddb196e361c2f0824c895b022c0428de50c263b4423a8f75196e12a60428de5028231246f3815d19ba067436286c31b0e3a146ed432f80ca3d1a042c141189234346e58ca71b7a379c6868dcb0c6e0504624804f010a0cbc6c3824b17ea2fe40168edf00f612a4256849f0f061e0471f8e790d7a3b3c2a0841b1ab61fc469c861f0062347e17c8ed10b1e138424388230fe91fc6033814118922fdc4e68043196e0a2c0338bf70fe2273268ec02d1b79150631c85409a1b0cbc6c38de7010a31fc3638dda810b0cbc6c38de70282312464c804904ee36a468e86bd1d9e1e446788d5b0c8a347c0698085010e31b46868dcb00de3e9c10083330556089c69081851a4700fc05c4d21993236a40a08c491bce0cbc6c38d1d0d7a33c46ad881b19cd347e25384b11bb6372c0378e749a3b36a468b814118920cbc6c380490496379c3c087b700f6346c63680871a3a32dc42d815d1b96337431b84b1103634cc6ad4d1d9a3631b42188141189236f422084371bb6372c6f185e10aa6140c6f4861b006239cc69c80091a21346e68b8cb91b96216c65b803f1a2234e46de8cb91b96216c65b861f03a23b2c1738d1984661e6a68bc1411892009401580291a7232dc688c6251a1f0c240f14d0d9972342a678c63910a9339623a8cbf8c3e3b4263fc64318fd205631c802710290cbe3328ce51a720cbc6788dda865f10c40a08c49065e31b40138cbf049601ec3c18e3f1a1336f467ec61f093933c6218844919fa372a672c14118920cbc636824b1bce3ecc67f862d0c86372c6788ce51bb533fe312865e99fb379c31b814118920cbc6368027197e092c03d8edf0f0212c435e8c990fee356c35581f099f318dc678c027093e3b7a33dc46f0cf533b616d834e997f0504624804d0092356c3fb8c98865f0cbc6d44cbb833a3372197c3f5065e32fc6ad432f828231247d982d304ae34e4015824b1bce2fdc6618c99011632ec66e819d00ca0d7c1b080dd066a0cbc7054cc38c72013440ac27f07cb01ec77381f08497379c0a08c4904960f946f28fb3102a31b40208d390412084c661481587ca37940a08c49102a361c10682131ab636a469c881b0086339e62c8cdc902b0f946f280250012050462488151ab6082469c8da9008636f465b885b1b9633946ed849f08fa330440b8e3f07ea10341b084f5061637a2672cde31943114c3324c7f88920c72331c643089a198a42dc1411892057466e8f291bc52056322814118922fdc63f8cdd02ba36a465b881507ea3e4a1f2c009028231241088219042e356c6d48d871a72)) (q (ReplayFast.packedGroup 6 0xf6c6f3cdf10e9907fe32781fe9ab713ac07c43f7839a196c6ad83f71a09379616a838c9bc7019c0fe4ddb8d52372e1e085bd0e9d36f632d87349a3b347439a4da9872a073417a4d878c5207826adc2bf1c59350619c806b1ca508f6371823c9a731cc433b874c9a6f03147324d358c52077a178c37505e134ce354874a9a63077c697c62b0c521d12236c5af08d934ae32d8d809a53087c15a82469a4b0db4179448788ce121a42dc3b50d4e16e442d4d218abe13e268ec77d1111346e0fb8f0e8ee71dcc41e4d19876a31662da8c589a2f0ed43a64c6d8b7231b2688c3ed0a35343632d8d969a1316ec1e08c6c99cf1aa43a74cdd85b60c5a291c5bd0a4533161938f030e99120e23384829977196c3994cb98fd21ec265bc64b03fd329e03382aa9947130c6f64c999bf21d3a640c2091a8131ee3d6882e98eb20144444c6d8d4e1d3a62cc7070e993126132862903c52fe6271853a97eb119c25c486b80ce008a42dc86b0e9d208e3d984b88feb0f043a68dfb03351fc641384b28fb71abc3a747d9820a06023e8c74f104e12e23cdc38704cd1b861c182668dbb1cc433bc779112d18761e282aa89ff13fc2c246118e221d32301c137064d148e1dd846d8e121d321f7c8230f550fb641c889a87d311cc2c241dd808607721bbc12b0e020d3a1aec62503bd0c3e03684288607187c01842c980ca380a150c63d03e109563dc8030847b03cc172423580ce0b220c7c13719e503b630a802b0f061e0473c86bd108e074424a8395043e03b20a0c02b0f720b2a076c635009a12541bb81f2810b095407680c5010a1a6c0a08c4917ea2fe41298d5b009a063c69c802b0a460a84034807b0f061e0473c86bd06060c3c7988c6d06ba379431a8615108e12540f981d1047a08d41bbc2d7076e0a1c3ed837686bb021407682a1060601a47988c6d0a46050462482531ab6013412a818f1a7200ac03d87831c7e0a2c2248d091bb50c3e29181411892021407682531ab6013412a818f1a7200ac03d87831cf20c3c63683ed00610c3e18180ed054201a479843038a460504624808501da094c6ad804d04aa063c69c802b00f61e0435e82a1051609c424a8de5089a378a150cdcb0542021407682531ab618f429181411892063c69c802b009a0954062869b17ea2fe403d87830f0239e435e8ecb03a233cc0f8839505ae0edc10f87710fb20ad414342a1831e0fb469c428b80d20cda0c7c085028231241f4818f08620cdc6e5843d1bca18fc750418f87d2021407682531ab609541508dcb0c920cdc217828b196e14a46f483ef1bca18446f184470a62151c6de8ddb19ba063c40486bd1e460c7c6d4830306b9063e0a08c49005a02145fb8e7d1da231b423a808f095a36a40c7830902490a2e1f482a11b960214324842f028231246f1853105150a8618782a11bc90fd627a8f2e87df010c6888da8861f36a404280ed04a6356c31e83e90282312402682551f1e0c0c184830b19ba32dc6f4830f0c2239ec0a08c49010a03b41298d5b0c7a01345fa8bf907de36f21f4c0ed00ca33746d483031f1d098671f804d037a00b4309876d05f23b44236858f09721dec3fa425581da02140a08c4904a6356c10482551a71094e033825284ab02140a08c49042209846f240ed828231241258d5b01da095410483e9008634e212acda90a4605046248c99009236f4016807b0f021af41258d5b04aa3cb40f98d87063e180c6f286130c3a0fd41ad461d9b52148c0a08c49193201246de802d00f61e0c73c80ed05ce0c2463a46038496356c0a08c49193201242918dbd005a01ec3c086bd04aa07cc18f8da90f0639e407683331a720d7430f82e703a109566d485230282312464c80491b7a00b403d87831cf203b41258d5b0bce18d46f283331a720744173835d028231246de802d0a463264024807b0496356c31a8de50c5a1e0435e8085063e07bc13882548a4705046248dbd1bc611046ed8431193909f630a802b0c6a01243c187811cf21af442381d110ba12540f982d7072a09e413e87c10fa2091a1f4c0ed0496356c0a08c490412084469c8da91a223792174c5fd1f5903be02081e081db32dc6f181411892057464c82e91bca050462480290092092c6ad821107d201ec3c086bd092a06f431a81f304fa03b46e580850c9233740368531085d03b6014804900f61e04767878307fe3b7c20d84af01921db407580ef01da0c9c71b851a87d305046248085088a10f46ed8dcb0c9221a414542e98282312442d8dcb0496356c1508d39041200a464c8049197201ec7d987811d9e1af43c1824b1ab6050462482a11a72082401481bd193201245fa8bf907d2372c1ff863d198207c4064876d01d60ba41f6c61f1b790fa636e8de285430214130c6251da5092e0a08c4904c237946d4881b19ba31641308de51b52092c6c3814118920ccc69c8213054236f2199c0431a210a861308de51b52345c0a08c491932012415087bd06a63ecc03d42a1810a09846f28da91ea237a430e8d170282312464c824b1b0e012401881d118da0b9c68d807b030a1e0c0928e3f09de0be2147c6e105c90986042864b051e05046248ce7010a192c130828f80d61c3c19c8da884c305046248d1d0282312464c80490496361c1308cdd051e0a8410c807b0f0639e41998d390596211c68c8c6c8667) (ReplayFast.packedGroup 6 0x11fe001837f071609ac4768bbf08f62bcc01e8f490aee160c24c8b1308fe0cdc225897908fa2f6a23fc00317e211fc3628be88c6338bc598447f800623b423d8af3007a2dd45df8b130c6200947dc847e8c630e2c1c28207042a2e2c5f486450402114444582aa88ff0c0c3de8e7f17ca33f453b8bda88f738bc001837f071609ac4768bbf004a2c4c23d8b75008611fc5f484430432184c598804910161e0c3c08be51c7e1af47678e7d05f23a4c5ed84ef17161b145f886310bbe23bc5e5841b0a1e153a477c447066d18c6318863317ee2f2c2978447085911fe5df847b16ea23bc23f8431086e39cc5e548ef8c4a08347bd8b8a88ff2efc23d8b750c4a2d1c23f87831c7e0fd45f98f35176111fe0ae807b17ca2d740278f29179511ee10983030f7a0d4c23f8be908f62f2c027843700f511fe10983030f7a0d4c221880b00f61b14598804d17e23d2c1518b8a88f7084c18187bd1cfe0d4c7dc880b19fa2cc463f8bda800723b41bf838b04d623bc001847f1ee216042bb803b0a0e160c24c847b04762eec2408a85168605bc7c5c10713fd3dc6001847f15dd3d5604380a688ff0dfc1c5826b11da23bc001847e99ff085458bcca115e111fe23d85830aee126423f8a7782de05c430c447f847611fa30cc5e1036111ee56c803d00763d243658b110c7e11ec58784571e6511ee57e8b0116120dfc2bb83890b022c5c18d850b14ed000e0018f55000611ec5858e750d9a2c3223dc00311de23b43658b110c7e33fc23d8437161111ee01286cb1622013c03d87831c7e39e423d8b010c323e2a23dc02500862c2457e86171da20fd423d8b0f1ee22c5a67fcb11042633fc5804f8b9e923b2c580400391de0dfc1c5826b00063e2c7d586cb1f5b38bc5974fab8d962ef421b86ac9f173eac11d85830aee12647c58bb69f57160c2bb86491cd210c424c8fad1c5e3eaa7d6c6ad0d962ef27d5c23b1f162c9a7cec431088a0a2c5e447bb88762ee207ec0fd0ed111fe23d8978800711fc477800311d900c65948f9d1705000e001857706fe1d12001c2130c3200c43dd878f0c7e08ec0128fab014e000c12a84311e653eae01284810c3218fc23d8f33042610c42248255009e2eda7d4c16f020a27fa7d2c4f515093e7e0ba81711f3b0a8c07344d58bca135223fc8ef0c7e08ec67f847e8d5b1204356447f88fe32845b8447f86fe0e2c13585830aee125c02b847f12f13e4e1c485810eee3cd43724f8d81be0aaa53bc4f505da29da7c5c48112f123be1c5838511de3e1e71782aa9f032d4c5d38f7586723c9a7b8c4531e653dbe0b9817102ba2d945a5833902a13db62d88366836b17940da48ff95fa057457f48ef86fe0e2c13588ff0d823d242c18577162a2ddc24c8bc10902290410a820711dd240e0738e8091ff23b41bf838b04d6160c2bb803d09321b045e08b1515ea120411d8a41041a0864477cb8d1d322faa476c37f071609ac48088ed06fe0e2c1358173070a05d44818f6f11de0a9c0e280231e9222ca477cf4902ea05c447f88ef17e209dc06e8b3091df23fc0ba817101ce05cc0ba8f69038a23bc0114f499eda3d245894f6f8b0615dc24c4f6d846e08ec5ba4f699ed209dc1398b8c9ed3160c2be85770b022c8413a8e809e9705d40b880e692070dfc1c5826b0b0615dc5cf8903160923b61bf838b04d6160c2bb88ed173e2c147a5890389322d8c11f890309022e527a5cb05173e160c0b9857702ea070c0118499172a12044654907970209cc593490182e605d448348ed9e960dfc1c5826b120205cc0ba88ed047208ec58081c31ed2008a7a1c4a11e853da671786050bfe3b1e1c583851d8d3d96773807a920f07840e185f7004523b61bf838b04d624047a585770b06126471788ec920b0ecc1ee490382e605d44818905004511ee483847f08f62c22483cb0d09022ee2476c38b02e60e140ba8171054a23fc4778023120e23b47b2890291df05c4484890511de3d960668b2709022bea7b1cf63040e084c5714f6396c208345704f619ec208541078b609ec32dcc1038b889eb31ae47a9ce2f05493d2e0b9817516263d2c01181c316ea08dc1bf838b04d622ba7a5c37f071609ac4808b8b162605d40b88405177e2f2c019863d00b63d4c5ba82370c3e081c7658f4b0f6d3d4e2fb81e09e971af479681f11ec22cc2480c17302ea071401185f712022c4c7a581e116e93d2e11b88b2920315dc2c18499120208e44828f4b1ea63d563658b109ea715dc1bf8f510e893d2e2fb84810d963b4c5de49018bee240411d88b29203078458048ff82e605d448088ff00453d2611c8b009e8738bc57d4197826a065a79ac30b03bd3cc605081829e5f13042c580a103060fbc7444f038c4e1412778c14d0a793aae3f487fe9d4319d42c24e9f8b1a1f6274ec1450296008a74dc5af0e6e05a42c687ce9d2f138c2a38506855b0c441564e898b16121a742c6f50df21832382c5af08da3a9c2e846e98e0a1ba43984e7b8bfa17c437f4e7188c6116c321842e88db0eec2364e658f5e175272cc0b30321394e2bf857b0a790d9e0cd82498f5e1742122c24906ce09126d9cdb3188610dc6e04c27886611046134e41811e161271bc391056638da156c62b03c90aa61568383055138de10f82469c5b0b04343885b8986216a70cc58f0f9d380e3838e0e9bd3)))) (q (q (q (ReplayFast.packedGroup 6 0x1a9c1e0858d1d5121a63628be68a9b01240258b2d10d22c7226ac6c5179901e616584d51a1e011455180270006086403c88ef0a9a192c5c1804d1c5e01ec59487810d7a21722a6cfc717a21cb439e8bce80f3153426a8653178e01e419b4b53977623bc5db44d59a1e01141658aa3004e0864319804f00f61e047678a630a1e13540b9817108322f0c424815316a51356687804505962a8c10c80270c66013c03d87811d9e298c28787831c7e1054329861305f23b442778475065a117c26a4aa3808a0864001867d161e2c240168f49162a23bc5518b0b0c66013c76e8a62954700b425f88ef15462c2a2a6c2cb097e01146878219000619f4362854d161e2c0458a802b11de2c2c319804f00f61e047678a6316122a8e0278633159e08640b38edf00f616cc3c18e2f1c7e2bec25584a88a9b011436282cb1a1e086400180270a9a3ec4319804f028201ec5bb87811d9e298c287873d08322de43968aa28a9b011410c8f711f5e2dc2165c04505961b3c58642cb808a343c10c8653004e0b2c22e86cf17aa2f145dc8633009e184c2f1807b0f061e0471f8ecf05f2298c277850f0a990b2e16580031a1e009c0228219080a3ef47e08f8b0f0638fc7d286cf17720fd439e8bde9f8709c47a54fc18d9e2f527dec0450d9e1b145ee42cb808a343c10c8fbd1f623f0416586c51f5e1ef41a986cf1f162f727e0c0451f7f1b3c02b4fbd804e0864319804f1dbe050402b84a11f7738bc58f4fb18432160c2be85770b021e7c0a086c5009a01245e68b8304a62ca2558c4a115613ebe10c81410d8a01340248be7170e3e7c5964fab967a3ea60ad815d16a53e960b981750386008c0218b411cfa2cf27c5c027101601ec026804b02b62d347cf8b1c9ee3111c4b14d0f9a1e2bd47a4c6c50089316e04384b118b5343e68780029de71b3c5764d0f97ee343c57c4d418a1e054a687c72d18131cf457b4bf78c8e3f1a5f9c215059501e60018629038619bc1c4858100f2117c324860d1f8e2e8e39e86e4956338bc5934aa384322c645bd81410d8a01340248bfd17223e7c59a4a7594ea192c3238b9094eb2ff43278b8c94c7013c20d488b97663f1c5da480982e605bc0218122882719bc77441df8bca06c203cc40508bd01162098b9d160a05c45cd888b008a077c5cb863300f22b9401e8b9516c610d41058a7717262df45cc8c091cfa3dd45d28809169e3b3c02c8515083501e610b821116c62e4c5be8043167205c47ba807883bf01144458413173a298c572821703be2d8c0218b3894c701144458b9b08262e7401e844f16c6082c7278b7c83bf08445c98b7d0f0e01e2022c413173a2e6c0ef8044944b110c5ca42ed8bf61a620efcb95087e29dc5cc415b82e605c42988152808b104c5ce888b00a600945cd8b050b0605bc2bb8045007a00ec53b8b9516c62ce45cc84931cfa11f440987bf03a204144fb404588262e74445805303be00945cd800315ca056c03d80451725014e3098b94808b1e0c73c8e3f004a28945d282ed172a01140218b3907ea2e8c36f830b0dfd0116012816f16c6014c02242ed9c7e00941764a258e5a27fe39e8ba285db13bc17c8b9482b705cc0b8804f009a012c5cb8b7d169e14c40ad83391725077e44580251736104c5ce8b05000605c430785f10c52189c5ca89ff05da2b940228443144a13bc17c88130f122e4c03d804d0096077a512cb9d15ca110c5b1816f144a1ef4029c05303a128961a98e7f19fa2e6403d804f00962e5c4348b4e85db2e8c5b18b9506fe15dc1c4858100762ce4285831b09ea0bb44d049ff96c62e8c10b820b17262b945be8c0913fd283e10b8b931a1e2d8a445c88b14ee2e6a305c17302ea182430549ff8e5a2e92445c41302ea05cc4458023173a070c5b181c516fa082c45548ed8bc60fe40d9488b9732104c5ce8b050b0615dc2028b95092610fc23e891d0c2f01f422e448188fa232a23fcf85000511ee0b981751de5104e5cd8b95160a000c1c5838519422e64766847d082611345cb8f850c7e191423d8ba116fa0a9c591849f04fe2a8a209c41315ca2e546508b9908822c1423e8ecd138d11ee1c5838502ea05c431f8645054e039a209cf211735077e5a78d4116f9074e5cc80fd8c42114c32e407582e605c40a94003800601d45ca407982ba2d3a03ac003160a2e7c476837f071609ac2c185770c2e120424c8079047e2d8c5cd8043167205bc2bb858100ea077c3158ba30a1613d45588105141d01d601e8ae503b601d42218437173a198c5cb407580862ce401e8ae507fa00940b78ed11012074c48d8a63141a01d404d80fc83a7010c59c803d15ca05cc0b7817102ba2d3c5c98f2702a60d5c2a481b280f315dc2c1849900062c145cf848111da0dfc1c5826b00f2010c5c981d316720c2c7d48a7483a72ce42bb85811746142c7d240798aee160c24c8003160a2e7c240861711da00941bf838b04d62d8c0e98ae5008a2e4c03c830d0e8901e62408171144a185c0b7812509de104c40987bf039e01e41048a7f16fa35045a78135150e151c5cd41d396c605bc4ff802500762ce4082816f03a61ef473f8f8b0825000e476837f071609ac2c1857700062c4c24c8bbf08f62bcc01e8f4908fe222c5428bdb08aa2f92542c47d12f1222e318888b150329dc5f2488b97962f6c21984a11501) (ReplayFast.packedGroup 6 0x29044fb88fb0f06008c71f804303aa103459d810f14a510ae0138045065a000c03c8303013618842c18577046608dc21587830f0238fc7678a0d09263dac3638bc102062ecc1fa8f3517f528362c1857d0aee16043cf8b65009e283440d8777169621245bd4a0d96c2344c7dd491d9c5e3a02215c045065a01e4181809b0856013c026804b17062d5440d8ba88857009c215807a92372ea440d833316aa057459f442b857e0112081cb7717660ccc5a4409b8b0605cc0b7857702ea05c45888af117b22f24013843b07fe013c2158a7f046e2dcc0e1849308ba2ef4506891b123a026c0118043168a040c3c1807b041a05745c48a29175d040e71f876d0206103253fcb1115e22f645e4842b0876160c0b9816f0aee05d45ea8b730386124c22e8a0d14fe2474011804303aa2d140828aac97ab10ac027843b004e084c03d87830f1a3d547d6442b88fa2ef2181c04500f20cb42158bd915e22c440ba8173080a0c0c0e28023004a2ef42ef8b7300862d145248787175d29260ae8b5a8bbf110452485de94e32eec2208bd488570c0c328847e86070c0c21580030cc718843318aee8607000c2158621008a0c0c1068663170d0c0e022842b00060c0c581804d14e22a8c03d87810d7a150412f8b14994301ec773854094e30c0c1968b0d08822c22181c42b1f720c0a528c6c717710c0e022832d0856000c12f80270606013403d87810d7a15047bb8be686070c0c0ba8173080a070c011804313e72cdc0ae8b4d1e522e1a181c02713e62e145c08b610606292671a8cfc93e7009c026807b0f061e0473c86bd0a822ddc1818bc08cc32e145c08b6108fa08dc53f442b865a01e40228b1115e22f645c48bbd009a0834013847d088201ec3c187811c7e1af476885e710aa07c47e18b2e865b01e4022832d0cc22c445f58af1004e27cc5248a511712083402685410f861f2473c835300f610c41658b2f085611ec0218bbd0bbe2dca528c40502e605d40e286510046010c5de8b7304260c0c3de83531f5a10ae215880a9493011403c866115e227cc1c5832d070a292416582ab14a22c445978beb168a2ef45388e4f171129c61fe80870092009c0de85410f862f8c3b68e8f01d62d6a528c20d19c62e22524c44717c527ce03c8661065a0e2c1c28bc91f0e27ca514cf7516b527ce03c866115e20cb45f58b11008a05d40b88bbd086e316c0738b2e91ef10dc5de46618cc23284577466186fe0e2c5148265000618841968045070a38bc1558fb311ee114c42286611ed2190c525820d193923de7d980451c5e0e2c196838505562a8c2c1857d0aee160447b862d0c8a190c3208f69193a1d741068a7114a229343538e8091ef3ecc0228e2f07160cb41c282ab02ea05cc1bf8a2904ca2a8c0e180030c4205bc2bb8581089208047b488f7004607540218507193a083402689f3149201ec5278781021e1af45a48cf1163532765818b8d1706316c59048f79ed223dc488820d171a2e0c2588b20889311243304bcf88f619725bcc2a71e952a8e013802d161128a6196838b070a3e1c196800314522a8c5bc8621008a3d2c1828f69131639cc64e8a0096f3160c7228af695432a8415d82b512ed2bde0b7817103612a8e0018621025f04bc34c4aa192e20b044c44a9f84262d92538c04910aa1f241a98e75140201ea514c045065a000c56c8ae915ea18841c583850aee16045148f7b15c60a9c13a8ae71e6a0ccc57b8add0a1613d453882bf149d28a657a86210cbe2b8431686450c862b8c7b18aeb04ea016c181885903e10cb6001825f065928065e38437177517b601580271601177e1098302865b000c2ef8079008a2c445788bbd004e17b41968b730606187c3de835314020954405804d165e3e7c5c44a01886210dc19b8bc8865b2bc42f68629065a280431686490c96353c5c4807b0f0238bc3c24a018cde2a7c50080491f3e2cba500c6291f0611d42f68bbd00f61e0c71f8ed10c361cf45f642ad80860ab23c2c6bd10aa2cba2f6c66f041a084c5c48b73175e0714325862912023e4c008860c8bbf000c03c804507160dfc11982650c520cb45148a0116222f8c0138bbd11de2f2402785df0c5a11ec325804317122d14106815d00f62d6c3c080751d9e143c53145df91de2f2402783fd004e19bc2ef8bef0f0a08345c48baf04a608043878b6f165e09c418f8b5b010e212440b88191e561ad40678747025a17642f6876c8f0b18ec027817302e201ec3c08ecf1092298c6a08b5a8bbf23bc5e48aa10f0a0f5c3a985df0ecd2a861068b890eee2eba3c2c04f004e01ec7af878504e21f741624a018c7e000c1bf838b1402099254fc38b070a3d62514c07900060dfc1c5826515e218fc500c6290cbd0cb62188337065a3b14578432d88620cb421b8ec517910cb62188ec5177901e603c832d140210c419b852b088610f45a94a0180f221a64348aed087e2ba2434c443088a2ee2295caeb086a2ba2196c079008a0cb43628af4865b0114221831d8d8a2f02165c38b070a05d40b880e71cb60c7203cc0451a1e08641658aa3004e01e429584d50c66013c03d87830f0238fc7678a6310d2143c3628bc10c260be4277832c8a5701e402282cb10d2101425f8045071605bc2be838502ea05c4223852b1cd21d7432882a701ce3da42f08a9d15422a7c5148a010e6e)) (q (ReplayFast.packedGroup 6 0x14541908a96836b019c571820f008e01a4575863d03e21f143ee86cb15e600240b781710c320b1436783d7036a2bb22ecc17101c51076572804507160e14062841d15d601bc152866315e21b2c2ec8af28cc71074575866315ca011420e8aeb00de2b8c1398385018a0e2c1528ad900120dfc1358af3190608ec7b18a3c8bb31b1457a852b8c923d7a20ecae5083a2bbc56c838b06fe05c4295826515c208dc2ec8cff0d5b284c0668a428bb32b645728ae1046e0dfc1c5826515da12844bd452b90122b9420e827715ea09c465b87bd15e20c7c325804500d62b7c20a8ad900322ba429586ad15e619bc31486b71dd21d1c36d87170bb22be23dec04500120e2c1bf8c8304be09aa20ecaef14ee107230cc2330c3110760228809083a07dc0358adf02e22bb42508ca512a110763de8045101201ac56f8ad9010e011c0b8882901a63cac40c88fb15ea18dc20e8a2a91f720243258f5f15ca2b641c5837f04d62bcc11d8a6e90532bbc40484b115ea192c5728f5f15e61b2c58b480995de0314572838b070a2b8c152827302de05c40d885e10f7b2bb4330c4a1131d186611b8d8715c110360b781710c322c3a137c17302de00a42f6826f15f902a613880e280ef05bc0b88076810738244c54045808a05bc0b881de80f32eec5f18435178d01de1fc81ae808b000c054840d008a097c5ec404580f201dc206804517561ddc0418be10e5a2f7a022c40d161a01142c1857709260e2c1bf816f04ca015c10a832c89a310e421f8bb6881b0114367800300ee160c2bb8079038a124c054825f04a60114206838b02e60dfc0ba8bbd08fa13442028023007a09945b9823712f113465978bc90942274a206c0a90006103412f8b10881b1b3c02240a989a201140548bdd0d8a2f62054c07900ee0e2c1c2817502e202a401e847b081902a6022807909a202a42c1857709260e2c1bf82650f7a2a145288bc0815308cc40486610151202601e89008f7b1b3c58846618cc22c443618b148cc308dc3638b7689a301dc1c5838502ea05c4322840d9f1a0802054cb0d046e015a03bce2f00ed026e2c1857d0aee160458582370f3d01de1c580a9013601140018385054a103403b8f69085611fc2408bf30f7a39fc73e890689032cbc1398b8888ff2d841398b1e885719bc7ae407781360114206838507160a9403b837f0152099423f8431085625c411b8b67087e2dca215c5830afa15dc2c0895d1ce610aa23fc045081a0e2c03b837f0152099403c858302de15f42bb858109260cb47b0847f08a210ae2158b8288ff3d842c1857d0aee160473986610857081c3cf440d870a0e2c15280a9008a2c0c57d8b01040e09cc4ae4077813601141c583851c5e0a9403b8b0315f612847704077870a0e2c71782a50b060dfc0548265013601142bb842b0926103403b8237150901de5b08077163e18f4250808704e63e82215c433081b2d9c5938b81046e12841398a6e865b249c4b280a112b50c0e1c5838516f102a604d8079008a000c2c1838b02e60e142bb8175038600f4249847b004602a471782a506060cb47af8f68865b2434488847d09422c9a181cb0315f612841398910815310145858481176d026e7178b85161a01e4022838b02e60dfc1c28175054a2cac13988b7116a008c01e826500ae08dc4b84079808a0e2c1c2817502e20cb418180a9178a10345ee8079054e2e140738275165612c44c74079808a0cb403c83030136191423f440d8006011403c832d0606097c04d4367841a18f476f40a986ce2a8c0548303081a10ac23e8f43161510ae5588bb6881b0d9c181840d161610ec022832d000601e404d842b0c5a18dc31d8b151f8e2c62215cedf041a084c5818b01160e0ccc40d88fe881b011403c832d0606026c054847d00060114363825f17810d9e0548ad908fa2ba2054c003008a01e41968303013602a412f86c715e9054e3108ec481530c0c054843b08822eda054c045065a000c03c8303013618840548b0b02a608347bd8b0282a7013c5518b0900f61e0c71f8ed10bce3d0c76f40a9808a01e419683030136000c2c1838b06fe15dc01380a90396084c2ef826509262edc7b58cf9178102a62158045065a01e4181809b0006160c1c5837f0afa15dc2c080a904ca1e7c0a98f63153e206c3bb8b4b0a862dec28a8ecd150d054e67c8b771d9a3daa054c42b008a0cb403c83030136160c2bb8493015205d40b981c302de054c52089f711f6008c02181d5167e04145294153841a246c5c140a98b060cb42bb84930856009c02280790606026c0278153102e206440f8e3f0f1a20a43c48f55015201ec1068367093e283420684ef020e20242684a0d9782283459344d182062cdc1298b1a86cf05d40b981c302e213442c68a831466247c2d880230ba207541b3884d155e0d8c3d387d882a7160c1968577092610ac02280790606026c0a98002941b094c5c04153809e009c50681531efa29fc660875b1dfe2e0253fc49f0942097c481c583071615f41c285770b0205d40b882a71205054e199804f10261e2403d820d1efa05cc0b88b3702ba2d345c38f9102a62e44287863b14c528360278027141a08345bf8a7f101a1e3c7aa8b2504a61b1c5d94a7f82e62e9c0b88ed1081a179c2778a631012143c59d815302ba2d42506c17502e62e9c0e1816f00f6) (ReplayFast.packedGroup 6 0x5e61c2804500d20e2c03782a50a56000a097cb8504e62caa073c00301ce04bc0bc86310c520cb402280090bbe078c184841d00d6183c10c8a491689183e0978179083a18c4196804500d6183a318c631173a085c5b146318432084c5b94179825e05e40da8ae515e20cb410a8ae08c1f04bc5a78b9d042e2d8c314832d008a0024507815d1671177e5d78219172504be094812e8aeb32745be412f825e0cb40bc81b51f0a19142ba812d1f0a0e14322857d0c7e1d74097832d02f206d42ba86430cca0fe43b385e508b515d65bf820d17250cb602085de825f05e47be812e84b30e2c1c28e3d194e1dda097cf6316fa2d8c1048ae481cf000c2ba8bad02f2160c2bb8a770aea18c4314832d04b20104249812f0c1e039c334460f8c1e2b9a334ca770c620cb4020800904b215d47028bb317562c9425385830aee124c0b787bd160d18c62ba817915ce05e42ba86311efa19a2318c78f15cd17a631885e915e11e3e5bf820916c919a65d7821716c918c63188b8904122dca318c211042e2d82307cbaf04222dfa2f4cae304162b822efc62904c607820bcc1791e4201dc5d6417980ee177c01e8179175e2d941058b7e82f3002401c80450b0615dc7718ba7160e2ecc5d68a771236124c5d58b25094e05e22efc077175e01dc2ef85e91726083c5bf45e980c217a22efc0770bbe2d941058e7716fd181e2478efa8bd33e5c02245df807a0cb22bcc17302ea181430380228aeb05bc0b88f38893b15f409585810a860e141c582a517322c8c5cb8b7d17422e943ee827f0a2a2a9224bc6470d7111f62c185770926011402e806317322c8c5828b95172e12840bc432d84b2361a125c27104950a4e027802d00f63b7c3c18781095e12ac71f8ecf1a3e298a125c6bd03e104e609c878083df2164765400380062a045ed40a787160dfc0b78175017602fc0208266806705cc0ba81c500de008a001c03300062c4c25f838b06fe029c0b781711e722ec2096c16f02e223b2076c61f006e1ee476540a784ce160c0b78577092202fa019c0031626010425f85770b06124477d4003813200cc59880a700062e2a053c0a715e6079c0768033166204b45068bb106662d1c0f7806502ba2d720f7c0330c6104b625f85830aee026424b8575177d03b60538af3004e00cc569816716ea04b45f48445042e07bc5c5804d0d8601ec0a080ec83df00cc5988099000705d40b8806700060a4c06e40e78526039a096cb75177e029c579802700662cc422085df19fa2e7c40987f70f122e2c02680d1841201ea053c03312362cc2019c4bf0b0615dc04c849702e605d404380d115e604b45c581ef094e12845f88bcb080a19240318e69177e1144019847d17d239f4406878f014e08cc12588c70045092e0b7803d14a20cb20f7c4bf0b0615dc04c8497177e05e623e89d2825b034457984bf0b0615dc04c849700c2000c5df8ee308fa2fc425389d281a312fc2c185770132125c1c5837f02de05e4068804504d601bc5298bca81a32ec4043817903de38fc013857d0b0217a424e8bf101a21e1c0378651177e1ddc734842f1cfa14f42268be881a3129c02480c5179610ec3348d0b04e2206471e8f2b049603440968b5d00d60ce40fe412d8afa16040958515025a150c490876c893b0124062857d0b0205c42bc864b052a2dbc3e28e3d16ba150c5e5824b0942212428a881f146a2484096877483df0124062881703de2fc42bc864b052a2dbc3e28e3d16ba2f2c424824a83df205c3c98049094e034c13887c5179610ec6854179804e01240438b8b037a05e45ae849d141a08245d88b75066618945a381ef01d617a43b687931da6034c2538bf08bd30ff45df449d8af2202c773849c8af311045df449d810e01245c585e917e205e45ae802710161e0c3c08e3f1d9e04e46898bcb0af23c8c24e8be88af309c418f83210af2021224ec6490cbe2efc307849c82f32e2c013804902f229fc40587830f0238fc54186bd03e60c7c4874a838bce12745df4a7f887611145e58be91e522f92487c7811d9e05cc0b88d13179601b40a845e984fe18e42538e4682f32e2c0de80270092021c062838b02de0e14506820917622dd41998625168e17a40f780d30f263b4c1578a03121e05e20f7c27f03dd17a625381ef9da62fc209cc1bd0f221af40f881ef019e17a409c876894a712843de4a5184162dd2519c5bd033528365c5821117d127de21d8f9c81cf05d40b8806701cd246e02e8e2e92232e645ee8541170924365cc849f172d241e63e89019bfe0f7247fcb9d087a2e5a47dc443177520a65978439165120263db87dd894e12845e647c580de338a3dec93712f602844e947b78b0615f42bb858116563a0424f8b288cc704d45ac461982de05c40d7441d883a2df410c8b88883b08341088b9c858b05c44a08583071615f41c285770b020aac4b3895d019a2c8c5958e811ed2127c0378b28839f16f42918dfb1d7106d6022800915ca107456d8067036a0dfc1c582c504d618645798ad9047601a45758ae300ca2b7c0b88a1319062b840e787b70d7a04cc679461999063d8a162c1b5008a107456d806900ce01943108ae315ca0e2c1c2825f15ea0a9c13a8ed5058906d6022841d15b62b640da82710bb106d656d8ae5036a2bc2162cadf15c62bac2be83850712160457c83550a86))) (q (q (ReplayFast.packedGroup 6 0x9f4137807a84fb000c3c18e3f0d9e0f92137c17302ea011c455802284973bec04d41878136000c054c02d00560cb45b34031813602a41a98031004a00b4367826f000500c603980e7000605bc0ba80310d9e02ec30380b904fa08cc13188130496061a13ec475052609820b3c263017100c600180e70012059c13e8475006238fc14986cf04c1059e02080090132039c2c1857d0aee160411980311c7e39e4423879f02ce2d9a018c0310f0601ea018c17502e2013c0268049006109f60b780be837704340e841678c260ff40738167009e18cc03d8edf0f023b3c20d827d0e721cec56881bb0ed50d4e073800302de05d45cb804f02f201ec3c18e3f1cf20d4c1f280c1007e2e5459c83f513fd0f9623a848f17323b0c5ca435381ce000c1198263108e2d8a125c7bf108d02a604d80a90496135404c80e702ce013c3198edf00f61e0c3c08e3f1d9e106c3628ad504fa2f0218ec233018109f62d986130d9e3b442338d1e84df3bec130c48f1771092e016831c815302a4073812d02f218ba096c0671c5d02a6073838b070a0a9c054804d025a2e5c5d088710bb22c8a0bcc02d172904f613180c082770024717412d815201341c58385054e026c04c80e702ce1b1456a812d00120094020807b16ee09f4481412d8006181c3628bcd01ce160c2be85770b0205c45ee8cfb01c63a02054c60f16f9026e022809b00ce02a4096863116f904b607380450136019c05481790f2604ec5518635008a011c073807b0f021af424a812d04ea2e5c3558ede825b2f9c0968bb2827701140238b9d16222e245f58027194102a60bc87930136000c337804500ca019c0bc804701ce092c0548b0b17062d54013807b0f021af424a8f3b04e2125c5e840a981ce011402381790136019c03280030cde04ec125840d0c6603140738171004e01ec76f87830f021af4767813d169a02a424a413d8c66106c2d983ff097e000c337869b01ce059c424851304de12546798271027a125c56b8261178509be34d800314ea3f1c5c8424b97922c445c48b5b004e18f4429807b17de1e0412584968277000c337804501360194033817901ce09bc1f2813b17922e245ad8853092e2fba09dc179013609bc022804701ce04ec3e48353154601ea09dc0e702f2026c13783e5000619bc022806500ce125c09d8b8316aa3cec5e8413b808a026c0328067008e039c09d802700f61e04767841d0d9e2e145ab885317c110765a7884917490f960228067008e09c41f28bc917062f14254849487cb0114023841d16222e24013863d07c910760228047083a12a424a86cf16f912a602280470f920d4c03d80270d9e2c1220ecb0d170a009c7b2849484df27dc5ec843d178904ee5888aff16062c6421e8852813705e404d813b04de2f220a0c14106170e242c08ba284df2ca45cb80e71616000c3bb880b0f021af47498b830c52011400b800900320e242c084a909a904ee04d8179008a011c00480e7027610f4319841d04de009c03d8edf0f023b3c2558b2306161b14599430b80d62c7434d830a8957011403580030c52005c004801907121604258830b16be12a6337864b1dd21ad40f18e850ea61b92185c633008e106c287884903ce29d40018629001200641c485811116078c18584a90dca104c5fe44a988320962137c633087a039c0b38acf15f609bc3c187811c7e3b3c3ad841b095612bc2508aa309522c22137c26f160d10765518073008a01c4319843d008e039c0b8807b0f021af4767841b0a1e10743568b208f733f4459a441d887a18cc022804701ce01ec3c08ecf0836143c35e838507160a94039807102e2342c20e8b7d0d5b224c679441d81ce10f40018e93193a19bc35c8a750e5a1cf45c742938c263b4209dc045008e039c5ce8b11165e009c3dc807b0f021af409d8b5b00d62e2431e885482772e745978b11008a05e4039812b027601c20a0c66f083904ee3dc8c5b17d6192c0238003004e039c03d87811d9e21247e38bee813705e4022804701ce0e2c1c281711dd617b43c9807b0f061e0473c8ecf01360ffc3568271054a07dc0358141173a2dcc5888b2f16b606ec12a8237010e1db42f38a130276106a0a0c3ff008a011c07385ed00f61e043c88ecf0c66106c0a08b1f16022d2c04380cf027604fc47c87688283011402380e700f61e04767863308360ffc3c88783037605045918b05169e021c3b6813b019d050630a80e70c66059c0a086cf159e2bec1498b0881372f245cb809b108e2daa3c9c7b917921dde2218bb68d5b17b4775817901ce05c43bb862f0f261ee404d8b290d5a28f23dcc43d11ed1e4e07381790bda1ddc31785830afa3bac02280470aee160403d87811d9e1e4c4ae87bd0f721e7a3dec045008e17b403d87831cf218bc35582b5108e2faa3dccb1f1a162dda3c9ca43056a2932317c8ff172e2c8c5ce8ba10c5e1e3e2588ede8eef05e42f68eeb008a011c07380030cde1ddc47f8b9d172a01ec30987831c7e3b4435c84750be23e0a3bbc0e712ba3bac35bc2b512b518e631c854103e219a613f8b228c632e24307c6c5171904e65958b57161a2e141378027010e09cc09c426f80f6202c137441d8ea61ada0bcc41d173a2c140228069164601bc5be804701ce289440a817917411076022838500d20e2c03782a501ce05e4184cf6912b9) (ReplayFast.packedGroup 6 0x13c073807b0f021af43c1804507fe01d401885830afa15dc2c0812d028201ac0c785e70bd618dc58a8e8116be0954043876d01d6040a0c7c5830afa15dc2c08edf031e3a042508bdd08a62f9a0c7c49f09622cac2298b2c825b013c03d87810d7a0114033812d031e127c2a08b8508a62e1a0c7c04f00f61e04767804500ce061c20d80650d7a2e340c78b5e830f18dc31e8b8c82f3039c4b14141882a15d47b482a0825b0d9c76f8637171903f6073800302de05d405d80b908ea08cc1318b630c3e096203ac1791732014c07e8b97028200c40738b95005a01d432081d308f501d65ca838b070a05c403a812d04ae2c8c03381871f8e000a12cced11c6a3b2a12bc02d02f22e6400180fd172e050407384a11dbe18dc7e38ba0825b01d45ca802d02f22e6402980fd172e050402780e702e605d4305807b0f021af4767888f16fa0714011812d1646128447e4075972a00b40bc80fd172e05040738ba50c7601d45d0890d1dbd01d607380fd172e013c001814102f22e645ca802d03a601d45d2863b0cde3b7c25086b905462c8a03acba50c7605cc0b88b7d10a62d3c03a850f0836054440f831f0f9633ca0e9cba50c76013c03d8edf0f0212847678b2300ca10720bcc03102f2114c5cd4179800600c45ca802d01fa2e5c0a0804f01ce0e2c1c2817102f211d403d87830f0238fc7678153197e2e845b18d0b108a2c8c0c3c2a701c505e66278b9a828310dc5ca40fd973603f401880030c862e5422081d281fb03f40348b23080a014c0198b7d0062039c0018b9b089a054c5d08179198503f62028053006600c4321800302e605d401180a901fa2e6a09dc475063903f65be838507120974794844d174a0d545a78321122502a63108fb480a700c40018053172a02a421b8441172e2e645cd864301f902a601880031efa014c0548b9700120114012803101ce000c5be813b1742330c1378b228277190c00780110c4219bc0c340a98012014c0078011000600c431080e7009e3df41258b7d17420c0c4388b2280a70024018838b070a014c32280a902760aac100413b801209bc02240a98062014c32280110006188433781411dd1014e0548053001e004400180310c42039c125800917022e0c21b8025171a0c0c31b878f164102a602980090062039c00181e7009a02a4500813b06063da412b87810d7a15040f8863d1799095e012807a8277003c0088621049502a6029800f0022000c018862101ce02a404d813b049719bc31f81878c1a05067e3830a8277079c0128009060604ec5948b2b08222cca09dc04d03ce01ec3c086bd1d9e15044888d131799026e004804508a6026a054c009008a10c404d80a9086e11045e240a98f762eda04dc48f09ad014e00480450062000c054809b1eee190c01f800900a629c40268041004a039c001807b0f061e0471f86bd0a8204ec7688b7117ce11d407682331ed504ee02080e70006179c30f81f116ee09c400780110c4219bc0a0860c80a7014c59e40a9806202a409d81871759074608681071259061e2c08009000615f440d825f04b214f4724415b801239ca09dc0091eed02a60188009008a00fc4f9409b8c86188422440539f522eea018c073013600c4029843d088621a447d8bb706a6002401f8faa80a700c404d8003177a11045ec860717c610dc5e48009007e2d140ae815b16b500c60738031173a2ef401680a91712061c5e480530c7a013403d813b0f0a1e02029c03101522e24026809b0006014c1968b72830f00c40548b89009a026c5ce8bbd005a039c001816f02ea061c004806900a62cbc03d8b730f061e041318e3f0d7a030479684751dfd061e2028031013605cc0ba818716e606ee0e180410045061e04d80a900622e24073804d177a00b403d87831cf238fc30f805305f2074401f810d168902a6018809b02e202a42028033030e2ebc0258a28830f00c404d8bbd01521014019804116e6187c01f8b4500de00b4073807b0f0638fc73c81bb05f102a6001816f02ea2f240548b7304c6010405c40a9809e2ef4029803f168a187c027802d01ce000c0b8807b0f061e045d78e3f1cf23b3c17c83f503a213bc5f682e70c4e1bfc36f8bef109228a2029cbbd0c3e00b4073816f02ea01ec0768783046638fc12b80c08063026c00180a900a600c404d824b030e098420a8b531771061e04d80310496101413e8033007e061a13ec09b00a6092c13080e7170238bc026807b172a3da41494261800609840048efa8497014c018809b01ce000c13e824b0012011c034860717320f945c2424b84fa00c4165824a87cb2cac7b2885c8597000c1c583851ea614aa125c27d00a600c4073838b070a0a9c1258b7d17322e845cd8447059619a452543538c0e000a125ce2f1ed2092c024807b05271e0435e84950c61092e362824a84fb026c0188405006600fc037805304fa2ce45a086c5169223bc5a1427d81ce00c404d861300a609f43c18e3f1cf20be403784050066010430981ba84fb1944037817500f60574024827d1f3e092c3628f47169d09f6024854d1655092e2c1857d0aee160448e40538d9e014a0ddc1bb1edd061e0b88b3d02ba3e02029c09b030e092c0048041007e039c5b18b9500a62ce41378b23009201ec3c18e3f1cf206ec17c426f82e23bda125c09b030e092c018840501ce)) (q (ReplayFast.packedGroup 6 0x5666848ea707c5054e2de810303321c04095853c8283162c26685d2827b0bc4120413b8b263cc209cc58d072e174471d8e9e825f046c0c8410387821d3207ec5b50c21039e2da83b50e0e379c1f040c18b5616342e840a98992175204dc76f0331020e2db8135033101e615d888080eb16c439b85d31d52212c34d8dfd091203140cd406d8ba23a9c3a64053854e0aac045886a808f0f545b6403786560db4194403181e60a3a016c17302ea06ea012c6490d69000e016802515de02a4073817302ea014c00181c5115a008a001c053008a05c477b8053008a02a40018141006210c403a8175071605cc1c282a5006e11fc45a88b7004500de07380310862000c0548053008a181c0a08efb08ea05d40b780b9046601d4023803708a2026c5de4053804a039c2be858100c6018402e805f0a760e141c582a502e225744a0896b026a020c5a74031804a2e6c0128031008a0e14030838b00ba0a94036805300c615f42c0805f0a7605c403c815901072d341398b1c80db018c2be858100be14ec0b889930cc62512029c031008a039c001815300a60e14030838b00ba0a940318b9716fa061c0364053808a01741c2806107160a94184403181520094001857d0b02181c0a0803108f6018c030805d00be14ec000804700f218fc32080c1093a2d62023c17502de02e41198efb08ea000c0a080e700ea00dc07e4031815200c4023807e806f187c01b404781523bec001817502de02e434781410c0e0094031806100ba01e476380c100e900c60548efb000605d40b780b90d2a1972012c031004a018c2278046806300940168ae50062111c2268aed0d9e2bc2018c031005a000c012803315e229dc43440338c42190c32e4031805a06d4012800300622bc4029815b15b629dc5768ae5080a0e2c1c2803315c60a94139815315ea129c54e4031805a29dc041402594ee0094016803101073bcc5724025804a011c53b8031004a0e2c1c2817100c201741528103178a2ca426880828207039c012803114ee040c1c2806107160174152857d0b06017c00185770b0204bc5958b21163a10e420888530f723a02097c025006229dc1c28061071601741528171010610d421c8bb8820701745cb8b99164610e476c403194ee00c45e4802d15e22e7401280e707160e145ec804700c201740818829054a120433040479f2a0112012c03101ce05cc0ba8431004a11540548047173a2f245ec8103025e2e240e280231c5e2cbc25088ce825f040c67d8fac8207018402e8b8919f62cba054c00900720112023c00307160e140548141008a018402e82a501ce000c0b7817502ce011423e805d12ba1b3c02340a981ce0e2c1c280a9008a11f4775806100ba1adc152895c815310c407380a900e903f65db8bb9170233ec59340a982de05d405d8475017208cc04d8613006e3efa04dc6cf177100de01b825880eb2d8c5ca803701f90096018845d005a06d42188ae90006123c073816f0c0e02fc012803f008208cc56e8ae118e613d46044047825e2e62018c02d008e115c57284530006188407380751da600c203acf7d0005011e0018621060a000c0a980030c4200b4073838b070a0a9c03a809b0012011c054805d0611030607380c10b0615f42bb8581171a2f045ee8bcd193e3a02060cf6907160e141538138815300b4073800302de05d40da8af515c6150457480310f86123c73c80c10466098c57080370c3e3b2a04dc0e7005a000c3108075008a02a401c809b006102a60018621179d01d61c58385054e2b945cb8b7d030e01b40228039179d01b65cb805b174205c402e805f164618e45a784b104fe1f2440e8a2a80632bac5768af515d22b8c2198410805b000c016803100da1914054406d800600c4016843102a600b40368a01027a01d40818275027504f65c18437170104ee016806d02060e2c1c282a714ee04e60b880e3131e20243db84b11789040e5e68437178101b6018802d000618843218fb480a701a4137402d800600c4310802d00a6190c2244053800600c4029802d027a040c03a862101ce0d4c0228019002e011c03d87810d7a063c08180030062014c0168bb706a62c2c03a813d01ce0114023807b0f061e043c886bd07fa0e2c1c28b2904be021c5e682ab0c7209dc5c180cf00d623d43898b54805b040c02980e7000605c4036802d065a2dac5db8139008e012477b8b28827300ac03d87831c7e05bc0ba80ed027632fa016c06d027209bc2028053006600b40268049164100b61c2840500a600cc1c582a500ea05d40b981390046070c2bc806d0062190c07386b9005904e6036803100061014029803300ea039c1c58385008e01a41528139065a00b209cc6431ebd00b609c86c7177224440168f64827305bc0ba8b77178200ac076807b04661e0c0608e3f19c901b609c80e700a601d4081804500da011c00b8019000600c43108b0b004e01ec3c086bd02f2063e0338b830a82092c5e6417987160e14594825f179a2024155833c827301140188069008a039c001825f058901b60238019178a00cc036806902722eaa081c0310206009c01481790bda2bf41998b0682f3040c015802d16ce000c029814182de05d40b3413d805600b40b7817515462d9c247813c825b019c77b41038006040c029816f02ea02ec34b80b88207000c018825f02f2) (ReplayFast.packedGroup 6 0xbba490c3c1124117ae1da85ea8aeb37f46fc8574953b0e3c543434d8b6a0d3254bc80903a529261fc8d68821f043c5244a7194e21fea543c3b507b92a163fd8df918b12a0e3868e068e5f1afc3974a8182561c0434d84a48ddb1a9c3a44637879e18da375c6eb0dda17ba53fc6ef05e5205600480e089ab0f3440a413b9a52135409d429d870e0a7253bc3b90fca37f4191819503ce03141524307853e0c1a53ac1f7054929c66fe89f6851337f46fc8377070e15d2142c28906de0a12531c62504d129465288e0694a7191419e4a519d560f62526c3970b22043c0c04575878215d213ac3b904e916de1dd8c6c827f04fc2db832719720662525c09908ed29263f082f2948709ac133804119351d5610a821318590e163aa8e13070928f6020803f062528d635385b90e0e37e43a44a339b3e36743968d9694570ed46364a298722090a180c6b106010fd60b785a70b8e384c1d383d105b63de471086f91d0a0fd43598304944b00240914a13874e21143a24a0f818618aa506c31700860c52423c185108d28062de83c1033127fe1d386fb0b3e1d124fbc3c1146527ce315803d0625148e6fc852292430f746ff8662923b107c230491b845a02b45b4491181322442489c3af1bd61c242dc8de6922303ec0c8490f8d360314154490d8a8e138c72549038292346a2f5c5eb0e9d0a763a9829c91ff071c0e282a691fb170c3ae48fb9ace33bc11f8c5c91f30e94181811d108d04b6155812d054d1d4610b8c188c570c4c31581e0869b1c443a8429d853a0d3247bc29b1e1d23d6271854711df167428248ed8292050c01148c7911e01ac1524893807e010418c488f85560a94445c64b0e1d21c62ce8e82860f0244183486b9f2e00e400980b890d30c2c03f452b8b4a0e9429548619f463e5c0c8434f87aa05341a746038e1a180a42ec3ed0a2d2166275858490ab0e441ef48538f6221267528160908f18ac077831286ef16f41e08dfd1bf20dda315c3130c560c5a13bc2db04ed211618a86290891210e1f2838c907f226c3da8082848f1354123482d829a1e7a3b9c3d7037107ae0f681eb0ee509ee1db8df90fca09ec3e048298b8a069240ec4b90ace146a3d4c3bf0d520a1a3d2c7a50f5237e44168d210e9d20562e2814d0349204e32687249023193c392480d82560582405c5c71c251e1631f8784901338541ee47f589c2026e2db809a8fb316443fa4321864233dc6408c2286431f64108821719bd06860d0814902860c823e8c5b90fa11fde2c883930feb041c0c0405d80ba018415247dd870e0bfc13347db8e121cc23c9c2111ac918c61db863085ef0e8c17b87928fb330141058c0e8fab041c70847c98bfe181435a47bf9f4600ec00a81228f7b004c0fe47bb843208346a347b986920c122f3c3c10b7a179c6e545df8bbe2b9a3dbcccf1852057465647ab886a30ea35bc3c10d6d1e7e16d834a8617017c185479384a20e323c7ced30cbe1e16320875c8eef3af4783826a844b1c24112426f8b4209ba308c69b0c211dbe32c86d68edb13b42c24757877e316239dc2fd07191ce602e87568e3b017c0ab47138fd200da36fc0651d791ade11382a50cce031434d86b71465103e02f840e8d8f0aac152864b0d7b018438746b79bf6372a313c3d30c4d1ab67938d268cdb0f44705466982660c9a181c5a10605198e2de8eb88cc300240fe463b875e0f7211ac5c707aa08d231cc2dd01e20c4a31bc71f0eb918d609581988c6715943a646318e1234ca13dc27b0e9518be3598ea28c4f1acc358842c864b38dc1c887d30649187e314831a8c231c043ae460f8cfa1cf412181cb062912061e986b3054e193c1824235890208d4182460b84461a8414346078e7a0c622f6c5b90fb517ae162889c8bcf37ec0cc437782060ddc0cc45d98ae615e62bf8498885f072421745759b9634dc519454d84560e32208c0b708210c963fe83de84f70dd413d83248a8305cc16e8e0a88f7036c23d434f8e3e0d3a295c1191cb113e668081a489ab1f543d544d1831a02dc72044af80d60802255c1130232008a254c5bb1d7112761d989010105125e3378266892b0e8c1c382fd04c91206102886100ce011a11ac23510c201ac0d2447f826e058223ec38706fa0e2c1b3447b81b2008a228c2df0dc9112618a831700860782217c2dd004510b61d18e0b1c420b7c306441d8b3a09cc28244118b4a0642206c32d06350be638e82f887fb0a9c19e82aa87eb0e940b782db07090f96237847104610e161e9871d0e2e0d9e710881107190d4e0208f14867b019c38743339c2a0f82195c2df07190ca64808eb88643384c77a431d9bfe0f62185c05d008d0c26231845900c610ba182c5c707aa1d72181c11d03210c06359860c85f31c5c30642f189ca1412165c22b0cf50b1640283dc85430ecc0cd4293875202dc135427d8d6219ea13bc3cd071909d609f85b7033109ce2bf849084df0e8c08e80b70321098617e826c84bb09a4136822705a1029616d80a484b31cdc754425787323cba12ac58909f1092e1df8ce68483130474441978b6e065a112c5bd0fe9074e1cb87d883771cec33641b58e76210a0c7c73b107d061e0df822482f30e6409d41038b7a040a07ec3bb01f9059e02d82a0806b00d41fa405980b22122018c3010061056e037842c82a70f046fe8df902a5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17fc2fb8b1f0cba31125bec4310bfe17dc32e47ab88861eaa5bdc4310032004403f4b79837e07043b84b3785722cda5bbc2b91c2d2dd63d3884d0ba92dce3738734923f1324266891e9677361428a8ccc85db17c41764b3796762cda5b8c2151ac12db610a8da096d706143df46138c26110c7bf48779d0e2c8a3e3c8770f8d2d9e2f8872296cb3b94285419587660e3c16b83d9032a1fea5b1c6a904b12c0e1e58b0296c304cc4298eb896bf0e8c705854d0d71034601580d0964718f47774af1839a33ba56ec5bf17f129c60308200944b005451248558b1216ac7b38e10901f04cc1dc82488ddb166c0c846e38b2a151470046db94e20f8230dc2c110a90b16162885686f71b54437885084f309e41bd83858b961d9a1bdc58d16460dec101892904f224c4160861b07c10dee2c682791262162449c86fb125a0e3c37b86f30db60f542e381710dc6227c45185870c3618ec1ee892f076224ac180875d06f61cfc1c2461b8dc6186a36dc58d04f224c449283b30dc62c8c36d820312520b0430d88548db7163413c8931124a0ecc371858912721bec496838f0c6b186c1ee42798b1a09e43b0893e84f316342c4893904f2172c36d84e30dda1c04384892f09b6151c31a8925029a3c7a31ac58d0b1224e42e5827909b61b6c2a389370d4e1bb438086e30aaa156468488990ef612cc20a86350a7d1bb62c686ed1c4e24da376c8970ef216342c489390db6138c2c382790b96136c2a385050dce1cc236dc58d0dc6155449d8707126e2d64376461b95e2200a13cc58d126e1b8c2c489391646162c2c38b5d12621d8449f8b5f086209e430d863f01ca1924323864b04e211642a3893b0e0e37646e28db71aaa195c32d840b1c36059a30dc58d0ec224fc35386e31ba216343b0893f0d4e1b8c2c489390a8e24ec5ac880684f324e421889370ec224fc35383a116ae227c4518add0d161a5c39e86b50c1a37746da86db0c36102c40788770de20b9c13c4b5f8b1a2d7449889330cca1b8c32c83f91b2d09e64968929124e09e40e6805696bb0f5c57d4b5b8c86109a5accea70ba92b763b684770bae15fc2388eb50a16080c69146e38b1a132449b437b870e2c8c33d837b0b0e162449c8b570702227c4518add0dc6183432782a705622d6233dc68b0cf52d663b08931165b2cb42ea4add9d460c142e1892512762b742ea4b578d221bdc3a24add909637e456e893f16ab0f0462c4add95ba0ecc3b0893095bb2b744254b53871e0f72411c0cd104518d644d87b5078216bc31a4b518b5617425a3c0671d312cee59d8443087a35ba13ec22f04f917b61df85ec91ff0e5c74f437f8716000c33e837f04d501d61e0807480a723fc029413d872a04f2585c393168d2c265848b0a969f3ae452e4b318b5e2cc42e84b05963a2c145a6cc37087e31125a5c39903052d262d785b114452d1e4048182947716bc2d885ab14752d162d785b112b12d0e1d98082968301ac7864b3f8026002405c4b3d869214e210bc2170412354a59dcd75086e35ea59ccb171ac52cde6118c1b086a307259ac39903012cce1d38744966332644254b2f8b5e345a596cead07c12cae16f8ef89643070c5904b298b4e1d12593c3b504b12c660338b18964b0e1c16d83fc86070e94181479b817607543cd8a3c8a03139c2804b238b1a162c49a47bb888636c213bc17104ed1e4e3dd8792963b2c746dc84371b8d2c860e38266963f2c7461b843518792c7621e84431b5903e61d284ab085e03e258dc67d00052c666f18c4d19d927562c5858913a92c5e61582191b412c5638289ac9627188c312831495f32be44dd4b118ef21cca4fcc58d0b1227e23eec3a30fb92c3e382892e961b0e9c742874480db16bc0364b0b99ea34fc1048c208f771eec585820f18212c2e3dd8c2c8edb168c24842dd85ba0b7c3b64b09961230541038c0a9613084c1068ce8960f1694248450185ba3cda06ec00b0012037227fc50109fd2c166df8dcd087a3102124c5b104920662581c2f90eb92c0616d8f4e95ff2bfc580820b042e3042580cc070422338257fcd051a8e08246164afd870e0df418d47939a761e4c60c44ed8bfa13b257dc5cb03711e7e03280670f3d2be64c682b312f12bd66fe8eb881f30644011857301f12bce6668c2102ba32aa578c7f90ba906561de816b03292bbe0bc8e1510a92bb61da8df318b1182630485f70dfd04ee050868702752bae0b88aeb034909e669a8f1b08ed043e377810e832b37f43f287c1032a09e41914ad38dce2b4a575c38d15cf0d0c5734a51875e294240ac00b10292ba6005800901bd2b9e07a86e305c904fe1dc813e8cef19dc39944118752104253bc13314ed2b9602e807c825f16841d480b1025d2b8e0358e5495c3082c621434d87760d3256fc5c51e7d0a261e5828895bb37f40414adb9f4600ec00a812695b30e3c1794ad787ae06da319c04304c9035e79580d684f737e439b863304f519a60868e108cc7198c38487b10fd219a256ac21f072a1dc2334c2d70cd12b4e07d82f2907f0f0441f8c5895a302c40c84a81818a2a02175c7d30ee20bac1214acf8666074a558c63b1d5600da557c3ab0719043e1cb810f14991a9635286550dad2ab60498472954b1a3434982f881c3006c00a80e09547167428547e18fc2074a54fc3ab0d2e290c10142ef81f6) (ReplayFast.packedGroup 6 0x150402e857703be202433785f70c4e11ec032842d17ee18fc3c982fd092214fc230813f160a2862248c39b002232142f18741032206c217ec5e509b210440d841df8912019c2474011844e0e6c1e28011092a0dfc1c64011878a089c0088df707360bf41c68171030a077c248457780d201bc1524491844e00446fb839b078a0bf41c685770ea2160c2484751878a089c0088df707360bf41c68175030a1e6a008c67d000631541e28185044e00442f886951e7a0a94480870e8c0b1d54302875119dd1d563aa8d050432301a008c3c50cfa000c70582d518aa089c1cd832b1c4200fc2a0805304c619bc0c2842d0c4e228c46786470c7e2c7c10a847b002224242f181b092130f1429f8941027f1adc52e813f14d924060098009017523f6480819891e71654722854b0afe141a149c697052519ee117867a91e3137c285488185662202476c5ab0591239627581450a79237638d87150941235e75685d090a70ed462c8df100311c7638e800d1d91208e1d685a702363962404c227054a387c2fb82648feb0e4c5c5801883e7214c0cc41ef904631f2045c39310121f62026c1350fe900ae0158209009a07bc0f94011811600fc00848d380d210a2467c66f0c921282164c5890ba1004600882c89197004458148c580222c32217c011085d03e600880f88957004425548c380222a9245cc01111d90c06008830088f7004423d46278022189a216c01108590d9e008836688fb004423e42f980220be2029c01100a500b6008802c8827004420948b780223a72459c0111d0922b60088e4c9153004477a48a380223ba2306c0111d691286008860c80470044011449f893e325c2508dc8893f127c2538c8e901703c47ad46bd8c8a1af2068c04d01a11ebe27185450a0905fe083817e8eb300441e5822705b631542a0817506fe28f4011879f14e90f261e488fc8d7f0e1c1be83128c2f073412245f7802218a42094407801a3c9206fc5ed1bf631f200fc3930c7500465de80111186101c2e58011114605bc2d380df11ca2e3400f88d70b8a06da00fc3b50e0e2a1403688b90b12007c46940df9016384c4548bb30b86175406f88d6880f172c0088e5081bf1ebc5a1401f823a2e3a00cc393150d0046008876111c900465c088dd0032232c2c586bf0022185c2d785d3109637e43f1824b116e122406288cf0d4e2fd200cc019034e2e0446e82790d7e05c43b085a311ca384c2d785c50ba6233c46b8a35109500660088b8111ba185c00c8407003e2ecc46780df091222dc5e286ab192613642fb85a5016e1a5c24c46bf97022ecc46e402187860082304c3571d1517fe2d7824a8bef2e040d845c9877e2d8a247c3c5058e199a05ecb8508d9004600888a3170223742c680bd109a1e9c47f88b911660e640c087d901f62e3c46940bd9702237405e84bf0ba910261b18c6c80430d5c6764011970217241cf85a700221d142048609080e1264010835705b6211a010c761017a2e0420481a70d7d004605e85a708120e7c0108011091e0644093873d07f60fac1fc86170bfe17dc00c801103c2211459282db1cae22b22e4c4d9017910262048bc90179102605e8b8109b6069c0b785a11c262e0420384090ec217242a38e970a0a061439e8e328d7f237425f85d5109637e435f85890eb223cc40789188eb311b448a815911e11afe491846d122d18161fd840587f2359210acf13177e08541038d46817b101446280bd170223742ff85f7175e19745d540bd817a181400c8f948c0b101c249875908ed08fe1cc87d8817b17dc008891f017a078402b40bd9796247c30b87610c0a1afc6eb80bd12161a9c48440bd8022007c11f80bd18d51afe302891f0c2e1afc36583fb1afd1afe35f86058c0a17dc34c891f07f236625e5c5f70bfe197a48fcb81123e23725e4cb8109b12f1e21c844518652f1645b80cd11512f0e1098207042a305a5e0cce119de08346034bbf9a76082c6b24bbd91ba2e062f18b80863b0c745a14bbb877609623e4c3b30c351d6630285f70b461a6230bc7c917761d62202c5ff0bee101400c80110c2d1d663ac85e30f922e863b081b886f70dec2ea4b1d87822cc230bc65f0c2d1d6658e87590b461f244058b81036104ee1cc813a963b2e0426c8b1c8eb318142ff86b5163a2e0426c875917412eee3ac8b8c963b17fc2fb8405163a197c22c42578d0e095a5dcc2c7163d2ede2d184928b9f16342e74bb38992233a5d8c5cb15ad2ebe26788c4975710145d58db3086a10f621e8c34975710146d587ab1b812ea609a8248974f02641204ba58982174a405c17110152dc65b88d9697471a6c25c4b61821a2d822e7c5cf1c7623fa5d0c16f0b4a384a5cfc84b0ba922b62ff85f70032004403e865f15fe22b25cec1651d4a1ffc1ee4b9b968604d442944878986121a5ccc65b1b4d2e5e0908cb2972b31d439a4a85876a2a125c9c3ad03212e261cd8b8897230e9c18b4b8f88121bec2cf850a950b0e3c5428a86827f1c3409f4b8d82de169c7094b8b9c2a06025c4c2db06ae0c5a1a5c2db06ae0f0c1a54b7596ea05e25c3c3bf16612e1675385cc970317fc5c085f70cbd2e0e1638e309703101458e85e508b12c7658e88c496ff16fc29c4b7d842a081c6ab4b3b967635e25bdc5bf0a752c7e1e28eda963b2dec2028b1f16fa2c7258fc4050862)) (q (ReplayFast.packedGroup 6 0x13243e4cb591a11161e1b987470f921d9a1ffc4e30b421bec08e850a86e71f2446d83730b1223441b9858b11920ffc27188a106e6161c41283ad02de208c42388e30b861614238846f0a4628d4420c5c309c60f540e28305034a2b7c413c5430a8e0a2a1b9c373104b1d844714373918220941b943ff87fe2352412c5ad11991dce275814502263c7225ec8270979145e3e481b887ff2174412877311ce0ffc3b088ea87ff0ffc42088e90a2d1dce41287c90ee5209642e89cd1246292c460812b119616ac1ff840111c6011c06288cd0152132441243738ba2215c402840308020dcc637837106d20f721b9c37306d60f72525c9cd124628d63e481b694331b9c1014923826a248a4e6c9cd10b923a671c884f11d127361ff84030b56146471c884f139923a605488e8939b02a446648bb871e22ea491c1a7114d209641284b490bb1f2446d44fb821a13ea420c84106e22172420c73708060ffc20085b50e0e2102470c46f003923760a7835089f71bbc27d45e98b7e17a2462c6fb04050c5e2c98316917704345ce47f1898612ca3e4c7c9114e22ec46287f082fb3a5c47a80fb0e7a292c0be48cb876a2172462c75f11c600643fd8df914562332461c3650c051df6402877d1a4a0f6242ec40307fe16d4383885d18b122ee0d488a08fe323040d587f09163130c3e847f1914e1f263af88e30eca23044668d09113a20143e487650fe2064c46488b105fa06ba3f8c76508ea16f41ff8401119a230445d8a2b0d4e1fc245fc3b311f922ee46684c3119122e62e28bf889fb0e6c77644fb89f6155c27e4633830a18cc093420f96fa083a45bc645003922ce1f381a483eb0c1418081f4881b0c0c1d282db023a27fc37d840c81df0b6c077831a915b0b0c1f0433b86720cec72948ab85b62e4228bc5570aaa1c1c28b48a58d160072306c5990e8918061fc8010841330ac1048d02885b089c15743818702388a007c00f0859148e00788dc844b003c11244ab801e232a250c00f118903e600780f88923003c255447b801e230a1f9c00f11710c06007830087cf003c23d42f9801e0be20e2c00f116d070e00788b2808b003c4564023801e183200ec00f0941005e011800f9156070c00e81c50a46003c00b807d07e60c8200ec3e7008a00721f3c00f002e22ac291807d0921011629183e700890076455801d057a22fa2fcceb91bfe37aa2f4c4e30a8a14f2291c3fb001e005c03e88bf11560ac430085f9038a070c16982d10cbe0eac2f48e2107c20f441e583d30ff6229445d852311c112661e88aae892307140e18bc10922126248fcfa7167924662d187448cef1c1c33b8c5880a3070c011822d1152321c100400780a2021c003491785c2356a48ac3ad16510166006800902ad00d602c8f4d0069243e5b88056921704ac2f34909995e0574615429d879e0a72192c2b306491246158849091cb0e3c24e417f8b2205fa336c1710cd91eae21f87aa916b00ec69348af8b8a2392304c3c30c111ebe2ca87ae901700fc40548478b462d5a23ec38308f90b2e34782ca85d70e5417541eb837a07aa0d0c38b034113460b784d087130e94423432587620c9216ec38905b9227e1c78a508cc70ee433146e5832603a2216c5c31d4619ec46e432785c61b9217ec3ad04061a5c05b84110a520972162c2890ff5072619383650c75071e16285d0803b22bc0e381c9056200741ce8b210cfa000c1f58aae803b007445f82bb1169007645782fd02ee10b400e42fd913e0bf41e583d307a222ec47081cf114924061e9838c84f71c2413d48cf9042121a248c1c50386084e5e0820704263042022c491008915de15d86bb1bb510b61e282c7092102ee1d38276803b003c00e82b1119e15dc21680ba91af1aec51548cf838e070c15888cf0aee0eac13248cf838e070c1d08265008920b606686ab0986324a3cdc3cd10591d660a68ade8eab0c1414c80468ea316c475c466f875e022a313c70d0e61181e4fb890f1b9517de2d7874e8bbf16e42f545818b4e2e4a2bec3dd18ea1cca2bbc8bf058222ba022c3eb00890fce30085f90cbd01161f981c7039201141c6420f99d2083c69642379a0e359c11b8c648a832f0424ccc19041234ea022c00f002e00740b780b9008912460e381c9073a2c8458d838c885b1a5c1d58b2088270b0c6fa417b82f6345218bc397152d0c4e29c853b0e0204ac66242fd82de0eb4710426391ae0f82112c3cb044e0aac0b783a9071a0b841718809015602c4011413f89862fd2029c4cf09922722016c49909b1004609f837f078a1504113839b071228f40298011062e0c4c7a8802d00ba15dc0e187591e122ed42ef822512d61c344af42258afa160429c85e315ed077e1558413054904fe09f801103be098c30341df878a0e6c09f8c551c16089c6fb87dd0e8a010410185a71dfa2404447413f878a0e6c1138265027e075462a888f1c42321411281df0a8211ec248422583aa18a41e289cd091e19bc31f842c83bf0e6c1138265027e126c1e2839b1c42089c13281d50a82315409f888f08f600440ef8fa70ec20bf42308b3905fa03145828a6514ae089450c41df878a0e6c710822704ca07542a08c55027e223c23d8e0b190a18a416a832b091e1e4c467862717ee0544484413f8736089c13281d5078a382c642862905aa31541958e210022) (ReplayFast.packedGroup 6 0x15e4195849513aa136435c82b10f0a11740398a4b02bd00b6093800b05fa11ca013ca51029605344bf8145070a0f541d4816f0b96143c01380cf005a1c5438d8097023222a439d885d04d9025e1d4816f047a049c4d9854d0b0e148a016c14d12fe05141ea85c3075205bc1828f990a7215cc27489df012e046401d8a291366116c180842b0059033e0a285c302de14d429b841f060a169c2c28ea10d720bf4195899308e5009e0c981770b9608cc02984db0f2a31a44ef8c41004e324402480871b62028c3c58ecf0f22033c13882351aa209fc6e883371b7e10dc5914a5192fe1602514c5f11451292e75287ff109e28d61f085d10b5a26f2514c5f50be60b94760428b8a7e0c14145804693db0f542e1819d0126275c41384730c6e08f42a642998d1a093448a40f3833a05bc1ea8227155e170c1d480f305321d5431b823c86571dcc2e1832b01620f7e4bf88b286570ea40b783d5044e0cac33685a70b02270413083df0609203607d880d008d275e33a8aac93831c5438d885d094209842a645798ee60f542d385c3075202dc2088697040614ac45c89d70df2011c11589c10a4615e24f5c3d50b8618dc38f84d5029a094e12983548af315e42a149e585ca17f43874261870e09821aac2db06a91a3e34a868f0039277e0ce81b693831044089852b075205bc4e049d78d2e080c736826c938301a44e088a90655176634a85d8939b114c23b49c18a56104405b85a5075205bc0348491115211c439d826d0d2a1a3c00e841f09b6124a21ecdb30f5610f46d5409782960714454809692ff02ac4bf49b38076117a459c3d11165268e1d4816f028a052c0cf8ae711520e32279c91101c213ca4c9c00b024d22e60a5819d038a22a45b44425840610442d285c502de138c09785030b0a11c423781c5008a008c21288b892ff02c40e2496b807616024aac127002e02ac2c044f389e6049a49dc01b09d60fa2471c0ab11c50f261708aae864707a419141ff996e07fc1e449238f0a3e12488c0150012049a079c16f044e18cc0798aae892b05bc248849504522aba3e8c6a70fa10cce19987f691fb1bbc39a48f9816e1a5c2f28476894b12940fc836691d7164c56748e983ee1292473c0f50549238e058801691b7011c48d83f284ab1bbc086825491ab1aac78b485d8d261a3400e483d8dde043456c47cd8d5604fa3d9ce2b05c91c4e38988968eeb134c2a5841c86e7010c0f1400786e6001a375c3730dd507ae1b981ea8edf0dcc3ba476986e61da23b5c373107917761b985dc8bdf0dcc2f746e586e61daa34ec3d10349145e17083e6899f196c36c44138cb634746d4418780422d0430441318b761aac0668c7d0f6604fa069c0d30ebe04c20c1c4cf0edd034e4f680d30b72277a098c0d313d616b44ef40d3826227ac069875f13d9034e0698955026227ac42e80d312aa04c44f581ab13820e4c2f586a713bd05061da82bb1be6092a098c1870262060c4bf89c105fa275c0a08857100a22b44b543df8d260c020abc4c905762cb207ac0f502ad060e0c389c10306200c3fc80a913bd086e1da83910bda0acc6f941878262034c0d389548263034c4aa8171127609e4098876113820e4c4ef83e30992215c402801f1366060c4bf81871326315409c89a2830f0aec1d88eb083070b041f0413184f224ec4f689df07c61a9c09884c9109a214412c89c10f4e21bc1b183bf0306264c04c896b0cb61b4436b867d057e2e0c4bf415780d6055a09ec4c10d5e2c9a098c4c90d4e2c9a069c0d302621b943b080d282631d7c4f540d393da034c4c980df13bd034e4f680d30262061c34e813c830f104c09ec187138104c64bf82bf12d5034e4f685bd078204c44d1851702de23544e0838f07be1fec3fe88011bfa37e43e987df0f9a28044fb874d0e9e04ac06287010d36169c1d68709136612944b581e7027a034c4bf413d839a086c3968da9122204f246ac517026227b446a869d8eca1a744f548d587f6268c4bf896b0cb60fe43cbcaf106ba359234ec3c50b7a089c16382930aea275c42581408a2f04c44d189ed12760e5c46a44138f2e1d944f5413193da16f41e0841302de0e9409889eb0b36073c4d983cb05b631547bc838d12fe087411681ad13820f841c887fb0ffa1b6c2f588fd1bf21f4c062869b02561d3438084a503f207dc25081c3092219f418d81cb145104c620989ed0326172c0db869d0262073c28b89b30b120b6c47c89e4882727b449d841312fe0e6446ac79713d61d944e08df513bd145e1e08705049201b428b89b28f2f064c7a2441392d61a744e083930826277a34ec2c7002204c61ab813081a7034c0c3c2c312d504c60e789b281a715dc4c982270b7a1cdc1d9816b04661b6c2fc83e113661fec62a83cb1bfa37e44d1838d14021d3c515838f05aa04c434e87c10112034c3cb818690bb06a449d438387060dda28bc70102560082201c659098e37b2200c46f08e2148c420437386e610040bb851688031d84471885d0b5e0dcc2c6840308021cdc0b48c6e91a308b41f942ed85da3d7a38bc3cf0e2e1d72228c4e908a1233616b810e904f0c1427185c7008e209c29e48cb8132232607d8580918317140e281a4914f08ac11483e891431904412c5870cbd02b605680b3002d161e311862112290dce1b9885d1142161c0d388a7119a))) (q (q (ReplayFast.packedGroup 6 0x138c06e87c50036167c028854700ce018401d807c80cf151c3e281ff09b21a5c101890d13fe019c405852883ff1f1422d405187f6172c02886650102014c26d85d5109637e4420843d0bfe262a06ec01309c6009c1fc83fb0b9622a42cf805101ba020439c85470076349c2bc88af09b203cc6ca40dd804e0fe41fd839d0f2619942a380dd108e1a5c486865f13fe14a4405878a81bb172c443405180a23b5c457827910d101464ae896512de162c25640138b96009c1f583fb11462194009801b1172014406e87390f29037626a87bd0cc1006e1ce85c303fe18dc38f864b095e080411586b90042002400d401390ca228c01383eb07f20fec2e580dd0e72004c45c85c500a2069402f86df09361a5c10a80f308ae3652009c0dd0e72219445185cb15ee009c1f583f907f60e742e1824d00260024210805f0a5e09cc63b8457042a0c2c20880b715b61cec12884768617037401383fb07f20fac43285c3049a228c210805f0b961ce400980090a5e09cc22b8c7701e63432139c5c30b9609cc26c80b7061509ce2e1802707f2365434a80f2849b126c7cb85d90429037643288a30b962bdc01383eb07f20fec3c988a911721714028802d01e61a5c10185a3049a3e6c31180dd0cbe107c1398542849b172c43288a9004e0fec1fc88a31172014401680f30d2e093423b48b98b9606c445780f313aa04c2457c411016e14a2454c761004d219601389690b121d8443248a38b96009c1fc83fb0cca02042a98b3912c619646d0488789b203cc016486992ba17244b7486592ba25bc42cc6a9170d21064cb8b3713a104c642085c9026108ae11586b8908325144c78159132d04c64f189590262276a32ec5870cb90c9e193853e8f6f16b45fa44979a7a2c8c6bb422b8456125a3c8c3c31d19145e05a83c5044e0e7457b824d0362145c1c643438a5a3652096c0270b96089c1ce83c51d1a1f740d88225155e0b8426c82c707f22e0c0968791030a3bdc1a1805d0f6d08961638bb903ee08923eec3f9034e13540a6820b0e832174283c1f90a0d082e1638227073a082a1f4c7410d1a0fa23c8c3f904d206c447181f711b909a626a814d03fb0a8c1a840a78cfa029a0ecc1f71771019e29f8f9b08bd014626c82030d2e0fac1fc83fb001a076426a814d102a1ce40fe8b4700ce2c643028051153d07f61a88f9b0f2507661f5800d09b22bdc1fc83fb03b2037439c8de30f26114c63f8f9b0a7d07660d383f907f615e4126814b11721b7c13481fd03b21e4c0ea8e7b0cbd17663c28790861714fc29d85d906151ece535870514b51e563e28b4708b91e4632f862114c51e2e20f86410a7d1a5629f853b061615fc34a8b068a531a5c101852904d11dde2e186368dbf340463c8d2681bb067406e839d10ca1b7c03284fd0eee3c1c624466189aa198446045078e420d42193c4e90e4901fe271803b064e01fa01dc03b0a0d0c9e02f806317f1083e274820e840b081429d424d816a0932133c8e3030a051e0a38916849b02bc05b852e841f1c64193420b9706093413340e1841e33d469f820b1b01006e2f981e2801b006c00680e1118108261048d448eab0b1c113839d18922e0a38ac19d036115e60d883eb105115ce0b98e6e8a5f06c41f588c08a4f0f141ce84891772149c7158e291ef2228a293c3c5044e223c24480150f6509ae135862904c90bce16b810505e512b626685c8893313244de4495941a030a236c57304e510964ed84c113c50c2e3a9830a866f2b342368abc8657168c250430b8596148a14cc5ad08ce130425a428f8602003a145ccab09ea35ca130c227093109360208efc83a302d423b418d93d217244c8418982e62162013c02715f5057e0e88939020a2682079c4c9099a274a067c5b10b5a2542055c98918fa26f204bc227120100b66148d43041a3582013c5cb036e0e14013802d07fe1c7c1d485c302de138c2d08585025e172c4d1835b008e10944f684d91d2e014c43487b6805b0e141ea802702de170c27185a10b0a04bc1d48841104e0c1400d8229015611c40a6838d06060d6c1478a29005a151c282402d8b9613640298ec51465009e2e581b7070a170c1d4816f0b960f5417e89d509b200b42a98097015602c40c680270e2a1c6c292852f10ba161448a84730dce09342a6842f0fba0c2c158845d0ca6033a013c5cb070a009c17e802d012e0634058855309b227541ea85c3075205bc182808f095a216447188b306161174329863f08561ae448a82990a9a1b9c3ee82b1019f1cd444388890ff2201451a40978b960e14013804705fa00b42a989d507aa0ea40b785a70b02025c06789c10609033e1c2832b0b02169c2e584d907aa170c1d4816f13ae161425684eb019e0c2c22e863f085609845af40cf8b02046407d85cb09b20ea40b788a9092a0e341588261085611740398a4b02c900b61c285cb004e00b438d87150b8605bc26c80cf015602c40c6875310ba245407980170ee60a6449d40f3808e0c2c034845b00a63ccc78540cf870a009c016804707aa0ea40b785810312270404bc0f309e500b602385c307520a2c29f853d115e107c21084e911c621742c08915005a39b43aa8f04805b09ac13480431151009e2e581b702560e142e1816f0b960f540a2897f0296294407d80270aa614cc2938531060a169c2968ea1005a) (ReplayFast.packedGroup 6 0xdbe1da836f150e18d43fd8df9165e1c044e989d5098a03744e3432987660ca2268c33f027626ea241c6591b2d0dae2e5833f036d0da657d833f82760cfc1b481a70276009c1b485af126a09e409c8b150a5e26721b4c13b067e04ec4a783c1027603cc2ea884b1bf20a2663689d2850703ec37d8b8884d3074c4ce41318d0e0b04098413b81e609a409d82c1165904ee29b8027051204ec009826907ae0da406c80db0076162c4bd89750b5a0a0c1d78b2d109a213c0e388210ef214cc1f58ba703c900ee0ce83ad02e21ddc01d829f16020d821b4c4d5008e04ac009858b12f625d42d6846705060ebc596884b109a213c0e388211d4a1de41b583690a6605841f587f307fe120c278897c84d304ec144802704d214dc3b084d1135215e402380d901b626f434385d5109a1f7c4108241013216040f280451336145c4df4579825626f434385d5109a213c4108ea50482232c0b044d18ec2134229bc5cb174204ea134c3d109aa1c7c3bb814d054609a41aa8f8e827704ec29ac3d7070914ce1c8838f12e504ee079813b051213ce0d3838482770a242c5802709e6004c2c5813b0b5e174c42688510f4e21bc0bc868706fe249a279c01312ee260c2d785d3109621346fc87a709e614bc4ba85b712f514be0b884d5029a149e139829b0695145e1ca82d7021a29fa27ec08f13e913ce49481d312e51346009897686df16bc1da81c682630e44577836f02610a2614484cf8b9612be3b081b687fb0ed430d428987fa0a24428886f0026250c34384cd06fe25021f4c65b0cfa0fa2144c5cb036e03cc425885110de004c14489830d0e12b61bf896e851337f42d88eb91bf2009c14484979a1226ba144c3f907f60a22247c3cb1dd912267d189f287fb13342ea42ef85de16021f5c67d0d960fa65b98914872f16dc50a437f857e133a1a1c35700210c4e15c84ce848f16bc5c28748826305e40508246804f04c44c6802702620d0c2c689350ec2069c4ed8313129d0d0e013813101e6172419fc76113b50c4e06f89d286171aa459843078d5e2cc2179c1a712b10bb62d685af146d0a4e17684728503192c2574117822e047c00b4205840a14e2098c0f30261095e49b817912f504ee49f8b75130504c6149858b0262009c1498013034e04ec00985d5109621343f187a704ae0bcc353858b17760c1c140898e860f031426a898684af162c2e4413b84ae24fc09d898285e7280c0bc8a6e84af2a9c502825714e50bb633c838c855b203c55f42938ec2009a141c58b1749035e1fc80d6850313043db427b872e0bca139c3c309f909361c88eb284570cfc571421b8026034a008c2c7002107f61dd8312827b0edc13d40d787f61812053c3b1076a265a02ac01312f1009e07480d713a6009c00980a70b5a2be44c68979076207f41c884251d5e015413c40d7899a009a068c283094e0a02053c075004f03a406880a7004e035c4c6813d13a607f610d8978827b04f454440d781ae263c05380d101ae265c2c585ad174a215c40283b50c36009c4b840d78b16009c06880a701ae07f42d785d310ae201405e897a83fb2a3409ec2b31659035e2c585ad027a2e9442b8805017a260a068c05515f5029e4dd858b15f6009c02a85cb01ca136405380d11535029e4c482cf0d562a846bf4055875a17140b8801300aa18dc05384d5102a0c1c3958b0109e61602068c5c9158902f61c88880811f16bc05e405581e6015400980c5011e26ec4de8977131226a42c585ad076e174c42587d715422352047caa11659021e4c786a913c501d64dd84c11379015600985cb059e136457d80e90ece08d40238aa101e601d402a80cf1a4d0156287816f008e169c0478431092e207c3c48d3d0326307c068805700aa021c22d40558b02015415682ed122901d60098aa1059e172c03a8d7d07fe154a047c5c5083e14d429b8585060a19d435c40878a6614b4047830480ab322c6bf8c5f1aee34f424b8055010e12c413f80d7103107962488580825b0794021804180821602067c03912d501d61ad8aa11ac1019e3c2865c80a31c24497403b8b8618dc38f81fc8027009c00982c70c0200ec2e580cf0b3e009c009806700ea0f141638227073a0fe457b81b11d1a0a4c26c80f3025a21740fc8507091e01441a140cf80ce170c31b80270b96004c01d807509c6033a06ec5471e7d033e0d8812f09a21d5203ac3c5044e0e740b881a71d1a1f7434b8074814f053438f882680cf009c00980670b961d841e282c7044e0e7457b838d014e3a4417285fd1c560ff2053c2c70a4d019e0138013058e089c54f80270b8a00ec0d3817109c6004c1e282c7073a22a42cf858500a2122406c83e90415014671589d7011e2022001c003014e0dfa01dc02700260b1c300802700260b1c1138a9f01ba172c0d880f3004e004c06e876100760f14113839d02de08947468ae91d2225541fc812d00ca1d0201dc0cf058e089c01d8067052603cc4ea805081bb009c00983c5058e089c1ce81710ec2069c01d8e8d153e1f7201dc27901ba16bc2e8884b109a37e43d3803b0b6e26644d88a4d125d01d628b8b8280a301d40284201932e256406689e283ff256440789b681bb27a44d3893f119a26da033c95913d2269c5b089b680a31c144a4403b93ba26bc49b88cd133d006e38289968027009c2e583fb0026)) (q (ReplayFast.packedGroup 6 0x23ba27bc691094113c60cc8dfd0ff6186a270c8470b461ac435983010046139428542f98ea619ec17c44d18d161a4417c44cd8d220caa1eec7fb0ac62bd2096c3ad0b4e34bc09641df870e0b7c0ef42c5858a0f72262c3930c6237c403c419b8e7a211204fc16b0b7a0e4c1da8737003217ac3fe86a716f216f41c98593076a006458588bf0fea1fec04f80eb1bfa001c0cd4383870e0e0a140c3cf1d1633b4140875c84471a8c34f86ea837711a4350867f044606ea0dfc1bf03821f0209ec13d0ff5121e23386a7116109d62ca8508836706cc13a44818902109a1f7c22707420f243c881f903ee238c42e8b8282f3164c34380a102f20fbc24344c185f21d7224ac3ab0d26188c3a2448386c2123c1af448191a612021e4c22707960f22240c6491e820aa2212c65b1729106e231864308b505061c9814087eb107c22f42eb8996120a134c6550cb2106a0a0c5b5028101d62608075025e009c06989ad137603cc161896481e71c3409b85ab1bd6098c3fd85570efd026e04d8557101d01d61b782690b8e01d40b783cf025e009c17580f3074a103416d827701a6109442b8805137612041fa866d1ef208b448a86990c520c6c08c81130275120624a83e0884b27545a840f381e604bc1b7807504d2131421283e109020b044bc4425884a03ce40187f901e61752212c3e1084a0aec54944c585d604bc4dd442596a60ec44c642eb84d2069c03a4269898203a20e3c38f0afa1cc436482ea80eb0dbc09780271e8a09a449a858d01a616ac060884d10ae1e9c4028075072637bc3fb80fb04c6071c1d888ad0582290416d866d084901d642687a70b1a1d841d3827705b601d453e8399047e060456180fb13fe1bec339861f0d3101d63b082db0b8e0f3c3368a9914be01d41b84269825e009c49a858d098a2d4442687a704d1131655981390b5a2b2a260c76106df0dbc09789da895b16bc1dd8711031a155c03644798d4e274a1b7c38506d20dbc0d38279025e2d444258df90e0e389c4e943d98b3e0ee637d8a1286df0da4097883f129d0d361fd8e5e81370ee4386809a831b03f409b818c853308b400b4241871e0f620d9c7b511360d3209dc3f3116504be09d812f036611e4079802701a60dbc2ea884f0ef23a94426882110961f8c2d585cb09b2171c1eb858b165a2a841f582c112f6090423380990b0203ec08a81610a9e0a645e98bd718dd0dbe2ea8857100a212c3f284ad06de22b44af44ad8baa215c4028481165a125615d88ad12b912061ea83ad02de089c62a8e8d07c20ac4240885d1486245223ccbb1025d10961d582db03aa0c6c37d8a4e867f0e8c13b40b18016002405881e486470fe4008412f825e162c013849501a616ac2e8885110de25dc266868706fe258214cc12b0a26011c062829884a704dc09a8948822b03ec08d811502c204ac459412f8b16009c09784950366034c4d485ab0ba2212c42788311d4a1de409b86270e1a11fc3738e0f0a3603ec4df84df067d075e1db83228367125457d412f8b9604bc16d81d706863154336816f0365075e09d83cf0b16009c24a80d30b5617444c480551296171c4b084cd06e107561d1827704520f3c16d81710a9a075c0ea82f907e60c141298046825f04ec2c584c108f205bc1d4809705c21d841b485ab0ba2213442782fb1d4a266c07485c7084a26fc09788b3025612b2260c13b0b16009c23c849501a616ac2e8884b109e1f8c752898900aa252c2d589bd0d5604fc06280470256050c256c14902c2238c46444958ec204ea23cc13b0b16009c06985ab0ba221343d387611262074c4cd44258dde19a21b8c84f0ef22144437865b16ee1844399436f875e230c31d436b845a123a19fc5a10a150c4e1c789a685df22b44b7425791a209da09dc13b070908462b9812682ff1a9c4de413b827605fa0ffc13502c505fe0bf8983004e034c2d5858b084a1734343885110de12b20bfc58b004e05fc0698211034e07fa108c5ab0ba2212c6fe81a712b201540cb8997018a08920bfc58b004e24fc06980c1109a1e9c0bc8983127e009c06980c1109e1de4752884b0fca05fc4db81370e1a00dc0b18733042225ba0bfc02701a624fc060884d0f4e074c4d38425073a213c3bc885110de0d5c1a182db132e21a432d83130e661cd433e87010dce27fc0108495115504ee0bf81a7004e162c069813b0b5e17444258df90fc62134266833f12a106363888d1082ff06342d7858b0ba221343d3817f0982095a0bfc369031a3d142c585af0ba2212c6fc80fd109a1f8c1b587a7074216bc2e7817912e625d41ab82db04ee05fc4be86fb13fe0c543398e6282ff0bec3d3858b09c2041c0bf8e9b08f213da0c6c4cd06d216bc2c585cd109637e407e87e3109a0634177833f135d0bbe2d7858b0b9a212c3f18df9109a0d0c17785cf06d70cfc49b42ef867e267a0c6c5af0b9a212c6fc80fd109a1e9c1b7836b0b9e17244c2835705de1f640c0818d01f61bec455436f8b92261a1b5c5c912550da601380d285df0d8c62c4243872a0afc0e68369048602641ba82ee86d30afc30b433f8e6e119c3538e2718da12cc28883710f9d04ee1e08ba880ab0ef45d4403b8d4e179a013c4d10276009c07985d510ae20144d680550c75009e1b585c509a20da419f813b004e13540a6803b13b60dbc02ac39100a9) (ReplayFast.packedGroup 6 0x4c013821b011e086406d852f0ec2069c26882590baa21343d383f907f6020c060845714a600b2060c083121e126c0608fa708b909662d085af04f21744264818884330b9c00983d11052052c297839b034e172c1fc83fb04320964173801300a60204332888f070e066c1ec8a0f147a31a46be8b391b9e08ec4ad42599052168c0b8852d0aa611c4114811f118108661fd83f905ce004c1e88829029614bc3b0839b043209a412c421987a220a40a58531111e09a41c3848908b9023e2e584db011e009c1fd82e700260f44414814b0a5e1d8410c826986623d5c15442198436009c1cd82e7002614bc04783fb07f208641e88829029609662d1888f070e08bc509848907ea070a10cc2e700260f440478829004e12fc29785a30ec2069c10d81710b963a3c296846f0916136c4ff8b330942114c22a86e707f20fec2ea8189043209a43c9864b0baa21343d382ed03e61a9c13c825917760d8c49787d913610bb652484b11abd09a62ea884d0f4e086c04142198baa21343d380831912175442787790e6a08645ff408f8b96136c26880270ec2086c047839b034e0b9c009852f07f20fec2e282e70026036c2e584db01b20cbc13484bf0baa21343d3808316721224225849b05be14fc408821484d31e2c73a81ef864e14ea047c39b034e1d8417380130a5e172c26d84d1097e17540c4884d0f4e115422985a307a205c41fc83fb01820a8c14d808f071a2ccc17f80d70105062642687a7109637e419b82ed0b1209a411f830681831e4c041c9f903de020a047c3fb07f2218c25f85d5109a1e9c2e584db08aa114c22384310b461d842e281710e7a122c0c4858507ce14940608279011e175442687a703de00d40f983198d4e2e620f9c2bf130507be04d81070f65023e497808f127d030607d804301ae27e404dc08303020e6451f8705148d020e27e89fc80ab0a947158e290c9211f2013c2e70026172c069802703720f443b9852b07ce246c46040138026030400d808d07360c6402a835703e6337437d81ee80ab0c6403a834d0ec2015446280e880ab0ef404187b5113601542c685ff0136282a1a6c0550b121d8404d883f15810c6618c80750b960ddc1a6831900ea0d5c16d859d07710d363b083190a1e055403a88c501d20d3425688590b1a27c21a6ca2f144e0ad41a640e98a5604741cd86fb108e03a21a6c13706990dde13781b086331d844a988ed109637e43ab895883e703ec1de85ab026a07ca097c475025d004e00980d284d31c14504401384d2004a176cacd142208fc54642698182006c04685cb03620ffc0f7c7610b6209a42ac858913ba1aac26481ee84d30ef47b680cd0402021c58e40138182006c0468f450ec20ffc4a98589002609a442c8a2684d30ffc3b082ed0ba2212c6fc826910b228da134c5ed1472080415a8268840b1ca4102430398fa132473242838992254200dc985011a030400d8074813704d404d401b8b9606c400d8411016e0fec294401b8a560e6c00d86fb108e0474074c3f903c20c6200dc9450b62006c1648990803725143b0816f109637f43a8801b0b122aa454a8357070609ca00dc84b128a1d844cb83c101d20d5c00d40e99eda006c1e182db06ee0802060c0e9011b0c0c4c2808d06061d841b787610506069c10d8997125609e406085c9109a0d8c3d387d9118a2642141c56312e2034c0d3892b04f203041cc801b109a1e9c11f8181050626422b1c39b034e004c2e283c702e2265c4b8892b04f216bc1cc801b0ba20b6c42688430f4e21c42b1401b8036261a2b1c7d913210236181808d131114d615a88d488d71f2c2f7437b842a31c43c9426989921aac2d682c9109621443eb87e310de1f3425d837b050a2ddc36b84b900b6195c32c826908d621dc40b83b710ce235434441d786ea075a279c4c90d560ad41bd44018afe2a8a192c1370e1a146a181c3030ec20c921b8c79f10550c96181808d0b8e0f544de84c90baa0dc44b0430b8e1a26da181c303070a0c941df84f304f20c2a192c1a7127d0c1e3828a7a86070c0c2c68325077e0c1a192c58d0d5613241f1885110de2ddc4b7430393c60efc2c68087166108a62d186fb1c85055e0a1850081e708a45b4408d87ae172c03a808d05fa06e2046c08d07ae2a8459680bd8992263a046c08d02ae267a048c5c5075a05c44118871108e1002046c3d701220f5c5508b5d0a6a023406985ab04c6162405e89ff081a0c0c33e8099064a03cc4ba408d87ae2a841d383ff011a162405ec9dd09922cb2046c02707aa169c1d8817104c6158c2b285ad12f60e4410f80bd165a1fec3ff84bf01191726383806c81232d7417e8074811b1f0475282d5071a0234118868b0bad02360468091101a06422d0c4c913c507263f2880503910c761d9831c852b0a543dc458b969a310201acd6b1aba332c6548d5f006a35b2090c009024115e634986f71229109621288ac809b0f04383804c8ae71b9443986f08a9b0e9c30745378f8e1bc2291c35705b62c4c32f8f7b0c82182228bc5871da5144e5fb8b2b0601144632d86768a1704d42f344d18df623d2228c5a30df6047c5b2432b8b462ccc19586f90d6612aa174c5c70d161a4426884ab06021cf4625428f85d21c5a007c00f0d161a44147852304fb1bd4228400f8b462ccc13e832b0df21acc00745098dee)))) (q (q (q (ReplayFast.packedGroup 6 0x5f2075c633024900b60168982813b1bbc6de402d82b225ea003c84b1bfa280442687a70b1a0e640168b4b013a03ac6fe816b0e6e0f040df800682932c44436414384f224fc49b870701f9045e353808681fb1324353824681f313244cf40f58e2603f2074c7090e650386264897a81b7160c42140ad815a0642003c1591402001c4fb402182ea0daa009c2c1057e2582008c0110b9606dc01082e70646004a036cb3100da3db4540824881b30f2c0fb8354811f07e41aa4021804201d2041cf7b011d01c62f885f3099901662eb86b4804300842e58011036e03a40d840218042172c00884ae804300442e581b707f60b9c00980210b962bdc139822d05b60f141cd8f79002206c429585a306ae020c31580f901b2061c20c82a880430fec01040558e0e2972010c3f90b96020c06987270022055451d854f05ce004c1e2839b036214ac06c805900422cec038805503f6209458b8ed70baa212c6fe80da80e30044173801305520a94038869b066238a41c389f303c2112407d80e10dce3b5c42a8a1f14b606cc535408387f6020a06dc95f1d722502041c08301ea0366173801302de14ac0088e9101b20f141cd83570f3e0a6424740d98a56217c1738013078a004406c8835067a17c432281e101ae2d2476b85d5109637e406d81171439036e6fe8575169d0366295885f02de168c06282e700260f141cd801107f2036c15383870336284c31583890dce0c4406c8aff0412273433240d996923b5c2ea884b109e37f46fc877901b2045c75c89f714b9045e1cb8a2281b7031434d829f06620e343c982d51dae175442587e31692036c25c8559022e288c53b8a5c822f15d45dd8a1481f3066c31584a103f6124207ac0111e89036e2ea884b1bf237f419b858901b6181c15640db946e2eec516408385ce004c1e2839b0106246434881df07f22112041c5cb05ce004c1e2839b00221be437a808305b60d5c0d88af712360e241b381e5029e141a041c3f90b961bd437c873d0dce0b9c00983c5002206c429581e10106016407c8ed301ea036c3638387071211da06dc0d71dae036c2ea40f98c3a0aa40fd847c81eb12fc2e586f50df21b9c7808ed309b6108429f84550baa035c06dc84f0ef2036a041c5cb0df200441738013078a06c429581e10dea0e6c09588c70d5a18e423e86bf010607ec07d808f01ae3b5c2ea8849109d036e4b787db12bd036653387db14b1030608f81db15f9026e3358476811f0aa4152863f08f9020e14c888e80bb336428a8dbe80b3223c1c3822d071203e202ac0610936223c7d186be805b0e642c68180804f12fc75d40219f8a0154154401180ea009c28782e70026004401085cb074e1d9c0b88059051a120c01640598b460e9c1e88047052a016437d89ff108e231428982e9055e0d7c1c38a1280b3011c14a85c707a205c470685a3070e0b7c16e82af08de1acc27b8300806b175426489dc8043172c00887670b8e0e9c0b882e700260084016835f090608bc14f832b0d2212aa016c0db01b206e429582fd03ca10bc1c4402185ce004c2e580110ece0e9c013850f02e2011c010835f0906050c0a4822d002e14ac0dc40218b961d9c02385a3074e0f4401686fb13fe211c4628a1305d203d4010402d8b961d9c2a780470b8e0e9c1e881b90a560bf446d8d27011e00b459c895b12c20b046b1401187f60fe43b0801080430e1c16f8301054d004601082e7002600440b885cb00b2149c02e850107ce047c2ce839b004e143c1e883d90df627fc423838705be143420088930cfa1a2c00e85510926399c21884bf0baa212c4288df910de020c01a81f301fa0dfc4ba40358a1e1c9c01a408392be03f44b7405d8ec20fe4013850f0e4e172c2a782e70026008406d8059073616ac1e88011034e09640d185d5109621340c487e30f4e020c02e8fc5067a191459d8b3909362db40bd405d8b460314287805d070e0b7415384651745017606284890336358c58483531c66119425c84b50d82021428a8cda80b30674010c3f900420e6c173801307a200441fd83d913fe211c0ef402d96261e3a010c3f9004e143c173801307a200440168047034a15c401082e700260f4401681a50af615c41fd81a7008e004404d80270a1e172c2a7872704b2375466c805d0a2a12046df402d85ce004c008809b0736016416d81a7005901661738013004e143c1fd801107360f440d3805881370fe425f80270a1e0b9c00983d10b9600440608047034a136c2b8857b00ba008616d8f0f0042284c0fc887a80bb0fec0d382e7002600441cd83d1022e026c03e87bf00ba0e1c315409b87f6069c2e582e700260044013850f0baa21343d3854f07360f4404d8fc504320e1c155833108bd0866008839b07a205c47bc8a13033618ac25086e701f60c44322885501ae25a204dc2e700260a941548387066218ac59c80fb04f2026a08bc009111e0e1c0cd8a3d1c65030601384bf0baa213417d82e700260fec008850f0b96153c1cd83d1034e016416d85231206283c2448b39141a25a449386e704f21f5202cc059141e023e1c388e6804f0da401380d2805b283c51e8a0d0e7a11da013c2e70026009c10d808f0432036406d80c10a5e1d840d38259005a0fe46ca402d85ce004c013821b011e086406c80db0182172c01685528183045c114402d85ce) (ReplayFast.packedGroup 6 0x3bc2288698811f0f2c390808e800f001c46c41df800e26d20edc0071329076600389c2839b001c4ec41c7800e2ae20dfc00713cd06ce0038ac6833b001c5184197800e255a0c1c00714f1056600389a48287001c4c04139800e2a2a097c007151d04560038a548213001c52240ff800e288207ec007127903e60038a6881c3001c4fd40db800e25b2063c00713c102f600389ee816b001c54840ad800e2b22055c007139d02a61d9808a811b0c24210845880db242c29e40538e3618ba024c47d055500d61588237047208ec628402d8b1600b46e684411b7100b622287ba804f001c4e189810566265200dc0e301ca1364003899513b2255c41689e080231c1c1854007802202ac046859f009216bc029858d006a00b400d80270b960dbc38289990ba201d442580070fc6251c0b880a901a6138c26a85c50b0a03e4036899e815300d438380fd133d0236029858d009216bc01a802d0036009c2e585d1109a0bec1b780ab0152086c256808c8153163402485af0ba221343d3803512e608fc4d0409d88121f62046c20300ea1b9c0be8aaa800f00d400d8271000e25ca029c035005a24b2024c049006b00d42d78053027200b413c8b0e80a700d42d7813900a501b606284650139014e02980350b5e167c01682790ba2212c3f1808d01a6138c036892502e2171426a8585126e031423284c9013b1a9c25c406d805a172c00d80ab004e0dbc03a892900a60e844238279006a167c1e0806d1a62249c7bd83f6811b00b4013814280eb1a5c0d881710796089c1ce8b83071a02d405782e107ce076400b4053806a16bc09c802d04f200d42d785d1005a213c3bc809c806b009c01a87a7109a16842ea4035805a009c47f893e805b02a42e58ad700a600b4008802706de006c4cd89a7128e0e7c41f81cf01a6266401a80f9173d014e029802d0022251c4d085890119014e01680110093009c4d3402d805a0f5c05540459456277201acdf91bfa16944fb8a011b96040c062812b0d361c0448d88e9008a051c056402d8156069c01a802d00920044013836f0b96014c4a1828312a204b41ca85d50d4e212c42688511bf21f7c43785f7100e0db4069807509b6253402b8659030608e43684075921a2b4c47a4053806a012400885cb00ea034c05e84db00a617544258df91b961a9c4bd812d033a015a05ec02d0092009c1b7890d11ea03ec37383c1017a13245ac8c6c817b25ec209896680eb20fc024402d8156069c0164035817a02aa016c0ab017a01242d7802d059200d2016c84b1bf200b42c489531a122772016c02d072a213c3bc884d0fbe212c6fc80c702b2254c08686ef00e9031e4ee86ef1b7a259a016c027005a250a05ec011004e0dbc05e801a8093009c2d08049004e086c4c180270baa213442787d30fbe1de44b783e904850126024802705e62712024c027138a004400d802706de02f44c188df0baa212c6fe8197026a213c3bc8ea510a221bc0b081ff13c6042407f8049018e1dbc0df896e817b0ea41138411016e0b1c132826b06e5024605b82fd0d2e2e0a046c159133d006e00d809080eb3494636401b8b5e01d4046801a80eb01d4054c1a7015502460138997011b023404883bf004e09e405e8b30811b01d40d3802701220efc03a808d017a17dc44d889d0ff2201454e80a9137902f635780868157009c1c240918122009c03a808d127e09e447f87a7109a0f8c4f140918122069c03a4091804e01d404689c507620e3c2d086348037006c09c892a80eb009c5a28075128a2564125889b0ff20a0c2ea40758022009c03a8997131e02f43e4407580ea037c4cf807501b6086c06f85b1004e092c354889b113a1ed440280e512f62a7415a80910155036e03a86a90a1502461668a4880eb009c18189e2804f00440e6876100ea0bf4048802712e60b0407c8b2c81231d844cd8027839a076c267812f071e06cc3b0807505fa024406985ab075a211c2e384c901c20b041f082630ff61ffc2ad85570aba20c47528325135e009c08a82f909c20c12013c0e105820f843ff87790ffa0f542e38171017a0a3c1d8821f15aa071c16a8701071a036c0fa802683671d8403a82fd075a211c2e38635165a17541d78aa1109e3a9408a84e10cf612ac1608974825f1d8424c876100ea024406985d505fa16ac09785c702e226f40d98aa103bd06ce42787791d4a212c418809101a60eb4423859f0b8e0454270867b095606cc4d441df8ec225dc45e85d5109e1de4428886f075a167c27782cf131213cc35286ab0cfa1a1434081830e8a1b9c39887030ed639fc2058d731ae2140c27f848d0b01076e3b085cb037201d43b081df05fa076c1c784c901c227741608589021a1bbc131877d0abe20bc12a41db871e18d42ea8b2d06da21340ed82c112f9077e3b084990ec2133c4df85d5109e1de4752884d05f6212c3f18761021a1bbc12a81611b7a1cc42b3855f02561c040238305018a1a6c25c8a6083b71f7c41e41cd8ec22bea0dfc2bf1b7a196c11186d682770b8409d41b38c4e11fc19286e701f623c20d1c4071a4d027649c809d124d06760e6896683371fac3f6877b107220720c6c567096503d638880f483130e6c291418782de0fba0c0c5b5031905f62c887d482f716d470140c18dfa03020b9c173079105d60b8826081e702bc079414f8b3e)) (q (ReplayFast.packedGroup 6 0x2d40df80c301a6003e00780c7039a163c05881430c361a1c46787fc81631dcc05883de8187077c0ec8883032e001c07d80b5037e0ebc28781370e1a153c07b84f506be363205ac00b00360e942d3819101320ebc1ff89ff0df6034c33e804b0c061fa4033c7ff01c1012e005801b074a0b541b2866d063618ec0a181cb0ffa0b043e98244800f002c0ef85a70036220c0cb83d503b20ebc1d2816f03b60aec1f087fb0fca012c07d8191000e06fc1ff89ff01a603546f28602800f03ec15d83e10ffe1de408581010dd2031c15d83e10ffe3a94400886f0ff61f5c00386ab0806019c06280cb0192011c3b4812b0f02058c03d80d116ed019e35582bb075e002c29a82850c160a1c0a18221082207ac0e686571945012e441819703b20aec1f087ff1d4a1fec3eb80c70d5605840958047018a0a140f480da8037056400d81d900ce06fc08680b504660e3c06187fd0ffe1f7c17d8ea50ef21bbc27d88fd084a059417a81610cb2012c07640c3803603840ec4067803606dc00d87670036076406380c303be0ebc0ac82d700160d6c05a838f05fa0f542e381cd09b2019c261863b0ff61f9430180d30a8e3652061c01b03b203e405e80c301c322b406d40c38036002c05a82fd039a130c2e381d910021ffc437877901c21b9c06140e1801615e448a867d0d1a11ec10c8c4b0d360c0407086d481f31d1c3b340bf8b6a1c1c69c40b58286006c0ec80b5057a036a05ac0db0286006c005815905a604b41b08af0806b069c01a8196814b0f0c00581a7032e0fec07e81da8037002c0d38197017e031c05a81cd09861d8405e801b07821a9c684848711320314437822502861a1c05286d081df002c0d38197107e03ba05ac3fb07f2002c45780a5016902ae07c89b90eca02aa07ec1870d6d03e607c89d10ebe02aa056c3b516a61fec6fc85bd11ca040c05688be81f3258c1da88ad0ff637e463689c881ef1cc443e81c9111103d62de83c11bfa37e4500874d16aa02b609587010bd2034a029c33900d61c3c07a8053015a206c19c806b03ce2474328864f160a03dc2e2853909c60fe405581a9137227444d589cb12660eec04540f78256054407b85390b5216fc0ce81c71d721ec43f48229006d03d6040878710361162029c0ad0672014c2e1806b046a081407b815080a702b42e1805316dd02b67e2881b0672079c09580f901fa118408280ad07e203e440d80fd08c2041419c81e7025604244e880f501a504260d48abb140e2adc0d588531569041619c806b11160d2418283f0815b06cc0e380f5015903f619c840e81f3206c19c84310e3a2c1206fc07d0102018c22c40bf823e002a05ac0db02b208e40a1403581be031a005c1b103721d8400581db0212077c05e8035018e389c44b8779014a1cca01ac0bd0e0e034c01a84d4814b196c06d400b81fa04240ef80a5037e002c0ac8105017a09c41df86a9016a03e406940b5878e135400680e5102a0fe45cb400b817a02d40b8800b049622543e9835707360b6c4ff86fb04e60c5410e825102860e6415a854c8017055c1ab839b05b6076c48180210016005a052c10903be02f405a80fd0b22041c05f889510fe092c0ed811502b20d0c0a18b3518f6029208ac6ef018736f406d40bf81fa041c2c887a705f602fc052c0fd0b2213bc1e3817104e60d5c05286e71c22034c26a879b0f3e0a6c41540a586ae0b6c1d083c702e22e245068315144a030c091834b014a193c08a823b052d04560b884d5048e0032084c0bd016a1c241dd874d112e1de406d8709197503e628880da81c30aec0ed40bf83a6056205ac5b9018d025604a838c81431f8413d4077839e02f203ac137150500d61d0807707f60f2c38a83f9016a3a3401a80750416217428381f904860a9a01ac3cb074201dc38a83f9016a0e3416a848f025e1c541fc83a100ee02d424780a107f600d4151837b01b502d61c388f6806b0e841fd83cb091e3a341c682a705aa07e401a40a1874231c46988d3503ba168c0f0815c806b0fe405a81b103260e841fd80a10cf6085c00e8035108e21ac06b80e1022a043c07c40a1817e136405a80a118c2319c3618c62816b04e405a8319021104be1fd83cb06620d7415381f91ef63a5431089190e8a02fc2cf80351252060c087812e848f0a6c1a24243854610641a8423b8bea2d9a11cc2bf0f2d00d601a88fa8143073405080fc846f0ccc4f442319b16364421b8c28845b0ea45684229815a1c240e34223859e358a033c1cd0156137403382ea842f1a44452409f8aee027a0ebc65f0836199202bc057042e2b8460940d183d20edc3eb87e503ae034210fc31b05b60d7a10dcd4d1ab214546644219879e1302106c59909290826104843d0f562f1a02ac70d00a9082621e8209088210cc61f4209987210ec6d741ff8716229a099c13318b107ee27184eb024d07d61e584a483e7352c6dd827f191907966238c1504fe30020cac1a9125105ee2a2875882670fb40bd40ff82660f841ee819481c303840d380fe82bb3354658815d185d0166730805883c31d940e68687028501de0b78171036201dc2f18bac823f077c0ac81a7032e198c077c76101790306675820d1819002e00583a704ee0f340b882db13fe1bec08f80c10ce628345c4831b05ee08c4077869905d21d9a077c3a713fe1bec08f80c10bca) (ReplayFast.packedGroup 6 0x1c3a05ac0070b7e193c3288542812f3dcc05f4069839e257a032c0070b7e166c0b78b7b00d21612031c9a711ca2712015c23d012d0046003806503521d7c0158011000e16fc06780810d5a01f42a4806303de1e2c0e54011800e04e41ad875f03520042015c15d0055011e2f08046805700ac05a40d581a605543938150816b001c2cd80d5092a02d202ac0210986259a015c007020a019409c835b0ebe06a411981350c5a17c4321864d083e034c0aa85e3017e0dcc6d08aff1a06015430a8cd71862352409b802a826b20940cb401181a60554393801104a6335a082c06502720d6c04881350cba041209ac35b0c860412032c00702e60f2c11383a90b3604d40d886ed045a238c6938065055e145c0cb41b1800e04d42cd88b5036212542f180b58bca02d20d8c135116a065e0cb8006826b001c09c836106a2228409a80cf032f17940dc4135800e04e41b08351114202441d4875f02de089c1e58e8d063e06a411981d7032e15e40f181cd0242070c136862d0c8e141c158867d055e034c42f8aff036204d46638cd3180632f430a802a839b001c0e681d7800e04e41b08351114205cc1d486ed11c6075c04080630bca178c22c41d7800e0ea437685e30321010622d86650081075605280208327064c00341cd827206a47b941cb8bca037a0d5c1ab000d070e1138c491c3d06ae2f180d581aa001a082c4d7020904ce109854081b319ac132406980d239aa009c0130105033639e8132804300840a189ba8043073401081cb126900860ea899d02de06ac4a780f713b6073c4d680210ff624141c8897918aa15dc4c6402183aa267407b89db0356253c0e789ad05b620fc06985bd074a05bc6fe8df9140227dc68b8dcb02560314380869b04fa0334010848f01b208bc04781f50922070c30f80f8819b03dc4ed81ab129e37f406689f683ab050c4dd838f0356253c07b89db0b7a11e42f541cd81ee276a0d5c00703561d7c4ed41ab800e06a449a81ab1376072e00c87fb1bf20ed41444195876613c2063c70713c5020e00380830ebe260a041c1951286050c4bb81cb01a6001c04180f50ff607544824083832a250c0e78975028625dc003857712e20f2c1da81cb01a625f4045892902de178c2f2807312e6073416d86e71c1a256c10782c30cb61b6c6c080c50b0e020a039c3b50dde22ec06380730ca600b20cac14312ee0ed40e580d3000e075c4be808b0329075e4bd85b90d4e17ac0eac53307fe06820abc15715390736212895a8397072c4bb80070ec6260c0e6883f128507360e5803512ed072e003875f1306346444d87b503962d0c4a141cb800e06a44298928819b274c066898c83930ec448340db8b6a0ed46f44095812a036a0e3c2c3023904660f88ebf023106fe1bc86e0822b087c1b04105837e041408a8113185906fe6c58c290156365a082cc25020a363a0dcc5e3005906de0d08aec83670e3c18e41b1942e2874511885b143506b624f8dd0834f16fc7d3891f16f5025604a858483430e4c1c88928833b040c3994197844e0f2c62a821083271794016405d80ba37520c8c185017d02de05b81ae83130f442e084f8804b1d4c012418780c63e5a0c1c5e5000d05962df887082bb178c00341598caa1c2c399415781ea1fea0a8ccd11b2614546d241438eca001a09cc1ad000d037e06f802c8267083c10b412f87220c72096caaf05a504861d5885d04b9047e49382b7125504764b082b9131101ee218807a823310c43ad40ab888602aa08bc4c70155045622080aa822710fc055410d887202aa085c4350155042621980aa820b111405541038cb202aa080c099142503f61da8132817b167c05e40f98132128207bc75f000d03be1e082c481db005409040e18976158425b40db8526161206ac5e5008103464b386a712dd032e2cb80068193165400340c7972a2a72023c0ab06c202040234087822e021c3558996818704d401d40bf9212334205ec6f305e102d60eb802c81631944322800a805b00b423180aa814b132c05540998b32001a049c417015501de00880d280cf1524003404b8352001a023c231184e309421d8d88806b06ac01a404188c22c140554027876a02fa00dc1710b0a024c0d2400b88ba08240554007800e00d43b34007806a06dc005801b00820474013830d000e036c1e7803503b20b6c0b785c713d6153c2d38b331c1a248c1618d2a8083001c00d80db079e00d40ec82db001605bc025840d13d606fc2a78e0d084a0b0c1454027806a06dc005801b074a001c16d802718a6075431580410015009e00d8007001605bc1d28b01006a0b6c08c8113023a169c025834f0a9e011c0d08257004e088a023c5c7079e011c4598370809706dc01ac01b000e03bc069804b017a00d41fd80a50286036c0c482bf0cb6101201ac00b01de034c02580350179012e005801b000e0d5c1d2816f16021c7c3bb85c3053a0a02007c51f0abe1472003c0070ece077c003800b034e01dc0cb40078ec2006c00581d903be169c1d28883032e171c00380b1001e064408c8113116604ac0b08ea500cd003e0058883032e07641d78099030a02d40df800f01a611fc09b870d0f3a3a943d180f70fca1ffc44486e70c0637ac1f5804a801f02642e3801b001e002a058c00703be002c2d3801b1106065c2e381d9075e0e9407d81910132))) (q (q (ReplayFast.packedGroup 6 0xeb411981050dce1094086401788ce1fc2009c63d00b60462008c4e702690006000815d002e004402380408023199400080170355002e199893e80030574000806b0102004439c800b034a0de40098035002e116400e86230c42246200ec0391daa00f2005c0130102005c68080bf176e15fc00e8067001604a422c401d8026020400080110e7234045db80bf116a03ac0cf80350096005c207815d08b2015c0e38cab0d2e1d0c1f2827702bd00060408013002e00740408011004a000422b81a31daa005c01583f9007b0b4401f80d280570094000845703463b5400b815101a5000622b8011002600ac01285f10c46188431280bf14e210743358f970002017c5b580d3007a1c8c02c81d5035e071c0c581151ac500f600b821b02a2081c1fc8049167500960098017004a00f404080530c4202fc2368d0102c9014e01c8ed51a023e645db403d9e42009601280670101004600880810026005c01e83d100a600d40c4801d00af11dc12f8f7d03ad014e008801300ae026a01ec011002600f402484770d2e0b4a024c0b705a500f61fd8010804b0204009801708b100460098081002e004400ec15d08b100460088013808e0202008c03d002201bc00982a90d7a19141e58048802719ac5db857f08de0074320808108ae002c069825b0286004a008c62108ee19ac7cb80610552020402f86210eda115c01280110832034c02c801380262cea01ec03d044e014c31081d1037e2b92029c03d00de0b2c45b805280df0c040084053844e199c154837901b100f601e862503ba007431f864510be0aa201fc1c7167500e676a853e802f076400b8039011a02fc01f865108460574029821500af1a5c75b4053808e00b41fc80bf0e861cf47d18114807f076400b8217017d00e63218f85017d005e0ec8047011a030400b803f00720b4c02980671f8a015a029c1d9008e005c0168039808e113c01c80de807f061c00b808d01ad005e060808d03b2011c62b8643089a005c32f86210eda11c409c83f907f602e4099803f00a60afc041401783b2190c060808d0cbe113462b80470c4618840cb876d00de0b4c09980171ce22cfc0c2818b0229005e023844d0c4618840cb876d00de315c169813308e21084059835f002e051c0c28071024902ce01f80b300260b4c0998af3035e05341af406f88e2315c7e2806f1f4e0cec080803f00260b4c0294101802e051c170818502020492060c1d9008e032c06086430d1e175c0c8801c83ab0b441e981d68183061c0ec8047018102360ec81df008e0234211815d093600b20aac33502aa0d7a046c1d9008e077c0ee801d0c5202fc0ae808d03a9077606581dc83bf011c06586430c4a00740eec46f0bae0cb45db41d982ba19940c9c081032503060ae802c80af015c1908bc30d9e03020eacf970059014e57980531ac502d60c18d7c80ff022c4ee4073816201fa02ac66503b100be0ee802f01ee278a017c1e303be07740f18951107e034c0a1810b005e001c1ff899e805f077401081e312a212fc41f80d3039e26bc04c81d50286042c2bb898f0796019c05a83ad02de16f439b816b13ba163c039899f05b6315402a801305a602544568d7309be00bc3fd41e38042077401a810b01ee278c0f1899f03c20ed4429808b0b26034c4ee87f50df603ec06741e3876a0c5c0f0c04b126d077e0a181ae83bb130c01041db80d606920aac3c702a90766058819283af0b4c21682d0839b1c1c49f40158852109c00a84ec83970e4c2f541c393fe0d820dcc20f0039042615d895c806704240ae81830066020401641098cca060c0ae810880ff02d4064807e8363024c6df41a9857625120d3cd571bc209fc64a4025816a15fc7298675004a14ea0abc6cf0d9a377a089c3ab020904364b7895b049a259a085c021098626f2084c1091b6236b40868db8821304246df810b1b99042608481131b8d001e0ab800682f705ec00341978eea001a0c8c20d000d06260c4800682e72b74003416596f6001a09ace5d000d049e0b2800681eb03d400340ad815a001a090c8f9000d046e13a8006820b183400340f18bd2001a075c8f3000d03563d78006819f1b8c00340bf9e32001a05ac5bf000d02c62a28006812f152c003406b8b82001a02cc763000d011e26980068087176c003402b800e165c31f842b0bae1ae2008c0070b2e18fc02c400b96fe001a004c0070b3605bc0d48227075204e400880090016218401586ed11c6010c1e582e10719010e003870f06b205540c885e1016100ae003800b0012004409c83a9035205bc786836102ba010c7d3802a8087001c1d48227001605bc008834502ba04e41b081a900123c340698fc502a1002e003800b122204e400881f706b201ac0378009075206a40b7802b0a96011a015c0d301aa00ac0a8400b800e0044030806b027207dc1ac83a903521bb42f180968013001c0088139075206a42cd80090dda08b473b8043001607dc0358359012e1524023400b800e010c471826709d61c3c0d386450bc2002a021cfa700de099a004c0070022010c004806f00d624440fd854516f5010e00380b5002204e40d4816f11c603ac1488007017e033c4f282e3045607e42f4812700860482075c3a9044e070c08d80ea819f089c55740bf844e193c38783cb06822aba05ac011002a13ac07880b502e6) (ReplayFast.packedGroup 6 0x21d400a803f0206195c00985dd0b6606d441b88851c1e1bc4313403f82921b4200ac001004202942618012801b03dc006801500922562015c94503521aec3184015802a00fc034803f12dd005601f801512de15dc4ae4015802a00fc0b783d712de011c02a8c55005501561eb80090a660d84077403f800200541eb82c3115a1fec6fe8df9007e015402382d080ab0574026c02f0169011e1e5816f05a6089c00482db025900fe01f89b70952278a01fc1cf092d00567db800d81ee012c006808302e2005401f893f01160db4053810f009900fe02183cd000200841da808b008e00fc0d240478256053407e80d2802b005449f866f136d00561da808b125e00541618926807f03142438936802b244c49b400d80960004010813101ee24fc7168936800303dc000400b8c921162000c00d0016057405e800112dd003600a800b02ba003401f824d00aa011c0258083118a080c34b81d100e211b4011808d083603b403e4055802a00fc006824d145622643bd88971c7216e43538171001601540628117002a002c00683d70106231434b80f30306074402c80a9013603941ad8d9a80b304ac0e283f301a601dc0594055822e0ed403f80b901a61194093403f802a002c025800d126e00fc4bd83fd0ffa1e9c1608393036e034c030807300a900fe0068393118a080c4cf86e7153a2a143fe87ff01a61e9c3bc806102061cd200ac03f001a0f5c02d801513c625642dd8059001a002c1378983058216ec2fc840d136d01660b7800d134e016416082bb130600244cb405980860034005815d048206cc3fd80d31bfa138c75c8199136e04ac79f87210e3214244708126802b002c0068015006a0e441268951015a267a01ac0350012021c02c40358a66250c0568972802b0034137808307fa09343fd80f512a1002e01a800d07ae002c03681ae801700340358533002a002c70e897a8017010c01a800d002a002c0ae83fd049a1fec4a88df902a6372c274800101a101b6035815d001a0f5c0368aa1059e021c0728d8280db05bc0358035001a00540058083072209344a885bd124206544d7812b0796023a035c06b001a00d41eb8091035d01ae01a800d002a021c03589510352235a035c00d0b7a15dc0e581211255016602c85bd0aee17ac1c7898480b325444a3838f0bbd00d6025800d002a0ed401a8a2b0d4e16e444e81cb100a22b4493403593ba022c49b4015802a27a40b8800d006a012c49f808b06660db41d782c1021e26dc4c1804d98aa269a01ac00d014e022c00ec04b127d0056006801513063edc006817700390056006805902ba024400a400b81a6002c01a806b00da01344ee406d8186034a035c00d00932544515889d100a22b44a0403f9f6e003201ac00b01a625640068b431bfa1fec177401581c6021c0728201192d002e069815d001a002c01f80a7010e039401a85b50e9e22643bd8015131e05040f040158086034c2da81710196045c04984b308ca161400a81831b8500d6072808701a6278c4cb80931b922d6c0ad88d31c4a00d201fc00b01a605741e88049007e01b403589e280db01b4006407f812628ac35388990ef60382036c3b500fe010c06985b507a2045c0498a2b0d4e225c44c8e390ef6038425980c50ace06940958518807f002c1e8804902ba034c025806b126d002e0ae8047009605c4069800d00da0f3401f80ab015e002c0d080c7039a37d411b403f807e0032005c06d079a00340ae8047009605c406980ab015e068406d800b13d102be0238203075631541138e8d1cf61bfc0c883088157010c00682b10582020c34b83ab02ea387c0e880af027501b603b8727001a0f5c0ae835f1b49019e0258938801b05740a189bd0286019c025893101ee271400680d30e0e389c44a87a705f601b44df823f02fa28644bb406d828602f4055406b822e060c0d84067828603dc4e2894b02fe0034069814301ee142c4e2400d80d6050c006894b017e03dc4e289bd00ce1a9c03680ab80022582006c04300d6050c07b89c502e2053426a80c5137a1a9c00680f110e201bc3808465082a02aa006c06b028602fc07b8067009627144de86a7126213540a683cd02e226fc08380c1011e03940068815024632d2047c3a705b6023c7bc80cd01f103064df81070b22266c52686ef021e0db43d240bf830605740a189bd022e040c3328dcc80db010c274871900d901ae0a1806b016f03dc4e2406b828626f435385b913520eec3a78895112e1e9c3bc80bf016e012c498815d0fb61b9c1018083047e26fc47a806b01a6137c0c040bf828626a40e7894a8173045c3e840b79352040c07440b3822e024c0c68520815716e425e87488153010c34e409b879a076a04bc38f0391023604b8e4a8103032478140718196175a037c0b102e501ae064850480c3011c0a7405f8b66066a02dc05b07820ecc4e2405b92960ed44ac405992b224fc05489e880af1c1c6ea40538306373201ec9bf007a24e2028c3d100d605c4157838106fa0252024c30f11a6076a020c051127d00fe053803f127e022c4f4403f90a6047c073403d90a627a201cc991057626fa01ac1a703e602ac0f2402d838e042408e402b821a2582012c4d7005900764f1893f05820f843fd88011bfa21bc00e867d004a1b6436984a70946012c1508958804b08cc32d810c803b)) (q (ReplayFast.packedGroup 6 0x22643bd813f002e031420a8057083206b2003c04302861864000815d013200140018021137a1a9c2dc80071296012c498859302f225dc1d5800903fe002c44a88990f4e1dec0e980171336105419f853b1352067c0fe82d50129002e02180090006050c003894b02ba001471385b70e023bc44d44009800200840a18003000e252c02589310b2605a400285b908ce1cdc26f84e30f9e15bc4df88950f5a0272003c043000a16e435380010042119c0ae81430e6e000c0b58d090076225444c812b0ef6005c20a806f0a7626fc26f8e18800b050c05b800381ee001c0008021001a27a400180831c5a2772001c0f7000e00344f480051362000c00083d70042002401e893901a6164c04f80190fea254c3fd815f02e213543eb80bb18aa031410e87a91321002607b8007001a27a400289b102de012c4a9857713223154004400381ee001c002800107ae008415882c10106000c00689b1007227a462a83b51342002418b8938800f057407b800f0562001c069800107ae0084008808300160eac4ff81050dce009c03189a712b2012c475893e8017001c069800f05620044041800b000a1cf43a1885d049e139408d80fb1736039c4db8959079a05c47464011800200841c88131025e2bb4008400f8002001c0698021001e0b041c88131025e2bb407b8011803a2562007c001009a003c008815700a6003c0ab86cb0306373a008c00700221b1436780130832060c6e8401383063754396873d1ba5004600080830006003c1eb8da106be0d8462a802c801f002c7c28653001e060c00080211b461a1c0418d950d9a0f843ff87790e6a1b9c089400f87ae070a005c1830016190c3208001000e0f5c30c80f7005e034c1eb8d9500ba015c1af836102aa25bc16d8e0d058635f2005c001005e064c0c18dcd0cb6002c6e880f701a1001e02180050002138c00880130a721c8438d89b7000e003c4a44013883e190c03980248023000400880730cca0092008c04309c603240008011002605c40bd83cd029a161400d8473005e19e406a81830e7e3c446ca401387ae06bc021801101ee138c064816f075a0ffc2c28013020a1bcc37b80230cf23a8402183d700b6138c0008021002a00d430d8e2d0ff6054c4a84015808605bc2718959134e278c1c780970b7622fc4cb812b07960d9c06e806506820aba009c4e30ce2020439e81b8802300140078949000e03dc4db400780020014010809f000e24bc1ff8998801f001402580f7125e26dc1c98e1d135d00160008021063e0ebc0078011002603dc00a804b00520014392885d010a27fc3848041062e269a002c043063e00140698011002603dc000800f0162138c00f80290056026400a81ff005e05c42c283ab0bf6107c5568539111a22440288087008605140a58171068e2bac37d80cf03063e246cd402b8086138c05880dd102614ea014c00501a6004405880bc802b0f5c00280d30022004c07b831f1f6e0ffc00480e50029007e08180330cca377a00ac0f707fe0d6c0048001005e021c0c18d9a8027010c041801300020f5c00280d30022138c0588099001e0c7c7db816f07fe16141ad802f002a19c40408698802b060c6cc4013800200841d7861b0ff637e4098804b01ee24fc5158936802300340088953009624e400f87fb01ee37e402289e8802300340e78012801f000401080110b26155434380830cfa0c7c1d5810501ee1b9c00789ff005600a4025893f00820052015c1cf06260ca2014c9590e12005636e8d16801f000401080f70022164c00689e91272073c0074011800200843438083001a19f41d78015039e1c2400883a3020a27fc3738953009624e400f87fb0ffe37e43bc872f0e9500460008015039e00843438083001a19f41d783ab020a00444d08953062e019a008c6e7063e073c00280d30052002400889250142251a008c6f3016205d41728031002100a600083af004200a40258037062e047c0154037925a13144c2402b875e0004010838f062e0b5c1f0813d125500a60e7802a802b0004010868701060ebc00a80f7134e0c5c49f80090096265c4ac82bb01fd0056006867d13fe004e07b89e8801f012c4a94005801e0ebc00282bb001a1c340008137113e0084301803706ca070416c81ed00f21fec3ff81bb0ef2189c39986570ae5003e00282bb0025001609b870d000a227c0068005026e1c341d7801507b61fec3ff87e510621de43018037001e189c65d873305b2059c32b8536802b00141d783650c06004e3f487ff1bd5001600081370e1a0ebc01082c3058200540098365071e0e4c301800d0fce1fb43f2882110721e8443e800f02c2058c0ce87330052013c367807b0f0638fc3c687990c26044424280050145004e3868001075e008400985610ace15ac2b68469064a20cc41d88310fde21f403a86030c4e1ccc0ac82d90cae00345bc85728027005438683af00261b142be40158586000409b870d075e0084341867f0d961ccc43e87e51062180c01b800f03820b6431e846b02cd004e09b870d1562127416181370e1a0ebc01f86030fce1fb43f2883910fa003c0ce8159002a004c02f85b310f2146c0b680890ad21dc201fc1bd026e1c341ba82d905ae00fc00788331062063c43e86270e66056432b86e510e60034378403f85ae0b641ba81bd026e1c3431e81670f86) (ReplayFast.packedGroup 0 0x50286000c4de86a70002042c00380d30b6a060c0ae8021100e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30576 : (runProg 6 (evenMask 217) (s30576,get4 s30576 0) p30576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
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
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h44 h56 h60 h64 h72 h76 h80 h84 h98 h103 h120 h124 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s30576 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z985 u84 84),Z5105,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6741 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2514 113)⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3860,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1169,(R Z5465 u103 103),Z1169,Z1169⟩,⟨Z1943,Z7089,Z1943,Z1943⟩,(R u56 Z2738 56)⟩,⟨⟨(R u12 Z463 12),Z4316,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1343,Z6046,Z1343,Z1343⟩,⟨Z2174,(R Z7514 u28 28),Z2174,Z2174⟩,Z2999⟩,⟨⟨(R Z694 u16 16),(R (R Z4808 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1489 93),(R Z6410 u98 98),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),(R Z7667 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1056 29),(R Z5203 u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1800,(R Z6822 u44 44),Z1800,Z1800⟩,(R u113 Z2549 113)⟩,⟨⟨Z267,(R (R Z3979 u8 8) u72 72),Z267,Z267⟩,⟨Z1192,Z5550,Z1192,Z1192⟩,⟨Z1984,Z7206,Z1984,Z1984⟩,(R u56 Z2791 56)⟩,⟨⟨(R Z506 u76 76),(R Z4625 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1380,Z6118,Z1380,Z1380⟩,⟨Z2215,(R Z7539 u44 44),Z2215,Z2215⟩,Z3045⟩,⟨⟨(R u80 Z757 80),(R (R Z4831 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6478,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2362 109),(R (R Z7712 u28 28) u44 44),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1116,(R Z5318 u84 84),Z1116,Z1116⟩,⟨Z1831,(R Z6856 u44 44),Z1831,Z1831⟩,(R u113 Z2603 113)⟩,⟨⟨Z298,(R (R Z4007 u8 8) u72 72),Z298,Z298⟩,⟨(R u56 Z1216 56),Z5692,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2032,Z7312,Z2032,Z2032⟩,(R u56 Z2844 56)⟩,⟨⟨Z538,(R (R (R Z4768 u8 8) u72 72) u84 84),Z538,Z538⟩,⟨Z1401,Z6202,Z1401,Z1401⟩,⟨Z2240,Z7572,Z2240,Z2240⟩,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4853 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1569 29),(R Z6554 u98 98),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2412 109),Z7770,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3801,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1138,(R (R Z5365 u84 84) u103 103),Z1138,Z1138⟩,⟨Z1869,(R Z6984 u28 28),Z1869,Z1869⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4046 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),Z5974,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),(R Z7490 u28 28),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R Z4788 u8 8) u72 72) u84 84),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z6350,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2303 45),(R Z7635 u28 28),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u128 (R u126 Z3294 126) 128)⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4878 u8 8) u72 72) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6622,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2479 80),(R Z7819 u44 44),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,(R Z5130 u103 103),Z992,Z992⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6798,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2518 113)⟩,⟨⟨(R u1 Z206 1),Z3864,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1173,Z5480,Z1173,Z1173⟩,⟨Z1950,(R Z7107 u28 28),Z1950,Z1950⟩,(R Z2759 u62 62)⟩,⟨⟨(R u12 Z473 12),(R Z4340 u103 103),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1347,(R Z6062 u98 98),Z1347,Z1347⟩,⟨Z2185,(R Z7522 u98 98),Z2185,Z2185⟩,(R u60 Z3006 60)⟩,⟨⟨(R u80 Z710 80),(R (R Z4815 u8 8) u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1494 93),Z6426,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),(R (R Z7688 u28 28) u98 98),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),Z5225,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1813 u103 103),(R Z6831 u28 28),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z273 u8 8),(R (R Z3984 u8 8) u72 72),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1197,Z5571,Z1197,Z1197⟩,⟨Z1989,(R Z7227 u28 28),Z1989,Z1989⟩,(R u56 Z2796 56)⟩,⟨⟨(R Z511 u76 76),(R (R Z4753 u8 8) u72 72),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R Z1384 u28 28),Z6134,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2220,Z7543,Z2220,Z2220⟩,(R Z3049 u124 124)⟩,⟨⟨(R u80 Z807 80),(R (R Z4838 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1534 93),(R Z6498 u28 28),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2382,(R Z7725 u28 28),Z2382,Z2382⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1121,(R Z5327 u84 84),Z1121,Z1121⟩,⟨Z1850,Z6876,Z1850,Z1850⟩,(R u113 Z2613 113)⟩,⟨⟨Z316,(R (R Z4015 u8 8) u72 72),Z316,Z316⟩,⟨(R (R Z1248 u72 72) u84 84),Z5782,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u56 Z2038 56),(R Z7325 u44 44),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u56 Z2852 56)⟩,⟨⟨Z555,(R (R Z4772 u8 8) u72 72),Z555,Z555⟩,⟨Z1406,Z6218,Z1406,Z1406⟩,⟨Z2273,(R Z7586 u28 28),Z2273,Z2273⟩,(R Z3232 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),Z6578,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2433 u103 103),(R Z7778 u44 44),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1144,(R Z5398 u84 84),Z1144,Z1144⟩,⟨(R u45 Z1879 45),(R Z7009 u44 44),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2681⟩,⟨⟨Z406,(R Z4159 u103 103),Z406,Z406⟩,⟨Z1315,(R Z5990 u98 98),Z1315,Z1315⟩,⟨(R u109 Z2121 109),(R Z7494 u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z2949 60)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4792 u8 8) u72 72) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1471 29),Z6365,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2307 45),(R Z7639 u28 28),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3317⟩,⟨⟨Z941,(R (R Z4888 u8 8) u72 72),Z941,Z941⟩,⟨(R u80 Z1640 80),Z6654,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2497 49),Z7846,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,(R Z5171 u103 103),Z999,Z999⟩,⟨Z1736,(R Z6807 u28 28),Z1736,Z1736⟩,(R u49 Z2524 49)⟩,⟨⟨(R u65 Z232 65),Z3880,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1179,Z5502,Z1179,Z1179⟩,⟨(R Z1971 u98 98),(R Z7145 u44 44),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u126 Z2777 126)⟩,⟨⟨Z484,(R Z4392 u103 103),Z484,Z484⟩,⟨Z1353,Z6078,Z1353,Z1353⟩,⟨Z2203,(R Z7527 u98 98),Z2203,Z2203⟩,Z3018⟩,⟨⟨Z722,(R (R Z4819 u8 8) u72 72),Z722,Z722⟩,⟨(R u29 Z1502 29),Z6442,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2336 45),(R Z7697 u28 28),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1091,Z5272,Z1091,Z1091⟩,⟨Z1818,(R Z6837 u28 28),Z1818,Z1818⟩,(R u49 Z2577 49)⟩,⟨⟨Z290,(R (R Z3991 u8 8) u72 72),Z290,Z290⟩,⟨Z1201,Z5618,Z1201,Z1201⟩,⟨Z1996,(R Z7243 u28 28),Z1996,Z1996⟩,Z2828⟩,⟨⟨(R u12 Z517 12),(R (R Z4757 u8 8) u72 72),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1390,Z6150,Z1390,Z1390⟩,⟨Z2224,(R Z7548 u44 44),Z2224,Z2224⟩,(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4842 u8 8) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1555 29),(R Z6514 u28 28),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),(R (R Z7741 u44 44) u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3761,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1128,(R Z5339 u84 84),Z1128,Z1128⟩,⟨Z1854,(R Z6948 u28 28),Z1854,Z1854⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z322 u8 8),(R (R Z4023 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z5899,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R Z2052 u8 8),(R (R Z7346 u28 28) u44 44),(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4776 u8 8) u72 72) u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1410,(R Z6250 u28 28),Z1410,Z1410⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7605 u44 44),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3237⟩,⟨⟨Z907,(R (R Z4867 u8 8) u72 72),Z907,Z907⟩,⟨(R u93 Z1593 93),Z6594,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7799 u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3527⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,⟨Z1148,Z5424,Z1148,Z1148⟩,⟨(R u109 Z1906 109),Z7054,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z434 65),Z4208,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1329 u28 28),Z6006,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2145,Z7503,Z2145,Z2145⟩,(R Z2971 u62 62)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4799 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1475 29),(R Z6374 u44 44),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2313 109),(R Z7644 u98 98),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3321⟩,⟨⟨Z959,Z5061,Z959,Z959⟩,⟨(R u128 Z1645 128),Z6674,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u113 Z2506 113),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1008,(R Z5198 u84 84),Z1008,Z1008⟩,⟨Z1788,(R Z6818 u28 28),Z1788,Z1788⟩,(R u49 Z2529 49)⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨Z1184,Z5533,Z1184,Z1184⟩,⟨(R Z1975 u98 98),Z7165,(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R Z2783 u120 120)⟩,⟨⟨Z502,Z4512,Z502,Z502⟩,⟨Z1357,Z6094,Z1357,Z1357⟩,⟨(R Z2211 u44 44),Z7534,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3041⟩,⟨⟨(R Z747 u16 16),(R (R Z4826 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1508 29),Z6462,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7707 u28 28),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,Z5297,Z1108,Z1108⟩,⟨Z1824,(R Z6842 u98 98),Z1824,Z1824⟩,(R u49 Z2588 49)⟩,⟨⟨(R Z294 u72 72),(R (R Z4000 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u56 Z1208 56),Z5667,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2001,Z7307,Z2001,Z2001⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z524,(R (R Z4761 u8 8) u72 72),Z524,Z524⟩,⟨Z1394,Z6186,Z1394,Z1394⟩,⟨Z2236,Z7559,Z2236,Z2236⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4849 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1565 29),(R Z6538 u98 98),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2396 45),(R (R Z7748 u44 44) u98 98),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3765,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1134,(R (R Z5355 u84 84) u103 103),Z1134,Z1134⟩,⟨(R Z1865 u98 98),Z6953,(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z340,(R (R Z4029 u8 8) u72 72),Z340,Z340⟩,⟨(R u29 Z1267 29),Z5954,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z7370 u44 44),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R Z563 u76 76),(R (R Z4783 u8 8) u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z6266 u44 44),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2299 45),(R Z7616 u44 44),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3245 128)⟩,⟨⟨Z928,(R (R Z4871 u8 8) u72 72),Z928,Z928⟩,⟨(R (R Z1627 u16 16) u28 28),Z6606,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u128 Z2467 128),Z7806,(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3538⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3854,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1160,Z5438,Z1160,Z1160⟩,⟨Z1931,(R Z7085 u98 98),Z1931,Z1931⟩,(R u113 Z2726 113)⟩,⟨⟨Z455,(R Z4265 u84 84),Z455,Z455⟩,⟨Z1336,Z6022,Z1336,Z1336⟩,⟨(R Z2159 u44 44),Z7508,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u126 Z2990 126)⟩,⟨⟨Z688,(R (R Z4804 u8 8) u72 72),Z688,Z688⟩,⟨(R u93 Z1484 93),Z6390,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),(R Z7653 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3333⟩,⟨⟨Z980,(R Z5081 u84 84),Z980,Z980⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6683,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,(R u113 Z2510 113),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z986 u84 84),(R Z5107 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6768 u28 28),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2515 113)⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3861,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1170,(R Z5473 u103 103),Z1170,Z1170⟩,⟨Z1945,Z7090,Z1945,Z1945⟩,(R u56 Z2746 56)⟩,⟨⟨Z466,Z4334,Z466,Z466⟩,⟨Z1344,Z6050,Z1344,Z1344⟩,⟨Z2178,(R (R Z7515 u28 28) u44 44),Z2178,Z2178⟩,(R u60 Z3002 60)⟩,⟨⟨(R Z695 u16 16),(R (R Z4812 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1490 93),Z6414,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R Z7669 u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1057 29),(R Z5207 u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1801,Z6823,Z1801,Z1801⟩,(R u113 Z2550 113)⟩,⟨⟨(R Z268 u8 8),(R (R Z3980 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1193,(R Z5551 u103 103),Z1193,Z1193⟩,⟨Z1985,Z7207,Z1985,Z1985⟩,(R u56 Z2793 56)⟩,⟨⟨(R Z507 u76 76),Z4672,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1381 u28 28),Z6122,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2217,Z7540,Z2217,Z2217⟩,(R Z3046 u124 124)⟩,⟨⟨(R u80 Z759 80),(R (R Z4832 u8 8) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1531 93),Z6482,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7713 u28 28) u44 44),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1117,(R (R Z5319 u84 84) u103 103),Z1117,Z1117⟩,⟨Z1834,Z6857,Z1834,Z1834⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z299 u72 72),(R (R Z4008 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u56 Z1219 56),Z5718,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2033 56),(R Z7313 u44 44),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u56 Z2846 56)⟩,⟨⟨Z550,(R (R Z4769 u8 8) u72 72),Z550,Z550⟩,⟨Z1402,(R Z6206 u44 44),Z1402,Z1402⟩,⟨Z2241,(R Z7580 u28 28),Z2241,Z2241⟩,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4854 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),(R Z6562 u98 98),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2420 109),Z7772,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3803,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,(R Z5373 u84 84),Z1140,Z1140⟩,⟨(R Z1870 u98 98),(R Z6986 u28 28),(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4047 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),Z5978,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2110 109),(R Z7491 u98 98),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R Z4789 u8 8) u72 72) u84 84),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1468 29),Z6354,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2304 45),(R (R Z7636 u28 28) u44 44),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u128 Z3300 128)⟩,⟨⟨(R Z933 u84 84),(R (R (R Z4882 u8 8) u72 72) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z6630 u44 44),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z7825 u44 44),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z993,Z5137,Z993,Z993⟩,⟨Z1733,(R Z6799 u44 44),Z1733,Z1733⟩,(R u113 Z2519 113)⟩,⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1175,(R Z5483 u103 103),Z1175,Z1175⟩,⟨Z1953,Z7110,Z1953,Z1953⟩,(R u126 Z2768 126)⟩,⟨⟨(R u12 Z474 12),Z4368,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1348,Z6066,Z1348,Z1348⟩,⟨(R Z2187 u98 98),(R Z7523 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u60 Z3007 60)⟩,⟨⟨(R u80 Z711 80),(R (R Z4816 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1496 93),Z6430,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),(R (R Z7689 u28 28) u98 98),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),(R Z5227 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1814 u103 103),(R (R Z6832 u28 28) u44 44),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2557 113)⟩,⟨⟨Z281,(R (R (R Z3986 u8 8) u72 72) u84 84),Z281,Z281⟩,⟨Z1198,Z5591,Z1198,Z1198⟩,⟨Z1990,(R Z7231 u44 44),Z1990,Z1990⟩,(R u56 Z2797 56)⟩,⟨⟨Z512,(R (R Z4754 u8 8) u72 72),Z512,Z512⟩,⟨(R Z1385 u28 28),Z6138,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2221,Z7544,Z2221,Z2221⟩,(R Z3050 u124 124)⟩,⟨⟨(R u80 Z813 80),(R (R Z4839 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6502 u28 28),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2383 45),(R Z7733 u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1122,(R Z5330 u84 84),Z1122,Z1122⟩,⟨Z1851,Z6887,Z1851,Z1851⟩,(R u113 Z2614 113)⟩,⟨⟨Z319,(R (R Z4016 u8 8) u72 72),Z319,Z319⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5790 u103 103),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u56 Z2042 56),(R Z7332 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u56 Z2853 56)⟩,⟨⟨Z556,(R (R Z4773 u8 8) u72 72),Z556,Z556⟩,⟨Z1407,Z6238,Z1407,Z1407⟩,⟨Z2279,(R (R Z7590 u44 44) u98 98),Z2279,Z2279⟩,(R Z3233 u64 64)⟩,⟨⟨Z883,(R (R Z4861 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1590 93),Z6582,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,Z7789,Z2435,Z2435⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1145,(R Z5402 u84 84),Z1145,Z1145⟩,⟨(R u45 Z1885 45),Z7010,(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u1 Z408 1),Z4187,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1316,Z5994,Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z7495,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z2950 60)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4793 u8 8) u72 72) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1472 29),Z6366,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2309 45),(R Z7640 u28 28),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3318⟩,⟨⟨Z953,(R (R Z4889 u8 8) u72 72),Z953,Z953⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6658,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R u49 Z2498 49),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1001,(R Z5193 u84 84),Z1001,Z1001⟩,⟨Z1737,Z6810,Z1737,Z1737⟩,(R u49 Z2525 49)⟩,⟨⟨(R u65 Z233 65),Z3881,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1180,Z5512,Z1180,Z1180⟩,⟨(R Z1972 u98 98),Z7148,(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u126 Z2778 126)⟩,⟨⟨Z491,Z4474,Z491,Z491⟩,⟨Z1354,Z6082,Z1354,Z1354⟩,⟨Z2204,Z7531,Z2204,Z2204⟩,Z3025⟩,⟨⟨Z724,(R (R Z4820 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1503 29),(R Z6450 u28 28),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2338 45),(R (R Z7698 u28 28) u44 44),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,(R Z5277 u103 103),Z1095,Z1095⟩,⟨Z1819,(R Z6839 u98 98),Z1819,Z1819⟩,(R u49 Z2578 49)⟩,⟨⟨Z291,(R (R Z3992 u8 8) u72 72),Z291,Z291⟩,⟨Z1203,Z5619,Z1203,Z1203⟩,⟨Z1998,(R Z7244 u28 28),Z1998,Z1998⟩,Z2831⟩,⟨⟨(R u12 Z518 12),(R (R Z4758 u8 8) u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1391,Z6154,Z1391,Z1391⟩,⟨Z2225,(R Z7550 u44 44),Z2225,Z2225⟩,(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4843 u8 8) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1556 29),(R Z6518 u28 28),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2393 45),(R Z7742 u98 98),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1131,(R Z5343 u84 84),Z1131,Z1131⟩,⟨Z1861,Z6950,Z1861,Z1861⟩,Z2628⟩,⟨⟨(R Z323 u8 8),(R (R Z4024 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5935,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z2067,(R Z7347 u28 28),Z2067,Z2067⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨(R Z560 u76 76),(R (R Z4777 u8 8) u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1411,(R Z6254 u98 98),Z1411,Z1411⟩,⟨(R (R Z2294 u76 76) u124 124),Z7606,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u128 Z3242 128)⟩,⟨⟨Z908,(R (R (R Z4868 u8 8) u72 72) u103 103),Z908,Z908⟩,⟨(R u93 Z1594 93),(R Z6601 u44 44),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7800 u44 44),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3528⟩⟩,⟨⟨⟨Z141,Z3842,Z141,Z141⟩,⟨Z1154,Z5430,Z1154,Z1154⟩,⟨(R Z1920 u103 103),Z7082,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z440 65),Z4252,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1330 u28 28),Z6010,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2154,Z7504,Z2154,Z2154⟩,(R u126 Z2978 126)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4800 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1476 29),Z6378,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2314 109),(R (R Z7645 u44 44) u98 98),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3325⟩,⟨⟨Z960,(R Z5074 u84 84),Z960,Z960⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6678,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,(R u113 Z2507 113),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1011 u28 28),(R Z5199 u84 84),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1789,(R Z6819 u98 98),Z1789,Z1789⟩,(R u49 Z2530 49)⟩,⟨⟨Z255,Z3885,Z255,Z255⟩,⟨Z1186,(R Z5534 u103 103),Z1186,Z1186⟩,⟨(R Z1976 u98 98),Z7202,(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z2787⟩,⟨⟨Z503,Z4553,Z503,Z503⟩,⟨Z1358,Z6102,Z1358,Z1358⟩,⟨(R Z2212 u44 44),Z7535,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3042⟩,⟨⟨(R Z748 u16 16),(R (R Z4827 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1527 93),(R Z6466 u44 44),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),(R Z7708 u28 28),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1111,Z5302,Z1111,Z1111⟩,⟨Z1825,Z6848,Z1825,Z1825⟩,(R u49 Z2589 49)⟩,⟨⟨(R Z295 u72 72),(R (R Z4002 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u56 Z1210 56),Z5671,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2002,Z7308,Z2002,Z2002⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨Z525,(R (R Z4762 u8 8) u72 72),Z525,Z525⟩,⟨Z1395,(R Z6190 u28 28),Z1395,Z1395⟩,⟨Z2237,(R Z7567 u28 28),Z2237,Z2237⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4850 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),(R (R Z6542 u44 44) u98 98),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2397 45),(R (R Z7750 u44 44) u98 98),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1135,(R Z5356 u84 84),Z1135,Z1135⟩,⟨(R Z1866 u98 98),Z6955,(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨Z343,(R (R Z4031 u8 8) u72 72),Z343,Z343⟩,⟨(R u93 Z1281 93),Z5958,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z7378 u44 44),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z2893⟩,⟨⟨Z564,(R (R (R Z4784 u8 8) u72 72) u84 84),Z564,Z564⟩,⟨(R (R Z1462 u76 76) u124 124),Z6270,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2300 45),Z7625,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 Z3246 128)⟩,⟨⟨Z929,(R (R Z4875 u8 8) u72 72),Z929,Z929⟩,⟨(R (R Z1628 u28 28) u64 64),Z6610,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z7810,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3540⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3856,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1161,(R Z5446 u103 103),Z1161,Z1161⟩,⟨Z1936,Z7086,Z1936,Z1936⟩,(R Z2731 u125 125)⟩,⟨⟨Z459,(R Z4280 u84 84),Z459,Z459⟩,⟨Z1337,Z6030,Z1337,Z1337⟩,⟨(R Z2160 u44 44),Z7510,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u126 Z2991 126)⟩,⟨⟨Z689,(R (R (R Z4805 u8 8) u72 72) u103 103),Z689,Z689⟩,⟨(R u93 Z1485 93),Z6394,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z7654,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3335⟩,⟨⟨Z981,(R Z5083 u84 84),Z981,Z981⟩,⟨(R u128 (R u80 Z1652 80) 128),Z6690,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,(R u113 Z2511 113),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z988,Z5114,Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6794,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2516 113)⟩,⟨⟨Z194,Z3862,Z194,Z194⟩,⟨Z1171,Z5474,Z1171,Z1171⟩,⟨Z1947,Z7091,Z1947,Z1947⟩,(R u56 Z2747 56)⟩,⟨⟨(R u12 Z471 12),Z4336,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1345,Z6054,Z1345,Z1345⟩,⟨(R Z2183 u98 98),(R Z7516 u28 28),(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R u60 Z3003 60)⟩,⟨⟨(R u80 Z708 80),(R (R Z4813 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1491 93),Z6418,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7671 u44 44),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3353⟩⟩,⟨⟨⟨Z35,Z3680,Z35,Z35⟩,⟨Z1065,Z5213,Z1065,Z1065⟩,⟨Z1811,(R (R Z6829 u28 28) u98 98),Z1811,Z1811⟩,(R u113 Z2552 113)⟩,⟨⟨(R Z269 u8 8),(R (R Z3982 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1195,(R Z5560 u103 103),Z1195,Z1195⟩,⟨Z1986,(R Z7208 u44 44),Z1986,Z1986⟩,(R u56 Z2794 56)⟩,⟨⟨(R Z508 u76 76),(R (R Z4751 u8 8) u72 72),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R Z1382 u28 28),(R Z6126 u28 28),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2218,Z7541,Z2218,Z2218⟩,(R Z3047 u124 124)⟩,⟨⟨Z776,(R (R Z4833 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1532 93),Z6486,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2364 109),(R (R Z7716 u28 28) u44 44),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3451⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3739,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1118,(R Z5322 u84 84),Z1118,Z1118⟩,⟨Z1837,(R Z6863 u44 44),Z1837,Z1837⟩,(R u113 Z2605 113)⟩,⟨⟨Z300,(R (R Z4012 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1222 u8 8),(R Z5731 u103 103),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2035,Z7314,Z2035,Z2035⟩,(R u56 Z2847 56)⟩,⟨⟨Z551,(R (R Z4770 u8 8) u72 72),Z551,Z551⟩,⟨Z1404,Z6210,Z1404,Z1404⟩,⟨Z2269,(R (R Z7581 u28 28) u44 44),Z2269,Z2269⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4858 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z6570,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),Z7774,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3806,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1142,(R Z5381 u84 84),Z1142,Z1142⟩,⟨Z1871,(R Z6987 u28 28),Z1871,Z1871⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4048 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1304,Z5982,Z1304,Z1304⟩,⟨(R u109 Z2115 109),Z7492,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2942 u125 125)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R Z4790 u8 8) u72 72) u84 84),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1469 29),(R Z6358 u28 28),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2305 45),(R Z7637 u28 28),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨Z934,(R (R Z4883 u8 8) u72 72),Z934,Z934⟩,⟨Z1637,(R Z6634 u44 44),Z1637,Z1637⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7835,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z995,Z5148,Z995,Z995⟩,⟨Z1734,Z6800,Z1734,Z1734⟩,(R u113 Z2521 113)⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1177,(R Z5487 u103 103),Z1177,Z1177⟩,⟨Z1954,(R (R Z7130 u44 44) u98 98),Z1954,Z1954⟩,(R u126 Z2769 126)⟩,⟨⟨(R u12 Z475 12),Z4388,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1349,Z6070,Z1349,Z1349⟩,⟨(R Z2188 u98 98),(R (R Z7524 u44 44) u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u80 Z712 80),(R (R Z4817 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6434,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2333 45),(R (R (R Z7690 u28 28) u44 44) u98 98),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),(R Z5250 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1815,(R Z6833 u28 28),Z1815,Z1815⟩,Z2575⟩,⟨⟨Z282,(R (R (R Z3988 u8 8) u72 72) u84 84),Z282,Z282⟩,⟨Z1199,Z5608,Z1199,Z1199⟩,⟨Z1994,(R Z7240 u28 28),Z1994,Z1994⟩,Z2803⟩,⟨⟨(R u12 Z513 12),(R (R Z4755 u8 8) u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1388,(R Z6142 u44 44),Z1388,Z1388⟩,⟨Z2222,(R Z7546 u44 44),Z2222,Z2222⟩,(R u60 Z3054 60)⟩,⟨⟨(R u80 Z819 80),(R (R Z4840 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z6506 u28 28) u44 44),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2384 45),(R (R Z7734 u44 44) u98 98),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1124,(R (R Z5332 u84 84) u103 103),Z1124,Z1124⟩,⟨Z1852,Z6946,Z1852,Z1852⟩,(R u113 Z2615 113)⟩,⟨⟨Z320,(R (R (R Z4019 u8 8) u72 72) u103 103),Z320,Z320⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z5822 u103 103),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u56 Z2044 56),(R Z7336 u44 44),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u56 Z2856 56)⟩,⟨⟨Z557,(R (R Z4774 u8 8) u72 72),Z557,Z557⟩,⟨Z1408,Z6242,Z1408,Z1408⟩,⟨(R Z2289 u124 124),(R Z7598 u44 44),(R Z2289 u124 124),(R Z2289 u124 124)⟩,(R Z3234 u64 64)⟩,⟨⟨Z894,(R (R Z4862 u8 8) u72 72),Z894,Z894⟩,⟨(R u93 Z1591 93),Z6586,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7797 u44 44),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3828,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1146,(R Z5407 u84 84),Z1146,Z1146⟩,⟨(R u45 Z1886 45),Z7029,(R u45 Z1886 45),(R u45 Z1886 45)⟩,Z2705⟩,⟨⟨(R u1 Z414 1),Z4194,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1327,Z5998,Z1327,Z1327⟩,⟨Z2133,Z7497,Z2133,Z2133⟩,(R u60 Z2961 60)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z4794 u8 8) u72 72) u84 84),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1473 29),Z6367,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2310 45),(R Z7641 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3319⟩,⟨⟨Z954,(R (R Z4893 u8 8) u72 72),Z954,Z954⟩,⟨Z1643,Z6662,Z1643,Z1643⟩,(R u49 Z2503 49),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1002,(R Z5196 u84 84),Z1002,Z1002⟩,⟨Z1765,(R Z6811 u44 44),Z1765,Z1765⟩,(R u49 Z2526 49)⟩,⟨⟨(R u65 Z239 65),Z3882,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1181,Z5525,Z1181,Z1181⟩,⟨(R Z1973 u98 98),(R Z7152 u44 44),(R Z1973 u98 98),(R Z1973 u98 98)⟩,Z2779⟩,⟨⟨Z492,(R Z4484 u103 103),Z492,Z492⟩,⟨Z1355,Z6086,Z1355,Z1355⟩,⟨Z2209,(R Z7532 u44 44),Z2209,Z2209⟩,Z3037⟩,⟨⟨(R Z745 u16 16),(R (R Z4821 u8 8) u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1505 29),(R Z6454 u98 98),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),(R (R Z7705 u28 28) u44 44),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1101,(R Z5286 u103 103),Z1101,Z1101⟩,⟨Z1821,(R Z6840 u98 98),Z1821,Z1821⟩,(R u49 Z2579 49)⟩,⟨⟨Z292,(R (R Z3994 u8 8) u72 72),Z292,Z292⟩,⟨(R u56 Z1205 56),Z5653,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1999,(R Z7274 u44 44),Z1999,Z1999⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨(R u12 Z519 12),(R (R Z4759 u8 8) u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1392,Z6162,Z1392,Z1392⟩,⟨Z2230,Z7552,Z2230,Z2230⟩,(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4844 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1557 29),(R Z6526 u28 28),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),(R Z7744 u98 98),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1132,(R Z5347 u84 84),Z1132,Z1132⟩,⟨Z1862,Z6951,Z1862,Z1862⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨(R Z325 u8 8),(R (R Z4027 u8 8) u72 72),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1254,Z5939,Z1254,Z1254⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7348 u28 28),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R Z561 u76 76),(R (R Z4778 u8 8) u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1412,Z6258,Z1412,Z1412⟩,⟨(R u45 Z2297 45),Z7610,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u128 Z3243 128)⟩,⟨⟨Z926,(R (R Z4869 u8 8) u72 72),Z926,Z926⟩,⟨(R u93 Z1595 93),(R Z6602 u44 44),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z7801 u44 44),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3531⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3843,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1155,Z5434,Z1155,Z1155⟩,⟨Z1924,Z7083,Z1924,Z1924⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z446 65),(R Z4257 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1333 u28 28),Z6014,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2156,(R Z7505 u44 44),Z2156,Z2156⟩,(R u126 Z2979 126)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4801 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1477 29),Z6382,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),(R Z7646 u98 98),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3327⟩,⟨⟨Z962,(R Z5076 u84 84),Z962,Z962⟩,⟨(R u80 Z1649 80),Z6681,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u113 Z2508 113),Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,(R (R Z5200 u84 84) u103 103),Z1042,Z1042⟩,⟨Z1791,Z6820,Z1791,Z1791⟩,(R u49 Z2531 49)⟩,⟨⟨Z264,Z3886,Z264,Z264⟩,⟨Z1187,(R Z5543 u103 103),Z1187,Z1187⟩,⟨Z1981,Z7203,Z1981,Z1981⟩,(R u56 Z2789 56)⟩,⟨⟨Z504,Z4556,Z504,Z504⟩,⟨Z1359,Z6106,Z1359,Z1359⟩,⟨(R Z2213 u44 44),Z7536,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3043⟩,⟨⟨(R u80 Z755 80),(R (R Z4829 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1528 93),Z6470,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),(R Z7709 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1112,(R Z5313 u84 84),Z1112,Z1112⟩,⟨Z1828,(R Z6849 u44 44),Z1828,Z1828⟩,(R u49 Z2591 49)⟩,⟨⟨(R Z296 u72 72),(R (R Z4005 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1212,(R Z5680 u103 103),Z1212,Z1212⟩,⟨Z2003,(R Z7309 u28 28),Z2003,Z2003⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨Z528,(R (R Z4763 u8 8) u72 72),Z528,Z528⟩,⟨Z1396,(R Z6194 u98 98),Z1396,Z1396⟩,⟨Z2238,Z7570,Z2238,Z2238⟩,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),(R Z6546 u98 98),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),(R Z7761 u98 98),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1136,(R Z5362 u84 84),Z1136,Z1136⟩,⟨(R Z1867 u98 98),(R Z6971 u28 28),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R Z347 u72 72),(R (R Z4032 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1286 93),Z5962,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2082 u72 72) u120 120),Z7390,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u12 Z567 12),(R (R (R Z4785 u8 8) u72 72) u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z6274,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2301 45),(R (R Z7633 u28 28) u98 98),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z930 u84 84),(R (R (R Z4876 u8 8) u72 72) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6614,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u128 Z2473 128),Z7812,(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3547⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3858,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1165,Z5455,Z1165,Z1165⟩,⟨Z1937,Z7087,Z1937,Z1937⟩,Z2734⟩,⟨⟨(R u12 Z460 12),(R (R Z4284 u84 84) u103 103),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1341,Z6034,Z1341,Z1341⟩,⟨(R Z2162 u44 44),(R (R Z7512 u28 28) u98 98),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z2992⟩,⟨⟨(R Z692 u16 16),(R (R Z4806 u8 8) u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1486 93),Z6402,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),(R Z7660 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3339⟩,⟨⟨(R Z983 u84 84),(R Z5087 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6694,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2512 113),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z990,Z5128,Z990,Z990⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6795 u28 28),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2517 113)⟩,⟨⟨(R u1 Z195 1),Z3863,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1172,Z5475,Z1172,Z1172⟩,⟨Z1948,Z7093,Z1948,Z1948⟩,(R u56 Z2750 56)⟩,⟨⟨(R u12 Z472 12),(R Z4338 u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1346,(R Z6058 u28 28),Z1346,Z1346⟩,⟨(R Z2184 u98 98),(R Z7517 u28 28),(R Z2184 u98 98),(R Z2184 u98 98)⟩,(R u60 Z3005 60)⟩,⟨⟨(R u80 Z709 80),(R (R Z4814 u8 8) u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1493 93),(R Z6422 u44 44),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z7680,Z2329,Z2329⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),Z5221,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1812 u103 103),(R Z6830 u28 28),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z270 u8 8),(R (R Z3983 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1196,(R Z5565 u103 103),Z1196,Z1196⟩,⟨Z1987,Z7209,Z1987,Z1987⟩,(R u56 Z2795 56)⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4752 u8 8) u72 72) u84 84),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1383 u28 28),(R Z6130 u98 98),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2219,Z7542,Z2219,Z2219⟩,(R Z3048 u124 124)⟩,⟨⟨(R u80 Z806 80),(R (R Z4837 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z6494 u28 28) u98 98),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z7719 u28 28),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3452⟩⟩,⟨⟨⟨Z88,Z3741,Z88,Z88⟩,⟨Z1119,(R Z5326 u84 84),Z1119,Z1119⟩,⟨Z1849,(R Z6865 u44 44),Z1849,Z1849⟩,(R u113 Z2612 113)⟩,⟨⟨Z315,(R (R Z4014 u8 8) u72 72),Z315,Z315⟩,⟨Z1229,Z5774,Z1229,Z1229⟩,⟨(R u56 Z2036 56),(R Z7321 u28 28),(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u56 Z2850 56)⟩,⟨⟨Z554,(R (R Z4771 u8 8) u72 72),Z554,Z554⟩,⟨Z1405,Z6214,Z1405,Z1405⟩,⟨Z2270,(R Z7582 u28 28),Z2270,Z2270⟩,Z3211⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4859 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),(R Z6574 u44 44),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2424 109),(R Z7776 u44 44),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1143,(R (R Z5396 u84 84) u103 103),Z1143,Z1143⟩,⟨(R u45 Z1873 45),(R Z6988 u28 28),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨(R Z352 u103 103),Z4147,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1307,(R Z5986 u28 28),Z1307,Z1307⟩,⟨(R u109 Z2116 109),Z7493,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2946⟩,⟨⟨Z618,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z618,Z618⟩,⟨(R u29 Z1470 29),(R Z6362 u98 98),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2306 45),(R Z7638 u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z936,(R (R Z4884 u8 8) u72 72),Z936,Z936⟩,⟨(R u128 Z1639 128),(R Z6638 u44 44),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u49 Z2490 49),Z7844,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z996,Z5158,Z996,Z996⟩,⟨Z1735,Z6806,Z1735,Z1735⟩,Z2522⟩,⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1178,Z5489,Z1178,Z1178⟩,⟨Z1966,(R Z7138 u44 44),Z1966,Z1966⟩,Z2770⟩,⟨⟨Z478,(R Z4391 u103 103),Z478,Z478⟩,⟨Z1350,(R Z6074 u44 44),Z1350,Z1350⟩,⟨Z2189,(R Z7525 u98 98),Z2189,Z2189⟩,Z3015⟩,⟨⟨Z715,(R (R (R Z4818 u8 8) u72 72) u103 103),Z715,Z715⟩,⟨(R u29 Z1501 29),Z6438,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),(R (R Z7691 u28 28) u98 98),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3715,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),Z5257,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),(R Z6834 u28 28),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u49 Z2576 49)⟩,⟨⟨Z283,(R (R Z3990 u8 8) u72 72),Z283,Z283⟩,⟨Z1200,(R Z5617 u103 103),Z1200,Z1200⟩,⟨Z1995,(R (R Z7241 u28 28) u44 44),Z1995,Z1995⟩,Z2807⟩,⟨⟨(R u12 Z516 12),(R (R Z4756 u8 8) u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1389,Z6146,Z1389,Z1389⟩,⟨Z2223,(R Z7547 u44 44),Z2223,Z2223⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1554 29),(R Z6510 u28 28),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),(R Z7735 u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1125,(R Z5333 u84 84),Z1125,Z1125⟩,⟨Z1853,Z6947,Z1853,Z1853⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z321 u8 8),(R (R (R Z4020 u8 8) u72 72) u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5879,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u56 Z2047 56),(R Z7345 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u56 Z2859 56)⟩,⟨⟨Z558,(R (R Z4775 u8 8) u72 72),Z558,Z558⟩,⟨Z1409,Z6246,Z1409,Z1409⟩,⟨(R (R Z2291 u76 76) u124 124),Z7599,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R Z3235 u64 64)⟩,⟨⟨Z906,(R (R Z4863 u8 8) u72 72),Z906,Z906⟩,⟨(R u93 Z1592 93),Z6590,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7798 u44 44),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1147,(R Z5423 u103 103),Z1147,Z1147⟩,⟨(R u109 Z1905 109),Z7039,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u1 Z415 1),Z4196,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1328 u28 28),(R Z6002 u44 44),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2136,(R Z7501 u28 28),Z2136,Z2136⟩,(R u60 Z2962 60)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4798 u8 8) u72 72) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1474 29),Z6370,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2312 45),(R Z7643 u98 98),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3320⟩,⟨⟨Z957,(R (R Z4897 u8 8) u72 72),Z957,Z957⟩,⟨(R u80 Z1644 80),Z6666,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u49 Z2505 49),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,(R Z5197 u84 84),Z1005,Z1005⟩,⟨Z1770,Z6812,Z1770,Z1770⟩,(R u49 Z2528 49)⟩,⟨⟨Z244,Z3883,Z244,Z244⟩,⟨Z1183,Z5526,Z1183,Z1183⟩,⟨Z1974,(R Z7154 u44 44),Z1974,Z1974⟩,(R u126 Z2780 126)⟩,⟨⟨Z495,Z4488,Z495,Z495⟩,⟨Z1356,Z6090,Z1356,Z1356⟩,⟨(R Z2210 u44 44),Z7533,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3038⟩,⟨⟨(R Z746 u16 16),(R (R Z4825 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1506 29),Z6458,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),(R Z7706 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1107,(R Z5291 u103 103),Z1107,Z1107⟩,⟨Z1822,(R (R Z6841 u44 44) u98 98),Z1822,Z1822⟩,(R u49 Z2587 49)⟩,⟨⟨Z293,(R (R Z3996 u8 8) u72 72),Z293,Z293⟩,⟨Z1206,Z5666,Z1206,Z1206⟩,⟨Z2000,Z7285,Z2000,Z2000⟩,(R Z2835 u120 120)⟩,⟨⟨(R u12 Z522 12),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1393,Z6182,Z1393,Z1393⟩,⟨Z2235,Z7555,Z2235,Z2235⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4848 u8 8) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1564 29),(R Z6534 u98 98),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),(R Z7746 u98 98),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3764,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1133,(R Z5353 u84 84),Z1133,Z1133⟩,⟨Z1864,(R Z6952 u44 44),Z1864,Z1864⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z326,(R (R Z4028 u8 8) u72 72),Z326,Z326⟩,⟨(R u29 Z1255 29),Z5947,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z7351 u28 28),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R Z562 u76 76),(R (R Z4779 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1440,Z6262,Z1440,Z1440⟩,⟨(R u45 Z2298 45),(R Z7612 u44 44),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u128 Z3244 128)⟩,⟨⟨Z927,(R (R Z4870 u8 8) u72 72),Z927,Z927⟩,⟨Z1606,(R Z6603 u44 44),Z1606,Z1606⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z7804,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3536⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3847,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1158,Z5436,Z1158,Z1158⟩,⟨Z1925,(R Z7084 u28 28),Z1925,Z1925⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z447 65),(R Z4260 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,Z6018,Z1335,Z1335⟩,⟨(R Z2158 u44 44),Z7506,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u126 Z2989 126)⟩,⟨⟨Z671,(R (R Z4802 u8 8) u72 72),Z671,Z671⟩,⟨(R u29 Z1483 29),Z6386,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),Z7652,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3328⟩,⟨⟨Z979,(R Z5079 u84 84),Z979,Z979⟩,⟨(R u128 Z1650 128),Z6682,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u113 Z2509 113),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),(R Z5201 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1799,Z6821,Z1799,Z1799⟩,(R u49 Z2532 49)⟩,⟨⟨Z265,(R (R Z3978 u8 8) u72 72),Z265,Z265⟩,⟨Z1190,Z5546,Z1190,Z1190⟩,⟨Z1983,(R Z7204 u28 28),Z1983,Z1983⟩,(R u56 Z2790 56)⟩,⟨⟨Z505,(R Z4592 u103 103),Z505,Z505⟩,⟨Z1360,Z6114,Z1360,Z1360⟩,⟨(R Z2214 u44 44),Z7537,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3044⟩,⟨⟨(R u80 Z756 80),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1529 93),Z6474,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7710 u28 28),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R Z5315 u84 84),Z1114,Z1114⟩,⟨Z1830,Z6850,Z1830,Z1830⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z297 u72 72),(R (R Z4006 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u56 Z1214 56),(R Z5686 u103 103),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2030,Z7311,Z2030,Z2030⟩,(R u56 Z2841 56)⟩,⟨⟨Z531,(R (R Z4767 u8 8) u72 72),Z531,Z531⟩,⟨Z1400,Z6198,Z1400,Z1400⟩,⟨Z2239,(R Z7571 u44 44),Z2239,Z2239⟩,(R u128 (R u126 Z3197 126) 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4852 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),(R Z6550 u98 98),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),(R Z7769 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1137,(R Z5364 u84 84),Z1137,Z1137⟩,⟨(R Z1868 u98 98),Z6974,(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4045 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),Z5966,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z7489,Z2083,Z2083⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R Z4787 u8 8) u72 72) u84 84),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z6278,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2302 45),(R Z7634 u28 28),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R Z931 u84 84),(R (R (R Z4877 u8 8) u72 72) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6618,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u128 Z2478 128),(R Z7818 u44 44),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3859,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1167,Z5464,Z1167,Z1167⟩,⟨Z1940,(R Z7088 u44 44),Z1940,Z1940⟩,(R u56 Z2737 56)⟩,⟨⟨(R u12 Z462 12),Z4314,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1342,Z6038,Z1342,Z1342⟩,⟨Z2165,(R Z7513 u28 28),Z2165,Z2165⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z693 u16 16),(R (R Z4807 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1487 93),(R Z6406 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z7663,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3341⟩,⟨⟨(R Z984 u84 84),Z5093,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6737 u28 28),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2513 113),Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30576 ok30576)
