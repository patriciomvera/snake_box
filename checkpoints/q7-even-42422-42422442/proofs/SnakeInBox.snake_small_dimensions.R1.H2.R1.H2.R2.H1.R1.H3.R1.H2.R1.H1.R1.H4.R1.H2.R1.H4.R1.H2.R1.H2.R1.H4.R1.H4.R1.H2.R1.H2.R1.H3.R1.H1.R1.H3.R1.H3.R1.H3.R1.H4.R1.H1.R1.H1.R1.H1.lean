import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s25637 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277175) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 1008922871206674460) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443753096) (lf 9298167919530025418806) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040960235)) (node (node (lf 80396297311661228071944203) (lf 864783498371137576) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 864788446912544936) (lf 9297942731852075089960) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12544308434414017740820) (lf 9298240000213807661152) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16443662515)) (node (node (lf 116558232961156) (lf 1135017065582231619) (lf 116558232961156) (lf 116558232961156)) (node (lf 499763) (lf 7822284272944942678060) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 118759604994062) (lf 1810635) (lf 1810635)) (lf 16980517057)) (node (node (lf 88255274414894044227608610) (lf 864785690750451740) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 46734412161093) (lf 7379517383576880857140) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 127555698294888) (lf 1925315) (lf 1925315)) (lf 3522871))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 7084324430306089467934) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 963875879145553984) (lf 114912724082885) (lf 114912724082885)) (lf 110016824868412175078228012)) (node (node (lf 5167751181) (lf 1008900880973791267) (lf 5167751181) (lf 5167751181)) (node (lf 11363464594523139899412) (lf 9298023796645367906344) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8117540287063797563540) (lf 936825697433911304) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139104664576181)) (node (node (lf 118209782210711) (lf 1135019269370642508) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 9298077842039919706156) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 1098997066267262996) (lf 6241820701) (lf 6241820701)) (lf 3522827)) (node (node (lf 30239321546759) (lf 1080959575597105180) (lf 30239321546759) (lf 30239321546759)) (node (lf 8412670172895966150788) (lf 8855337974269622157364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 135254427172982) (lf 16443580645) (lf 16443580645)) (lf 3342661))) (node (node (node (lf 13221798021) (lf 109964249595932) (lf 13221798021) (lf 13221798021)) (node (lf 61026049777679) (lf 7084369466302363254814) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 1135017065582280776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1957999)) (node (node (lf 5301985295) (lf 918833285130780707) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 8855392010868080934952) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 114361558433800) (lf 135804250415303) (lf 135804250415303)) (lf 16577880247)) (node (node (lf 1269907) (lf 1080981565829988387) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 7379508373079091216430) (lf 12953575607) (lf 12953575607)) (node (lf 6375989279) (lf 101166882258980) (lf 6375989279) (lf 6375989279)) (lf 3473693)) (node (node (lf 8486285992611741450374) (lf 954863182198259740) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 8855401024664405458996) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 1099005864776204392) (lf 16040927463) (lf 16040927463)) (lf 3424597))) (node (node (node (lf 1122313) (lf 138546787147804) (lf 1122313) (lf 1122313)) (node (lf 7010555477762724118670) (lf 9298077834343338311710) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131956429430984) (lf 8855446073854818779212) (lf 131956429430984) (lf 131956429430984)) (lf 1657386792662171752)) (node (node (lf 12013723795) (lf 105564055650368) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 7379508371979579588652) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622493385) (lf 118759068106764) (lf 123709622493385) (lf 123709622493385)) (lf 14020088513050675347548)) (node (node (lf 15101075615) (lf 774711497837576220) (lf 15101075615) (lf 15101075615)) (node (lf 21475369020) (lf 9298023799943902789678) (lf 21475369020) (lf 21475369020)) (node (lf 1843421) (lf 114361021808678) (lf 1843421) (lf 1843421)) (lf 3457321)) (node (node (lf 128104447402121) (lf 963880277192015900) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125705) (lf 9298059833138968330294) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129453998121) (lf 135254427435126) (lf 62129453998121) (lf 62129453998121)) (lf 3162467)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 1080981565829988380) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 7822320312737077985344) (lf 15772262603) (lf 15772262603)) (lf 16040943787)) (node (node (lf 11476787339) (lf 954870334661230632) (lf 11476787339) (lf 11476787339)) (node (lf 1080969475564863656) (lf 8264952085320225423400) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 119311307530389) (lf 12349472795) (lf 119311307530389) (lf 119311307530389)) (lf 1108019665060905138)) (node (node (lf 3691175955) (lf 112163272900684) (lf 3691175955) (lf 3691175955)) (node (lf 516147) (lf 7527172396562072010796) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 792723704303091732) (lf 1826971) (lf 1826971)) (lf 3195139)) (node (node (lf 99517413531813) (lf 954857684640038940) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747322053) (lf 9297978767246163886132) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 135252279689334) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522875))) (node (node (node (lf 4630618117) (lf 86865915133980) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 8264916051025648255006) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 8265096213702441074752) (lf 112713566560397) (lf 112713566560397)) (lf 130307900154029)) (node (node (lf 112711552835717) (lf 1080971124496269356) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973740181) (lf 9298059825442386935848) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834291348) (lf 972867688592605192) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 139104664330421)) (node (node (lf 963870386419851410) (lf 117653516173379) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094074909) (lf 1080958476085739564) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 101166882144278) (lf 15101305045) (lf 15101305045)) (lf 3408145)) (node (node (lf 88859811120682653817520134) (lf 900818886352863260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834057990151) (lf 8265060178308352278580) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676933) (lf 114362364133444) (lf 15906676933) (lf 15906676933)) (lf 3342663))) (node (node (node (lf 2617434119) (lf 13086867484) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594852366) (lf 7379562407478526738462) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 61028197523471) (lf 8265105225299742343240) (lf 61028197523471) (lf 61028197523471)) (lf 62129856897071)) (node (node (lf 783713206178758790) (lf 954862082686738484) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11437512784544503578662) (lf 8855446054063609479208) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 118211661586583) (lf 936856483759947784) (lf 118211661586583) (lf 118211661586583)) (lf 16577650871)) (node (node (lf 10478164998020038606868) (lf 1135030262339436640) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292335) (lf 8264952088618760306734) (lf 12819292335) (lf 12819292335)) (node (lf 1827031) (lf 118759068303396) (lf 1827031) (lf 1827031)) (lf 3408159)) (node (node (lf 22542605918217) (lf 1135007169977434140) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 9298239976024551850036) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 118761216049220) (lf 16577847527) (lf 16577847527)) (lf 3539287))) (node (node (node (lf 598025) (lf 864780749256523806) (lf 598025) (lf 598025)) (node (lf 8781505959783715618958) (lf 9298122870339612098590) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839151123) (lf 1080980466318344270) (lf 5839151123) (lf 5839151123)) (lf 132507192107241)) (node (node (lf 1220629) (lf 1080969471201927232) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 8264952087519248678956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866671304) (lf 118759604977676) (lf 123159866671304) (lf 123159866671304)) (lf 16980549869)) (node (node (lf 15033958558) (lf 864783491727163420) (lf 15033958558) (lf 15033958558)) (node (lf 1581241) (lf 9298059828740921819182) (lf 1581241) (lf 1581241)) (node (lf 1843409) (lf 118759605190694) (lf 1843409) (lf 1843409)) (lf 3506477)) (node (node (lf 128105521225897) (lf 112155421147164) (lf 128105521225897) (lf 128105521225897)) (node (lf 114912455598217) (lf 8855355989767643299894) (lf 114912455598217) (lf 114912455598217)) (lf 132506789404841) (lf 3211625)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 1135039055815114780) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 9298059838636526469184) (lf 1679437) (lf 1679437)) (lf 68727060930667)) (node (node (lf 1155085) (lf 864785697394393132) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 7527091329569755938856) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 14496956571) (lf 121510599237781) (lf 121510599237781)) (lf 8389566565)) (node (node (lf 5838659591) (lf 963882476215304259) (lf 5838659591) (lf 5838659591)) (node (lf 94905178124558540946620442) (lf 8265042159511796252716) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 999920077649821850) (lf 1098975076034707476) (lf 999920077649821850) (lf 999920077649821850)) (lf 3326211)) (node (node (lf 125906229469349) (lf 1135001672419213340) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111478853765) (lf 7896071253637961613364) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 14497218736) (lf 7047258181) (lf 7047258181)) (lf 3440961))) (node (node (node (lf 10000343173) (lf 107214061027356) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 7379481342685233922078) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 9298122889031309770816) (lf 121510062301325) (lf 121510062301325)) (lf 139104127590573)) (node (node (lf 112161729912970) (lf 918829986596020270) (lf 112161729912970) (lf 112161729912970)) (node (lf 101716973625493) (lf 8855355982071061905448) (lf 101716973625493) (lf 101716973625493)) (node (lf 12617996332616565440534) (lf 972868788104249352) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 1135041812513849524)) (node (node (lf 153933104447496) (lf 138551552344142) (lf 153933104447496) (lf 153933104447496)) (node (lf 8389107741) (lf 8855392013067104190508) (lf 8389107741) (lf 8389107741)) (node (lf 16980353229) (lf 114361558548502) (lf 16980353229) (lf 16980353229)) (lf 3522833)) (node (node (lf 127005338443943) (lf 963869282075574300) (lf 127005338443943) (lf 127005338443943)) (node (lf 118210990497927) (lf 1008905279020580916) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 129756332228716) (lf 15369543845) (lf 15369543845)) (lf 3457357))) (node (node (node (lf 11208302727) (lf 117653516083228) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221931) (lf 9298023791147809767454) (lf 131403519221931) (lf 131403519221931)) (node (lf 12322920488879339945998) (lf 9298239987019668127816) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 132507192090799)) (node (node (lf 95668115988614) (lf 1135014320561684532) (lf 95668115988614) (lf 95668115988614)) (node (lf 101717107957927) (lf 7379481350381815316524) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 118761215557640) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 206716105818216)) (node (node (lf 10551960965571011592206) (lf 1135039060579942512) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564847) (lf 7527091332868290822190) (lf 1564847) (lf 1564847)) (node (lf 193520556818524) (lf 1107982276363206692) (lf 193520556818524) (lf 193520556818524)) (lf 3260709)) (node (node (lf 1333122667058085896) (lf 954868679756480540) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 114912455614661) (lf 7822284278442500816950) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 1044953873959944260) (lf 16577781927) (lf 16577781927)) (lf 3318163))) (node (node (node (lf 110512261111941) (lf 107212987547678) (lf 110512261111941) (lf 110512261111941)) (node (lf 132503030849709) (lf 6715389554328785485864) (lf 132503030849709) (lf 132503030849709)) (node (lf 16309215443) (lf 1135039055815114830) (lf 16309215443) (lf 16309215443)) (lf 16175177961)) (node (node (lf 3557007381) (lf 918844288233209928) (lf 3557007381) (lf 3557007381)) (node (lf 106115288719541) (lf 7527091331768779194412) (lf 106115288719541) (lf 106115288719541)) (node (lf 778323) (lf 1062963870664851468) (lf 778323) (lf 778323)) (lf 135255903944894)) (node (node (lf 319523) (lf 954855485616750620) (lf 319523) (lf 319523)) (node (lf 581699) (lf 1135002771931119662) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 1044949473900167206) (lf 1990885) (lf 1990885)) (lf 3506479)) (node (node (lf 8560118009301034123428) (lf 1080976068271767580) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119311039013001) (lf 1080963973643878454) (lf 119311039013001) (lf 119311039013001)) (lf 128108474212521) (lf 3375473)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 11068532857727317475340) (lf 8264898036627138740254) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12249052438445024641036) (lf 8265060184905422045248) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 62129722466349)) (node (node (lf 1946263557) (lf 918841537910636588) (lf 1946263557) (lf 1946263557)) (node (lf 16308920467) (lf 7379562412976084877352) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206597) (lf 129754721378412) (lf 134705007206597) (lf 134705007206597)) (lf 7852433461)) (node (node (lf 118208171532435) (lf 1080976068271767619) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466523) (lf 7822338316140471222316) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 936856484565254164) (lf 8389402717) (lf 8389402717)) (lf 3482023)) (node (node (lf 8412490009117514285188) (lf 900815587817930780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172896167502018) (lf 7527172400960118521908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 135253890302070) (lf 7852564549) (lf 7852564549)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 105564055535644) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 810734799580200990) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629901) (lf 7822338331533634011208) (lf 130306960629901) (lf 130306960629901)) (lf 9298240007368016167084)) (node (node (lf 5301723147) (lf 1008901984982138926) (lf 5301723147) (lf 5301723147)) (node (lf 1098979476296319140) (lf 1080956277062484008) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441748167) (lf 118759068073992) (lf 119311441748167) (lf 119311441748167)) (lf 7986798679)) (node (node (lf 237595) (lf 1080980471888609364) (lf 237595) (lf 237595)) (node (lf 4362592287) (lf 9298122878036193493036) (lf 4362592287) (lf 4362592287)) (node (lf 6510338127) (lf 118761215672342) (lf 6510338127) (lf 6510338127)) (lf 3490073)) (node (node (lf 100617059360903) (lf 864791188308672540) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 8265096207105371308084) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927751) (lf 127557845844072) (lf 7449927751) (lf 7449927751)) (lf 3408207))) (node (node (node (lf 13355835527) (lf 123158389325852) (lf 13355835527) (lf 13355835527)) (node (lf 96218744414351) (lf 8855337962174994251806) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353737) (lf 8855392030659290234956) (lf 132506252353737) (lf 132506252353737)) (lf 16040911023)) (node (node (lf 18253725704) (lf 900825483422752832) (lf 18253725704) (lf 18253725704)) (node (lf 135802102669479) (lf 8264925065921484406828) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 8707610877302113878028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1024123)) (node (node (lf 12819095703) (lf 900806791724777500) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028284) (lf 7379562416274619760686) (lf 175926223028284) (lf 175926223028284)) (node (lf 23623114846) (lf 118761215787044) (lf 23623114846) (lf 23623114846)) (lf 3211559)) (node (node (lf 92919941079177) (lf 1135012667535654940) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311039013063) (lf 7822320307239519846454) (lf 119311039013063) (lf 119311039013063)) (node (lf 7584161895) (lf 127557846040680) (lf 7584161895) (lf 7584161895)) (lf 3473761))) (node (node (node (lf 900812293645844612) (lf 1080971123556745246) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 106114751766697) (lf 8855211866882985787432) (lf 106114751766697) (lf 106114751766697)) (node (lf 64327135043605) (lf 9298167936022699835476) (lf 64327135043605) (lf 64327135043605)) (lf 16175145137)) (node (node (lf 46732801187861) (lf 954873085252239432) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565532897460) (lf 8855256905078282829868) (lf 105565532897460) (lf 105565532897460)) (node (lf 614427) (lf 114361021612046) (lf 614427) (lf 614427)) (lf 1974497)) (node (node (lf 1400995) (lf 1134999473395925020) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 9298122879135705120814) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 107764488994884) (lf 1990887) (lf 1990887)) (lf 3359031)) (node (node (lf 1400875) (lf 123151745400860) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 8855392018564662329398) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1049465172316979368) (lf 3506545))))) (node (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 1080980466318344220) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 9298239977124063477814) (lf 1663051) (lf 1663051)) (lf 15906726091)) (node (node (lf 9597722763) (lf 918826688060915747) (lf 9597722763) (lf 9597722763)) (node (lf 1080961229026328744) (lf 7527082322370501181480) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12544308438262509764628) (lf 101165472743432) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16577880275)) (node (node (lf 116560313360530) (lf 1135017070347386952) (lf 116560313360530) (lf 116560313360530)) (node (lf 499755) (lf 7896071249239915102252) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 936856484162600974) (lf 1810587) (lf 1810587)) (lf 138554573062336)) (node (node (lf 88255274378863047984037892) (lf 900814488306286620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 7527091336166825705524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 129754721550444) (lf 1925283) (lf 1925283)) (lf 3359035))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577771) (lf 7379472335485979164702) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323595) (lf 1080969471202017344) (lf 130306155323595) (lf 130306155323595)) (lf 132507057873101)) (node (node (lf 42334217805837) (lf 1008900885470511148) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716799950764785700) (lf 7822320299542938452008) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 9003002018649834406036) (lf 828744803935240200) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 134706483601589)) (node (node (lf 118209782145159) (lf 116553870327843) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575901) (lf 954857684640317484) (lf 4362575901) (lf 4362575901)) (node (lf 8389369933) (lf 792723704437309462) (lf 8389369933) (lf 8389369933)) (lf 3178765)) (node (node (lf 30239724199943) (lf 1135002771930857500) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 9298059832039456702516) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 1062977067220303976) (lf 15638241477) (lf 15638241477)) (lf 3162439))) (node (node (node (lf 1105927) (lf 112155286855708) (lf 1105927) (lf 1105927)) (node (lf 11142112669538808283150) (lf 7379517371482252951582) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854107422429315212) (lf 7896161336625625464904) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856929871)) (node (node (lf 43433863667727) (lf 918833285130903604) (lf 43433863667727) (lf 43433863667727)) (node (lf 30239992635415) (lf 9298113868637915480104) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 118759604944904) (lf 119311441649815) (lf 119311441649815)) (lf 135805995245751)) (node (node (lf 1269899) (lf 1080981565829988419) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 7527082325669036064814) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 882802294994272292) (lf 15101321431) (lf 15101321431)) (lf 3490077)) (node (node (lf 8486322021408760414342) (lf 963870381587218460) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259987013) (lf 9298122882434240004148) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1108013064030961768) (lf 16577798375) (lf 16577798375)) (lf 3539285))) (node (node (node (lf 73735) (lf 138551552344092) (lf 73735) (lf 73735)) (node (lf 8781505959783715651750) (lf 1134993975838097438) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 9298167931624653324364) (lf 1728595) (lf 1728595)) (lf 202317723713644)) (node (node (lf 14161207443) (lf 954868679756505152) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 7527082324569524437036) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905638600) (lf 1044931879969292300) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 14020088513050675347516)) (node (node (lf 1573022) (lf 783718697226534940) (lf 1573022) (lf 1573022)) (node (lf 1581247) (lf 900815588220796974) (lf 1581247) (lf 1581247)) (node (lf 15101272273) (lf 118759068319782) (lf 15101272273) (lf 15101272273)) (lf 3244331)) (node (node (lf 101716705222821) (lf 1008916274136809500) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595147913) (lf 918834384776822838) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047028777) (lf 1099005866386817128) (lf 7047028777) (lf 7047028777)) (lf 3309923)))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 1135024762163740700) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 7896107289032050409536) (lf 13758980235) (lf 13758980235)) (lf 15772246187)) (node (node (lf 13624270987) (lf 1008898686447255592) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 8855247895680004816936) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 12349472923) (lf 134704470319301) (lf 134704470319301)) (lf 2007157)) (node (node (lf 5838659603) (lf 954875276826345539) (lf 5838659603) (lf 5838659603)) (node (lf 516139) (lf 900814488709169196) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 101166882127892) (lf 1728715) (lf 1728715)) (lf 3219847)) (node (node (lf 95119098552453) (lf 963864884028997660) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907840344261) (lf 7379562419573154644020) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 114362364067908) (lf 1876069) (lf 1876069)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 107212987154460) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 8855211861385427648542) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301381) (lf 8855392024062220468288) (lf 121510062301381) (lf 121510062301381)) (lf 132507057823949)) (node (node (lf 94567463469188) (lf 1135001675037114412) (lf 94567463469188) (lf 94567463469188)) (node (lf 134702591025331) (lf 7822338313941447966760) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 792724803009429512) (lf 1761367) (lf 1761367)) (lf 134705544077493)) (node (node (lf 963870385950048390) (lf 123156241842254) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107765) (lf 1135001672419491884) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 114361021677590) (lf 15101305037) (lf 15101305037)) (lf 3440913)) (node (node (lf 88859811120685952352403462) (lf 918833285130780700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 8855355988668131672116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 114362498351174) (lf 15906676901) (lf 15906676901)) (lf 3424585))) (node (node (node (lf 4765048839) (lf 116553870237724) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 7527136360068471586846) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920488879339946054) (lf 8855401035659521736776) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 62129856700463)) (node (node (lf 86871016292486) (lf 954870335466537012) (lf 86871016292486) (lf 86871016292486)) (node (lf 11437512784544503578646) (lf 9298167911833444024360) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804653068487) (lf 972885280778911752) (lf 135804653068487) (lf 135804653068487)) (lf 135805189939383)) (node (node (lf 10478164998020038606860) (lf 1135030259721961539) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292319) (lf 8855247898978539700270) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 1044931881579905060) (lf 14967038111) (lf 14967038111)) (lf 3440927)) (node (node (lf 57727112241189) (lf 900825483422728220) (lf 57727112241189) (lf 57727112241189)) (node (lf 1477220814650114056) (lf 7379562420672666271798) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040911047) (lf 1044949475913433156) (lf 16040911047) (lf 16040911047)) (lf 3359067))) (node (node (node (lf 4899282953) (lf 918821190502998046) (lf 4899282953) (lf 4899282953)) (node (lf 8781505959233624260750) (lf 9298167906335885885470) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430150867) (lf 1080981565829988430) (lf 14430150867) (lf 14430150867)) (lf 16175194349)) (node (node (lf 1946329107) (lf 1080971125838446656) (lf 1946329107) (lf 1946329107)) (node (lf 9076626847213796245654) (lf 8855247897879028072492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778333) (lf 936857583540027404) (lf 778333) (lf 778333)) (lf 139104597410012)) (node (node (lf 15033958558) (lf 900812289282998300) (lf 15033958558) (lf 15033958558)) (node (lf 1581233) (lf 7896125293534955274286) (lf 1581233) (lf 1581233)) (node (lf 106994141370981130044981282) (lf 1044936279760633894) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359023)) (node (node (lf 128104984289417) (lf 954875276826345500) (lf 128104984289417) (lf 128104984289417)) (node (lf 119310502109321) (lf 9298077847537477845046) (lf 119310502109321) (lf 119310502109321)) (lf 128108608430249) (lf 3178861)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 6346436652957855711262) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 918839882334961728) (lf 42336231399437) (lf 42336231399437)) (lf 68727060930661)) (node (node (lf 1946263563) (lf 878307491996762156) (lf 1946263563) (lf 1946263563)) (node (lf 16308936883) (lf 7896026211044618059816) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771141) (lf 129754184507500) (lf 134704738771141) (lf 134704738771141)) (lf 8389566549)) (node (node (lf 5838921751) (lf 963882483530252364) (lf 5838921751) (lf 5838921751)) (node (lf 1564851) (lf 8855337969871575646252) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 114361558532116) (lf 1810525) (lf 1810525)) (lf 3350935)) (node (node (lf 99517413499013) (lf 810743593928343580) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907571875973) (lf 8265006135112823734324) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852630117) (lf 127557308907624) (lf 7852630117) (lf 7852630117)) (lf 3473729))) (node (node (node (lf 11074084997) (lf 98960543219740) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 8264925058224903012382) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306155323533) (lf 8855446067257749012544) (lf 130306155323533) (lf 130306155323533)) (lf 130307497500845)) (node (node (lf 112161729912964) (lf 95668451000366) (lf 112161729912964) (lf 112161729912964)) (node (lf 134702591025301) (lf 9298077839840896450600) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856248672278) (lf 101166882029576) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1135041811574325428)) (node (node (lf 18790662164) (lf 963886874261880899) (lf 18790662164) (lf 18790662164)) (node (lf 1564735) (lf 9298113870836938735660) (lf 1564735) (lf 1564735)) (node (lf 1135030266232471756) (lf 118759605059606) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3375385)) (node (node (lf 100616656707719) (lf 1008905279020367900) (lf 100616656707719) (lf 100616656707719)) (node (lf 127007083520135) (lf 1080962874132250676) (lf 127007083520135) (lf 127007083520135)) (node (lf 9003074085041038983332) (lf 130855843856494) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490125))) (node (node (node (lf 13355786375) (lf 123151745048604) (lf 13355786375) (lf 13355786375)) (node (lf 105015240155303) (lf 7527172388865490616350) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920488879339913230) (lf 963882476215320652) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 132507192058031)) (node (node (lf 1006739465) (lf 918834384642531382) (lf 1006739465) (lf 1006739465)) (node (lf 105015777091751) (lf 7527055302971760164908) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 1044949471886901256) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 25233899636)) (node (node (lf 10551960982613777399830) (lf 774706000279355420) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564831) (lf 7822239238048180518958) (lf 1564831) (lf 1564831)) (node (lf 193520556818524) (lf 114361558663204) (lf 193520556818524) (lf 193520556818524)) (lf 3309861)) (node (node (lf 1333122667058069512) (lf 963875879145439260) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 119310502125765) (lf 8855301946572114755638) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 118761216065606) (lf 15503777959) (lf 15503777959)) (lf 3375457))) (node (node (node (lf 92368171745412) (lf 954849988058832926) (lf 92368171745412) (lf 92368171745412)) (node (lf 106114751783081) (lf 7527046293573482151976) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134419) (lf 8855401042256591503444) (lf 14430134419) (lf 14430134419)) (lf 16175177937)) (node (node (lf 5704491029) (lf 109956397858883) (lf 5704491029) (lf 5704491029)) (node (lf 101717107974313) (lf 819749695416352812) (lf 101717107974313) (lf 101717107974313)) (node (lf 778315) (lf 792716007318929422) (lf 778315) (lf 778315)) (lf 2072817)) (node (node (lf 352291) (lf 963862685005709340) (lf 352291) (lf 352291)) (node (lf 614467) (lf 7896161322331974303790) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 1098992669428711462) (lf 1876163) (lf 1876163)) (lf 3522863)) (node (node (lf 8560081976655523119240) (lf 1135019264605519900) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035209) (lf 1135007169977630774) (lf 128107132035209) (lf 128107132035209)) (lf 132506789159081) (lf 3408241)))) (node (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973856059404) (lf 8855193846986918133790) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12249124496039062568972) (lf 8855355995265201438784) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 68726792429645)) (node (node (lf 3020005381) (lf 954857684640038947) (lf 3020005381) (lf 3020005381)) (node (lf 8929043885775664726162) (lf 7527136365566029725736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510330671253) (lf 114362363895876) (lf 121510330671253) (lf 121510330671253)) (lf 68727329169461)) (node (node (lf 118209782145171) (lf 1080976073842098252) (lf 118209782145171) (lf 118209782145171)) (node (lf 1400987) (lf 7896125292435443646508) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 9002893894868871446548) (lf 6510321693) (lf 6510321693)) (lf 3514795)) (node (node (lf 8412526037914533249156) (lf 954858784151683100) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7822338331541218279556) (lf 7822320306140008218676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 127557845778536) (lf 7852564517) (lf 7852564517)) (lf 3178821))) (node (node (node (lf 13221601413) (lf 105557613084700) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693858444) (lf 8264952079822667284510) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898132676) (lf 9298077857433082495048) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8855504637150434525356)) (node (node (lf 5301723143) (lf 1135002774548742190) (lf 5301723143) (lf 5301723143)) (node (lf 1098979476296319124) (lf 1134999473396236328) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311441748119) (lf 1044931879700856840) (lf 119311441748119) (lf 119311441748119)) (lf 7986667575)) (node (node (lf 253979) (lf 1135023662652096547) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 8855446056262632734764) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 792724804888477732) (lf 6510338079) (lf 6510338079)) (lf 3375389)) (node (node (lf 127005875364007) (lf 900819985864507420) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 8855392017465150701620) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 129756869099628) (lf 7986798663) (lf 7986798663)) (lf 3457359))) (node (node (node (lf 11208417415) (lf 131948911812636) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 9298059819944828796958) (lf 131403384971431) (lf 131403384971431)) (node (lf 123159329734856) (lf 9298113888429124780108) (lf 123159329734856) (lf 123159329734856)) (lf 1080995317913796782)) (node (node (lf 18253709320) (lf 900827140743299136) (lf 18253709320) (lf 18253709320)) (node (lf 100617327796375) (lf 8855220876281263800364) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509781) (lf 101166882062348) (lf 123709622509781) (lf 123709622509781)) (lf 1007731)) (node (node (lf 14966579351) (lf 963857187447488540) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028284) (lf 7527136368864564609070) (lf 175926223028284) (lf 175926223028284)) (node (lf 23623114844) (lf 1044953871812460580) (lf 23623114844) (lf 23623114844)) (lf 3260711)) (node (node (lf 101716705222823) (lf 918844280247222300) (lf 101716705222823) (lf 101716705222823)) (node (lf 128107132035271) (lf 7896107283534492270646) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584161893) (lf 129756869296236) (lf 7584161893) (lf 7584161893)) (lf 3490145))) (node (node (node (lf 109962438189190) (lf 1134996726899245086) (lf 109962438189190) (lf 109962438189190)) (node (lf 132503030833321) (lf 9297933724652820332584) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308438262509879364) (lf 9298239993616737894484) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 8892402629997261095088)) (node (node (lf 117110136283283) (lf 963880277192015939) (lf 117110136283283) (lf 117110136283283)) (node (lf 105565532897448) (lf 9297978762848117375020) (lf 105565532897448) (lf 105565532897448)) (node (lf 104576584825608356753915930) (lf 118759068123150) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1974465)) (node (node (lf 1466531) (lf 783720896249823260) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 8855446057362144362542) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 108864000622662) (lf 1892547) (lf 1892547)) (lf 3408183)) (node (node (lf 3154485291) (lf 131948912164892) (lf 3154485291) (lf 3154485291)) (node (lf 8560226109437932765320) (lf 9298113876334496874550) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1080992019110232232) (lf 3539313))))) (node (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 1135023662652096540) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 7527172407557188288576) (lf 5302231115) (lf 5302231115)) (lf 15906726059)) (node (node (lf 11476770955) (lf 918841537642201128) (lf 11476770955) (lf 11476770955)) (node (lf 1080969475564880044) (lf 7822230227550390878248) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 119311307530437) (lf 96768030367780) (lf 119311307530437) (lf 119311307530437)) (lf 16577880243)) (node (node (lf 116560313360516) (lf 112155421147171) (lf 116560313360516) (lf 116560313360516)) (node (lf 499739) (lf 8855301941074556616748) (lf 499739) (lf 499739)) (node (lf 1827027) (lf 118761215606798) (lf 1827027) (lf 1827027)) (lf 3162371)) (node (node (lf 88255274414891845003001860) (lf 918828887084204060) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 8264961099116549947444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 130854233178222) (lf 1990851) (lf 1990851)) (lf 3391803))) (node (node (node (lf 1409392645) (lf 112163272884259) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 7527046288075924013086) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 1135012667535769664) (lf 114912724082829) (lf 114912724082829)) (lf 132507057873069)) (node (node (lf 81000834017453136196747268) (lf 1008900880973979692) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11363716799950764785684) (lf 8265042157312772997160) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9002984002601856041108) (lf 792723703497785352) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104664461525)) (node (node (lf 819742003734659206) (lf 116553870327875) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389140541) (lf 963864884029276204) (lf 8389140541) (lf 8389140541)) (node (lf 6241755165) (lf 972867689532129302) (lf 6241755165) (lf 6241755165)) (lf 3195149)) (node (node (lf 56628540203047) (lf 819754091852234780) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834058006599) (lf 7822338320538517733428) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241445) (lf 1099008063262589036) (lf 15638241445) (lf 15638241445)) (lf 3211591))) (node (node (node (lf 2617319431) (lf 112163272884252) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852390) (lf 8264961087021922041886) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854109071898083468) (lf 8855392028460266979400) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856929839)) (node (node (lf 96217938911371) (lf 918841538447507508) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633258023) (lf 8265105207707556298792) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415255) (lf 1044936277747367944) (lf 135804250415255) (lf 135804250415255)) (lf 16577781975)) (node (node (lf 10478020865789331144716) (lf 1080987066810892384) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575583) (lf 7822230230848925761582) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 891809494249029668) (lf 1843423) (lf 1843423)) (lf 3522845)) (node (node (lf 8486322024707295297670) (lf 1008906378532012060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 8855446060660679245876) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 936857587298123844) (lf 15638257863) (lf 15638257863)) (lf 3359063))) (node (node (node (lf 73733) (lf 878296495940796446) (lf 73733) (lf 73733)) (node (lf 8781442908838841073806) (lf 8265096195010743402526) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 9298239989218691383372) (lf 5839167571) (lf 5839167571)) (lf 202317723713640)) (node (node (lf 14161436819) (lf 1008911880586788928) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 810742496161595436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866687700) (lf 1062946278478807052) (lf 123159866687700) (lf 123159866687700)) (lf 14020088513050675216444)) (node (node (lf 1835166) (lf 810740295393411100) (lf 1835166) (lf 1835166)) (node (lf 12953526449) (lf 7896107279136445759534) (lf 12953526449) (lf 12953526449)) (node (lf 15101272273) (lf 1044931881714122790) (lf 15101272273) (lf 15101272273)) (lf 3375405)) (node (node (lf 128104447385737) (lf 1080973869248479260) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013061) (lf 7822338321638029361206) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807456308923179341512744) (lf 1108015264664830060) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342691)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 15771984011) (lf 1080987063388209180) (lf 15771984011) (lf 15771984011)) (node (lf 15772246155) (lf 8265042170506912530496) (lf 15772246155) (lf 15772246155)) (lf 1071986469458493610)) (node (node (lf 13624500363) (lf 1008913530189774888) (lf 13624500363) (lf 13624500363)) (node (lf 3691421747) (lf 9297969753449839362088) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 12349472891) (lf 117112149942421) (lf 117112149942421)) (lf 8389566579)) (node (node (lf 3691241495) (lf 954875284275494988) (lf 3691241495) (lf 3691241495)) (node (lf 1007679) (lf 7822320301741961707564) (lf 1007679) (lf 1007679)) (node (lf 1728667) (lf 114361021661204) (lf 1728667) (lf 1728667)) (lf 3227907)) (node (node (lf 125905692598437) (lf 1008900880973791260) (lf 125905692598437) (lf 125905692598437)) (node (lf 112713432342661) (lf 7527136372163099492404) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 114362498285638) (lf 7315726437) (lf 7315726437)) (lf 3375425))) (node (node (node (lf 4630814725) (lf 107213658325020) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 9297933719155262193694) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 9298113881832055013440) (lf 130306155323589) (lf 130306155323589)) (lf 132507057823917)) (node (node (lf 112159649513604) (lf 1135014320024813612) (lf 112159649513604) (lf 112159649513604)) (node (lf 99517816152213) (lf 7896125290236420390952) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 828753600028393480) (lf 65426780905495) (lf 65426780905495)) (lf 1135041812513980628)) (node (node (lf 963870386419851398) (lf 131954482479182) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094009373) (lf 7896161321232462676012) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 118759068188694) (lf 14832804045) (lf 14832804045)) (lf 3457297)) (node (node (lf 100617059377319) (lf 98961281417244) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821732469624815622) (lf 9298077846437966217268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 14497218744) (lf 16443547845) (lf 16443547845)) (lf 3457353))) (node (node (node (lf 9597689991) (lf 116561319460892) (lf 9597689991) (lf 9597689991)) (node (lf 97318524510375) (lf 7822284265248361283614) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322848423038629232654) (lf 9298122893429356281928) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 61030076637231)) (node (node (lf 95667109314694) (lf 1008905279020490804) (lf 95667109314694) (lf 95667109314694)) (node (lf 11437512780695877238806) (lf 9298239969427482083368) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804116066455) (lf 936857583271591944) (lf 135804116066455) (lf 135804116066455)) (lf 1112522164304265398)) (node (node (lf 1302559) (lf 1135030264486920288) (lf 1302559) (lf 1302559)) (node (lf 1564855) (lf 9297969756748374245422) (lf 1564855) (lf 1564855)) (node (lf 1826975) (lf 1062946280089419812) (lf 1826975) (lf 1826975)) (lf 3490079)) (node (node (lf 57727112241161) (lf 918839882200645660) (lf 57727112241161) (lf 57727112241161)) (node (lf 1477237857281687560) (lf 7527136373262611120182) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040911015) (lf 1071971073677705284) (lf 16040911015) (lf 16040911015)) (lf 3391835))) (node (node (node (lf 4899282953) (lf 918841536971112478) (lf 4899282953) (lf 4899282953)) (node (lf 97318524526761) (lf 9298239963929923944478) (lf 97318524526761) (lf 97318524526761)) (node (lf 16309199059) (lf 1135024762163740750) (lf 16309199059) (lf 16309199059)) (lf 132507192107185)) (node (node (lf 3556941843) (lf 1135012670153392192) (lf 3556941843) (lf 3556941843)) (node (lf 9076653869361651826838) (lf 9297969755648862617644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761939) (lf 118761215590412) (lf 761939) (lf 761939)) (lf 2023663)) (node (node (lf 1835200) (lf 918826688060915740) (lf 1835200) (lf 1835200)) (node (lf 1597507) (lf 8855355985369596788782) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 936856485773213734) (lf 1892581) (lf 1892581)) (lf 3408175)) (node (node (lf 128105521160329) (lf 963882476215304220) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595131529) (lf 963870381587415094) (lf 128106595131529) (lf 128106595131529)) (lf 132506789388489) (lf 3342701)))) (node (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 11068316684945203691532) (lf 6420223629252828135454) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928551661581) (lf 7822338327135587500096) (lf 59928551661581) (lf 59928551661581)) (lf 68727060930637)) (node (node (lf 3020005387) (lf 918828887084204067) (lf 3020005387) (lf 3020005387)) (node (lf 12282388627) (lf 8264961092519480180776) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 107764488560708) (lf 119311307415701) (lf 119311307415701)) (lf 8389566517)) (node (node (lf 47832447049751) (lf 1008918477656555596) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 9298059827641410191404) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 118759605043220) (lf 6510321749) (lf 6510321749)) (lf 3416479)) (node (node (lf 125906229502117) (lf 819750793317302300) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 8855301945472603127860) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 129756332163180) (lf 7315693637) (lf 7315693637)) (lf 3506497))) (node (node (node (lf 13221568645) (lf 107214463729692) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907620) (lf 9297942726354516951070) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121509793800333) (lf 9298167925027583557696) (lf 121509793800333) (lf 121509793800333)) (lf 139104127393965)) (node (node (lf 1171471) (lf 954858784151855150) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 954855485617061928) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104419007622332438) (lf 891809492369981448) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2023543)) (node (node (lf 18790662152) (lf 1008922877850550356) (lf 18790662152) (lf 18790662152)) (node (lf 4362592311) (lf 8265105209906579554348) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 1098979474215436310) (lf 1826911) (lf 1826911)) (lf 3408153)) (node (node (lf 127005875314855) (lf 1080962874132037660) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023044231) (lf 1135006070466002996) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274567) (lf 134154378739828) (lf 7047274567) (lf 7047274567)) (lf 3539277))) (node (node (node (lf 10134610055) (lf 123156241842204) (lf 10134610055) (lf 10134610055)) (node (lf 97318524477583) (lf 900806792127774750) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085556937) (lf 1080976068271784012) (lf 123709085556937) (lf 123709085556937)) (lf 16175194287)) (node (node (lf 149534520999944) (lf 954863182198366262) (lf 149534520999944) (lf 149534520999944)) (node (lf 105015777091735) (lf 7822203208151649861676) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076770979996205891734) (lf 1044953869933412360) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 25233899624)) (node (node (lf 10551960982613777399822) (lf 810734797835190300) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 8264961095818015064110) (lf 1581121) (lf 1581121)) (node (lf 193520556818524) (lf 118759605174308) (lf 193520556818524) (lf 193520556818524)) (lf 3326245)) (node (node (lf 97318121824421) (lf 1008911876090232860) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147973) (lf 9298023804341949300790) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 1044949476047650886) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408225))) (node (node (node (lf 109960357789828) (lf 1008895937332641822) (lf 109960357789828) (lf 109960357789828)) (node (lf 132503030849705) (lf 7822194198753371848744) (lf 132503030849705) (lf 132503030849705)) (node (lf 8929188018558074372242) (lf 9298122900026426048596) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16175177905)) (node (node (lf 3556941829) (lf 109964249645128) (lf 3556941829) (lf 3556941829)) (node (lf 106115288719529) (lf 7822239236948668891180) (lf 106115288719529) (lf 106115288719529)) (node (lf 778267) (lf 792723703900438542) (lf 778267) (lf 778267)) (lf 2072801)) (node (node (lf 1351843) (lf 1008898681950502940) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 9298113871936450363438) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 1044953871946678310) (lf 1876131) (lf 1876131)) (lf 3391797)) (node (node (lf 8560118009301034123400) (lf 116553870327836) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107668906121) (lf 7896161326730020814902) (lf 128107668906121) (lf 128107668906121)) (lf 1080992019110461640) (lf 3457393)))) (node (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (node (lf 11068532865973856010252) (lf 9297915704756752678942) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12249124504285601153036) (lf 9298077853035035983936) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 68726792233005)) (node (node (lf 3020136461) (lf 954857684640227372) (lf 3020136461) (lf 3020136461)) (node (lf 1482805) (lf 7822284270745919422504) (lf 1482805) (lf 1482805)) (node (lf 134705007206549) (lf 14497218715) (lf 134705007206549) (lf 134705007206549)) (lf 112434676543674628493180980)) (node (node (lf 100615985488007) (lf 1135019264605519907) (lf 100615985488007) (lf 100615985488007)) (node (lf 104465551409306) (lf 8265060173910305767468) (lf 104465551409306) (lf 104465551409306)) (node (lf 6241820749) (lf 118761215655956) (lf 6241820749) (lf 6241820749)) (lf 3547567)) (node (node (lf 1368103) (lf 963865983540641820) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 7896107282434980642868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 129756869034092) (lf 6778560549) (lf 6778560549)) (lf 3195205))) (node (node (node (lf 11074183301) (lf 107215269134364) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 8855247890182446678046) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 954873077803106376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9298240007368015970476)) (node (node (lf 3154370575) (lf 1135014320159031342) (lf 3154370575) (lf 3154370575)) (node (lf 1098977826827436180) (lf 7896161319033439420456) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610110881991) (lf 1062946278210371592) (lf 122610110881991) (lf 122610110881991)) (lf 13798700558169410289718)) (node (node (lf 221195) (lf 1135023662652096579) (lf 221195) (lf 221195)) (node (lf 4228309023) (lf 9298167914032467279916) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 828753601907441700) (lf 6376054863) (lf 6376054863)) (lf 3391773)) (node (node (lf 6715398561535624495238) (lf 918834384642424860) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466154191170060422) (lf 9298113875234985246772) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 134154915610740) (lf 7986798631) (lf 7986798631)) (lf 3539279))) (node (node (node (lf 13355901063) (lf 131948912074780) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971407) (lf 7896125284738862252062) (lf 131403384971407) (lf 131403384971407)) (node (lf 131955422757064) (lf 8855401037858544992332) (lf 131955422757064) (lf 131955422757064)) (lf 1974385)) (node (node (lf 10134659219) (lf 918839882200670272) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 9297942734051098345516) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441764553) (lf 891809492638416908) (lf 119311441764553) (lf 119311441764553)) (lf 2072701)) (node (node (lf 14966579343) (lf 1008893184392282140) (lf 14966579343) (lf 14966579343)) (node (lf 175926223028284) (lf 7822284274044454305838) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843423) (lf 101166882275366) (lf 1843423) (lf 1843423)) (lf 3309863)) (node (node (lf 101716168335497) (lf 109956397858844) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614601) (lf 8265042165009354391606) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584161865) (lf 130856380924014) (lf 7584161865) (lf 7584161865)) (lf 3514795))) (node (node (node (lf 109962438189188) (lf 1134993975838007326) (lf 109962438189188) (lf 109962438189188)) (node (lf 132504104607917) (lf 7822203205952626606120) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544200348022960848916) (lf 9298167937122211463254) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 7986913395)) (node (node (lf 117110136283269) (lf 963880284506996808) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565532881064) (lf 7379562415175108132908) (lf 105565532881064) (lf 105565532881064)) (node (lf 1827037) (lf 1044931880103510030) (lf 1827037) (lf 1827037)) (lf 1843393)) (node (node (lf 1351717) (lf 810742494416699420) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 9298167915131978907694) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 13960151216) (lf 1892515) (lf 1892515)) (lf 3424567)) (node (node (lf 3154468875) (lf 138546787237916) (lf 3154468875) (lf 3154468875)) (node (lf 8560262138234951729288) (lf 8855401025763917086774) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1080992018976014504) (lf 3277173))))) (node (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 1008923970718318620) (lf 15772000427) (lf 15772000427)) (node (lf 7181295691) (lf 900825483825446976) (lf 7181295691) (lf 7181295691)) (lf 16040943819)) (node (node (lf 13624254603) (lf 954855485616971816) (lf 13624254603) (lf 13624254603)) (node (lf 1080969475564880040) (lf 7896017203845363302440) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 134704738771155) (lf 101166211096614) (lf 134704738771155) (lf 134704738771155)) (lf 16309182643)) (node (node (lf 1237015) (lf 112155421147203) (lf 1237015) (lf 1237015)) (node (lf 1007677) (lf 9298023798844391161900) (lf 1007677) (lf 1007677)) (node (lf 1827019) (lf 1071971070053826574) (lf 1827019) (lf 1827019)) (lf 3187075)) (node (node (lf 88255274414894044026257412) (lf 94563234840604) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 8855256909476329340980) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 134152768061556) (lf 1990819) (lf 1990819)) (lf 3473723))) (node (node (node (lf 2483134469) (lf 116561319460899) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125925) (lf 7895981169550786134046) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 7896161332227578953792) (lf 130305886871749) (lf 130305886871749)) (lf 139104127639725)) (node (node (lf 112711552835723) (lf 1008913530458210348) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973740197) (lf 8855337967672552390696) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 828752500516749320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664461493)) (node (node (lf 963857191810515078) (lf 116561319460942) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074925) (lf 1008900880974069804) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 792724803948953622) (lf 8389369885) (lf 8389369885)) (lf 3375377)) (node (node (lf 88859811084653856798556166) (lf 864790088797028380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 7896125296833490157620) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443613413) (lf 1108015262517346412) (lf 16443613413) (lf 16443613413)) (lf 3293511))) (node (node (node (lf 4764803079) (lf 5235040284) (lf 4764803079) (lf 4764803079)) (node (lf 11142328842320922066958) (lf 9297978755151535980574) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 43435743043599) (lf 9298113886230101524552) (lf 43435743043599) (lf 43435743043599)) (lf 62129856897103)) (node (node (lf 96217938911367) (lf 954862082686615587) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 9298122875837170237480) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 1107986672530669576) (lf 135804116164807) (lf 135804116164807)) (lf 16577781943)) (node (node (lf 10478164980977407000588) (lf 1080987068958376032) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581247) (lf 7896017207143898185774) (lf 1581247) (lf 1581247)) (node (lf 15101321375) (lf 114361021792292) (lf 15101321375) (lf 15101321375)) (lf 3359007)) (node (node (lf 1384489) (lf 1080963973643681820) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 9298167918430513791028) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 972886384317087812) (lf 15638257831) (lf 15638257831)) (lf 3424599))) (node (node (node (lf 335881) (lf 783715955963707422) (lf 335881) (lf 335881)) (node (lf 8781505959783715651726) (lf 8855401012569777553438) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7718232147) (lf 963886874261880910) (lf 7718232147) (lf 7718232147)) (lf 202317723697256)) (node (node (lf 7748434236364146507923) (lf 1080969474624847936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 7822230229749414133804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687688) (lf 114361558466572) (lf 123159866687688) (lf 123159866687688)) (lf 14020088513050138345532)) (node (node (lf 15033958558) (lf 819747494782369820) (lf 15033958558) (lf 15033958558)) (node (lf 12953526449) (lf 8855337970971087274030) (lf 12953526449) (lf 12953526449)) (node (lf 1843417) (lf 114361558679590) (lf 1843417) (lf 1843417)) (lf 3457325)) (node (node (lf 101716705222793) (lf 1135017065582231580) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107132035269) (lf 7896125297933001785398) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 1108015265201700972) (lf 132506789404873) (lf 132506789404873)) (lf 3178857)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 1135030259721961500) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053954476615417994) (lf 8855337980866691924032) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1941613)) (node (node (lf 7453250302387237781643) (lf 1135014319756378152) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 7379517376979811090472) (lf 12282405043) (lf 12282405043)) (node (lf 134705007239381) (lf 13960085659) (lf 134705007239381) (lf 134705007239381)) (lf 7852679221)) (node (node (lf 5838725143) (lf 963882476215304227) (lf 5838725143) (lf 5838725143)) (node (lf 417835) (lf 7896107278036934131756) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 118759068172308) (lf 1663131) (lf 1663131)) (lf 3293443)) (node (node (lf 99517145063557) (lf 1080958476085461020) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377215173) (lf 7822284277342989189172) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 118760544796742) (lf 7852597349) (lf 7852597349)) (lf 3408193))) (node (node (node (lf 9463472261) (lf 107213926793244) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 7084333437505344225310) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960662733) (lf 8855401031261475225664) (lf 130306960662733) (lf 130306960662733)) (lf 132507057627309)) (node (node (lf 918828891447050372) (lf 864786796906020910) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573461) (lf 8265060171711282511912) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104422856248672326) (lf 936839991085285384) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1135041812513980596)) (node (node (lf 1543675913) (lf 138546787237955) (lf 1543675913) (lf 1543675913)) (node (lf 8389107757) (lf 8265096202707324796972) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 1071953478404653078) (lf 16980353237) (lf 16980353237)) (lf 3490065)) (node (node (lf 96218610196615) (lf 954862082686615580) (lf 96218610196615) (lf 96218610196615)) (node (lf 127008023060679) (lf 954862082686828596) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 127557308973160) (lf 16443547813) (lf 16443547813)) (lf 3391821))) (node (node (node (lf 10134560903) (lf 117653515821084) (lf 10134560903) (lf 10134560903)) (node (lf 97318524510351) (lf 8855301933377975222302) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920480632667160590) (lf 9298167929425630068808) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 61029808201775)) (node (node (lf 95668115988618) (lf 1008913530995081268) (lf 95668115988618) (lf 95668115988618)) (node (lf 11437512784544503480342) (lf 6641611587432091074604) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798002144061571270) (lf 972886380290555912) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7986913385)) (node (node (lf 10551816850382935736334) (lf 1135039055815114787) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819226783) (lf 7379517380278345973806) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 1098975077108449316) (lf 1843297) (lf 1843297)) (lf 3178789)) (node (node (lf 57727112224777) (lf 105558351282204) (lf 57727112224777) (lf 57727112224777)) (node (lf 1477237857281671176) (lf 864791189248278582) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16577781959) (lf 1098992671441977412) (lf 16577781959) (lf 16577781959)) (lf 3473755))) (node (node (node (lf 110512261111943) (lf 89620801503262) (lf 110512261111943) (lf 110512261111943)) (node (lf 106114751783085) (lf 6641602578033813061672) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 1135030259721961550) (lf 14295916691) (lf 14295916691)) (lf 16175194345)) (node (node (lf 1946329093) (lf 1135012667535679552) (lf 1946329093) (lf 1946329093)) (node (lf 9076653868811560468630) (lf 7379517379178834346028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 1044949472155336716) (lf 761931) (lf 761931)) (lf 1958111)) (node (node (lf 303139) (lf 92364211552284) (lf 303139) (lf 303139)) (node (lf 565315) (lf 9298077843139431333934) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 118761215803430) (lf 1925349) (lf 1925349)) (lf 3457327)) (node (node (lf 6789194545579406164104) (lf 1008918473160097820) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107668971721) (lf 1008906378532208694) (lf 128107668971721) (lf 128107668971721)) (lf 132506789388457) (lf 3285391)))) (node (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 11068532865973856059428) (lf 7379454321087469649950) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12249124504285601153092) (lf 7896125303430559924288) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 68727060930605)) (node (node (lf 5167489035) (lf 918828887084392492) (lf 5167489035) (lf 5167489035)) (node (lf 16308953267) (lf 9297978760649094119464) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771093) (lf 127555698122856) (lf 134704738771093) (lf 134704738771093)) (lf 7852564533)) (node (node (lf 100615985488019) (lf 1008918479804039244) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466539) (lf 918828887218683948) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 1098979474081218580) (lf 6510321741) (lf 6510321741)) (lf 3449251)) (node (node (lf 125906229436549) (lf 864786790262095900) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 9298023803242437673012) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 134154378674292) (lf 7315693605) (lf 7315693605)) (lf 3522881))) (node (node (node (lf 10000375941) (lf 100060054863900) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907596) (lf 7379508364282998194206) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886822541) (lf 9298239982621621616704) (lf 130305886822541) (lf 130305886822541)) (lf 9298240007368016167116)) (node (node (lf 3154239499) (lf 954870335063883822) (lf 3154239499) (lf 3154239499)) (node (lf 828761849185206420) (lf 1008898681950814248) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12618104422856248573974) (lf 114361021562888) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 7986896983)) (node (node (lf 18790645768) (lf 1080980466318344259) (lf 18790645768) (lf 18790645768)) (node (lf 4362592303) (lf 8855401020266358947884) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 972885281718435862) (lf 6510338135) (lf 6510338135)) (lf 3424537)) (node (node (lf 127004935774343) (lf 1135006070465789980) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035945575462789314) (lf 7896161325630509187124) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274535) (lf 135253890367606) (lf 7047274535) (lf 7047274535)) (lf 3359055))) (node (node (node (lf 11208351879) (lf 123151745310748) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221903) (lf 7822320294045380313118) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178579145) (lf 1135019264605536332) (lf 132505178579145) (lf 132505178579145)) (lf 16040943791)) (node (node (lf 18253725708) (lf 1135014320695902262) (lf 18253725708) (lf 18253725708)) (node (lf 101717107859607) (lf 7895990184446622285868) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 792723703766220812) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 25233883240)) (node (node (lf 10671546511) (lf 864777994168942620) (lf 10671546511) (lf 10671546511)) (node (lf 175926223028284) (lf 9297978763947629002798) (lf 175926223028284) (lf 175926223028284)) (node (lf 193520556818524) (lf 1044936279626416164) (lf 193520556818524) (lf 193520556818524)) (lf 3162407)) (node (node (lf 101716168335525) (lf 1080969471201902620) (lf 101716168335525) (lf 101716168335525)) (node (lf 110514274869385) (lf 7527172402059630149686) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 1044953874094161990) (lf 1908841) (lf 1908841)) (lf 3440993))) (node (node (node (lf 900812293645844612) (lf 1080950779504255006) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132504104607919) (lf 8264916056523206393896) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 8855446078252865290324) (lf 1744981) (lf 1744981)) (lf 16175145169)) (node (node (lf 5704687637) (lf 954873077803057219) (lf 5704687637) (lf 5704687637)) (node (lf 106115288703145) (lf 8264961094718503436332) (lf 106115288703145) (lf 106115288703145)) (node (lf 680011) (lf 101166882078734) (lf 680011) (lf 680011)) (lf 2072769)) (node (node (lf 1368227) (lf 1080956277062172700) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 8855401021365870575662) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 9076843010646034153510) (lf 1925351) (lf 1925351)) (lf 3424565)) (node (node (lf 8560118009301034107016) (lf 117653516173340) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443769540) (lf 8265096208204882935862) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1080992019110461608) (lf 3482023)))) (node (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 6641602572536254922782) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124504285601103884) (lf 954868679756595264) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 110016382146554406048989228)) (node (node (lf 5167620109) (lf 954870334929666092) (lf 5167620109) (lf 5167620109)) (node (lf 64324987297813) (lf 8855301938875533361192) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 129756331991148) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139104664576213)) (node (node (lf 118208171532423) (lf 1135019264605519939) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575925) (lf 8855355984270085161004) (lf 4362575925) (lf 4362575925)) (node (lf 8389369941) (lf 1062968269248233492) (lf 8389369941) (lf 8389369941)) (lf 3383707)) (node (node (lf 30239724216359) (lf 1008901980485435420) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670170696942895236) (lf 8265042163909842763828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 130856380661870) (lf 15906709733) (lf 15906709733)) (lf 3293509))) (node (node (node (lf 13221666949) (lf 109955995164700) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810471) (lf 9297969747952281223198) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707800064226900869260) (lf 1080973869248528456) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9298240007367613317292)) (node (node (lf 5301854223) (lf 864790095440904244) (lf 5301854223) (lf 5301854223)) (node (lf 1098979476296204436) (lf 8265096200508301541416) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135804653084887) (lf 882806691161735176) (lf 135804653084887) (lf 135804653084887)) (lf 16577880279)) (node (node (lf 1302683) (lf 1135023667417153620) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 9298239971626505338924) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 972868789983297572) (lf 6376054815) (lf 6376054815)) (lf 3440925)) (node (node (lf 8486322024707362447522) (lf 100060793061404) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035945575395639430) (lf 8265105214304626065460) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 135254427238518) (lf 6912794663) (lf 6912794663)) (lf 3391829))) (node (node (node (lf 13356032135) (lf 131954482479132) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 8855355976573503766558) (lf 131403384938639) (lf 131403384938639)) (node (lf 131956429430988) (lf 9298122895628379537484) (lf 131956429430988) (lf 131956429430988)) (lf 62129856946281)) (node (node (lf 12013707411) (lf 918841539252813888) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 6715425585324827770924) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622509769) (lf 114361021595660) (lf 123709622509769) (lf 123709622509769)) (lf 68727329366109)) (node (node (lf 8191210140077751713934) (lf 1134993975837704220) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 21475369022) (lf 7896071250339426730030) (lf 21475369022) (lf 21475369022)) (node (lf 15101305049) (lf 882802295128490022) (lf 15101305049) (lf 15101305049)) (lf 3326247)) (node (node (lf 128105521160359) (lf 954873077803057180) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906183) (lf 8855337975369133785142) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584161833) (lf 134154915807348) (lf 7584161833) (lf 7584161833)) (lf 3539297))) (node (node (node (lf 1138699) (lf 1135014319085289502) (lf 1138699) (lf 1138699)) (node (lf 132504104607913) (lf 8264925063722461151272) (lf 132504104607913) (lf 132504104607913)) (node (lf 12544308438262509879316) (lf 9298239994716249522262) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16577896691)) (node (node (lf 98966046916740) (lf 1008916280780783688) (lf 98966046916740) (lf 98966046916740)) (node (lf 516157) (lf 7527136367765052981292) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 114361558482958) (lf 1810643) (lf 1810643)) (lf 16980517089)) (node (node (lf 29140078370853) (lf 819749693805658140) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 9298239972726016966702) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 14497022128) (lf 1990891) (lf 1990891)) (lf 3506487)) (node (node (lf 7181033515) (lf 963886874261880860) (lf 7181033515) (lf 7181033515)) (node (lf 8560262142083443769480) (lf 8855446061760190873654) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449976939) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p25637 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x55c0654efb8af615f400d4ef386e20b1c7798eff1df61e9a21ac43508521442786c5a31e19131e263851085c300dc05642dd85ba0b8418e4f1186ca0a1a0e1c17703853c162e283d50b4617e2777c6790bf514161b5816a84533c1428286e904523bbc787c35106393c361ea85f49e170dbc01183849e13180432d4f078cd2170432d4f058a0a1ba41018e290c7d135e26b86369e07082c18e4f0182e216f416381a89dff05c42df81a883bf171c0ef4efd8f4e3bec0d34d59806e3aa2110c2210639354e2b384e69a8f354c6a383651df2356277dc7d10eb93be62b3816c8a0b1ba431c84d78afe1ab226ac4d50a0a135a73cc05f1cf1124e23584d287d716b424983ea9def00dc7664ef586ca058a779c5bb095a0eb2778c04f00f10bb62e7805307790bae175831305d93bbe35682930c7d3bb626183bc9dd7000c09343b786f20eda774c1ed07ea01ea773c059077539560c780fd057d285602f8e54825b13041db40af805e01cc00580ae825304b400681288d6702fc0608a148d63037407f463f8d6615c4358463d8c7e15bc31e4ee588aa14ac2224ee38db2148c0508ea50c3a086c40e87678fee1d9a770c6950d3230b276fc1fb04913b7624685109db7020c0554ed98cfe1aba76bc67f0b5a1aba76ac34905c93b4e6d78db30cbe36c2683c0c10c96341a0c1cddd1bb2197c6ed402782de009c10981829da305dc0e2c5d10389106e1a1841a9d9f0334102808304711e2618887990f111df6404877c9d9b020c0564ecb828602b26cbc46d0d11364e04180ca8ffb365c6c9475182f2081400d469d801e16221d5c3710755166e2cd81870d3a1d443f787fc9d930a3c18e4ec782ee17342c44ec581be03fa068c0d10fcd3b0e10182609d8311ec703c81b0f8320243e04d998db2381a6cbcd970d9e36621f5c37707d600d41cf4ebf8b8217da75ec16f0ea6061a75dc33706b11c5638a8eb98faa155275bc32306b5201e40d86d30e2f1c5c4034eb5864a1b8a759c5190dc10e0e1b783828f4720443d14eb182de060a371c6d90dc53abe02780749d5b07c40fb81af00e93aae101808901913aa606e81008167101428b8418816302c400280b29d4f14b41c4843c9d1b04ec19e810d02a5030e09d833f01860552352c3371d191a7e352869f0b113a96197861d0dcd3a8e2ab835d083f1f6c3ee87948837080c1378266820b106c277841e8207148c30a8e0680fb040c003810480f701f4001807a8e1700fc1cd470980021c2c3844ea18c0e103a1dfc05d077d1cde40487369d2b15942618e94877f0de426685cf077d3a7e1a886f09d3b168c1cc41df82ee0b5c0ef81c2893305dc0ed82d70385125e24b84e48917122c24c85109d37022412c80c89d3316842fb4e9782ae049c00980ca9d2b0f642734e93852e0c72748c52d08813a3e14782e69d1b0c941ae4e8b81ba04aa744c56902d53a1e23585109d0b055c092801301913a0e0ab80ce9d0319fc36647558b8a39fa389c0df0639094e3898754811f050c047424d84a6093418e43b986f20ee273fc379077539e61bc8e789cfb062c00d4e6d8a4e146c59e47479cda1d1a38fc71f0e8d1b8636c86e09cf707142e685d10de139e62e983ba9cef17440e14e7582ee0712739c6950d5e361a738c0dd024939be101826d04cd1ede3db8e6d90461f4a735c57f0d5d39a629684a09ccf0de41df4e658f8e155a731c3790ba60efa730c1770ba6071272fc52b08aa10f272ec6410cc5306660c86fd0df2306a60ccc610df6306272dce5b0dea1be46324e5b98c21bcc6314e5990461eda72bc52b08791e76409879c9cab174c0e147c590461f123ddc73d0fa91c6638c87ba8e3f1c7c3e985568f8f380c3ea479f8e2e1f1a3a9c79f0fa21d4a6fbc77710121cfa3f5c56b1bee1faa729c69506561b92728c0671949393e30086389c9b1ddc404881a9c97080c1314e498b8617d2723c2030c66063411a45fd8b421abc2bc85f48bf717ec2b685fc9c8b1d0c40f4e438122183c71c4e4181fa0e5c2544e3f9c36185c40e86630feb1c643fa4e1b865a386a718c3291c6138f618b826a9c7705e40bd831c9c73080c11b4e378816144271ac5df0cc91f8636c87e09c671c7c3bc82ca9c631b6429386950dc938be19a8e0c9c5b1e3c39ec8190e7938ae40b83588e5f1e5406b871b8e361cba714c1890465389e3c7877590321dd2712c37b06fa1442711c46508fd388605481930471381670286669c3f03a434584a29c3b185c10d4e1b8a4e185c3734e19851e385270bc3250646279a70ac2030639384e09c85270291384636c869506b21b8c40bce030f1d1fce36c832f0c2e198c3f887f30e3e1c543db88170dce37e62758df89c1f1c7c3e284b2969f0cdc19a8b4e9c1b0a3416547e18a4e1b923abc74f01a320443ab40cf819e002c068479786b21c7638e87968ee71c743b947078e0e1f842b5476f8fee1dba705c2490fe21dae411876a9c1311ac2514e078cc61b9c702c7f31c07206440b4e0182760ce41ae81551bff1e346fec8230e8d1d363ee874c9bf7024411b4df989de11426fbc8110fc137d619b8df3864604e41ae809d0f2a052c3a1c71b0e8537c609c809d029637be06b8ded8e7a206439443618a72155a1afc36105fe0d7a6f5c1390a360c8c0a44de98c9619922adc409087515662ad84eb0ab1) (q (ReplayFast.packedGroup 6 0x11fa800c1b91da93ffe38787849ffb18b431285889ff718543734ff990423eea7f1c6951fc53fde195869b0dc93fd60c482b69fe7167c11a4ff1851e0aea7f7c50708813fb671586e49fd706cc1724fb58a3e1b4c7da86e486b30d647f4c8170dcd3f9e28584409f633ec420b4fe58bbe1b527f1c28d1c9b0cac72686e49fc316b41ce41bf8b9a06fa6b2c1c91ac93f7e3a287c29fbb1c744074fdb846616ac0cd4fd98bbe199a7ebc3310a4e183c3734fd583120ae27e9c46b09a13f463cc89a89f9f1a2c15d4fcd833e0b227e5c40508a13f2602b801a9f8f1a4c34a8b9a9f8b03c40a44e4d9c9a0a927e1ce030f313f0615e8fbf862e08d27dec51f0d261b927ddc6930fc13ee630e8a10890f121c2884fb782260b2a7d9cfb308311dce3b987bc9f6b1c5c40d4fb38f621d027d8c78b103d3ebe20785109f5b20743d8841c9f571cf439a4fa98b523e9e11982070c6d3e960d682609f47169401981989ea316847a84fa18b7e069a7cfc0df05353dc602b8f70824f0154093431184921dbc1884f518b8219bc2fb471980b23d4227dc71909f53dbe02b8f6e9f3b1e0c3b2821a9e4b15e4792439f8b620e7a7cdc68105353dee2d880411ef53e660e08e1903853e5e02d82d703853e562d8804107413a860438ea09bcf197422f439f80820e7a25ec4bd097214426f2c0371ab21ac423b829d1f020e12385c4950e15369e6f38de51b4e159476e4eff80aa3bfa158c2b103353e4e2d085f48eab01743aa4f918b3a0e0a7c7c4090c193e3614782e89f170fbc2304f89838e17ea7c3c5d303813e1610f831c9e733ce403a4f838aca139a7c0c7a104a60612796c5c11e593dfe01980749efb1674758875307093dee0e181c1033638640cc4f798b62066a7bbc3f100f53dd62d88198845708ac0cc43bb80a60eea7b9c03300e511162b48460887f10fc28084449ee3097c2e68e749edf097c2cd4f6d86960ba2244c49109111c862aa87210fa93dae14782b69ed317440e04f67852e365a7b2c20b0b113d8e16b81289ec315dc31b4f5f8a9e059a7aec5c10b3e19a42fb4f538b3e17da7a3c2fb1e920bf279fc05300e53bf61a6831c9de7153c0b24ee386d60a22752c5cb1ccd3a1629484a09cf70da40b64e53862e3b52723c52b0875390607d80e69c7f0a3c15c4e1d806a014c03a4e1b8942142c21e4df180a60ee26dcc54d02bd208e205808e8ebb1c3c3ae43bd8b960ef240cc66f0bf5166e2e681c08453169c114416f82de166a081c6d90205204e36c8e3e90230cb46f84809806e3d4a400c5b91df91ffe1978ee28fef015474247ef82ee39ea3f2c32f1c391f8e0268f3e8fbb016c7a347db80963bca3e8c6cf1b711f3e36c8ea4829f14b472041498272052209dc13b029d055609d8154830305bc0c0418782de061a0c2c16f0309052e09c814a828b04e40a241478272051a1c3c36f070d054e09d815282a304ec0a841ab82e206aa1d6c3710759069e0b881a68f9b09b472347cb8db2386a3ccc6d91ca51b9636c86e48dcf1b6437340818f3202023c0c7990f011d163cc87448e631e6439847b38fba1f6a3c5c7dd0f651ce63ee87388e231e2c388470f8fa21c3a3d3c7d10f4d1ec63fb87b08f5b1fdc3d647618fee1d82396c7f70e591eae40487aa8eef20243bb472190321c82386c8190e191ebe40c87ae8ec7208c3b1477990461de23c3c7ef100108063ff82008e4b204c392470590221c122b5c7e50ad51e163f1856a89f71f3c27d47638f9613ea390c7cd09f50c463c383108e1b1e1418842018ec60802040c7210101000638680008e0b1c14000470f8e1e0002388c71100013d6e2bf86389dcf013c78b42ed86f20bb22cbc3791dcd009e2cb80269d430dec75040c38a82030a385c3770e153a761bb8e9c8933016c24c4e9b80ae3a6a073c14101cd083e0bc820e838305dc0e041bf82ee06fa207c37b081d066e0ba819a833305d40cc41bd82ee06f21cdc37707350e861bb83a0877b0de41de429b82f60a6a23ac37d08e9057e09f815e8fc30cc43f0439d86ee0e721ccc377073139de02d8e7683bf016c0ef4e6180be39827acc317062a0b9a7abc46b099d3d5601a83d700f13d4e07f801301553d462e58e7e89830f841bc84c105d93d3e30086369e9b0a1c70a82889e97013c0394f49850e0a2470cc3491c313d1e06e8f468ebf1e2c3af4f4785c604aa7a2c0311d5d3d0e20584409e830b4418e4f3f83ce01ca79ec36902d53cee0398f39800a0332068c0d10bc93cde095800700e539de0bb82e31ced3a5e0278e96811302240664d538986354a096c5cf02591efe40c87be9e4f38b41ab4edd86d605b224dc49b1db90e161b78384835305c40d44efd82e23c9c1208efc838b016c0bb82e303893cd61b482fc8e2b1c543df4e638c061442265c05f1cc5131e26584c69ddb0174776448989121442799c52d09453cc60a68f2f86aa058a796c66f0be93bbe0f58eee824f055c093478390461e0c1884f2b86ca0a22786c5c51e193ca60e3807a9e4f16e422483aa9e4b15fc32d4a15806201d21ddc3790b8a0f8c1dd44a982ee2852252c4a509fe12a2791c1ed00f50e7e1bb839e9e4300c40394f1f8bee3c762b7865a9e37170c2fb4f198a16141c2674f17805e01ca78ac02f00e93c4e154831c8c3f17fc30f4eed8b8a0de41ef8eec9dff) (ReplayFast.packedGroup 6 0x55619f8154a29305041488e14a28f149c198913f0291445e0639116a28b1b241744fb58d263ed28a1ccf7203635728a0cee702bd44fe72287e0a27b1d9c3a0513b816a41827e6cfcd061e090a11fcd851912357411f8782a2730e2481c4675847219d41195137832a08e289ac6ad057544ce0669060a263041c166512f8a823a32896c09f0f624022895c067026944a618b8262a24f0ce4844d069211137fe6ff8154a24b0c5c1568232a24707143f7912180ae418278ec56d1e393dc67b887ef00b6057a88fc113026544760fc831ca237067c6ae4f65862e0c6c7b25119862e0ae288bc0c500354456063815f04ce099418b87dd057510b61ff842d07f9444e15c82bb007a0662888c8a3114e16224a2c945128e1622887c2910035443632b865906a204fc2a68e252217385471d82930b11107629683890876127a061c0c3067e1072884c0b501a9418e197852720c6427a883c31d041e1442882c68b0579440e39b8134a17b1b1c85e51018412006a87fc1af018e099238dc71b0f2943f613190ed04cd083e204840b041d41c61a9816a8a1f140c2879071088143ee1a886c70d823d9287cc03b08013d9671d8f65063943de14583170592067413550f58f2243ce38b86d4a1e32fbc0608b54a1df0cd47159082a1db015c0e150eb9c5a0d7a874c06701b1439e00b80cca1cb0a4c18e45b3871e1aac2d950e38ae215b436650e1a1360af286fc31d1c76081c2c450dd80b61fba86dcaaf20fa25d286cc1950475435e18e8205019941b671287508d671acc55b4de39d9e378c02c83fe9bc701347674d739ae641b46f150d5854e3e12869c01302551a0e3418588a1a310cc22f50cf809a4182866c40107ee014c73341bd80a206f2865c3a307ed432605f854102a9431e11a90c5854e0c72861c54d06a61bc2860c6590b1142fe85186e6a17b1b042c450bb8182036285cc091206542de32086649f1f081c7c750b5866a38aa859c7e101d21a2c25250b18e7a41f2857c0bd021a04ea856c6571f1d42ae192900b0ffe20841858796a1530d2c18e422b807208aa853c1150a7e054a852c6151c0a4052851c8210e3a0d7a21dc50b0875405630a9014a14306440fb509f8a4e4082122c641048942763e585271c8a408284dc3170471426611d823904060a1a7b6c28f1ed942061f881f6a0df06240fb504984e20654329c2030469194632886530b113f162db906e8e8f14e43a34f7d8a7e4122100c3291f8904f60168f7c810304f4040417382e608020d8c26d0361411e19690469fef0cc48404f91805a3e427d0c04b1f41384628f8ff6825b0de40964dbd864a3842157cdbf0d9e36f206fc2af01bd41d61bc90749eeb01047ba4fa383ca3e8a0d8c3510cb206c472550478a4a411a84bc51b065215543dd903e9f9f0cc4293873d1c0605247e787e0a12b147c079833102913b560d68ed4a12710ec21f850b0122129c0748144a1230c841ab508f8a42408283ec52520f94236846858905263852846c1b10ca6392a845c5370a361552844c53f021e054a7d2c3491f49421e18b9085831208d27e4c26304ce020c7e44fbf9f7e0ae2841c3251f794206293814aa0ff015c768507d813e052a830c3531b713e6e19a8356859f169c64842cd859e0c2416640df81be3e6a1c2c02d0b3a0e12336c66d20c1135e2d384d6a0f7000c73f507983c60aea068c0d1034d405e2ce802d202d20060258800a0ef015c6c9469d80221a7280bc3830ea63ac2744c637015218e2732c5910705327e73286e6992f00e464f4c87808208b2641cc83192e07346434c9f8b5608c40cc4c99827e3bd22e4c5c90cb508b611690169927327c64c8c9306ca3a223abc7571d6141d60a0814302ee017c00d5073805e02b2838c50f0a06050c05880ab007610ea837c58d039a1792836c1cb1a8d41ae29383310dcd41a66ff835a9f0f017c7c350678a4e1b9a832c13f02c5418e3a288210dcd41862e58f088827104c3b1505f827e41760b286fd02c5416e0c580749e0f180478350598b8e17da82bc13f02c939ae7358638a0ab00fc3585051808e0eb2648c6011d8d323e647905119213bee0a081431df5414e129856aa0a304fc2b28164a09f10541e48382a09b14ec10e4e89827e3a22825c33906b5412608781509ef7174c02f8f7aa08f028c0a5462b8c4618ac2c450458b52169c24f504386b641063be87908c0f181c288503f8a363f1281ec119023e006a81dc4d509b211ac274503988d6137425050378412099a81ac37706f610ea353c51720111a8635086a70b1140ce03380daa06310041fc85c51ccd40be28d9020a05b14e4815c51b20421eec2ab4747817e05543a38558a053156406b90278e621f7a812c3af07ed408e285850709a5087638f815484330874181821884d309d41345021865a02740a54dd59b96334c1e28dd484d306b4132c269062a09923e7c5171cca1f3a3bbc1ad05d505fe34a832f0c2e1b8c40d881d0eee1d9c0bf501f8a321e6280ec1fb0ffd406e02b81bca007400c40d50198bbe1b5a80bc5ab03311dce124877308a13f3e0748fcea02b148c3734f9f8d0a3e7a809c8070fc11076124874d0ee10a8e20e84f30aa105fe0bf8217061e0a8a808c1ad04c5403e37682e6a01b14542a8500b8a461f3a804c4050839401e34986d2a00b151437850038f82))) (q (q (ReplayFast.packedGroup 6 0x4fc10191731c323e64876823e8cdf059406a826f1c96080c51982f7031207c471482350cde167c300863708724432519c369146529fe1988e4294670354101826f04c2055c5198a45851e0b92519c0d504de080c13080c722f2055c09f80b51c9606f48ca8a4514661bb40338cc719460b1c6564a45840622344ba917d155e0654319823494672a544e28067066203647218728943301a409a40d581aa05b242ac331231503561b480d48d67024479d45b38662149c8ac42e3844e0c7211fc05b20c103560b68165037a3b74171849d031208fc0bb813f10b2267c8c3828f036a3f548ab82b70d1603a406a81f72286162433f86a305d2356450081210476147c503860f0367388c70386e081ab12740bb8189051e3f540da81b3033a01840f0916b00ea035467b8243818227e206ac13f051e455c42c80b502ae0ba433f85890b4e16cc11d8235140202440fc80d50e4e1ca43b58e0304860bfc7de42e382ca08fc0df828f1e6e08fc0df805b05c607042e690c2847f3b740de86b3031207c40b2813f093a216442a899f047e0a3c1738fd522ae170c33f85a10b1112760c48331093a3f5415b868b01d21f847228e12893b149c1988317210e38a4307915a847f3b74359818903de45ac11f90cf027e3b7424e888ba1ae418224ec13f02f60c5c14890871c521534830804d01063b3400d84391c4908fe09f8edd031207bc8b581f1009e055c0ad807507e617c42f985eb1c7608fc7ea82b722ae3aa4351849c847f06f41458317210e38a40488f090db233e40608bef13f20cec1988ff7047e1cea359c6b31dba06f40b2828f05ca0b9c09f8157022e0474756888b051e32cc6ae8cf70392034c18e8d41044a336a445c28f22ae223444589750df642f418e9151155e06543198751006e08ea359cedd037a28cc53f8abf148a1acc88d8a19021a33dc3fb8d28956f3afc2fb8aa58b861bc2522ca4514ff2a9453f4a45956e055c5228abf952a2a960338cb2948b446c4ba8cb31a5204bc03481131ff235fc5528abf158928ce76e918522f2013c0268a4516aa28cc0868d28948b33dc359c6b3017a446c5225185a2f243c602790ce956f33dc87880c122362ada8bccf211e2e01cc0c982b7062e08ca8b5c189006200bc8c75143832a168415c4ff98662384c3a28ff8a2430fcc2fd50db8c8245e2846c5dd0cc9412623a8510893b1ab42c4849d1c492abe19890db1c8a2aba80bc2ad06393fce3df8e22957f137455f4fbf8b4e0afa7a8c81f0e864252756c04f1d5a01ca79dc7431fed3cde17485d122420702756c19323113aae0268f3a9917461450ac04f02551fee01782328e63036433287310ff506f68ce8c3506d206f48ce8c35142a0a3c7568eab19163a6e82f8e1899170d045358b7d017a322c67b8e9b06393aae8ce8c35142a0d04756828f05ce3cdc7558b7c9e6f1bb47254eab942a0a3c8ce8c3506820b9475681bd14d602f46458cf7063a01547554a159d5a467461a8a15037a29ac79b8acb0686080c4a686fb1902177c6458d811ea243f42e382629ea345f47a88f5d032a3efa79bcb7d22d602f48a14d9b809e3cda0ded19d027e28540de8ead1c322b2c61a834500ce25341478cb31b360b9417480511ed1366e147813f023a045c6cd4eada33a3ab20ded19d142a3ab40de4feb80a2070a0decacb186a0d1403381bd040604fc4a6919522e6320487e85df22fa36040ca8ff2837b06f46594ead86d630d26cdcf2122a1285650a816499f7338465c80d319f535e66cf8d9b0cbe367250ad19d142a30d41a2828f1fd6062415b8279141e04fc0e3894d1292084418e82051a823ab400d8037006200fc66d8cb31af2027c03490169d5b0a3c08b80fb05d21b24631c4e51afd189682486252119285661a8279068a283c09f8189129a1bec50a82031c2a08d471482930c1e0244756802f006e02a40f781f7057e318c2eb868b059e149486186b518de1b44804878b10193ab61018e29031208d48a4813f038e25344a48fc9222e45f4830858b0b4e1f342cf85a9057e117c7568da91a8e0f046f2c02d1bc92856600918703de07c46ae91a1218636242e086bb058e31f4694811f1afe0fd47c98a15057d46865be8c810dda36143258c6e9fd704747f5519f88be35f28cec35502d945f61a8917c837b45ac0de8d5ca3370a2c15e51998c1e11028cbc34f1c2941263169048a32b0d3c32a917321f9464e0608c6ea3230484174518f9c52463618b82b6a317384c3f080e92209462601882b6a30f15341a98f70a30b0a4406e82b6a2d745ac6005183864a1b928c0c6c90de145fe32c8e9ea2fb196432b910aa2f716ac15e51798d6a1bc28bbcf2720f945d60c782b6a2e70d4432c826322e31744861516f86a215347128589222e19641355123812208e27b8d1231ee2430a0dfc3530a9a06fc89190c28c8b07fc3228248a2db0c8c83e516b9596067c5be51698c82459e35a90c2a2cb0ce4864516397fe42744e25161876213521abc79306ad457e27f850b088545760be82be959305ec8874aaf95924054557515b812245663738e451fed390e701873d0a4e3fdc72186e69fdf13f47f75157840e0c728aac71b01b1085e30b81fb042d454e4ae80bd133d454618e82b703261d428a7cad9213e267a8a6c3a508993f363bc876b033e3f328a5c28b0f05) (ReplayFast.packedGroup 6 0x390c66d820f19ca32ca10dc6fb02ca04fc4518095068603542a682290cae1964376821b128e283430b8d831b0e362472786cf0b3e36024a3ce3b01aa025404e8ebf20c642740c086930c3a251c1498c7718c229dc2c48e5519b6064405582bf081612246bf421b8d163ab430b821b1b0508a604a8343027e38ec2a680d5065e430c35a82291912216450686171f6a3e2c7504c89812a0d0c09f8e3b01aa027475f909d0d26251c63b8c8914ed08a606a80950d1619fc7568ebf0c2e3a846c1863d0452169c29686390aee102474386cc94ef29dc66d4f8b991228027bec46b09ba3dc62968389093d3a8650689750bbe360c6c0859f0bee2cee2bb8638965f0d0c76d8f3704cd29de7b88ea0914f047408b801a9147035445188a7167a02541a186fb02ca153453b8b3b1b0e1a4c5978c890dda36243678d7d1b023e2c6bf4c899caa04fc1a190ff1efa3e7259dc0d5131a2cf404a868b1f6e1ad474f86570cb23e6253bc54d167626341988a771912177c65990a51b023394878807b00e600d458e8fa307e62a94790843f1f7e17da7dbc98d20262cf2134ced502ae09a27cec3431c760aec18e80fb220137061578dc09f331a2c83687e12222207c3518743212a2cba7bec3170522445c1334f71806e00e415f4f37862e0824055803722e93ab66408ebf141922964528aca9cdf39bc1334ea19db602ac0058209206e39be1308e138b9a070a6fcc52d1d0d339678b802f001602aa644c06714ed1cbe397835e96f71ad43684ad9996e33e40698cde93df041c89d4915a1e201d204ace7b0129229675f897491430d4c090914490a71aec7db47ff88e614423f8c73702651f9603490ba8ecf245448b801a8ecb0dac67b4749856e16bc15d448d851e42a2161cdfd1ef9090e36782ca8437169c7274217857216ac8894215865e3ef2107c067159507fe0f881f700a239d20dfc20f063902560b686f70129060688e8df881870dac672409ba27a086a04ac16d0302283c06a898d065e267c0fd82430df628341a380c3027e15343ff89ef012a0a3c15c82bb063a05f410782170ece20747de8a0109120dac6bf40958302267c06a898d141e090c37d80c30a9a0d1c506885710a627147b881bf06d60cec30b86d9065e07ec6c38c8919ee3574348868d02ae34a408482c30e1a3e743b680950136191464641bf86761b6419781fb06d632246ae8241037e36143c186ed058a36220dfc6170fe2198a061c1810df628344cf80d5131a07ec4ae9153018506960908a44830305b409c824301aa2b640c08b3d1c860cb40fd8df9042a0a2c14787651801060656c86fb0486060404e81fb0fca0a3c6fc41818a4e0cc437d824301aa2cec0c0828f06820ae415d803d01d2384c7fc8745165e208480a86e7163a183c2968165027e153418e9107041e12345bd418181aa1bec59d88a1114a149c1988ad90272090c7508749051605948c381811c263fdc07780eb012606fc40a86e70c2206920dfc33b0db21e0c0ff81a586d6361c6ae86910d1a32320c0d1870516035419d88a1114a0cc436c8139053a1cec3a28783104207f40ff87e10d221a3473782ad037e071c1b58d5d1a82069482981809cdf28a407780eb191a0dac6ae4c8d834a068c7ff4a2986d6342a3a4c33b0a4e0cc412180d505720aec7e7803d01d21d247098ff9215e1d145978a2910420d1c2a6813f202a1b9c18e8b1d0c1e083c296849b16f7110c04280aa8ecb0cec3c1836b19190856196873b0eca05145bd82149bf30cb415c82bb02fa03a46fc4bff80ce04da3f2c1fb013a0cb409c86d9213e1cec3a08767042a1f940be8bff05720cec8a541bf95ee0a0c0df911b14ed37e6756814496f703a48ae4b35809a01ca56cc0d50df62b62593c54b02bd2c4629e8e590f8a114427b84b295b32df456c909d16f5205e40b86e28487090c0b64727902e1f82121c6f704851ade14791908487035473786fb0d6e283c4c68a0d048627e432587f28d6f39bc37d86b7013a2c4464091930e4e3964637864b1bf22042588ce6f0df63e6435bc0d50d162cf445288a11cda2cec1988f37164e192c3f081031b32207440f8b1d0c26184439687f50e86035c06c8665212a384c04c809300c601a42ec8b2f01d203ac3888b11202615ac29683890d6e2cd2838c5dd0ccd41b63558b2f1f5703cc7fc4f998d163afa79dc54b0242057a59ad03916693cde06a80c1164d030e4fc864b01851c9e39380d69d7f44fc84f4eada27a0852737c68b01aa39ba750d16315ed39be5be899f227e453a721cb3d013a283a6f6c54d1c492a962e08aa49acb030406b4cc7840609b411a4cab9bda036a651cfab026d2b162908ac48ff71fec6a58d6519751fee3fd81cd039e34ea5f7c15b023a045c8364b558a420c8c562c0f302912afe884815e81ab03540b64aaf839a360254ac2a705c51fee65281cb195519be0798e228c4b064c3fd40d58dee035224ec09f028d0b3e28f86e0847f0cc483e40d581aa0d1c83841738662384a000c1730001035606a816c837b02fc06c40d586d2059406a826f0cde05dc10181bd027e08fc0c48e29093a08d442c862510b2062409f81770a9a452470a8293152a39bc8be82cf0f9a0afc22f8ea1006e04042448dac952b21640ab9117005e00dc054845f146734c4660812f1a2508fe06a826f0cde)) (q (ReplayFast.packedGroup 6 0x414a731d0451cc618da7f4c3250c2e3fa484851c58cc6470e3fa87d8a36b17141db50ad863e0d6a801c5370aa91a6e708869b200542a617a90a8893b149424e503f864646d2105c20b21593f26194903e845308a47e44c9f8a32327a8dec32323790a660a08298a3830cbc37251bf802604028dac32d236946f6793814a9ac332dc0e48d609d6f1cf484a4e459c8a402a6fdcfcf1fee0c5c6fd468985261a8c3444d7186723ada0aac0bd02a9333e00580030155073e0e781c91ae10836106860c9997332c6678cd4a377142c28084a2a373156420fc41f06bd0fee7ca83fa9ed3015c7b451b7862e0a3c87e51b586622c1a8d9ce6103e90356003829101f60352720c46f1c8135d61498d74a3630f246e4448d827e12328d7c51b1021375e08082be9ba30c8c0a54dc79b8e37441e28dd6a35b371c6658ccf8786333a6e3c3c70792371a7b4d01b1ed23e322f4c5e91ce9358e2d085a5057132e66a48d63039232e2824c29105264122161c2c30fa539061488e409dfb39dc1324dff8d560ae26cbc5190a36145c4f94d758d46365a243c48f090d35ae23886bf09a5356e28c851b0a2a28126abcdd31bb20f1c6684d3f869a1bc269ec29105790b9e1a686c105cd1c7e1918321064a26420a9c53b0e3e054a662c3391bfd32c685e86f0995b0a3c77e4ca79962329c0e581cf1959329e65381cd1a7932c66ab8d6b03923312654cd5b1952072c0e78cb0995332a40e68d3e9ab7356c66a81c91ae916b62d686aca3570c5c15e4aaf9aba2abc6594a458a9e05b202ac05500ae2912455c321064a22aa887ce3b221e0c728d4c5790ada1ab27f6c3251fd9469e84183251c55469667082131a91468e29d8339043944d615d867f0e931d2489a4d0f9a5a32e40978d0ea3431ecc2ac43cb80d20f2a8aad15506bd340629b84ae99d3340466180d319d1434e00590d2a32b411c7169090a31f04fc8c7815ea327016c268513d82661ccc39a87790e7a0b2c1808ac4a0cf0cc439e8e031fee419c048913ca323149410051818b3e393a8a1c3251c0103260649143178d032634a9180801f003c0648588a31f0b7c18e518b8b3e07c216fc2df231538be19a8e2e9e77001479d469d800a000c06546839c4a1a0c28840c98d3a005c064518b81c24626342829a99a7072c669510181e244028c2c54b092546063498bb8a2eb185c8ba5179863e0a928bbc3250dcd45d634a86e2a2d7018409a51638ada16ac0ff515da1d60802820c28d066a3e6c82082c8a253062c894515b8116453e2968443229e110200ac2330c0216ac31b400f802a003c06446498c9245662ec8664a2a71aec36951518026003406647ed8ebe1fb28a7c38908c1452e17a91150dda42a23b6c2490ee61db427a870ca28b14b42888429094d450e34c8c78a27b183c11d46818d021aba6fbcdf704013ede1988fb6a277196c861512d806e03fa894c0a904654476343847305350b9e14b82e6a2370fc40fa511584da06b41a48e4a85330a6418e51138026001c056510d802602b2726c69b0a3e03dc7265109864645da880c0f7140143fe1959014a1f73ffc7228e10a1af3c9c10050cf831602a411d475d86e21d72860c65f0da11dde6fe8776a1770d348c0468f8d1e1a5c2b550af8d320a927d0c64b08a13cee00180cc9cd70d2c79d4d87835a3e941328269862e09a23aec04b0eba3e823bbc78d212105460a881070eee3b5437691288fe31fc439f4d839b0e39ac6c150a984e6429a807d00f2001429e0d68f590eee055c7d24e6b8b4e39aa16dc2db04c14296896881ca103080c71c8235007241e62d2819a8497073c6c0424784960c2c12350778b4217dc2bc86aea0db169411d50538c1e10fa821ca290a163a9a807c745104238c266dccdb1012342a717d0431c5d3e767ce8d0aa003149c1004fff8652148407c81489ff3183c7ec4fbf806203fa7dbc23f1c8a40527d1c33d214d3de60208f789f3b3c84018800d01fd3e66003800d00e53e4601c8037056d3e2e6738cc101a633fa79bd07905793afe32b90c0812b05b437b80948dd7000c0804217842e1baa754cea901a93ab600b800901553a86354852f0dd53a1e1cb80fd1cd1390e29684430a16129a6bcc0d500660ada644c3c11f2131de2bc85f6849b04fc126409582da0dac0b6836901292cbe2bf85770d9929de26e846b14530e2473449478806110a452c11d2001228e2d38638901f1e044074197832e0afa24bc5d10d9909a63768a28845305e40bb826284371524378420f84ce41dc1314181839e32ca06ac2b70e92066204ac16d012a03541a188a304360a3c0b2813f128e390c5078229041e060434588a5035a403a107c1c7041d08a604a834304360a3c0b2813f128e283c4a688a3045209a464088a1218643ec3a485a70b42125c6bc4269928e025410d828f02ca0354134820e928f059409f821b051e02541a189470dda0c74514c25b05cd251e37d8165027e086c14788a3012a0d0c2a688a12186251c15d82b90452445401e8859141a3e7487d861709ca16ac6ce4947851e02543458ead1d7e185c42c90fb0e92169c24b8d9c845302740c0421b812a0d0c06a8165027e1bec10d8949129a390c66d820f1e6e45cc11490e50cae16240c88d7d08c217c48408d7e84533cdc1a18b2f04ce00dc0178157145232cc0978d28841f) (ReplayFast.packedGroup 6 0x20961378e388f43150c26747678ece246c30e88a88ecf185430b88988e2b34b46c7436d86863b0a03cc027129901ae1a68d868057209c1bb837900f2371c035867706ee0de403c802b1b8d01e603580790cee0db22ccc5490a21123e016871486db0de41bb8cca80f30ddc1bc83c10af615cc8d685f519a901ae668837906ee37241e28dd2804f1584013402b878215ec2b985f4804f0db40358079004e00ac0488ff70e8a20848e5402b80d600ac00c801100120ddc00b859907021d9c21f860f091d1666035807900560cc42c0857b0ae60de42c289170b321d14410906b20164054307841522222514675827b078a0f0c11d8ca103ca33ba2ccc06b047e245a013c1c706ee15643ea873d1c0620940b98ff70fc241ac01280910b32183c21f90f90f42094c0138d47200223140c4909f11310db6035802b078215ec2b9837906ee37144678cc9078e372c2fa86791b1501e601583c10022002403c806b005622141e0857b0ae60de41bb8cc9199a0f0c1b6488580d6223468d802b06ee1cf470188cb1fee41ac048860f087e01b4442488d805601b444648cb80560f042bd857306f20ddc4128dc5078e0db62fc8dd480d701ac1b64889851e3fd2413c3c1119d01de722904680d7209c1bb88f50ab21f5439e8e0302e63fdc3f0906b01d20244345860f1c86427c44f806b11124384465406b91ea15643ea873d1fee0244701906b0c1e05cc07483770fc21a2c721802b0782004400481c700d601dc0e3802b078215ec2b985f90bc613a466a48cb9f92232a47ac02b0782116a478c743047d233e008800900e9209e41388b78a6a1562438c2711c71115e2938fb120d500ae015856108ae40d2413d0fb119d15862b3856111fa15a464e448f9ea241aa22bc8f108ae138447c445780560db680788ce80571564438802b091e23c41bb87d50fb21cf470190530fea05cc7fb87e120d603a404891e50d161664307879b1c8610fc22b89390c2224e4493882706da1a34383864722b121c624785590faa209639e8e031fee1054835402b8ab2123c47883770faa1f5c39e8e0320a61cdc0b98ff720d6243401591e511ea1e6c26e891302e603ac7fb882506da024c3828063022204d23a1c09f1f6514d675b87d4891f23fc3a185350122123c47886dd0ae60dec2c28377013e21c44848ea70d5a373c493487191fe1d0c2478091013e149c29c85570faa1f7c701871d20d6183c1bb843f1b520da41af88de891f123c47f87430a6b46847fb448f812223fc3a18535013e027424745358a4e1b742c085730c1e19cc8358637103e10bc3d985570a6a14ec29c8e25027e21c2247c8ff0e8623c436e85730b0a24d4247852d08ae1ab438185590662149c3ea87d90e7a380c3fa81731f7a1e64074889f1272249c46591ef21c222dc44484918c9638d2247c8ff0e8624d447886dd06ee14cc44c85590faa23d41f884dd0922244c29b8cbf091e425c44290e1118932fe0338e7b197d24d61bd8377088624d4074817323431cf468dc7d50ab124d649a8c9ba342207a49ac33106ee0df43f08fbd0d16129c48648ff8ad20ddc64d88fe8e87346c29386dd0ae616141bb88cf012a43ec3cc86af126a207c252874323f303a40b94d1b8dba15cc2c28567119e025434a86af003200241bb80f101fe346a6e7c6931b9d472e2938799119d42ce39f87c108f940d67d58934922f24d448b852d2069233e04a88ce91ff15742b08e2491eb1cf470190b302e523c647888ff0ab223d419883770faa1cf470181730fc203a434584a523ed414e39e8e0302e611e43f048f986ee0df4294905321621282478c8f911e214ac2b49034a1631a2c074914691f323d4198907d0e8a20843f0868b20a63ef447c505386ee0df48e548f58662414c47888f520fa1cf43ea908b0ace23fa47ec5451c4923d682988f111ea0cc429388fd23f623fc2aa90b10fa923d647a88fd23f647e247ac53d11e947ee26d8fab11f1414e82991fb0aca47e28fdd0350a5647e647f853911e9414e8fc852706ee40d429588ff20a615528fcd1f90ac623fa8fcc33106ee15648e387d50d161cf470181731fee41ac07480910c1e390c8fbcac511f140d61bd8377206a10f430785b3812216ca87cc479070d3d0601790f89a5b36842568d2c85a70b4c7a051f585c202c40098211020211dc09e51f381ee03c44b84a85950a03cc4b251f1865e185c28c86e6a3df09bc53f51ed8b4e1ba476c51e58b2a47927f0c4a11fc2128a8f5c04120ea3dea715c3311c5641aa79fc3ed00f507360198f3e81a3073402280d0a3d3014403951e580524792158c03d05611d760b8875c835705c433e82c70ad61d7c0d54f0b8b220f2478551e78aca13a2827c01f0b1a413a8f2c4150705478e30786e0a3c3185464f40d18b6e034216dc31705b5477e07987f11589477619c853b1d45476e1978617193d087629d8519043932c61a48cb0a34702fc8d151d981e605cc8ebc7bb21151c562ce8714a3ab38548ab865aa3a7102422045b98b721c1a0c3c02d030d47467168172a39f1cf40b951cd8a5a110a8e5c529093d14062858501093d47262a18fd29d7b14b424f47159d7a0e1a375c00d0dd5145628a85370e2a388a0a9c10d067a054a704c52909b63822870c18921c1471e29385510f8e1f82829c7d50e7a380c7fb906b0122)))) (q (q (ReplayFast.packedGroup 6 0x98471c80cb0465240e25683cc91fb03a48e748f98946415424f471b8e36036a475c31f0a4e435a3abc73d1c0605cc70f86e481f30c8c7938ac4808b148407c88f8804300840e480450eae06a246fc5c30d0a162246dc40b0199235e875902091a303c48758144919701641dc48bd8c02172c2c4421d843a0bfc64f48ad864a43ba454c5431ead229e65686cc913f180c043840e8013002465848938012437a447c00915912216004910e90ff0024453487980123afa436c009222d2196004917c90c70024885485980123d92426c009217908a60048228906b0024648483180123ff2328c0090ca120be004903c8c57002431546a180121a823a8c0090ea11dbe0048ec68d3f002434f45898012162200dc009003516e61b885b88d3739fc2bb840e86af0cdc3b7835683ab07547bd45858a3e1a6a2c0c035073515ee2bd858115c6185457545818c3a185c5d5457b975a2bb430c8bc88ac3167c2b045738b8e07847f545618ce218e2298c0351d5d110e23584db093d10e6079814686fb002411b8235010639f210dc34704350b9e8f98a84819700242d58c9080f3001c775402780120b9c75f40199bb633b420a8dc8802f0c8c7cd40098196153c004816c8023197c64f4009802e0d1c1be813f2186251437b80111062110c1b4836b10b2030467c856100f214c42ac87d51c061cf4289882f0032002422f8439086214b411b8101109a0c5c89a88bd004e15ca221c01706fa0d1c09f90c3128a004422145738f3220d221cc5810ae610bc31b4011905e005c2bd8019002200242c2826f0836080c424831d05ba0a6c0e18e29210e10e4766482d868220b242fc2f11d1d216637b887e90930d0c1378e4a907b03a40a4482f8dee158403c8531107a009c417885f108b326c8f8483d90c622b48168930905b0bc47c6482b86d61ff61b48d808ecf0dac1b481f68397072c6a046ef842636522afc36b1b2914c62b0891700f1110e00890e686f735846a343778a3e119407b869a839735740e58d80802f005c065c56100f100ae8d08fc8802f245c1bd8377019600ac32086ef002e157c03c87030a5e14c42ac87d50e7a110c3fe8767208e22146f547fd905e227c0798dea8ecf217c3b38840888720f4449904711bd005e4a28e251926005c22186f500f215643ef871d0ffa23ac449861911bd1ff63fe882b10f21864432482b86722344848882e8ffb2114468886c86f7032c2c085730c7600ac3fe837b00f11ff606587fd128a0ddc7af47fd8b0215cc666863a8ecf217c30c884486ef1bdc3fe80cb06ee1bf437b85730b0a1ab42c0863900f21bb4320884d0ab21f5439e882b105a185c3b3482d915a423c431482b9b4e15643ec87f50cc21b3c42c43778dfa1bdc1bb47fd90be009c4a84377819616042b9863900f2190475683770886210442f892d205a22a23b3c027105d110e3b38951115a1864490437b8aca33aa1bbc37b06ee473200bc00906f60ddc00b80ab08851f6e13c906e819700ac2c0857b0012005c32d80cb0fb602b43fe8ef88197032c42485810af6196c015890310c6080c46586410a3214e42a887d50fb21f7c70187f50e3a1e6441a835f107a09bc71a882d031208d48f188cb0c821a2c4208e350c1e20b484382f71fa9032e01585670b0215ec32d80cb002e0024056816d0ffb080c2c0857304de08dc281c6f70c6d032e46587db0b0215ec32d820306a200ac2b9858511b609bc47e80790a36009c49883610faa1f6439e87f50196140c296831d127e1ab445e882b1c72421c21885f70dda1ff2415c60f08723f64714888e8197009c28d893106c21f643fa87d50e7a1f4c6fe801106f60ddc00b8945019620ac3a3912f05fe235c0a58fa50122223c7fc844291fb14ac82f88fc91b7236c481c56700f1236e2a78702919716042bd885f119601e428d802712a2196c49685390aa61f5439e87af11b614c44a286f710f2468c47548db8406217c0048017015a246c04f907d20120c8c3078ccb11d5232e2b3802a908347142ac437981d202440a3402b8ac205b401585610b0215ec1bc884110be196c465894502c9232e2b08079109214e4218842f0a62218c8ed8825105d21061bc802b0ac201e42c0857b004e210432d8931205a22b4137837d128a10c42178e3890830de43edc531128a0df62b0816486f3158422f802b8b0215ec2b9837906ee196c42083f907ee17dc0f081c70ac200ac1bc801900220df40b2816d0a9a1bb426790a902561f6a420c02b1196236c42080270dee240a465c02b0ac201e42ac87d50e7a21042b080790056009c1918deb120603a446591f68fb737846e98d6f0fb634e21b6c26f06d933ae2c0857306f60ddc756843d087e33362988638999709bc11b4cbf864a4052650c31f1f35234628d832323b922f64318fff11a120c6418802711792afe56280f31945107e20f8556929b0bcc7ea4945827e37b243fc849004e24c2415c87f105524e63208450926b3f0c3ea492799361e6248bc6fb1489244e0608fca921b14b425349098226477a43fc02710fd23fe078813291f33ffc7ef847e90b30dac6d2407990b205b437b807891eb3f7436b48cf864a449a465c37706fa14bc25048c59c5a052244cc28f05e20aea446c3251f350b9614782f106820b92442c0f31219213649f80271099209e083812f157d) (q (ReplayFast.packedGroup 6 0x185448848bd8dfa20aa45dc8431ee2212a45cd1770d26242c30a89369167185483544578c2a115a457c36f06ea1a4c28f8ec1210522ae079847c88f71a4c28f847a8907152c7e94481890213b4241489184f606342f781f6910318ac0af487f844a0ada43dc65104c921e62ac9027206521c61018295046a21c401c801a90eb0b5c16c902290df0c7c0788f270289207e1988c9e8d6714b48a387e101d2207c3598e1a8b0b38442c2881f09e21ecc806486d806e4434080438584da3e92016c02d070921a63fa87610e5a177c03390331fb2084c0e948678dee05b2426ce7d1de120e604a8b9e9063330c0e48d54905f080c1354313862638f20b4c61502d11e563ca80f101ee277a3cac9a901e62e6a301c5a70c061412007c00f11791c0e00789208d43003c648437d801e0df2013c00f004d002600780088d07003c341469f801e21fa328c00f10f118ae007886c8b3b003c4264589801e32322c3c00f1061160e00786508afb003c4174575801e18aa2a0c00f0d411426007869e8a0b003c2c4401b801e006a1c2c3850b3a3e0213ec0491e0109de2028dce8343150c733400f801e323a0bbc6170a3236620b4c52306b1003e00781690df209dc0b641758a76476a0b4c36b02d23654381416986d6003c6ca85830afa15d41a8816904da17dc6ae883911da05d44318c991a6d05d61b58d951aba23b4007826d110215a42ba81770b0e05d435781a10d2a35ca0b4c36b1b2a05a20bcc0bf0a8214220b4cd5d10722244473909d11d9003e6ae836b115e05e40b4827d1aba0dac2c1857d0aea161c00788e70b0615f432d88e10ad2341a13ec1790a0905a60bc879504fa1be40b4479586d605e46ca88670f2a21a447688af123637f43e98cc911c11e566ca817910ce22ac3ca88bb117221ea3cacd95115605e443385190f2a14ec8d181551165219e14288670b0615f42ba85870df24442433c28502f2365437c894911ca0cbc43a47959b2a21a443d88670d4a1e543d98355050a3654455886f19921be443a48b98a76055243ac8b910ea24ac2a081549d7f150405f91429d6f1cdc3c8835e9d5b11ac26d84d29d13173412f8f088dd319cc37484d6902f0c9440b42b18b620ac2242c42b084212142884e7d800e000c09545638ac60fbc2734e4d865e42fa68ad1d71f91337e68a812f19851bbe3778cde9c8b0c7c8204269869a09a271dc33b1f9910e6290843891bf04fc8cb42db86260b6a0bdc17b11bd19a633491809c5f00c47a548a989b622a2496c54b12590ab61a882ac90bf0d0442f44438a52110a716c0370d61061e2ce818690b3168476c4315862a2162712c6291f1d323609f916e82e305c46464e1f8a5a424a5f7c31b17dd37b618990f69bcb16746f24319863241226f5c32722e9375618f8e2e85a3167c8b1424d85a209326e7c53d22990b0e05f82c30ab1372e16583011f351ef628c851b12f11e5e19b84eb09de11443b987bd06061e5a6e3c3470639369614691789b2b05e437a81649b270e248664d8f818246ba6c4c0db0e5a1f642ac42b385660be2468d0eb22d922fe19188d08343357445f4001833e068400041a586960692675c68b19d523f6293832306ba23f47f64d87a186095c8304d618f1e0d7a6aec35502f2058a118c2f3046123f6345878f11fa0afa69bc17b02ea0ae615c90b1056d34b629388d69a4b0c9485a86e48a1b1f1c80143098a1a0c247264d198a763a3267cc33501f11c9e393835a82f304fc0bc4cef8a7614642aa4ceb81d23822666c09d0289332e3698fdd06bd324e1fc81ed07ed323e6498163191e05e60bc817b06a60c72664c51906c1331687a835a9963362469482c71ab9324e1b1817902f6227e647831c906b350465981c91ab920ae0a681628eef148419a866a8a1b1434708471d8eee4322335c32921ad1436410871d21591426662835e890f062c0f742ad8caa1bc2118c1ad1d1d06be82f81ae8453142428684cf0ace415a0d7c3432292080c41581af046a065464941af9962153c4158343040643940d7914904620afc37485a7106a19ac11480a90d5a0ab4339820f113e05742438dac855b0d0c0d7882b04620afc374820321ca169c70a8cb10a9e20d43359149045202a431286ad08ee00ec15682110c6e15dc30191b7038e41bc7c983c11b26055c0ae845f090e332c6a3813d1a3204bc6644ccb9a4a04f469b466b84620afc2d386e91c764524300866b1d1221b40b2483584ce20d41304c938072324a658c6fd01292b2606c90270aad20ae1a18e3b040608cc0c991491c5238644158e6f10da1bf40b2482b840608cc71c85ab10ca0ab620d8057109106be1018343035e449482f831c835f080c0d7823506860ab418e86fd20ad06be01b83432292080c114860120be43940d784370b523bdc56441af8686080c01b9149045219ac0d7856921a106be82f8e190686080c658856d0c663bdc130882b04060d0c65886331dee09842cf8231006e071c83781af00ea0f046a391f51b5120ae54281c2830320ac0c08d4099630d0c82f8203006e4524649c865045132462c488bd0b820fda564c76f04c12a160058003015925463f88172928b14a41c48e5f09c2142c2504155867241a40aa493f88c6129a498d02701b124b6239811909a5248636286bf0b11246e29d815486b30c941ac40cb8406) (ReplayFast.packedGroup 6 0x47c44c589f70c9603043328e3501b2175c4b980610fb70bdc3ed48a7a1ca229a45eccc901821f4c3b5824691772c9458d8cc90faa1cf47fb90950122453c59648b997823f2450448b582ca1bec63f88b9116a2f0c0158a0a916b15643ec87f50faa1cf41a2813f116a2ce48178a0a916b080c13781af218e0bdc45a48b98df631fc2ac87d90fea1cb43ea873d16f2282c015902f17862ce41b5836918da192c060866501b2175c2ef806120de2b1a45acff9158d22c647686e4915f1e346fe90c918d921c628c8a0914fe3ae2435d1db2056282241dc799136120ce3cc8a8682a306b403580b502a11f1e05e833f20991d8e3cc8b46882f161c43842b983120a3c15c40e181c2105a22bcfbd0f8e403216dc0e104de0db416d841780b604aa1e5c14d02c90efe1c8903086eb173c1df43738e06212a1b8c4710a090b06160918719610dbe3b1836f082e115c28d837506e61bdc41d86d902721c8429c8fab12490dbe37b883b082e115c28d837506e61b6409c872110d611dc1b783710ab21f543ec8e030f5a1f841e5868b082e14e429b8833125121ae22b84170a3621aa41dc4171076115c20b851b0aaa1f5439e837506e604e43908307158a24f43ec87ad06de0dc483e83cb123e24041c4836919290efe73383bf11570164830447b869a1b043784417882e11ec433894a907f430c235854d20c220fc26948978d920ab2443c337221111ee20b88870d2a11ea443c457227e105c22b8527040211ea43ec6b51ba921de239801a8e3b0ce438e48618a9615f40af4857840e08147d745019c4e369221ec5010879120e830848300b2022c31580cc90a3185c726484b8a9211ac1a9857d2186057c8c2883f89b2137438c483b8a7224ba41bc5390f9d1ade1a986c90d6d20ce48389251efa23ca3cfc519124d115e22b8763882e05b222bc41710ae115c2ac44b186d60da46bd4457896221441b783710fb21eb41e5883f0faa1efc1aa836906d6115c42584dd1afd12c643b84b1020e044c41b879f10761bdc43085190a6e0dd41b885550a1a1f4c41987c50ec620b23cfc4172339143628c850d0f3112c643b837106ea14dc258879f0fae156243bc41710ad21ce32a911488af20ec37b84568ec71ad4680447b919a105c04a419f833e0b3222bc45710c1105e2b3841688af0dbc1ba847a882f1bf422b841711b201a43b1486b86de0dcc478485d88121412421caa50be91ace75b8a1888af210c20b835f0f1a1f1472c878f06aa058c41f86b306ea0dc41b988f308ae23ec29e84af22d2112a22bc41708ae211e701873d02e633ac3f046b39086105c3594843882e01a42b387638ad21d8a3dac5431d591d8e1b783710ec51ace35988f68ec733446e98e1d1b910ee61db83b90ada000c1ce47438d6a12ba359c873107d115e37a8900882f115c22c86b3082e115448c874310b91ace22b8455082e1acc4838743108d1ace37a84170f6a04fc22b845908aa1acc48f8843213a225c41488c30ec61a9400b88868ec7149c09c86d906ea0dcc3c6878f0ec61cf4701853d02e61f8448880e90d16382445c4829a14638c2359c4170e861acc43047b588ae116422a8417117a21ac43b86f510fa1ace19285230d65115e22b88290f6922760f481e7080120a620b882908ae0dbc44e86f506be1e3c39e916d115e247a414c45709c2227441440458d32011244ec41710e61bd449e487386de0dd429080f321662d52414c4570f691f0e18088528f6b1bd4430445788ae13843da84e109be1b6420b837506e604e429388ab027e239c499900f11ae232444e87c311691ace1b783730c2a3ec480a4457882e1acc4148457082e150c192835506de0dc41b984770a5211ac37c885d06be1e343c78e591c06405442188bb071244e43458847230613ac2258da90c8242ec159482990e620a420b88730d6616cc29384ab027e1d0c80786f911ae230c4708897066a0cdc443c8d31c3222c2439c417117a21cc09f852706aa3eac80788d71192227445a878f0f261cf4701876102e63fdc3f0906b01d20244345860f0df2438449b888711ab42642ef806702fa074a45ac6a5002e22d470c88d490e73eac4394829917a16cc43586f910511ace20b832506de1acc3da86f910ba0d7c3c78e03202a210c457c3891b911ace20b86b3115e16cc3a18910915f3eac49946b3882e1acc29381390db20dd41b988af06be1f0e3c687630a7a2492359c4170a4e04e436c837506e616cc3a1835f0f1a1d8c29e89068b670e24359868b083a140430785b31d4d1ed620b8457915e212a20bc4170dfa20ec3e186f511de149c19888e711c61be4474845711ba1ed41c487450d662084476c68b0dce183c20e47c38dfa20ec1b7837509c2238c29080f308fa1f0c3a290950dea23ba455c8bd0662138443988ab1fbe2b12455c52706de0dd445548e78a4e0dbc1ba8fbb0d263b02414c45710ed1ed619885271fee052404880e901e6239a22bc36f06e6115a20bc45908aa1bd420b8455117a1ed40b0886a8f6b116445e836f06e61ed4292809f08321ec440e816110fa21dc1988ffa8f6b22f40b08828882f1bd41b7837311de237447485230c2a105c3da8745047e20ea3a1c36f06e645b4292874291cf238c4a288dc91cb0c9482548e186621c9c1ad8e2b0d161e3c307873d083a05cc0748e091286))) (q (q (ReplayFast.packedGroup 6 0x147c50489ff0dbe190433285d70bba278422a84e11b251b7e4e1820322e604fc1a890c31c4a392c35a90e3033a218c72289b08d070c941ae87930fea1e3c701873d0df214ac10183591fda183c345820b0d06190453f883b210a1c8a341c20322e604fc1a885452186438c4318683107605cc471856701d246ea2c4c32506ba1e4438b87930fea04fc37c820304da162465686df0a4e28244b987231362177c32086950f051b7e192835d0f261fd43c78e03107620cc3f5886522d238d22c4c26d064a0d743c887170f261fd437c85890a4e28244b987230bbe3f6432086df0f072dec861458986aa09b417d832506ba1e4c3fa878f0e7a0d4437c85450b12190412b815f1cfa3d2c3918dd10122159c6744723941238d44b9458986b2183c105832506ba1e4c396878f0e7a1e343bc813f06a21be4295820321861ad4871872316aa1e0c432886321ca452447e85d103261622432c3250fd6177c6624783864a0d743c7873d02e603a46e8809121861ad47f6868b06b2183c701878d0ef20d444198a93157a237c8a488fd1c8637b4020862a8e47270c4b9806711be036405a8dec800305ec00084070df20c943c1833914ce1c8c52e4783864a0d743c6878f1bfa380c3c1901518a6432452e478398d643245334001880e1be400046b394fe1e3a000c36f02f604fc10188870a4e4574000833506be1e3c39e916d174e32b45f340018a4e457409c813f0406084419286d906ba44241ac86b30f1a1e3c4878c5d174e18443bc873d195a237c4328dd102e629fc5f3828b2186024c04c80eb04da1e0c35a8aad00020b22443c32513da2824391d0a320291ace293832506ba44241ac878f174e183c39e8195224637421b7c4070df21acc1b78b7715ae42744ce436f8d6605ec1b784070d4a1e3c3c9873d0e5a22f406088cd0e46149c6fa88ef11c22c3a391c98b0fe62822359c4070df21aca383c7050e9d1ace1b7817b080e3cbc383899d0d662d944708fab16e51ace034915513de1aca383c2110e0e149c19b86a506b23fb43c787930c1e1a2c39e87f51ba22d540b9809101d21c8c47088e711c631cc3258e3521c22af2391c2110e0e1a943c7873d02e603a42938dd101222d5419b8fed0d160d64307852b0ad21104391884f8ace46ea391c8e718e6310c060864b0e611c1e19b8411064a27dc4278a090182192c35287971b321e343c98fed0c22184c3b5872d0fea091c12480d901ae19940fe80650b6e0294391868d0e0d0dbe20386f9110d00061b7800083570dbc0d5468f86de1a3a0b8c36f02e11c461b787108e0b0dbc382478586de1e122b5c36f0ad51c1e1b787068e1f0dbc387470986de1c2246ac9ed2156262a443c17b110e230c46a8b1b213a27b446ac5230c2a42ac1ac833715ad230e62e90ab166d221e47888870a4e0d544618fb70d4a457419b878f0f262e9c7f683590e7a1d84345860f237a05cc04880e921c2235455648f1941223c4192835d0f1e380c80a89ec91e30cdc4ce488798ba221c5bb41038182192c081417b8c3e05ea477d09f212a2cb2476c5dd0da9239e7d58c6691c7149c1009095176d233603480d891872ddc7db8b6a8c3f1bf420341038c2a040c331830305fe382a0bdc4070df2058c617840713a6239c4618c17213a2c0c0bd809101523fdc39f8737213a2c0c1a788c3182e187c7d59149184e18ac83081071432238a0bdc40713a630bc47388c3182e05ec22a8fab119a309a0bdcc0b213a2c0c101813f1186305c30f85dd11be32b42b4817b10ca18cc89b417ba18638942b390e302f63762473c8e713a523a603480da91cf30bc5af88c3182e3eac6138c210182192c39888e39816238622a88cc8e6301a42ee8730919b13842d948c99bde3fda461c527047e027c30a87410f62402461048bb87ee173c86647f38c9603043f948b9840609c41a7813f0a9a0ab432a9173063a392c34282dd0d9922d619d8e0c90e31e9439280a4880f101c0b6486b8b3a430a30fd00f1721101e2038c7d140e02548078bbe880f059445a84070df60d1409f886b04de21c430f88e114fe1f54664461f84de080c4fb861f199206bc3ec82f7218e1fd47fc897290e331ac29c887090d71bec45e8539199221ac3ea898b166e1cf47db881f116e471c7fb81731172183c596868b012203a445d84e71c8522f646489f682ef0cbc0bb48b9a13e08fc58d4407880e22d23b1c4030122453a203c6fb080e1d8a44cc37f00d217741e747eba01e2f023b1c61f0a32238429c8cc9116e1f4c3ea8e590e7a380c45c8fc91fee08fc83587630c962edc0488ba70c1e03048a7840308a1187e28c8c9b1075101e37d88c311c233243ea873d1c063fdc84a8173047e1f84835809101d21a2c3078899080e2dcc4698b6a880f0dbc66487d51c061f8483585930c1e1a2c39e817301d603a47fb80990126024411f9095119a084487084070c96193432789410c3e1a343f5440786de030466487d90fea1f4c72c853908a2100c203868d11c638d445e81711525238e639914f18b9238663585591f6e3eac3ea8c5318ce237639e8e031fee05cc3f0906b11b30244074868b0c1e234e721914f09cf0e2427391ba919b232429c8d8f0182332459b87d31f6e192c40f8e590c1e114420188ba919331ac84e8b249187267450485590faa1f64701872d0fea) (ReplayFast.packedGroup 6 0xd8c4a582790a9e1c4c2a490dd03ea2a9447944878a9e289c5568a69148a153c243862f07e20f740388a0b011d18be2438aad14d229144a5854f04f2282c27484610c5e19dc8678933011d1e6613c800303162a4a243caad14d21e644a58a450a9e264c1ec83ef14160d8c24381b69327153c5228aad141609e467d448784f2059408c8487000a20ca3cccaad148a09e4522854f141613a467d46c393461e644c94207862e081c17486c30a0929762a58a5c92670f740298e6112652ab652286fb15592af60e284d0955b153c22f8a6894bb04643a88a5c95271d9c0f785eb1ce9121e2438860836f15241b182790ece07d4837818d0fde23f40db822913a5140e7308502950f0f7c54348f195261cf44784a939c061cf47fb8fd08ceb39e428141d985d60ba40ec8674950f0f848d943fb87f61d9a243d187090d29a6522827914cf252c6be4a0b8152282a52ed18f1242133a047c36304f225240b28205011e152c714918f1e31289e73581649417029c4a4490f831a243a281c8f30b8a07d2168c2d10c02140a479c1f511e607ba504c1f503de169479649ff8ea20df24fbc5490fde39848c949d388e21362003c013000e454443041c99a8e33040e48d66906320c46b449c38c5238824d8c057009a07d24cec26f04063f6c412442f92ee2b0445b8acc884708cc11d8423085d25ce2b68f6092b7055c0b2494b86d22912065c203117a032c411818b0532006a389c16506c62c9a0a0c1410e2525260b2836310c1250e7d3823a9283062488c8e28927b05940ab9184926f398476884d4926b2a1478a4933a0b607c2497c04d1e7124ae68e8cd1025e34e2494c36b1489249e11b85ab0465249674986289243447418e447188e2447444942a5851a03c415242b59d7a0ad473445358a6a403248fc101146524661fb803507fd10ee27f843a92231dbc7ac490f840e1412485c0711bad241e2e785c307fd23f637688fc90771aac41d49018c52436247ece250e05113629c8405089923ee7be90b114ed225e2a4889691ef0e5c054843e8e331b2438c48f38b4a17d233ac3170ce923c661d89e723222e8a3ffc1410ffd10be21785108fd71fac053801a91df081c11b48e984063c3a473cf3b07420fe238cc4d521861c64830412380c2220208dc1230236006a13dc18904f608d2471c5a7046923865b880bf146923567b782ee91873b845cb8693171d0bbe14782ee8c5318cc31485048fd71fac00d48bd840609b411948af8c660e2c8af48878e9244d423884d8910324c42ac447f8d2611fa1d0c3a11f2a168c2d48de290cb0d3c440458581ee161234dc69b0a21108e211822315b120f63038e2490770e5475e4833823e055c2be87eb8ea2208a3cbce790e32392a2a8c5190a72192c2a891c31c691e0e28d874ba3424082398c6310dee0002391d0eb16a91b7e22a838909c20fe2368c5dd20e201a44748415079d18c60b686f5000103860708260853f192c76f41d380ce177c5ff81d3053e1b5a313c6310c4e14122b1c56322351a0e29c80c10cd7192c7e5449785ba1a1424b461f8ae23d6a27cc3310a4e18548529014891f1c3c3c24449926a0d821b7c73d1bf50c4627c831082f746242bc857f22750006000840706de000430f8c3102f629a419c88af06bd05ee0008407089205ec30f8c31091e02d4505866b20c2041c1af878f0f261e4439e87f50e6e1c5c5aa8a1918ea3134270838908aa1a0c86186410cb219942eb90cc8d070e2435a88bb0bae199c368860f0d16387a335c3231415123e1af91550f1e1e4c03480670e7a1cb46268569158e035c5058b55013a31d459c84e104da3642224c001080e0dbc0008b79080e05ec2248c6d0182192c3cb83370e62282c1af80f9237a31342b483230f1e31d404884e10e7a20f482144498002187c618410d8672043409d874b1bfa1df43c68dca86df1be463f417b8002187c6188c5f11a2282a000c00102f60dbc224835f0f1a1e3c6fe873d213e256c19c848e8b131154270841c88930c94513833906ba1e346fe90c916490dbe203844900020dbc0bd85470df216241af878f0f261cf470187f5213e282430b91770cce198c28f85d70c8227fc74f85dd0ad227841c484e11175162637c8325166e0d7c3c787930e7a380c3d68fbd165a262c8358ff702e61f84470860f012203a43458b0f1132390a224c00102f6101c37c88c311aa42747db8b1a8003101c0bd836f00020d542248162891f256c86489f688931be4101813f0b120cd42248cad091e09b488a83850c8202d4335852722ba1fac7d58731176e23845ce466b816a28244d88731061227844ff845509c23642247c203027e32b437c841104220d7c3c787930f221cf470187610f5a1fd438b866b0a4e45743f588e316aa20cc47080670bbe074c5ce848f079d19ae504872312e6190436f8fd888932ff45f689c306be3eac3c98bf50e5a1eb43fa88e117b601a42ee88cd079a11243324589827e1be4101832506ba1e343c987911cb21fd438b85890d0632b433584ef09d6149c4fb89b11b7a1b7c320872308a202d41c246df840604fc65689b10d2a282486191150d6a4304391466b864a0d743c987ad0f1e380c39e83591fda20ec307868b0cd637440b987eb11c6024407488e11c8622645ce4683840645cc192835d0f261fd437c86830a4e)) (q (ReplayFast.packedGroup 6 0x198a1d0c335066e2d5a106c40d0419052e81f814a86df07c47bf81f480b3080c02c418d8a9242ec364818c86c7137424941c582420712168ce0305a10b9e2e284ce806300cc018918d0c490b467eb836e852f3b5c81c421b85be17da0dcc5391f9506de2d382bc834b0d0474940cb996a034c66e40a599fa32ec0698ce280b306e402c889e801f2914007854f0a92029485d86c906d2066c0b240a58a9e0594522854f20ae003c101834304de0da40d78921014a15248b980cb02ae069410d90fd0f9a23f20d2c5490dda136441f84d30f2e0f641f0807d1465032e1a1826f0406106c505815f023e032c737419b9cd604840c6c25f05d50296522800f06d21bec2a7845f04de35f202cc2970376105a00fc1b906d9003e52286fb0a9e05945228549031a153c22f801f06c60da41b581b7001e016475580a520363dbc85d40a58a922abc1f7807e80b315241b1836906d61c4c5058e6b023e461c02c8aaf154a0e8203fcaa50bee1694418405987e63dcc0e5401f87f6033c2a5813f1d063cec8a8818d036e29142a786fb08be007c23584dd0a5a120c288401f831a153c52286fb08be1bdc1fd80b5036e003c21785590faa1f64701872d0fea035c06c80630122007c06786f7084619248a88f3b02021bec2a58e8306c60da41b583c10956016416883ef09620eb43d2872500fe015c0528887062e0a4c11b89270c52183c47e8e5d0ba902961738d0a80ff104479d9151019e0844066875100fe08dc4938233014a183c47e819b20d60b047b481a5152d108e4b18a811f7629f2168c4d509a222bc47e405980b20ebc3a882d1124e3894381821a87f7291437d8a4506c60da41b5818d036e003c2a7845f141605942a790570a96001c0af8107023e20cc2118e2f1ee629dc119918d07f5108e238846b14ee00f42114471820e33ec25d842303260fee2ac87d70e6e0b9c09943a18bee0b8e2cf906c85bf0ebc2e184d485a33c2427e422981223622047c36b011d081e2a490ba83b32b344bb823f156106de522854f031a1bec230418d9252299a047c3691af9003e04780cf0a9e415c047800f009a29141b1894b04f2055c0db818d125e01c48a880cd0ea227fc0418e930b0e1b2c0ec41b7811e29144a582790452063604781570a96153c82b800f009a29141b1894b04f224bc0389151019a1d444ff8083046638a449082e32312134c54384d8801f023c522894b0a9e003c37d818d019e11ac13c854b02ae06dc26e8f7d127a134433f85cf22a23cec02c862913fd06de0db86c90cea40ea0c6c0cf20ae11ac1b182790a96055c10384dd09a224f402c91511e7627fc3a88ecd046638a417180ff23da462425283d50319081e0ab854b04f206dc0e2c6c9107d06360ab836304f21d9c0fa818d036a081c16e883e836f140c0e2903a801f023c522894b0a9e003c37d80cf036e09e4114d1510242152c85d86c911420bac18b80571d120df20ffc1210e3106de067827903fe1fdc82b836304522a1c2a5836304f2461c0db81ef0bd617c40c488fd13a508a62a5918703ea07bc2f585f1031211c447e84d283ff13a40ff400f948a1bec2a78229011e29144a582d1019e415c1b182790a96048422f8f3b1d9a003c16f85eb0be2081c11b8f0721750b7e79d915106c609e44d883fb019a1d4425c83af01160df474985110c4e14ca007cf3b22a2117c47383a100b210043a885f106fa3a4c00790ba85a329144a582290f32023c3fb854f08be0b42114ca450df608a2168d151123d08a62a784e9011e252c522827903fe3a0c38c816483ff140c3fb84d5038b41fc0fa85c311e5023e522854f038a023c0ff806f00e21fac009894883ff291437d854f144e023c0e28487129629142a7852d08d609e482b84610a921444205871312923d140c588f722520e5c25386350c6646342fe86af0af207fa03ac46b027a0b7c03a408f8452291437d808e84f7156488187d6811f291437b808e827b00d401884a0811f07142438a4506c6252c13c854f0a9209ec04784dd1d5e1c4a047c45f011e1c4c13c83630a9209ec16f80750782415c23589f7038e0b4426786ed027a0b8471680870312126c6a38de5099904f61e0905708ee0d8c0e3821102ca252452e808703120afc2458d47027a13366818dc51b9a20046b642d187c60f5c0f88189031a0894716831d0d021292047c54904f20d8c13d87130a920b7c03a808f04f20ebc266821b05a213f6477865a85bf013c0298fd284f700bc001818b0fde08ec8c58942838b153c51381c50a9e29144a584870df611ac1b1827914162b6482f846109ba3df41c48a2901be455c13d8509075e17ac1fe427ba0be2b642a489f7084607d40c483db10b2133a0e2c54f144e0712114c54f144d0716243846b148a0d8c4a582790a9e09ec26e879905be1c0444885f303ea41bc73081c51fa6135449b84fd1db2002c25182e119f50716730846b038a016c11484cf1cea297427e85791ce21abc25142df8f320d8c13c845f15b23b2c37b84dd08d615244fb81f503de17c40c48225063a1a0416f8fd309263c347cf84a485bf11ac71682df094a3c34267427b8a9e116c522854f0e26291413c8ad9129618bc2f48701015a081433b906f0ce209ea33bcd97020e02442ac87d50fae1cdc50c88f08bd309e4001818b0ece17a40f7462f948a) (ReplayFast.packedGroup 6 0x209c8958a8c84ef14dc87f91e1134a0bfc3e140818a9e1bec22f8ef30a2e124c29b85530faa380c3e9877909fa101413b82ff060e0c04182872108ca020418189a109d2268c30a88530dc2265434585028607145c24985370aa61f4c3bc8e590faa0d4c09f868312261364501864110a6430c4e386c70d820a3c28186ab112502062498277060e14dc2028517060a1c84234846706020bfc18185530faa1cf43e98779093a08fc07483fd0102214c5ab80b383260bc47b540818a2e14dc2a987d50f5e027c05986a70b2a1cf424e80ef047e10143ec872d0fa639643ef8683122603044a7864d0c9e036c040856b00c61c421fec5170a6e154c3ea8e030e7a1f4c72c84170d0613a213bc517092614dc2a987d70e2e1cdc3ea8e030e7a1f4c72c907d07fa1a0c48980c11422216c26c86410c9a193c22682770dce1b94861861b0d161a3435a85b90fce140c4e382e50bca1b52281c19305e238fa27ec517092614dc2a987d51c061cf43e987790a9a0d4c09f84fd05fe0c0428189fd0a8227ec30a83fb10a61b844b789bf0d160bdc0c491190919140e24985370a2e154c3ea873d09fa0c0417f87d90e5a1f4c3bc809f093a08fc074850918e20fec42980d71b122aec5f980b500c209e42818ad88a8327f480f89ac8a670da40d74503851e0bc443f8cac89fb41f427e4151868e09cc0a844fd93f647844fe44d99c061cf420b901f136911f664581ee882f2f247e48a10836b0a3c1a682f30369104e701873d10a9064e0c4848d040a0d34147813f22ae06540c9859d0d3e430c46a9060836b3f542a086c7036a3a3a1fec9a323c22682156c13908ca2b1421c80f305590fee3eb87170fb21fd42ef8e3521b61b521c9c33510a50de63bc8852864f062445e42e98d6a08c2172c1132255025e3ae809701720202156c47d060e104a151c23704760c5c102818b0d3e0ba213ac0d10e6108660c4894106f20afa0e8c68b22a503460688a448283050407f416b84022e32068c3fb01a21bec7798275001e153c305845f0be605ac29c83610faa1f643eb87610e6e1c5c0e8902b096217f20e8c73d04322bc40e88a7304e60bdc6be41d18bbe019c36a81d1058e04d213ac00f18aa14e410ec9f120562c7a10cc5e91309026e30c809a83370e4c03885f107f9034600780d10a9e05b437b80c38162153c22f863d033615643ea873d208e030a0cdc19b1322187430a855e8337027c299416b8d92081c73d819a81a305ac1fd91b90a960ab435a88970df6086432a86f30cba08f42a780a1082e2f542ac88790faa1f5c55087af0e2e09d436986d50b1e175c61286a70c1e19ec22d83c10ab21f4c3bc90291b1202d4068913120c1086637d86f3001e2c1c2ac87d50e7a08fc4c041b98936096417240c38142028c061417d864e0a3407b90ae81370c848ca830b013505ae2a7816b0372003c37d821d0dee140c26c80a1082e0a8c43c8d890ff21da450e80610cce08642eb817d0ecd136600781b90dee1bec2d38a2c843b28ac05084170dee29b20dcc54f02d614ec28b85570fa637f474687d90fea1f543d7800f09b206e405086190f9e1a9c3318641040e1bdc5f941b9801e136429d85170aae1f4c3ec87f50faa380c72c81b90dee14ec28b85570fa637f474684fd15f6087405f8af283731bec28b86c9040e1bdc320863d037218d459586611b4e1b3c37044d98df6145c29d85570fa6396426c82070dee19040dc8b290f9e31c20dcc0bf037118d65958615165118be1a48ec88c4f3c846bc44d98fa61f546fe873d1d1a1362312c2f1035d05de32581768c3b27ec41b898e8bab1ffc00d42a38a2e1ecc3c582a2814718647dc409ba08e028c04d43fb87f6003c2ea8ad3148a245c5b685590faa380c8f886f716dd17562ea8a450c171bdc6cb45e984022b8a2eaca4507f617a400785f30baa363c2fec6f713e5175600785d48be72c5c3a589e88bd30fec48b800f095617a42f987f31b1e27c22f9c0c10a72155c3ec87f50e5a1f5470187d31cb22c7c44a89850c9623343328649103e1f8456484530bb64144308868d0f4e1e122f4cc55162e42744f445d58dee2c822c3c6ab09490fee25c891707f6161c050841716fe18642ac87d50f5e1a9c5b844178a2e105a2c3c3fb122e003c25c8adb15ba3edc4bd43fb948a12e448b8587001e18f405880a1203a145c3e3855920521f543ec80b50e7a1fd4810895f142215241a390611cd60fec30c90dd048233622c3c00f0c7a161c59f85590faa1f6439e872d0f5a1fd43688b150162264404f843901ae036c59980b500c213741b58cfa8b0f15643ea87d90e7a380c2c387f5047e263c30a90711d663f644c1869312c2262417b84dd1b75169e5158fb712a5161e701873d047e407c4be453386d2339a284c9fd00562ed225dc4bb081d065e35580fd032d140e30a8619145913f630a861915f513a628b86c300562d344598b4a89b3271c8238af8899b2af426744bb8c160c7225cc6f7148906ae1908325164106061b48180809301240d542a586520a92258c53923b5126e1a08ec88927003c398448b809a3c5a1c2c203070908c61a48230835f09bc0d7448786461c9a10ec53b043906061b5818088e3180435041ab8b7a06aa217c51b06463a8a211c2bd0c1e426a20bc7cf201618742798fac881b03cc5c743fb8c32))))) (q (q (q (ReplayFast.packedGroup 6 0x14b40fa8a09154a0e2432d855b07de35fa114c54d06a616e42e485a68203153c6314033a30e430c79286410a9a0d4c00385b7048a356c0fd85e900c243c42fe81f100660644080801b0d5a0aec18b82290582182c2bd8b2a8c1702746c442c1916e204c2bd8b228453163c16081570452208a122d0c30a9a0d4c09f8df9107e102c204811f0036196c0c78aa503e107ee2f981fb18e2363c50841fb8be607ec45b8d8f18d107ee2f9832f03f6163c1228a028bfb3c9455281e50cb615bc356890b0be917a60fa85e9141117ce4c78b3f1f562cc22f4cd7f07de35f22dbd0c30a9a0d4c09f854f0b7217242d385b71bf220fc205815710c203f453b85cd88c235f22e4caaf039643c47b945b9954a3c7a2dbc5590faa1cf42db8a7b08ce363c4bc45b78ab21f54701884512c23eec53a45a794f225dc6c78ab88b2b030458844f586761aec089885309660a2c231910688af07ec29c80c11dbe1dcc3b884ef0f660d82162c40906e5091619d86d908ae3ed47de84f50d6a2054410878921861dac1628244804300846b7458f9392271c4df817712fd15ee060893106c115ae06090288abf0e5c1ca83728a132ecc2848bba8a8303cc5ba452f9c8203ec0718f328a2f045c720451586a639ac10386b70d92048417782f31edd142629c853489fb081441144e99202141226cc5190a3626da23fc02f1db5119e595902f13f91136784856d1c9d10be19c85271fd1107e21f8e91072a217220dc03f0739105e73e86b08827000c07f41d983b20d7a061c11301850ff6178828f1ac617dc82c85c310bd05ae2358598818703c488f86bb0a7a05ac061873286f30c047194009801216741bc43a99e4a11ea1d3c40b00350de67b386508437086c2fd430b85164412183c6470c861a3a022c465008906ce29186150d2606ca182c46508fd0c0e198875685971014060853d0ee5083e20d820f0d3a2672156c59d0de109fe14782bc84ef15a46d7421d85fa18bc17d41d98bbe23d20e9c4010b8a0fe20dbc943062e06da0e8c55316221f4a0b5c1d3040103460128a44818713b470740258dee29142a780d1080e05ac061802d1b2e400c3ea87d70e7a1cdc38b8277004a27cc17282ad03a22aca012c54f01a2101c01680c302d609dc0898d9720061f5c38b87370fa61de429b802505ca1aec36a896d059a04d42eb82f7033a01843ed81f5130a09fc8ed89f0804b00b4061816b0a9e034420382770df6365c80187d51c061f84345906b0b26183c39e817301d603a47fb80250122044c3eb87170e6e1f4c3bc8537026a0764870821d0d761a3436a902b0126018c30882cd0b6e225424741d99b2e400c3eb8737022604d43ea8e030fc241ac2c9873d02e603ac7fb80250e2e1f4c3bc82e50126018c0ec88830e22184435d868d0daa15ac2db82cc84ef365c80187d51c061cf429b8beb137a40ac7fb817320d61f84578809101d2183c345882521c22d445488067159203045f1416b818600b4068816b0dee00b406180d10a9e101c6cb90030fae1c5c39b87d51c061cf43e987c50ef21dac29b8277212e2e0c4608bad022644ac35d911f22a641ac7fb8a19026a0b3425b86d501d603bc2c9868d0126034c03185bf0e121c3c3ae87e90f0a0cec3228fc482d70b2c29b816b170626ac5c68335085d05ae29b816b051a0c0c19a8ca106f21e32181d09713990b2e16589ec82d7425c4de41518d3203dc28a414785ea0542061c02d01a2051c779816b0dee0c0c28d83050a6e422c20f87d50e7a146c37986f7091a0a3c0618aff065a423c0a48c1501d23a84354860522f618ea061c6f70de6306c2a6813f069a030c1fd8a9a860b1bdc318416b828e00b406886f702d60c0e8dc89cc82d7146c16590030faa1cf48dc816a85972e9c84b853918a50a8e15189ab01ee27aa151c0f101e62e9211bc3a70752123a10cc28f0326104a0a3ca451b2e0d3401680d10002400c3ea87bf1c063bcc09f8219051e123411b814713e647c44c285030166455c102868b01d2388c4f580fd0d561a7c2ce882c828f197414782f10f7e1cf47e782ad0326140c059868b01d2388c0a38c5b01221aac1b58942846f0a3c17882370df627c211bcfcf0df6319210ccef30a9a365c068802d0002400c3ea8e030e7a0d3413b8201175a3fdc83580910c1e1bec5d5857b07f62a0c17a8279054608dc83386c10d8e243a0e8c2f704f2074410c42178a5e1aa410b42ada0422c820b5c16b139909de4f9850d1355074e07887f0836b044c0878a40820b1a2c15240f58d3e2192061c28f22ae06d2016ca450dee1bec01680c281db172432d85cd10bd00b60168a44812f044c8a986bb06761a2c8cd82ca8103044c45a402d8dee3bcc09f808111d20a2c2a780d11172117c11e8517092614dc2a987d70e6e1f6439687d50f7e1ebc39e87d30a9a0d4c0e9802d0a66145c29b85530fae1cdc3ea8e030fa61f143bc87df0a8213642028277139226dc08982e5223e1aec42982cd01ea03b425b830b012d00b613782030ef204fc04f907d093a08fc8c882ad104e0bfc18181af218e431450c81350c1e351c033802d02090c0e4298b8883a7145c24985370aa61f5c38b87370fb21d8439687d50e7a15341a9862522960c0c26c830512f2074c4db43058fb21fd43ea8e030c2a43fc7ec89648607027c24e823f2322) (q (ReplayFast.packedGroup 6 0x153c14e803108c2031c062854b0ab2070c17b82731dfe07d412d82450bae0f6c26a86b504f743cc3eb425b87ba01c443b84d083eb0fbc1f8824483870a74018854f0a2a11842a580330176070c1b4807f869e0dac2e483f300fd070e1f783f106d2032e1b58aae8177097c8b890ec806715643ea8e030e7a09ec0658033205e425453d403392f200cc4b0401d948a12e42a5841109260a74018834f027e0da41b5801d017637e40f8840b10c102ee2a7829d006211841a78b27023e39ac2a5813f01762a941f981c30be233ec2188433084a1664105837083872adc73783171ac502ee14e8031069e2c9c08f81071cd6070c05d834f027e07dc0fa90a1031e2184104903721ca195c3b741c39cde0c5c052c6271d523e4467d401d8a9e11841e0829d00620d3c593811f1cd604fc74a83ef07ca0fc426284dd2186190432c8657003a07d4850825b21ca1dba00ec5590faa380c3e98e5909260a740188e6f03860c5c5578ea9003a3e440528cf681972b0c56084b114e9029613d80cb088e029413dc32f12dd029629c80a5089616ec2df85b51aed09e607d801a848b031c062834f027e07dc12281f48177018413d40a5817608f4132864108960eb43d287a90f3a1d7c0d380a51cca357a122c259031e221210cc05d06c107c62358e8682ef091452340eda3e22872059ce61099900c6779802d806202cc076802d168503b601880b3122e2d2c2a78a450dee2d3428c8559108a1f54567873d1c06003c3618fbb20d61f8419881491fee23645a240b3948a245c01880250a9e1bdc1fd84070a6e07c413c851920061f4c3ea87d70f8a1cf43df8e030e6e1c5c05991d904323fdc0b9906b0fc20244074860f0d1643844698176816715341a2813f0166266c22680ed132902ce2328305032203a4059899484f314dc2a686f7068a04fc2a789a30a36422c3e987d50fae1f143df87370e2e09e42268b5701db0a3c28191570d5603b4435444d8a5a064488f915308c603a434581bf0a2109e65ba85410cde447c345850316ad07c62a784070a6e07c428c82792006476481587d511ba2b521fdc00f03e215643ea87d90e7a380c3d68279205e22dc7fb817320d61f8456d8ad5012203a4307868b11f6390c44c8ad084f32684422897a83e32b743c189a282ef2d4c1728a7c81131a1c14d403182ee00c42a68353148a245c24986f703e21f643fa872d0faa380c39e87d30f8a39643b58537089a2f244db8bb507f6146c060864b011203641238665151a13dc030819d0bae09e40c881f505ea2e22226c49301a214dc007854f089a3eac0b98ff720d61f8407480ef01d60244049860f0b261a2c34688d3175e142446380c10c2208dc3258452889b146429b89ad136a030432585510112259427b80d9048e199413c819100c206742eb81f505ea26921b7c0910c1e11320f8d003211614644db417781a200c42a78a450dee245c0bb84070a6e11f423384570a6a422c815833115ce1f4c3ea8c9f15ca14b40f88e590c1e192c2b5846100aa02441c4894682ef05dc4be8aed0a363eac57388fb15ca2b84034857a82ef0dbc3c189b702ee26b223ec9b712fa476c4da446795d640ac4da4457936e40ac57643758d2626ba1b7cbb3136a363c575436186ea3a94861432f95763eec55a42c18d7638ea15ac743218508a64c391db13f907ee325884083e314b439e8e0302e63fdc3f0906b01d20244345860f088206fe28581be833f1aec0cf880f0da9064608986bb096504060c88dfe80670cbc4228fbd140500c652286f70df60da41b580330a9a0d4c09f80d100620a3c65683a90166140c0809157040a430c2ce86c70d5613a43758d59226500c6007854d06a604fc8c381fb031211f40f781f120c243c40188aa522a23b3c3a890e50c5107ee8c38493001e15341a981fb21861ad48718ab70b921ef480187d30faa08a41688acd152e2aec089864b0b2908a611489770c9625ba0fdd187092615341a986410b7217243de90030fa61f5411482d1152e07ec55d422992ce25bc0fdc1130d7616520dfc52d09ce129a044c0550f6e0d8202ac0c108a100ce068803306d20dac37686fb0d6a153437b8353027e07ec14785150752126c0df87310a6e15643e987d50f8a1cf43df82290a5a144423184b3020e418402a80888453153c3a484e501d2367c15a85f30c9608a44c342b59ab614dc81582b5108a192c23342b594060c1450841fb8d6a1bb40fd852d0a9a0d4c09f854f056a1cc459790e30a6e18e42ac87d31cb21de43e282c10b4e0dbc060856b0c961d8c228444d8806453a1b7c4f515e50b0629b85590fa61f143bc902b05810ad62a6813f0a9e37e420487030d563df42e641fb83f60ad42ac87d70e2e0dbc114864b1b090ad615a864b108a15643dd846686df26248038990856b156442287d50e7a40bc233858f048b0cec22b422996563eac59140338dee04fc86186fb06d20dac019810181da182424d4033a1861134320854d06a6461c0198731020214b42ac87d90fea08a433285d70b6e09140f8806121e236241b780910712457c21f83f1056916de29b85590fa61f143bc91870a9a0d4c09f85c90b6e40ac27a8a708b6f14dc160c4f50b1d08a68c3854d06a604fc16082288b4f13d457c42c18a5a091403085370ab21f4c3bc87c51102030427a8bf0848b) (ReplayFast.packedGroup 6 0x6ec3148165003f04fc1a48203104a0c7405480a7052a18ac00f801a80ab080c1a48e930b0609c41a4805904d100c608d84d2805b06240d88629198d00ae5d6916d136d00960dc808322b500762048702802306d4318400f948a00b406386f70a6600b401580c7003a003c00085370df604fc474828b04de08f426c85570fa61f543ec87d70ef21cb43d687370e2e00940188a7f136a26b402a89a50d76214c36a80b905fe004202ac20304de45cc1a3914b00aa42e44b24031827e23a45e489b7006202245c4911f22a60b0c07480f30d162e8c5de8389121900c6101826f22e60d1c8a5805521722a3200ec01d0dee1bec01580c7001e00042ac87d90fea1f543e98dfd0a6e00b415b826f068e29fc4da89551f4626940a3803112ca190471a40c78dee035400e802b005a1bec2a7802509b2031c06880e512fa2b942ac8331116e14e43ea8c9f15ce471c39e860f0d163fdc0a4820b012203a4721914f072e0e542058373037d0396258909d1359035637b802b01ea039428c801d005a1bec06a8a1f15ca14ec67780bf0fa61f640a98dfd0e5a2b7c874814714dd03d601586fb01ca146400e802d147a14ec67781530fa61f645c38dfd0e5a051c5458067037a2eca072c01d005a1bec5e48a3f15da156429d87d30fb237f44348d19151a051c5c440d582ea056a068c01d176626d48168aea818f00744db8aed205a2ed2015c6f71de60094016854d027e0a741a3802b0926080c4748d150ab21f5470180c70a320cac2c286e50dce065c345860f104a02a405380d1011205048a240d1852a03d2063c025005a1bec68a85590fae1c5c39b87d90f5a1f4c3e2826f040645cc0638537053a0d1c0a882c3032e279c2968389031a27248a5805501a225e2015cef3005a1bec072800102ee1e7c07280010a9e00ac4e48991142227f42ac85390faa1f643ba886902fa09d406a827306d235f46bf84dd08c103962868d150ab21f5c38b87370fb21eb43e987c5018e14dc2558025132221a40a88275058603544f3852d0712063407289c8831b454c88f81910d1603a449f41779cd604841b4818c81cb09cc17a81ad1afa158c6bf40c78a1a2842013d115035a009a02ac203104a417c4924031840609bc107402d8dee00c4016879f004a00c401680e50df60154249802b1346031c03e863f140a03dc34c8d1106ce345a063ca1113fa14e40634055804a00c42a6802d027e1bec68a8a11134605442ac8a050fa61f643eb852d1cb21cb43d687f50e6e1c5c16189e7071227f43258d6500aa198c04884030c1e457c28840c78ab21f6439687d31cb2153c114864b1aca07ec1b78054806300c40638177001e14340004177801e000468a85590fa637f44af8d151236268a063c79f0df60aec2ac87d30fb237f40638add146a21a468c8a8116ae0bd406788e10ec9031e2ac87d51c061f4c6fe87d90df6246c5168869018e298c13d864b05ea05da161c0691432177448188ec84f7033c13d876485772dfc536833f0e8e31c215bcbb5058628fa13dc0c1017a298a0d7c1af0625074624a84e28173044c29b855303a21f4c3eb80b90ef21f1439b82cd096612dc172813508d201943ae427986221db2134c2711c9509863258ddc84bb103412dc0f101ee27420e8c53703a1091637684d280ab14e402a42178a3e0c120e1c0311691039614e80308113039404441b9814e13f20d7c317092d067e0ab82da83371bbc6a341979ab626bc502844913e9063e8d28d9c82bb14047cd415b947a28e42588a3e822b04540cf4123862a1832080c807238103f6345841c81db0a3c76a40d59406476c502401d8a9e00740b240d1812221e2063ca1b01da284a062c615201102ee27f8fe6814b34e42568dd280ff1bec0b6401d922e007406840338ca211b410b401d948a0dac05280d5003a12ac14e8031069e04fc01982f70176390431580fd031e39540cb918d056e1a8c03f8651092e430a05dc0a5053a00c401982f7027e153c06a81b9018e031400e84ab069e139437b83611b5a118405d90e5110a45cc0cd86cd038502ee29b8d5b0aaa02d412e90c30d6a048c12285d704f500ce1b4829d0062029406a813f037200cc720862b003a0d3c0d7815d0dee02ec0cb8ab70b9209d403f908b04b61f5203fc317052619441314033803a12ac2a784e5053a00c4052854d0dee02ec1b481af006617246d6807f0bf503560ab80a5a0c2029417b829d006209cc0d7801d09560d3c09f854f02b639f486980e101aa02ac78181010dee18e48a7850b042e430c13287dd0ba23a0415d42178dda1a24328415b84e642a40d686ed04c9035600e84ab0a9e139414e8031014a041c17b8273035e14dc73e90d301561bdc6ad85550fae1cdc8b58cfa814b0da4830829d006204fc0528cad04d20dac77e90c2814b0074255829d006206bc05280d50256016c50a836b035e0d3c130815b062e085c13c8aaf04b6346a13ccd63156d096e12d827592f225dc4b784b112c1096e39e825a814b0da4830801d053a00c41b581af0956153c272834f04ea0a3c45280a484eb39f475480e1862e038212dd02f1f9e29ea00ec9170039091617b8244803b09d43988a45003a023a0fac46b027e14b42cc84090abd070e32890c2803b12e45228493053a00c42a7801d018a031c23081c309ba29dc0f882788387))) (q (q (ReplayFast.packedGroup 6 0x101c4e58c110662149c37287cb1c621b9c3458afd1716183c7e044078efa1e4470b8f9a865b0cb416b83db020e067435d82cd0efa1e441b4835f05850db616b805b1c2639dc8618f6285bb077c1a183ff05b60b5c0ce810705ba312c5ef86bb059a1dfc3be874d0f22063437a8c5117be312c7d18a5902c2279460783311f350b7637c82dc868f0d44802434385ae07746cd42db83be0b5c1e08d5703ba2132039c07300f6014c1fb4259a01e06920bbc2110c2e360a02cc6f7068e0f2c1a1817d027e153402c81a504b205dc47482db02bd016609f818d1f6e403c0e182af04b201641b6426f86d6063411a81c30bbe09bc3fe434381fa403c15b426f84de42047ae859f095d0c2e8a9830b10a50bae24b815a811b023418e42dd857605b2152c68b1bee0a9215dc6fb031b467415d86f7012a056c203900f0319098e1b5834905ea06b416e831704c6059437690a685bb256c17a8ed484bf05b412cc36b027e256c1b4825f21860964729834284b3096416e425f84be1bb41754405880a1062257d0591091129e34c8a04892f1a5434c8c7a86870d0c376826284bb403c51b425b84ba096c4d3403f888600fc70443b782b603c41db449598223edc4e5437193be30e46228fb7188d0c165ef89e5181e33e46224085810a006a13dc0f3053d028604f80a101f9083e13d820f06e243ec18244938646231475d42339b22376466881eb050d06de11d81b7046511f6179888888d314747f9878e88473fb41ac868b0845119665f89ea889b18cc22644579e3a3c9433685cb10ba1102226c38b1dc9073e6a381cf19a632ba225c2bd051e0bea224c2fb195a0bf2156c34d0559109654d896d0e462aaa20ecf0500ba40c20e9c4a503a63a64200431b8636215a0cbca030d26284202bc42513e2107402b81971f563164423878f11ca223452f81c517d1015e62e8f3114be0d4c0cb85450646107437a900f0a4e056c46b8b1f00ae1bc435a90130d1611245f48b2f21c60cd47cd81130c6e46f43c8895101221cdc07490e122562ac2224c13f064638641ab8b6d01d2474475d405798ba107429388d7163e403c0ad8f3114be0d4c09f81970a8a1bb422481070226057c5f48e191eda0bbc17980570b35112662e841d0a4e235c58f900f02b63cc452f813f032e254407484490d762fa41ab8e190d162db419b84868893159c2b48de0876f056c07b8a0286af064c8d5848c86030c3c180835704910de62cb8e7f076e06e40018860842f3ed41bc880281fb085c224895302c211244a9898108ae263c1af87930f221fd438b80fd13061774846864122ce1b5207ec21708ae263c4c0835f0f1e380c37a89912106262465f8985089a1e4438b878d1cb211244a984e108aa22c427784eb08ca1ad4861864101fa262c45489870746112a07ec4ab08d2175c33480fd0dad11a61c4840107ee43c4752446588ae263c4c0835f0f1e380c10b86f51322420c4c48cbf130a115422684e1116213b427583890f221c5c3c687c508ca11a44c586d5095e175c86544698dda115c4c7898106be1e3c70182170dea264465f8985210626241c4844912a6151c22a8529027e07146fc86bf20721b1422184090a0a180c15984678b423b4a232c457131e26041af878f1c06085c37a89912106262465f898508aa113427088b109da13ac1c4844912a614a43c687c508ca262c0e2903908860acc6db4465896636840838d870509115e37c8216889b085c37e86f50e3e2602224c2171e621bf44c040ed85e603b20bfc18d02fe06f2223ce0520d510ce2b68b3a8543261430b89f28147263c05189f084eb0a3407882a082fb0c4c188900f02f9056e13a815b0dea2f220adc9b502b628f413a843302c22e52219cfab177609d42b485671ac209d429485270e7a380c1818dd122da41ac285809123322eaa0adc15b0dfa09d2007c00f2201032600780c88863003c41c4425801e306220ec00f1cb510360078b7c880f003c64043fb801e283a1f9c00f13890f760078b8487b7003c5ee4385801e30021bec00f14c90dce0078bf686e3003c614432f801e31e2196c00f18910c7e0078a068627003c4ae4311801e28ea182c00f18690b0e0078c0c8577003c61942b7801e2ba2157c00f17510a7e0078bb8852b003c5df427b801e2e4a13ac00f178909ce0078bc684d3003c57b4267801e2cf2122c00f163908d60078a888453003c5654217801e2632107c00f13a907ee00789e2837b003c4d941bb801e28020dac00f12e906c60078c6e835f003c4fc41a5801e267a0cbc00f18c106360078a0c8317003c5d8417d801e29aa0bac00f189d05761968ccc82b7003c5ca8bc50dea2f24472878d1bfa45945d94155835e3a7a041c9d9013e307202ac4e1094900e686683b107ed005688a803904da21cc00a4039870a020c136820302aa015411a803901590156316905f00a905561369115070a06b41018083150a444c766907306fa062c7a7859f03e5005610180151c7100c6364803082a71b148bf4151862a099a0a3c40509f63f2a0a0c6ed041a1c0a08dcdc10d161f441578dc281eb33448d88dd881cb152412240d5863e0572068d0831c0e085a04ac00f0129031e30b861515fd02e629f8154809714f432580c1053e19ac33182471c6a199432284530c921634310804b0fda06a202cc203034a) (ReplayFast.packedGroup 6 0x240598e1706ba1e3c701802120d6183c3f0868b0e7a05cc0748ff7012238c48d387cb0cba41f48ce835516120dc45cc884721c218c4143813b05a20d5c17d40b98042002404d80b9146202cc5b4835f0f1e380c39e865d06aa1f2c7fb817320021f848358ad1012203a45a0868b0c1e0d5c870828705f60b4205cd19d001202e437a8b68817300240a7409ba33a02cc04d86f918a1026e0868337017212ac0598021233a026c8d381ff0d4902e605c810da33a002437c8b6681730d54318919d0df20cdc05980210646052c62885270d4a02e46f98fed06b2124c3c6878f14b22c4c345860f01d21cf41ab8ff7187e049404880c121c20b04553409b8df24672004d19d0df2026c0a680090422047c36e8021213e1cec6fe91650219047e04d8009233a1bd438e8c40813700248ce86f9013629640598a5b213a008204dc0210166467437c8009013634b4628409b8166467400483510a8a0c841aa809b213a027461d835f0e4622fc3c6878f0f26235c3978c4717461f1439e872d10d213ac27680b5028a2aa4830882701f218c40c884b305d2049207cc13f0a8a136c6fc8119023e07c41d340b38dea4672004c009233a02cc15c819d144502ce010919d06a21bd437c8203001202cc52c8a5b1f6e294c07c8153142e00b482f90e482a702cc004919d0dea296c37c8a5906aa0d7c3c787910e7a380c38b81730fc2420c074868b14ae382431881550d763f9207cca5b0a4e457451b40b386aa02cc07c8630829731444758ba081f30ce41919088816746746b8878d0f1e02cc6fe884722ca076a059d19d0f1a1e3c6fe8e0322ca076c8418c3c801346742a3813f047a00840a586f90dea0b6c0598e19042e2e8c7db835f0e462e643c78b9b0e7a380c7fb817320d61f8404880e90c1e1a2c721820b072a0022059c02105b6049419a9109002e1e3c3c68779233a0d3c37a86f90a8e0d5416e863102a602cc8a483050c5621840dc80f8860b0084059830501f102ce39e919d1746211c059430584060c1207cc125066a00848ce8c3b108e03e2182c8df0526270a16ec8df0516214a16dc35505b618c48ce834f0dea080c078835f22ba22fc3c6879109de13ac2938e590e6e3104061812517fe04dc55480d304da24e480842dba33a0d3c37a854702a620a48ae87230a4a311c61d84db08d607141bc84d1099e0494083887c829746740a582b98dea2c520a5d19d0df22c4c0108fb716120d7c3c7814b0e7a4254586414b8a4e1b748ce832306aa1e3c39e8e030296052483587e1012203a413dc60f0d1615a44278e9084bb0bcc15c41ff83fe1e3a10bcb1302b638645b341ff989631144238c50801f003c13d81bc83f7182448841db8dea310209dc325224e04ea0a7cebf16c504ee0b48a5281f3008407c8355060a311c0b48c38821b29546208c3f085e2c2a010c02113ce1bd40fd40bd8d26085c369402183f6008437e89ca804300840fd80bd066a0ce409289590ace07fa05ec10d017a2662086c1fb00421b7470b86f913ca05a41ae91a713b61e3c4ef8e03021a09744ac410d86aa00840fd84db0a8602fc235852b0df227941a8813f0a22102c0fa84431cd21a2c06f8eb50c2e38544c140bf83fe058a05ec02103f60cdc35291a70f1a277c6fe80bf12b202f409d81070f6a1ad4364810d024902fe0108337234e277c23581fb0a52150c255813f0a22100c4ee80bf0df2279205fc0c10d4a1e4c3fa872d0f1a39643b5833702d21fcc32580d904921924227872f00ca07f44389050804307ec37c89e10042159c0fd40218dba385c4f2835f0f1e380c7de89df197e276c3c887170e6e1e343e281fb017e256416d814f03b2332c75a896b0d72183c30b8613130615a447b8d911b5a24540f181db19a200846a3414f93ca07ec05f895906be1e343e287910e6e1c5c3c78e03197e276c36e8e171f7a277c16d81250f261fd41a9813f0a8a1a2c34a89a9051e145c0a782dd13ba0cb44cc8e1510ca03f4083861710a2199c27686cf09650cb614784910fe625ac4a6898285bb14f44ee42db83f614ac88f915301d21a2c251846313ba14f40c8425d8f1a37f43c7884722ca27720cec339064a0d743c68dfd22ca2c2a0aac155024902fe29f83251c0202fc4ee415582aa0d7c3c7873d033a288c84f8958833b0d7c3c787930fea1cf40ce8a3104ba0a3c4ac8fcf14aa0bcc2488a1684bb09744ac419d833a3a6c51b419da00225620aac355119e18c2092c12517961bf41ed412587b604945f0819d05ba0ccc19c8b4f14861be42a2813f17be26ec84e882915de2e0410188df229243940168a8f06be177c3c78793088e380c3fa860f210619947108bd90c8218ac16d815485bb26ec0928be1064a0d541ad87910e6e1e3c39e83db0a4e23ac46b8487237a38ac0a48b8115de1a2c048860f01d24384547807b05f644ac2b38cde85b704945f083db108e26ea0cec12517c22f5c0ce8bdf0df20f6a0cecfb71375049637a83da80b7272c02d8c0881671e540b98ba280b73eac608400180020b5c0ce854900b6461c05980e30249077e1c78032833b00042a48153093236420b0c36905ae0be2000c4cb05ba077c1a183ff05b6016c16b8e8b020e0db419681290dea076c0eb819d230e00040b0840717962f844dd852711ae0d7c3598aee880f1aec166877b1c06)) (q (ReplayFast.packedGroup 6 0x150c6fc40239a9200a46a383f104c6008c6a88567012a09240f981f70ece0b6417c40238ace00a46a383f1194a0f946a1802304c6352c2c883d91a8a011c2da8095017210440dc879b0f4606842568d23049205846a040b98ace00a46a383f1194a02540a683e51a860f646a282631a96055467a80d319ae02e4684812f1a82348c0ba8f0b01ee08d40b0c16103e505d62c885b50f3a1fa46f381be82ab00a46a383f1194a098c6a583e51a860f646a280470b6a055469184ad048a068466b87a50f3a3c2c82784771a9a1b3c3748d4e82ab35042b381571e7905360148d4707e23942014c2631a9600a465281551a8a09cc01482631a9632946a381751a8605546a28c85029a108421584bd025e34242b281d0829b098c6a58029194a05d46a1870b035500a66a08d47005234ec0ee8f768053098c6a582750052348c2618d45029e09ea014cd4723ce00a46a183eb1a9e351c13a8c8509b605346a884bf090a116a0a6c2630d9e352a014c27504c6352c6a3814f1a8a13040298d511e2a335c8f3847709b600a42c8814b029a063413e86730eb235343ce8415070d09ee2988d4284eb3e0c6a342739aa6348a131cd4104c63ba465242639a8e0fbc03442499e6a3502122cef7035704bc684417985aa3c4a0b8c24506be1e3c701835504c62c840d58fbd163205e457882490c621aec0b84249908e03f20b8c17915e20cd413181ab048a0d7c3c78e0316423ef458c87910e2e1cdc39e878d0f8a1de43b583550da61a4434680fd02e63fdc835884701de03ac049863110a6044c172830f026a0b3401080d30eba09242ff817082f3098c122835f0f1e380c59087910e2e1be402b863d0ace05e42eb85df14e609cc369869515c60bcc6df85690dda060a139c6cf0fc203f20bcc24506be1e4438b8179144a1be402b83530f261fd42a286d50d6a42dc378426f8bb21ae436a42638dea09120bcc179162d09466938d2f048233ca039c0730111087601281bc842f0df479786fd1499082e27784eb1f41080665682f3223107fe04b8d910cba07fc64e82511b5a079c1b3821c83ff36b40f38f1083b71c6c1af41d78c2a3f620eac5291fc106fe1e085e483730f041c141a187820eb20cec3c1075500261e6800883230f3c004418b8bc200220bac3c9001105561e3800882a70f14004414f878600220a6c5e30011052e2ee80088063152401840c58a46031209dc32904e904962938302801b0034209411f88a613cc227410f85e20ff46c0410d89761442034c0690011017e2e9805f034103d602090751cf20f448f581d703aa35f2070c2df204902fe66f8d32811303d4200800880ff0e94004402582da1bec044807f017e05b404a80e1067e0c4437b802504e5038604a81c304060dac086826e811305b403f80bf066602541ee833d06760c440e1836b027e153437d820311d245cc0c5818d01121bdc13984f91f560abc137829f22521f342968511107a102c28282990d0a2194315884b01c104361318fa480ff01fc04a82b702da063484e86f704e502fe04a80bf10ce09ca05fc09507960c4405f81c302da1bec012c527066202540c6909d1f6e0adc1578fab053e043439e8e031fee05cc37387e1012203a4307868b004a390c8a781f5037d043604a8fab053e1ca43dc810d052a02540c68fb7055e149c198818b0182192c29e8fa111920dbc6cc410d812a06347db82af11f6062c3f28008817f02541e58311027e05b411e836b017e0844101807f031a3edc53f82af0ef601642a688e907ba0a2c7d58853053e09bc14a8df922521f3420588fd109502fe04a816d056e427415d40b3a1a639f4055409b840203c4651406d80da002204bc3ff1aae002202dc3810011008625b84f1096900260598009021a016c00480b3180e008409282c3012e302c26d80be804302cc00480210276303c0868c11213a2bf424a8c05013600840598009021a30441988527029203a4161852b012e302c2a28ac51812136c23584a102c607d409f81b9011637e204dc0b30012025c605810d18220b0c2a280210e761d146fe8821225e292409f8e310fc2016c5c5868b09b637e40f880f90a5e120a04bc097004202cc004810d18220cc4161907d0e8a2084459809a812f00240598021021a304429382c3012e041c089810f024a292483080b5201e2e2c09d881115fa09742b3811e812f0024059810d00b600240598c050586159c04b413b801202cc37c82c2812f0024059810d1822008416186f9181e403c5c58c070a7a14ac84e8afd023e09740c481250d76254480980e90d16128c231846d096600b43e487c516b21e044018096823f02cc0048c0f153201ec2fd80670bbe3352086c00901661bd416140b38dfa02ca05cd113225902ce01084310dee403c0ba409b8df2303a025c46b1cc5002604d835501720cdc0598e1706ba1e343c9876b1cb21de43fa8009021a18c462083370c96012c060830110a504360598009013600843918c4701720cdc70b835d0f1e1cf483e8c3b0f261fd43c68e59233a15141aa84db02c604fc6fc8c410806192c0608de9089e198c2eb83a30ad2183c0c186ed1151002604d80b9066e02cc70b835d0f261fd43c78e0300421f2c3f091a70e7a3fdc048817301d241ac307919d001209ec3458fc7161a30f487084911545002605c83370136) (ReplayFast.packedGroup 6 0xbec32e82fd195a0814161803b053a01ec0c58cba807708140e3803b05620b847d4823a8077081416381b7007602b214ec1c705f60bf414e82c78326058a14ec211053a008c0c380ff1b150b0e1a6817d154a2adc74c85a505c60b8413f42c1838e19741b282fb050e0a2417e820304f50aee68780011afd0ae607f8d90856f027c655849c850717140404209840a0824141405d80ba025a157c57118ed06d60da869506e90a864b988930c79077e4dc8bcf17aa13e45e6403383be161c01940a18542028404e89f285430284590427983e609e2001c0890006025a14fc46b052b09a414a429b937e27f44e788ad13e90a66789807c824715d4091412583ba049214bc1790881067e35480e9043105fe4fd8c6918e20cc455f40f782fe0a7407b819e852b07cc064428d8812102c28283b50035061e6448753030d09f6144882f050d09ee2468162827b0e2c10740dd85fa0bbc17d400b82f239a409e80dd00350016093892a800709ec1dc846b03ee077464e851100160e7420d8003000909ee74e83990b020e6c2b6907b012d09e60fb81dd00e909de03f8dd284eb05f4156416d82fa05b2091c5050b06048a139c6ed2045006611d8018841b02ac058808704910756303820c800b07740ea8c9d000a1a6a0a1c179028638da025c1f7009509a60fb8081003e0b9a133c1f71ad5012e0ee804a829f37246e9814f1bb100362c4800c8093012400640b981720032131d1c9001907560ea800c84bf3a140064029805200320aac155001903e607c800c80bf017c00642599cae0032124ce47001900fe01f800c848b1134006405580aa0032120c277001908f6423800c846b251400642299152003210ec44300190866704800c841f3b9400641fb9cbe00320fbc543001907ce26d800c83df138400641e189be00320eec529001906c637f800c834f1be400641a18a8e00320c7c6fd0019063622a800c82fb157400641798a5600320bac347001905b61a8800e82cb003429585c11e0e156c32d41618f420032042c0dd02f200dc042412d8dea0032087c567001903fe2b4800c8193058400640958dbe0032040c5fb008617d2035c0891eea1fea02cc1c3012d00f64f79154804b01a406d400d82da025410e812d01920094398836b06d2059400686f71a16105c6948113201e0e12012c025079605b437b817c804b05b40408025053a04b41a28059000e0dac00691870dee02041b48d0b00d603fc7df803d03dd01660b6810f00b2023a087c16d06d61bdc0068081004a0a74096813f06d205d408788e9040601ac68591291d8905d614e81dc821f09a41338e6d1fc501660d0845e803b3a7c00e84c68033063c00c81a4803f17ec0218e48801f210c02185fa801b05b400780950a9a1bdc02c8175025a3b740c682f51a16003409f801f1afe12240d880c1021e236c67b401f82da007c8078024831b05b41b5816d003e1bdc1b4806b812a009480781a680b305b400f80950dee08f437d825f06d606341b4806b034e427402c417582ea10320eec09d0422336a0d3c229025a019c7ce8cb2801f05b404a86f7001d05ee23c819082cf20640218f2c821b023408641538a9a1442096c17b019101262958f42808707742d185f1008639e40f0816702a5010e0ee81670b3e36c40ee81670b4617c40f985ef00923c7411e86ed03ba059c2d085f10ada071c8da8e7f0eaa12ac0218d67025a1d6c3c38db51a6236dc2de867d058e1af2096c1a70b7a36da024c1dd02ce16842f8856d0b1607dc2cb87551b6a359c6d98cff1a6217fc12080491b5a04b46db41f782ce168c2f881f39afa07ac0a9cda91b56054c660407980f23aba0e8cdc919a2054c6e941678b4607a40f685f103ba36446c585a1196e07447768d2b025e34342b6812d236a39fc00686eb05ee110c41f816683bb17c42f7844483a332dc0a98d8c834b05c457f400b8ada06940058e7e837b147c42841bb88960bf20dac4a7136d02360468510835f096c03e88c31a2d06962b78395081d028e05180fd0c320a820cfca0501e205fe5de80f3136d05ee078802482ef01a409a40c982da02060b282bb027e02041b58095037a05fc32e86f707f61a540bb820311d203240bd86810b5e238a0bdc36902fe0fcc6da846108be3df418f819f022634d20bbc65d01fa0da40bb408181021bdc1fd4081834a1bec0c683cb062602540de832b0db20d140bf83f306760a3434a80810e62001c0d7864b018209e40fc817a81031aec040880f22a505fe0b2801f86d6007c1b4810f8df6467a00fc1bb036a0dac37b83fb003e03f437d818d02fe177c087401f835e0aec37b83fb037606d41b5865d0bbe043c0de832b0d2a4064402880b1c061fd437184910c1e007c0d241bb86d6153417a813f0376097c03541bb8df6063437b83fb035e06941d4864b1b0a1bb478e81fb093639cc0de417d812a05f2064c8670192003e1b4800e8193083c064832f03760dcc14f833511d5032606483dd19f206f2064c309070a1ddc1fd400f8c7e003c03e80c91a2d05ee09f8dc702f60a6a0e1c21911560d820dfc4090ac100b610190e5005906e61f083df194d06ae296843c8343116c37d845902d905d612c81c282c315a404441558a520a5c70440a5814a37820a6c8df02c5016e4e8805b139902e61a785472281011e0298f168053)))) (q (q (ReplayFast.packedGroup 6 0x23e64c81e71e8d02364e08bfb17ca3edc5fc4085821e3342001c45d000501ee18b81dd034204fc235808d0af901be038806f003501ce23581f300d2052c13c826919a901b61af87930f221eb439b871700d2052c09b817b0dad0106191804080d7069c611405f93d6451c62d4037806e46fc0554035806a2452029c46f04bd011e07f810f029d00e6087809680273c940be847a8003071c0098001021e063c0d3805f031a02bc04b85a3071a17dc82c8039008e241c029806b1eea32e2035c2fb02f2058c1a5848d17de037202fc0ff0002043c0098097034e3e22029c1c705fa41e441a405182fa34fa023c1c700720bec17e9065038e3d2201cc00100ce06346604031821e36b2000d05d038e00047559061038e00e403d80131e963b9c1c6820f04b2142c02381e102c20fdc2e180311ea5011e0e3803900f641740008f4b071a3b9c12c8409041e004c6cd810f07ee3c1c2cf886a80830cc461b40318bce17b40364001821e00040e380391b5900060e3803106ca00040d382888003071c01c8031021e0d9403d801304e201040d0834f00a2014c0af80b90002011a029c03900f61f8c24581571232091410d4051869e00e413883651f3201ec02887e30916049c12a8919048a3c6c06e4051869e0684138836500f6057c05c8d9b05ae011e122865104f9010677a8031806200d40e3807b23d22cd41c5887a8063071c01c8f29002600c408783f6806300e479f80308073063403d40318062194401c82650ae6171c1a481508073122c12c850b081214142e1807b07ea05843988e970e2900c62cf843f09163c5c028826500f6013c2cf824907ea09cc37687150e6100be26a8630804703fc0574013808200e41c581c7005e069c0188013031a05e40238505017610242208605038e014c0c082890046417c02f82d30951017e0e3805300e5011e0208039038e014c01781a70062004c2e98ca7015a071c01c8053008200bc0d380310026174c65385cb0aee0e2c0be80468073071c020802f034e00c400980390b96173c2e9805f03960dac0ba828680bf071c0fd8507081215b41b48047855a0bea01cc041005e07ec10781c7034e00c400986290c0600e402383e1037202b40394047831a071c8668ee303960da417d82fd0a2a058a01cc1fb038e132c25481e110ea081c376811a806317141ea8f53041d00be0e38047008200bc04780310072004c0c681c700be0a04087808907120e2c21484370246143c2e785d3076606c465386ad05f60bf41a480dd010a06ea02fc10f005e00c401c8041031a071c044838b086e19ec2c18f8700d500be0208013007200c4047802f038e0a2402f81e109961fea02fc041031a00c40098039011e00bc04484291e82071c144802302f201cc02f84cb0ba63e1c7cb87ff10ca058a039c1c705121fea017c1c7031a0f5c1f0802f00e5023e0e38047011d02b61b287fa811f00c40098180806301040c6808f006101b60bc806c806301041ea85c50072004c0c68179038e00c4036c5050ab6188c2fb403187be0f541dd818d0062333c8184031831a0f7c2cf85ed07aa092421d806d0776071c1448835081602b401882fa815b071c01b8289106a343c0b1812105f501b620583bb038e132c2548031006e0a2415d4039802601040c68179038e02a4053803900da17141ef86290876156c28280ad099600c425440ad87be063421d83bb015a032c1b4836b1069032e05380a9031a071c01882fb039102b62d0800d07be06341dd81c7083a40c40648369015903260e1816280db071c0238039008206340cd403982f2010405480a7038e014c1e983d5085200e400984cb195100e60fb83b10ba9004e0e380391eea004c1128041019601b47bc818f038e09ec17d4013838e00e47ba80410716063405d83af0766004a05dc1790a0a18a48e94013838e00e402080cb00da0e341e980531cce3bec0e382b11eea3de4153838d031a05e400980bb1e86006c1b480e702c605640ab8f8515b1004e0e38f7505623de41c68389190e109c54a82270192004c23a80e382fa050a064c01b01920d0413d40c982f2343c0718153025100e60e380410196063401c83b3021e3dcc04440398082071c0c680cb019214142d5820f021e00e40c540c982f20322065c18d02f217141ea85a50a0a0326204855b192e0962036c1c7039a043c0368041031a05e40e3808901ea0e2c1c68f791eea320c557822b045a02ec7a18fef107a14141d9888f0192053414340c9831a09c40668f8a80db010408781c7039a063404480f501950106087806d0082071c03d80c880db071c2e285f90b4a03fc0368679050501b61dd8e7906f501060e38f0501fe01b40e3805302f206940db85b100823de40cc839f0456087c087841f0882173c1b581cf11960dac0e38163091a0bec7c541cf851a24b40b141b7838e014c73c81ce834b071c0298e79190e073a036c1c700a603fc0368cb680d7071c035405380a63d520cdc10f0111062e78b80888047008c1258cb2817f07b417e40af87f20742056c6eb017d00ee0e382fb0582417c033865d02fa0d3401d863d034a02b455b85a5004602bc65e86170426076c60e40af8cba0d340be8ab70b4a069431e9121015e066a056c1a50cba18f40e382c100ce02b405785df19c6368c04e80a2815b177c65d403b838e) (q (ReplayFast.packedGroup 6 0x183c34580270286390c0a580690321009e161800306be1e3c39e907d213a05c42938e0323061a3483586110c26183c7fb8093012205cc07580ef0f221cdc3c687c50e46085c44d8b23002e041c0bb818d041e0e34024869f0afa2bd431886bb046e008200bd061016a455409782b68007000c0968027002e00a41138d2d045900a62908b550e8a208484188d70409009e096800304763eac0ed4017802e04b4001802702b618fc03e82af055a403c1148227008a34840f08630804f0b0c00b812d0082000c0138029042e089c0af835f0f1e1cf4701907d1fee41ac02b80910c1e000414282931f9e064c17d402996aa03cc3a28bff1042420c0bd4027825a000c3918041044e149c12e822b066a07247cd4017825a010400187350e6e1cf43c88ac506be08ea001c0030052056c807812d0066081400b8163004e07bc8ae852501ea015a019c09d117d00a60968017051e058c1a59065004e07bc00181c506be1e3c39e916d00ae06341c481b9001a0814014809d02ba054c0748ce119ca0532006c1ef001900a6179916d00ae0e240c681c5069607bc102815d1afe03a40f6819b00aa00cc07681ad046211b405f815704d61b1c18a40178006005c4688056802f005c8328163004e07bc0018323071200fc7cd87910e6e1c5c035873108d600a40d080e310760b12035d11f22a603a43458054807f009c0dc803e802f009c0f7800302b6403c00b818d071200fc19a8ca110de1e3c0488775020a06aa00bc00302b6403c02b916d0e7a1e3c00b803f825a0922013c069004e015c07f809f021e00fa013c10f02c601ac01380771be2011c03dc167003e430a013c16300d60e5c013807781fe0d4c0e1800f012d01ae235806b01c607d2035c1f3036100fe676893519a1000e087803f00d2000c02e806a80070b0c10d813f03ba09e40f9846b0426000c14f842119a1000e0f9846b000500fe01f81b9054100fe150803f0e62015c04f852503de08fc3a087450f6220843f0868b00ee03a4252837f080a01aa03bc23f0e7e1cdc807815b00ee081c5ff911f02c209740d3403f8586015c0f7821b027e07742358213033e1d14410812d03b6012c1a9900b201e1f84103815b0d16086401f80fb090601ec2be9017010e08e20cfc23f232212740ed819f02b50b0e0c7882a8583052c00780ac8577043c07f8d04856f043c07f8d388563043c690408581fe02120ddc14b03750a8e05182551bb50a8609681da84d309b415c424581fe376a114c069026d073607f8cec818f015c60e8aff139a031c83141c7960e076c30c8122834f09147db89b8800709a4001417d8992038c2be401b845211ac0ee81cd076214140be801a80bb18c407f805c832b0a8c30a80f681eb071400640898ca60654431405d80d212ac07a81c6805f0294017404f831a013c0448097071a1324071801a809f013c02e408f834e023a046c1a70119000e0d3800280e7069c039429f834e0a7a104c1a7041107560d382a08083069c020417d82fa0752025c1a7009509a60d3826882ff069c0bf4081834e020200ec17d003905960d38164801f069c0be800e821b05f408642af834e0baa119c1a704650ab60d383b68147069c0514151834e0542153c17d0635065e0d38196853b069c2194013834e004a14ac1a712e50a360be83628513069c792407582fa01d2143c1a70c3d0a160d39098850705f4413428182fa10d213ec1a723a909ee0be831884ef069c451427382fa2a92138c1a709ad09960d38f2a84b3069c32d4255834e18f2125c1a7138d09260d38c02848b069c5e9423b834e30aa116c1a7166108ae0d38bf8844f069c63d4225834e280a10dc1a7149d056e0d3815a842705f42884207834e2c12102c1a7167d07ee0d389d683ef069c4d041f1834e28420f6c1a70509015e0d3805683b7069c61b41d381220c9a0e8c0ff1bb9073e0c185cb03fd07360d383af0b8a09e400141bf841e06fc0fd4129a186014409487148363069c23582790529007e0d3801e804f24540b1400d804e003205fc56d0b424332006c17d069a0e240c68e250de211ec15686c7117618a42d0800c804f069c8328389031a04b40bc8163038602541fb81651c3202ac05f81b10b42009a0c5c46b218623f40c58466839741840b140a98152029c00d857d22c101360be8353031a22ec0e18aa5015e01bc02681811e2e09120c8c37f032107266928e2b237a1e3c345860f01221cf48fc90e0838f03fc13b41bb81fe043c6ec41b983de06e2026c04d009e36e200cc43f003106be31f81ae806707bc019400b809e002a0a6c10f0299050e0c68142837306342d941b783ba23e2025c1f3009500b61a8802c81c3078407041b1834e41da0a7c3f7029d05b60d3816c82d707740b541a5834e3a620d0c1f303e1066e0f78a288333069c78d418b83ba41120c0c1a70bed05ee0d38acc82eb069c4bb4161834e2a7a0afc1a7158105660d382ae82a7069c7a6415182f2115a0a6c1a703a5050e0f788b08263043c15c412781e644f205ec0bd05fe3ed2091c0ff19e10486081811ba14632fa081c9cf0206265a08ac067056d03d66f88cd080ff01fc00440e785f203fc6d640dd81fe24aa01ec03d0261032e07f8de08173175c0be8aa50bd60d341a8835315362f345ad8115149502b607f8dd88157127c02a846f1f7d) (ReplayFast.packedGroup 6 0x1a2c237863100aa09bc00d806100c604bc069801f015a0f9c0028d04803f1f1432f86cf162200840ce87a5120a1c2200dc00106be1e4439b8135020e455405a81ca802f0b0c00180010e46085c004835f0f221c5c39b878f0e7a1e343bc8323004a084400d86b519961b542ef85db003e063400b893b1586009c01e8133028a018c0328093006e351c758874f0e0a04240858bfb0d9218c201bc18900fa34340f18d12804f0b0c561893b0d16085c09f8323042204e407480f101de03ac07b847d031200b45fd8d47057a2dd41d0818502de0a2c164874f0db61c340d181fd0e09005e1618009000600041af87910e2e006c35a86d50bbe007c0c685db0bb2332c39182170e6e1e3c701873d0f1a0c8c2938ff702e61b9c308868d0122024c04c80eb002e183c32f820f0092041c1c681350afa018c06986311622248c247401f80020d7c3c7873d22da380c391832318b6149c0b9801f0dcd006e161800300020d7c3c987f50e46085c86186410cca176c2ef8663027e00243c887370e5a1e3c39e80250036041c47f81350266018c03280eb003e06340138ff701ae24ec07b8ac3031200b46a38b75030a02dc383402781a6055c15d401f81d20004001835f0f1e1cf48b68723004a065462d842508fa149c7fb8189011a024419a842280370b0c001800106be1e4c3fa8723042e430c32086650f1e1cf48b6872d20c20adc07f810f016a00bc6f08d910e5e03643678257012204bc0a8805e80130b0c00180010e4606ec0048167003e009a000c2c300360004528813f004a000c01b81e1184a00e423581c502d600fc0458045051a039407f804f0106001c17c815505c2339a027c1c503c229dc7be82b303150116161803f0002055c528403f85860004528801b006e309401c81c520c203fc08c803f14ee3df407c8e2d1f7e0acc7c5403f858600045288037004a006c6128039038a2f5423581e1183a001c2928b97054a06da01cc2c3004a000400d8037185a03cc01f81e114a20d4c09f8039031a347414c8dac807303cc00d803703c200040128083183a10e408a874115421cb46b2826916c100de000801b004a000c01b8039185a03cc01fc20316c2309406080ff021e36446828d1d043e088c3758ece80730b0c1018b610c6229440f78039031a0e2461281c307ee192c0b28ddc807307741018b6103f204e460e8525184a0a9c29e80c10c960b2c231830d028d00de3188001007200dc616403985860004528813f008a2e5c6568bd51212044c35d82ff024d00de1618001184a29440e1863106a6006c09f802503de00dc006818d07122f541fb80c30d7609cc5cb88a71bc100de1618001184a29440e1863106a604fc0418c1d006e2e5c656831d17aa0a4408982b702562a140e640378a4a464404d874100c21ec420280ff06fe02ba019cdad113a364200dc2c300022944014800280030b0c0018fb70002292c01482c3004a00040018fab1f6e3054525900f171a001c1a981ef027e006c3768033062e229c14a85c301fe073a019c2c31826292c46f8b5b0c96074200dc2c3004a00040018fab1f6e3054525900f171a001c31881c306a607bc09f90c3003609f405c80ff03fd006e16180250002000c7d58fb7182a292c8078b8d000e18c40f7828f03be1aec065400786a607bc09f81dd08d6071402582a7021a4394148801107220e3c003801a802311ac12f80df0439001e09f816b03de0e441c78483028215f2000c025002206e400386310002403c7d58b8f0bae00cc0c4825d17a2044c35d895120261b54074868b100a0afc0f4906680030b0c0018fab0372085c1a9813f201e2e3c01c8a9d000215c42bc857f10c6096413a803680730b0c7d581b9042e18c48078b8f031a05e40c4825d17a2044c35d8951202603a434582bd1a7a09ec20581c300de00e2003c2c300063eac00881b9042e04fc8078b8f031a149c198802503c2307c28a8007006e00b45ae864b01823664464860f012204f414b8049041e23f4811838d0af900de54e82fb0bbe0902003c2c3042e001c019ca9d02b20002003c35304e6078409f818d005a010c00388fd0152430c14480ba80230b0c0018fab0376059c00f801100e6009e861821680230b0c04085c7003e059c034808502da430c0288eef019e28bc03c801104a100961618003004e00cc0128fb7213a031c51081b9005301ec0dd40258006009c583803f006600a40018027160e0274019814b00d20094039872b0c621eac03f8c248067009c0018033006e00fe12a80b1013a42740e380c6806f000c019809d004e40fc84e8c2d01e62b143a0872d004a06340878ced006e3472019c02716023eac5834027821e0b0c001872300ae085c1a9903f004e0d7c3c7873d20fa316c01f8033177a1e4c04e815d05861cb4012818d042e04fc43480db19da0a0c15c8dad1586018469c889d05e607a414080b308e6013a02bc0ff06be1e3c39e87910e2e1e4c396803f013a00940ae80e9008202c40f78cec808306341c4819b02c6015421d868b04ee1b4c3009166807f40fc013835f0f1e1cf483e8723166605c4004802983de0e240c682b91b5a2274132400980060d7c3c887170e6e1e4c3d6814b00d205dc03980090daa12b4318402780060d7c3c7873d20fa1e4c3d68e030a4e42740b98ff720d6460c0b880e90122))) (q (q (ReplayFast.packedGroup 6 0x97a006c1630006001c0e281c3001e07bc011400b829e02bc02185a11e421292004c00302c6001c0e2812d001e003400481c3071206340f78095029e11fc0df400982c6003c00181ef000e07141c49061023a004408b800b001100460c69030801706340f78e2f1f7e0bcc6d64009800e058c830811d020e000c00781c5001a0e240c6812d03de01044068739026a018481840078006058c007800700120e240c681ef00160bec0e18c928017000c0078007031a07bc6d64009871206340f78353027e11ac0b58f7d14ee00440718409056600240ab828d04c6099c07087030762180c41d85af019a083c40482210ca5002623580e320c203e40058e2d1f15001e001800f03de058c00381c301fe002417d813103d2079c04b40078006003c0f780e70006003c0b1812d000e0004051813f009607bc122400f82c6004c034808506a6003c01a90f1008e0ef417690c2802701a400181dd03e601d404240038586000c10b812d0002257c01289568007004c09f812d000203f400b801b003e0d7c3c787931c061fd443480030c2e06f485588511bd6198c33389eb12e2144c4d786410bae063409881ed2186043c00481830066079c1798287053a16a4216801d0d99000e0878013000203f400b812d003e04c40f6835f0f2621a44bc801b0012079c0f48021031a00cc04b838d027e000c0be81c28043028c12a80b10142048a00fc001002603f400b812d13a2000407e89d9042a20743fa86170cc645a400089d90d26147c08080fc8037005c03481bb010a3c8c0044017825a00040fd822503e2428c10a4013825a0004009801700d23adc1148353001e06ec087822503e20ab4456817f0496145402e4017802604b4000813f002e08940f891a7061222b419b815b049638640fb4017802600041af878d1cb2005c0c6801f021e27d400080090572023c042806712e207a413680970036266a00fc01306be1e3c7019083021e04b400b801306be1e3472c801f031a000415c8dad011e0214033897903d2016200fc18d000207844fe80090572023c042806712f207a413680971346006e1d1864b0182047a009c017025a000409f81fb13a227643498013003606340f089cf06a6377c31f91a90a2a002417d82ab005a09f413089968037000401481fa802700044e8812d13b207ec00b863100420ddc1a58013021e0b02009c9a7051e27444ec86930822084409f818d032623a40878d470026377c0c385ad1b91005e00b812d000204fc00f802703e228141af806d0f22078439b82b9003603a4375807d17fe04cc4bc810704da002415483531115006e0968001003e009c0f88a05002e01b40f0801b036a1a2c15c813f001200ac1a590d504fd00ae00080090d160ae41af878d0ef2272417d83351e6e079c0f4828b01ba02b40838242803704b4000801f004e07c4502801700da078415c81d912f209b44d1801b001211f40f380dd02ae0a6c06082ba804f00944f5811b044900968519082803f005c096800103f627444e689d90c2a1a4c167881d0f621fd40eb8969003e009412d847d0536040c0e980c4804b27444ec869303f6273430a82cf10361f04240805b03c234841388d1e803f07ec4e689d10d261854167881d0fea075c4b4807d10da0c9c0904017825a0004318801701d201f400f81fb13a227340d989d8803f04fc00f828f004a009c06889eb044a05a447483371335009e4f98a0508d20d7a012c01f027e1a2c0cb835f0f1e1e447018737004a2ffc4bc81930401007e00f819706be1e3c3c88e030e6e009488f89c8802f18c40968001002e006c23e81890042007c3458197057a0d7c145878d0f1e1de4701802507262722012c69308c90086096800113a227644dc86bb022602f200fc35f19961e3c35d8e031392420c046401b825a00040da863f0562096c15680f7032a205c1af4017825a000400a8017036a18fc17e81af056207641564017802e0bec0044017832604fc1a5828f22ae0af47b591a904e206941428a851e2e005c0e0824d0111005e0a987fa802b25a40ba896d023625e2004c0ff006100060968000800b02bc0528dad0b4606640f48d9080070d3c4958dad1b72093c14c400180060094000832306be1e3c39e8009002e07bc002814501220054318846b003606341c48a771efa038c0b1804f038a0394159815700163e2a00dc2c3002a18c4000832300060d7c3c7873d000a052427584ef028a02640b98017001245b43c887370eea1e3472c80250422298448e81c5000e315c5f58bad007a035409d869700ce034c758845104a60c1a00ac2c300020c8c001835f0f1e1cf4002814909da13ac0a28099012605cc00b800922da1e4438b87370f1a1f1472c876b004a12ac137911f02662ffc09b811102160184069801b14c224745f58ab30e1200543ac87a516de06a41058247033a190415a401b81920252002c009002e07bc01280e9000a06341c48a77046a066c0b1805300aa10ec31881c3014e11b405f822f08e201340944005858603c4074801700120004001835f0f1e1cf48b687910e2e1cdc3c68779004a0014530802b000e18c400d8ab303b200ec172868b1fe22faa00dc47d03122fac19a830a800b03ac07780e90012005c0f7800100060d7c3c7873d22da1e4438b8e030f1a0c8c2938ff70dce460c092823d0126) (ReplayFast.packedGroup 3 0x3400a820900ce1124661400d8006003c0f780ff1b2207a4018400b81fe418408e8117025a07bc1a9813f001a09cc1f683e3001600440c0828f002607540f2807103d6224c1068018801b03fc83081c503de070c48c80171e950016001800f03de00341c8800507d22cd400bc2b903ce36b2002c1630006001c0e281c30c62003c0f780ff02ae001404b400d82c6000c00381c50386003c0f78023001a058c0018007038a070c00781ef21e203fc005400d82c6000c00381c503860024096800f03de0004006806101fe055c151802f029e1bb436385d70302445411940138d8235d2008c1ef03ba02ac7df86af08da)) (q (ReplayFast.packedGroup 1 0x3fc00580590006003c0f7800502c6001c0e280ff0012002c830811d00020efc34f40018006003c0f7800502c6001c07f80010012002c6c8812d027e) (ReplayFast.packedGroup 0 0x31e058c001800f03de001c0e28009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25637 : (runProg 6 (evenMask 217) (s25637,get4 s25637 0) p25637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  intro h8 h12 h24 h28 h40 h44 h60 h64 h72 h76 h78 h80 h94 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s25637 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3855,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1065,(R Z5173 u78 78),Z1065,Z1065⟩,⟨Z1870,Z5700,Z1870,Z1870⟩,(R u113 Z2708 113)⟩,⟨⟨Z218,Z4270,Z218,Z218⟩,⟨(R Z1248 u72 72),Z5338,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2160 u44 44),Z5864,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4583,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1469 29),Z5457,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),(R (R Z7121 u28 28) u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3305 128)⟩,⟨⟨Z905,(R Z5091 u78 78),Z905,Z905⟩,⟨Z1723,Z5588,Z1723,Z1723⟩,⟨(R u113 Z2516 113),(R (R Z7637 u24 24) u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1124,Z5211,Z1124,Z1124⟩,⟨Z1951,(R Z5726 u103 103),Z1951,Z1951⟩,Z2759⟩,⟨⟨(R u8 Z263 8),Z4349,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1328 u28 28),Z5371,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2184,(R Z6723 u40 40),Z2184,Z2184⟩,Z2979⟩,⟨⟨Z557,Z4616,Z557,Z557⟩,⟨(R u29 Z1502 29),Z5479,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2336 45),(R Z7275 u44 44),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3370⟩,⟨⟨Z944,(R Z5111 u78 78),Z944,Z944⟩,⟨Z1763,Z5613,Z1763,Z1763⟩,⟨(R u113 Z2550 113),(R (R Z7671 u24 24) u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4152 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1167,Z5247,Z1167,Z1167⟩,⟨Z1974,(R Z5766 u103 103),Z1974,Z1974⟩,Z2787⟩,⟨⟨(R u8 Z310 8),Z4433,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1360,Z5399,Z1360,Z1360⟩,⟨Z2223,(R (R Z6831 u28 28) u40 40),Z2223,Z2223⟩,(R u127 Z3038 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4677,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),Z5511,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2397 45),(R (R Z7501 u24 24) u28 28),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3455⟩,⟨⟨Z985,(R Z5131 u78 78),Z985,Z985⟩,⟨Z1818,Z5639,Z1818,Z1818⟩,⟨(R u113 Z2602 113),(R Z7720 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3710⟩⟩,⟨⟨⟨Z141,(R Z4183 u78 78),Z141,Z141⟩,⟨Z1195,Z5283,Z1195,Z1195⟩,⟨(R (R Z2081 u72 72) u103 103),Z5807,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z4522 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,Z5433,Z1404,Z1404⟩,⟨Z2279,(R (R Z6975 u24 24) u44 44),Z2279,Z2279⟩,(R Z3179 u64 64)⟩,⟨⟨(R u80 Z813 80),(R Z5073 u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5540,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z7570 u24 24) u40 40),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3512⟩,⟨⟨Z1025,(R Z5151 u78 78),Z1025,Z1025⟩,⟨Z1853,Z5670,Z1853,Z1853⟩,⟨Z2647,(R (R Z7801 u40 40) u44 44),Z2647,Z2647⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),(R Z5179 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),Z5710,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z232 65),Z4288,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1253 u72 72),Z5347,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2166,(R (R Z6449 u24 24) u28 28),Z2166,Z2166⟩,(R Z2942 u125 125)⟩,⟨⟨(R u12 Z515 12),(R Z4592 u103 103),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1473 29),Z5464,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),(R Z7203 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3319⟩,⟨⟨Z920,(R Z5095 u78 78),Z920,Z920⟩,⟨Z1749,Z5596,Z1749,Z1749⟩,⟨(R u113 Z2521 113),(R (R Z7641 u24 24) u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4123 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1131,Z5217,Z1131,Z1131⟩,⟨Z1957,Z5733,Z1957,Z1957⟩,Z2770⟩,⟨⟨Z292,Z4356,Z292,Z292⟩,⟨Z1336,Z5380,Z1336,Z1336⟩,⟨Z2188,(R Z6799 u44 44),Z2188,Z2188⟩,Z2991⟩,⟨⟨(R Z561 u76 76),(R Z4627 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1506 29),(R Z5484 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),(R (R Z7332 u24 24) u28 28),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3393⟩,⟨⟨Z960,(R Z5117 u78 78),Z960,Z960⟩,⟨Z1783,Z5620,Z1783,Z1783⟩,⟨(R u113 Z2554 113),(R (R Z7689 u28 28) u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4160 u78 78) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1172 u24 24),Z5258,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1996,Z5774,Z1996,Z1996⟩,Z2794⟩,⟨⟨(R Z347 u72 72),Z4443,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1382 u28 28),Z5408,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2230,(R Z6840 u40 40),Z2230,Z2230⟩,(R u127 Z3044 127)⟩,⟨⟨(R Z694 u16 16),Z4702,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1590 93),Z5516,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7505 u24 24) u44 44),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3462⟩,⟨⟨Z992,(R Z5136 u78 78),Z992,Z992⟩,⟨Z1834,Z5648,Z1834,Z1834⟩,⟨(R u113 Z2612 113),(R (R Z7741 u40 40) u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4210,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1199,Z5301,Z1199,Z1199⟩,⟨(R u45 Z2096 45),(R Z5819 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z2867⟩,⟨⟨Z459,Z4539,Z459,Z459⟩,⟨Z1409,Z5438,Z1409,Z1409⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z6985 u28 28) u44 44),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z5077 u78 78),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5549,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R Z7581 u28 28) u44 44),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3533⟩,⟨⟨Z1033,(R (R Z5157 u78 78) u103 103),Z1033,Z1033⟩,⟨Z1857,Z5676,Z1857,Z1857⟩,Z2661,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,(R Z5188 u78 78),Z1095,Z1095⟩,⟨Z1924,Z5715,Z1924,Z1924⟩,Z2736⟩,⟨⟨Z247,Z4326,Z247,Z247⟩,⟨(R u93 Z1286 93),Z5354,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2175,(R (R Z6466 u24 24) u44 44),Z2175,Z2175⟩,(R u60 Z2957 60)⟩,⟨⟨(R u12 Z521 12),Z4599,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1483 29),Z5468,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7235 u24 24),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3327⟩,⟨⟨Z924,(R Z5100 u78 78),Z924,Z924⟩,⟨Z1753,Z5602,Z1753,Z1753⟩,⟨(R u49 Z2525 49),(R (R (R Z7660 u24 24) u40 40) u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4136 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1140,Z5225,Z1140,Z1140⟩,⟨Z1965,Z5741,Z1965,Z1965⟩,Z2778⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4387,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1347,Z5386,Z1347,Z1347⟩,⟨(R Z2211 u44 44),(R Z6811 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R Z2995 u124 124)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4644 u103 103),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1510 29),Z5490,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2363 109),(R (R Z7345 u28 28) u40 40),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3399⟩,⟨⟨Z969,(R Z5121 u78 78),Z969,Z969⟩,⟨Z1800,(R Z5627 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2558 113),(R (R Z7707 u28 28) u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4167 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1178,Z5266,Z1178,Z1178⟩,⟨(R Z2001 u40 40),Z5784,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2817⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4464,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1388,Z5421,Z1388,Z1388⟩,⟨Z2237,(R (R Z6856 u40 40) u44 44),Z2237,Z2237⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R Z746 u16 16),Z4716,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5523,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z7510 u24 24),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3493⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z5141 u78 78),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1845,Z5656,Z1845,Z1845⟩,⟨(R u113 Z2616 113),(R Z7748 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3756⟩⟩,⟨⟨⟨Z183,(R Z4224 u103 103),Z183,Z183⟩,⟨Z1231,Z5315,Z1231,Z1231⟩,⟨(R u109 Z2121 109),(R Z5833 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u128 Z2877 128)⟩,⟨⟨(R u12 Z471 12),Z4556,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1440,Z5445,Z1440,Z1440⟩,⟨(R u45 Z2302 45),(R Z7011 u40 40),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5081 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5564 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),(R Z7606 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3542⟩,⟨⟨Z1037,(R Z5161 u78 78),Z1037,Z1037⟩,⟨Z1862,(R Z5683 u103 103),Z1862,Z1862⟩,Z2670,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1118 u24 24),Z5203,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1946 u40 40),Z5720,(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2750⟩,⟨⟨(R u8 Z258 8),Z4336,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u93 Z1299 93),Z5363,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2179,(R Z6514 u28 28),Z2179,Z2179⟩,(R u60 Z2962 60)⟩,⟨⟨Z551,Z4607,Z551,Z551⟩,⟨(R u93 Z1494 93),Z5474,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),(R Z7249 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3335⟩,⟨⟨Z932,(R Z5105 u78 78),Z932,Z932⟩,⟨Z1759,Z5608,Z1759,Z1759⟩,⟨(R u49 Z2530 49),(R (R Z7665 u24 24) u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4146 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1146 u94 94),(R Z5239 u103 103),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1970,Z5754,Z1970,Z1970⟩,Z2782⟩,⟨⟨(R u8 Z304 8),Z4402,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R Z1355 u94 94),(R Z5393 u103 103),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2217,(R (R Z6822 u24 24) u44 44),Z2217,Z2217⟩,(R u60 Z3007 60)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4660,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1556 29),Z5497,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2384 45),(R (R Z7370 u40 40) u44 44),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3437⟩,⟨⟨Z979,(R Z5127 u78 78),Z979,Z979⟩,⟨(R Z1813 u103 103),Z5633,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2587 49),(R (R Z7712 u28 28) u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4172 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1186,Z5273,Z1186,Z1186⟩,⟨Z2073,Z5798,Z2073,Z2073⟩,(R u127 Z2831 127)⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z4515,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1395,Z5426,Z1395,Z1395⟩,⟨Z2241,Z6966,Z2241,Z2241⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u80 Z756 80),(R Z5063 u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5532,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R Z7539 u40 40) u44 44),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,Z3500⟩,⟨⟨Z1018,(R Z5146 u78 78),Z1018,Z1018⟩,⟨Z1849,Z5665,Z1849,Z1849⟩,⟨(R u60 Z2633 60),(R (R Z7797 u40 40) u44 44),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3761⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4240,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1238,Z5323,Z1238,Z1238⟩,⟨Z2156,Z5845,Z2156,Z2156⟩,(R u128 Z2884 128)⟩,⟨⟨Z478,Z4564,Z478,Z478⟩,⟨(R (R Z1462 u76 76) u124 124),Z5450,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2310 45),(R (R Z7110 u24 24) u40 40),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5086 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5575,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z7633 u24 24) u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3572⟩,⟨⟨Z1042,(R (R Z5167 u78 78) u103 103),Z1042,Z1042⟩,⟨Z1866,Z5689,Z1866,Z1866⟩,(R Z2678 u124 124),Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),(R Z5174 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,Z5703,Z1871,Z1871⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z221 65),Z4277,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1250 u72 72),Z5343,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2162 u44 44),(R Z5986 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4584,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1470 29),Z5458,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),(R Z7129 u40 40),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z906,(R Z5092 u78 78),Z906,Z906⟩,⟨Z1735,Z5589,Z1735,Z1735⟩,⟨(R u113 Z2517 113),(R (R Z7638 u24 24) u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1125,Z5212,Z1125,Z1125⟩,⟨Z1953,(R Z5728 u103 103),Z1953,Z1953⟩,Z2763⟩,⟨⟨Z267,Z4350,Z267,Z267⟩,⟨(R Z1329 u28 28),Z5375,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2185,(R Z6768 u28 28),Z2185,Z2185⟩,Z2982⟩,⟨⟨Z558,(R Z4621 u103 103),Z558,Z558⟩,⟨(R u29 Z1503 29),(R Z5481 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2337 45),(R Z7308 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3372⟩,⟨⟨Z953,(R Z5113 u78 78),Z953,Z953⟩,⟨Z1765,Z5615,Z1765,Z1765⟩,⟨(R u113 Z2551 113),(R Z7673 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3642⟩⟩,⟨⟨⟨Z88,(R Z4155 u78 78),Z88,Z88⟩,⟨(R Z1169 u24 24),Z5248,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1975,Z5768,Z1975,Z1975⟩,Z2790⟩,⟨⟨Z320,Z4435,Z320,Z320⟩,⟨Z1374,Z5401,Z1374,Z1374⟩,⟨Z2224,(R (R Z6832 u28 28) u44 44),Z2224,Z2224⟩,Z3041⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4679,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),Z5512,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),(R Z7502 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3456⟩,⟨⟨Z986,(R Z5132 u78 78),Z986,Z986⟩,⟨Z1821,Z5641,Z1821,Z1821⟩,⟨(R u113 Z2603 113),(R Z7721 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R Z4184 u78 78),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1196,(R Z5290 u103 103),Z1196,Z1196⟩,⟨Z2083,Z5809,Z2083,Z2083⟩,(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4527,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z5434,Z1406,Z1406⟩,⟨(R Z2290 u76 76),(R Z6976 u24 24),(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R Z5074 u78 78),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5543 u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u128 Z2478 128),(R (R Z7571 u24 24) u44 44),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3521⟩,⟨⟨Z1026,(R Z5152 u78 78),Z1026,Z1026⟩,⟨Z1854,(R Z5672 u103 103),Z1854,Z1854⟩,⟨(R u60 Z2648 60),(R Z7805 u40 40),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),(R Z5181 u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),Z5711,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z233 65),Z4294,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,Z5348,Z1254,Z1254⟩,⟨Z2170,(R (R Z6450 u24 24) u28 28),Z2170,Z2170⟩,Z2946⟩,⟨⟨(R u12 Z516 12),Z4595,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1474 29),(R Z5465 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),(R (R Z7227 u24 24) u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3320⟩,⟨⟨Z921,(R Z5096 u78 78),Z921,Z921⟩,⟨Z1750,Z5598,Z1750,Z1750⟩,⟨Z2522,(R (R Z7644 u24 24) u40 40),Z2522,Z2522⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4124 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1133,Z5218,Z1133,Z1133⟩,⟨Z1961,Z5734,Z1961,Z1961⟩,Z2772⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4362,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1337,Z5383,Z1337,Z1337⟩,⟨Z2189,(R Z6806 u24 24),Z2189,Z2189⟩,Z2992⟩,⟨⟨(R Z562 u76 76),(R Z4630 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1507 29),(R Z5486 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),(R (R Z7335 u24 24) u40 40),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3394⟩,⟨⟨Z962,(R Z5118 u78 78),Z962,Z962⟩,⟨Z1788,Z5621,Z1788,Z1788⟩,⟨(R u113 Z2555 113),(R (R Z7697 u28 28) u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4163 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1173 u24 24),Z5259,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1998 u40 40),Z5775,(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z2797⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4444,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1383 u28 28),Z5410,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2232,(R Z6841 u44 44),Z2232,Z2232⟩,Z3045⟩,⟨⟨(R Z695 u16 16),Z4703,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1591 93),Z5517,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),(R Z7506 u24 24),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3463⟩,⟨⟨Z993,(R Z5138 u78 78),Z993,Z993⟩,⟨(R (R Z1840 u40 40) u44 44),Z5653,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2613 113),(R Z7742 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4219,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1200,Z5305,Z1200,Z1200⟩,⟨(R u109 Z2110 109),(R Z5824 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u128 Z2868 128)⟩,⟨⟨(R u12 Z460 12),Z4540,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1410,Z5439,Z1410,Z1410⟩,⟨(R u45 Z2297 45),(R Z7001 u40 40),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R Z3209 u94 94) u125 125)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z5078 u78 78),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5553,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u49 Z2505 49),(R Z7582 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3536⟩,⟨⟨Z1034,(R Z5158 u78 78),Z1034,Z1034⟩,⟨Z1859,Z5678,Z1859,Z1859⟩,Z2664,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,Z5193,Z1114,Z1114⟩,⟨Z1931,(R Z5717 u103 103),Z1931,Z1931⟩,Z2745⟩,⟨⟨(R u8 Z249 8),Z4328,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u93 Z1287 93),Z5357,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2176,(R Z6474 u24 24),Z2176,Z2176⟩,(R u60 Z2958 60)⟩,⟨⟨(R u12 Z522 12),Z4600,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1489 93),Z5469,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,(R (R Z7240 u28 28) u40 40),Z2329,Z2329⟩,Z3328⟩,⟨⟨Z926,(R Z5102 u78 78),Z926,Z926⟩,⟨Z1754,Z5603,Z1754,Z1754⟩,⟨(R u49 Z2527 49),(R (R Z7661 u24 24) u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4139 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1142 u94 94),Z5230,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1966,Z5743,Z1966,Z1966⟩,Z2779⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4390 u103 103),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1349,Z5388,Z1349,Z1349⟩,⟨(R Z2212 u44 44),(R (R Z6818 u24 24) u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z2998 u124 124)⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4651,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1553,Z5492,Z1553,Z1553⟩,⟨(R Z2381 u78 78),(R (R Z7346 u28 28) u44 44),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3432⟩,⟨⟨Z970,(R Z5122 u78 78),Z970,Z970⟩,⟨Z1801,(R Z5628 u103 103),Z1801,Z1801⟩,⟨Z2574,(R (R Z7708 u28 28) u40 40),Z2574,Z2574⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4169 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1179,Z5268,Z1179,Z1179⟩,⟨(R Z2002 u40 40),(R Z5790 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z2820⟩,⟨⟨(R u8 Z354 8),Z4479,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1391,Z5422,Z1391,Z1391⟩,⟨Z2238,(R Z6857 u40 40),Z2238,Z2238⟩,(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩,⟨⟨(R Z747 u16 16),(R Z5058 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5525,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R Z7514 u28 28) u40 40),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,Z3495⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z5142 u78 78),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1846,Z5659,Z1846,Z1846⟩,⟨(R u113 Z2617 113),(R (R Z7769 u40 40) u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4227,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1232,Z5318,Z1232,Z1232⟩,⟨(R u109 Z2122 109),Z5839,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u128 Z2880 128)⟩,⟨⟨(R u12 Z472 12),(R Z4559 u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1441,(R Z5446 u103 103),Z1441,Z1441⟩,⟨(R u45 Z2303 45),(R Z7056 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5082 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5566,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),(R Z7609 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3543⟩,⟨⟨Z1038,(R Z5163 u78 78),Z1038,Z1038⟩,⟨Z1863,(R Z5685 u103 103),Z1863,Z1863⟩,Z2673,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3876,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1119 u24 24),Z5204,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1947 u40 40),Z5721,(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z2751⟩,⟨⟨(R u8 Z259 8),Z4341,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1304,Z5364,Z1304,Z1304⟩,⟨Z2180,(R Z6538 u40 40),Z2180,Z2180⟩,Z2965⟩,⟨⟨Z554,Z4608,Z554,Z554⟩,⟨(R u93 Z1496 93),Z5475,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),Z7254,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3337⟩,⟨⟨Z933,(R Z5108 u78 78),Z933,Z933⟩,⟨Z1760,Z5610,Z1760,Z1760⟩,⟨(R u49 Z2531 49),(R (R Z7667 u24 24) u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4147 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1147 u94 94),Z5242,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1971,Z5759,Z1971,Z1971⟩,Z2783⟩,⟨⟨(R u8 Z307 8),Z4414,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R Z1356 u94 94),(R Z5395 u103 103),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2219,(R Z6823 u24 24),Z2219,Z2219⟩,(R u60 Z3009 60)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4665,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),Z5499,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),(R Z7489 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3451⟩,⟨⟨Z980,(R Z5128 u78 78),Z980,Z980⟩,⟨(R Z1814 u103 103),Z5634,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z7713 u28 28) u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4173 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1187,Z5275,Z1187,Z1187⟩,⟨(R (R Z2078 u72 72) u103 103),Z5800,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R Z2836 u103 103)⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z4516,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1400,Z5427,Z1400,Z1400⟩,⟨Z2269,(R (R Z6971 u24 24) u28 28),Z2269,Z2269⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u80 Z757 80),(R Z5067 u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5533,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R Z7546 u44 44),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,Z3503⟩,⟨⟨Z1020,(R Z5148 u78 78),Z1020,Z1020⟩,⟨Z1850,Z5666,Z1850,Z1850⟩,⟨(R u60 Z2639 60),(R (R Z7798 u40 40) u44 44),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z4246,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1240,Z5325,Z1240,Z1240⟩,⟨(R Z2157 u44 44),Z5848,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2889⟩,⟨⟨Z495,Z4567,Z495,Z495⟩,⟨(R (R Z1464 u76 76) u124 124),Z5452,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2312 45),(R (R Z7111 u24 24) u44 44),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5088 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5577,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z7634 u24 24) u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3574⟩,⟨⟨(R u29 Z1044 29),(R (R Z5168 u78 78) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1867,Z5691,Z1867,Z1867⟩,(R Z2679 u124 124),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),(R Z5176 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1873 45),Z5708,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z226 65),Z4280,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1251 u72 72),Z5345,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2164,(R Z6354 u24 24),Z2164,Z2164⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4589 u103 103),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1471 29),Z5460,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2318 109),(R (R Z7145 u40 40) u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3317⟩,⟨⟨Z907,(R Z5093 u78 78),Z907,Z907⟩,⟨Z1736,Z5593,Z1736,Z1736⟩,⟨(R u113 Z2518 113),(R (R Z7639 u24 24) u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3938,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1127,Z5213,Z1127,Z1127⟩,⟨Z1954,(R Z5730 u103 103),Z1954,Z1954⟩,Z2764⟩,⟨⟨Z272,Z4351,Z272,Z272⟩,⟨(R Z1330 u28 28),Z5377,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2186,(R Z6794 u24 24),Z2186,Z2186⟩,Z2989⟩,⟨⟨(R Z559 u76 76),(R Z4623 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1504 29),(R Z5482 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2338 45),(R Z7313 u44 44),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3373⟩,⟨⟨Z954,(R Z5115 u78 78),Z954,Z954⟩,⟨Z1770,Z5618,Z1770,Z1770⟩,⟨(R u113 Z2552 113),(R Z7679 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4156 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1170 u24 24),Z5253,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1976,Z5770,Z1976,Z1976⟩,Z2791⟩,⟨⟨Z340,Z4436,Z340,Z340⟩,⟨Z1375,Z5403,Z1375,Z1375⟩,⟨Z2225,(R Z6833 u28 28),Z2225,Z2225⟩,(R u127 Z3042 127)⟩,⟨⟨(R Z692 u16 16),Z4694,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1582 93),Z5514,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7503 u24 24),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3458⟩,⟨⟨Z988,(R Z5133 u78 78),Z988,Z988⟩,⟨Z1822,Z5643,Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R Z7733 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4196,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1197,Z5293,Z1197,Z1197⟩,⟨(R u45 Z2084 45),Z5812,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4534,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,(R Z5435 u103 103),Z1407,Z1407⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6977 u24 24),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R Z5075 u78 78),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u80 Z1649 80),Z5545,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2479 80),(R Z7572 u24 24),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3527⟩,⟨⟨Z1031,(R Z5153 u78 78),Z1031,Z1031⟩,⟨Z1855,Z5673,Z1855,Z1855⟩,⟨Z2651,(R Z7810 u40 40),Z2651,Z2651⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1088 93),(R Z5183 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1917 109),Z5712,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z2731 u125 125)⟩,⟨⟨(R u65 Z239 65),Z4296,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1255 29),Z5350,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2171,(R (R Z6451 u24 24) u28 28),Z2171,Z2171⟩,(R u60 Z2947 60)⟩,⟨⟨(R u12 Z518 12),Z4596,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1476 29),Z5466,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2324 109),(R (R Z7230 u24 24) u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3321⟩,⟨⟨Z922,(R Z5097 u78 78),Z922,Z922⟩,⟨Z1751,Z5599,Z1751,Z1751⟩,⟨(R u49 Z2523 49),(R (R Z7652 u24 24) u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4128 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1134,Z5220,Z1134,Z1134⟩,⟨Z1962,Z5736,Z1962,Z1962⟩,Z2773⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4364,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1341,Z5384,Z1341,Z1341⟩,⟨Z2209,(R Z6807 u28 28),Z2209,Z2209⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z563 u76 76),(R Z4636 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1508 29),Z5488,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),(R (R Z7336 u24 24) u44 44),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3395⟩,⟨⟨Z967,(R (R Z5119 u78 78) u103 103),Z967,Z967⟩,⟨Z1789,Z5623,Z1789,Z1789⟩,⟨(R u113 Z2556 113),(R (R (R Z7705 u28 28) u40 40) u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4164 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1175,Z5261,Z1175,Z1175⟩,⟨(R Z1999 u40 40),Z5777,(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z2803⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4451,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1384 u28 28),Z5413,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2235,(R Z6848 u40 40),Z2235,Z2235⟩,(R Z3049 u124 124)⟩,⟨⟨Z724,Z4704,Z724,Z724⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5519,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z7507 u24 24),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3465⟩,⟨⟨Z999,(R Z5139 u78 78),Z999,Z999⟩,⟨(R (R Z1843 u40 40) u44 44),Z5654,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2614 113),(R Z7744 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4220,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1228,Z5308,Z1228,Z1228⟩,⟨(R u109 Z2115 109),(R Z5826 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2870⟩,⟨⟨(R u12 Z462 12),Z4546,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1411,Z5441,Z1411,Z1411⟩,⟨(R u45 Z2298 45),(R (R Z7009 u40 40) u44 44),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z5079 u78 78),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨Z1659,Z5555,Z1659,Z1659⟩,⟨(R u113 Z2506 113),(R Z7589 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3538⟩,⟨⟨Z1035,(R Z5159 u78 78),Z1035,Z1035⟩,⟨Z1860,(R Z5681 u103 103),Z1860,Z1860⟩,Z2666,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1116 u24 24),Z5194,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1943,Z5718,Z1943,Z1943⟩,Z2748⟩,⟨⟨(R u8 Z250 8),Z4333,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u93 Z1292 93),Z5358,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2177,(R Z6495 u28 28),Z2177,Z2177⟩,(R u60 Z2959 60)⟩,⟨⟨Z531,Z4602,Z531,Z531⟩,⟨(R u93 Z1490 93),Z5471,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),(R (R Z7241 u28 28) u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3331⟩,⟨⟨Z927,(R Z5103 u78 78),Z927,Z927⟩,⟨Z1755,Z5604,Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R (R Z7662 u24 24) u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4140 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1143 u94 94),Z5233,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1968,Z5745,Z1968,Z1968⟩,Z2780⟩,⟨⟨Z300,Z4395,Z300,Z300⟩,⟨Z1353,(R Z5390 u103 103),Z1353,Z1353⟩,⟨(R Z2213 u44 44),(R Z6820 u24 24),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z2999⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4656,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1554 29),Z5494,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,(R Z7350 u28 28),Z2382,Z2382⟩,Z3433⟩,⟨⟨Z971,(R Z5123 u78 78),Z971,Z971⟩,⟨Z1811,(R Z5630 u103 103),Z1811,Z1811⟩,⟨(R u49 Z2578 49),(R (R Z7709 u28 28) u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4170 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1180,(R Z5269 u103 103),Z1180,Z1180⟩,⟨Z2067,(R Z5792 u103 103),Z2067,Z2067⟩,(R u127 Z2822 127)⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4487,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1392,Z5424,Z1392,Z1392⟩,⟨Z2239,(R Z6863 u44 44),Z2239,Z2239⟩,(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64)⟩,⟨⟨(R Z748 u16 16),(R Z5060 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1606,Z5527,Z1606,Z1606⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7515 u28 28) u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3496⟩,⟨⟨Z1016,(R Z5143 u78 78),Z1016,Z1016⟩,⟨Z1847,Z5661,Z1847,Z1847⟩,⟨Z2626,(R Z7770 u40 40),Z2626,Z2626⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4234,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1234,Z5320,Z1234,Z1234⟩,⟨Z2133,Z5841,Z2133,Z2133⟩,(R u128 Z2881 128)⟩,⟨⟨(R u12 Z473 12),(R Z4560 u103 103),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1444,Z5447,Z1444,Z1444⟩,⟨(R u45 Z2305 45),(R Z7083 u24 24),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5083 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5570,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),(R Z7612 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3564⟩,⟨⟨Z1040,(R (R Z5165 u78 78) u103 103),Z1040,Z1040⟩,⟨Z1864,Z5687,Z1864,Z1864⟩,(R Z2675 u124 124),Z3829⟩⟩⟩,⟨⟨⟨⟨Z35,Z3877,Z35,Z35⟩,⟨(R Z1121 u24 24),Z5206,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1948 u40 40),Z5723,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2754⟩,⟨⟨(R u8 Z261 8),Z4343,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1307,Z5366,Z1307,Z1307⟩,⟨Z2181,(R (R Z6602 u40 40) u44 44),Z2181,Z2181⟩,Z2971⟩,⟨⟨Z555,Z4613,Z555,Z555⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),Z5476,(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u45 Z2334 45),(R (R Z7265 u40 40) u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3339⟩,⟨⟨Z936,(R Z5109 u78 78),Z936,Z936⟩,⟨Z1761,Z5611,Z1761,Z1761⟩,⟨(R u49 Z2532 49),(R (R Z7668 u24 24) u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4148 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,Z5243,Z1148,Z1148⟩,⟨Z1972,(R Z5761 u103 103),Z1972,Z1972⟩,Z2784⟩,⟨⟨(R u8 Z308 8),Z4416,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1358 u94 94),Z5397,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2220,(R Z6824 u24 24),Z2220,Z2220⟩,(R Z3025 u63 63)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4667,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1565 29),Z5501,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2393 45),(R Z7490 u28 28),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3452⟩,⟨⟨Z983,(R Z5129 u78 78),Z983,Z983⟩,⟨Z1815,Z5636,Z1815,Z1815⟩,⟨(R u49 Z2590 49),(R (R Z7715 u28 28) u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4175 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1190,Z5279,Z1190,Z1190⟩,⟨(R (R Z2079 u72 72) u103 103),Z5803,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2840⟩,⟨⟨(R u65 Z434 65),Z4519,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,Z5429,Z1401,Z1401⟩,⟨Z2270,(R Z6973 u24 24),Z2270,Z2270⟩,Z3158⟩,⟨⟨(R u80 Z759 80),(R Z5068 u78 78),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5535,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R Z7567 u24 24) u28 28),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3505⟩,⟨⟨Z1023,(R (R Z5149 u78 78) u103 103),Z1023,Z1023⟩,⟨Z1851,Z5667,Z1851,Z1851⟩,⟨(R u60 Z2645 60),(R (R Z7799 u40 40) u44 44),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z4247,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1242,Z5333,Z1242,Z1242⟩,⟨(R Z2158 u44 44),Z5855,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u49 Z2895 49)⟩,⟨⟨Z505,Z4568,Z505,Z505⟩,⟨(R (R Z1465 u76 76) u124 124),Z5454,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2313 109),(R Z7112 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z883,(R Z5089 u78 78),Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5579,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),(R (R (R Z7635 u24 24) u28 28) u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3575⟩,⟨⟨(R u29 Z1056 29),(R (R Z5170 u78 78) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1868,Z5694,Z1868,Z1868⟩,(R Z2680 u124 124),Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),(R Z5178 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1885 45),(R Z5709 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z227 65),Z4287,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1252 u72 72),Z5346,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2165,(R Z6406 u28 28),Z2165,Z2165⟩,(R u113 Z2939 113)⟩,⟨⟨Z512,(R Z4591 u103 103),Z512,Z512⟩,⟨(R u29 Z1472 29),Z5462,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2319 109),(R Z7148 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3318⟩,⟨⟨Z908,(R (R Z5094 u78 78) u103 103),Z908,Z908⟩,⟨Z1737,Z5594,Z1737,Z1737⟩,⟨(R u113 Z2519 113),(R (R Z7640 u24 24) u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3946,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,Z5216,Z1128,Z1128⟩,⟨Z1956,Z5732,Z1956,Z1956⟩,Z2769⟩,⟨⟨Z283,Z4352,Z283,Z283⟩,⟨Z1335,Z5378,Z1335,Z1335⟩,⟨Z2187,(R Z6795 u28 28),Z2187,Z2187⟩,Z2990⟩,⟨⟨(R Z560 u76 76),(R Z4624 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1505 29),(R Z5483 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2339 45),(R Z7320 u24 24),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3392⟩,⟨⟨Z959,(R Z5116 u78 78),Z959,Z959⟩,⟨Z1782,Z5619,Z1782,Z1782⟩,⟨(R u113 Z2553 113),(R Z7680 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4159 u78 78) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1171 u24 24),Z5256,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1990,Z5772,Z1990,Z1990⟩,Z2793⟩,⟨⟨Z343,Z4441,Z343,Z343⟩,⟨Z1380,Z5406,Z1380,Z1380⟩,⟨Z2229,(R Z6837 u28 28),Z2229,Z2229⟩,(R u127 Z3043 127)⟩,⟨⟨(R Z693 u16 16),Z4696,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5515,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2412 109),(R (R Z7504 u24 24) u40 40),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3460⟩,⟨⟨Z989,(R Z5134 u78 78),Z989,Z989⟩,⟨Z1828,Z5645,Z1828,Z1828⟩,⟨(R u113 Z2605 113),(R Z7734 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4198,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1198,Z5299,Z1198,Z1198⟩,⟨(R u45 Z2095 45),(R Z5817 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨Z455,Z4538,Z455,Z455⟩,⟨Z1408,Z5436,Z1408,Z1408⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z6984 u28 28) u40 40),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z5076 u78 78),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u128 Z1650 128),Z5547,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R (R Z7580 u28 28) u40 40),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3531⟩,⟨⟨Z1032,(R Z5155 u78 78),Z1032,Z1032⟩,⟨Z1856,Z5674,Z1856,Z1856⟩,⟨Z2660,(R Z7825 u44 44),Z2660,Z2660⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1091,(R Z5185 u78 78),Z1091,Z1091⟩,⟨(R Z1920 u103 103),Z5713,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2734⟩,⟨⟨Z244,Z4308,Z244,Z244⟩,⟨(R u93 Z1281 93),Z5353,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2174,(R (R Z6462 u24 24) u40 40),Z2174,Z2174⟩,(R u60 Z2950 60)⟩,⟨⟨(R u12 Z519 12),Z4597,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1477 29),Z5467,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),(R (R Z7231 u24 24) u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3325⟩,⟨⟨Z923,(R Z5098 u78 78),Z923,Z923⟩,⟨Z1752,Z5601,Z1752,Z1752⟩,⟨(R u49 Z2524 49),(R (R Z7653 u24 24) u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4132 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1137,Z5224,Z1137,Z1137⟩,⟨Z1964,Z5739,Z1964,Z1964⟩,Z2776⟩,⟨⟨(R Z296 u72 72),Z4378,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1343,Z5385,Z1343,Z1343⟩,⟨(R Z2210 u44 44),(R Z6810 u40 40),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u12 Z567 12),(R Z4643 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1509 29),Z5489,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),(R Z7339 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3397⟩,⟨⟨Z968,(R Z5120 u78 78),Z968,Z968⟩,⟨Z1799,(R Z5625 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2557 113),(R (R Z7706 u28 28) u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4165 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1177,Z5264,Z1177,Z1177⟩,⟨(R Z2000 u40 40),Z5781,(R Z2000 u40 40),(R Z2000 u40 40)⟩,Z2806⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4452,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1385 u28 28),Z5418,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2236,(R Z6849 u44 44),Z2236,Z2236⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z745 u16 16),Z4713,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1593 93),Z5522,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,(R Z7509 u24 24),Z2435,Z2435⟩,Z3488⟩,⟨⟨Z1005,(R (R Z5140 u78 78) u103 103),Z1005,Z1005⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5655 u103 103),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2615 113),(R Z7745 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3738⟩⟩,⟨⟨⟨Z177,(R Z4222 u103 103),Z177,Z177⟩,⟨Z1229,Z5314,Z1229,Z1229⟩,⟨(R u109 Z2116 109),(R Z5830 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u128 Z2871 128)⟩,⟨⟨(R u12 Z470 12),Z4547,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1412,Z5444,Z1412,Z1412⟩,⟨(R u45 Z2299 45),(R Z7010 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5080 u78 78) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5557,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z7605 u40 40) u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3540⟩,⟨⟨Z1036,(R Z5160 u78 78),Z1036,Z1036⟩,⟨Z1861,(R Z5682 u103 103),Z1861,Z1861⟩,Z2667,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1117 u24 24),Z5198,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1945 u40 40),Z5719,(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2749⟩,⟨⟨(R u8 Z251 8),Z4335,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u93 Z1293 93),Z5361,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2178,(R Z6510 u28 28),Z2178,Z2178⟩,(R u60 Z2961 60)⟩,⟨⟨Z550,Z4604,Z550,Z550⟩,⟨(R u93 Z1493 93),(R Z5473 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),(R Z7245 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3333⟩,⟨⟨Z929,(R Z5104 u78 78),Z929,Z929⟩,⟨Z1756,Z5606,Z1756,Z1756⟩,⟨(R u49 Z2529 49),(R (R Z7664 u24 24) u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4143 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1145 u94 94),Z5237,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1969,Z5748,Z1969,Z1969⟩,Z2781⟩,⟨⟨(R u8 Z303 8),Z4396,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R Z1354 u94 94),(R Z5392 u103 103),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2214 u44 44),(R (R Z6821 u24 24) u40 40),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u60 Z3002 60)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4659,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1555 29),Z5495,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),(R Z7355 u44 44),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3434⟩,⟨⟨Z972,(R Z5125 u78 78),Z972,Z972⟩,⟨(R Z1812 u103 103),Z5632,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2579 49),(R (R Z7710 u28 28) u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4171 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1184,Z5270,Z1184,Z1184⟩,⟨Z2068,(R Z5794 u103 103),Z2068,Z2068⟩,(R u127 Z2828 127)⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z4508,(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1394,Z5425,Z1394,Z1394⟩,⟨Z2240,(R Z6947 u24 24),Z2240,Z2240⟩,(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64)⟩,⟨⟨(R u80 Z755 80),(R Z5062 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5530,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7516 u28 28),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3498⟩,⟨⟨Z1017,(R Z5144 u78 78),Z1017,Z1017⟩,⟨Z1848,Z5663,Z1848,Z1848⟩,⟨Z2628,(R Z7776 u44 44),Z2628,Z2628⟩,Z3760⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4239,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1236,Z5322,Z1236,Z1236⟩,⟨Z2136,Z5843,Z2136,Z2136⟩,(R u128 Z2883 128)⟩,⟨⟨(R u12 Z475 12),Z4563,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1450,Z5449,Z1450,Z1450⟩,⟨(R u45 Z2306 45),(R (R Z7107 u24 24) u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5084 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5573,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),Z7621,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3566⟩,⟨⟨Z1041,(R (R Z5166 u78 78) u103 103),Z1041,Z1041⟩,⟨Z1865,Z5688,Z1865,Z1865⟩,(R Z2676 u124 124),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1122,Z5209,Z1122,Z1122⟩,⟨(R Z1950 u40 40),(R Z5725 u103 103),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2757⟩,⟨⟨(R u8 Z262 8),Z4344,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1327,Z5369,Z1327,Z1327⟩,⟨Z2183,(R Z6610 u40 40),Z2183,Z2183⟩,Z2978⟩,⟨⟨Z556,Z4615,Z556,Z556⟩,⟨(R u29 Z1501 29),Z5477,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2335 45),(R Z7273 u44 44),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3341⟩,⟨⟨Z941,(R Z5110 u78 78),Z941,Z941⟩,⟨Z1762,Z5612,Z1762,Z1762⟩,⟨(R u113 Z2549 113),(R (R Z7669 u24 24) u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4151 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1161,Z5245,Z1161,Z1161⟩,⟨Z1973,(R Z5764 u103 103),Z1973,Z1973⟩,Z2786⟩,⟨⟨(R u8 Z309 8),Z4426,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1359 u94 94),Z5398,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2221,(R Z6829 u28 28),Z2221,Z2221⟩,(R u127 Z3037 127)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4668,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),Z5504,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),(R Z7494 u44 44),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3454⟩,⟨⟨Z984,(R (R Z5130 u78 78) u103 103),Z984,Z984⟩,⟨(R Z1817 u103 103),Z5638,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z7716 u28 28) u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4176 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1193,Z5281,Z1193,Z1193⟩,⟨(R (R Z2080 u72 72) u103 103),Z5805,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2841⟩,⟨⟨(R u65 Z440 65),Z4520,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1402,Z5431,Z1402,Z1402⟩,⟨Z2273,(R (R Z6974 u24 24) u40 40),Z2273,Z2273⟩,Z3175⟩,⟨⟨Z776,(R Z5071 u78 78),Z776,Z776⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5536,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u128 Z2473 128),(R Z7568 u24 24),(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3506⟩,⟨⟨Z1024,(R Z5150 u78 78),Z1024,Z1024⟩,⟨Z1852,Z5668,Z1852,Z1852⟩,⟨(R u60 Z2646 60),(R (R Z7800 u40 40) u44 44),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3764⟩⟩,⟨⟨⟨Z194,Z4248,Z194,Z194⟩,⟨Z1245,Z5335,Z1245,Z1245⟩,⟨(R Z2159 u44 44),Z5858,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4572,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1468 29),Z5455,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),(R (R Z7120 u28 28) u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3304 128)⟩,⟨⟨Z894,(R Z5090 u78 78),Z894,Z894⟩,⟨Z1712,Z5582,Z1712,Z1712⟩,⟨(R u113 Z2515 113),(R (R (R Z7636 u24 24) u28 28) u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3578⟩,⟨⟨(R u29 Z1057 29),(R Z5172 u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1869,Z5698,Z1869,Z1869⟩,(R u49 Z2682 49),Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25637 ok25637)
