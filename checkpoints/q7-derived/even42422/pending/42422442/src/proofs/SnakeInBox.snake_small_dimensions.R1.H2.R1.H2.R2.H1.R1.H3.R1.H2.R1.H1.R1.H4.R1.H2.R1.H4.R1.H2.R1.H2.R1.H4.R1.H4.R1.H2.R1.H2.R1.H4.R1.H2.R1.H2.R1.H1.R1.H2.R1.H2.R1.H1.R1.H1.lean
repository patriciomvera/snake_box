import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s38037 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 1044931880103510030) (lf 57349)) (node (lf 57727112241189) (lf 123156241842240) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028745) (lf 7822320299542938452008) (lf 7047028745) (lf 7047028745)) (node (lf 136904835899593) (lf 140747891343368) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9740061023700435124228) (lf 3473755) (lf 107762206408726) (lf 9740061023700435124228)) (node (lf 11142328850567594852390) (lf 138551552344176) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15101206729) (lf 8264952088618760306734) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 1130511269750145062) (lf 16577896691) (lf 16577896691))) (node (node (lf 10109185075051545919507) (lf 86865915133968) (lf 8560226090190170095654) (lf 10109185075051545919507)) (node (lf 11437512784544503578646) (lf 1144013269854748688) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778315) (lf 9150539922645040398388) (lf 778315) (lf 778315)) (node (lf 140204444672183) (lf 1130537662727225452) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1302559) (lf 1008898686447255592) (lf 135255768875116) (lf 1302559)) (node (lf 8523341871) (lf 7379508364282998194206) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 138546787516480) (lf 1990891) (lf 1990891)) (node (lf 141304358887615) (lf 1153049057083326472) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335435) (lf 3457325) (lf 90169885884436) (lf 1335435)) (node (lf 792726454291169416) (lf 109962102440008) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1663051) (lf 1144006672785473576) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1130533258238197772) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033287691) (lf 3228009) (lf 1153052356557783062) (lf 5033287691)) (node (lf 7010555477762724118670) (lf 963857187447488528) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327135043605) (lf 963865983540789294) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 17181925552) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295408787) (lf 116553870237712) (lf 140750643134532) (lf 14295408787)) (node (lf 499763) (lf 138546787123216) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 100063074844726) (lf 2056395) (lf 2056395)) (node (lf 9372058511608756486326) (lf 81372987424776) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 417827) (lf 95668450885678) (lf 1153035866970128452) (lf 417827)) (node (lf 614467) (lf 1116979577060065310) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 9372062992111659581512) (lf 6778560549) (lf 6778560549)) (node (lf 141304157634784) (lf 90169349013516) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 114359142055956) (lf 10000343173)) (node (lf 15772016811) (lf 1117009263874179139) (lf 15772016811) (lf 15772016811)) (node (lf 1495254455284170764) (lf 9297969755648862617644) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 138554371817700) (lf 10403086356) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 106501) (lf 3195253) (lf 127554355527716) (lf 106501)) (node (lf 12148170899) (lf 783720896249823248) (lf 12148170899) (lf 12148170899)) (node (lf 5839052823) (lf 9371909855430677545006) (lf 5839052823) (lf 5839052823)) (node (lf 136905641074869) (lf 16846340214) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10256777044238822162438) (lf 138549404860432) (lf 140753327489132) (lf 10256777044238822162438)) (node (lf 2056383) (lf 117655261069328) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 1008906379606097974) (lf 17114603743) (lf 17114603743)) (node (lf 1024123) (lf 7674593206973476683784) (lf 1024123) (lf 1024123))) (node (node (lf 125905692598437) (lf 963869282075697204) (lf 8707908152260916215888) (lf 125905692598437)) (node (lf 1026937276696404162) (lf 9371909846634584522782) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274535) (lf 1135024762163953750) (lf 7047274535) (lf 7047274535)) (node (lf 3383707) (lf 107761535320076) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764852231) (lf 3342663) (lf 7231862349700968775702) (lf 4764852231)) (node (lf 130304007577741) (lf 1144031964036055126) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074081079438) (lf 9298059827641410191404) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114718439) (lf 747687708499165220) (lf 17114718439) (lf 17114718439))) (node (node (lf 96217938911371) (lf 3506557) (lf 9076870031144286797860) (lf 96217938911371)) (node (lf 134702322573461) (lf 954858784151683088) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510272597) (lf 954862082686713908) (lf 6510272597) (lf 6510272597)) (node (lf 69827109511223) (lf 936857584546742342) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118208171532423) (lf 900827138461597726) (lf 134153707094086) (lf 118208171532423)) (node (lf 499757) (lf 7379454321087469649950) (lf 499757) (lf 499757)) (node (lf 17248821457) (lf 963886874261880896) (lf 17248821457) (lf 17248821457)) (node (lf 141304224653501) (lf 17180983304) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88859811120682653817520134) (lf 1116992774085738550) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 7379508369780556333096) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 1130493675550572552) (lf 15503777959) (lf 15503777959)) (node (lf 3358995) (lf 1153049057351761932) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 548871) (lf 3260709) (lf 135249460641806) (lf 548871)) (node (lf 1333122667058085896) (lf 10939662400) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 128107132035271) (lf 9150485872852442087464) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425608) (lf 1130484879725854732) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9740205152083120300038) (lf 3408225) (lf 129752439291926) (lf 9740205152083120300038)) (node (lf 131403519221931) (lf 1144050655733727352) (lf 131403519221931) (lf 131403519221931)) (node (lf 7718215763) (lf 9371756733043346669614) (lf 7718215763) (lf 7718215763)) (node (lf 16577880243) (lf 1130537658029604902) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 95668450738192) (lf 13154779204) (lf 12013723795)) (node (lf 135801968418967) (lf 963870381587218448) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 963869283820683316) (lf 1827037) (lf 1827037)) (node (lf 140204310421719) (lf 140754334629998) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10551960982613777367054) (lf 94568939257900) (lf 17181818990) (lf 10551960982613777367054)) (node (lf 17114325175) (lf 9297969747952281223198) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 1144052852273938496) (lf 1990819) (lf 1990819)) (node (lf 9445881521099733975230) (lf 1153056753664835592) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 8781388850795878055956) (lf 7158066364012550996100)) (node (lf 1044931881915957384) (lf 1135017070347386952) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1663115) (lf 783720897457799212) (lf 1663115) (lf 1663115)) (node (lf 7584194667) (lf 140754333827084) (lf 7584194667) (lf 7584194667))) (node (node (lf 11476787339) (lf 3359083) (lf 7305658340891777351716) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 1144001175226662928) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134705007206597) (lf 1135002771931004974) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434676557187076642734132) (lf 16845946950) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14295670933) (lf 117653516083216) (lf 1107994371796418630) (lf 14295670933)) (node (lf 516139) (lf 1008916274136809488) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 7896107283534492270646) (lf 16980386013) (lf 16980386013)) (node (lf 8121147497) (lf 82472499068936) (lf 8121147497) (lf 8121147497))) (node (node (lf 1466531) (lf 963865983540813870) (lf 1153051260133146692) (lf 1466531)) (node (lf 1663171) (lf 8265042151815214858270) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 9371909876321398472788) (lf 15638241445) (lf 15638241445)) (node (lf 3219847) (lf 1153011673955860492) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 134150351650836) (lf 11074117765)) (node (lf 59926403915789) (lf 1135023667417153620) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966988999) (lf 7896026213243641315372) (lf 14966988999) (lf 14966988999)) (node (lf 138554371768492) (lf 1130534358286712852) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 94567463469188) (lf 3277175) (lf 135250937036836) (lf 94567463469188)) (node (lf 16308920467) (lf 900814488306286608) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038389123694614) (lf 9371954891426951331886) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 134705544077493) (lf 1130512371275055172) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282159251) (lf 139648916504592) (lf 108864805060676) (lf 12282159251)) (node (lf 1400987) (lf 123152819290128) (lf 1400987) (lf 1400987)) (node (lf 2089183) (lf 1116992771199991862) (lf 2089183) (lf 2089183)) (node (lf 2072827) (lf 882802293115224072) (lf 2072827) (lf 2072827))) (node (node (lf 125906229502117) (lf 98966986162228) (lf 1153049061915164752) (lf 125906229502117)) (node (lf 1026937276495052932) (lf 1134993975838375966) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798663) (lf 1135030259722092640) (lf 7986798663) (lf 7986798663)) (node (lf 3260681) (lf 129751768203276) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9597689991) (lf 3490125) (lf 9002749780780306956310) (lf 9597689991)) (node (lf 6936768500368374268044) (lf 123152819290179) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 9150539918246993887276) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983726) (lf 16845668388) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671480967) (lf 3408255) (lf 1044931881714122790) (lf 10671480967)) (node (lf 846776247694688404) (lf 1116988373152940048) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8120967255) (lf 1116991671687970868) (lf 8120967255) (lf 8120967255)) (node (lf 69826975162455) (lf 1130533262130511942) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10134659209) (lf 107212987826206) (lf 129756331606096) (lf 10134659209)) (node (lf 16980091061) (lf 774706001621647390) (lf 16980091061) (lf 16980091061)) (node (lf 942181) (lf 1135023662652096576) (lf 942181) (lf 942181)) (node (lf 9445872513900345131196) (lf 8707745983091911983112) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 127005338443943) (lf 109955995140131) (lf 127005338443943) (lf 127005338443943)) (node (lf 40136939708425) (lf 9297969753449839362088) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 138000521560072) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277079) (lf 6051198666989325418510) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1153035863346249742) (lf 1204357)) (node (lf 128104447402149) (lf 136347495456832) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455598217) (lf 8265096200508301541416) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129196200) (lf 16845471756) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 11342520453) (lf 3539297) (lf 7674737329858134196246) (lf 11342520453)) (node (lf 105015240155279) (lf 756691601501437968) (lf 105015240155279) (lf 105015240155279)) (node (lf 16309215443) (lf 7896026214343152943150) (lf 16309215443) (lf 16309215443)) (node (lf 66528306159701) (lf 138001864065092) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1220629) (lf 10939269136) (lf 15839133804) (lf 1220629)) (node (lf 135801968320663) (lf 1135007169977434128) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 9371954894725486215220) (lf 1810587) (lf 1810587)) (node (lf 140204310323383) (lf 76974940848136) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12819095695) (lf 1008900885470511148) (lf 7674737355146901635140) (lf 12819095695)) (node (lf 175926223028284) (lf 819742001116659742) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852597349) (lf 963880278936961096) (lf 7852597349) (lf 7852597349)) (node (lf 141304359002337) (lf 1152999579327774732) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 7231871355800711905300) (lf 2483101701)) (node (lf 3020251147) (lf 963886874261880899) (lf 3020251147) (lf 3020251147)) (node (lf 7315480589) (lf 9150368781461153497132) (lf 7315480589) (lf 7315480589)) (node (lf 7584194661) (lf 1130511268139532302) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140957195) (lf 3285391) (lf 11812503588) (lf 1140957195)) (node (lf 11879694508) (lf 92363272028176) (lf 11879694508) (lf 11879694508)) (node (lf 990909030104334484) (lf 900815590502498350) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664576213) (lf 16846225512) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 30238650327059) (lf 123158389325840) (lf 1071971072335528016) (lf 30238650327059)) (node (lf 1564861) (lf 1144024264971190288) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 9371846809433940754486) (lf 6510338135) (lf 6510338135)) (node (lf 136905775554793) (lf 1153003977105915912) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 29140078338053) (lf 1135002774548742190) (lf 8707800060372300988486) (lf 29140078338053)) (node (lf 4899512325) (lf 9371846796239801221150) (lf 4899512325) (lf 4899512325)) (node (lf 16443547845) (lf 1117009263874408532) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 882802293383659532) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 1153030366190682132) (lf 13221798021)) (node (lf 11068532865973856010252) (lf 117655261069379) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16040681671) (lf 963864884029161516) (lf 16040681671) (lf 16040681671)) (node (lf 69826572574823) (lf 10403102742) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 17043571204107) (lf 3539321) (lf 8781532974780047196196) (lf 17043571204107)) (node (lf 64324987412501) (lf 94565516541968) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804653068487) (lf 9298276001523035996206) (lf 135804653068487) (lf 135804653068487)) (node (lf 9150688575524852891828) (lf 1130531062973005892) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14429708439) (lf 783715955963707422) (lf 130855037943876) (lf 14429708439)) (node (lf 1548349) (lf 136347495825424) (lf 1548349) (lf 1548349)) (node (lf 6510338129) (lf 9372080996614564446262) (lf 6510338129) (lf 6510338129)) (node (lf 2072701) (lf 140749300629512) (lf 2072701) (lf 2072701))) (node (node (lf 8412526037914533249156) (lf 100066497396790) (lf 1153056758496673872) (lf 8412526037914533249156)) (node (lf 12027736542807803314182) (lf 9372080983420424912926) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 9372081019704308629600) (lf 16577798375) (lf 16577798375)) (node (lf 3211535) (lf 1153029266142167052) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 7305658333195195957270) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 1117015860944044099) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7584096337) (lf 9298122878036193493036) (lf 7584096337) (lf 7584096337)) (node (lf 62129722695761) (lf 1044925283906158628) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9346855575561) (lf 3539327) (lf 108862791794726) (lf 9346855575561)) (node (lf 9002857884217955877012) (lf 98960341893136) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120868937) (lf 8265042163909842763828) (lf 8120868937) (lf 8120868937)) (node (lf 113039213253971786519461942) (lf 140754334302278) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1302683) (lf 1144003926154002462) (lf 17181573200) (lf 1302683)) (node (lf 4362592311) (lf 9150359766565317345310) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 1117010363385823296) (lf 1925349) (lf 1925349)) (node (lf 2089087) (lf 8707754990291166740488) (lf 2089087) (lf 2089087))) (node (node (lf 127005875364007) (lf 116559171977280) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 900812289283194920) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487820872) (lf 1130512367248523272) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440925) (lf 6125057700878335901710) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 792716007721582612) (lf 1204359)) (node (lf 97318121808009) (lf 138551552344128) (lf 97318121808009) (lf 97318121808009)) (node (lf 936859236700815496) (lf 1008898683024703528) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 109412288176133265261412394) (lf 936833944040112140) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 900812293645844612) (lf 3309923) (lf 1153035863883120662) (lf 900812293645844612)) (node (lf 131403384971431) (lf 819741997224149008) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 9297978763947629002798) (lf 1744981) (lf 1744981)) (node (lf 68727597867061) (lf 138004548419692) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5704425477) (lf 109955995164688) (lf 2097328) (lf 5704425477)) (node (lf 1107986125593821334) (lf 117653516058640) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826971) (lf 900819985864589366) (lf 1826971) (lf 1826971)) (node (lf 9372063017957968363702) (lf 1152998479547695112) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1335331) (lf 1144008874291871788) (lf 8560226106682844512324) (lf 1335331)) (node (lf 21475369022) (lf 954849988058808350) (lf 21475369022) (lf 21475369022)) (node (lf 7315693637) (lf 9371954905720602493000) (lf 7315693637) (lf 7315693637)) (node (lf 141304291885304) (lf 6051207673089068548108) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 891809493175287828) (lf 2483200005)) (node (lf 11745468587) (lf 116559172206676) (lf 11745468587) (lf 11745468587)) (node (lf 7315431437) (lf 7379508371979579588652) (lf 7315431437) (lf 7315431437)) (node (lf 8389501029) (lf 738675560972320788) (lf 8389501029) (lf 8389501029))) (node (node (lf 3020038157) (lf 3482023) (lf 140749300858916) (lf 3020038157)) (node (lf 3691421747) (lf 92366493253648) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653250196) (lf 9150539919346505515054) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104933028053) (lf 16846274670) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47832447049751) (lf 13087146000) (lf 1062977067220303976) (lf 47832447049751)) (node (lf 2056381) (lf 1117009263874179088) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 9371900852629469298742) (lf 6376054815) (lf 6376054815)) (node (lf 140754200477940) (lf 1153011673687425032) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 88255274414891845003001860) (lf 819754099167117364) (lf 1153035867104346182) (lf 88255274414891845003001860)) (node (lf 125908377215173) (lf 9298113863140357341214) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 1008923971792142422) (lf 1892455) (lf 1892455)) (node (lf 3449251) (lf 1062946278478807052) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 1153049057888632852) (lf 2617319431)) (node (lf 130303739125925) (lf 1117010368419266646) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966907023) (lf 1135001672419377196) (lf 14966907023) (lf 14966907023)) (node (lf 13503584177088541540398) (lf 1130533258909286422) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 25840603766799) (lf 3391869) (lf 8707908128071660404772) (lf 25840603766799)) (node (lf 93091568025196665124454420) (lf 810743593928343568) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108007568553951382) (lf 7822239241346715402292) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69827109511283) (lf 1130538759554515012) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 100615985488019) (lf 86865915412510) (lf 114362497499206) (lf 100615985488019)) (node (lf 8389140541) (lf 1144050653250650128) (lf 8389140541) (lf 8389140541)) (node (lf 17248821471) (lf 109958679560256) (lf 17248821471) (lf 17248821471)) (node (lf 141304224719085) (lf 127552476479496) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 30239321546759) (lf 954863182198366262) (lf 1153056760107286632) (lf 30239321546759)) (node (lf 13490512007) (lf 774711502401011752) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 698134917183275016) (lf 16040911047) (lf 16040911047)) (node (lf 3408145) (lf 8707800028486463782924) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13356032135) (lf 3277145) (lf 891809493309505558) (lf 13356032135)) (node (lf 61026049810471) (lf 136350381572208) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750363153) (lf 9372080991117006307372) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657386792662138960) (lf 1130538757407031332) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1225023080250851340) (lf 116559171977283) (lf 134151559610406) (lf 1225023080250851340)) (node (lf 65424633258007) (lf 1008905279020367888) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549304248956272724) (lf 9371846808334429126708) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 136905775538391) (lf 140751448268880) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 19059081228) (lf 92369916002344) (lf 135255500439656) (lf 19059081228)) (node (lf 4228309039) (lf 8264925058224903012382) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 1117015860944044096) (lf 1925351) (lf 1925351)) (node (lf 115457101795695841518534718) (lf 8781587002582412951560) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8486322021408760414342) (lf 117658683621440) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 92366493450280) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205353373736) (lf 1130531058946473992) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359007) (lf 792724803412082702) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90117) (lf 3522847) (lf 140749300678670) (lf 90117)) (node (lf 57727112241161) (lf 123151745310784) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614661) (lf 7896107275837910876200) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899561) (lf 140754333794312) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9740205138888510980100) (lf 3539291) (lf 108861718052886) (lf 9740205138888510980100)) (node (lf 11142328842320922066958) (lf 139648916504688) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15034097864) (lf 810743597954924590) (lf 15034097864) (lf 15034097864)) (node (lf 16443662547) (lf 1044926383417786406) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 107212987154448) (lf 1153035864956862502) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 100059853537296) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1007711) (lf 9298113875234985246772) (lf 1007711) (lf 1007711)) (node (lf 136905775440087) (lf 140754334613612) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1288063580368977934) (lf 1134999476013858856) (lf 17181802604) (lf 1288063580368977934)) (node (lf 8523341855) (lf 7822230222052832739358) (lf 8523341855) (lf 8523341855)) (node (lf 1925315) (lf 139646433361984) (lf 1925315) (lf 1925315)) (node (lf 140204310388927) (lf 9003074032256896827400) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597579) (lf 3522861) (lf 7305649324896429572116) (lf 1597579)) (node (lf 1044931881915957412) (lf 109958679560259) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 876619) (lf 9298275998224501112872) (lf 876619) (lf 876619)) (node (lf 9224444023324234301610) (lf 1130537656284774412) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3260777) (lf 792724804888477732) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 86868935032848) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308434414017740820) (lf 1008901980485582894) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 112434676557187077582389332) (lf 13154607172) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 117110136283283) (lf 116561319460880) (lf 936857585956028486) (lf 117110136283283)) (node (lf 499755) (lf 139646432968720) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 1116992771199598646) (lf 1663131) (lf 1663131)) (node (lf 2039929) (lf 8707529810309797806088) (lf 2039929) (lf 2039929))) (node (node (lf 1351843) (lf 95662008434734) (lf 9003056050843736145988) (lf 1351843)) (node (lf 680003) (lf 1134993975837982750) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 9372081006510169096264) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 7231862344203410636812) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3440961) (lf 127553281785876) (lf 11074084997)) (node (lf 15771984011) (lf 1117009268907638868) (lf 15771984011) (lf 15771984011)) (node (lf 14027415751) (lf 9371756731943835041836) (lf 14027415751) (lf 14027415751)) (node (lf 1135037413930598572) (lf 16845537300) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 368653) (lf 3277173) (lf 129753378816036) (lf 368653)) (node (lf 16308936883) (lf 810742494416699408) (lf 16308936883) (lf 16308936883)) (node (lf 7986667543) (lf 1008901981559586862) (lf 7986667543) (lf 7986667543)) (node (lf 139104664461525) (lf 2097307) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10256777044239291965446) (lf 138546787147792) (lf 140753461706862) (lf 10256777044239291965446)) (node (lf 1466539) (lf 1117010363385823248) (lf 1466539) (lf 1466539)) (node (lf 1827031) (lf 9150593966940080570422) (lf 1827031) (lf 1827031)) (node (lf 1040507) (lf 8707610875103090622472) (lf 1040507) (lf 1040507))) (node (node (lf 99517145063557) (lf 963877534721294388) (lf 8781695128555888640080) (lf 99517145063557)) (node (lf 954873085387358340) (lf 1008893185466564638) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7986864231) (lf 1144031961552912470) (lf 7986864231) (lf 7986864231)) (node (lf 3178761) (lf 108861046964236) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3375437) (lf 7305649325995941199894) (lf 2617434119)) (node (lf 103915460010125) (lf 1144031961552699459) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978771065159822) (lf 9371846803936382615596) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 140203773452463) (lf 1130494776941264932) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671480971) (lf 3539325) (lf 11812519974) (lf 10671480971)) (node (lf 103915996881045) (lf 963865983540641808) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167561) (lf 963869282075672628) (lf 5839167561) (lf 5839167561)) (node (lf 66528440148023) (lf 1130517868967493702) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118209782210711) (lf 954852741804097566) (lf 135253218738246) (lf 118209782210711)) (node (lf 8389107757) (lf 8264898036627138740254) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942032) (lf 1008922871206674496) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 139104664527069) (lf 7305793433487435923464) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88859811120685952352403462) (lf 1135007172595253302) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 7822230227550390878248) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 747682759421771784) (lf 1908841) (lf 1908841)) (node (lf 3277077) (lf 1153051256375050252) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 17181032462) (lf 77978150488493595035746308)) (node (lf 1333122667058069512) (lf 7516741696) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 114912455614601) (lf 9298059825442386935848) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117020816129425576) (lf 96767426265100) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9740205152083120300036) (lf 3473761) (lf 134150485868566) (lf 9740205152083120300036)) (node (lf 105015240155303) (lf 1144050653250650179) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430150867) (lf 819750793988456494) (lf 14430150867) (lf 14430150867)) (node (lf 16309182643) (lf 1441947) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 98966985670672) (lf 13288996934) (lf 14161207443)) (node (lf 105015642742935) (lf 1008906378532012048) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 1008905280094470196) (lf 1810643) (lf 1810643)) (node (lf 140204310421687) (lf 1130538762775740532) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10671546511) (lf 954857689941966892) (lf 135256305746036) (lf 10671546511)) (node (lf 12819226783) (lf 819741997895434270) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 7896161336625625464904) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445881521099197104318) (lf 6051171644292049518604) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1089541) (lf 3506479) (lf 9002749779680795328532) (lf 1089541)) (node (lf 1044931881915941000) (lf 1144024264971190339) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 15772246155) (lf 7822203208151649861676) (lf 15772246155) (lf 15772246155)) (node (lf 62129722712109) (lf 1130485979371716622) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13624270987) (lf 3162479) (lf 8560036937906308562980) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 783718697226534928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330671253) (lf 1144009971319963694) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028083) (lf 13959913552) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117110136283269) (lf 117660831105040) (lf 140750777352262) (lf 117110136283269)) (node (lf 417835) (lf 109958679560208) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 8265042165009354391606) (lf 16980353237) (lf 16980353237)) (node (lf 8121131113) (lf 7305586267904576503816) (lf 8121131113) (lf 8121131113))) (node (node (lf 1351717) (lf 1008901984982138926) (lf 1153055658179723332) (lf 1351717)) (node (lf 1728707) (lf 900806794409476126) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 9150593983432754987092) (lf 16443613413) (lf 16443613413)) (node (lf 3227907) (lf 792724803277864972) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 135249863294996) (lf 13221601413)) (node (lf 11068316684945203691532) (lf 1144030866671910996) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16040730823) (lf 8264961094718503436332) (lf 16040730823) (lf 16040730823)) (node (lf 1957999) (lf 1130538756333289492) (lf 1957999) (lf 1957999))) (node (node (lf 11543879818) (lf 3375481) (lf 17181212708) (lf 11543879818)) (node (lf 8929043885775664726162) (lf 954857684640038928) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164807) (lf 1116988373153480750) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040563618513108) (lf 936856485035114564) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429642899) (lf 139646432993296) (lf 114362363281476) (lf 14429642899)) (node (lf 2056363) (lf 1117015860944044048) (lf 2056363) (lf 2056363)) (node (lf 1826975) (lf 1135007169977909302) (lf 1826975) (lf 1826975)) (node (lf 2089211) (lf 891809492369981448) (lf 2089211) (lf 2089211))) (node (node (lf 6641602578041397330052) (lf 1116991674574110772) (lf 1153051260938453072) (lf 6641602578041397330052)) (node (lf 1630279) (lf 1144001175227334686) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 1144037459111051360) (lf 7986798631) (lf 7986798631)) (node (lf 3293449) (lf 135249326424076) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3539277) (lf 9076536757075279380502) (lf 11208302727)) (node (lf 8707709976289488486564) (lf 123158389456992) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223433) (lf 9371900847131911159852) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946281) (lf 1130511269615927332) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 3441023) (lf 1098975077242667046) (lf 11745222791)) (node (lf 1098981675319574692) (lf 1135002771930857488) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120885321) (lf 1135006070465888308) (lf 8120885321) (lf 8120885321)) (node (lf 69826975162423) (lf 1130534361642156102) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1237129) (lf 1116982328389730334) (lf 130855843250256) (lf 1237129)) (node (lf 16980091053) (lf 7379472335485979164702) (lf 16980091053) (lf 16980091053)) (node (lf 942183) (lf 1144030862041055296) (lf 942183) (lf 942183)) (node (lf 9445872513900345000124) (lf 1153029265873731592) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100616656707719) (lf 109962102112320) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436416071) (lf 9371756729744811786280) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642281) (lf 10402988040) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293463) (lf 6051207674188580175886) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 8707908115977032499214) (lf 1335429)) (node (lf 97318121824393) (lf 136352529055808) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595131529) (lf 954855487496159272) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020815994978472) (lf 882790748511567884) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 13490004101) (lf 3162467) (lf 1153030366324899862) (lf 13490004101)) (node (lf 131404458762415) (lf 774706000279355408) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 8264961095818015064110) (lf 14430134419) (lf 14430134419)) (node (lf 66528306159669) (lf 138001998282822) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 3556941843) (lf 4496818192) (lf 15973351534) (lf 3556941843)) (node (lf 855784546461073558) (lf 1144014369366392848) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827027) (lf 1135006070466281524) (lf 1827027) (lf 1827027)) (node (lf 140204310192311) (lf 7674476113383164837896) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8191210140077751713934) (lf 1008913530458210348) (lf 8560181070686570725444) (lf 8191210140077751713934)) (node (lf 175926223028284) (lf 9297978755151535980574) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258181) (lf 9150548940839411433544) (lf 7047258181) (lf 7047258181)) (node (lf 141304358969569) (lf 6051198665889813790732) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 9002758786880050085908) (lf 4630585349)) (node (lf 3154468875) (lf 963886881576763476) (lf 3154468875) (lf 3154468875)) (node (lf 7315529797) (lf 9297942734051098345516) (lf 7315529797) (lf 7315529797)) (node (lf 8389533805) (lf 936833944174329870) (lf 8389533805) (lf 8389533805))) (node (node (lf 3020005387) (lf 3375473) (lf 882802294994272292) (lf 3020005387)) (node (lf 11879694504) (lf 900812289282998288) (lf 11879694504) (lf 11879694504)) (node (lf 1098999269653364884) (lf 9371846805035894243374) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664576181) (lf 15838961772) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47830836371475) (lf 7516479504) (lf 1098992670099800144) (lf 47830836371475)) (node (lf 1548467) (lf 963886874261880848) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 8265096208204882935862) (lf 8523620447) (lf 8523620447)) (node (lf 141303956300009) (lf 792723703497785352) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88253503491431971867082756) (lf 1135002771931029550) (lf 8781587036667273412678) (lf 88253503491431971867082756)) (node (lf 6778691653) (lf 8265096195010743402526) (lf 6778691653) (lf 6778691653)) (node (lf 16443547813) (lf 1135023662652325972) (lf 16443547813) (lf 16443547813)) (node (lf 3318163) (lf 891809492638416908) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 9002947938064399990804) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 117660831318102) (lf 97318390292645) (lf 97318390292645)) (node (lf 13624729743) (lf 1008900880973955116) (lf 13624729743) (lf 13624729743)) (node (lf 62129856897071) (lf 16845553686) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 25839664226315) (lf 3187075) (lf 1153029267752779812) (lf 25839664226315)) (node (lf 64324987297813) (lf 1116987273641295888) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 9372062977818008420398) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298262528114529304756) (lf 1130533261996294212) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12282159239) (lf 810737553727979550) (lf 134153572876356) (lf 12282159239)) (node (lf 4362575925) (lf 138546787516432) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818512) (lf 954873077803057216) (lf 193520556818512) (lf 193520556818512)) (node (lf 14020088513050675347516) (lf 107761266884616) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8412526040113556504708) (lf 107214598045750) (lf 8781713156148537688168) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 774711499179786280) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 1135043453861691504) (lf 15638257863) (lf 15638257863)) (node (lf 3244303) (lf 7674737324360576057356) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 1153012774138593302) (lf 13355835527)) (node (lf 8707709976289488437388) (lf 1135030262339436640) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223377) (lf 1008900882047959084) (lf 6510223377) (lf 6510223377)) (node (lf 13577312605488510992464) (lf 1130531060825522212) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44531361898509) (lf 10939293712) (lf 114360350015526) (lf 44531361898509)) (node (lf 1098981675319459988) (lf 900818886352863248) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120967241) (lf 900818889037381684) (lf 8120967241) (lf 8120967241)) (node (lf 113038991888536552793096246) (lf 1044949473161969744) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1269907) (lf 774711505823563816) (lf 129757942218856) (lf 1269907)) (node (lf 4362592303) (lf 783713200876404766) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 1135024762163740736) (lf 1990885) (lf 1990885)) (node (lf 14093884496544902529086) (lf 1153030365385375752) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6715398561535624495238) (lf 116553870237760) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436416069) (lf 954855485616947240) (lf 5436416069) (lf 5436416069)) (node (lf 108807456308923179341512744) (lf 936833943771676680) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473693) (lf 90169483231246) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 82473304375316) (lf 1335431)) (node (lf 128104984289445) (lf 139648916504640) (lf 128104984289445) (lf 128104984289445)) (node (lf 1044945627757707400) (lf 9298167911833444024360) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 1130517865075179532) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3342691) (lf 8707908120375079010326) (lf 1138699)) (node (lf 105015105872015) (lf 86865713807376) (lf 105015105872015) (lf 105015105872015)) (node (lf 7852433477) (lf 9371765740242601426990) (lf 7852433477) (lf 7852433477)) (node (lf 66528306044981) (lf 138004682637422) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 5704687637) (lf 109964249595920) (lf 891820490170613828) (lf 5704687637)) (node (lf 1107989974220062870) (lf 123151745286160) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728715) (lf 954863182198341686) (lf 1728715) (lf 1728715)) (node (lf 9372063017957968232630) (lf 792711608869699592) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 303139) (lf 810743594935025710) (lf 8707800059272789360708) (lf 303139)) (node (lf 21475369020) (lf 963857187447767070) (lf 21475369020) (lf 21475369020)) (node (lf 7315693605) (lf 1135017065582559304) (lf 7315693605) (lf 7315693605)) (node (lf 1157564759124410592) (lf 792716007184711692) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 140749300727828) (lf 4630683653)) (node (lf 11611234443) (lf 116555749425219) (lf 11611234443) (lf 11611234443)) (node (lf 1495254455284219972) (lf 7822230229749414133804) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 8389500973) (lf 1130493676355878932) (lf 8389500973) (lf 8389500973))) (node (node (lf 139277) (lf 3506545) (lf 107763145932836) (lf 139277)) (node (lf 3557187603) (lf 1116985074618007568) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 9371900848231422787630) (lf 1761367) (lf 1761367)) (node (lf 139104933028021) (lf 16375832692) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10256632915856606773254) (lf 136350381572112) (lf 1071984266475061352) (lf 10256632915856606773254)) (node (lf 1564851) (lf 1135023662652096528) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 963870383332311094) (lf 8523603999) (lf 8523603999)) (node (lf 136905708437736) (lf 792724803009429512) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88255274414894044026257412) (lf 98966985769012) (lf 8781695123058330501190) (lf 88255274414894044026257412)) (node (lf 117111478853765) (lf 9371900839435329765406) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 9150593984532266614870) (lf 7449944167) (lf 7449944167)) (node (lf 3482023) (lf 1071953477733564428) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 6125057705276382412822) (lf 4764803079)) (node (lf 97318390243469) (lf 1135024764781297750) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040648847) (lf 1144008871808335916) (lf 16040648847) (lf 16040648847)) (node (lf 17114718443) (lf 1130534358420930582) (lf 17114718443) (lf 17114718443))) (node (node (lf 25840603750407) (lf 3416479) (lf 9076843009546522525732) (lf 25840603750407)) (node (lf 11363716799950764670996) (lf 819750793317302288) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1108003719927611542) (lf 8264961099116549947444) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66528440377399) (lf 140750642962500) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 118208171532435) (lf 107212987432990) (lf 127556637229126) (lf 118208171532435)) (node (lf 4094074925) (lf 1144052852273938448) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474257) (lf 1117002666804314176) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224719069) (lf 130851011411976) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 30239724199943) (lf 963870381587324982) (lf 1153055660864077932) (lf 30239724199943)) (node (lf 127008023060679) (lf 9297933724652820332584) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 698136016694919176) (lf 16040911015) (lf 16040911015)) (node (lf 3457297) (lf 9076734909961325903884) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3342681) (lf 936845489583292438) (lf 1122313)) (node (lf 61026049810447) (lf 136347495825475) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843385361) (lf 6715425586424339398702) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792527921232) (lf 138000521805862) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1225023080250851336) (lf 123156241842243) (lf 135251071254566) (lf 1225023080250851336)) (node (lf 65424633159703) (lf 98963563118608) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549304248285167688) (lf 7896161325630509187124) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 136905775538359) (lf 1130533264412213352) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 19059408916) (lf 954855485616750627) (lf 17181769832) (lf 19059408916)) (node (lf 4228309023) (lf 783713204097630238) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 1135030259721961536) (lf 1990887) (lf 1990887)) (node (lf 141304358953199) (lf 9076734907762302648328) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8486322024707295297670) (lf 117653516083264) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047094345) (lf 1116985074618204200) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915977) (lf 1130533257969762312) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408159) (lf 91268994875406) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 107761669537806) (lf 155653)) (node (lf 57727112224777) (lf 123158389325888) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 8265042157312772997160) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 698136016963354636) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 114359276273686) (lf 79791760605864921497911300)) (node (lf 11142328850567594852366) (lf 139646433361987) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 9150395804158429397038) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1130531060959739942) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 92369915805712) (lf 8707908129171172032550) (lf 12013707411)) (node (lf 100617327796375) (lf 900819985864507408) (lf 100617327796375) (lf 100617327796375)) (node (lf 680011) (lf 9371900851529957670964) (lf 680011) (lf 680011)) (node (lf 136905775440055) (lf 1130537662861443182) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1288081174635470870) (lf 810742501865848876) (lf 134156391448686) (lf 1288081174635470870)) (node (lf 12819292335) (lf 810734801861902366) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 1135043453861691456) (lf 1925283) (lf 1925283)) (node (lf 9445881521099734106334) (lf 1153051256106614792) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335443) (lf 3359023) (lf 8560027921910960783380) (lf 1335443)) (node (lf 8560081976655523119240) (lf 1135017068199903304) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 614411) (lf 6641611587432091074604) (lf 614411) (lf 614411)) (node (lf 1941613) (lf 1130538755796418572) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3309929) (lf 91270471270436) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 1116979577059786768) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134704470319301) (lf 95665028333614) (lf 134704470319301) (lf 134704470319301)) (node (lf 112434676557187077582258228) (lf 16845930564) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12147925125) (lf 117653515821072) (lf 1044943977013116998) (lf 12147925125)) (node (lf 1007677) (lf 954873077803057168) (lf 1007677) (lf 1007677)) (node (lf 9224371956932425629850) (lf 1135007169977516086) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440393833) (lf 1153002877594271752) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1368227) (lf 954858789453594670) (lf 1153049061109858372) (lf 1368227)) (node (lf 1614019) (lf 1144001175226941470) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 963886876006727764) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 7305649320498383061004) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3473729) (lf 129752305074196) (lf 13221568645)) (node (lf 1417261) (lf 1135023665269669972) (lf 1417261) (lf 1417261)) (node (lf 16040730827) (lf 819749694476828716) (lf 16040730827) (lf 16040730827)) (node (lf 130307833233580) (lf 1130531059751780372) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 94567463469188) (lf 3309941) (lf 130852890460196) (lf 94567463469188)) (node (lf 12282388627) (lf 819749693805658128) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003799) (lf 9150593962542034059310) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461493) (lf 2097403) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 84023517546408279781031942) (lf 138551552344080) (lf 140753864360052) (lf 84023517546408279781031942)) (node (lf 1466523) (lf 1135024762163740688) (lf 1466523) (lf 1466523)) (node (lf 17114587351) (lf 9298167919530025418806) (lf 17114587351) (lf 17114587351)) (node (lf 1007731) (lf 1153012773199069192) (lf 1007731) (lf 1007731))) (node (node (lf 125906229469349) (lf 1008905283517022260) (lf 9003056057440805912656) (lf 125906229469349)) (node (lf 1026930679425286276) (lf 9371954882630858309662) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 9372062999808240975958) (lf 7449927751) (lf 7449927751)) (node (lf 3211529) (lf 114358605185036) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3391821) (lf 8560027923010472411158) (lf 4764917767)) (node (lf 130304812884133) (lf 1144031966183538774) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071978771065127054) (lf 7896161321232462676012) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040911023) (lf 11007123492) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 3359103) (lf 882802295128490022) (lf 11745222795)) (node (lf 134702859460773) (lf 1008901980485435408) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120885333) (lf 1008905279020466228) (lf 8120885333) (lf 8120885333)) (node (lf 69826975260759) (lf 1044943975603830854) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7896026205551422750854) (lf 89620801781790) (lf 17181491270) (lf 7896026205551422750854)) (node (lf 1024061) (lf 756691606333358110) (lf 1024061) (lf 1024061)) (node (lf 843877) (lf 116555749425216) (lf 843877) (lf 843877)) (node (lf 139104664527037) (lf 7674728314962298044424) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 100617059377319) (lf 1135014320695902262) (lf 100617059377319) (lf 100617059377319)) (node (lf 4899528773) (lf 8264952085320225423400) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642343) (lf 1130494775062216712) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162391) (lf 1153055654421626892) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 8560226076996030562318) (lf 1106053)) (node (lf 97318121824421) (lf 13087146048) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147913) (lf 9371846801737359360040) (lf 128106595147913) (lf 128106595147913)) (node (lf 1049465172316979368) (lf 138000521592844) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11342520455) (lf 3490145) (lf 17181098006) (lf 11342520455)) (node (lf 97318524477583) (lf 1144052854756982908) (lf 97318524477583) (lf 97318524477583)) (node (lf 16309199059) (lf 7379517380278345973806) (lf 16309199059) (lf 16309199059)) (node (lf 9224480056519836713138) (lf 1441915) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 100066497314832) (lf 13960085584) (lf 14161436819)) (node (lf 135802505322663) (lf 100063074762768) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 9150593965840568942644) (lf 1810635) (lf 1810635)) (node (lf 135805995245751) (lf 140754334679156) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12819095703) (lf 963864889196724268) (lf 17181868148) (lf 12819095703)) (node (lf 17114325167) (lf 7379517371482252951582) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 954873079682203720) (lf 1876069) (lf 1876069)) (node (lf 9408965512754617893054) (lf 792711609138135052) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 872488965) (lf 3391797) (lf 1153011674492731412) (lf 872488965)) (node (lf 1400875) (lf 1144024269602144328) (lf 1400875) (lf 1400875)) (node (lf 7315529803) (lf 8264925065921484406828) (lf 7315529803) (lf 7315529803)) (node (lf 8389501035) (lf 10403037198) (lf 8389501035) (lf 8389501035))) (node (node (lf 7453250302387237781643) (lf 3211631) (lf 8707610890496253411364) (lf 7453250302387237781643)) (node (lf 97318524526761) (lf 810740295393411088) (lf 97318524526761) (lf 97318524526761)) (node (lf 134704470204565) (lf 7822320302841473335342) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641320661) (lf 16846028880) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 954862087049461892) (lf 123156241842192) (lf 1044949474571255888) (lf 954862087049461892)) (node (lf 1007659) (lf 1117002666804314128) (lf 1007659) (lf 1007659)) (node (lf 138553499295956) (lf 9150485880549023481910) (lf 138553499295956) (lf 138553499295956)) (node (lf 1693419988264583272) (lf 7674521149379438624776) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 29140078370853) (lf 1008901980485607470) (lf 1153056757691367492) (lf 29140078370853)) (node (lf 1613893) (lf 9150485867354883948574) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 9298167936022699835476) (lf 15906676933) (lf 15906676933)) (node (lf 3260675) (lf 91268860657676) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 17181081620) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 1008923975214694486) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027382927) (lf 900814488306450476) (lf 14027382927) (lf 14027382927)) (node (lf 69826572574827) (lf 1130493676490096662) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11543879812) (lf 3424633) (lf 7305793448880598712356) (lf 11543879812)) (node (lf 1482805) (lf 963864884028997648) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1135002771931398190) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040563618513076) (lf 1130517868833275972) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10671546503) (lf 756694358199435294) (lf 127556503011396) (lf 10671546503)) (node (lf 2056347) (lf 1135030259721961488) (lf 2056347) (lf 2056347)) (node (lf 17114587295) (lf 1144014369366868022) (lf 17114587295) (lf 17114587295)) (node (lf 2056435) (lf 936845488643768328) (lf 2056435) (lf 2056435))) (node (node (lf 8412526040113757855906) (lf 1135006073083625524) (lf 1153052360450097232) (lf 8412526040113757855906)) (node (lf 12027736550504451858498) (lf 9298275992726942973982) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6912794663) (lf 9298276029010826690656) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 17181016076) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3178833) (lf 1153011674626949142) (lf 13355786375)) (node (lf 8707655931444491223180) (lf 1117015860944044067) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7583965257) (lf 963864885774172204) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946257) (lf 891802896575283236) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745353871) (lf 3473791) (lf 140749300875302) (lf 11745353871)) (node (lf 1098981675319574676) (lf 1144009971319816208) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510256201) (lf 1144013269854847028) (lf 6510256201) (lf 6510256201)) (node (lf 69826975031351) (lf 140750777180230) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1220745) (lf 1134996726899245086) (lf 134154378182736) (lf 1220745)) (node (lf 138551150149804) (lf 7822194193255813709854) (lf 138551150149804) (lf 138551150149804)) (node (lf 106994141370981130044981282) (lf 1008923970718318656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513899808129212) (lf 7674737322161552801800) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 127005875314855) (lf 109955995164736) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047028807) (lf 7379517376979811090472) (lf 7047028807) (lf 7047028807)) (node (lf 62129453998121) (lf 16845438984) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375389) (lf 7674521152677973508110) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 1153051256509267982) (lf 1597573)) (node (lf 128104984289447) (lf 138549404860480) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035209) (lf 9150539916047970631720) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 1130511268005314572) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261111941) (lf 3195235) (lf 8560226081394077073430) (lf 110512261111941)) (node (lf 131403519221903) (lf 783713199668314128) (lf 131403519221903) (lf 131403519221903)) (node (lf 16309182611) (lf 819750797209681966) (lf 16309182611) (lf 16309182611)) (node (lf 68727329415221) (lf 138002669371472) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5704425491) (lf 109955994902544) (lf 16376004724) (lf 5704425491)) (node (lf 1107989974220161190) (lf 109955995140112) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827019) (lf 1144013269855240244) (lf 1827019) (lf 1827019)) (node (lf 135805189939383) (lf 8707493781512778776584) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1843359) (lf 94568939651116) (lf 9002902928456405270596) (lf 1843359)) (node (lf 175926223028284) (lf 9371765731446508404766) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258149) (lf 9298122893429356281928) (lf 7047258149) (lf 7047258149)) (node (lf 141304224751841) (lf 7674512144379207122956) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 9076545763175022510100) (lf 1409392645)) (node (lf 7181033515) (lf 1008922875703066708) (lf 7181033515) (lf 7181033515)) (node (lf 5436383245) (lf 9371729710346070769708) (lf 5436383245) (lf 5436383245)) (node (lf 68727060930605) (lf 1130533258372415502) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 106507) (lf 3408241) (lf 891809494249029668) (lf 106507)) (node (lf 11879678120) (lf 963862685005709328) (lf 11879678120) (lf 11879678120)) (node (lf 1098995421161226388) (lf 8265096203806836424750) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 134706483601589) (lf 16846258284) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 30238650327047) (lf 10939662352) (lf 1107999869354557520) (lf 30238650327047)) (node (lf 1548459) (lf 1008922871206674448) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 954863184077553718) (lf 6510338079) (lf 6510338079)) (node (lf 141303956283625) (lf 90169080578056) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88255274414894044227608610) (lf 1144009973803499566) (lf 9002947965552190685254) (lf 88255274414894044227608610)) (node (lf 5704818693) (lf 954849989938020382) (lf 5704818693) (lf 5704818693)) (node (lf 15369543845) (lf 1144030862041284692) (lf 15369543845) (lf 15369543845)) (node (lf 3326211) (lf 936845488912203788) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 1153035863748902932) (lf 1006706695)) (node (lf 97318390292621) (lf 1117010366271782998) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040681615) (lf 94565516705836) (lf 16040681615) (lf 16040681615)) (node (lf 69826572574767) (lf 1130511268676403222) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 17043571204103) (lf 3219847) (lf 8560181053094384680996) (lf 17043571204103)) (node (lf 11363716799950764785700) (lf 1135001672419213328) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1108007568553951430) (lf 9372080992216517935150) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040562678857908) (lf 1130534361507938372) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14429642887) (lf 819744752982736926) (lf 135253084520516) (lf 14429642887)) (node (lf 4362575917) (lf 139646433361936) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490641) (lf 963880277192015936) (lf 141302345490641) (lf 141302345490641)) (node (lf 1711436586065756220) (lf 108860778528776) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1368103) (lf 900819991971561526) (lf 9003074085033454960744) (lf 1368103)) (node (lf 14430052551) (lf 7379472340983537303592) (lf 14430052551) (lf 14430052551)) (node (lf 15638257831) (lf 1144050653250650224) (lf 15638257831) (lf 15638257831)) (node (lf 3260687) (lf 1153030365653811212) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11208417415) (lf 3178841) (lf 11812388886) (lf 11208417415)) (node (lf 1433647) (lf 1135030264486920288) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 9298167914032467279916) (lf 7583965201) (lf 7583965201)) (node (lf 1657386792662171752) (lf 1130533259848810532) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 44531361898505) (lf 98966985793588) (lf 127554489745446) (lf 44531361898505)) (node (lf 1499191) (lf 954862082686615568) (lf 1499191) (lf 1499191)) (node (lf 12691900407449786155080) (lf 9150485879449511854132) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 113039213253971785714155574) (lf 1130533262801600592) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1269899) (lf 810740295393411107) (lf 130857453863016) (lf 1269899)) (node (lf 4362592287) (lf 7379481342685233922078) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 1144031961552699456) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902398014) (lf 8560226073697495678984) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8486322024707362447522) (lf 116561319460928) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7047028805) (lf 963862685005905960) (lf 7047028805) (lf 7047028805)) (node (lf 108807751456828358694338600) (lf 1130517864806744072) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490077) (lf 7231862345302922264590) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3309867) (lf 6125057704176870785044) (lf 1597575)) (node (lf 128104447385737) (lf 139646432993344) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044949476249747592) (lf 1116985074618597416) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726091) (lf 1044920335097200652) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739467) (lf 3178857) (lf 1153049058022850582) (lf 1006739467)) (node (lf 131404458746023) (lf 900806791724777488) (lf 131404458746023) (lf 131404458746023)) (node (lf 5704818709) (lf 900815587818078254) (lf 5704818709) (lf 5704818709)) (node (lf 66528305913909) (lf 138005085290612) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182981059645083369476) (lf 116553869975568) (lf 936856486444400708) (lf 10182981059645083369476)) (node (lf 9076653868811560468630) (lf 7516717072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 963870381587300406) (lf 2056403) (lf 2056403)) (node (lf 9150697582724241866934) (lf 7674485120582419595272) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 319523) (lf 819750800632234030) (lf 9002947964452679057476) (lf 319523)) (node (lf 565315) (lf 1008893184392560670) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1144024264971518024) (lf 7852564549) (lf 7852564549)) (node (lf 141304291885280) (lf 7674521151578461880332) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 107762072190996) (lf 4630814725)) (node (lf 15772000427) (lf 116561319690324) (lf 15772000427) (lf 15772000427)) (node (lf 1495239061718728716) (lf 8264952087519248678956) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 139104127639725) (lf 1130494775867523092) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3020038157) (lf 3539313) (lf 108862657576996) (lf 3020038157)) (node (lf 7717953587) (lf 1134999473395925008) (lf 7717953587) (lf 7717953587)) (node (lf 5839151127) (lf 963865985285799982) (lf 5839151127) (lf 5839151127)) (node (lf 136905641205973) (lf 16846323828) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10256777031044682629126) (lf 136347495456784) (lf 140753059053672) (lf 10256777031044682629126)) (node (lf 1564843) (lf 1144030862041055248) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 9298122883533751631926) (lf 15101321431) (lf 15101321431)) (node (lf 140754200477928) (lf 91268592222216) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 99517413531813) (lf 954862087988478004) (lf 1153049061244076102) (lf 99517413531813)) (node (lf 125907571875973) (lf 963857189192777758) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986815079) (lf 9298167937122211463254) (lf 7986815079) (lf 7986815079)) (node (lf 3514795) (lf 1098975075497836556) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543626759) (lf 3260743) (lf 792723704437309462) (lf 1543626759)) (node (lf 130304007577765) (lf 1135024762163740739) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978771065159878) (lf 7822320301741961707564) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 140203773485231) (lf 140747891458070) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9961448974183116652550) (lf 3441021) (lf 1153049058962374692) (lf 9961448974183116652550)) (node (lf 99517816152213) (lf 95661806960656) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553853078) (lf 819754095744565300) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69827109511271) (lf 140750642700356) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 118209782145171) (lf 900809546275553310) (lf 129755660517446) (lf 118209782145171)) (node (lf 499765) (lf 6641584558137745408030) (lf 499765) (lf 499765)) (node (lf 15101305041) (lf 1135017065582231616) (lf 15101305041) (lf 15101305041)) (node (lf 141304224719037) (lf 134149546344456) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 56628540203047) (lf 1008906383028650038) (lf 1153056760509939822) (lf 56628540203047)) (node (lf 15503909063) (lf 8264925063722461151272) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 1130484879457419272) (lf 16577781959) (lf 16577781959)) (node (lf 3490065) (lf 1153035863212032012) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541129293829) (lf 3359067) (lf 1107982275423682582) (lf 22541129293829)) (node (lf 61026049777679) (lf 138549404860528) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192721) (lf 810743594733699118) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986913395) (lf 11141341222) (lf 7986913395) (lf 7986913395))) (node (node (lf 1225023080250834952) (lf 136350381572163) (lf 17181229094) (lf 1225023080250834952)) (node (lf 11437260579116744491030) (lf 1116991671687872528) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1549304248956272712) (lf 8265096207105371308084) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 140204444672231) (lf 140753058881640) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 19059408908) (lf 954855490918711336) (lf 130857722298476) (lf 19059408908)) (node (lf 8523341879) (lf 9371729702649489375262) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 1144037459110920256) (lf 1892547) (lf 1892547)) (node (lf 141304358953183) (lf 1153035862943596552) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1384489) (lf 117660831105088) (lf 1384489) (lf 1384489)) (node (lf 5436416009) (lf 1134999473396121640) (lf 5436416009) (lf 5436416009)) (node (lf 136904835915945) (lf 1130537656016338952) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440927) (lf 11812323342) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 114358739402766) (lf 155655)) (node (lf 1333122667058085924) (lf 7516717091) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 110514274869385) (lf 900812291967615016) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835670185) (lf 1130481581190922252) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9740205152082650513412) (lf 3375457) (lf 127553416003606) (lf 9740205152082650513412)) (node (lf 11142328850567594819598) (lf 1135043456478969976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5839167571) (lf 9297969756748374245422) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 1130533259983028262) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 94568939094032) (lf 1153049059096592422) (lf 14161191059)) (node (lf 135801968418983) (lf 954863182198259728) (lf 135801968418983) (lf 135801968418983)) (node (lf 1558312547588390986) (lf 8265105214304626065460) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 136905775308983) (lf 1130538762373087342) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1288081174635470862) (lf 819749701120606252) (lf 135255903092846) (lf 1288081174635470862)) (node (lf 12819292319) (lf 9150395795362336374814) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 1144050653250650176) (lf 1990851) (lf 1990851)) (node (lf 9445881521099734106302) (lf 1153055654153191432) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597587) (lf 3408175) (lf 8707601874500905631764) (lf 1597587)) (node (lf 1044928033423917192) (lf 1135017065582231619) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925323) (lf 6715398563727063498796) (lf 1925323) (lf 1925323)) (node (lf 68727060930667) (lf 140747891376140) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624254603) (lf 3342697) (lf 7231871364596804927524) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 1134993975837704208) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 117112149942421) (lf 1116988373153087534) (lf 117112149942421) (lf 117112149942421)) (node (lf 112434528969722038816768052) (lf 13288824902) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14295408773) (lf 117658683621392) (lf 1098987172541661254) (lf 14295408773)) (node (lf 516147) (lf 963880277192015888) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 1144014369366474806) (lf 15101305045) (lf 15101305045)) (node (lf 8121147509) (lf 6124994647185017716744) (lf 8121147509) (lf 8121147509))) (node (node (lf 1400995) (lf 954858784151855150) (lf 9003074065242245660740) (lf 1400995)) (node (lf 1630403) (lf 7822320294045380313118) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 9150548947436481200212) (lf 15638241477) (lf 15638241477)) (node (lf 3195139) (lf 8560027917512914272268) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 130851816718356) (lf 10000375941)) (node (lf 59926403964941) (lf 1135023662652096579) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027415695) (lf 7822239236948668891180) (lf 14027415695) (lf 14027415695)) (node (lf 138554371817644) (lf 1130533258775068692) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 9463480452) (lf 3252619) (lf 134151425392676) (lf 9463480452)) (node (lf 16308953267) (lf 94562295316496) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 9298167915131978907694) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 891820488761327684) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671546515) (lf 139646432731152) (lf 140753998577782) (lf 10671546515)) (node (lf 2056371) (lf 1144031961552699408) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 9371954895824997842998) (lf 14967038111) (lf 14967038111)) (node (lf 1007723) (lf 11812274184) (lf 1007723) (lf 1007723))) (node (node (lf 99517413499013) (lf 1008913530995081268) (lf 9076843033735778336848) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 1116979577060458526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 9372081014206750490710) (lf 7449927719) (lf 7449927719)) (node (lf 3227913) (lf 127552744914956) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3457357) (lf 8781388851895389683734) (lf 4765048839)) (node (lf 130303739076749) (lf 123156241973344) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978770662473870) (lf 954857686519414828) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718383) (lf 11006861348) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938911367) (lf 3383707) (lf 936845490657034278) (lf 96217938911367)) (node (lf 134702322458773) (lf 95665028186128) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510272585) (lf 98963563216948) (lf 6510272585) (lf 6510272585)) (node (lf 69826975260727) (lf 1130531063107223622) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1237141) (lf 86868935335966) (lf 127557308317776) (lf 1237141)) (node (lf 12685058221) (lf 9371702681051725103134) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 1117009263874179136) (lf 876645) (lf 876645)) (node (lf 9445872513900345131228) (lf 8560172030501967134728) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 96218610196615) (lf 1144014371850010678) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259987013) (lf 9150395800859894513704) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 96767426232328) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211543) (lf 1153056753933271052) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 9076734911060837531662) (lf 1138821)) (node (lf 92919941079177) (lf 136350381572160) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035269) (lf 7896161319033439420456) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150634525732254580904) (lf 10403020812) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13490004103) (lf 3514795) (lf 1153029266813255702) (lf 13490004103)) (node (lf 131403519221927) (lf 1144052856904466556) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916691) (lf 7822239238048180518958) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 2056368) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 4295254032) (lf 15570698344) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 1116992771199516688) (lf 135802505322647) (lf 135802505322647)) (node (lf 2056413) (lf 9298167918430513791028) (lf 2056413) (lf 2056413)) (node (lf 140204310323415) (lf 792710509358055432) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14966579351) (lf 963864884029186092) (lf 17181884534) (lf 14966579351)) (node (lf 17114325151) (lf 8264961087021922041886) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 9371900862525073948744) (lf 7315726437) (lf 7315726437)) (node (lf 141304359002361) (lf 9076437672385918910476) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 91269397528596) (lf 1409359877)) (node (lf 3154485291) (lf 963886879429279828) (lf 3154485291) (lf 3154485291)) (node (lf 7315480645) (lf 783720900679024684) (lf 7315480645) (lf 7315480645)) (node (lf 68727060930661) (lf 16845488142) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1155085) (lf 3244399) (lf 1153012775078117412) (lf 1155085)) (node (lf 97318457409704) (lf 819747494782369808) (lf 97318457409704) (lf 97318457409704)) (node (lf 1098999269653364932) (lf 8265042160611307880494) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641320629) (lf 15570526312) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237015) (lf 123151745310736) (lf 1062963873080770640) (lf 1237015)) (node (lf 11585104751533025017898) (lf 1135017065582231568) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1826911) (lf 9298059833138968330294) (lf 1826911) (lf 1826911)) (node (lf 141303956300021) (lf 8707538817509052563464) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 29139809902597) (lf 1008913530592428078) (lf 8560226107782356140102) (lf 29139809902597)) (node (lf 5704851525) (lf 9298059819944828796958) (lf 5704851525) (lf 5704851525)) (node (lf 15906676901) (lf 9371954912317672259668) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 11812306956) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 7674728321559367811092) (lf 13221666949)) (node (lf 11068532865973856059404) (lf 1008923977362178134) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040730767) (lf 954857684640202796) (lf 16040730767) (lf 16040730767)) (node (lf 62129856929839) (lf 138000521674774) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1171471) (lf 3449251) (lf 8560172045895129923620) (lf 1171471)) (node (lf 29140480991253) (lf 1008900880973791248) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164759) (lf 1144009971320356910) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298276040563618382004) (lf 1044942876092203076) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12282224791) (lf 774708756708950046) (lf 129755526299716) (lf 12282224791)) (node (lf 9224227824150015983770) (lf 1144037459110920208) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 9372062982216054931510) (lf 1843297) (lf 1843297)) (node (lf 2056427) (lf 1044931879700856840) (lf 2056427) (lf 2056427))) (node (node (lf 8412490009117514285188) (lf 1144013272338382900) (lf 1153055658985029712) (lf 8412490009117514285188)) (node (lf 12027664485213765386246) (lf 9372062969021915398174) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040927463) (lf 9372063005305799114848) (lf 16040927463) (lf 16040927463)) (node (lf 3162383) (lf 7674728317161321299980) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134610055) (lf 3244369) (lf 91269531746326) (lf 10134610055)) (node (lf 8707709976289488486540) (lf 1117015863829921888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436416017) (lf 9150548925446248644652) (lf 5436416017) (lf 5436416017)) (node (lf 62129856913489) (lf 1130512369127571492) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 783713206178758790) (lf 3506559) (lf 107763280150566) (lf 783713206178758790)) (node (lf 1098977826827436180) (lf 819754091852234768) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120967253) (lf 7896107282434980642868) (lf 8120967253) (lf 8120967253)) (node (lf 113039213253971786519593046) (lf 140750776918086) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 10067542152) (lf 1135014319085289502) (lf 135253889826896) (lf 10067542152)) (node (lf 1564735) (lf 7895981169550786134046) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 117655261069376) (lf 1892581) (lf 1892581)) (node (lf 9335178535360133824700) (lf 8560181037701221892104) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100617059360903) (lf 109964249595968) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899528713) (lf 8264961092519480180776) (lf 4899528713) (lf 4899528713)) (node (lf 66527500509225) (lf 1130511267736879112) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391773) (lf 1153003977508569102) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 6051207677487115059220) (lf 1138823)) (node (lf 128104447402121) (lf 138546787147840) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044949476249747652) (lf 9298113868637915480104) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315742763) (lf 1130512367516958732) (lf 7315742763) (lf 7315742763))) (node (node (lf 13490266249) (lf 3228003) (lf 9076734915458884042774) (lf 13490266249)) (node (lf 96218744414351) (lf 810734797835190288) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 9150404811357684154414) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 138004279984232) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3556941829) (lf 109962102112272) (lf 16510222454) (lf 3556941829)) (node (lf 1107989974220161174) (lf 116553870213136) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056415) (lf 9298276004821570879540) (lf 2056415) (lf 2056415)) (node (lf 9372063017957968363734) (lf 9076428662987640897544) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1835166) (lf 1135001675037114412) (lf 1153030369411907652) (lf 1835166)) (node (lf 175926223028284) (lf 900806791725056030) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852630117) (lf 9150593976835685220424) (lf 7852630117) (lf 7852630117)) (node (lf 1157564759124410592) (lf 1153002877862707212) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 11812372500) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 1008922877850550356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315529741) (lf 810742495222071340) (lf 7315529741) (lf 7315529741)) (node (lf 7584194605) (lf 1130485979774369812) (lf 7584194605) (lf 7584194605))) (node (node (lf 1140957189) (lf 3457393) (lf 1044931881579905060) (lf 1140957189)) (node (lf 1466419) (lf 1008898681950502928) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 954858786031042606) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028069) (lf 15973179502) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 47830836371463) (lf 7516741648) (lf 140751448440912) (lf 47830836371463)) (node (lf 1548443) (lf 116555749425168) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 9150539923744552026166) (lf 8523604055) (lf 8523604055)) (node (lf 1153058410315284712) (lf 8707601867903835865096) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88255274378863047984037892) (lf 1144009971319988270) (lf 9076734941847163109446) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 9150539910550412492830) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 9372062998708729348180) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3350935) (lf 1044931879969292300) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 8707908119275567382548) (lf 1543577607)) (node (lf 95119232770189) (lf 1117010363385823299) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845511) (lf 1116987273641459756) (lf 16040845511) (lf 16040845511)) (node (lf 13503521126143666995246) (lf 1130531059885998102) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 25839664226311) (lf 3375485) (lf 1153030367264423972) (lf 25839664226311)) (node (lf 11363716799950764785684) (lf 1144008871808172048) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 999917328870719638) (lf 819754092523339828) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023543) (lf 1130537660042870852) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 89620801388574) (lf 17181474884) (lf 14429905047)) (node (lf 532541) (lf 1135043453861691408) (lf 532541) (lf 532541)) (node (lf 15101321425) (lf 1008916274136809536) (lf 15101321425) (lf 15101321425)) (node (lf 1711436586065690684) (lf 114358336749576) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 30239724216359) (lf 954863187500105782) (lf 1153055660595642472) (lf 30239724216359)) (node (lf 15503794375) (lf 8264916056523206393896) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 1144052852273938544) (lf 16577847527) (lf 16577847527)) (node (lf 3375377) (lf 8560226075896518934540) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355901063) (lf 3211609) (lf 882802294054748182) (lf 13355901063)) (node (lf 25841409253391) (lf 1144037461594194016) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192777) (lf 1144008871808729132) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662171728) (lf 1130537657895387172) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 44531361882121) (lf 100066497421366) (lf 130853024677926) (lf 44531361882121)) (node (lf 65424633258023) (lf 963869282075574288) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549291054145634376) (lf 9298059832039456702516) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 140204444672243) (lf 1130537660848177232) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 156134677839884) (lf 819747502097350696) (lf 134155988795496) (lf 156134677839884)) (node (lf 8523358271) (lf 7895990176750040891422) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 123152819290176) (lf 1876131) (lf 1876131)) (node (lf 14093884496544365527102) (lf 8707800026287440527368) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8486285992611741450374) (lf 117653516058659) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899512329) (lf 1008898681950699560) (lf 4899512329) (lf 4899512329)) (node (lf 108807751488355205487591464) (lf 1044920334828765192) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522845) (lf 7305649321597894688782) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204363) (lf 3391789) (lf 792723704303091732) (lf 1204363)) (node (lf 128104984289417) (lf 963880282359513160) (lf 128104984289417) (lf 128104984289417)) (node (lf 1044949476249731208) (lf 1134999473396514856) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943819) (lf 1130531059214909452) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 3211625) (lf 1153051257046138902) (lf 2885787659)) (node (lf 131403384938639) (lf 954849988058529808) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433429) (lf 954858784151830574) (lf 7852433429) (lf 7852433429)) (node (lf 68727329300533) (lf 138005219508342) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12147925139) (lf 116559171977232) (lf 1044942877501489220) (lf 12147925139)) (node (lf 516157) (lf 136347495432208) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 1008906378532094006) (lf 1728667) (lf 1728667)) (node (lf 9372063017957162926262) (lf 9076437670186895654920) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 352291) (lf 819750794189783086) (lf 9076734940747651481668) (lf 352291)) (node (lf 581699) (lf 86868935311390) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 9298276015816687157320) (lf 7852564517) (lf 7852564517)) (node (lf 141304291852512) (lf 1153003977374351372) (lf 141304291852512) (lf 141304291852512)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 108861583835156) (lf 9463472261)) (node (lf 11745452171) (lf 1117009266760155220) (lf 11745452171) (lf 11745452171)) (node (lf 1495254455284219916) (lf 810742498443296812) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 139104127590573) (lf 138000521658388) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3020005381) (lf 3391859) (lf 114360215797796) (lf 3020005381)) (node (lf 12282405043) (lf 1144006672784883728) (lf 12282405043) (lf 12282405043)) (node (lf 7986667591) (lf 9298122879135705120814) (lf 7986667591) (lf 7986667591)) (node (lf 136905641205941) (lf 16510050422) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10256777044239291965458) (lf 138546786885648) (lf 1071986465498316908) (lf 10256777044239291965458)) (node (lf 1564827) (lf 1008923970718318608) (lf 1564827) (lf 1564827)) (node (lf 1843423) (lf 9371909859828724056118) (lf 1843423) (lf 1843423)) (node (lf 140754200461544) (lf 7305658325498614562824) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 95119098552453) (lf 963869287243235380) (lf 1153051260267364422) (lf 95119098552453)) (node (lf 125908377182341) (lf 9298122870339612098590) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274567) (lf 1117010363386036310) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 140749300662284) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3293511) (lf 90170020102166) (lf 2617368583)) (node (lf 103915728511117) (lf 1135024766928781398) (lf 103915728511117) (lf 103915728511117)) (node (lf 999913480043151502) (lf 900814490990870572) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16040943791) (lf 140754333909014) (lf 16040943791) (lf 16040943791))) (node (node (lf 9961448981879698046982) (lf 3473789) (lf 1153051257985663012) (lf 9961448981879698046982)) (node (lf 134702322573477) (lf 900815587817930768) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798001593970114710) (lf 900818886352961588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827109511255) (lf 140754334285892) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 100615985488007) (lf 900806791725080606) (lf 130855172161606) (lf 100615985488007)) (node (lf 8389107765) (lf 756691603112132638) (lf 8389107765) (lf 8389107765)) (node (lf 17248821469) (lf 1144024264971190336) (lf 17248821469) (lf 17248821469)) (node (lf 141304224653533) (lf 135249057988616) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88859811084653856798556166) (lf 100066497790006) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430036103) (lf 810740296198815784) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 738675560167014408) (lf 16577781927) (lf 16577781927)) (node (lf 3522833) (lf 8707908114877520871436) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40134926016521) (lf 3391835) (lf 140749300744214) (lf 40134926016521)) (node (lf 11142112669538808283150) (lf 138546787516483) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12396716473473078722576) (lf 7379508373079091216430) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 111830139851395719213236274) (lf 16845684774) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1543675923) (lf 89620801110032) (lf 7674728331454972461094) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 1135006070465789968) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1549304248956256328) (lf 954862084565925940) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 140204444672215) (lf 1130534364192292972) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 156134677839884) (lf 954870334661230632) (lf 134156257230956) (lf 156134677839884)) (node (lf 4228243487) (lf 810734798640676894) (lf 4228243487) (lf 4228243487)) (node (lf 1892515) (lf 136347495825472) (lf 1892515) (lf 1892515)) (node (lf 141304358953151) (lf 8707908112678497615880) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 22542605918217) (lf 123151745286179) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 1144006672785080360) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 1130538755527983112) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473695) (lf 936845489046421518) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p38037 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a043ac86caa5cf1fbc3fd46f584820d3a378d2e7109d15ae37a856b0de14d9e0199346a6cb08543055363833a17340f05361873e172425f83d2a6bf0a3c94f535d809e05ba9adc5b107894d6646987c3010d095612f8255069d4d5e4428814a6ab1604334535384c203229a8c58f0be94d369a685f4a69f0f449a6d2d711394d2e32193498b021b2a9a3c39d0b3a126c1db43cf873e0f3a26ec39f10ba0f3a26dc4db0a2613729a2c48b09b14d0e34085b10b154d0624e83b6a4270e94909533f8066021a99ec04726014cee17d9336898f172426383d2a6734c9c02d88a5010e1f2e44287ca8637177403683e086330c6419d831aa66f067499a47d3918e1f4a99ac5c100c60782409c81305e722c43f442ef85e60ccc1775333a3f60612998c54307aa1352931c07924c54cbe0a8854709b149c61c692708dab103c2d386088d9f1b3c6758363186d1b3e1ac835306aa3102324c6d50ae61b3a323c6490ae2191a996c741017a4b0c31d824f11be208645c8820a6571a6434e8d68a653119422e80ab01dd208e4258822a64f16fc2fa5325845e0a12991c5b503a54c862538524a63f1a04366531d8d0216c436641fb870e0e2c0fd531b870a0c4a98cc56f0ae219a298bd31522cd45ae8b3916b0cd645a2453c83d114d06de2d69250806f066c01b8249036d4c56395916ca627028c077531181460322987c74b0e921e6a38fc6810da11c6e38d857b0e3d44c689791310cd644b2986c1a52617177c0fd43c9874a149c1e4530991d620d64678834a60f175c3bd8718a60b09ac139823b018d4c0e38c87170622135a980c0a3018d4bfe0ba80c6a5fb123434648c190b2235446052ada55a443a97dc1a7047600a297cc77b0cd14bde00d858aa5eb17341e8c39f07a14bce395918aa5e30e7c03383d29187202445888c2a5df0afc1a752ed834a176c2c552eb8a7e117a974d2e915fe1a5c57a52e98d321a7459d52e791aa1f12972c80f11394b8e42b88d30f8521c64678870a40f1d0490352e18b161d343438524a5bf173c30552dd865e20fc4738836a5b70dcc1c948cd86ae0e523dcc7b911994b661cf83cca5af234c42b52d5833606da3a9c7410ea54b4e3a0835f0ea54b463a686830a494b3e2c983f50be94b36363876aa59705442a38192819b15341c7878a8197032c00780cca59311cc07c52c78e9615143898788a5330dcc94c52c58d861ac42c552c386c618ec3ab52c186b214c495fc553257b0e5c446888f108d4aee3a4852b0d721dba95cc633240d4ade24f817aa56b109c3a785490cb61e2c19e86228edb1d243b5876d0d0216ac2c552b3809e0f0a3d4c7c50f4f002c3d487a6a5631d2c37b87890a261a32957c5530eee4a2e8fc888680130024000928aa55b1ca488b52ab871a1e32954c5a904221832953c595036d4a96389879ea54712942548524a543153c0cb529f834a175410a81f6852f02a414b80eea53b1b0439d529b874e10242e983e0a5330d641cb487986d20dac0e947af8f5e21e427d478d8e961e3294bc3a507914a5624c84faa527169c1e048c58b5a0f02455c8d311551ece3d988c4a523110c22484cd0a494a3e2da805107894a362b08196901b21dc403c8d5100d1ede3db880c815b05d4056528b89f649641db528991464a1e4588878a4ef069493b5285837e00a2941c44d250549de0fc85d50bc2106a3fcd2770ff11f063fc87c1110e154a941c44b054d4a063a581fb0bb6177c3c6527f8bbe07e293ec1a503f549ee11c82ad054d49e633380ed054d49de4738886a4eb04840938028a4e708e4153525fa4be154a938c74b0a92199c3c5526f834a17840fd526d8f261e3c6bd47e391621f8a935c6810d9549a692c84f6a4cf1d243b6526591aa213a931c5e103f121ce4738872a4c31fbc444481f91b6207a92fc8d911114976303841ea4b713ec92cc84f11aa21da92bc82f119e1fc23c3c74b0f0d495642788d5113d494e1bb83811939494630d8642a49f239433b48dd905e233c46e524d84720a8a925c5d10c1149262d286cd0af61822309c56f0e311846308856f0c25491e3fa88e0a48b02bc3129232a487175c38c5241916a19ea91fc67911cb239447388b2916f488431a88df0cee1eee3dd88b6a4430d84910523da3f2235a91dc8d9245f0d749175239863a48de1a182aaa46b069c0d4834ea46708e413752318bd619e23aac7410ea948be3a086990ea948b61b89214a4571eec3ed80f8a45321043f7c8db0fdd1f7690d83928f7b1ef43ee5227837a0d9c134482d91b620b2912c3a907561492902d2050cf5488e088868f0965488631a8756a43f0afc90ec23906ce0d3a90dc8d9108148661379217837a0aca646c37306e2323290ac2b90601484e2d883c6a4232014407c8d3101d224e8f9839890930e4c3dfc7bf10911e963d288930ad9483e4768829917220a2412c8e7104948360818028a417122c25952098386089a903c6770eae481645a88d991b62362901c375072e48060c391ff907e47f647387f8a3f723bc400c88f100147e647388e4a3ef0d9c13551f5872e47ce47288e7107d47c61b991ef86ae47b61cb80b923d7211c0be87f58f7a1fd28f4c0b902fa479e07c91e58fde236c3ec439b818602ec569439987360c7c1cc51e386ae05ea8f0c53506ea06121a4c623069214928efc42708b9) (ReplayFast.packedGroup 6 0x34a29cad0bb20424324852839d0b260bec2619394a6074c0c03692a727cd34a62618d28a8035004022816d25024d942fcc3c5078616c425945f78bf215942fb501f89820f3c42e82f3270e407aa01c4ad24255006036804527ff0f842b783c4a7fb432439490c0a7f701b495353f982da12ca85ac3eb21694fde2d383c49cdf15340c94e6d9cda39bc292413b82760bcc0055239870a48e29fad05f05f643229f3c3fb07e6433a9edd3bb0b2600ec44f9265076d4f3e2148462a777164c2f953b18bb20f829bfc73f0d021cf299cd33925e94da62d683c4a6cb144c28d845ea6b70e1418a5343885200a299cc861102e077a996c28f2643176c0fb530387e60fac86652818a124a02966c7e300154b0e1fd83eb21a94ae62f083e0a54f174c1f052818a1a117a910d225279d47a61d293b091cf177c98148db880e4d6a469c5d727b51a8e1fb86a2919f0fc499c48c98e824ae245bc741116d231e1b091e8917f175c99048b986c64cb2458c1a525010d263a7834891530fb49dd489b8b9e4eb244cc5a326c9225e1d29342898f019c263488f83364a9a446c741258522163a492cc836b066c0da41bb833606ea0d9c19b036506e60cd81b883c706740f143d3873e0f4a0efc19d03bd1dce3a187728ef31d0c3bc47758e861dd2441c74124411d5e3a087568eef1d0c3bb488187ea4f9a425c72f26d1200e42588028fef212c3fb47df90961f7a434c88f111920f644788688f6b20f43da47cd907a1f323d8c8850f61217e442885e8fd722143f548679172219a40cc8b910311f6e45c87da905f233c417467f91b619fa40dc8db10351f8646d87e090cb236c432461991ce186240ec8e71039040647381009063239c418487f916223223d6c8c70f5921be463886e8f47234c3d1467f917e19fa30cc8a90c3115b644d856c90fb22642b6483b912e15b2283c8830a0d20e64408506903b21f4283481b90fe141a197c83b065d1f8641c832e846f207411b47ad903608da080c7e10201002e3d6800a8f571eac00547a38f46002a3d8c7b100151ed63da800aa69716ac9a5537980c24dfa9b1c06726c50c6e1d3831aa6470fbc9bc41fb834a07ea97ec1a32645166e3a692fc806f166c01b52f580ce4bd2965c17125954ace1d292b290f3068c43c48c5874a2312949c3a525254aa62ea92a8852f01c414b410f82e6043a346c74d0d191e163a587848f131d2c3c4478b8e961e2a0fbc1a503ed07d60d281f483a7068c0e941d1834607420e6c1a30399073e0d181ce83e706940f943c3874a0f0a311c74f0c451dae3a4876a8ed31d243b447678e921d9a1f0c3a707c10b2e0d482ca892f0eac24b41cb8346072a0c9c17103251dbe3a4876ea7e70d943aa43c5874a0f121e0c3a5078149fe03a927ea70315249c053b38bba4eca94fc071253d4b1e1c492c6819b1d2c066526f80f249ba947c3a5251d4d3603080671fe10f362df839f269a0f329f8c48b09a94fbe0a38028a7b30fd49ec53d78f3e1ae43ce41e18b8206749eb81e0a7db01ac0d28213051a07da139c4290a4909b6136833504e54d6e02283a726b54fae0358098a7d34d1c92c84fea66b19ac2f8481380c606749c3881326694d061fa9340a7cf00ec9a053e58c3619029f1c5ad27214f86159921d0569487e1c2921e902f20f440b53bf8bae4efa972d2e50be54f7e30d91dea7bb151495553db874a1a049a1865d0e414f6601d92cf24aa4d029ebd2e50be949fe0d2831124fd4f563d38858a7a709d406e5341873a164c9a053d1a4520e429cbc39f272d4f3e96885250216125a9e6c0c52797007c09653c9820e1492990d3550e2d12ae2559320a78f067413e81de876f0e741db53c588a214929e1c19d03c14f061b4834ea77f1dec38b530b80ea0694188930aa6d316ac9b453bd8b7e0f429ddc5910e564c9a9dcc02f010d4ede0728028a69f16fc9a753b58c3a1492453c8a70f994e0633392aa8de31bc404344d189a24e0222cc4590a494ece1d3807709a60f829d8c04f07894abe29992aea75f12ac0b753ad843e1832232c3a50b4e01141e2446188c2145423248af8b3a128435347cf91a61f3a41bc8c7115d1fa64738837065d1f263f488b10f914db62e9936ca75703fc9d4c49d00760472144c289069d4e9e1b382f0a74b14fc2b153a38d021c5a46ac8d526fd02262d18088a7431f3441e8861079d4e7e0c08196a73b0da41745263834a498a25cc707063112d625a850b09714e6e38384da878f0e941e3539987a2235606e87d310b5213e28d851509a9022e42788d500ce022a9cbc4c107a5183e209860ea72b00ec24e80ff076e050442687e591a61f929c9c04702594e461d2804b07894e3e13a8656a71b1754305538b84aa0ad29c4c84f093a235443b84fea70f03fc0a05357891e149294fc28d253d131e1cf82fb098e4d8c9ab885ea70b0164043538380ae021a9b6c5a726d94e062658524a6b3150c29244dd8fd222c426e4857a5ea4d6442b537f8b8a0f429bec047018d4dee37b858aa6f3016c9b053778a921e329bac7590f312256183830d069d214e46a88950ad907e60d281f88d4700cc24d93470d461ece3d98852a6e710142d393718ba61832307c5a70c1d4dbe37880828117216497a40898c361912000c0890002022a9b6c4050c114dae1ce8033076d4d269a48640a6d3)) (q (ReplayFast.packedGroup 6 0xfc3ea428b814201ac2f0821324c607dc1c2886d1a520a2c2c9806b042605b499683e3217e024c71c85bb0cde17c444f92651cce1f569f38196860f38ec02e87d5014201ac109816d265a34a41f190bf02d641ac832906320ce177c2039263051616ec18381f69c7705ac3ea80a100d6084c9968d291c76435486d840724c6433c186886d217e024c21a819727ce3e9a71dc16b0faa02840358213265a38ec23045678d821afc94b4307860e159a71dc0a100d61784109926303ee0e14436828b1a52101c99683e3217e05b47d183071c7216ec2b34e39a0524a849c44567870a164c109866f0be2227c93288810ace38e471d938a9f4702840358213265a43842dd8fa28fab02840358213265a34a41f190bf0faa01740b5846120ca419c2de828b0cde164c2f8889f24ca22040b690168fab05ac050806b04264cb423080a10426498c36b806b0bc207dc1c28317058a09d417a83a7034a34a4049816d0052026c06e87d505e63fdc832902527fe4e1a7fbc6d70b7a3e8e0b68d29012602840358213265a06941f190bf074e1784931828b03ee164c13a8385062e0b14014809b01ba1f443e79265113a22042f8866f2051159e733856691571464291845e895b12b494b48a18af21902145c0a100d61784694840707c642fc8598213265a07dc145856701e63e8c01f816b27ce22822b3c06b04264cb486882750cde159c145816b08fe153c450c19710db152c0c945678b7621b443788ab1142195c2b385f09feb1c8c9fe93a3218d3fc692a85f09fd31b042574da58b9e19662d1860a81433fcc85286590142504c69483e31fd24bd442c885d24ca4a1c6948413081a0f8c0b5816d21763fd439190bf1fee369427b849d20413696277847d1fe236927fac723217e3fd42198ff709ee118424e92df0b46409a7fbc4c12802405c2e890610c153fd627484ef16663fc6940936509613fa68618d288cb3028469490bf07c605ac0b690a50cb24bd442d885d106e0bcc9fe90c10b9a017c391872b20be408486390cb098203fca068141218a0bd413e8fe88cb305b486093fd00be1c8c39585c1217a408486390cb080e1774340940d2176433438b90c5110217ac3b8827d0cb13fae3b88659909a22ac32c4fe98e3619bc3b88658814334a41f180a1081a104c80e8ff11fee3fd49a685cd02d63fac26083d310ba4a1c0b684fb093a3fa280ecd290142104c20683e3205642a4853806102d6416c26083cf10ba4a1c0b684fb093a4072815cd2901420f8c85f9295283a05ac0b692f510ba4a1c42c92652056506c810502ba0d213045a184fb093612748158735205941a680b803b093a4d1c27f906d20d211c4a0c541d9a52104c85d541b90ba4a1c24e847309fd50562d285d12829506639a8b50a82b1cc430552959a520284861c40d217942ae1c4834e814302847f94f93a50e21722a8d361097e3e4a050cd290142105c02283e3217e154485590a900c216fc1e8885d25ae4a1c44e884b215a16b40b5905b09824a5494b4ab58a521d9a469d281274915462a890c09097163c33885f08aa30284694816d02d6017c7d283e3217e154485e902120be4bd4260885d25ae0bcc943889d270e13ec27e82fb0932127c23e90c9218e432c2f8884b0b1e430a2a8d413014234a420b816d02d6017c1f190bf156a42f4810855120be4bd4260885d124e0bcc9438461270e13ec17a81d7093e2b8c46990c6956b2aec55a84612502192ca0a8ab7032a14fc2b18a9115621e4c29c837506ae2afca0bc39723e61ddaa0ac47115713e4e42e928709f9028685280a11fe5399e4408f928143430485f8d2907c6101c85d816b00be06740b680a08aa3417c864831905f6130c58440a1a0be399c1ce902101fe00ec440849d109a21443d187e3250e028404e93ab09fe13ec1ae817d0aa212f440e87eca7134e24440481385f6130c4094f93886a3e4aa09c0971a51504634393bea81f149c258540d8d021cbc9df540ba5ae4bd2a03c58f0ce217ca866d0c10b8242ec81090cd11024f642ee884d0e461cac40790c727861a0417a871ca80b048c08753ff8986436a961c54b070e064a7c5cf8b01b93e962e085cd21a934a67f990b11f4a4b0c9ff90bd217e087c694806109820f3c593885d250e18446c88723280934a69ff816b1f4a4b0c0b68d29007e42d485e901720b64bd442c9265280e41862d385a520c241a4a04c03b268d501e44d8460a7ff4ffc0358d29007e026410990b0a80b11f427e5401897e41aa9ffd2c31f4a34a40b5816d217e417c85e90212182429497a84c110b2499444090bb27c6364433890c2a7d721741799386a58701b41f0856f0b724a9c18d8d29007e05b49618098a7cf14fc9edc4632607029c06352c383fa0f14866d0bb204243049fe93d8a04712749ed4fa5a17e4c0c7d29022a16b085c9f55023a17e4b0c2d38461113642d27d2cd29007e01b49ff4f99858a043a7c5c7d30f5534a6a0090bf1a523e2c21a8ff49a5334a485f9401260605ac9fd8f991f4a130459384751b213e9686684351f4934a685f816b280234a40b6928126ca12c49f39022a72b084c035932ca0474c0c7cc902309822c9a811c16d219a408c24e8b249f333e6421a90609a5342fca00930302d601b418d92b902da0c6482f805d272a34a29f3c0f31f4134a686d90ab05f6) (q (ReplayFast.packedGroup 6 0x552e1d3845caa93055c3838316aa8f05cc0ba83a5008a00a2aa2c0c31591550e355868ca8b714eca2d554182ae05baa7cc04d29f154fe49584e112454e660309398aa7b016c1e9553b8c364bb2a9cc3a5074e106a351c59d0d4554de02b8080aa6b0f8c000553382ea05c407755318baa07daa97c3a708cd54b61ba83949c2754b421b84331c2554b670c84391d9522162958369110954ae25f87af26c154a62f080792841549e061817caa4b04a40b7552389da13bc59655218b5a16ac257551f8a8e1c1c0b184d8aa3b0e54a8dc835108554663a795178c3e1492095c12b0d8212d2a8ac5330e86206aa89c48b096153e617394f8aa2308fc153550f8d661b142c5550d8a6214cc6ba550b8af615bc368544986fa5122a84d5012a0f49842a955058fbe2242128c51b0a2a1362126c25106460932a81d1f923fa0e0ca6681870c96033c233550186c202e40be54ff871e1e7aa7ed10907ee3d1aa7dc355296d42b679b90d9040642b2a7cc5b303a553de33382a4a9eb0e34154c6ff0a8a1e22152c2a9067a0a92a79c54302961362a78c6ff270153be0f28318a99f1c4ca6754ed916a19e2a75c5410f2653a61c6878aa9cf1b5c95554e58dc23462a71c39329c347cc3ba54df904a09faa6ec5df03e9536e249810ea9b3142c26c41898a760e0c3768188a9af01c40f954d58c6e030c12754d3a4c61182a68c6552999533e0ab8316a99b0e0c29d8776a99717ac89e54c9905e0b52a63c42901595316238924ea98716bc0e754678222519aa12d2670b56509432253558af64d523bcc74b2165062609c877923f60622a60c6bb05d552fe03a81f2a97b1c043c4482b900220aaa5dc6550ee552e69d98460a89314cca2454b7845e093a0f3c1e7005152d63ca94b38d761daaa58c64b0eed52be2a0878ca95b1b8c18054ab83de4c6aa54c7b110f951de29b9476a94f1a3c9f954a586ee1dd2a51c35f0d421d52a2ed24f0cee1404a2e88b4a8f714a41b585410f220e2493387890f1618f4a3d523d8a720e0c36f923d289d52867fa8318a93f06f4174549d8caa1ddaa4dc2bf05d9526635c948aa92f486c3aa54958fba1d52a49c6d7025e0c62a48c53b2895523e1c9948da4361d5aa45c36b0f2a5226294876a907b20f421d5309a6121dd2a43c129096523761af88dd0ea9521641a87fca90716c41e254818bb607d2a3fc85310b151f63c89266a8f7175c3b65479891e043a874c1ff21d151de36f8774a8eb17ac33d547386ca18943ab54718eb209aaa37c1bd05d551b63dd8678a8d7122c26b546987ba162aa33c68f05d951960eb82fea8c71954927546187be055426d54358ae650d2a2fc4751191493e9278776a8bb219421f545b87061dd48fd8186a8b3175c38b4dbf8dc21bb46df48dd91ba0b5aa2bc34304d5515624584aea8a71a5c3aa54518a0210faa27c69727e551363768774a8970df4a24c6e10ee95116a22843ca88f046c0bf523da47a1dd2a22c8670fe520f641e88e0a88716cc0e65441875a10eaa1fc269287b08f4320543b896612bca1cc04f26d150de2d586cd286b16043205433825e1b5c18b507183ca0a8279fc5a903993cae3ed87fe9e4f41c4795806700ca3c9a795d0711e7e018c795507180ae016402d9070a5c701641f785cd010e4b8c1e95431893a13fc943803b10a242a292dc49d0076496c1db542f8b52010c0e753fb881a4feaa15c5a52855469e2d285a7234d50b60838028a7831b4436582bf27813fde0388ff6a857173ca14c7350c15509e2a087889feb01c47fa54258b021b428f4c5a723d150062da9400a8471a1416554218b6a0144833541f83ee487c0fc541d809a16cc17381d0a837012c1e154198b6a014494b541390820e52a05c5810ae21b42157c28d055d500e05d8000a80301441e34809901206e29ffc27d203d4ff62559296a7cf100c9c853d58b4e103c9c853ab809e500a990c43f1073219c41c5069842241a2437c5a72641116622984588f8f21bc3e353a38b4a1cd430443e987d20f429cbc40f0c194e2e09482eca6b30afc18b4809901204729a6d40b0f854c8620283c4a52b17840fb50e180aa4de49718082a1b716cc0e850d5857e0e1418b50d18a121362867c36724654336094920aa18b052c08750c38b52073a859c48b26b11ede42a87b7037142a624e83b6a14f13041f583d2a0d7173c30450698baa16a4833c1f903ee074490f81cea0cb16d40e850638b6a073a830c25b039d417614584c10f5f1ebc42e505b81fe027401a839f27aa0a2a816c03b073a03fc96693aaa057150c26a502980da103404c48098fc62022813c04508260262812c0a304b6032280fc5c10406077a80ec05904064ee280bcb431696138459c4ff7853e176c93e4ff5853e4c827f5c387062d3e9e24a8689021d34a67c992d8851701949cb40a19fe60284145821700d617540fc82f51a5210341f1816d02d6430c030846126be407c82e4fa38982417a145d0b105160f2c050806b04264cb42304e67857e0ba271dc5df03ed38e6163859a85170a2c85847d58482162a183c5130a36118a145c28b014201ac109816d265a02840358d29217e42f420385e103ee09d4860872b218a42ec8108ff50b7619bc7f5888085170c1c050806b04264cb40b58461217e03cc050806b04264cb42f0926303ee0e14436828b1f4e) (ReplayFast.packedGroup 6 0x55d62a49574aa8f01b4aa34da58bae369282dc21520b5469e2d191a6ab3b0fdc9b348998baa2262979c72925e555762a5959c85c316bcaae410585c20412256c5b10959557e1d3955ea0c70144831542f843a50ba232c41308c94ae603c92b8a5fb014497e55af870647f48fc853b2b4e061436b812f09b156b62388552ab570e549149526ab53158424155a787061dd2a33c3650fde23640bd946727e556961b481290d8e0bb2ad1c1e52635513629b944cab4315041c48788ab3f0d541c8559d871603b40c9559b8bba132c1f055998d8212caacbc58b0e9a0b0c90e54f1a9e256563d09270ab270e1c15f814f2b1239bc18b829f0e021e8406652c382c64b0aac8c2bf06ce487c90b82e885ef47e43b982f70fd152862a6838f0f1a053ca508e6e9e57061c79580fa823b027401a811cab1f033c0c3558da5161dd2838c38520e1562e2a6838f0f11521e3609486ab13053c1c38312ab0f1aec3b4558586860ccc0de826aa8af0d9ca2b82eaab030d64a2955758cc21bf43c25571aaea0e3c5cb836f071a327458a80d92ae2355429c81870ffe1f6cac0557788d2158aabac0bb162955c6aba95711aae15041c68c9d071e2e5c58a80d906de0cf419895770f261dfc3c88d5b1aba5614ac080af1ab22c542b084750c6602f48979181189a0acc394827104364702ac2c7d70fb247f446c8183025e1364245944f1aa5560664e8b97162a0364ac25577ab0255d4ab88d570a820e341c78b9706de0cc493395771ab9561658a8d592b0711d407c5577993a2c5406c856308d235643199576ab0355c46ab8541071a32741c78b97162a03641b7850b0a4e14a46a98d5d01760d940be87ed0fee47f44718187030614e40978d5509b21bfca298d5aaaff02ecabec3652af705f43fb88e30ead55e637f8738aaeb55d4312838d193a0e3c5cb8b1501b20dbcabbc0bb01f21f5c3ec91fd10ca51440c35575962a11d46ac557380e24c32ab5d56b08c555c61c792a0aadf196c2c547c18f82061aab6c0bb02f955ae989807308b94dee37e937a9cdf0e3c737556180d6084c04c555d8092099c0e9554f8b5654ea467c0330b2616fc04388cf0f8a1f0c93292d7076e1394a9e53cd808e4f32082c1052845407e02c901e9fe3164c9b3872b1fe1551e2059560895b013c25653358b1e4cd2a10c5df03f14f4e2068464a6df00f42d083b6a69301ac2ef9420a6731abc17652f98b564d222dec5bd0e4a17d297bc2d303714b9632686eea4bf4b940ef50e18d721daa811c06f02c93b861fa90229d8f438477083f31d8d43861f283eb1d953cfe0b584d89dcb01a422f4e1d80ce3872767c03d0b424b5275bc2110f9d398600e92f69c3b173499c4da58c364be2517c40326d11f9692f8756839b073474547cf809228ba0e6ceb30f9e36940e687e51cc107366d281fd2986013470e85a304ba0734741c5790c8907362d1825d039a182c35d86469b4b07f46d28e831d6d36962ea932d051e007403a8da503e93a0e28c864b03fa416c70785231d063a9e20484629d07383c29185190c96119a738c04d298538b602894c29c3b1f940fe8337068a3984176825d1e7d1f3e3e78eb29c1f01c475347cf8fca1f3c6f5ce711bd51f3e3f28de303fa530c12e804d009200340158051265a0abc6f587e51bc607f47168eb700aa383c70e8ecf07ee0274078808321c21f0c77287cf27a6376a707c055080239047078ea3110203c49b74de39bc637aa730ce831bd5377e7308ddf1bed4d06389831c915f1ecc4574e839cfa07fc7324e719d5e08147324e619cc23a0c0ff8e709cc3080c1028e609bc73abc1018e7c9bbf378c1008ddea0b71754aac4ea782ea05c4aae4a2f8b5e099c0e747e582d605b451787e48c1f17443074a2fa68207f4517489b9136119a517ca2f216a416c73e4a2f9c8239440b985190a22147c0ba8413081a12c475184d71d4e12742608a33145e023c014505b9ca2018c0ce8e410a32147c04c806900da38b426b8ea709821734aa3954f27c63aac70783eb20b5551e72085110a3e12c4751849d07ca362a9a0c1fd008a4d047288e411d4639f4031849d01264dc4aac86111d4e174439183e52a563afa9a0c5a30baa024c30647e5aa8e010c3f28eaf252b39941008e7c8fcb07f47578e511c82003474593951d6e16ec0228ea300564d041fa884d25ae1f941458ea7252a498cab6828d05ea12ec716805d270d551e75795471d15553620b8098aa8f07f40b981752ad639941008e7d034a01acaa3954d005155b69ca85230a324a5495c828d0816118aab5c04329854dc62d19370aaa305cc0ba9550aad305cc0ba85830b0a00a2a61c25d298520262cf82d31011559e22582aaaacb16a410d860caac7012c97f43e980b6213496b83e8aac300fc04c555f82e605d40d280790051557614680ee810b07fc042555b87c6020a719c53b030d38662c782030be538161b287569bb701e494a4dd99bb6376407880f31be537666ec80f51c31376e6ed8e0501ee38ca966c171032d4a360b8928c823b4b3408e4da58c360cfc1a285a31b4a4bb437d8316aab3168c30655578dfe1352aaac4c125c5554eaaa83f52aa5555676383ed1d9d554e1f28ee4aaa315d42bb8028aa9f16b40228411078955361d385190a22147c0b6816b0962390426b8e511d463a9c24e84c11465)))) (q (q (ReplayFast.packedGroup 6 0x5eaa6fc373253208bca6f883eab8f1b2c17655b9832e553e0a7955c94d747fc1cb49af90820e623bec2ef20c612d22b8c3592bd257e453585710f421df406689af0a920e5c3c5884106760cc4a334b79825e05ba4d7c37306ea2de23bec77d135d54e60a88196935f0d643c0d62f2bf91df63c087830f421d2c15f877d135e36e61589118935f0afc966835906ce0d3c88c82b32b22578c47187bf25320e5c4d7837516f2562408f812503d64bea3beccc3253221043f7877d2a711e063d0958b032d1df61b394668ae329acaf495f90ae258fc6dc877f0efa1cbc3998780a557038c01448b1a61622c40388e6e8f0336e438083592c5e0e5c42088d90dfe1bf4af183592c5e0e5c42087ef107e47f43c092ab2a73540463952aba5560acc04b81bd044e0bbc45880712c854aaeadc81f52cb136e6b0c819697870e249bb478199862f0c6a08db901b258a22b8ca6b2bd257e42b8877b0f02180435f873a8f0357e4af48a6b0ae21e043bd864b06b24aac158965f2c5e0e5c42287bb2a72553c2f186070cea520431a8c2d189659545eb4ff79fee22c403a8192aa730d64b17839710822364a9c95c703aa5964b30c6070e75597e32582bf062e0c540ea85db00ea07dc30395390e760d64ae388e30f7e4a644418c2caa7331cc6618373045e4a64adf8280a5571e043bd864b06b21d2c1b392ab2a7258bc1cb8841108a1fbc3dd954f0bc6181c33a82b30c4a581eb03960b8686519ab03d60704dd553e1ac962f072e210446c94a7a94e1ceaa9cc367057e0c5c18a85db00ea07dc0de93ff0c0e0ba4357954f02d254e2aa7c5db034a553c2c5823d069e09c40239568a5570d9c1ac8cc32532210446c8b8f2b8e1cec30382b3290259625c7c2bf28cd264e116834e8ae3264c2ba85770ae2582a4c9cb8f24a2065c158838f2b164aac2eb965f228218d432d8992acbf196c5334b8f971e181cb2ec2b3223159666618d41183259560eb90e2971f1cfc357873d0f064b345c754978a921e2290cd21905dd2e3e2eb83670e9648d41ac868f0cb6162c4d79497253129aeafc95952caa57e4af49381032e49c43978b8f071a29ac076955d2cb20ad40e2965b82ce0bbaa97c343066a0baa958c0e1005129ae938877d171e4ac453580ed2a5e4dec12084270c8e188aa97c3a92a5d59661538343066a059c176565785861a32b2ac6672bf122be4579408aca701340e7548f86e20e5a4c9c9911326162a535c8831321299e5338a6b0b154ac645c8c72a5570b0c35792b0971f199c95592710f4218941ac965127021c045c7948eaca30e34b22d619047203b4aae960fa4f649fc15552ab8cce08e41b383592556072413880af2c1e1e8435f82eb05de0afc0889645171e0e5c42087ef02ed4f7637f93dcac1f15c42b785770aea15cc1c6874b29d21e1c28c8545243e1c74b05c6bf2c154aae333836724e21e84b07851f068a144428c852306924aac397965105d6068c9bd560f8e960e341b392352ca2583c11c964caca30d6453595e32c9f486c1cc564d884e188ab25c2c1005151b6a368844ac9315340a68192ac871534b21564786ce487491a82c30b155916023838d0a9a4c04b21c167032559061b1863b0eae23843fa9526ac7f03340cb470b8e221c2a3dec7bd108d58f628d845cac7708fc15556398096107a3ead2350faa0d3a5c7c37506e22e3ab1bc049218558be1b9962eac6b01c40fc5633a4520e62b18c22d04e158be1b88c92a4e70e34939562d85860d3ab15c0d9030d58a609c8182ac4f15cc2b7871cac4b5734178554b8752552ab11c04b252d58862a48784ac3f075c876561d80d607cab0dc64b0f1958662a6838f0f19585e331858a8e171c2c2c555e9abf2343caf487a119ca342c9388c812c2b4a6442088d92c270d64af156118c9619e2af4d5e91a1d583e9bd9380ac1b12342575609812e107aaf4cce506b2342cb048c812bd24a62b04cce52c12342ab05c73f0e7218049bd560986b2578c47187bf072e0dc466d87012701581e05795b0ac0b57cc94c45b7877216dab01c539030d58061ba8186abff0dc4afed5f3072922e61ac888d1172238c1948848abf70e1c1a755f99ba235f41ac95f4a0c3012483055f7857e5622afac3992be72104af8c7ef2ad957be09c95ed8a720612af5c63308ea4814af155e99082579e46c95e2abcb044425a55e38c661d5aaf0c1290969577e47087f52ad9577642095db8fde5402aecd5010fee238c44655d7857e57560a78316aba7192c14048839106491ca8055d186b252341cc55cf8b1657140f88314ab9b0d0c13855cb822205eaae4c26d04e208e415955c78d1e1d52ae2c6fb0e0a162aae1c0bd049d570615b82ecab7f209441f4feb857e3faaadec68f0ea556ee410824eab73025c0de822aab6f150c23155b587aa136aa31c38128c54abe3a192ae919f0f9c4674ff188023fc29a4c20f269138662e08e18aa6f0d64a4748d580c223529c4c3f5271152761c0949ca66b16ec99a45bd8b2216f297bc59f25ed533e1c494cea9e7124ca79546f805e54da9ffc36728dd4076200901ca72f011c98153538b4e4e5a853c065214d42a602c93fe807700ec854474780964d4a30cc7470c3119fe3a2867e846f067c11b47ad833e1eb2ad9c3612a4d569e29d95a6a89b0df4a26558786d2561aad8c36502f9) (q (ReplayFast.packedGroup 6 0xd941a19585244e1894abd5759a5be182cbabc5d10f195a2e097968aaeab02ec7d748bb8fea22eab25c36705de0bb40e3964aaea71b84a2d575187aa5d3e2a1845cae1703645ce4f45ae163d12b1ec5432c795d362ef807103ed5b9eb738fccae97174438c574980d2026400780eeae8f17a433c5745892e1492ba1c49f023955be2a495752ade1e2aba0c5390706513409c9332ae7f0dfcb90573d870251dab9dc5730c155a7e1b2956d248e5a7ab9cc2dd069d57e6afc958aae6b08f4b2641eb83d60acab45c11102dd4d0e2a592ab0326118c0a693429e1305c40b5816d10da4aac160810f0a3a0d3a388c07510d907ae0cb8711042a5adc6bb8ca3140a06f41b381712b2235f43ce86552e6a0afc0f581ed05d25a4c08f86691e125a2ab9ad6b71afa1e74b948d1f2e6a5ce439e8d78ae73328c1c097371aed56460b8874b1162564415f81eb023e5a2ab9ad30b2ae621b2b61c2bf2c371c0418a4711832e57dcb5b8d77194606f4b9497351af21c4432a961b00f6089c2f194ed8c0e53b2b0dc7110ee21e74b5b8d7719461954b9a8d791a3e0de4b948f61043e1cf490c86d711d21dca45ac607044d1c46b5b8d7d0a9a5cd46bc8d77037a5ca416697390e22355c90c847b0fb222d4b61807b044e178c399961b0cf15b0e5008a05037a03ec0678e6f2d8605ac39a8226ae735adc6be8d77037a5ca416680cd0c961c446ab8365243211ec90387d9116a189433c85e3044e01ec0b680fd015e5baab9ad6b71946347c1bc8d772e525cd4b9bd4bb11d248661b29218ae6b1c8c3d096b7140228146be958b019a5cdcb9a81bd00f6089c2f196b71afa1c8c3d080cd0c9635dcb9482cd0e2253b66ab8365243211eca7657378bae06f41b38343047a54bc17486810b1616940b68226ae6b1c8c3d096b71afa0334ac585d70e9605c41b3834f05861c74b5b8d772e520b349658711019e355c1b2921908f61f6407d573381da0a82b98ce8b243d5a2e1b3834f2d16049497d51fb84720a8492680cf0c9647ec719572f80d638eab96c06b03f15cae2e78668adcb5b947b05729ad6e35eab93c3e30be95c963a6858aae4708ac111806b26195c8632a962b23f747eca6656e1871a5b82b8fc7012b155c7629b949cae3704bc737571987164872b8bc7072e2b058c18b570da9025c32b89c4370ead5c469b284d6ae1f537493781f300ea136ab86d26f29ae1182b85cf3904023e02b78c2bf2d22487c3a696f09187230c35348b18a9a0e3c4585709819a590c32580cf05095c1e1ac8754ae0b1c4c3c65703907e0e62b7fc3572dfd5c060a783872556064ab7fc3772d195bf6b148840adf7059caae56f99f7e03c480156f7a4524b6aa5dc6e1297557a6af48772adeb0d5c0be56f38f3e5972b78c2bf243e0e143a795ce8efb1b043be56ef8d825bb609482eeadd70d9cae682e8add301ec0b756e781e23d82b72d61d21f95a561ab9694adc7022439f56c786e25ae2b07c38d2cf2583c35f96892ce65b1ab07c38d02e2583cb70c6630cba591ab6fc6bf038a0bbab6ec3d708315b6e120964cac7b58f426b56d9884e196c31156d787aa1062b6ac3572d795b4e973956cada314e490156cfa44a1db2b66c76f2d971a3c39656c986e247bab63d2b12c85570e31b95c29fef070c17742a3871a198c15185df2c3122c64588ff72c315b1605d91e6ad8706f41c7967327fe0bbc16092ab2c855b0619e8270ad7f0794ac456bd86e657f2ad5c3572b555aee09282e8ad730d5cafe56b787325ad642087ef2d670d5cab656b1ad36065ab57c6070e7d5ab61ea8460ad5704bc18956a9a666569aa19d5a728660612b53d589032d5a1609482c12d095a961ba93d0ad4705ac7378196ad4306a4b25569fabc63062b4ec3770fb95a6e0a8955cad3310e48a5557b815e55ea867c8d90fde56c43ab80af0c4a433ab28c6672ca1486646c87ef06ce519c0bd95b127e61d5c1a18111015e1a3c90c569799925a561bb95fcad271d3c11e834ead230d9c0e486bf05d558ae29d962a85ef0bdc14047bd8f7a03ea535c35914d54fbe0a693eead1f01a404c52198c4a4862b46d3d102f556fe1b982872b7e4a62b45c367069e0ba40e392faad13072435f82eead0f15243c5522ba4561ffab42c14728f14aae07492aaad0758bc1cb5681827214e4b3fc3912cfb47fc0c2563f906220940eb963eabf34ad49bd55e9865609e417f47118ae257a438895f8acf70dfc0c347118e224ede62988831aed03ae07593b6acf305cc160921cacef4ffcb3ac2e92ce31a3c088966f86ca564eb33817a8e23065c1b38a01140a1d2c0b8854d071e59bc15f95932b12053c1a78e6f062e08f407487010e221c2c0fb87a10c0a4ffc3c5889708b6113c20b566f94022814b3786672c1d59be68f838f0a9a59bc7fb865b0cc259dcac587a12ce259d2b3bca01140a1decb0f8097037a089c302858b05861a049ff561f99462fdc159961eacdf347c1c7854d019a58643d088b10e6659bcb3acca317ee0accb2a560f82e20e3c3a5921d058208e42a680cd2c321e8439796732562583c0c952b181ce4ac2b39c1c7024a0bbab38c6072cdf025c0de8226acdb3ff4a6b90e2acd703641bf9602acd355b4b33d24727e55996a7d966390421fcaadec6252b79597e1ac95fcacb3033c737563fa8ca0cac13f56298fde) (ReplayFast.packedGroup 6 0x6f41b38d77017620a4312863d0eb21d8ca8790e51afa3c2465182ad03d20e2c92685cf04453c2623a83810caa5172414d6b701760a8c6bb8475032e43a46bc8a01140a06f41b3882905d20444092811f02ce3a9c98287ed0fe60ab48fc87db194603e40678e6f1afa152c87697011a3d20a605d84752d6e06343638d631402281415181bd06ce0cec1a182bf2b0a347c1568ca3262655b419188291afa5644a749481044e024478454e98cb65bc2a40d6190ba25934a87482986f243b432a88ed0fb620a43dd80fd050219e403d81d50bc6089a989c7f30fb603e406792cb243b13946b650e9ad6e0a8c0de818d0d764ffcb3982ef06760b045008a052b2e065a85bd1e501f9428e989800d26013cce9318466915f19f44574b7996f242dc8748f4e96f33ccc101820521451c4624f872c85470a8c0c6874929d22de415f819702e2562490e871096f30a8cb5b94e917ee5694b5b8d77031a1d24b3c82391a3e28045028367032e05c490e82b7058658d4b3992b1017611d49658d6d16f235e42f595d52c865924177964b04ba096c056850d0edd2de6b5b8a01140a0634a40878f1afa0df4376944d11d223ac47687ef106a1f6c0bc80fd022201ec5bc8300ac6b06343a48171243a0b0c6bb8a050d761b146bc85eb2baa5b84b2255d59af2347c6be879f0dc2463cba5917aab4b0acc151559782ce5d92a74c19707160aca5cec54b24490a8e5ce818d0e925cc415154ab82a652aa151d6b7140228145ce818d0e9253a4b3c82392b2e35e4ad29673032e4ac415092cb054635b438d879f1afa1b7c8a355a5973a53a411c818d0e920d9c966921d05be09ac3ac9118ab2f280450287492cf208e435d9673032e4ac4acb82a6a9d358d45ce50eb86860b7c13550e58e92562c066854d0bae5b3a5cecb9d2d6e2fdc65195d52ed2595468f4b9da9d22e727dec0f11e8d2e767de833b031a5adc5ce969121c92e765fb8d1f1946075ca7f8b9d01b259b2872cd7717ee347c65181d7067656946b1833d06ce1aec3c78d7d2e76195488990e5093643aa7dec33d06ce0634b5488852e760cecb5b8bf71946347c6bb81d72de63ef435d8d790bd6443c9c690e29f7b0d9c4428d6305d6099c05d8fbd09363ec2b79d587032e0e3cb7954bb82da0882876c37929753cee7a890ed03fe42e2799cf3304023ceab9dd2972832012c134573781763f32b99c5db0cd15ca62a4878b0f12196c38556f18cc2543ab54c3670d8a18fc3b4548186ce1aecac3863f0c7a097417582c30e7e162c2e88738a227520488956778dae04bcb5456578ba25cec38c4ea7817605e20f5cea708cd06360f5818d2c6b0e2c0cb542189b601aca10561f8c9653320c6c1eb031a0e3c0cb418d83d60cecb948367031a06f4b3b418d85660632a74c387032d0636b5b94e91bb635f40f58197070e063468f94dd09b635b43769116abef1b7ca2d54ed86ca05eaa74d6b71afa328c0f5836f2e5235dcb9f8b9d070e347ca7497371af153a6a7481bd2d6e5ca40f58d7d06ce0cec1748ca31aee05b411385e30caa53b2a74c2b329d1564e1eb8460a9d35adc0f58197070e347cbb3879d2c3d507e24886f90d5e595a9eed64d0b151eae3d687aaa19f0d94ab641ebac6a07ac867874b2e6207ac86786672d6e5ca40f595f72c6a433c11c82a729d22e7468f837b27ba35b429c941ea9d3564c15150cfad6e35f4a748b9d0a760e0cb1a81eb04725ca4a0f82a70c96433ca66541f973a033ca0f8186a9d35adcb1a8a01140a07ac0b894e92e625bc4b61d30f1d8953a6b5b8d7d1a3e0df4b1a81eb04725ca4bb782a70c9653a46bc86e10ee6433e86788e8a9d358d40f582392d6e5dbcb6182a6a7bb4f742a287a129d158d60cb95f703d60a3414782ad2c6a39bc93f9618ac6b05c4b5b81eb2bee5ca43ce96351d8a487ab1ac2ad24c61e746bb828d051e55742a5807508ce07e4213856f0c6619048c1560f8cce0aaaafbd6b703d657dc926960f173a199c8fd8d7cac1f07acafb9732a6670e0c29d9333299957de0cb960f2c6a57dc0f592712d6e347c0b881eb055a35f4bb88d790dc23b148c793e10bae0b0c38c5771ad6e07acb61ca01140a565e0b8955d0cbe19940b396892b2d58d60f5823901da0aaab07d6b703d608e43d0879d2d86347cb078b9d06f65dc4b1a87faaee353c43338d6d0556563e29c958eac6b5ca4af8c3652be1583eb5b81eb0f421e745008a050e96583aa0fd0cf0ff50a8e0b882390e960a8c90f941f2c6a01d4737576f81da07aa8fdc38323f55db622d84daa19f0d94867575b857e0c4ab99c2392e655be623a843eaaf7238c3a94fffadf23d427c6d1f9289907ae0f596b71ffe57547c681ed032e0d9c15f81712d264ffc0de96b714022814abd814f04565d6c18b4f8d832e5adc0f58fff2baa06f4abd8f8cabab5db40cb87118e220afc0fb85df2ba95db665181f329ae01d47fe80d910da2e727ffd6b71ffe5da468f576b82d60882bb4d5f7032d3ffe0f58fff2ecf06f4110957b837a5ca41b3816d2af60ba27ffd6b7194607ac7ff5765a55621b27ffd6b72caa2fda7c6c22b0baa1c4493e4f1b9e363e3407b8ffeaec7142428684668e2301c438857619e363c3c0798f4caebf1b2c175575d8a42119abadc6810b4a162aac9c1bd06ce0d94abd93ff05d21a3c0889592aaf7))) (q (ReplayFast.packedGroup 6 0x65c6258bd7276e0ad4ac8d6510f394ede0cb8c4b2b220d94aff93b6acdb2104a47524586ca1fbc46c9244abdf0decaf755df8ade1b3293cc8d7245d4916ad892450ead312e6258cc71a8a35ec1bc96b8a2270de4746966d019e444a625c2b30e82057c93c8cdb1926347c1af962f072a47c441f884118961fbc46c817b2b624fcc3ab82d1015e18943f4822d04dd49e67de835f2bbe075cb3690e3019e58740f992792eb3005c00680c6abbf328cb1783952be221027dec15f19ca3204b178359072a075c420966d21c61fbc067961d1f7a56c2a32d5df245d31d62d2975897af51945f78bf706e231d446695dd17ad31d60af946517de306cbc2819718ea44641449776af0b51940af8be517de306c1af8bdd06f257f45fb5465a8ca3514b638d7aa8cb5e8c0af819728ca31d4ac882892eee4634bc18cda85130e2c14480cd2b160a543448e6f028e0b2abbbc19702be4634bbb978381da5574805816b02ce3d8482680f105a63f3412d90caaeef3394688835906e20e4441f91f92d3651346835591847253261c59780a90b1744390546598ea057c0cb94851a1e331c6a28d7b05720de41ab8391107e20c4a3286d72b16374437087391b9952160af94c919b6521468f54c9a992075c0af959121f95b96169902eab2307d40f985d50ade00340e890cb2dca08148bd54c982be3204651948586be1e02832c05120c9515e09c8539060252140c24c758d1e5e0cbbb97830d1e31d46258d450172515c31a8d4098eb057cbc194430d1e5e14a64959118e9532634794c8ab2306b486554c9af0a0d7c15c9591035a5324a80578582be343c6858c3d017218d4a2b54c9a9921fc2bc1c1972cba057c1c5823902e23b141a7942302125572bbdc5a50d995be63c08d1ead530d64a4a511383ae0ae47fe90e3222609ec3f45257a4ae0b5ab24c6bd0b15515e1b294572b61585e0108013018d36ee1d583a5095d1aa637086ed1b751a96ba5883e8ad31aa42b486a4a4f33ebc7decfbd1ff948861c59278a43b1974b0b499388ce0f54241418d86aa093a0afd79706d21d24b54818d032e05c41c596b7246a314c50280b902be5dec68f921d24423fdc4c9834305824ac49658d6d2df21e7cb24978500515be60c696b718a65e5c3c78d7d2cb75134aed88e8a4435adc6bb818d18a602e4b5497970e921aec363875b0f3e54043f988670a9a05c4aae969b2442108431b96f8a43b5adcb54819702be063462980b9140a0e2cbcb83690e9205c491a95010fe6208490e876b1fee1da44c985090c4a0b0412692b10356596c0c9521dad6e5e5c4428d632d521aec6bc969b2439057e0c696b718a602e450296a9032e0e2cbcb83690e9205c491a82b52f4a063415a96b71aee2fdc62980b92d52065c1c597972f5a5e0c3cf8d790a9a17ac8878faf0546057c362860aaf07063415a8c5301725aa41c581712f2e0da43a486bb2f06264abd6c2b522315e9615f97a50dea543c4c957ab809e0ba2bd4c369002a543cbd3c2ed009a0baabd2c2bf03e25d6c18a818b0bae0a92bd1c0cb2e6d5aee0e196baaf4314ec1c18184af3f0da4363852b0edd5e7601f95609c670e0c719579ba3f25242799cf33055558ee2be85d72c7600a2144c1710e960a24066579988ea02f407e5797831a5762bcac5a90b4a0bbabc9c3d52e23150cb8854d3a9a60a92bc8c5810af21c72bc7c5ab0c855e3611f94c6af17109c8595789a90a0bf20f3c0eb0542531c0f357878b5e190aaecd6b718a657646bd5779857e1afc35795ce8deb1d3c37a55118cbe19942c5415faef254420acc15f02b200a2bc2c0cb298d5e0e1a1978181da5574bbfd77500ea0a82bbec5d50e755dee15f96be85f30df429d95a705f20612b16c74d2c595de6023804905dd5dde5eb958518355dd6bba82a6aa234c440628017047e5444bbac2a10bb607e2bb0c38f0a9a1e3473784d308c13c6ebb08f1b01e203d47da577383aa0c4aae9c1d52ba551a62318461084e51a2b8bc3872e2d5dc6b808d1eaedf47cca2654338a760e0c8fe91f9286552f61c494bcaed30ba42d982ecaecf1b5c26f418f831e4882afdc2bf2bf51d4e3198752aeaf2004197548181763c224c9c99329015d2e8fc95a6ae770d8405c822f2e635404b31824eae2b16bc92842f78702209417b4ff7824a3fdab85c1632eb55c061bb839683bb07740ed94a8abd30de48fc88312bd21fa2091c12305d95bce0a796f18e020c5ab70c3652bbe572e1b295e2a9030d8417582ed03565204ae556a9ad5202e41b096b7194635dca8087f3104218dca5b56a9831a59a6b5b8c52a3db0d5c1bb91ecaccf18dc7ec564b857e5c52b22c5e90cf558d631b8fe2abab0de41c08d46ab4b177c38c54cf857e533a3d4c7a9010d565e3f6956cab2331d41b29668ab0b599ca80557b83aa0882a40d663049551760b382e8a8af1fdcabd53138a3a143c25850e98fe620841264829a5ea4592151c5cf2ead063615181bd031a5adc5028a0110524ffcb3982ef058604440948d7708ea02ec7538d630fe6219c87486250c7e18f422092970b160ebc6ab80970bfe0f5c20d50e9ad6e063441482a3037a0bbc0888ea70fe61f6c05d8d7708ea4ffc19d952f2ce643a41b394570ed209c4156879f260203e465196432e154c1611c82ad04d520a60cb81712d6e06345008a050546) (q (ReplayFast.packedGroup 6 0x508c082810902dd079eb8d81e6af6703b40a15413938e281453a835d06ee4914a09537f82860e2c0b880df055a1e74750937f140a29d492289ae9d433a8491a537f8f3a050c1c580df055a08e4076927b05420ab4aae865f02d64dfc982822b0c0619029bfc1c104224dfca88571b8e9a0b241a740278b0e009c16556d3803e00440634685a60a1da493381c10d0a5ee2b34c3532e0157563f790fea903025c20c50ff86ba55b20a1c143032d372e05d958285b30d941bf96d28287050c5ee90ff17ed050e0af82d91b965754a40815f028659a4b638cdaacd35754aec5597857259a20a1c15f1946339468f8d7906ba0ae4b349596827f050c003813eadf30f5420e54819a2257646be527d8e9214ac245845909ad43febdd96b885b3372caea82d92d72328a7ddc17b27e60444bd942d99b96575416c96b91af90b66b6a82d893ff1fbc62542d99b96575406f815f19ca347c1ae82d90f3a0dac6bb8655017655b4a4084750fda1fcc31291f910ce4aeca26949d0ee6358c6b685010dae054421e84db075e0f546ab482f9896491ca5142d982be33941ae89ff06d655b43f8882f0fe6219c3ed87431a3e0ae4aea87ed0fd243846b1811b017635dc32a847501f203f4067827700f6152c87f82d90c0e4a4c6ab8483075e447216cc36b05b208a4115863d05c25ccc7dd50ff86d643846b18d1f057249f410a86072526355c24183af21fd49f61b582d90c4a097431e843f044e5ccc210926f08cd0b6687092670ed2143434786b705b206ac113926f08be119c24185db24fa106c006929693ff057c68f95d51aee19544ff944d293a1dcc6b6852f0dae0544997873d0e724d1424886030da527fe6bd815f19ca0ae41ae8a0313fe1d0c47488eb0fde23643f088352b6205ec9f98233046a5c6cb7c4dcbafaa5f446e557d7872e48a462557d19afa0d5c1c397d0afab5f54b4a8ca2afab5b54be9c38702be33946bb835d2fa302ecab684750fe61f6c07c80cf2f9f053c4365799819e5e62be6c0bb01f15f2e0d181a504455f2605d8fbeaf8f113c43657c58e0e1cf2870c52b21c15e9619582b72f49495e08d9256af8700fc06357bf8ade19a2bdec2c5062d5e660ea8282acd31d0c37095e881bf037cb345659abe60e62a93c6ed2459037e0cb95dd01bd351e1b883771a8d52b60af8ce505721fb43f988310fb603e4167c0cf1cde4b2c09794ad1ad9037ebde80df059d093e8fe91f91c66533406797be849b025c0b741b1829e596206fc18101720d8413a815f19ca27fc5018d771a3e0ae4a93863708ea1fb43f988c70fb620844339799049a093c21f80550362037abb7d76f072d5f0635c8738af7b5ef40cb57bf8c960aaabded54f059d5ede06682950a0b053c73742318c4a1a3c3b741018d021c6206fc2310a0a037caae87d1025e1e9c0898100ae1320c43f482fd045a0754150570586ba02ecab6847523cd5b4eb69962a859f0b3c0cb56978d6e1d9a34dc3892e091a4e349869b0ad930f62e9858a985b18dcb9d42cf859e30b46298373187957ce1ae95f2a3d747ac1cb4c3d82be30f4aecc35d2bf956ee35c873eaaf71ae43b3521586e656aa167d6970562057c1678be502be320467280b906c208bc1b98faf2b3e20fc4208825103e55ec1258e6f0356053c0b588b104410b3eb4b82b1059e328c05c8faf23de4854b1748278f1e5c7a167c0b92d2e0ac4aec82cf0f1e209c1b983791a3e3ebc90ac14f1cde4c44419c03f008e05ba413c0b9045e0d841c78e8d1f5e5edc413883310820e5c5fb8d792af639bc965812f029e35b490a86e31a3d55ee067931104fe012401f957a859f0d8416783731aee55b411780b906c256ea167c0b906c20b3ca8052158722485468f42cf845e0e3c3f687f3104a2084b84824b206e0b3c74687e8ad2f057cb4b8ce523e23202b4bcdb90f3e0d6cbde969719455ef61ad822f2a025eec3f687ef23f221041cb8d771afa19543a1971d05ee1fa46b68d1f056e5c5abddc373070235f2a5bd4b72cc6549aaddc7f30c6e56eabdcc52b0da15756aea8c9306fa3322bdbc3610fde207c3f08177059e092abdac60704515ece347920aabbb57741cc57b1845e0dcc13f87e103aa0adcac457af858a568abd2c31503aa0a02b8dc0b702265c6abcbc113022e1ed2a50c70129410a1e2d78286af0b16a40e85781858e5cde356859aa4e7199c939428780860742141c28706520a0aaffc70702ae12e46ed84daa47748ec3fd4bd78a864d124d6c9ad17ae0d445f795ff17ed5c6e34a869f03b95646b8d8300935b2f5c4d6819702be0db4bc0959102be0db419c833706660cc412a9736aa3b5474916578197ae065c4d6833506625e02bbbc6bd0d5a4872b7cc37d05fa0bfc09786d70dda35b42a3932f268a1ce439e86832227169436949ad97ae0d444d68d45998e35146bd83792bf93ef62a59344935b2f5c0af836d032e0d44b2e82b3048a5be47de87410572444c45890e3033a07640eb89ad194658bc1c8883f10821fa43f788d902f656c43ab8113022e02c4a53c6170f55444e7de879b2eee075c871911329ba07d446b85d5294d5dde3c08ca29f7b057c7de8cdaad3f05ec86593b785a64fca60dc6bd0e7d2f5e5eb969f18352f5e0af8bd71a1e35146bd835d2bfd312e1ae811b02f52f5e0af8bd719b6347c1af95f497af) (ReplayFast.packedGroup 6 0x5442b8dc37723ea51dab84c52b0a924ad43b39267258a0cc4330878aaaf714acabd50e9818618dc87495b2a96f030c31b94b69a8714ac962876a8eaf0d943f788d92b621d5c0578d42abcf1a748fd546da93a579c47453b785724eda928d46d0731054e0a981ef063136b62d192509a1f16cc3664cfd99fa36b46874cfd8d3233f2b79c47b23420fdc7be56e781e23f72811c48308c10a261449022ad7b113c89b41098612042280acfe301e24052a8ed6e7201526b61b8951c804f009c88c4571807e4c02144c01f003203ba013c197004e07f4bd1857105665edc01381fd02be26b41b58288ad0718fc35b8768acef088c11080970c11042608496438d120b2aa2bc37b28ad511e1ae9446ac6314ac257551b86be57aa93cd51b24f158ae2d586d29a8f0524bd74bc58d824e2a2b8c15f0ae234446a38bc51afa1aa61a986a8a84704bc98d4d4782be15c46888d7d06a655b43f7884107225eec6a3954f199115c62b8815f2d2a33922b8c197259a5e8cb158239071615c43a4836b069e553c0af91192aba5e0c0a39423231915c62b889ad2a9e58ae2b8965ca16f02ec85b956cac0b08047ba55fd870258aa639cc19035a31ca67ec69719f957e615c91fa8ae307f42b855f386a60b5a916c12f245957a641f959eabb3150cad755bf8e8657a2a9dc353072d546e1af9596a95b1be424884d4a8cb0ebc8a554178926043c1a38524a5c3177497053b7845e0d6c3f049938a86264cadb52218836120a5b1c6a1231904161c281e5070614ecad196770629009e9108bf7004e2d8c06fc3752d71009e01381052ca2037a910d221032d0bfe15c8371291e546c17f522181be009c0828239055a4882872c36b0d561daa5eed1ff291d1e061b5834e8ae3009c9388105820a2fdc5ee815f21ca2f92082c105032d0a0e085852482774edc0bd410581be04141b5835102be04ec6408ce52c0a343a09dc027020a04ec06f836b0f4215c41a882832c5e57cc1cb457186620cccb79413b820a0cc4013854d0f16192c06f836b06a21dc40af813b190233946878d0b06e615c41cb8cf11082211423d88d90f7619e49f985e30bd21a3c39f8d0c8277041406f836b06a204ec3c08283850635ea09dc0df020a0dac09d54138b621b42082d6b7032e057c672835d2ada02ec6518105004e037c1c797d31a3e0de4a09828324da35dc6bc84752959504e0af8ce52fa60e3c1ae956d0fe61f6c3f680bb2826372c2958d630236505c06796432075505eac18d76a827562c0668ca31a3e0de467282b9071e05c43a58d7b0e821fa4116834f0d120b2c00f8011018e09bc134861b278316bc32051fb86ba47ea082c105032d4dfe2d893c0a49b06acb1851fba4ae312a329c021003603ba2f2c6530bca19e2082c15f020a33941ab96bd19010416b2c8104a1cb0d74b5e4ea18c7a18fc3854dcb871e1d2c0b892351d42499a167c32b056e5dcc13f410586ba55b408297d3004e328c6bb8d1f05720de41c787ed106243943c78d79059e1fcc3ed8dcb1aed43963f987bb06f228141c7874b02e248d4066864b017611d433b94ad0c4a35e43b486b72bf1351637f9344820b04140cb4cdb8e021e32538c1d52b7d04160af8cdb020a0d746a2810506ba55b41ae87ef108229c4b418ca294e34a64141d6e11aed0416013838f01be1dc40af82831a1e32046728d0b0e820d941b98571072e33c441f8841108a11ec41287ef11b21eec0828757015e189453887a10e02586432597a50fd208b4138820d198f053c18c4a71819a5c7c32597471a190a0e013835d02761e8438096190c960a0c6638d7b06e60e5c41f8825029e39bc536d79906310a0e013813b0f421c04b0c864b06ba053c7378319019e0754ab687ed0fee209447182830eae18cc661413b86ba0bd40138181019a5c7c0a78e6f019e04ec66396bd1af504ee325835d28ca0d746628a7114da35e41b992992b7e20fc42088250fde0a14ad8817b211a08cc05b811300c604ea750c63d21c936b634e8dac9a8718941364cdb9a1e5b84685475f8a92162c38586610f19050e3899344804f057c0138d1106ba35f40a18d472bf9050e013815f1a22050c6be835d2a9e2f14354c3752bf9009e0138bf706ee057caec8be4804f009c0cb4685855a07941c291fa896f0ab40f28385249912561bb941685c3125434641e79ea23efc07b9136820b56c4687402781be050c013836b0f3a0ab488c402782e2050c1c580df0472079c3a4834f056e0414156815f0f3e1a1431f954f004e03b493d82a12a761a24aae812f2596451cb8486a919b5079e0a1838b01be0ab40f3930501da49ec30d955d02d608ac2d1864083cf057c06f8143055a04143cd817107163a84aa7941304720704bd9927b054207a410881e70716544434492cb05c21aa48a342e1a55a350a0f3c38b02e21bd4b92834e820b050c1c5817101be0ab411c815f26fe1d241a79235020a48cc134863d0c7e06fcaa7802701da49ec15081e725d904160af8171071608e43a4834f2a9e009c15b9235055a03b415081e9020a18f431f82e10b161aac34586892aba04bc0b592cb02ce08ac39c86070ebe4f8c25b970919fa341c2718cf0ae131d0c1ae90ff0fda1fbc420977106fa5c22082c2ad04720e2c15081710e920d3c98281bf0422083c08280c7003e0b2c344873a820b))))) (q (q (q (ReplayFast.packedGroup 6 0x455c1fb8f609b1b180c39996832f591ece1d791568ad306b487441af9a962d8c30185a70b4618043988733035e302cabd9683180236345ea41af8e6616a486587330e6218042d485a716c6352c2b487b3035e169c39887330e4646349f491568f67153c238988a8ad31634391918d22ae432cc44803d0ad21ecc1db4d8d8c6e476a6a5c7330b46352c5b14d0982220ddc6844d4b8c66460a684c3592d1931ce1bb853729c260725b1cd090e661cc42d3860116c662246c64b638b525bbc5b14c198fde53b25b1c5a70c022d8c6398cf296c71ccc39886010b52168c2d386031832352c6848c071ab236445b18d8c9b23463424c9157230610cc86581af268e21449438dd70dae1c8c6c884f51e5714ccbd794a49baf12d40888dd70a62541c8f14dd78e464fa2639c7330b46180c63991569a131ccc2d391570b46180c3998c7387e60f941fb918308723d848b891652a8e3f3260cd5872af65a0c3b487670a5230646bb8d5909da359260ccc19180e33cc6c68c5f023606b40619021279a3e8260ccc731832304a639cd0906e23cac6eb988118e53cae86390bb093656ac6334c7398e6342a684cd091a6a13b46a04d098e0e3724c488dd71a12139c6854dd7835a61fc6394dc986620ccc9d992b90625352e30185a70b52180439887331b02307c6cd9883312a36ccb778d13312e352c38387011b82375c273853706ee3724c42819508d22f245a9807f29fa3cacc4782b50566033c95c8239070a559ac4bc35306e20e4442087ef2ada2d4ac4acd9b312a01fc5a958959ea6126c7ae58838e6218042d38d811b36620c6d984e31b821c1c6a5837102da5e541ab97d71a25624e29384aeb12342ec1f290bcb11f3d4cc46c3e51ea9622e2419170a51714d42a9928b2b4d62268ab849b231936466ce86ff1b21621e29e946ab10b149c25798778a26158a235c47308d62caa8edd87723b5620e0b684b4b10313b467f587f89da319ac3ec5332b1961ee03581f6b0f34ae43839262a7d3126c9f45877893646a260cc4ed18312f6e31b8bdab0eb0cd419886030c02110c22684491e660aac38392b8b0e7149c90553b5aa4219043a793b4b0e353b4c37d2e7030961b615f938aa91b0d6431a948d2b3d61ae35d9834b0d31eec4454787871a1e1ac33c5fb082d61961a9971ab0c70e0ca3b582186ba05ea467c05b119d5b6e1ab9820ad070dacb4152f780724bda072c0e52f190b8616482e0aa07197cb6d542d8a76540aa02c3bb280a00a27f4c37d191536ee38384d482571b046dd812b1fd250b425a4c9b86ee0dcc1b88c9ab0c34eac174585f86c205f2c2ec15727351df6094877cb0b70cc418b582186c26082c2cc1c705d15f9e0e397e6b0af139c2768a32b0ab60ec22e5703ae0638ca862c11f2189614e29985350a622f02c28c5b1252d582e3f795b1015e0d9cb05826eacf70364b3d584f8a2e1484231584d9112154ac25c54309ad5dc62899770b09301dc1f047f98ff2154ac23c5e10b154f760d493dcb08b12cc25886c9272134be5d78d951b465d0469753dd86860b0c9ee5843a4fe1352880c20503fe4402c20c2430c4543ae87583c2b07f14ccc13583d8ade0f82c1dc51b0a1a12cac1cc7ef2fe160de1ab92beb06b0da43b757afaf5e23baac6d58d0aa560ce1ab968cb06314cca52582f9abe13b46b5582786ae609abe7c3872f9d60b619d833105d560ae93792c3257160a6299982786ee4afac0fc1a3303d60961bb92aea9af01c4a6b58238a2e148422e582186ca3162a02c48f2809166e161859aabf705c4afd4dc586ce071cb398dc505d1607e0d3826ab03b0d64b8050c589264312c0dc3732b3d1f263e4813cb0330d54b8054d7a9ae38ec9ac581782ae5d6a559c46b08e62acac0ad28f07824acc2d882eeb02711ac59658118b4e0f1a984c6e10dda35c2181d3090605603e05d8b22ac4b0ddcb5450eb80a258926e2c36721d536de6db84e909de36a26dbcdc509c236dac06c3692a1e1dbabd1c5092f45602e0d181a5044d5fae0d197eab013070c0295807878a004c2c55805abde27e2c01d5b316d1600615f8389062550161609404a18b0b0486257ff894a1162bfec3572a595fee93f82a485cf4a3c173459b8d6a166abfcd06305cf12c417384aeafef003c00680eeafeb0d9c17641238d6a048ab4cd69922d15fce08891e2afe356cc62b57ef9a4a57bc6b957ed86ae47aabf5c1a504415fa63f795b29c27384c75956238b5a588abf3c12500a55f96be197e3a6fa05babf0c06d008602623fcc7f903095f7ea0c82eeafbb010cb4750ab8e960afc8554f599eb25f7410082051e795f7679a820321493d6686090f503fe3d62bedc18b02dd5f66092811f255558961b3804b009e5892beac343066a0bc2be9d0e31e8e080c8875773aee635c42778d60afa3132c22c57bb82a2135abdcc35506b2265abdbd5ef16055ece24590b30886135abd7c8690aa5548ea918b3909e62c92bd2c5350aa55d7e0d181a92ebd5e8e286845c80df01bc034816eaebf16242bb975eab0356041ac87dcaf335e646b384ed1ab55e6627984ef1aa55e0e1ba81872e0747f4b81577389d213846b357718a36119aae3c2ed0d025da4ae3574786aa0d6456a47bd8f7a0e62b92cc4b2c934b9caf740198032003409646ad8d5a5922b22c46d2c895c7e2318525091a) (ReplayFast.packedGroup 6 0x16f633584c7aace3ad20efc5930b964e146f6839d00b206740fe874f0e9a1d2c0d1858b0b5e16cc0e28eb51d7a51bc33e889f113a214c407861503be3ae413a866883c30e9c0fe874f0a421d341a685170a1e1d2c9d984d30bba4b841f187210e2e163430182f50e46078475843ffa70a07f41a0834706263a3c10d8ded1cfe3ac472980590b820ffc76084c70b7a3a9468785930e9a1d2c9dd85f50e46559c92196371d694cee02c8d0f914a1f2c99f45bda70a37b410d8eb1098e01643a78521069a145c28781a3074a16d49708ea9269e145c0d183a50a1e1d3c290834d0b6a4b8475493851bda086c75884c70b8207f43a6874911523af42de81bd04ba343c75a872326a116f628b81a3074a143c3a78521069a16d49708ea929f2390c0179554898f0fe41f88ea51d5217749b143ffa70a37b473f80591ca63a3c10d8eb103fa4cec40a880f0f9622741ff84010b7a3af4a7c93b91c850ffe747821b1d6239fc0fe8e532676203c44e85c1270a37b412e84c71d6a0ffca03546f8e9a1d242c983f90bea16f43918d0f1d79131e747821b1d6207f49c28ded04ba096c75a8e11087210042c78e7f1ca64cec407889d0dae170426385f328de58de3358eb8aacf1d3c3a49566a8df17649b1946eaacf0974bc3533f87f24cfa263ce7f1ca63aa42638ec0aa8f1bb4760551daa3a37bc1f78ec8aa3b0f941fb8df0a9bb0fb475454b587ea0fec766546f88963b329f4c7291d814f9e75480671cfd4f4e20383c4a74310cc74c538584323a3a74dc5d91d354d8e3a7874d03460e942da858a8f2f15843cb535d8b26164476b535380d6010c1078098a69b16c4c39531f82362c9292fc4710c661f928c1c6370c762d4a2e4c4bf0b921bca865c5c10be9375e2e7860c9b231cc498f487b8b82497a43ad2b9088642ca42dc655255d1f0623e80d90f8121561ba8535257d0d8e1b186350fc91f0629a87c0835f18440d785d10c1920a61b4852929691f4e42087478fde236495b93f2837700e42cf81ba810b0d1419f83128103013c01bc04502dd00b601691b907e6465a016c3cb07d63632000cb630ba21ccc4148001005a00dc7b093d322ca0fac8b88877223100de2e883fd010900b600083e310521cc4399918d16c607f4016804f00a2012c022904d21963d8497b83ef101645943e593b327d251bc846402d83fa0f8c2e880031ec20ff41f7917122ca4f9c517844d1f9a4fa48c1900b005a015404087c5100e00dc9c24003843e4462000c73300023d84001816b2119020e17a880f26c5000e399882900023d849e9916516c61cc48c68413269a1744391860d042e43f42e6905c800320a439985d110aa423402b80011f9a00b40018083280603dc0fe8085a6a645c2001c73310aa42349ae91650982015c9d040018e662154846935d22ca130402b88290e8e21d480583cf10b6217443087d305e61f340418001000600140fe80dd0282021413a82f529ba43f243ac7470e6620a49ea917110aa42349ae916509821cc48c68b630e46375c9a68d9110ea21ec96b87cd25e2429c00090fd0b8a07f47fa91889baf1d1c399882910aa42349ae91650982015c303808521fa4a7c88c4085a5e221843e680852196375c88c47478e6620a49ea917100962154846935d22ca1304398918d16c61c8c07a911920164a7c05190fd0e8e4bc48c1885910ba165c403928709f64d343038dd72622432c122803103fe4b529aec85500f620a49ae886ea7d301ec7e6951d01ee11348b85385a196559488c534d8932127c1e3804f20992156414873310aa459420293b290ab1ccc9a6885521f94d36399927f042a446242ac8290e6617449a688549d6f086c9c24085806202126ebc25b20c5215642a81fd03fe4464865935320c638b48b8825b230610dc7e6485580b62152414c733105244626c8c4c109f521560b393b9209920a639991570e6246344148f612b3a21543e680331b223adc8b88dd7211a015c043808303fa03d407b900b1f9a4a7c87e81ff21964e1612d96369baf1ccc75b91570e6246344148f612b3a213496b8d910e46375c303927f21fa01648b89157231a567442a87cd10a24a1c019988909fe11cc0414dd7a76645949f482151bad3ade39991570e6246344148f612b3a21543e680331b222d8c2e88eb70c1a07f410a938521f93ade39991570e6246344148f612b3a21449438d9131121c8c204860722ca13ec7b0959d109a4b5caa348299b221ccc398988922ae46345b185d10e464464414917110ef10549d64829843e167443b84bb27f64594260908d24fe43f4414885924ca4d1c01d8433007a41348c18e71219520a69fd882890ef559c8b284fb10ee21d493292d7268e4bc42198435007a43f48c18fcd1d6e432aab3c21f081a4dc42199182a5e317349785547898242349f4d27f1baf4bd487e4d918e66455c5b185d107c60fdc7b093ad223136368d083e52371352e0d785a70e6636425b1cd4b0e6644640d78b630b4e375c6c6846d22960fdc7ab4d8d9bae36340d78b630b4e16a439893e902da5e5425a8d03096a2cec23d94fda17e53868b6946585a641029f4c5a716c606bc6eb846d28c9375e39985a7035e375c6c853cda2920fdc7aa4dd78e66180c0d782b50566375c2d391dba2ca0f948ab4dd78472180c2d185a92a8e112cc3a82709b23)) (q (ReplayFast.packedGroup 6 0x40c19c8749068e30044bd8c170836010c0a2816905da07445f185af1d7a16fc1cf88a90e561a5444e93d90f4a18b472341458796145c28e84d7181e1304729400780763ac2002c03b1d6200141e5874d0a2e1d2c28e80070e461cac394812b1bfa3c2c10188e71d1104ae2d981ae800f16fc002889b0206001c6f782031d023a442e295671daa3b4c99a889d25ae4c8c1458ed924fe3952003c5bf000a3a3c6f6956704063ad473f80071d7a3fc433585c51d71001e08185b320c210e470840058206010c00285b3283a073c75280071c7e559c12d8e4708723822003c89b020600ec0218005283a16cc0d790db059a04ac440884d25ae21443f193a9000e4ef2095c7231da2391424e816b1cae130482e856524b5001601d8eb11d7a00140958145113616fc145885f114a14741e58517025e135c395874d06821d2c1a383130e42175c75c8e8f266a131a0a2c16b1ca504ae01d851d0e56143c257873b0255001639585bf000a051424d8ea4828b226c82e4009897e0024a9540058a2e0f2c28e850f095e4d7400284d50e5600ec44d873b07d2559c9ca814507a2217c4529335149104ae28b83cb0a3a1354760812b1d490fa61f48e9e828b00ec39d85170796147426a872b0a1e12bcab3939507a20514524cf071daa04ae25f812a828b010c44d810306720d1c9bc814502d20bb40e881cb0ade096c9f68e07087238c20a2c341068e0c5c715828d2c3900162df889b0206177c93f80050516393c9ca93ed1cb64de471540058206177cb9682f50a3a0f2c28b927f09ae1b5c39585bf08d2226c3a5885910ba217c93282f3250e22942f88a4900ca34bc9b5849b268e00140a24d2f8e5616fc335905d09363b549ca8e909493040c93f8a491c9e19ac9ca8e5a828b13046d484f525160512524ce4f2ace39624a2c25b0195022e04594088f2f302c60086a117c117163a7874b051e5cca2decdff1bf5166677d95671d2d0fa628e850f095e145c1e586d709aa3a446c58e9c8257126c6d3403b9d1e16a408195670256182c2e881af00760f4628e850f095e145c1e584d51e023b4c6c59180807716a40d785bd2ace040c96f860b0ba200ec2dc938d073e18541e88ed71d023b642cb819d264619f4a3f43d18b52040c30585b907a20fa4ace43d18e921d2c3cb8f0c835f040c3a68749283a4c4c365403b9136040c76a8eff1e0e00cc2cc932310b249949a3803b1e0a5074724412baace06bc2de85a91136040c3a7874d0a1e1d240d185fb0b1639840118015039e5e1412d812b0b8a0f4452489451c2210e40788ed5089e38c24a2c633128929263a7874b1dfe3884996844f0cd23a1c71a82750b9a027407893988b8b0f2c28b851d1272171426a8a53097e3b648c084391c49171639980bb1c510f462e2805b07a221649328a490e661cc476f93671e1929261e585170a3a13543a484811a5e292452f84e114e934be3198eb4835f16a41e5889b0206148428b81a31bae3a3cab395650c2206bc2be8467019e1d2415980ed1a5e2cbc59586331bb934be3a582b30796145c3a4851d09aa3c0c6978d9d2dc2368a697cd2f17565c0c6ac4d2f8e921d2c6ee86331a5d3c0e3a7874d06820d1cae74dddab523c0a2dec1030b7a1054bee8ddc8b7b16f46ffd5671bd116f66ff85bd1bf537fe2d483cb0206148428b84151bae5f742334ddd8a2e0f2c08185a91bae5d722dec5a90796040c28b850f0a3a37bc2cc8ddd1bfa16f430585d1095e13546ff8d8b89361c9c25f8da68b7b362c2de8dfe9b1737f46f785a90796226c3a7874d0a2e143c28e81a30dae12bc26a849b097e362c51985fb0b1537766f785a91136040c3a68749283a377498986cb0e461cc46ff84bf24b5226e1f192f111364a3ca8e4ee38e9e1d243204df59bea37c41fe8ee29beb0fbc1f58df491374e140348517003a4bc43a785210e9a068c44d93b91dce16a4a01858a91370fb444d53b9a5e2537244dd3b91d624e1403492f107c6148428b85a911354ee69c280690a2e4bc429093b91d2e500e2e78466a7734e1400e874f0e9a068c9b1858b0b520f9476853858206010c1f18098a69f4d3c1f983e51dc54d3e76483eb1d994bc61f1810325e25f849a752f1a5e24b841f18401251e3b429b5ced326a3559c748534fa5e20f8c9478deea5e30fd4978533faf2e15b2978d2e107c6040c1fb97e11bf14b860d185a907fd4b663a7874d074e611a812c4bf25b1040e081820d1d1d38be3a6874b0bbe0c443904e038e9a1d2c2ef87169a1f1cac9674c3d8e563b5a378c7c30f964b5c45292f10bee12ec391871a8b7b1ccc70143ff8e9e1d341d38c3c87e3012481241e1874e4b820efc6f126d5040e1ff938503fa37b473f81df1d4a4d8c0f08ea90ba617641148eb11d7216f49b185d91d72174c758807700a20e940d183f1113a229440787cb215238bc200901d1c86040c01480a3280638421f8d3630ba63ac4200933e83c30fc40f08eb087e3077c7529363270a37b473f805903fa178c1f882291a1e4d3c99fce19098d4cee1f88059269d343e2dc95671d6a19ac75c85d71d821ca49a7935083bf077c75481e11d624e146f681fd119d078610d8e8e83bf1d3c3a681a3074e077c75885a91879077e73f81a307fe4e146f6805903c23b042e583a703fa178c1fc822903be176475c933b2776) (q (ReplayFast.packedGroup 6 0xe941d588a9005a155e2ae85570a4915961d383a9074a0eac2b28469005a157c2ac934f1d8e1492353c6a729d9230615f8367293d1f064a290ce8b7b067c0d087e08b270dfc3e04587907a381221cc8c10b2610e449196e1147910e62de84390b0d21461d383ab2aad10e6460885111121fbc46c95b108723812428c8510aa614bc29a8531074e0eac46a97bb12065b844b448d594a65b8449548c190a215942c388c11272433c05d88d4928b02eca2249318c0e025c20d48d58fe61fbc43388890aa6140421e48c186ca497caf186330a0220f22b2c8c10ac215742b248c1874a46847668ecb1151226e04b860a90a321443a885830aea00540118641018e1bc42c3853f1135161e2c1857d0aea161c49896e114cd22b6498815f138d226e1d284691c2622b421b91a91da6226a456c3a51fa2385444d48a98ab2226e2af922490f7226c43d8a529137138451e887b88fa54fa428c47108e624e2425c4e109de29623f1ca3309d2290a3e7c3650fde23643d2d7132b611bc621a84332af91a9e9238e048b7b0e941d585270b7a59c425845bd874a0eacc4945998c4a02bcabe459389361274b374565874a3b6c76f85572449131e01f963889531a0498583110e3a1c84397927089431054308440f8ade3a0a205c09d01e223521f8d277070a54c21e8c6c730d90ede258948309650a562d583c1095212943ac93b50aaa120a0d7c61b2f7e1902081c03d076d020e2ee8896800f0144002955f2a51001600280071d5901860af8ab680771c0c26a4005800a4d8c44d941909324a3c208840f0806159401d8eb51d6237b4754805b2a56020c760403b8206226c0028061283a4a3c2b28403081e10449b1874b1c863ad47588ded1d524fa42eb85df1d7239fc335901d040600ea030c00500c25062095c28b1ca5020e2eb85df1d7239fc99d933480c3040c002906506720d1c9c540498cfa4d8446086a680771f0c04186f0800f11a40029363000e4b842504007800a11a4a0c810320ca0ce428b850f0e921d2c1a380070ac62f143cc40078206001483294190e921d2cb6186c10f3a1cfa002c103000e11a414a80051bb601e4205803a800b001401dc12b1d21001601d829525c2001c024803b000a001c44d81030e9e1d2c338858f02563a0470c8061113a09d440784371c2a41841f8856f1c6242a43348ed482570f4401dceb5000e040c3e7956726a210d47064005800a00ec9708e93007600149708ec9000e559c2198ee88077001c2348005020600ec6f880432a9a001c23485210a2e3b9201dc4c70b3216f401d81af1d3200ec0d7812b128a3882095c03b025610d400341af874e1d3c3a681a30b5e559c74d858a82570e9c3a7874d03463b4c76a85af0bb2162a01dd36b0b76001c337889b0206164c09585f1113e499421a8881035e1e94a0e803a835f226c2dd80070cde164c09585f1113e4994a04816d035d04ae391812b0e56159478045998b32131e1e88ea488174cb41f4c28d309d0f462198006809310cc7684007800e00141e88ee70092040c2d480051d923a4c83084391c2d0f4600392e11d61001e003829480c3080c02c887a800f0184003844b1d710f2e3958ebc80c3001c14a8061009237b41e5926507a2040c7528ebd1102507472143d1800e012414a80611bda0f2c932959d1d490f2e2dd866b0c2a226c081889f115a386473f938f1bb50a5602480051d923a4c21c89451c2d01860028ea902060182024c4c70091073e9a392551a1d018620597e08093159474c4007800e0a5477a4007800e3b3421c80491c35001e76680cb1c360f443a787492f0d0016002800700c2386c74a83cb0a42145c0e74061800a0184003829507a310e477a4295aace3a52024c25b1d29001e030800507961d3c29085170e961f8c00385a90b9e3b8c334845f052a4e82003c061020610cc21a80071df61f3c70f400780921f8c0308435000d01260308433098d001e00283cb0a42145c22f81031fea383473d8049000e00141e5810304060fa46f441cf8092096c988845e80c31d3c3a480611da216a41e881ce8fc70f2c002982287a3001476683d1086e38521e8c10300c23b442d483d080c30014766889b020616fc3f18e3100c2217c4528e912ace3b4c42584371c2a41842d98c3c8fc7178c00380050796040c3f18def04063a047fa98228fc7010c1f4c0692a99018603093bc839f19047694007800e1d3c3a481cf27823b4a0e7c005000e3b3444d810307d23b443388c0707d2073a250c5cf30450fa60818005000e16a476684371c2a0f468308e90800f001c21980051d59001e002874f0e92001c9e08ef4800f0f4408880050796226c081874f0e9a068c98983e90b6604ac24e8c0112fe001a1f4c3d102224c4c00283cb1136040c21a87a50942300420b856507d10f46081850f0a3a390ca0e84af07a11e960818f010f9e388a1e8c3d11c8600142b28ef50206507477b87490936305c3198c128acb1d3c3a493c087d316a40818e2120c23a621e8c4350866384408187cf1d69073e00283cb082d06be0818433086a00ee72387cf1c11001ec33858a800b226c0818005000e16fc01d941d02561c8c75292cf27b2227496b828b1c6e06bc725927f25ea38f20d7c5bf204900ee752803b028b126c75e403b800e4d7428e850f095e001401d83cb1136) (ReplayFast.packedGroup 6 0x5161008e7e80b73b147588e8f00b6087c3088735028a05b45ee41459d623a3c762805b043e184439a850f0a3a05142d3804527f20f1a0a2c3471d623b14747805b043e184439983410e6a0fa418a800506720bac28b850f0e96147425781451a0a33643cb937109aa551c67d47978a3a143c2578005068e0ce417587490f2e3ad20a2c1451d491e5e67f86331a050fa6002834706720bac10f834b0682143c3a4851d0baa5e74b96905b0c1a09c418b85a702d212bc5ee83e91da638843cb849b1e011e5e0618c3a87d30fa431d8633187d0fa662086371a25016e6f6805b074b0014734405b9d623a3c762805b042a07f41d283e90f2e174c0188ebd1cfe016442b87c5010d215e00a859f0e9e1d343a49265100e4d1c96a8ea5048a169c5ce858b1d6a288431a8a248f2f00c47548e7f27ce215a1f4ceb11d8a1d243a587350f310e9676287490e9637747588e8f1d8a1d243a587990ba64e8c02d874f0e9a145c287851d0e66180c1ff8e6100264a9c26c8da9078e059c259405b8c220e9439a8dd708d236541fe8005068e0ce417586110e46143c28e805b26e64dc4257879703fe39fc2e283e88f2f1d246038c0b0f2e18cc780405b9bde3b04754805b2a5537be24c8ebd093e126c7218ea5009e60426cac005068e0ce417586110e46148428b850f0e92147473b8e7907fa37bc26a8e6d00b612fca958cef0d4236526f7c00526e64dc473584331ce937765328df49baf1d243a58dbb94ca3ab26d4cea507ee37b26a5c7352ef52f760028e691d7a0b4c7214b9d8b46190a540c213272a0fa2532c5610f39154602d83ef0aa1297e96e839294a7001410182051cc5292e3268852946f00142ca85911ced0fa61f48dda8bf3143c28e85f892571c8c32447e38ade1c5a2c1c3752fd915d694c91ff2bf9159623e92be88730054137826b01464a121d5c239070a3a2c1a743a786860cd417443a58c2217446a5860c804711a42304015802a065c529802308720e944958a5e8047008c21c8531074a28dc54043a5874a05c43a4852b17390e9601181950b060e944958bdd074e0ddc2ba88910f7e23321d3c58314ca138452543a5874e0eac2a697bb032a160c1d287e2804715943a48015032e05c40118b9c9b4f1e7c4424da38a821e126cec3572e01362e1c4878a86070ae41814d2f8a665272687c47d187b0e0442d4c138a660ea2607cf4503fe08148834c0194b242c25eec5330a622992547c249225d29d605d8fb494330d2c50c4a59a1c608048874a53802a160a51ec11b1f2928ce234864b304928a63f7985e8e4b46348bd8725231d2866002826a90970da4a5947e390961f8a4fec361296d27d62f58fe092d328a4477485186a62f74af743a590a210e41d28a53150225a42708a3c874b28644b48851074a28cc4fa85310aea270e44887bf07310e9650c8a5910a213844fe9633074a312c8f189c3093e127435d91aa943310e44288a1894b310e4428878f1433297c50c8a4f8a6228de1cc8a2d908e28a643495ac942711c4506c35710a911ae238846a940b5fa444449ef86d6499a4f2c38f0551274e8fe95ee92df5dac1894961800a419a4adc3872bad24ae1d383ab0ff1160e50283570b065bf41cc491ba43654b246ad5e30c66237c4338440915b1aec1b482ec91530afc1c496f091371e7c013487b85721b8ca2b458394b204442c18a37023622b23eec35f0fba528a3fcc5472f75160e1d283ab0a5612c22bec1bd05dd15d643d85528aaf06f404c43a988e6154a0e8c12f23c1062636095e0804700545028a0d08722864238852b13ea14241d383ab09de138450989fd2f76135c46a895b025e1fe44e9401d843a074200ac53f074e00741d48023002a120422f81890aae49c40ca80ee8aaf0054240853f0312158c29483a70752117c06788a90b0615f433480ed087225bc54797031431062600a8481074e0e9420c85570afa15d40c487951135062600a8481115214fc1d383a908be15f42c1891b0cd20a7c076864b019e0e9420c85570aea226c399816b12560c6421c896f151e297c0c489e4927314a42a087910ac5246e2ab857d0aea0e9c1d287930c1252043054557874e0e9400a85558902105a00ac55513de15544b080150aae1d2449c40158ac20054011891b018e02ec7134961874e0ea429f845f019e22a42aa801d00460d5c0ca896101de199c516853b240524e621c8a28924714f426b4565887228622aac56507d6155449c8a4f074a0f8c4918c01223924e653a83e32b5115962aa83a7074a45222aac55514ea15941fa83e512460f8c2be83a7074a0eac0b5816d224a4e8c25a984b127115561f983f507ca29d449183e3074e0e9460095531dce15548d74c018afa15d49d64a75874e0e948ed4a59887229d2527c3a7074a293c8c983fb2321293e1f683eb2331292629e85628aab15542414a438e5e0332491c3a5074e248c1f793cc938f0fbc20083f7232525fe2a2852492f70f941f68f6692d31ae41d283ab2c61248e1d3988d124524e6c2b8a4f09c628da495c3a7075640aa428c54910a1248e1d28f5292070fd47b7455787520eac2ab47f98a6a0dec3fc48d5874e0eac6dd48a98a7e552a2aac3a9075615542ad85248acb15941d383a511aa22a4763856107ca3bb246ac565074e0e949a7856107ca3bc2454c3a70752)))) (q (q (ReplayFast.packedGroup 6 0x13c5174d9f8fde2364a7692230ea9366e24089389b2b1e446c9c3690ed5350e2a085290f120a543c54d2d8cc2196c0e7425984b209941a74d298ba21a240e74d03804e24b2047c093011e00a267dc76b0a1214443c4923507d133de9b2933099eb0dac872968324ce18f40e742958bae499c30d829499e71c04ad0475d86ce1d746a541038b4212740814cef8c3617640e74cd9a5a24a8c3694c7391ae23848fe87f5030e0476a76811d2b6130ee1a387490672001417486d2987314f49f84c098a92109c32d8462980f1c7485587169807012cb11929717db16c43b74015802a601a5f0c01528092e7600a980c950300549ee4a65802a5a8251bc0152fb124ae00a8d4291cf0054b8f48dd802a5c22356c0150d59233e00a8ea082b300540ac48a3802a4fba3afc0150ebd227e00a97788fbb0054a8847d5802a48723e4c0152eed1e5e00a94e88edb00549a1470b802a51a22fac0152add164600a97648b170054b9440eb802a03aa290c0152555145e00a92b089f70054b2344f5802a1f5222ec0150e150fa600a937a879b0054ae243cb802a49d21d2c0152a1d0d0600a947a8607005497d42af802a4b1214ac0150ed9073e00a858a8053005401441b580ae03fc3e483cc828b151437f8784825701149e94075841a54a200ec0430039016e02283c2803f016c3a78145034a04ac00f93e90796020c1f4401f836a07f4095814500b6178c762801f00ea1cecc3c81cf03fa148428b84672e9a0a347474075802a07f40d280050e9e0d2c290874d069a0ce428b85b125b24bb4233845d052a4e4413882af1d1d007e09580050e9a0ce43a48347003e16c49d582e90d99007e00a812b09ea00141a3833905d633d45ee804f028a069400f830300ea4832181c4f5068e1d2c6d085170682147418184d9062e364caa38d2c860713d428b8005068e0ce41758cf517ba04443a48d9f0e9636840da81fd028a1d3428e88e71c06376caae83a51759007e00a812b09ea00141a3833905d633d45ee804f02221d246cf874b1b4205140d285170682147400f81672eca2eb41818e03074b56bc3f694ec86070d0427a85170e9636841a3851d09b20c5c6c997411a5907ce71d831703e506d60958145034a06d496c85b109ea016c1e58005068e0ce417585e306061cec67a8bdd0a3a4ae428b816709b10c0e02d812b028a06940da92d90b620f2c002834706720bac2d692b909ea145c3a4874b0a3a4ecc1818be119ee33d467c870724de55749828b81187256bc46b888c86074ecc0d292d90b620e9418188a50f96394c1e68bdd02da37b21e6c03127050c0e0d292d90b1a17d42dd8eb9039f171474741b5802a04ac27a8145034a016c2f180050e9e14843a685170a1e14741f481b51cda16fc0e78303059a0f342ef858b112e16345ee9327113a4b5c145953d1c9a05a46f043cd8a3a148400285170a1e39b40e7874d0e9213546c9873b0b621b4c24c8d2909f50c0e0a281b50a3a148400285170a1e39b40e7805b07d204ac27a85e306720d1c18186d709aa364c67798610e750c0e00a8145036a147429080050a2e143c73681cf00b60fa427a81a50e9e1d3473c85df0b1616341e641cf800a12ec25f84c11cf238bc72641b5802a016c2ca814507d213d43a6874f034a04ac0da85b10b16177c7608ea9097e0f320dac01500b616540a283e9025613d40d281d50bc600143a7874d0672145c3a583470a3a0bac0da85ad0b1616e42ef85f509aa1cec44e8d931812368467a92d70a6e07b4754828b1a5a12fc1be8302836b3ad402d8595028a0fa427a81b51d522f742df9327113a4b5c14581671ca506d6002834706720bac02d8595028a0fa427a81cf036a30e44038a19113e171499393351dd5073e27a874919ee18d4679412b89ea051402d8ec5039e0e9475283e90b2a1d243a58ea90b7e04ac1028e8f1bda4e5475c85910be219bc6dd45918b7e227c44e926525ae22041458e4302d2394a095c5bf0b2a233c99393d91bda2274721816925ae04aa1f4c74d0a2e1d2c28e872311ce4fa20e7c3a5028a069496c84f500b63b1474783e91d4a37b4102803d0b221d246cd85c51d7216ec0e793bb1d7a227c2d588071d6a18ec76745918b8a3ae42dd866b039e3ad42d58ebc89eb3b1402d814529ba13d474783e98e921d2c5328a80828b016c1f4814509eb10046f641459d8a1d243a5879d00b6178c00283e9044e1d2c0a28c0d0e92302c7628339068e1e645f884f517c20bac347962489eb016c2f1800507d2089c3a58145181a0ddc3a48c0b06b21c8c2a78797022224ac5f682b911ba39fc3ee83930b22170441f85f523f2228ca26928709e924ae02d85e3000a0fa4113874b028a30343a48c0b06820d1c18a87070dae31cc601479780b6178c00283e9044e1d2c0a28c0d0e92302c76283390682143c1a3851d05d22f845ee868f10260c545f6837d0f2d215e3a5879c8f2f5aa45f84145800a051473443e980b63b141f4816b0f2d204e3978649263a12c23cbce7f068e0e940a280050e9a0ce43a485c11ca605b41748e430f2e16c4366872f10263b023cbce43000a0d1c19c82e90a1e1d2428e8ea5096224ac9ec43e9800a39a402d8ec507d2051451b83cb1d7a39fc865889f100e4bdc0b68e4287d31d243a58a6507d112be156809887d352d4022816d0bf1) (q (ReplayFast.packedGroup 6 0x4dc4f0494f86ea0dcc0ca8950826f04dc4b28a6106ea574431a8195129d259609b89952bba24d209bc96b150e04dc1ba8964826f0d5cac0949514721a3c4e48129026d2a1e530896b06ae0dd41cc884111b2513c544875492d729e45308375032a25aa530c6332a6d29661b9948c94ab0d9c73b464386ea14e4b3e97fc826f06a40d193a6814304dc3c9854113c20654543878b002a006ca5e89550e96069400981a3004239dc19b8367018a49c407782b11d1229842b192810c8602848148a591c3247bc48246438b0a15dc3218a551e36460c8884a87802a0cc473b4a61888a0054012858903461574b77974494ab06940d18e6893c327840ca896c93c30d5cb528971ad662502374c68f108236ec1774137826e0d5c0d281a90dd22784530894914aa065472289710a7255b43f691fd2cd60614a1189b494ab00544f3837111fb2a0ca4688fd1ced278609b86e9002a068c4c6d6250d1e342417746e9802a0d5c0d281a914b62a3429b8377032a25b4374898d13c20cc41b38313132e04bc0c287fb0fde54044a049e1802a0d5c0d481a305d204440bd974b0fd926365468a5b2e82278a47ec36713311ba629b81a50352068c36b86ed13c60c6418a812f0662061417487fb022258a2372c9e713325b244a44137931a27846fa8a550a6e2a1c47e837706ae06640ca896b2a5a59fca9b94952dfe5fb441f812f026e165c8fe91f91cf2061cad394cd1396027437486e50c2a4cfa6fac9e106ee3aa46fa8a5a9d5327841bb83570346394ca4a96ff0d1e1a6408882ef137d394e1bb8df495131a3c0d1819512c65bb473f49e1951a2a240d381a313c2266472987ef11b256c4702922f015e189475489ce9ca70d5c420952d1ca52786aee8948931b0d5c0d481a3131a2a344f38a8906e20e64a4a88410d1e1a643f789cf29da04441788367133254044a4498d86ae06a40d183771b3a20fc42091f90fde23644f0947714b65254a7695b1245e1a3c08889bf05e20d9c061898c93c32954a2689e09d530d9c1384de584023792750c1a5034642c474082d302ce40da74fc5352cfd39e60d281a903465d6c1988e7892370d6448d922e9d3b56244864e9182e23a42747c57f0b1251ac74784da9d370e1c0d281a902c64d024aac37506e2255274cc9bf14b61a64b834e97822261ca74ac743045e195417b4e9388fa4b02748c74b071e48d2747c5450e313a260d2857f0aee3a240d196768d4b1a946ce4e89af96446439a87332fd606940d1816d02d60bbc18c8e811d1200544dc89d1130e24344ee835b1d1e1e3c4f383770a661592747c9870b0a15dc3218e6b22213a260d283191d02277a743c0010e713a0e16990369d03445c83a82fb21c539fe4b5869912a539ee0d481a31cf30ba4094975e9cef06a40d18e75acea0baa736c7770cda154a70cc1a503463862735c9e30c6a277a734cf3b12e528fe51f8a87139a1a745224a3f947e26f434b89ca9cc742c47a381ff21c528fe34c86a1147d27564ea847913b927264e48a790d3229f272cc93b12821a644854e4fa91e279a60ccf0914351aa6819849b206100560ca8e590222393c00a86a91282244460c88fe8d53065472780151cc61aa400a8e590222398cb1994ec98330dd4a9d8c191081398e50a96e11411396672780151cb228544a081950d531aa44b64e5b8eae59b24b2c19512c939667278015032a396c47f8e5912c9396e72d835f06ea398c7348397107e47f471989491cb22a0a734c79324e2194c8054e63819e398c3c9837506be068c1cb8e611081398e1ba835f072e20fc42087ef1cc6433c4a44e6391b21fbc0d18e6123fa5e8409791f9299a192c29f81a30ac20c1cad7835f027602840b74e6191b21fbc1af969e9cb724445048e598b0a15dc00980210c6602ec06386411f91395e1b88373133939561af981d10821fbc46c969e9ca706544b84e4f802a242c4e6819513760d5c86796a512a539363c989e49c93569c4e74e4586ea0ddc4b8495d834a06a41c381630e0e0c7200ac1951c8a23fcb0b87950a5216142bf85770b1236844ae8015017639347e083af12c539163ca85291c8a16142bf8577002600942c48e491b42005448b8e4d025a247c08d83af2079392672286a91c9139362c2857721c255ec1b586449c9701fc7a24e4992221e5429485850afe15dc00985890042368406389eb002a02ec7e083af07ea0fdc1f289f11f8e3c447e186b928aa4fea45ac0971169391ec0289d08973055c25c4e45832a26ec4a98e450fde2104bfe4e45ad66242a721c539034a06a4af781852d5626e271fc6b9241538f64b6838b136135162a28d4487570ab41d54e3b8f3e499a71bc7330c1538d638993809c630cc41894e2f817225ca6d4c70f1b5138ae36390cc9c532d2c5a786e1161538968c18ad10c662b52711c0fb2a0a154a710c15f165101262cb80489c3f25ec7b14e1b839e33bc2e784169c33088c60089729c2f062494796ee9c2b04a4c394e13a032130481c4e1188e62152706c12f03053826b888461025e192c9994e078b4a49aa6ffc49302b613626fec70f0e12073a6fad47723e636726f8c53f09b61364225850b0ac537be29a967a9bdb02e4b984ddd87aa612a6ebc6ff0d5634b46d44dbb822230626d4c5450f09368624093a4945f14a429e85632af61ae4c39945528d6) (ReplayFast.packedGroup 6 0x29dc0af89c5057228041a989ab072220fcadf86e114de47e4a268a4d04960dac2c2857f0cd2009c0cc850d132525761a9856492a7092c1b58e9106b5253e28d845109a9092e0098021018a092a47cc37113cd0cbe08d96fe84970d6c1978e9101760da41c7824b2eaa06940d388f908e603e4067960f05610d6e0e68196865f05c41ad824b2eaa1d240d381a9065e0da41a7838b05610cbe0b881a9065e5afc1c58473246a0d444a79829133206940d39501118e1fbc06788410556192cc128e4e929f262450d8a092a0214cc3f788892b590cbe4a7836108e6253c4a98a1b13762684a8088c70e860e0411787f5019e0cbc15c97cf13a1254e47a95aa929f262447a96b886b70ad4baa424b839a057c4c889c5017a28040cb824b130256ac0d4837106e62774b5f89aa849756cc3f9882106b606b412583292b5523e63ec87ef11f254044c248f9abaa1f6247bc1a903464e72373c0bd1f5d194e0d281a92d4d0bde1ea8cf6839b1b9c05d96171f7e073450486e72c2e14a417b926706d6262405c963485ef23e40e686e72c2e23dc1b582ad0ca60bdc4d0817111f70dfc4ab48f78b0a15dc322465391f2073437396170e9248d41b782f78c4a16142bb8645055a02ec4d082f71d22255c32988f691f3073416b8a0f14121b9cb0b857f0aee182c4bc85eb01763f8247bc0d91f2123d61bb8373136923ce2a0878a90b703643e9c4750dd75b14b5941cd832a1bac1b59617034e068c13481cd0fa60ab44a796b88fa7037c4a641cd8dd60dac0d381a32c2e09c43128749035207341a7836f2d711bae373961705ae15fc2bb81a503461bac1588e891f7e182c6008e2e8dd7065437392710dd51b9e0ca85590ac21e4416b857f0b121f4c5078a1b12ae0e0c36686e72b4e516c47780cf10025e84097885b0e32391c9a28e0913e20f5427889ea90b706940d4931a8dcf06940d486d70dc21b7c4e886e713f11f4e3c881950dd73914b5c46e782ae0e1418e42f781765ae460c8a0885af20a400a41998b0a15fc13a86690aee06940cc81a70b12068c3ca8a0111f6299c4ee8a7702be19543a189c506a60ae41cb883f10822114adf82f7105a1f6c3dd86e70dd608d4117899108ea19dc33c86250b1e1dbc13888530d1e02bc3e282d721ee407407e47ab88fa216a366c9a1122228244ab9721143512f606c922a84ef07444dd41d98352068c09dc36705d1027e1ac875111b21fbc09d82cd004a20bc51c809f0332068c25a81d920be05ac0c58f351fe60164078827711e61eaa0ecc1a30e4615dc09781d902de43240958001217a3e9486083ed20b9076603181990b960bec47b94a883a3009424c8137138a273436689a5097a221c44491fd0fde23648f1970702221a3c0e889bf0a6223d40cc81d912a60dd40c391e100ba04cc08e44bd934a12643e984bd0d1e26e4b8347d3834a04448f181d90fda12e44a991fd23f226fc1ba91e11c86130c1c48e48897b26943a083570fa605f43f687f723fa238c0e88e05137e14c42a981d912a6478421684bd10391f4e4d283570fa61fb43fb91fd11c623e40e8c95d0916482c38389530a12074426c47d3934a12641ab89b90fa638124dcc8f5034a066446b91fd03b212e44a989bf06ea14d40c391e100ba04cc63949a586ae26e41b896a9072e54dcb46868f1082211c08887ef11b221a4ad887d38fa623e64df85312e26154a3e9cfbb0a1226944a984372f491b3609b89c5004a0d5c2bb85890d9a272c47c89b90fa60dc41cc883f10825a348fc88d90222512427489cf1d3215344d2c57702a205bc25a812b28d523e60ec87d3826e27140128499139a272c3e98e7f0a6a0dd447a835703323a7cbf6968d2f0603fc02e97428fa723d41ab81992cde5c1c46b88e323fa1efc274948f137e26e43e9895306ea14d40c391e100ba03fc63947d3834a06a41c38163062500962bb85890da60d5c51a8025148a273462587ef1082138452d89c90729009601289bd06ae1f4c4a981d913720dc447c968c93170e3c4bec6ff02a24b2c4b1d76d2c3123e63e9895303b226e41b8849f2d511f4e1ab837501631f4c1cb4025804a004c09680b083b306940d49588816320bc0ec897d06ae06940d48a39016254b4a4789632b12275a058c82f11f21d041ab81a5033206a40d1883f10821fbc46c91e32b625c1c702811702261a7c34a82d11512562448f89d72a0202c41b8898b0fd2396c30b82ad03ba26920ecca3903b258cc8f141d9905e23e43a08357034a06640d481a3022e044c54390c705a20e6441f88410fde2364ad88e051512562448f89d72a0202c41b887e90c2e0762544d1fd11f206644b183750a6a3a7c0c387e900c609dc04e8247294d2a1e169964f2e0d28e60d281a3214a5b9487c41d983ae07643d54a35826e29cc4e2882f14691ba61ab8371291e1ba4a4a49e1870e5c2a4e4c37506ee0dc44b68a8d1d36278a4cac68f1d2d2556a6c8562826f23f409b40a191fa02840d28e7b06620d9cc0b819512aa26540d280a111fa39ec1989817032a25544b5c1a312cb0d5c1cb86e92d5123f60ca81a50142005425c895512d625941b388fc92d71e4c4b548fd91fa26564cb91ef128125ae29e81a903461bfc1548785066251746f849658352068c1748e7702225bfc54648fd8346263447e49518f260aa2050c0a1026f))) (q (ReplayFast.packedGroup 6 0x68c0cb824b056a5afc0e88e9106da25941948371121a261c7358dec83a31e740d182d103a225944c688f885a3068c72a86e484970644016854f0346092c3ce8a5504ee39844d7424b804a00b405bc54f013f59440cb402d804a06442bf85770b1206a404f802d0f3a4b34496815f0e960e3427a81972ca20db2016c1910059027e681809f016e092c0c885850aee068c09b8a09142a190431990de816f00941568191016d092e68181a521fa009404f82ad03fe08042bf857722f63d84305816d03b2005205bc13712f1027e0c881371312282448888831429009601286530322027c4e889e713c626744ef9299026e20fc4ee91f91a5d027e0c88025013e1e7468180b711ea092c4a089b1151a1eac53e424b91ea0d64a9b96a9072e1a3c41f91f9049614ccc18944930521ddc36b866d0e7229e2125c8f506b20e5c42088d92bc62a0a05bc025143628244888d0f1341027e0c88025026e0654125402583220094016c1370059009632982b1048a06442c2857f0aee16240cb8e9106a20d9c13b80251a06299c49689ab14e628044ee962f0f424a643a082b92a6e5aa441f88410fd25fb4313862f0d1e1a543f780b729da0444089809e804b0ac40cb8e9103220d9c13b83510566194c12280250f4200b472b839710821fbc4b8968d022e044c0888397108220fc3a095372d520b44347869f0d2a1fa4bf68617013d00b60c88a0912225b8450a4025819a192cac58e9106a215341c788fd004a00b496586ff02a2116c747402d8afe06942c481a30e3a22d42bf85890e3a006c1f0802d1442245c5128a1f191a3a4a016d2cd0e9606940d18d910002089cb518455089e4a8c01648fd94122444a2f8a148ca7194c0ca88fd056206440d281a912120e241898315026e1c4c0b38911142a2684507895713f20764b35923b137524260c88137049523f60c88a45032a23f412547a58f4a154a483c6992d510d8e23e836291ff192cba848f78a7606940d383992e825e0c41f8a5b019e47f48fc824f0a860f54bd094a505265dc4479c12f2ecd12561bb953684f30e3447941ad8902118a0c8c199035a24440c8893b04f20e1c1c78195121a25244968893289109e60cc81ad12220dbc0d288ff06ae09e4486838912920e5c41f91fd23f25e84a4995a684f306640d6891103220d5c47f893b06de0e4441f91f904f252444a44279835a06440cb819906de24441ab893b072221143dd852906621e4449c926708d2189449a8da10cf617a448b4191835a066416b892d12220dbc0d2819706ae0e2c1c38191071e2424486894913021d0c299890b07320ae424a883f0fd209ec13c8ffa835b06640d6851986d6392448841ad835a06643a4857f0aee06940d481a3246a05c428f85110a3239f447f890711ee260417586c702ce05b449d891f06263944c05890d02720bec2778609124e3afc49684d71bbe10242b149078332242c0d28749246a39f40b881ad0352241c720816702da0c4c728980b121a0bec75f8ec31bbf15fc2c481970f221ccc38c490783320d740b888ff0346399449a82d31d763b0c3ac81970f224a344888eb312923aac29d866d092906b60cc87490afe15dc0d281a3120a06b448382d71bbe48d494a860b1d5d377e0cc8905120e0b5c49d857f0aee06942c489350566377c30585eb070a0e340b590f5210e243438c82fb22f1241e0d68749259a065c159838b246906b60cc89050026068c010836b06d2241c062890b035a030c7d04e49920e391e1cc97e91081377e0cc893b122224143a4857f0aee06940d182b50566182c1b58ddf246a0e641c58385071a20fc47f890d2f362522722c38b0f01390e0d281a31cc507060e093049c7f418c02684b49c5f12ac1df9550956b122c2a1803b87ba00ea532d263308525863ca8ab48b67071c532406b80d6010c2d98960860b0c2c182834e8f4703fc02e87a29c33017404e8f8a9bff1d6497c4df5858a536a6f0c07918e5372e07f88089b8b01a410f90269b771bec163831698372d8c60d4d918e72000439f41df8066077a12bc26304ae22526a1c6332af9050e2a28142951f2a3c7da42ff86a60bfa694c3792c7d253e28a894e98771d3461d4259800a096203ac00500e934260b897188953177c254497b87de25ea0a1c157028533de0678f1a99e700149a44c73800a41a24c0c369130129262938a489833149c6d04a89835234a2543c52b1c7d29de2a38dfe94df149ca2a43d186d20f42250c21f094129362d28d9083770b4c0dd4a458f2633ca00ec5a90039286619c8a189473069496c4a35800a3782506c0051ce507760ce81dc93e31d24b6742cf864e0b3a4f5c5df2c75275e2a1927c913f0e1444f470b8a861c2a4e7c1251b89273646290ea935b0d4c4d6475f87121d7a4e5c0132f51048e161812293930dac6e5458b8712162a4e2c5451bfa1e224dfc2c70d1926f62458ddc93731e3c87049b5858a052498d49a58f22350a3c0c7490f012666c3495ac93230d5c72d4985aea2146c99849818352068ca6049539126534247dc2b92be51b3632594e686b70d5c1ba8535141a0e5c079920084971b3447d89a0839b0d5cbeb4199839a1d24125836b03324b3491a419986de254c125836b034e068c1ad838b070e06440cc84732c2e09c431296b914362684504853328c506660e689dd12a6) (q (ReplayFast.packedGroup 6 0x216442e887f0dde431c33e85c902ce1f223eacf5f03fe4322377c19d03fe3d6c7ae867d0b3e292c37747c9a7ea07fc7af82fb1e511e1e33e93230336167c3abc85910ba214c43f92e4809b0134bc246a38f0e1d5c2e9802322161a8c2fd801f0bfa173c8af81ff217a39c4026915d2f0a430c33682dd22b20acc2b08d09032d1d5e2e987571ea91a8e2ea85d321e2174c01187570ba217ec39a85fd0e460acc9c08f5522c2458c0ff867d217a4a3c8b0903f093e12d48a48d8f1aa616743519431092b12541cc47bd84720aaa3b6c33b246d1d5e39a85fb0bfa17442ea85cf0ba61c8c3b6816d0f7a007423287568f7b0bbca17825306ce0bb419d97dd05560aca3abd16122c640fc85e875722911e1e2e985d521e11db62e9910a892b211c434883f23f20ddc2998e6d2a6d008e2fd85fd0ba2173c2e98495180a2fc43c38c0d2c322d843b6853506ea302c1ac8a6b030e033c01192be8f0f17f42fd8495180a11c42fe85fb092a30145f8878718161ede1ac98288f2f25a469744958bfa17ec2e785d10f2e302c3198c0b0f56303424a8bf08f571e4c6d147978bfa17ec5f887878f0e17f42fd85e30f2e1e54294853f0f5655dc33d47ab8c4a18dc933836b17a91e5e2fe85fb0eda30346028533145a17f42fd876d1b3a30323c3c5fd0bf61db46068787180a14cc4cc47878f2a17f42fd876d181a17542e785d32312459487e86551c391db62fe85d10b9e1e3c3c3965c8ebf11c4c1b475d88fa5422250c5d110ee2d8c250475785a622ba0dcc2d3118606e238ec5d10e661822385c5ab0c3a0082009c0131389023e009808e8dd3004c67746e7802634b2372c0131bf91ab60098e1a852b004c14a4653802633d2317c0131bad189e00989a48873004c21c40838026020a1ffc01307fd17d60098be08b33004c5ce4591802628da2c5c0131255162600988e68aff004c46e457780261ab20f0c01303c1148600988ce82b3004c0ac45198026228a28bc0130ebd117600989ea87d3004c44f43cd80261f721e5c0130fa90e9600987c88683004c3cb42af80261db2145c0130e1509de00985f48497004c2c841cf8026162a075c01301d506a60098520834f004c28b41a5802611720d1c01313e1066600983e882d3004c1e6413780260f2a062c0130749028600983408053004c44b402580260aba010c013039d006e0098028802b4dbc2d087b68027189c01281a5002a068c60081fd0026006c2c4824b033200846a58e432162438c88a9029204e0264317910907c6019c2e6849b26de213496b828b26c241d488b81690e6612d451f40218496066409b81a7004a069400981a9034600841b380a1018a3ebc0cb80b92b12265c37489868497069c0d281a90496250413b80a112d6065c1b88e9c84ef092c4a08627004a069400a81a3180207f4009801b0b12242c6a58e432162445481490270132167c34c8e590d4218bc88483e30e66002488b424b8a3204de3138025034a00540d18c01049615dc39a81370332242c13b90b1222a05b474141378c4e069c2bb81370f3a3a440cb4577834600940d28015180215fc0fe85770c1509de00a80251c85092e01281a5002a068c600862703fa15fc2bb81a928520baa0d3c9110ca6066450a8a550332194c13b80250346069c2cc826b0662162401281a5002a068c60086270332352c4dd81fd0afe15dc12545998b32285213bc1990c4e00940d28015034630040fe857f0aee069c2c4826906620d9c3ae89bb049709dc305824b0e66274475091148ca7009400980211312031437389108c5f009488544af897e44aa0ecc49f0072372a00ac627002a00942578e8903b20dac3d08025095e3a240ec836b066200540d281a903461e74111822112de5a8c303873300f605ac0678e8113a224344ea87bc83b3005401284af1d12069c0d48e8b03b248d43c0885683b300942578e89303e0dbc31284af004a15fc2bb81a50346088c110816b2cee1ccc18c8e81121a06640ec4627804a446230bc353305107664e8953713c5005625780250afe15dc0d281a32cee00942578e89034a068c00a94bb03b1161637f9618895f25e43138617130606940d48585095e0dc4ac489768b0b189c2c289828c2f185c313c1991209185e4a6897906ea260c2578585ac8225ca257c359004a068c1cb87571081113e856844f220a07fc7bf444f840a08047a142d786d21b4209bc2d7026d0b4606196652b6509de3cc80150f39092e0d281a92c35074607f80351c31064678c82491f0900b66078f45215e080c86e4025804a09d40c8857f0aee0694009801b034600b42a781d11282285413b82ad1306092c546879d1d8a0b441c28e3d13c623dc51284af0c1a392a168c54f259a285491a835105a2065a125c025005a153c125819684ef285413a97b904ee25b471e82d1151a092e076824a85a306940d3853306ee0e5c41f80ed23f252c41554277af723842125c1a5034e0e34b0741d1849607444888a09005a0b440e8847d089e00941c58171032200b416881d10a9e1e7450d85330aa6222413b8ec5246909de15a82d1032200b42a7879d03460d9c7308276889f00941568989143614cc1b142d183a200b42a780250322282448882d1055a26241b1853129e227e2168c24b004a594415a424ba54200b20e8c359005a153c01281910352) (ReplayFast.packedGroup 6 0xda4177861b19f607244264949809a0e3c4868a4709c225f452e49458b0e210446c87ef107e01341c7890d07460e843a093f329da2074298897d093e28c22c3c8410fde20fc026890d07460e844808513128a1d0440e853113f6161c528494590821fbc50b8357128755b44a147c1921a11cc3e049418b4e1b9a49dd5ad14fd24d6095816e925f0a5437484d48027151419883370f165464009492d8a8a122c29587490ece499c3618331066e004ca8b878a925716c41e045138d7214ac3c789b92af60cc41a8817b022212d425985ad0a261e243c5861b03310136026819691cf1c8c473890c924f24341d183a10a66545444495ad182624da48fc7030df2008248bc48b2bb1244e1ab9680921b0134501890d14d124461ba95aa921b0134434892e9217187493349098572579a482c63f0edd0d26213863d0691137eb0c848b0a9a137c737490182a235123aac7270ea9233e2a488ce91fb02446a3808d003523e637f88f792c639ba3e4c3d50eee1dd432586d70f9123d61ef984a91cf239c52b84ef1461239e27484e1148123964fd84e113e5137e22d84de91bb0e3c389964a919f1e843c4458788e2161a461c38f259520e69ab81a8873b1e7401340b18f2249c2026c04d016220e450e839d0742244c0ca80bb0f82256421e8a1710d61e443ef92711346282c457c0d92b0502c602680b113da11bc48948398e86013405889ed032a244c4ac846f0a760e741d183a1017620e23e0c39d07421f02451c8d90fde53b44ca93f2913f14f49a24857933e26a4a67899a907b130cad3404d809a20f2424c3c514dd20f60588a23126e11bc42b47af87860f04006983c8f0f0f0446285b10ecd161e1ce83a1107901362c381810099161e4348195120101362c3804d115e1e1c1ba96b912961d0c29d87ae8f0f0d5c1ba839d074224e43c884690afe189421d884910d51e1619f83370c4d01360588787114614e429d852f01620134515846d10ae252a026c5290162007c1ce839f12721e44234804d10ae3b6c8cb89290886112c26887848f0f227c1ba80b1073a0e8c1d08357115e1e440268edd0f0d22be05888a3944e11b442b8942913f0dd4b5c87af0e86252a3d7c35706ea1eba44bc38d0c4d161e058858710ff18cc1ba95368b0f0e741d0895f08da161a41ec35910791f56b27922e816302c40ca89010faa02c442b847512cd21de53d886988ea215a42cc2bf2e2d20f6319883d2bc5205e1ea87f88fab02c40ca89588163120405888170faa24e450e47d58162366c3ea4857873a0e844a296b28fab1f5440bc0b10a52368442b8481102d215e058879510ae14ec3a183a30742206c474893d30c624a242bc7430a760e741d183a1017620743f688632d6610f423a8a0a907320e421e484dab66263a40bc53b07061d5e3ab80cf030e516c40086d711de587c24089848f93213cba840b1902e02c43e4884c8163213429d80b10fab037c4a540b1909a0dd43ea80b0908f1bfc99840b181623064b5c89208fab21341ba88470faa02c61ac80b0908f15842af85390a5e211c429ca512dc224a2423c48b07aa4cc4423946b084e059c37284b30b62544a426c9132dc2282a423d7510ef64cc240bc94301be285a3eec71309b51f5649096e114751f261ba83590e821ebe1d183a10f0f212428345878c66161a3abc3d51c111c7e2a087930ac51bce1c486268ddf151ca3545a18b420fdc0ef46a9857e5da40b493588d47069c0c945c982be2c6a2dcc3770e8608bc1aa8a5e897b02ec25e967a8b3b304c2b5d26121fd0b7633c88e52999091e03992a6833b14a43b7410399fa34346d586a11b99022e1569070809b14a4462803d2d2e0f0201ec529118a499c3b3833106d216c438f9426802b00f400a40498652091c8f540239c4233c2004c04d0d460e7c39a80230bf617442ea85cf0b721c8c004904921f2462c03384bf26c2216442e926510fe012486381030dde11948a9404980ce54ac24c849d2802454a004c2dd009a1a8c01185fb0bfa17442ea872301160024232902f20963c8403381ff204241947169401059a411424c80488013022c02686a3073e1cd42e885d50b9e16e43918009033a019c8259047207a12fc33e93610b3a1d5a004c6a9206a0024818408b8d4615ac0338723093e1744045952b0ba217ec2328023251e1f52045c067093e54ac04591548ad7127c16e86a30ba2175439190fb0ad60024877456b8baa174487d84bf093e1ebc2e785d521ee16e4a9e93791e7a37147fd42dd8baa438c2e891170d46013439a872300ce40dc88a849f2a550a4615f97f4809b0134351856b0521013602685d1222d0a4602685d521c500262ce8008809b1a8c1cf87350ba217542e785b90e4605b42e490f7009a43ec87c8f3d214a12fc3c3404d8b9e17542fd86a302da172487b801f0bfa15bc75b804d2ca60b741718253056609d473e8fad069e0a447fd840b1e7917262fd816d0d46007c39a80230bfa17442e7856f0b721c8c2e48eb7009a594c16e82e304a61bcc75f91871ebe3f2c1a782b304ea0a4420590088de71a8c2b5c0670e6a173c2dc872326c212fc42e886110fe205c3e486f30ad6078c33e865523091f2635187230b72173c2e885fd0bf6008c39a816d0b92013403382fb02ce04a4a95908b2802126c84045c980ce0e7c3ea9361097e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35e06797ce81a717aca3a82310e5900be6b78ca1005e27f4628402f994235bc0e8859303a21e244c78d7106d602ec01795ad2ee613cc27785010a5635540698ce321fe1fcc3f887db10ce1eec3dc80f901fa10f421f8631130a035c0ef86250bd65b32069c52b02525a14bcf86c70c7e18f425a84b3077612340d486e700425dc42ee9618805f074405d89f70f12222444587ef10ca1f6c3dd90ff1d4e55b407c80fd0bca260c3188ce3005e0c8406780d701a65f3c68e84891ac25e7c4358625075a1102244c1150f6a15b434884890db619fa4c7c38f0a9a21da0a0c14100170bcc00548178f1e205a4c6c35b16dd262637b83ca90d704a436384b490470d5423e80bd0c6e2634ad68501087e21ac3df8823131126361aa88891122207c3df8989ab860ca4acf46878d0e042c24b49878c7e18f401045939ade32842c98b9a930b1b5c39496112c3118c62f386310cf5260e32786290ced26066ba93091a3925ce2ef87209173370c6df8d3a8f1322e46b981d11172260445c897303a236f46b98dc108fa31c43c488c7177e47bc06783712f9e34f24b9c8b91ae622e44b981d113035ae41ba8195177d25f61ae817c92f34984b5949779bde47f44438535075125ce45c81d11b7a37046b9897314262efa4b9c47d2daa32fc1ab98292ca2371a49dc5250d16125a45cc93b117125ae0ca89572d7124ee0e8819512d6037c49d48cd919a5ae24b1c4ad02dd131e2639300927b5b5465e48b9832e258c49e81d11172597c4acd54f12b122e64b181d112e602ec6a188b892e7594449e4971829e528438094ee919b0ddc466490d86e6243249ec96303a25b5449e496f83a2032cbe4496d8f6221f211bc7b1046d259e4b38c1292d75b846b749698fde581a354c36702e20afc0a783872f9e5a4c2c886a89153053c4544967abe222224b1cd6f2dc207424afc44d083524a629d837514c20d64a9b96a9072e18e4316883f23f25294a6686578b8619f432b4837817624a232bc657106e20ea4acc37706e234fa4abc37706ea2f02439c8312b211e8e43983c6809b01343d1494d809a386208ec04d02391ea602687a88d270134349494b809a5e5a0eec04d03b9252602697428017013400547b5809a1ed241dc04d107521f6026887c8adb01342b647b1809a1ec23d3c04d0f4d22e645c8c6c928b0dd41b98b76928702ec48c493dadc232f249dd6e1177924de35092d29253479cad84927a45638ca492c307091e03aa064c4c701924c449e749218f2649c248cc0d901f21f5c3ec91fd10ca5144b3d490d86e23242472d8291b8523361b98cc090d335d46508d0f1add2136b168c0686bf0d7c92f435b86b6160a3c4c5351b821d74638452f818653ea289c62505a110ee1b5862684ef152413b41d183a22a840ca81d1154221341c78b190a2614bc2808171167e0d5c3c48b4110d22b34b288ae306e660cc1cb8111107e21043f7882d10ca5bd4057847110ee2d0c2778b330a5627244668af711ca18943ac843b11cf0eb425a48e58a560dac3b7868f0d861ac447282b705725a4c28b8b0891cb140c3f4924d05a9233628086c72f3e12d4312944090ef1e3cb41827690e7004424b486996322d040c6d5ab0c6e030cad983292cc606323c4c84d163207445508b452c822b34b288ae32c2a2d0213bc7890dee09da426c51303a22a845a385331099215e1b381bd057e39d2429c37723ea5272426c195167d144e2898b3f03a20654550458786e64afa289c58716320d5c5a081d11542144c566965115c61f061b98471257d161e5a38b4108e2609c58c41d18f82074458c85870f222cfc5098b408b0f2c641ab83750b0e1f041b581d1273e14a49338b410c4a0e5c42287bb102e2d0cb228da1164d205eaba86528f832d1458c887f16811e9641f83948b0f2c641ba95ab159907465a381d115c62d04a6888f10f7e0e0c4668b1885f30e0c3a191fd23f20be43f441d183a22d1a289cb4109932814ad641d1809a09d41c1892516320d5c1cb883f108247f43f797a11c665bd40e891e287470cc4a19432586b22322026c90d064a13a4289890d064a13cc02683a3071e05c426481512596275c37783d5144e1f0448c44c9921a0c94277804d124227ccb4d96d5134d0c96192893d064a21dc50843a3864a01344938a1d151613241d188e689930c944938a8b009a243427484f314c628ac1d0c48b102d0c96192892707422a121d1d69b136e5b544a543a1924e0c9450e886912950c96026898b06490e7e17a88b11d010c96192890d07420e8c1cf88e4874724344ec84e113b50e7e1ab839f291d0e86192839f009a243417a88270e02586426483a10a6228c44fd8667105e4a6442b43a1873e013441387012c3213241b28741064a24341d183a1103a23943f688d7029e52849f994ef256e4a644d344c9942e0d5c33392db13650c9602689010992243419285310a2727ec528886912510c961d183a10b0e207419287a511121fbc28989428f4b24342a995ad08e624da2c3c90d0fda221c289893a899324341d183a10e820d9426488530a6220743f6888711ae1e92264c90100990e7e42087ef107e21cc026890d07460e7c1d08587128a25243c780cd2b161b5c4268531099220740978eef08b639ba426c04d0f1e2794066838f0e9628c44fd8c4b23c6270408886bb2b0e) (ReplayFast.packedGroup 6 0x2caa1e7c0912b910bce46192c30e3100a62a785cb00520bcc0cb813f87aa055c25d818105ea0f8c8b2908d027e019426e42f38052172c2a782f30c46065c0dacddd0922147c28e850b07aa136c1f18181079e569492187192ee2174447280e3012606d21e7cddd0922147c28e851b0a160334461838f2f8e2394049894085e7153c0cb969b0052188c2e5854f08e608c644c8ddd0a16194c11895b50dfe124c1ea8543295a1b4a118c1811bba147c28e850b2b6a0f541f197712ae623940718093000206d6793802b0a8612ec1189419009e00b43bf81b5079e217443082f30f9a04f404380ff1e4906d682890d7036a3dca3bfd09320e64b8c79846d3a63219a40d786d3047a5abc159873f226e5f1c20a833102de4e4c13740298b960f542a7802902ae4e6c95284da8053172c1ea85430a9e21a43cf87a106d6188c6ee84db0a16146c28f849109261c3c3bf96430ef6119cb4989870f021b943b780a90b4a00a411848698b96153c31186ebab6a269437f879c8c47153ca9c460386d61adc48245cb8a9e11ac24191710a9e172c3cf846b032e230cbcc80cf0dd5172e2a7890d032e5a6c0a888990b961c1ca8f97c52bfe25bc24887390c06194c36945cb88d6153c241890d032e2794b4d815110d23be4311852d0b9521a626d963d0dae4c644d483c11b19172e2a7848308d6065c0a890992d36060477c801f097649bc88185cb23a2269c26584d120aa11649cb816d10d1172e03185cb05f604fc3f58815278607f44c2490d8a9e120c0cb969b02a223e43ce836b121a4b0c383951f27360e1caa495ff08b6038ca79849107ba0abc1a18987037e0244bf18270921b153c0cb92cd02a223e43ce862382a223e4b4d846b0c461b5c48689a99352357cb6a8cb28c470dac0a888f92d3611ac12884db12de4cbca7983dd09220b2c4c3876f0d1e1adc010823d0c465a4c325836f255e26ac2768d312bf233e24d3c9a7121b13b448689ab9ad65b5465d49a7934e26a629992532b19269e67c811b1b1d26961b583d50a8652b46ee84db0a161cbc38189870edd24362998553110e47e43ba94a51219268e1a98586934310744cfc4190b4e4a5a4cec3752a7525061ea97512dae250420e499b85ba13bc59b499986fe2b722ccc9872e6a16624cbcfdb1ef603c48074995a4de089c159498d9eea3de43358f76846358f426b8483092608c21a4c349176d2616159913692af3fd44ab4983930633a46c286a11acd260e9958ceb0d2e33824b7c50b21a125ae54f84ef154925660c586ee92af0afc18e49458052106a49ec239055a09a2498c0052e71247e1bb890d87023fa2472c1a909261164c2548cd8bf61804010489987ba1c0c26d46a387161a8a435c49109b120ee7de883b257521a67be96e7202120ee31f863d123d1ed6c25977114664d923d6c2c506251b6ebb8984a8d23055c86a468587aa24c20a5c155029519fe31f86d08ca30f54c2e464d858a1e021a4c6a10d2e2e1a0a5c14b00350b762388b508463023c20d41df84d209b42d1943c835b1fb487f40bd874e51c4177409faa06009203ec36b21c100be0e88789005e01f404f80bd24e225aa05ec79112d5027e0e8807d0f1200bc04f969503a201f40ef807d0f1200bc29481d1017a272411840bd856225ba04fc791119901f633f8b9b0d2207446b78475005e1e2403e8c51017a18dc04f8d712b66231c3f980cf10ce1eec21f84210a7e19dcb22864b0359027e6b781d10f1200bc348867f173601f46288637017a11d429487951052338c87f87f30fb6219c07e84411b420fdc6aa407d9ade0dac44b8d750a760e0c11c84750a521b6c6b8807d24ce1894927864b0176249c067809f070a1a1415582a717ea226413089f4813f35d468e871b2612027c7f3407d86d6225c6ba84750db635c41c187430472091429f827513ee14a405d8927019e035406887b5070a1a145fa85eb05ba192c32882ab03e219340f7834919c60d7487f87ed0fe647e43ed87bb2b4e03f431886d900fa21f441d87b10f5a0aec3f44349870a1d2490f82bf2cf205d428f801b0692272a3dac36b112e35d46b885291a3a1c6c98495a70ac223ac47691350f721eec15680d317e91b6e1b588971aea14fc29487951052194c870926719c619946b08625017643fc49387f3019e219c220843f075e10840d6c1ad1aa91a460e88d6f08ea1e240178529194219fc5cd84bd13fa14ec4a18c511aea18941b5947c8cff06540174593884e0092244d68303310c862778c64858349846094231adaa33020d8c2bf1a125f3c0a7838729ae5622017c02f03a235b40af96591a0d00be0e8802f036235bc239835711c906c601781d108fa06c446696b912b2255a0d8c02f2a1a154c44487ef110e47e40e8950918a221a46ba87890b3a55b47538ce3063e044495787750c9606c498495b91a3906c611c836b0d7659cca4d82ef05da06f419d82c101d60aac153926304ba5d8cc35409f84c2451a017c1d1005e027c6b781b12ca231b48f7837101da5f3c69d41b186b62ef204fc1d10362027c1188823131908c61ab847d01765bd43f987ef0fb6210407c8397019e0dc4737814f104631220d8c1d108fa027c62880b92a0254243f9850110ce18dc21f409f813e00be0e8847303a200bc49e802f03a2065cb5c87d3036224320efc9452d71)) (q (ReplayFast.packedGroup 6 0x497a4f8d5ff2e1d2706022929692d351cc4b448ab8e9e5e2a311c3d511560f542a196ad13824d9431149ed88e22d524f5c15511e90f6e1ed860a93cf186cb9549e58b560bc24f1d02909b5277e06a80d10f6116ce05685b304e1277634e8bb893b71d2429590b293b3376cb8787dd82ae1f724bfc74b12fd0f6e1ed85d109b51a6e2a2869a93ab107420c85a725bd184e2b9861293a3261c38a8318939f06f41d39226939b150c34d87132ed9272611d80ac8083011402084b0938b05bc47a8136936f12444db40bd837a02f24e0c3d5250126ee302929682bb05746fa49b78e1a26fa409c813096526c626d8491260d26a604b97b4934b44741fb8f4c92c742fc7ab81ff21e52286450849b093a05b482948a1a33a05b424f904e8e071c0c5b1860c90c30f742e7974e90970114c2847f9a2f63d8410190fc8f9b15bc4504747a87e09b2369d26f261a136a311d5190cd108c69689112836b2c7c5818b1712122bc20d8c40107ea3d9209fc6611b5100062a7819700025a6c09f403b89de3592000c54f032e00ec0da8231000206c4bcc403b935200ea179c3650e8d00ee11886d3007606be56e89a5163900ee000941f036a06bc42586230a16142401d41af8a9e065c00082310da6431417983d50ff21f340d788612ee11f361ea823108e606d400090c502a21fe43e682b3139e092c0d4836f2ee2192c9578d831b120d9446447cd8d0a025c4b196ae85e71f3417946d38a9e1b4a179c2f31abd1a8e2a381510d4506d60da89a98a9e5ac23a3c74711d11f3627687cd305d105e2958e2a8683105c022841c836b0d0411881b5163a2b742a786d3134b2c8c4acc471187906d60da83418a9e00043cf8197118653fc3d08591068106d62a7819702a21b4c4ac854f0da61e74239854f0002120c35d9673032e1b4ca0f90c502a208c412581b5113206a419d836f02da5c44b4893ff3056183414582b32fa6192c9578bfe926b0dc41b98ada8c47261cac345cb8d7e0c965b1873e8463153c0cb969b064a04fe000854f032e24d4118854f0002065c0a885470916135c49a874b0c4604fc3d045998bba174420e4581878216c44e64325864a153c0008581032e054424181b107aa37743d0879f29fe136c28584912f8e1c3c2cc434182a2431412581c72ce60e9c36283410eb2593437296188b030c942a78197000216040d8819702a21e7c2e5877b0f6b0f54b1e45cb82a223da2c0c3250b02548a192c54f032e5a6c2a780010da6065c0a890c50b02172c2418ddd1132142c28d89590ca621842a7848307aa11a44c987b50c962d541928b5a92b326943ce45cb8b02153c00086d3032e054486285cb2f262186071808f13511b4e4c581968b03153cb58854f032e218400089b70a9e2564118c79f110a26c424581510462377423542318a9e1e7c2458151265e1bbc6ee86d70bba120c118871909e61604369495990c21d2c09f854f136e1e8406688c310c2116c4ac49b78a9e065c4308001126b04a40c481512d1224d437748618a9e21840cb49b386ee0dc45ca49b1a58616441b382bf070e058ca6d985904952186b4d88609357174c26d4861936221841ab96b5072e0ddc1b989ab09de334a430c001299e26c41ab8861072e0dc41b98c8f09de325a430c9b110821fbc8f18111108a1f6c2a788c3019e00040c589b308d211ac1ea8861036126ceb7480fa9363000442c898b19365ae20dac6bb218a0544b3988ad0676092a0d8c3d502e20d9c0a887f9036a142c28e82bf258606c4b5d88e49353062c4d3c59102dd242e04b97da8347242c0d1499b8e260c624c2cb9918962dfa4b5d40104d925166a98c4b19bd19fe1b5850b09221dac33f9266921b08e472249058f1e279247cc17102a2275a434d137200603d47a847cd92ce35a226ec82f1ab90bce4b38d5c805310c440d40018a9e00a4245800109ba0bcc1ea87f9032d0bce24585430a9e007c0cb92cd02a251ac1ee83df05e614ac22a852485e7153c2a1819702a251ac31183df07ba122c99786d72d36120c235823109e61b4c2c082f301c6116c09b91cd0f9a47241fa84010cd646847be91cb107701149b447cda6da492425a45818ae616049aa86090c8247348e4866b23951b4e5a88d7f2daa332a311c0cd08b6230a26ec54f0f3e1e84987813f032d115629584270852009409b84b2874338e44c3413f86d614ac245854302e2230c292842708aa5864384870f130e00943b740018052153c09f80010742065a000c54f032e122c2a1854f13ca11ac2418151265e5a6ca3586d7000208c623589a909b9000600091c907ea10048d08f7d183604aa09fc54f00524a8448081510f3a0dac41d40298a9e08c43118029032e054409f81b48053153c11886230f9a00a4369486189b61decb1e46d392d614d436985532b5a266a369c88911221fbc3df86d309de312c57e47cd8f420dac3cf83d502e20544a7f87f9118623dc28584910926038c38787132c86261c04796930ede1b942d289448eff4ba4375cb3915fa20bc5ab46d3962e2bd44ce8a9e8c4708c401495228463153c0cb862307aa61742a186d30a9e5a6c0a887f92b6a08c428d849308d2117c071808f00021072311c54f0c46065a369c54f032e153c0a886eb0c470544b4d802911f2172e23584dd09da2cf459b8c3d15c1137656f8b31187a) (q (ReplayFast.packedGroup 6 0x10c125407196fa0e7c3678a230a6201c45288afe80e314c423e8585190e0d6424a92c10fca154c644836f06e218944448c7b0fde1c040a794a116c20c5c737831906660d0cb7a8071015e10e410682708d9f2df41cf86cf15862bfc52c8ad88d9f2df41cf86cf190e220c61246cf88fa1b3c1b992db107e47e469788b725825234017898b188522de36792db10821fbca808c40873f0e7c35488b7173a24d41ac839710820d9c4b2921712d12e761ac8a230a6211f43f285530c4a22243f788d92c16478cb8382b302221a3c2be48b7873e288c29888b715d60d5c3e048b78d5214c42c28c99103f0dc429745858a622eda297c3570ac90e7e5ce852f103e22a41cf8ac1126a52321cfcb9d11520ac4297881f08fa0e7c3c4853125820d8c1b88c26873f533c0a886ff0b0a0e7c32588b7184d207e5758c3308fa2efca84452f86e629841b98357072e210440f8bc10a5e2b525e0cb9d176e2efe4c585310f112ede23e83570b0d2e765ce8bb7092a30d44418aec976f2bac61991ed19a92e761ab8373072e20fc42091f90fde34bc5308c792a022d6a5becb7d173a320a3dbc4730f6d2e765738b9d0d525b1c64a4b9d95ce30bc8f7837706e2333c4548c9496fb2df4b6a8afa97371becbc04b7d96fa0dccb6a8b53173606f44b24b9b86b20d9c159896910824b6a5cac6c1178a61b439f8739058652125c3c8410f9e4afa2e5c5cb04ed2df6b6a837316a62dde712953696df2cf4a268b06942b0e3c50a41cd86ea07325b0c3890e022d1e0a497bc968b0ae40eb95ef02725e22167c0cf059d2a16008800d02c906c65a281b115092d161f983fb07fa3d9a550cf7507da3db20f9c1f3062528ae4628aa092970ccc71842db858a0484a3c42bd857a0b6a415ca2b11d11a4e1b4986b1c7515b64159324839f1dac93385ab039d144e08896fe85ab144cac342bd929615b434982bd05a92d0e1bb976e8a5f18dc2974b09a55260b22dec35706ee1d0c6ce88410b7a2c221edc3db0c212c2629d835706ee3674bf68a132dfe20fc06080ff23fa25340c344898f1e122240bc35d288e1a7492b45178a561dbc28b823d847a5b6234fc38919b51a5626d896f0dd2499a17ec5eb0e2108d62bf89b92b760cc40449686823f047c092801a82b7122c0ad41dd86ca1d0415c81130d2a1a7c3f082fd046a07723b4c36b125a18f42c546ab8bd62c22346d6f718951226b41836b2aea083c40b833b09124ad435587688913142c31e89870ec61224346464f8b5a12d2314c2ef0eb25baa30cc4230c9e18a411a86188343130c396419f833e06843f44b41803e1204c274b3f838e006a313c3690c4d2cce123846296574b9cb3d4a578a761d0c52b95ae964f149c2594b199a5220fc96d4a6d86ca367a06dd73d01b516e615c85b8834b4b0c0b18a6c827b002c09e4141834a1e3206dd7a11c66569c07f80db0dc20502584c675086e48c257bc4812dad2b8e2b09166959b110c2684ab58dc21a922c9c7490b264a8a550d41904e12a361b5863f0b4a1dba545c4510b112a168cc83f71ee92a0e29d88528c9b08e41c2864c94ff271c70f4a7da212443421a8fae93cb57bc0e847478e8e0d0c4f2411d81fe047253dc7930dfe37c45394a798f2653d2539c6ff0f5529ae24087c894d35e845018e3294cf04bc44f499386ce264a2cfc9b32d7106e62cf81b8863b0e243c695d30639145e35886c30a2d299611f801a945b1fbc46c8a2c94c72f24b288ccc94bf0d9cafd425384a60e9a50ac3670e961e3c35d95872d0618f450a4957837a2a420e4c1bd0e960d9cafd823b07120afc0b896930392071c0d281592c32255c73745218c7e1d6431e85211c72145a3c0c23f14751d5615f838702e21e0411d83672d261d5252ec343066a0bb24c9c1bd12791e96ad98ac68eab1aecb4897a702d205649ac44d3a6121b7c691404986ee57a41ac969d05f20124702416186b20ddcc0e87a5108247e446c87553061056e2959521125902562a3955d1c6a4e0433380ed2ec2264c0ad816109a6133c24184270852006c372809514ca0ad4a7b4095877a0254302841a94b718dc6c04a57890a20721aac35506a62b0a52ac3dd08cd29461ac925e94972ad42bb4a478922550a520d503004128fe0f2822694770e149774a3786ee2f3a519c7bb28e905fe0bf83ad2bc928c6238847315cd28be097986e945b0d94c3895b1022202bc17695bd04dd28ae1c08743276d286e50d873a911b33544468c34944f0f5447946ab8d560082479d1f923fa150ca1697a12b4e146c47949fb88e627b2498c0bb01862b5a33fc48b0cfd244e0b9941685bb11cc16e487786f6244a12bc00504ad1c0e9aa89fa8a931c0c30842e385c624c2244c78f0911083e2a4887680d7083c0354a258f2a28ba4d9c3751365288e000802e811708e40454a218e62381a50fd55f1bc128761aa97b0943716c466c4a178a865eca50ac78f19f51ab630d86ac94270dd4b3f480980722022508c3611bd90ed63c783b4941f033c18395ae8c475ab431185d705ed282e1b9837706ea2df2504c37306ee2bb2502c369018a1daa317d5b318b50ed635b862e87670ed41d9896c940703fc4a641458f1e0512178c2f10c4a5732500c0c3158d10ae215984093f74c6437449f9adb605f24fbc167137925a646c896893eb174c26a49f386ca) (ReplayFast.packedGroup 6 0x498c2ea922093030ddca46497ba4c650824b9c2bf14760014175490394fe271c4bd8902916f1afc45b83cb019925a684c84c12371102e7b0900b22ca102c7e6496592e61cf2205c40b231122de35f86af0e5e22da482c1c50795239ebba88e706865e9a473ca652ee912be25791468bff17fc302802091bb1b2435a83cc831f05c40c746f5955e513455f42ed871605c437a80c505d9233ebfd9618916f0f2cb0c48ad83d24822454c54f2b2921662b9856f0e411e5e08e81848d9f3624b208c5a8cb7000432d468b91ae23848fe87f5030a5a2ca764119818204640bc447789c2288a1b1c12502dd0c961b282d588e6541cab6411d80ba04740bd42cb802a4a82107c15700771c5418c85e109b5005601d801518fa2b74239820f19560b5416580010d5200bc645891f0d9d0b5665382d50597083c655853315ba11cca848c28841f2b74165820f142a32a4b708ca48597329c16a820f9852329456e847d2a12231c29880cf118632820c9c57b2bbd00ee01d801515e2064c01d80150596288c673820f09d233a2107c38f041e5b8467542cb8326000401d801519ce33b4a86847d2f5e34ba0c9c03b002a2bc401d8015032630dc673847d118e542406785311186338a157c68b0595064e01d801519da11dc61b403b864a00540c9803b005e0d8c3cb82af09d22c7a3cbc03b005e13a43cb425d910a04a41b3825c8f2f0d8c094803b005e14c43cb898f0d8e5e7c6bf862508fa02ec2a9888910ca239c220479786c60abc3cb425d84ba02f2038c36700e11e5e6c296e11afd0abeb42812906ce15341c78bc50d820624b449673058660ec0d486e71c2e0abc201846686c700ecbb9803b005e14c450a84e1162e35946b4847d24326132192c193002a1e5c01d8325005e14c42748b1f18ae35fcb9d83630c4a5e7c6c247978326005401d9773064b0ac401d838f115222c442c87970d761e3cac5832504ed2166b778189251e26a48314797805e1e5c411c4e1162d1e5e29884e1189e35941b18d688077153c4618151131600ec20b86ef0f42116c066403b8002262c46180cf0c6a00ec4fe84ef189d18d658f8c571afe16be23e88c6836f134c4c04193802a064c0db43238dc62c4a0dbc323163e0b545918b1d070206dc56343238646361c16a8d83185a316a191cd0f1afe13a451185ae8327005431a8b231b0611f44fe8c5b00021aa4a868d270aa60de44438889111620943f787db0a9648646c486bb2ce6603cab68ea701f203f41918111019e01ec456857d06760acc5ff819303ae01fc28c94bf0502357c21497d3221a192c20484668c6b208c000802f0d5214cc31a8797163918d61c08d0f0c6a3482411c3810b5e2b1c0db8b1c8b5f0e042998d0f18aa08bca8095090b5e1fb423484791a4247e46ac944d0f9200ba32dcac72c822c8231ac4730d9d11de299847684bb1b1cbcf825d2dd916be1c082bf2f9e256cac480cf0dae07543ba920f04fd161e36f86ed161d11de2399508836f14cc32a86372989035e1b38b9480e30724733401581ae01c400a8c85036e0b5461241b781ae005456c91ef06e231ec64197cf08fa033c463401581ae01c42c3801515d21edc20b84ef15c1005606b80710b0e2ba400a800109d21e2200ac58701ae01c45748aeb02c22bb41ac8ac115d62ba42a787a115ce0ac406686352282192c32d8dad2e2a5e3c0db9207299642e48a2912108ee1a5c00a458781ae01c42c385af144613a42d78a230a62332c3f2c47d0eab541cb5945af8b5e57743aa87b789d200ba3aac41709de30aa2d7cc3123da47bc669832906e2284464b862511ba5e7c01784e11971161e06b858705aa577461996e1185d161e06b807102e2153c66883590b0e0e3c46787a11996033423e864b0cc2481c31a8c3100020d9c511884d0a624b042a983711112325c46c81c92e0e1a3ca97458780e2035c66887b719a5035eb6a807101ae14bc2748a230fc914beb6a8afc81af5b5406b80710a5e0dcc2c384e909de00bc20b95ab1595161e1b9839b2fd914be1b98a2309d2288c298839f85ba60da06bc0712daa035c1b9839f144614c424ac359170e0e5a1cfc0d706e62dda06bcb5701ae0b562748a2281af0dccad58ad480e301c406b8a2305aa0e7c56c8755142a24d456d8aed14621b3a1cfc07101ae0b541cf8a230a620d5c57d885309122c021cfc755142a0d5c5118531073e161c42989ec873f288c5868b55289a23c43df92da85ab035c51180712daa0b542988357190611f4297982906e232244138c7a85ab14c43aa8a1508e6326c2978c9b192a1b3c66740d780e20b5406b839f031a2b021cfc373073e56ac561439f8d760da41b9835730660e5c088883f10820bbc17691f90fde0b0c69796f512621e3c066958b2b0e1bf430d85af0041035e16a8071073e035c4118c2481af11f424a83573052035a24ac6bb0929035e61a91ef118e035c64d439f86e60e7c687852f23de14c46218905005d12563c780cd2dc6561a1cfc6bb06d20dcc29798330a62044401782ef05da43140a8833b073d0b5624a8ae7092a01c416a87e5a42a2b0a16ac6bb06d20dcc568822f0fca1e3c16a47e586ae2d54acf98330e8620fc08895c10fd11b3e376987c892b01c4b6a8c83092a00bc6178585aa021fbc4448531075112564828859185e326c8f7439f82de)))) (q (q (ReplayFast.packedGroup 6 0x3cacc3e88890702247c3f788d919521c1c91797f082c302fc0e1802f02e2122c2a3815109ae4d142ee88f507525a6c4de86d7074e0f2c20587073026196c0b084f3165d102e299891f0eea23a447887ef0f7e0e643d243cb817e070c01781710916151c0a884d7268a177447a83a90dae0e9c795865a874f0e9c0e1802f2d360f2c62d96d518690f2e0b880bf038600bc245854702a2135c9a285dd11ea0ea4b4d83a72a021fdc47186cf2daa22321d4c48b08aa276a1d3cad71c8e2c8a120c63318b1070e29880c503860e9c120859d08e6542461f42418eba076c12043a7818a0e9c68a84c918850e9e1d18c7713f654221d1c47d059f15ac2a941c38a620b3c0e18ad1163a0d8c90a8b0d2a9e2b9a0e1c5312b5a13244ac8ac10386553c56242cf96aa132456b428588e2185a120c0c50b3a30da0edc47d307d070e443889123f21efca2683991645063e83d84c1224504f684b84c1236d02fe16783a7017e2c5c09e88c3189e033c2d78d64827b0e9c05f813d162e00bc62785310eba13a46d8413d859e04f4298898b005d04f61d380bf189e0e9c05f8b170eba359205fc18f074e0b3c0e180bf2bba5b5461540bf9186033c25d801503022b2c48e8ae106e6606c11797ed306620fc05f80b302262094142827f0c96586434d86d7160e26b40ed813c8387063c00a8353074e00bc29881c3159630ac1b9856518cd070e29881c30eba47c465b41c3a42a2b820c7c3a7031e313c1d183a7031e161458b418fad360e9c01785310482063c0e191ef06e213a4aa78d3684830e9c167897104820ea4623881f18cd0ea68f7875d06e234d2120c24115950e9e167845d1186033c1d384ef131618d21d3c45d059e230c0678357079600544c58c4b0fde210427783a725b630c42d78cca874f2ba4176c3732a750b3e1d383a9002a0b3c2ce82ed1ad50b3e1d4801506ba0b3c1d38ae115962cf458b8381303608bc2dc87430a6620fc42098370fc22c1c8fc8469056e0e1c3e495492a450ea6b4d82cf859e0e9c1d480c51ad6167467043a9859e0e9c58b42cf874e0d5c017853107520b3c176837723da0d8c6158c4725b6053c1c3883f306660dc43691f9022211e4071983102de317436b8b47011d0bb663591f119750b3e1d4801506ae0e9c5708a0915962cf4c0d822f05da1d0c41f87e9029e0e1cbe78825059d0ea61d383a9081647b41b1954f188d102e63591ef06e2553c69c43a9874e2cf41b1954f160d0e9e20583a70a660ea462587ed0fde47e444484e10aa613b423483a3005e11cc56e8b1507021f221d4c45d2d3600521d3c0c5074e1fcc3ed84e107960ea401792c31646316c06780b925910ea606283a70fde2224676835d0fda32ac5918c5b1a4e08bc15c83790fd2140c1d4445d89c200ba205c3cb002a58cc62543cb89c20e8a1d3cc4b1602540462143a3ad3600ba1b1c89328990c8606182b9102d0bb659e8b0710562dba172cd892e82349216fc3a3171d083616e8552818b0b3406282ca8387070c190820c85472ed42708bbc8543233439d4241831a2cda108c9e5162108360e18c6e83d326a404741c389c213a4634418f8a9e00bc274901681cf0afca55811f01c305d43c040c58a9e065c062818f01da03844b8838b1cde05340b382ef14ba039cb6f81c3041a086c15589890e75070e15382a10cba08440cc873a81cf0ad4bba40e18d5e22da062c18f018a153c07696a2818b063c0738369038609040708e6f028e05340b381e905465864331865d018a0bb417782c312090a8e737816706d2589cbc882a305be3fdc45680c485bf05340a3838b02e2146422e823f10990a8e1b4854d07160a8c54482ec83d339bc1b4838b056a239c36286b30796233a073c8a9031d038607080e7023e5f6a0e1c2bf029e52ac73797db01c2047a0c7d54f03d2153c065818f2aba5a6cb7d80e502d614647fb81c330120b7c35786c112ca181cc0a42df831e557406580e50a323fdcb7d816b3012070c1d3969b01da0e2c2a787630dea0eec15592b9204509060a883630d45063eb7d818f14ba0ad4a64418f83d255740b582e5029a5becb4d80ed0a9e0b7c3be852d0d7e1abc61d83cd031e109c01082410bf64a9c8114241805e14c439e84a90bba1fe4120846085cb153c3ce424188d2090216fc0cb2aba5a6cb7d80e502d6146416f82ef1c7e1d8a16fd69b005e5bec07681e90a9e1e6c065838b04ea1d8c46e82df074e0aac93184e708150b7eb4d876311ba1ad4364802f0a6255740a680ed03d2153c3cd838b02e2001417282df09ea272c1eb9263254e1fe4559824093975dc4bb197f8938f216439d4965844e1e744b246f5ad3623743b146a3a18a1a8a120c2410aa507a63a4836903d20afc0a794ab2bf64c6c11f81f1023e0bb20f4c1e90d761bd47fb955d0a3226a606580e4931f025c303925d0e76216494b46f583d21aec1b4838b01da55740a3814d056a239a120c8910f7e22243f7888723f21bd4a8082408ec700bc2a78db72ee613a42708377202e47bc634424187322f4a0f4c3690e920e2c2a7879f110a5a6c12080cb01da557407285191fee5aec36286b306860f3415581e915021c2c3b1818e854b41fc261914684830ad41b4838b0a9e03b4aae96fb2992051c0a6816b068608fc12083a711ce006cbb489cb20c61acc1e682a529a6) (q (ReplayFast.packedGroup 6 0x14ac95d86b90c0618f40b48e39054211ac30b439f8d361384142859d166d0026029869b09ce0dac1cf852b00fa4aec35c86030c7a05a471c873b0542261c0048d58873f1a6c270859d162d0b3e34d84e902a60a8c1bb8533073d0a8e34d84e9059d054e34d815309c213a429882a3002a014c24a83a309ea043422e852b0d72145eb7d84b288bb14c405b86cf08ba35ac6da837112b9125605b8d4f1b0e5b1c5ac41538a6206040a942a38d360a8c29880152a9e0e8e05b8aa907462f2a151c1810a6a054e151835b02a50e860128e3883e307c435c83a12575117605b84e11a710b2e05b8d5114a235320d7d7411605054e05b8b23155227b428b401585961bd416581af02a6005456e8a310c2d0b2e0d780b7199e02dc0d78153002a014c5118aed0a620e8a0d7c1af02a600542ce82ca835f117416583810a6612540d744ef80a6208c511445d8596014c51184e90a66054c00a81af0bbe1ad41a9885306c62c34be780e901c6138459b86b905b604dcbed81a9008a12d2151c0b705450b2e0a98015059a014c51185310596117451185310d91117623989a2859702dc0298a230a62054c00a82a3964602dcc07845d12f9054e0a982cb016e2f2c27786f705460b2c0a9869f177a02dc5e584ef08e62dec1c0987d0dda2e441e8859d17091bde4b38bc88547054c34f82a3059702dc277869f30a656b444487ef21fe0b2a277c153016e2aa455189591529054e277815286bf02dc23b8db482a7054c4bb835f0deb1674165435f859614d405b83a3199d0bb605b8b0106be2d520a9c69f03a214d405b82ed15da2b9cad68153110d0bb617681ae8d9f02dc2708b3c85db1a7c0e885350d92256457d8153107e0bb2364c0b7160227b44d146b5816e2d644ac8b508bbf02dc5ad895916a506be05b81ae8ad75edc54d420d961a5acc69040bd855a02f205bc20d0ad602dc06240e784720d9c155927b0bbe3ccc291884c81c30d9c07080e7057e399ca558b3e841b1ad4106869f005e14c43648afb08e61d52364c6c90d6916be4bc85ae8d931a7c527802e8d6b083435a8b7f0ad6594402946b583024a822b5c2cb041b4a843648053144614c4b28820d0d6a0c940298a230a622b9c1b9856b0aa61f3c4d746b5841a014c511853106bd0836029820d0912060435a8b532daa298a35ac053144614c41a9820d0912594435a83730fca2baa364c05314461b24298835f0d7d1b26029820d0912288c2988d8107462c8235fc32516391ad62b287c115d51a8e1af8b20841b1a8c167869f005e270c10642cf8d3e00bc29882cf163d11de23b80528d471edc34fc00100a5083629884e904191a6e51180528d2b175418c432386462d62331c1690e7912c60b7812b096119868f3897c8cbb2cdc4848b0c8cb71bfc39e464f86a6523a0a2c2a9067613cc19886ff028a1a544b786b70ed51936199985a8c6b1abc37345b986fe2d12269c4d31b0e1b8c69340cd8a9a033434f87a08b6f35942708d6e8b6757bc69045afab5a2e122c2cd8913e6360a2b5c35d257911c6238987c8a43385c2c0451786a621520e7c36b0a56073c290836b0a2d06de3b881b68a5b506c515451586e60a02269c4bb09a5068e28a81a2897b11d425e451982e6193227ac171121913ce37c8a46855f0b2c640410d821a0aba277c2cd059513b6497926689930d0c2d944a982e223920d1c50d034502f61b380bc807b1e4401e41b9807206e223cca8f217d1176239950688ab03ac3b643cb88fa541a1d3ca270fd90e9631d8a5a86ab055c3da42db82920b6a167c473059d014e02992a085bb0ae4bab95ee84870c1c3819364846b27ac1d441cb810612ca0b0c7ed02a747f48fc883d2f4104260968173279102fe0a98385168e006a04ac0bb2a89014e05f854f018a058404a82b10196014c08486470f42070e8a08fbf01763892084c1c3017e042402982dd11f21eda0e1c10900a60b740b088c30f6d014e05f810908d6153c0628161012a11a4158838f00a603a407181370386191c88884731c49070e3c786b90afe193c13b40538196025415897cf2d4639bc78d88b102ce5ed40298519298e0cd44dc86471c4a4442084c54f018a02fc0b08095056204240e181cb0f425af406641cb8a9a1d2c0b8854f0a5623e40178235088e072c41c423581960e9a0e5c0e901c604dc24180932fb5070e0848161118600bc29884e90aa622244e198388213058405f8109029e2d84a5097cf03520244093816e821302fc0b0854f018a02541588901005e14c406581c3021208d41e541098a9e031405f8161012a24040178531056204240e188b10c8e032c24181cb046b033c07480e30316388c09b96e883975a8c7378fff02ce5ed402985190396531c1a18243046a1cbc1d28198846b5864b9b86610dce23342bb85b680a70eec25a944300a5070e2a988890fde070c3d241098f1e08d204ac0952702199c93880ed2df6553caae80cb021205340a380e500360d54bc887a1077e56a4a5c43bf8a560eec25a84b1004a0f5cbb84355871e1d2c0b8878f06aa1bdc37e836d096a0efc27a440b898641ea1e5d6a31e350e9e7da84e907350e961dc84b486ab0d541d2961886ab0e9452141c3818a0d5449a92be82c30e9c0e180bf02e200bc2a381510916135c9a285dd11ea5a6c1d4801502c211cc36b85330aa6) (ReplayFast.packedGroup 6 0xb2e165920a86930e0c29d88a311d21fecad381850dae299a173c001032a342a131cce701be2bea112c1290d8e12ca110c53b0ead06fe0df82210402421c260915a844343c4260906e837f3e8c85e415f8e761e62045c15f0116351c075415f896e057c15681e5037e09b49f285a3012208920afc08b02be098c15681e50ae208820afc2ad096e022c0f2823901465d64b6993012f8610e40df93e50b460892086cba3164211a41738d730716357400f8d81073e0e8c6c482e50796033c05d810d01162ff403f80fd0fae1f7c1a4815e879738cca2d87fb0dae1fbc1c28b21168e56cc87f8c5901c233aa1cfcba30a722c8425e8ca8871700042408d7a85cf00046bd82e709023572173c00117460e2c1e5823907c635ec29e8b2101760e8c6c4839f0aba10ac6b4848b122e1fb4ab690ff1d4e0d44675811105ce61141388e27276910ae59080bb07160f8c24c87b32802506c1e092b30b6216047d48fe51f2e0b4c67543cb974636042348ca900022c846bd80bb097a22bc28087d90fde2194753843d02220eb41d78d690a4e544a1d1d271073f00042b08d7a8717316459080b9021b00046bd80cb0c8e04342b08fe2802f005c2148e2e86f7168c9f24349800235ec0ca8ba323fa38cc06797a1025e14fc8fc853b07061d0c48b87770eea35cc32586d7098a48e4283842108c6119c24092b8864b14a43ca856283eb1d343a7802083cf18043038793148a0c940f384811b4209dc49c850b06760cc419e836f071e211c1bd834903ea2c8454d878905662c74581856b0b7214e44fe81390ff62bc45168ac683eb0d241bd86070c021e4c240827706de24e40f38a450bf60c940fa82b32caa2c445308b0c8693120449c81e70c0e2ae455e834915610dee3008793090209dc1c7893903ce0c945228aeb15ce2b6c54a8add0c660deca9b435fac92433a1adc1d708ea439a144c5390979079e30083250c0e0acc3c9854109021c7c28681e710d2103422f41e78e3e142c30083250c0e0acc52287930a8209dc423838f005e0a2485182a503ce06643c1840d23bd0d2630083250c0e572c47187bf25322aaa192c793064a0d2206bc52901ad0d261c69426864b2624a75432382d2331a16ec06d07c108ce2d4821d0c19077616e98710ff61ff4119811711b220d40ee8752863f11b446442f38d7250ecabd42edac82485466842d58dc648b2167c5a320d50b2e4558a4a85831dec21586e485570aac5c1869717110aae34c89dc85470a8c979917685471a3c39392f322f10a862dd8ee0850b03d47fe425ba21e44241fa8001221e442481b8881093a49a2127c24f182e1a645f1424f8d2e1a745f4420d800233946bd951b1aed07c61a48bcc83b71cac887415f89c635a20a9c6fb137d04366c0863718b1035e3ca8652818b00040af40b780021722043c3e3010d00562c38322801300040138b1a8003035c05b83770d360d5cbb780d7016e054c0ed8009018a005411c800125420e2c08682c10419054e05b835701ae0ddc34d976f01ae02dc1bb80090d36031400a823900024a841c5810d0a621d7c58640b781ae054c2a780b70ea21e744b38009018a005411c800125420e2c086869b06ce02dc581944d09d20bcc58f8b95162d054e06b8009018a005411c800125420e2c086869b02a607c46c082a11a4907c60a980d70012031400a823900024a841c5810d02e21a6c29884730aa6221c44491f90fde5134753956d02220c7c27492af30fa03b4aae8d230c961b5c0a686bb05561cecb398c7305dd054e06b8009018a005411c800125420e2c086869b163a2c0c1be86ed08e1035e004869b0a62031400080b70a9e054c3a8879d03e20d64127825b06e21594274835f01ae375212dc1530012031400a875103e208e400092a10716043434d85310595093e00480c500021a6c05b84e109d22cf406b8b5883e3054c3a8869b0a6202dc2c2415382a61a6c29880b703e227ec3aa41f1816e054c0f8837106ae1a6c29889ed257d07c60a98009018a005411c800125420e2c086869b0a6202dc58987e51a99054e00480c5002a08e400092a10716043434d853106ce02dc2a78d891646360c3a484f508fa59e4c0785531112222c3f787db1d4e04440a986bb2ce615f417781a701fa01ec0b7814d2efe096ca6184c90a1a1a4a0a9c009018a02dc000854f1b4e36da086c3670d5257ec0a7895b1c065d6a029c7490a320382004c24f0012259c14240098012093c14281f10d3614c4086800908e6154c44391f900a651340a94285849e1a6c298800915e22bec1bb875e849f1a6c2988009016e2c0468a83cb050907c668981db19d5014e34d853100a600540f8954f001216bc5bf41f186d600541c291f904720024ad3986306b6093c36b81f119d10a1605b8b012d6633b2086c10d001211dc57a8ce103b633fa0a9ccd715de076c66e410d801202dc23b8d04801304342ce8009021a054c34d8531002a153c14295b905450a1635186be82a71674590828516a504361ae869b0a620024086832500121a6c298835d05da043605b82d516b500260048153021a1a6c2ce82a386c60a14586410d8546054c004801500a61a6c00082cf0a561ae41cf84f5021a145a1cfc59d16065d0454d42cf8d36138468d84ef0b6e0a861be86ed08fa61f2004c15300a60dac1678009073e))) (q (ReplayFast.packedGroup 6 0x6c494f846f13490c9e37696b8863b0264b4783df08bd00660b780190da6089c7ac820c806f4acc01b83c285e30bc48a583fb22990bc61fa83f322cd06960ca898b2d361a8c1ab86b5087a28240a88547005219541cb883f108247e441287ef0ee605f40bd86d7015e04449a284db034a05bc30b926f0d7e046c74a8e810a6a146415982190afa0bc435d84c8841b13bc27a850709d2312c914864e83131a8c0c485170c2a154a0c4c0c50a66594423e85471186062c4c5854f004e1e8447c85bb1212312caf386930fda0cac15b83270e26209418e40098d260024b868188801300242b2809724b90626351847d09de0acc1ad40098d4611ec00483f522950026351847b001200bc23e86150a2e1cbc238848909c616ec0c4820c8e5f513432a923e80131a8c23e86150a2e0024062898b02a214cc000847106ba0dac32a80bb08ea1d5487f8f090fe618943dd872f0cf210042b2472f9bba56d4285872f0edd185630a89fd08f91856351969b005e553c34986152cb611c230ad54f2d36002435188830172091436493810196589cbc886370c8a3f22134c36704da1d1c134418786ca18540c3476d8a7e0c922dec9530b791abe33a84370cf10bc61b396a92a6e1a3c17841878a761d0c0c345a98b52182cb6e861085d745ac175917d0ce245d2175d16b05d619bc8b942eb8cda45aa161c36705861abc17546c1a17e4404b028f408d531aa41fe83fb07d63dba13bc79304ed1aa6550840107de46ba0a0c38902811a9687c820122ed198e19896c08cbb14a454646158a7651b22e1d14f22d210d47e44597a8025eac1e144f388da18cc0bb43a185463d645fd43538742008214ac1e5070a5e8414a8e32839b28940b38a8683931e5487040db86ee538a014c0291546065435440498e960724bea8a5e805300a43548b1d06a6036c5aa853b00922d44c328a130d4a0cbc0e8812f0dae227c59b40498d5201245a9879500922d4c58e81cd166e01f44888ad0839b2c740e6802884f7194c30185790e0a1a5433140db80521aa43a5854101b607442cb8b510f261bfc154833f04f613cc5a9882f166e149c9f8934525222922279c6a90f260aa4198833b0a5213cc2e192668b2f036c0e88b1d06ea00a4354890716a61e4496380130cb9036e3548b1d06ea00a406d8b51120e21ec5a98b0d014209ee56889111639036e3548029148a21445864029963a00a45aa838304f62d441318933156a2c34bfe86a5107e1b5c36f91fd23f2074471997ed2dfe1a4401a809d01b62b9a014cb1d00521aa41318b1d06ea165c13d8b510a521e441b492670d8e1acc59b84e503a2170cad58ad08b871aa43c8813f130d165e58e86a904c60be4014c02916a50be62948d9485bf14a46c9427b84c61aa4414804916a508de3609872823b507c53986ff0e7a1ce42d286e680932c74014c36512660dd41cb96a92a6e20fc420859723fa47e43f795b129da00d40148b550a761dd4a6697a11c66170c33e861500ba03fc04e896c80530dd41b28029072e21043f7883f23fa01243548933046e074429c95ef2da20614586811d148a56045a8423786ca0e5c42096a90d1e1aa44518b372b0255e45a8402986ea01243a886a9105e241c59b8b5100522d542a094bd161a0e64428884111461e22024c6a900922d543c98b51163a246c1ba8365126656041cb8b37107e210445191fd0fde0744b0181358a721e5a024c36512660e0c58e8029166e20bc13183972a6e20fc42082df23fa47e43f78b0d2f4238cca6695b129da04c409a82f90092027430a803504f608da014cb1d070614ec354852706ca1d041cb953710821fbc53695b1090a00a2269c1592f7a006a0dbc1b709a635d23b1c8c512d5061e31981868ebf065454942df857e20fc16f8840852b033c09794ef06260ccc14a876c8ebb1a5cb124221890208823abc1572b6905de9028e0481fb03f48f281768eab11d485b456d86fe03642b6966a85570aac0f84703868e1bf600282e88df71aa431984c8816f02dc29981970a0a033c35197050aa51a9e37a86a2830f0d94ae586a72afa235c01a91fd033e061450181868bb3122c4e2458b8f9a556227cc2c326710f1e2098045078d06ee24f81bb101a13e21cec49f10110b9e1fa888124b213da131c26305ce2e12009c48b0a521d2429e8785125a056c292861d00261b942c58da30bb24fc2000c0010739040e00081028047000401140618002018237bc0011c51154600085508deb000444d40278002009a376c0012c5d1b3e00093888d93000493646bf80022c2a35ac00115c91aa60008b488d47000458d44f7800213da27cc00109f113f600084fc88ff000423f44ff800213fa34fc00119251a6e0008d2a8d27000468f461780022cd22efc001176517260008d328b7700046b145b9800232d22dbc0011b5516be0008dae8b3b00046b6458780022ea22c2c0011af515960008d568aa700046bb454f800235e229ac00115f114ce0008ce48a630004688451980022b3a28bc00118a5141e0008be489eb00045f744ef80022fda274c0011821139e0008ab689c300045a544c980022d3224ac001198511f60008ca288ef0004662447380023502238c0011af911ae0008dd088bb00046e7443d80022d3a215c00119910f2e0008d98874700046cb439f80022ca21c5c001195d) (q (ReplayFast.packedGroup 6 0x12544ad81c78dae036a0d3c1470c2e02ac0a786a30a0a033c0e381a70d69071e05581bf81da14120d3c373045e606c41f8841104a1fbc13f8c4b03aa600429a4147848a02ac35181470732053441f88410a0a209406780ed0d6a0ac47468a1c829b0d0c05541478156053c1c386a306ae0f444ad975b0dae07540a3849d0879051e26480ab0d46141407680cf29be1ad2055c6a308e602ac0c68518815711cc35180cd09c21afc1cc88410fde20fc0558147029a0cf406786e309d60e7c27286172d0a5f6c04b809309ce069c69486b4829b5fcc351414786ce1a8c06684e10d7e0e6441f883108ee0e3c3a5837102e2230c73781d1025e05340b381470dc60c0415b834f05d2071c18140ab8d46033427086bf073220fc41884770a6a02ac4618e6f05aa0742055c6a309c21afc1b88535120e13241b589090c2e14ac1cc88430f72210441687ef0a9a05c40c584a905fe075405581d109d60e7c258868f0ede478c08882d32fb660ec25a8097050e139c86496272f22183c0f081be896323ec1d481111216139a055c36b0a5605c426f87090e1e1bbc245897f130e01cc055876f026e1b0c25844a98dae1b8c9a2802e88ef1a8c1ab80cd09510d0e0a7843d092a14d43518357019a138403098650686036a0f8d73d08ed033606686bf09d2065c35181f106ae10f43518b43067907c635f86a306e212240f884c8819b1a8c0cb80cd06ae553c2398827087a125427a40cd8d460d5c0cb80cd087a1a8c24a84ef08e513d642986b489df214caa786b4819b1324351819712e21c0428280cd0d6a331c067864b14e113a627484ef0d6913a60cb84e909ea1324413843d092a11cc28c836110a61a8a27ac51909ea1ad42398a590d4513d628c847309d2065c07686a30a0a260421e44efab7213a635f84e906e21a8a274c6bf08e614640cb84e9087a1a8cc0c883f001247e4a2681d089d31a8ca4684c90f1e27f493886b486b3312c923893683e31a8c3a886fb2a6d040e0818359032a07c21accd1713060d641ba839710821fbc0be80bb15f910ae131842b1ba61a846d844d386ba0d5c29944a98d4610f437b849d81b6125629b847780120742239c02908ee11ccb63855288ef065caa78029092a5b542a9415982b21eb400d446b898241d222fc5530c2a145cb2886a308e200242ce845f2a9e1fb47c6869288bf031487f853288bb00240cb43819baa36fc6a4424f849e0e0461144398ae61f8a215c6990d3a36ca1d4c5eb0e590e5689c866d22750e063a8824f182a1a845f3435b86b618cc5ed435b97b218ec60f4343805e1b5c7de433d801200ba195c02505cd0c9e173884885e3171c9e342e794de013cc3942afadc23572125c3c1118a2fb211ac527216508366ad8209a9ca357a0d2c1a508fa0e0423841a586ee0dcc215418983da261c21c4151855e312c2dc40618d46185c104811b0a6900260ca800880331274173400983120024353820d034a0184b4d8019055e5b5429a4019834a4b2c1b7806103120024b4d81510a8e05c400c845d0496241c245946b08d627ac1ee83a880330694965836f2f9e0024b4d8019046a11dc34f89090b7108d61ab8395046a21044ff85c8846b0d5c1ca883f1082565c3f782f080330694be78189001200640a88547268a51ac1ee81010a2612d20d2d7cf001201840c4969b02a2151c0b8847d08e214cc2a781a50d2651ac1ee823524f21612106c18900125a6c10686f50d690bc662585b6841b0dcc1ab8061001205440b8839510821fbc46c96d509c214d49178c4b0419092e1ab842b0a621a342d74209adfe10f2030c061018a1a8c10492c30b225502104d69b0dda01840c4800902a21bdc4d38189087a0184862801902a24b2c19e8d9d107e47e43b997ed0c9602bc36d94c707be56ac00d97e70a3101860c480092d360184be780c50d461ad4270843d0d7e367441f91f921da00a2030c07b218a0024b4d80e30352023c04882cd018a008c03086a30d6a13841cc85ef108a206410481d503ae278435f4189ad3605441c78e6f139a23dc0c480cf0dae0bc406290c50b221ad435f824b02de0d5c0488b1900c10bc60b88151001239bc4e681892d361bb4b5b84e10d7e14d44838909041b13244eb8616834b14cc34985bb1212153a00cc00902a2020400c83d51bba136c285851d092212a4be788c324861b6a00cc00902a202042a380192f9e230c1e193450c260f1200cc15101c600642ec80368033054404081a90926612c1ee8a7700120654b4d816d1f32536c7d3833306861c6409581890b5a16d41e188f9260209c419384c92c821462004d69b02a205c44c58899032a06940628001065608d400489f105660834871801920ca42c460081ff08ca3d1a00cd69b001206540d280c502e2054444c898b000208d41598749004e151c25d82f106b60064084816f04b61ccc4f1435b8852117a178c0270a1625bc6ee873306b6120c178445f8a363774bf2848314f90066007969b00120acc0d281512fca5d52004c1512d3606540d280c5065600640b888991316000411a8037001108d62458234801306540a8969b034a0314195801909060c9c0048552803326f404b86070d0a506400c432b834a262c0ca81512d360e1c96187072bfe617432880e301d21134269808101220cac1adc5650796494cb5c432b8972) (ReplayFast.packedGroup 6 0x240c011407d875e008e03e8b1500fa008c1578d58804701f42b280231abe1e4404a888519be0d7458a8195002655b45cb8d550fda14e48fe967b0355025603e8d5300fa15940118d5f0f2205141a7809519be55c4313409580fa008c6af890909ca058c9638d5480671894abf4023816601f40768d5d012a00cc0118b96812b01f42b28033039a0252019c07d0aca00cc0ca8b96816701f40ca8564806701f46a98b150aca14ec0598d550a7a00cc1a780d11aba1a5c00f944f105e561446b8cdf189a47f48fc95af2bfa512c28f833d1939034603e8033069e2c546ac973f193a1dc40598d55070614ec6a989e901fa54044a28c4b1d4e04646268111022a16040298163041a5d4c3ba80d501a2277c47588ef10161ee440082fd2f422fc40d980bd037a40b486940fd80fa2c546ac973f193a1dc42b2853d13d21fb43f891f92b5e23cc43895a709960aec104869119bd00ce03e80b31aaa2c546a989e90aca03b46ae87950a5220a43b68cdf128a3564234835d02361fb43f991fd10ce57f4bd08e33193a04bc02e80d1113202ec06b8c4d0c6e15a407e844117e200cc14a87a90262058a076c07d162a01f4b708d58816701f46a980b302c612ec58a8565035a04bc07688e90ff657f464e81bf069e569c36b90d519be025426e41bf91d2618a076c07d1aa602cc0b18b150fde54044a28c4d01da0d3c36f923d28b6357406c8053193903b603e87ef128a0d9c15f80ed0ac906b603e8d530166058c58a85652f421fec3f79501128a139462682bf069e0d9c076c82928ce3572059c07d162a06042b2972509ca337c1a7882905d2357203ec07d05fe06b41b980b306ae0e5c42087ef03e102ce0d696d507220d0c1a781bf127211a40d6837306ae0e5c42287bb0bca2104416883f104a1e442a0891501da058c1c48d8b0142189c3258ac915e619e433b822f264a28a405982490bce18ac395851500be0af2076c1ad06e60e440768357072e21143dd8343069e06fc49c84690f2214a41cf8af306d2221416f86b324ce2c9431284e50cee00bc3258da9130e0aa21cfc343069e06fc3c88909164a06540098a9d10ee00ba1a1c1bf0f2205120d6c0ed068606b45ba4391805203b4b6a8cb0826b0e5c41f8741033e1f5442087ef23fa04d4b6840ed876601f407681bf032a2ec2076c39101da2eac54e839f11062eba1cfc0b1037d03b607681be87230d0c03e81bf0722318c1cf80b118c10e7e1cf8c5e872306fc1d1838d08760e441a183b317565b845d743b381be0e421d1c07d05fd0e4603e8b31037e02c41ab834307222104a968a9c87230e44597439f90fe2daa1c8c8d92c2600a2076d2712aba03b433393810ac252e203ed69500fa00a219ed21f02c501f61bb96b900fa16f454e407d86ee06fcb4a8a61165e01f41a78399107e47e4a3b833c871761cc1ee8024868706540dfc39f2d720dc41bb837306ea058c1e5838b037e161a118c73904621cf215dd1fd1c665e8402e91f902361a7429d83832b5e295c3ba8485084a108c36e86d909460ecc15d91fa80470e443b8834f0046058c37097412b4e00bc477853d09162004bd0812f113e135c30985dd02020c9a011c34f0722008c1af883f06860e6458a434381b2516c36b86df005e055c44f4023804632740d6c0df15bd008e011801f070a06b41a180df19be0384626434385ea2b241a18af2835b0d3c1c8835f107e06b4b348b14835b0e441a781ad06bf14ec1c191fd23f25e843ba9863025e0d7a1c8c7710dea0e7a011d7e910820e4401196690ac90e46bf487fb2f4204bc474853b07060d3cc31877506bf1b5c44f802e869f2cb46ad834f01be2eb21a7c19507450d0e0b18385003e0386b3c80e0812b01f40ca8d59172e14ec294879510522c5466f8d5521fe12f404a87ed193a5c948fe81632f420a540978bf104f615a4626409586ba1e540a285290a720bfc3a183432af652641798625090a0b5404a846900fa35644f48c4d162a4c842b495b3118e1d5421287ed01aa43a401891fd0f5204ccbd043439aa601f61bb83570f2a1c8c3a8834f00fa4f441bb96b923c64c7c1a1434f86ee0d5c04a91ea86872cbc579882916590bfe1e581951abe2ec406f8b3085d30d7c5cb42d58a1661da15bc53d12a9069e1e088c5034d0aa658a8ac905a22b7a143c575125107c6ab68b2f039f298401441aba4e232720a2c829148a058c0ca814524e231fc5ba8c9d07322144420802f0fde004c6258cac828b06ac4148263028a35620d5c1950a8206acab88b97162a1e2c21d82a90c9631342b6802e83570654414814515e6216c5c04145832a29140b1864f10821fbc6258145153a2c9442881cd005d051652281630c9e21043f78c4b107e47f41bc81952bb606ac42880d9028a00ba0d5cba729322daa0a2ce0d0289058e68c869b02c606545c641a78d6e25820b1c3752d722c120a6c3c5269a0f0a0a3c38d295d033606c9704815703140244071804e0122030c1ab040d01260cb80ab009206fc05586a306ae0334270843d092a036c36b86df005e058c7f5814c80931a8c35a837300c214640558357019a0e4441f884123f21fbc0a3804900e2073c30b407186ae312c0bd8535022201c20a3c4e103e210f2024c6a309c2132448396a929da14d43478111009101860a380ab0d460d5c0d3843d00c2))))) (q (q (q (ReplayFast.packedGroup 6 0xfcc15383fc88031a04a0943fd9ee60a5c8de43fb965654021a1c2a705323d2219ec34305be0cf2150d13d2076450c1509120810f229c04343f98a7a47f45078e32827b04f426184bf212101a603480d087ef3c4c14b8fd687eb3e0416f8f6a87e73e0414f8f7287df3f3c16f8fd687db14fc1f593b127b50fae98192ea87cf1a2438b417f82fe11021e5cf73097e3e221c0c38107961b7c6a643e587ca0aec08e8f4887cb3d34011911c81db01141e2805b0ade03b21f1c5bf0e560c0c7c982f085f3126cace925905f10f4e1af883e87971b8c1c043c7a3b2474433791dc815b0f5405643b597320f1c5dc85df176a0ed45dd818d075e2db41b7843a878f2a7cb5987f711c6584c5da43b78c6e0eca1dac377075d03861c280e0876704c4141867a8763153c2ce947708e10c8602687c32ab5048609084e5005d04860248791076214a42a081211b46509c19892670b5624e422584d50d061b9a090c0490f224b1c58183b10a52126439186810766048493386c506d62bc41908ac687671a0438780490eca261c44b8ac7005227f456e43b180921e4429482090ed62bc41b58ac709ca00bc963832116050ebeb5c8a9e87470dac4c395c8873f01140a64395808a0dcc1e1439187220a7414c919c8723465408e91b486e7149c1db4353823a468a1a7cf9b09823eca1a1d11f0532449219ec29f22350c7e1f185f086230f8c2f9430b87c613da181c3e309f90bfe1f1847e85f30f8c27f42f187c60f4a176c3e30bed008e1fb802285d317b401142e387f2008a16fc3f5004501fe03f802285af11bc01142c989e2008a163c47b00450af61d8802285770ff401142af89d6008a154c4e300450a9e1f78022853f0fb4011429d87d6008a14dc3e700450a661f28022852f1004011429587f6008a142c5ef00450a0e2f48022811302241bd4159870e0562133c0bb16410996a0d876280271e4400942258a5608920d1c523034506ae29581aa80bf017c178425981fa281212bc4cf0d0d08c619c8702845f169c1e3420985f202aa0fdc6270155074e07e9834825720a4055412383ea13ea08ec3f30045033608e845d12a20cfc3a586ff14e6253c11a812b076a048c0e987930c96393453c865b0bc6079c01180cd09e633aa066c35d063e2e8c65480cd1641074e6b28263105e3602091c12b076a11744a8836f0246062eb5c8028825711743c9957882471a3c22e8951067e1d2c37f8a73129e08d43c98a7b06de291408e854502d6196c11881e70b4a157401183c12d525bcc57f8b3b2bf22c4208ec0ab0f260472090d26705ae1d9a087c6f910d5032626084bf20f902b624092811b4101e62e88e3680eb41e42619128800f0324937818b02420144aaf928f080601d42f08079143e16d4024853f000e4a5c0df84630a36187401082c70852006c056930b061a17d412c81d2815b0b1c2da8051252e26fc2cd84ad03a63e641858258800f0484024853f0b6a01441e480052abe4a3c2018563019249bc0c580070bc201e450f9297021e048c310861f2a324a8c247801b015a02bc0fd812b10f206720fdc257019504ae01496610546350c5ab4123804212349e2410f8c361ba46d28353091a4ed2064c18b02420014028955f251e100c2da9297019201241e4853f15150326028928f080604841048a1f009214fc08782670191043e0c5978d0242012429f85b500a20f24002955f251e100c03a818b04124a5c00381e50bc204ac03c8a1f0036123c292861d00425be416481d104ca0cc41b781fb071a048c0e98137021e12cc09785930aee08bcaf687fb0ffa491441a8b1116b60b94a938afe84cb49ec15392fd066a048a104c0050b6a014450f955f00ea4a3c090820902560a0c14283c90a7e09940b7829508a2042214ad55f025605bc29f84510955099600285b500a2287caaf8075251e001c09081e504120a141e4819500f20992142c12100910a0e00285b500a2557c0958007251e048450f807503ca082414e829905c605bcaaf807900920f240ca826587aa115c228828302c908be54d8aa5152e2a9c4d989068413100c0dfc029036744c410483948317506400280512abe06fc0d985b5025605bc00285b500a2557c2f0928f037e04842018079143e062c22c8297091a122c252848f0042116c0b2964d124a0c4418282650e760a8c43c8ad305da2c7a0dfc1210a4e0122090c00500a2557c94784030b6a04ac03a81bf1e364a5c0908285275e1162090c22f00f201442da9297000a557c2f0812b251e100c03a81bf1e36048493782db06061234253802108b605bcb26826506090486aaf829f124a0a140b7812101d50a160c584590a4e065a117c5b500a24a5c002955f02564a3c2018075037e3c6c50f92fd2a4a03141e4853f0ac608bc14f97ff02522494259422f845e49bc98583d1253a116c3c68798845f0a6c185926e841b425426191c6837f014498081be841344c43378671227d07c68008f4f01ea44b20dfc0512abe01d42da812b251e100c88682851e8d06ce25384588113173c044836b130e1a0c3b541b1804613549258902835b4a8c49541ab8d6258320b1c1b1083e008a0a2c0230c2206c2098c46d0045046621b9698822b29bc3ac8a4881fb14a405540ed80da110c11a83e0802b00540e840d1883a1aa401140b38b863f042198fc4812b) (q (ReplayFast.packedGroup 6 0x19342cb40a388ba057416a804102061e540518099078605120c4c297052a3d32051c15708ba057416a81030f2a07dc28580410a3a146c2a181090926006c248816f0486028c05483c305360dac10c826f0312274210cc36b2ac2086418c82710e2a261a14dc0eb0562038a121c45d05aa1e443ca851b0082150c0ab971108c6132ca7783190c9a090cb99940b0339040e0ae850b0082147428d85430212055c081985d09721c1c0b79561216a1cec46d80e28207055c0fb80410c920574285851d0a36150c08483c302061dfc1c884cb05461baa081c163008219240ab829b0e26266c16b82a326a642fc197946502050a6e22e879905a905760ab88f505360574191c17502e6006a14dc45d0a86055c26c87070082158c07e829b06450cbe8e282df23390c8e2a185630a520b1632482c50efe0b5c8b842c5a3ae0a548e7429b8a86055c26c87070349057622e854302ae1364383892311ea01042af801f09a20f0c214801b02ba05b40d2846e808311740ab82db091623d400f8041003605d421482348083117429381570916049c020816e84ff110c268955f0109093e12782e9085507de308847b03ed08b68bd829f22c907ee1fa8297004646920fbc1a50d2a18220f9c2bb053a04747b141eda2b608bc8a441c786ea298455e41a58c2211ec92541a3a906058a0c3c1871de60a5c6f9418785760a546fb4171834613420b4c2bf003e05a42cb820f0a7a055caa0949b1cce5da42b093532eb60c6419f870d00424e8c02180fd084e0c742688219067905a607e853d02ae04a424584b328d6550446d940e82a30e0c0c3414390a2074209ac04915a604d40e88ac702a20d5c0a18acb02d22b5c3c88ad52c9e514a0b4c169152614ec55a832f158a2b0c0b88ac110a600a20b8c169152614ec0e3869082872b4c09a81d1158e01241ab814315ae05c420b8ac32cd220fc1af8009152505c609a81d1158e01241ab814315ae2b541a4875e82870124009814315aa2b14451966c82a3012409a81d102e22b2c563815115aa5d1c0ca8a930692228c56b8841258e523c562417195a62b1c0a88ad5026a07443ae8ad7258e2b141b8958082a304d40e88ad302a22b2c0248ac702e22b5c9638ac512122b0c1b488971b7105c60248195152605662de802882a32b1c0248885158606540098a9315ae0f4cb344135958e2b4c0a88ad52e8e05a4549837509ca04d20a8c15115862b4c024836902b22b143798e5315ad05a60ca804882b305445618877152605641b18ad682b30e3c0fd415195a601240ca8a9306ea241cc328ad515ae14a42a087910ac61204157414fa2f6455c14d916481f70f34ba840e381c6047416f912c81c7447414a911e816f286c0b14071816e012403896b708e101c60718071015614cc1ae80492ada1fb48fc954f034a00241d840e3ad2a0122038d54f08e6038c5cd8049000201c49eb852b01f603a40d296b881f7180c1b5876f0c7a261c19181692ef903a630a851681c711cc0388049070e053c05580b70dea1e7400497cf2a9e038c074802f019e054407d815906660dac32681f305621ccc11592fd04fd056611681ed070e11cc024814f015602dc37a954f2f9e038c07480cf00e20024017815101f61e743a497cd029e05bc2a58469058e056492e860701020344229810882b303a4071954f00120e1c0a78dbb02e207cc0fb82c5198e056424b873308b20d0207dc07b01f60b1c04b808f058a07ca0a8c1a509a61f5c3ec87db23f21fbc4228151072e5c74238422d88e6012405597cf01d2038c05b86f500e2134c0a7822d198e0564399808104fe01ec3aa427f82c6257c241422d80e2012405580b70f3a1d6c0f6954f034a5f3c06780e900121d2437a84d3029e05c40fb827f07c2025c303822c84ff07b4aa7804901565f3c03880b70f3a1d6c0d280cf0e921bd4269814f02e2138494f93ed045b075439d816f112a0444116817b0fda1fbc412884104fe0e5c23e44e18092002401797cf01c6053cbf280bb069d07b6004802f2a9e012405b86f5029e15bc2bc8705064607b42f082b300e9036e29b80da89bf4a5c0b1420785a6081a26ec6a5218d0326308847b20d501d60648074863f4a2418f44c9a242008c7a8447b8c0a11ec2d391572232087c258c0231ec112a6948984889475b8406f8d68893b032c53a447b88f6169c30284a309061272251c47b0b4e18142b0849d893a087c886449da296008c7ab449b89360a9c011919689373dcc14c8f6a892b12547b282a72321125601182991ed911ee23d860508ff0b5c014447b8c0a04c2104c6c7041111de26a873301a111be2b0816288db1e54abd445f9afe18dc62b445782ea006a1f2c419137603421c0d419080a089a150d1c1053e46c208cc381117102ce2e18119016506ce0d991a105763daa0d9c11d00463df207ec50b02ae142405584d90e0e149c01b80fd057e15740d9816314420a840a295a327fe0ac2150c0ab0a4e055c2ae803703660f9212dd29f2b6d06ce055855d0abe03f429381570a16142426c8707006e135c15f816d2b8e0cc419a8367302e032c9a982ef14424d2c86285110a1e12ec0d9809127c2096a0d9c06d0a1a142400d831d2ac2531c0fe845b03660a8221ec70712dd02de05b96b70091109623e845f032d108e068800702c50ff6068856107e7) (ReplayFast.packedGroup 6 0x33ac03e8237094511c613f8325032a18942388028806b00d45344471819a11bc5538b5b0b7a2c82237c3651c0a238c3df846f15360544591446fb03a54b45544353955a2d745f48beb050e2f7a197c48b07e908ae197829506a508a61148007045511b62d183da88bb403414b8f1c838f071c548443d82c610ee08181a5135510ae06580a523ed1096212829d023a446a212d1230532447201dc03b052a0a7c8d9403ba3760a748e1400180760002042c0850001106e32e800087fb11b4000439f873e00021fcd887000103b6076800086e70dcc0004395872a00021fad40f00010fb6469800087d70fb400043e987d60002056c0ad00010f7e1fc8000822b0454000438b871600021afc35f000108de11b800087a72c9c00042d585aa0002195c32b00010b9e1738000829b05340004327864e00021e7d2eb000108d611a8000834f069c00041c9839200021e4d499000107360e680008443088400040138026000213bc2770001079e0f38000864b0c9400043b1968200021d1caf700010e6e5718000872310ec00040b1816200021c7c92100010e1e3d5800086c71e14000419d833a000201ec03d00010d3638f800084f309e40004349949200021a1cc1900010cd670a800085ff291400042cd98720002162ca6f00010ade49c8000854761cc000429ba9160002050c0a100010a161e4800084ff14f4000427b8a7e0002137c527000109962a0800084b71e440004195832a000212cc795000109463c98000849f158c00042438ac20002116c55f000108662ae8000842f156c00042158ab20002109c529000105fe0bf800083ef0a5c16f8f48828f051c00041af835e2c8a0efc00107aa15520e1c481000107063198b9e837f07045204197855a08a20bfc56103f5025620d809482e336840004169946a37946fc415d87fa0002087d08d09824592081c61108f6182207ec60d01d32d8c2d2873881af035c1a1911a81af0d0c0118f4a818b1f3432c40bda54e00349fb40ab85fe1f1ca9a4049854e46fa000c001009101c60b5987b1295010e14b9124800302ac0008424804f19440214001832e11cc05e847508e602ac074800106d6009c3cf847100e21a4c0628009005e513429b88e928c61fbc31292bb0b7602eca2340bd815601c4349837908e6031416684d3017a153c004802f0dc602ec23a82b90cc205f406788730fd902f601380ab017a11ca069c7ef10ca05fa062c0ab018a14ca055c0ab09a657d205ed6e10d9102de2d689c0808301041da85bb1aca2c5c1b58529016e35ac3c8889724ce327c23a8625128502de1da85bb162e14ec6b2836b0a5214fc05e92670176189431e8475097a327c05b87ed10c643fc21f8ce1084204ac02982591ace346c33297532e82033c52a8d60817b0e0c29d85bb0f2a359c05e880111de03f4ad340bd8b762c5c6b2973f193e02dc46588b30fda1e546b3838306d614a4bd080d700a6346c09c86e11ac208841638ea7022202f40698bf281af2c5c87f8ce0816f16ec58b836b112e35ac1c1853b23fa47e4bd08e33016e033ca6695a70c9602ec06b87951ace03f6c3186e11ac2346c535803681af16ec58b8ce106ba55b43f988671aca11d429f836b0a52499c3b586250c7e10fc21084630902035c6b386d12a160a0c96886091df9035e09785bb0a52035c13d88991a3604e46b040b78256014c6b394911a3501ae45d83b680d31d3c1a5834d06720fa44b94041832a16ea01dc493124500de0ab845d008200ec00795a90aba010c00f81f700d201ac05b80fd056600dc0fd821301220c6413f822c81fb099489e82df224102dead480cb0c8e0ac40e1406b8aba56a42a1878700d602161b5948924ce261c340886a80d7007c06582b1067a110c74584d1255a0e6c7db82df1f6101a60ab845d001e010c0fb801f0aba56a401d804100d21e1c03580cb01ca02dc15a94ef03ca23f4042894b02e2025205bc00f08ba01ac2ae80412b5201a43c3838502ae010c0fb801f067a110c9418e8b09a20cd43489425291101ae034845d001e010c00f855d2b52055c01d854301c20dac33f926709b21c344c3406982ae003c02181f72b52010403480cb0c8e039403582b51f7e45041cd913d050a0d6a035c8fd006e07ea034c45d001e010c00f95a900820384045864900d2093c14b82df1f0e46ac0b6839e80d3003cad4804302ae07dc8bd4043801e56a40ab803b008212e438397c5006e1ce42d2860d042e0854264400f82ae01a4419800f08ba150c0ab80430e0e136428f851d0c9a09440348081087a1db408784b9001a00ec02080fd00d64aa40ef935f04b501ae39d816300d602da007c15700861c1c326845d056e01a4006800f023e05a205bc73b016e58ac1e740fd82ae1174021876d00d2020432380b2814704c423f404380d2055c01d8041014602440228043007e03f4081815d0f3206fc1b595c9074637fc4db41bf856a038a0aec1570e26266c9c089d881fb1174020854302ae158c29480fd03ee0b12051c06902ae040c05141459e3606fa081c15703ed028e040816280d3055c051946107be1c1cb1e9711019201a2051c45d02ba0b54020815701460afc08184b90e0e552432681690b2e05b423787351611040ea67845d05aa055c0fb879902060da40b6816882070afc22e82d50082055c068846f0996))) (q (ReplayFast.packedGroup 6 0x8bc1f1884b138250648bf931709ba163403840fd845e410c24f884b22ed037600c816d073d02660b58003003202441fc8045075a05b425d903f210607b42e08099082200cc8ac915d0b1e19c404e884b22c1027624f872b063e0c2a04cd401242642f48b0820103b10246022806d080e0262038c6710621018e121873e805708645664019800605ac0b68195097601c40368091006e5f8404c9263005600fc00c8fc1207a420485d90ef01fe066c03180fd05f645540a69005013a1e9c3e8881101ba4544225812481bb027402f827d040203748a6910901e612848a5414d80e2000c048801902d6420401b926321de12ec0ca816d207a03f417d91551d4a3a8cbe8822d22ad03f603197e12176066c07f806d013200fc7e0802b270e1f9c3f587a7102a0274802974908b609d48a885c703c50066048807100da000c04c803f0032174c07e8125806602ca07ec24301fa184200cc09105be04740b684bb07360062048c3d500e3024403881de82030d5c3aa4019a2f6413400c915680e305ac00080913096142c26d800304fe174420a8033049e1ccc1ed941502021f743cc819d083607a40384101812210540b584db3096142c13f824f0e66146c24893072ea102460b584db00061524046c14f04860136026829502010136026829d023a464a026c1252331000e04b804d0486000c048816d029a053c04b804d038a090c001873d003e0232001c04d0486000a046c219011a02440e9844308ae13420e9c21902d605b413f844312250716026824302da025c048814d02d610ec8ab824305be45ea0d1c2c9076901360b680970122053419780a3009a452a0a2c27f04de122c1a4816d1e7e020cacc8812814b2ce41928b3a809b025c026821f02890136026809700fa016c01980a501962b2c23c80c3285e0fba052c097006e2c1c01981a304da0294be141a3843a051616f9166814b0294019826b06d62c5c4c88b3a809b025c02d809103fa00cc16b8145043e087485f819b223a0af40d1824504da3b3cb6997c30ae210ac402809b025a401c820816b009a42120d1c09705ae051410f849c828b025c02d81450346025c16b914a8347025c16f4145812e0b5c8b34125853246ba080c29f05be464207dc0fb2412137a07dc1c508f6089a06bc5d30205003e0929795024a003c041803301ae03ec2e88101034a595c0e9814481f7035c0ca8083006609fc26d84d5109e05ac16a84910f32074c18e975105ee03eca1597f707c903ee07d831c81af0494041827f056e068c26d84d502d6124436582ef041e1844a0080d6841f09fc26a8491109e25020d1c2b70ba206943058145812e051420c40d78436035a0a2ca212fbd0496041812502da059c4cf843a801f020c007814502da04944cf4145841e055cbca824d0c15049e13f832f058a059c0948a4d2689005e15182c5091609fc4f58ddd026e007c00b83268107122c13f808302da049c0a2801f0456068c0b1832713d608de00b8136828b27dc041c349091600cc15183f50b62020c1dd814510de0b341fc85d102ae052c1608100828b122c04183d5059d020e24583f505460d2413f826f006600dc00f822b073e0dcc94782cf030e012c9518459115611441c580830f324e044ca8144832f419400381968067046c019823705560bf4462831d01460d560b193171142359a08dc033046e0bf408d802905562314098831d262e058c4508b38863b08ac081851b10c10aae11b82fd0066065413f83d505560d549ef89eb09ae13542d1831d0c8a05ac2e8821306d65b5c32c824f2832588c49e8da52651046e06f811a86ab0f5415582ce863b1f342d1837b0206190430e9750859f612c0b580d0845709fc08181a513e9046e11b82fd0066046c28d82ab118a08ac0b584cd02c60b3cba7422b846e0bf415588c50a3600cc13f843b02c605b4115800d011a0c72155c4910a3608dc17e803304fe0f54ba893df036205ac05b809708da077a0d8c3d52df217fc4ea411b823604540ca827f03620f549988ddd27be05ac0ab84190b5a1b942cf8aa883630d544f5823705fa00cc13f88c5045605ac0b185a302060f740d8422b918a06541da8115006605bc21d822b05560adc1648bce8557191c15596730aae0bba1aac23705fa00cc0b681671bba231421e42fd84de122c15189f7287508de019827f0b5608dc137848b069227ac3ac8647286e19049da8367025255a41a29858846f37fc97c8213049d046e08a81950c4a2a6c5d282b7046d045631281950066046c54d8b9f174208dc13f8213049e1d6423a80bb262a4c5c78485a316e60bf45c586e106fa0d5421f8441084214041d68775022a23b45cc87bb00fa23fc3394355973e11d4432924085fb003c1aa89b7079908deabf8ba282370ddc3129537032a5a54553827f0426093c3ac8237152e5bfc088811b05460ed211bc1952d2a2a9c01987710052063409a863f04fe084c127875906ae2a941bb84172ce60ebc94b823715321b84a4797ed2dfe210c05781110f7218a417e8956846f003c1aa805313ce077a019c19504fe0c940668471006608dc5d1969517a108de066827f064a00cc11b8d8906ea5ae42384237870600cc238827f064a189411083df107e5ff411b8d8087bf47e4a66864b07bd00ce0198470846f218c3f682c701763a9c87f84410222) (q (ReplayFast.packedGroup 6 0x203c42092db203d026687380f501ee3fe42638faa812701bc7a340878386018e021806f0bc6062414b806f1bce02646f4814b00c501662e08059010e5c9a03ad10d04864462021c06f0bc6010c0e180d080df05ac049809700de11a403a822701220004017846b2215024e037846900ea0004017809300760a741578295224a0c6c95c816b1d020c6410d409388d2038a037d10d0386443406e809302da01142fc83950a3e03b41e1848d094a146c1e2928f04f6000403a806f08ce05ac0b682ef0ade42c401780751c26090c60d87170cce44540ed82d319d214bc642406f82da4a3c02283c3072a1294177848f0a3e146c28585f9107609ecb47806f0ae206a407580ef0152088c1369723112a0db412180a481bb024c0b680450bf20e5428f80ed00020a2a049c001005e01d419e831b02d6090c152407584e6024c03a822f04d501d604984bb27f605b40b58e1300ea063c2e881a501ba1cc411981fd2162077c83c829908ca41da049c16b0826105404984bb27f60a6c0c781d3086a0d3a14dd11b098241da117c469082608bc2d3803b0106492c06b828b805e05ac03a4273800200ba135c469084a08fe00093fa844f058c0b68001221e089c39592ad222a446413d940d14fa5f0c2b893ce846f16a40b14227a212443c3679036843b01dc0ca816484372c3c1638d4882732c0c09c8a9a842f070c95c421584261e1a107c4ab2565080655285bd16b102fe6ed9263017e43549e54119836e046400a41f784f60f0c11b83c48233040408c41f38e360e1498d89b5028a115206ec4150ba2037430640c9834a0324b1041ed967a13945ac41e984f614920f1c3770c662f420efc4c101fe0e7489341d586ea28da0e9d30107d100febac83e1254e15bc9c881630ae200fc1f541c58002058a0dcc92b0e7d03ce4cb80f301ee3c7a0a2c71b0bae1c5c344831280b7123434083d28077011402d883b27ee4a3c1e28e1704de0ff42b786bd069a051416e802f02da05ac259983b091e028ca7e826300764c6407583ce80770a8401d866b235e130484a418b8b46162c306829b081d0536213802082070ac404c405f856a1ef4159405580aa0a9c02f405580aa012402f82bb2361017e02a80491ee20a747bb404980aa040c121804880ab017c02a810384863e1202ac02300a9017e02a811d00463dda02ac10300aa3bec76985a707fd01560a681031d66062c221844d0372052c02f83dd046a0154a0d92b3252600ac2548fdf20ae404c8ea9181042e03c424f87270e6e2ce202fceb302964a3c226844b25721ebc05e844f024a017a02aceb302964a3c2268443046a506c95992931fbe415c86c901323aa426c07f819b00aa0b4c4a441b98316090c8d4418b829a062c15d919a831705340818eb30316071411a92930371062e0a681030316071605e81b880bf436480991d3220a475482b805f24224bda0c5c42708a2114c286814d02060f74759818b03730aec8e0418b8b4e4fdc94991e905160cac17382cb0d02166c924414d82063acc7b48f7f0b4e0f041e291e904de003495382cb26d9040e75982971ed237ec14a8f7702063e0c0a5c92b04f6110c9514103852a3ddc6fd85e31d66040c8c0844927663cbc9478f37088600ac95c87af089e12ac0ec8f22820719f439582951eee37ec2f18eb3251e3cdc081849904de21d422781b91e46049613d84430955040e9478f370e56506c9598f151e46127c0dc82e9017600a207ec0fd1ee60a747be40fd85760a9c8dc40dd8ade2d8c081404381ba0a9c02140dd9e960a7c7a740a58e924a8c3b3409d8426499a04dc27b049d02660fb911f00463d3a038c5372e3a569ca528b7280cf090c019824300e20854033809b019202640329439118a040c3e6875930a9026e038824300ce168c10a825927be190204cc07100ce168c38e8243014600bc0b5813c80e3027404d80990eb201c410a822d0486061c0b188c5094a4ed204ec2430065026e04c875900da1f341f0409980e2090c04c856f0b5a058c036801907c102660388215045a090c04c8163251e2314a1c936927c650ec193983b001a566c95c83e127621f342078463014609643b080cf0d820654bfb893d262e0e8455d87d318390266051809900020c6a04cc83b00e21cec121931700da08540ca801902d605b495c83e1005e0c6425a87cd06aa1d4415b89b305525ae40524071842a090c2e985a302060964320837b0c3a00cc59940678486013441d815c80cb07cc24a40399362612a005c27f0296133c0ba82728007062c6bf400182d6000c00c809100020374047809b00ce612c28f83f9045e136c1d6816d097601c40f690f52086421c679897b01fe019486082f5270e066c01c800a80e305ac00180190122000406e808f00ce612c248851f0a3a136c1fc816d00e243c481f8cf312f65cbc18690bd30ba08fc9bf82ef22c21cac24f82d31a0101c60b580030032024406e84110066019c1fc816d097616fc038897b05ea212c4e0858d013245b48459049214e01949f540998b7e0f8c03290852112406c338809c80e312ec837806507c6212c87c406782d6000c00c809107f208bc04c8067053a0a7c1cd917a80cf02642e6806702d6000c00c809107f205b425d841105e200cc42e9287061603f425d85cd00ce0bc442e92870606217c452841103aa) (ReplayFast.packedGroup 6 0x210c3f788190f761ee48f1811100de2af42f580610d5e046c3259233028e07ec36b8b3b0e5a1a3c19a406f837a273cb75813b05de07fca1a87cd0e160d140c7406195d600a41598abd04d217ac0eb806080af0dd43918029031a04d41ab874b10ee2c4415f838901c20e5c41f884123fa1fbcaf691e3025e0444189831702de2304b97404981662a9c1ba874b00521c8c57f899d107e21048fe87ef23c6312c0888b3b00ae2bac0248abd03260744af6812f02de025c037821f01e9064e391802905460cbc041819303861b5407a40498052267442087ef23c6044442287bb06ea5fb4391835703fa17ac35582b31d16068401782a3065e020c98e80488343267442187b9108a206441f91fd06ea5b44af6827d040e068202bc0b315fe00a4553899d10821fbc6258b3b23c604441ba97ed016a030442187b9108a1eec40c883f23fa24fc391818d026a0d5c10181c70bd61abc325814704f21b5c0e9872d09160b4c0e8820b2da257b415780570641080e3a5872301160ab45888e8b10ee00bc151832f031e020c98e814b109d02ce014964f2c25027605780b3013a5fb2059c375015e5fb204ec0cb015e00a41b7809d0722350c0ca8aa6813b065408c401580520e6442187b9108a1eec2f5836b0e461c4400a811b013a5724a0c82430165046e0148625023611a433d41ff86ce06f4177825325f209c20fdc27b00522af415985eb0e221b3435741df812e0ad403740ab815605720edc22b02b9076617f81cf839e2d6a054c27b068e24ea01ad4d1006902561378094812302440544197832e4bf20e9c26f1025072e20383808377070c31141b983862502024c04917ad052e201814a80470be401140898a1602220d9c213049506a612d8768834b070c3da419b8426300a0c8c2592f81063e13787788313070cbc9416d8426194a0b4c25b0afd053e0e19592827f070cba84129842627ba092c2592d05047610982f2823304641c183751645046654d83771551043e05d8a008207389c00c801f02d6086478c8297054e3f840778fd481fb090c7ec40d78fee200c05d956d1d4e5acc25e90ff13f20d4408897ef195233ac15f86fd01c1032620480d6812b04dc0e583f4809b01341ef408584f60c9201ec27b04261d2412d836300260334058813f0192000401e8103012a4a4404240f786ce09941c4885718ea61b207ac28304de0abc01780010106122c0ae824308863bf44bf40f383865be2034c06901c102f693882b1019601bc7878e0b0e96070c07982a7052e3ec47d98fb723d2052c94982a3017903ce06582b100de008c787401d803a419402140dda52606e2027c04f0b5a190414292972ad2129c9da40d1800e44b205bc02b2ad902ae121816b003101b6128957530920062026c243003101261379291059901165c882ff179500b61c1822080570d5c06e4019809245ec0248045005a00ac03d814f0896006410b831b06321cf4b10811905be46b2024c02b047e00b40158019021e00ba022c02d005602ac022804d00da00640b682d507ea00bc18d93b10e7a0aa415784c3078e36c2022c02d0056011400c93fa808b00b40158019005e028c4b4402d805600040178045078a15bc16e810e805700ac07e81b3005a01248e482bb1f01012614b82951ef900b605e8349252500ae05b80ab00920fcc07681fb003e00ac068814b251e4ae4092802d01e60a5c79c8f8703b23c92079d1d721ba076482c40ed9c020a5c77e40d180561eba024c0b703f602ac07684c3005e09fc9a29419118a506c024892b01da130c0fd872525660342076cf89052e4762068c0d1052e3e1c79c8f25032206ea068d1d721ba3f8482c8249037502de05b84b10102455a05bd3f70962455a055c0ab2132070c05b909d0156426472e8e5f05be0a7c14b908f212603b479840b78156426405b841508ca423c14c823f212502de055909903863cc472e8e5f00460a9c8479093252602f41378a16815704a484780f30252423c0b4846901560d04068834307da02dc980811c81574274094908f02d2101c798834302e25064109906d040a03d484f96230b5a3e7c9f280f7214219bc05540f582d204a48478407213a3cc42348671005210dc07a8f9f098e3fba0b4c169052a42720b4c12901e6423a094c433213e10d47cf80cb04c241fa079c46904f6093c13780f30426169c20282852f46012c1bd811d9f3e10dc84f40f3852a047484e9293211d03be2e984a881c74b442d8852525461e8a06fcf7b097e3db2049cde303fa3d64049921f20c903761b28d80818707f4159806e814b265c0798f8f01ea3c5a04cc66300bd024e0b48a53141a07fc74240878b5a1ba2032c40b2269016602c8cea80c733ac0ca805981be2e22021c41900c900c6bfb89a0800f1c8c2f1806f0086018c049808702c6001c05490b116f2165401880a500b20262052d5350f8a1f2c40388a5014902a6832805120c616d4a0c856706ce0a140948335290e123ca4d821d02dd02962ca80312e4e223c2e082450186032c7d54007814a01bc2f1808702c6024c021926304f6001c0ca82ff064a42c4102910d0ce211d42378abc814b01bc2f1808702c6024c03180430052029404c926304f6001c0ca82ff064a42c40cd820517f22d946108287183d0296014809300c61c8c1018bf905da5acc1ab889d0fde)))) (q (q (ReplayFast.packedGroup 6 0xe2c0ed4049802a074401a8b1f007a2c5c1a182ae807b005401a8b1f007a13940e8403d802a065454d80350932004c01e8af1036a312c1d38036807b00540098029006a065454d8151164212641b48056806b005401a8b17002600a40ca8a9b02a22c84109812b15e2312c3f691fd2f4204bc0b88018806b004c3b880150052065454d8151164207240e683c906660cc40e887a5035e50cc3f64013806a00545918015163e00a401e812101622c5c56e820915e206540098a9b03a227f443d8ac701422c0a01ec015163e2c8401495cb11be1eec02481c311ae47f4319808b010601840ca81d10c8e55f42b580af05b600f4044801503a206540e1856b05b62a6c0b180530776302406780eb1332580a01ec015164200a458f95cb11be1eec02481c30116020c0e88061007a0312045c015163e2c8401495cb11be1eec02481c3162e1394017800107aa03cc3ee800f0369018600a8b1f164200a4ae588df0f7601240e188d723fa18cc041819503a255f42b580af05b60184044c097011e2ac407280c280c309ec00a8b2100522c7cae588e10fea237c3dd804903861e9411e86332afa02bc46b91fd010607440ca856b00a6178c07b81770cea2bc4378864b0d32469c0a0405384f60b6c0e1841d02c60f641dc83bb0282006c228845b139101260148015164218cc1d9403d812e005459080292b9623843fa88d723fa065454d87a50ad614e404589990d1500d600a8b23007a122401a403d802a00a45908633007a2c5c024835915e1012600a8b2106ca00d412881951536012419d969100a60e1c31a873880a700d4024833b2d2203340e8801505fe2c0c128802903324ad44e988d70ea61a3c9ff873f03ce062a024c2510b96525a01ec015071e2b7459080cd03a2094417f803d15e20d0c70b403d802a2c0c1bc83650e8200a40ca8a9b027215ac29c81dc806b00540148ac70c6e043c06580350c8e3ee41c782b0806b005401489fd01622b7200ac015006a04ac01e819500920ed457a8053167a0bfc0668143160d014e01e8049032a05641da4049806a00540ca8029079201240c685bd1525012613d8035002a0ff41e4840f039a07440e483510662189435c819504b20c942348343023a1cfc0c8848d01d2022413b811912622aa439080d31b921fecac79770802b0654024801516b200a42de8aa4809300540ca8aa5006a00f459c820915fa05a4058862515d20b4409a8049014207444288b0e807b00d4109801500a601845ac825b02e20054030803500a62d6415b803d05520742030c27b006a084c12c817100fa126410a83250e9201760b8805d0031014e13d8499006a1d24109805304b20c940b88019042a01f402ecedb055200bc0b592910935014e02983772b5604d2029c02900a600543b881950401015e13d821302e2093c0d9801902d6126c064817e80a7126401a821304b205b4092817107820064154802f02d60f7424d4035832a00a401a8aa70c66014c08c953680a7005401a805306e200a45308aa6806b0dd41ab801500525ff441f884123fa1fbc46c817b2dea584c01a8b5716b60764066821080a72a6417f8aa4809309ec1b5848b0426096c0d4815b0af613b46d44015832a005402b804902320274014872306ae014c0c68a612e3604d4553802f04720dac000805d022a020c919827128320ab411b405d8e46012408c801500a6017409a835700520e4cb8d8841108a210c01788d90f761ee4b098aa703860dac141803702362a640ce86e12d950176014959f108a1eec0e183b680a7056400ac723009200a455497fd10821fbc8f1809d0232063409a81cf00ae0174580805313262c4c55f8877005e105c00a8b3c80bb1c8c024802915525ff442087ef23c60464bf6818d026a073c1b580570472251c13a8c4b02262cf401497fd10821fbc8f18111108a1eec391818d026a027402e8539005e020c19781c305064a3c08d827080bb03041ab8a13129a5e0a02bc049023200a402e805714c22d6a02bc04900ba0d5c08c802914c2015c5418aea80bb0d5c024811900521c8cbf68397018202d441f8841108a47f441287ef0f76478c0888057006a251c576861900c20cb42818745030a5804097805d01fe033c3d387b1102202cc23481310312074443b8b1301ea192c35586af266e0a0207ac27b03120744231830708c210a42138f9907b2006c1df81ec816700a431885e510f9018613d804902320d5c0148397107e5fb442087ef23c6015c01a811110861ee442287bb0e46063409a836b00c2028c14183b30cf21894325819d2e6a1a3c157802f0e5a1b5c1648b3d07164fc2030c04902320d5c0148397107e47f4bf688410fde478c02b8035022221143dd872300de0744af68061025e192c355824d157d01be0e181bb07aa020c018c0010061018613d81c306ae5fb41cb883f10821fbc8f18035022247f429c88772da257b458980cf025e118c18384611f321084214842707b2207400d8487077e2cf201ad1f923fa00a43a1819f0069015e024811906ae00a41cb88450f7620fc8fc97ed152a2aa432a90ed2e3a1dcc3578a99005e1b5c3ab82828093012412d87230052063409a81290c4a0adc1c8836f06ae0e5c42287bb03860eca024c7230052063409a809d01662a9c1ba804906ce015c01794cf16220e64bf68841108a) (q (ReplayFast.packedGroup 6 0x6124008c03701d5001e0988085251e4a4c8f490bf1c2e53843198058800b035c116800d0006001400f813100ce00440ae818702c6001c39d93b302de02040fb80e900e65d6400d400782c6061c09885b1000e039c9c88459003711441fb845d00322632008c131000205ac01d802f011a0c6c8a582df0419001e28d93ab01c613340b7400581ae00340248003000a08b40b58167002203cc20e8077083e0944042801b2da6032c26392ff018e029c0b2805103d201ec252873b061e0c2412a8229000e0332028c3390e9a1d3c11883d7004e07d404386690b6206fc50c804f17ba024c01ac97506a5006e116816b002203cc017841d083e04bc128801b043a05cc0858035252e61444e3401b845a05ac008841d00ee09440a4801b01ca282c0144035810a02bc034401181e6107403b841f025e09440428011150a0eec0258051077a01ec1eb802f03ea00d4036407b84ae125c341815e80db07d4036814d03d100d61a2833f066e3a2c03e8deb006a54cc70783ab062a1b5c029835701b62d9a036c085286a01a63218045005201740f18fd8806b0ad451f82b0800b000c022807b000a03cc0174005801a01ec20f8081083a05bc06b8251045a000c25d806904520f64002806d03ca0a34147955f076200d4256898e80db107420f88b5032e549407d404f851a0a3c0134005883a0f6420f8229010a0ac400288b52abe013c0368339069628e42e285ad011209c2036c03503d202ec08382c3092d013e228804f05d500d609b842900d9001620e83d9083e00142da8423039604dc0ba8429006901a620f808102de0944116841d07b2034415982b50976107c0428091095a013c39d950301ba5b4c9cb92ff013a0ee442c80690259037611c80e504e2047c09b833901761144175407b8092000c03d80dc81db0c64075c9b30051035e0068003008a45c2009c0d70025013e13d804e81d309ec10740e784f606b202cc0590025038e13d80e281bb040400940d98946004a06ac27b08ed034e41b8012819b07c400940c9aafe004a062c7550025030eb828012818309ec07340bb84f6042205cc2d9002502960528012816f249c00940b5897a004a059d0ff002502c6b598012815f09ec9da40ab99ee004a050c27b0b11027613d81e0813309ec0f54097a19e004a047d66b0025022eab68012811309ecab5407fabd6004a03ecdd9002501b613d84aa80c70354009406181b2004a02ec0bb0025011623a8012804f09ec231402181f2004a00cc0f1002500361218049038600640b58167004e003406e817f093601dc94d400d8486070c00c801f04320034010817f01de126a010c27b0026090c0e1800d005e006400f8219251e011405580e927aa4fdc5428b9b1d0e038c35c84a50e6211142138447276a12bc1e58021202a01fc2ea85fd01320d6a022d3b302961ce2006c51f1c020dcc15380ed001a4a6c77640278026090c0e1801902d60174013859e80070124022800280bb090c0e18019019a0bfc0368a8501564fdc24d4045808a014e1ba8028808b004cb5c837706e20112001c049178e0dd40014049802601246bf8b9f00a6360c06682ff071e00bc6908ca50a7257bc1fd87fb18aa1fbc24480b680a7004c5cf8771070614ec00a821302560964131817121fe28bc00c404d8c6e0902024c0130092014c02e80610176004c23a804d04b649c40948ca70c4a2462026c01304f6361c3a1853b2e7e329c0318ce921fe1fb48fe91f91c665e84ad394cd019e04bc36b864b009a00bc0db84c524722074210942d042e118a026d1fd2f4204bc016804c80c708e41b5874901c2348cba0802f005a105c296805704860c740e2406180ba014c024806103860adc6c3802d005e0584bf8406180260b1c62b80b906c2117cbf887550fe6219c3dd844105c619ea02ec27b0092084c12c832500ba05c4065810f020501761e4804104f60c9412c8749042605c40d3807d00b9014e13d80130092084c5d0812b04b20c942348053079204a402080bb130a18943f98867088205c403e405384f60c9412c821300262da405c80cb02e2040a024c01300925b845d14049802600f46c2810d00923624b9f8ca900a6000401983df005a540c3f682672ada3a9c87f89f906a2044467584f92d12148401083dd0085014e0248d89005e0b94009826708ea014c06586472cce3162029c0132e7e32a4034806302c243fa024c013019a0e3c0178289195100f6b708012806b09ec9fe4015802636046c18015173d00a6b5c8012802b0b6400996e12afe433c5038d83173e18b431c87ed0fee14ec1c191f911c61ddc3ba865727e5004e0098015005200d401e81d1032a2a6c0a88b2104b22c7c1578049002600f40e88035002a243c3b88029032a2a6c08c81511642096458f95f728ee23a447688ef0fde1eec40084e52f422c5c0978133044a2bc4c10897d022e04444a686550d5609345584049802600f40e88537006a090c3b88743002a00a42428195153604640d781511642096458f86df2bee51dc06788e90fde206c3d2936507ae0c1ca0884e5162e12341e8898715e24604218897c807b005401a8243002600a40ca8a9b02a22c8412c8083162e2c7c01682c8806b004c00a8029006a2c7c01e8b170092122c0ca8001153605441af8b210fda22143d28af10252608431e81110686) (ReplayFast.packedGroup 6 0x645bf80b306ba1fb43f991f9104201c43ba832929aa2da425b8b5f00f217ac1cd401b83860abc0014019806a000c011826f01361dec3cc80110e3650349df8439117e06ac02d83850776059c0a29317003e4e32004c0030012065400c82b722de1ca439386e30036192c00e93f311c21fd404b401d800a2f249288ba2803700149bb8bc306de2e2c0148b92803300240ca916f0006001400bc6df002b00345d24009805e0024011802f00220f54998884f092204fc00a80010362197c037401587aa213c99884912b6a05ac0dc4011802200d401d4011800600140ca81a2801b0e6442087ef0161001e3478016800b001c002800d00a6043c05180cb0022096c03395a900363f62006c0a301960034029810f0023040c7ee400d80461e640068011021e005400c88e90fde05f41a895a9007d006600198632b4e00bc370803718890056001836101161fb43f991f90f76618cad383b7005e1b8401b8d20801b24c42c180031b06316c035862e800b001c0e18005056e032c0068033005a24c42c18d830026316a006c007000a032c0e182b7005e077c00a8931001a12642c18003126206046c18c5b0c5e011431b802121d21fcc00e88670f76018c22094750b4100560018023005e1b7cafb80cf0156029415a82b10e3616641f38104801b000c27280531ad50016065864700a6043c0028019001a0322009c0452ccd001e0118041004a014c0c0800700263604652809700c202e41bf87ed1b0647f404781830f1204bc1ea8031034a06244e680388027070c01e8ca900c202d429c80c30f12003c675400780820054001803d004a070c0298007005a0f540218d890fba3494007890919d5001e0118003007a011402e802500a61e2429c801311e222f446898631b121d2c9c086670dae001c07084b7004e260c1d48bfc800f000c011838d0cce4e04012878900a65fbc69287ff10f61f6c67580070181009e001838d0cce4e043a5803d008a038425b8ceb17fa51d40618625019e540c939805f08c2009c18381ef0852025200ac003004a01040e18053030236040158015012e1d2c3f687f723fa238c917945304c6359401a878901c216ca020c02300060094029818101460abc16487890082010c6b28015010656a493840438046060401e804301b101060118181008200f46b48043821a020a020cd81194a01840694025804a0dac029803f00ba002e001802304861d2415782c9005e0104245822b00163f3201fc0230426026c033819d00760c7401a892b038900ee00182af005d0096001836b00a6070c15b805d007600bc29c80430082011c6c180b5195600fc059887b0fe6349c43387bb00920674a8186c30d6200941e6814f019e030a024c0031b060114312863f088251d41d68bff03561ab425b403f8006360c02285390e9200fc67695ef2f3e09743ff862514662ffa023c003042605c40e182b7005e010c020853900ba1d0c1c1835f0dbe5d04afb98630fda033c03088e911de25f40bc8801022257b40978047029e19942ed85d70632322a023c02306d6011c242848d060e206ca2c898723020674216842f094a467a023c023044a0f4c63e9375013d010e2728002807f360c6938ced016a0384655403b80ba070c15b802d07aa00cc01a800f000235ac6c18043033a33b4022819b095a28f201ac023010500c61a19271038602b41ea8030801f008c00083d5001e03ca014c0030e4e5aa2011c7230005002e0058443046a05d4ab1937d065d002e245826f059a612c046804b001500861b080c4803f07940f994ee803b043c01087d90fde600c05b862e803701340064003832a000a002c647009a001200ccc591b0218dc002c045000900461bb8028801b0e9462a4007819e0082002c0fd1fc5000e003800500060124014818d007a0dbc0ea8b7107222f32003c0530091001600180450092000c00680d7000a001c00c81670e661cd40088607045a006c20284b5003a055c0a4801f0a36147c05480230566013c9ad4023a23a44cc0118f4c803f18042fd81f50c0e054c466842703d20d1419f8e8b062a013c159401d8092000c00680d7000a001c00c801b00ee1ccc39a80110c0217ec0fa822d003a2a140b2832302160b840f484271199007620283a280370124001800d01ae0014003801902ce09443998735002217ec30380850086006cc2e815501aa122c0fc941912c642fc17794e10069006e0248003001a035c12880050e661cd40038011008600640b386010bf607d43038085005e006cbac96d30196012c063816504760a44021804b25fe007485f94e1006a258c03a825f0609006e00680d7000a1ccc00180070022037c02e8fd30aa23f6a00cc73304a208b40228019027a136c01740198022006c00c80ea80371014008816f0c0217ec0fa86072da6032cbf2933d008e4bfc053801b005e019404c82b30142197c14981230259006e0b78047010a049c05f80ec80330f6420295b502de181c18c83f11bb636ec18b8b4701ca23341a28137084e02a2008c00102d6103401780450279001e06b80050e6600340018131000e00040b593fb027a00ba003c0d700ce000c09880050e6a1ccc006804900aa001c021801b02ce0044017803f048e02942618f2d1fda00647ce40118092035c128801080371cd40338055000e010c2e9825102de))) (q (ReplayFast.packedGroup 3 0x1c0e180090dc21b7c017803701d62e2a003c003000a000400486e10022001c01786d7001a1d5c5c54009800a0052003c003000a005c000c005001a2e9400c80010386008c0028003173e00f45d1803705062e2c1be800716fe0da420b824300ad001e00280030166242415c87ed0fe20ed441887b906021cb40978006800300140068b9f008a008c002800d003200cc004800f00021e645d181c12395003e019800500ba2e7c5b480cb002500060118011000200cc041836b033a003c01186810da210042d281628033008c0028003001a2e945cf802f0a6e011401e8ba30426006c04d84e500120ed438d843907a2) (q (ReplayFast.packedGroup 1 0xc002800d173e0174022800117460d9403f88d50bc617ac14183ad16be070cb044001801a0174000821304b60adc0b8800b0179000600280030002) (ReplayFast.packedGroup 0 0x32a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38037 : (runProg 6 (evenMask 217) (s38037,get4 s38037 0) p38037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h38 h44 h64 h72 h76 h80 h92 h96 h102 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38037 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R Z7112 u24 24),(R u1 Z3 1)⟩,⟨Z993,(R Z4534 u96 96),Z993,Z993⟩,⟨(R u44 Z1838 44),Z5375,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2668,(R Z6026 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R Z162 u12 12),Z3738,(R (R Z7343 u28 28) u92 92),(R Z162 u12 12)⟩,⟨(R Z1170 u24 24),(R Z4716 u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2061 103),Z5516,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2921 113),Z6412,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z429 u13 13),(R Z3983 u72 72),Z7606,(R Z429 u13 13)⟩,⟨(R Z1383 u28 28),(R Z4837 u72 72),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2303 45),Z5635,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3032,Z6680,Z3032,Z3032⟩⟩,⟨⟨Z724,Z4294,(R (R Z7725 u28 28) u92 92),Z724⟩,⟨(R u29 Z1568 29),Z5237,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2515 113),(R (R Z5748 u96 96) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3246,(R Z6873 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3531,(R (R Z7204 u28 28) u92 92),(R u65 Z29 65)⟩,⟨(R Z1036 u92 92),(R Z4574 u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1871,(R Z5414 u120 120),Z1871,Z1871⟩,⟨(R u113 Z2720 113),Z6084,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3795,(R Z7394 u64 64),(R u1 Z207 1)⟩,⟨Z1195,(R Z4778 u72 72),Z1195,Z1195⟩,⟨Z2156,(R Z5536 u96 96),Z2156,Z2156⟩,⟨Z2965,(R (R Z6492 u24 24) u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z489 76),(R Z4023 u72 72),(R (R Z7651 u24 24) u64 64),(R u76 Z489 76)⟩,⟨(R u29 Z1469 29),(R (R Z4857 u72 72) u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),(R (R Z5659 u96 96) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3051,(R (R Z6753 u28 28) u92 92),Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4378 u96 96),(R Z7747 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5265 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z5787,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z6948 u28 28) u92 92),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R (R Z7240 u28 28) u92 92),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),Z4663,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u38 Z1950 38) u46 46),Z5441,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R (R Z2781 u102 102) u120 120),(R (R Z6190 u28 28) u92 92),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z3843,(R (R Z7516 u28 28) u92 92),(R u38 (R u14 Z265 14) 38)⟩,⟨(R u93 Z1286 93),(R Z4799 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2198 44),Z5576,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2988,(R (R Z6528 u28 28) u92 92),Z2988,Z2988⟩⟩,⟨⟨(R Z536 u12 12),(R Z4042 u72 72),(R (R Z7681 u24 24) u64 64),(R Z536 u12 12)⟩,⟨(R u93 Z1492 93),(R (R Z4890 u72 72) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),(R Z5698 u120 120),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6810,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z922,Z4447,Z7803,Z922⟩,⟨(R Z1759 u102 102),Z5302,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2579 49),(R Z5858 u120 120),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3341,(R (R Z6982 u28 28) u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3651,Z7310,(R u1 Z101 1)⟩,⟨Z1137,Z4690,Z1137,Z1137⟩,⟨(R u103 Z2026 103),Z5471,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2830 103),Z6350,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z340,Z3878,Z7562,Z340⟩,⟨Z1343,(R Z4819 u72 72),Z1343,Z1343⟩,⟨(R u44 Z2243 44),(R Z5601 u96 96),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3006,Z6570,Z3006,Z3006⟩⟩,⟨⟨Z556,Z4216,(R (R Z7702 u28 28) u92 92),Z556⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5198,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u80 Z2481 80),(R Z5732 u96 96),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3199,(R (R (R Z6838 u28 28) u64 64) u92 92),Z3199,Z3199⟩⟩,⟨⟨Z960,Z4502,Z960,Z960⟩,⟨Z1815,Z5342,Z1815,Z1815⟩,⟨(R u113 Z2617 113),Z5976,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3401,(R Z7026 u64 64),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3493,(R (R Z7126 u28 28) u92 92),(R u1 Z11 1)⟩,⟨(R (R Z1014 u24 24) u28 28),(R (R Z4538 u96 96) u120 120),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1850,Z5379,Z1850,Z1850⟩,⟨(R Z2675 u120 120),Z6036,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z166 u12 12),Z3759,(R (R Z7348 u28 28) u92 92),(R Z166 u12 12)⟩,⟨Z1178,Z4726,Z1178,Z1178⟩,⟨(R u45 Z2089 45),Z5520,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2934 113),Z6440,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3994 u72 72),(R (R (R Z7633 u24 24) u28 28) u92 92),(R u65 Z446 65)⟩,⟨Z1402,(R Z4843 u72 72),Z1402,Z1402⟩,⟨(R u109 Z2313 109),(R Z5639 u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3037,(R Z6700 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R Z750 u13 13),(R Z4326 u96 96),(R (R (R Z7729 u28 28) u64 64) u92 92),(R Z750 u13 13)⟩,⟨(R u93 Z1592 93),Z5245,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2519 113),(R Z5752 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3260,(R Z6883 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,Z7211,(R u65 Z34 65)⟩,⟨(R Z1040 u92 92),Z4584,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5420 u96 96),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u38 Z2737 38),(R Z6100 u64 64),(R u38 Z2737 38),(R u38 Z2737 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3801,Z7492,(R u65 Z232 65)⟩,⟨Z1199,(R Z4783 u72 72),Z1199,Z1199⟩,⟨Z2179,(R Z5540 u96 96),Z2179,Z2179⟩,⟨Z2972,(R (R Z6500 u28 28) u92 92),Z2972,Z2972⟩⟩,⟨⟨(R u76 Z501 76),(R Z4027 u72 72),(R Z7658 u24 24),(R u76 Z501 76)⟩,⟨(R u29 Z1474 29),(R Z4863 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),Z5666,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u44 Z3060 44),(R (R Z6768 u28 28) u92 92),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4399,(R Z7762 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5272,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z5842,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3320,(R Z6958 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R (R Z7245 u28 28) u92 92),(R u65 Z67 65)⟩,⟨Z1114,Z4668,Z1114,Z1114⟩,⟨(R u103 Z2008 103),Z5448,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R (R Z2786 u102 102) u120 120),Z6220,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3855,(R (R Z7520 u28 28) u92 92),(R (R Z296 u72 72) u102 102)⟩,⟨(R u93 Z1299 93),(R Z4803 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2215,Z5580,Z2215,Z2215⟩,⟨Z2992,Z6536,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z541 76),(R Z4046 u72 72),(R (R Z7688 u28 28) u92 92),(R u76 Z541 76)⟩,⟨(R u93 Z1496 93),(R (R Z4894 u72 72) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5702 u120 120),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6819 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z927,(R Z4454 u120 120),(R Z7807 u64 64),Z927⟩,⟨(R Z1763 u102 102),(R Z5308 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2589 49),(R Z5864 u120 120),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3355,(R (R Z6987 u28 28) u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,Z7317,(R u65 Z115 65)⟩,⟨Z1142,(R Z4695 u120 120),Z1142,Z1142⟩,⟨Z2030,Z5491,Z2030,Z2030⟩,⟨(R Z2835 u120 120),(R (R Z6360 u28 28) u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u103 Z344 103),Z3882,(R Z7572 u24 24),(R u103 Z344 103)⟩,⟨(R Z1354 u92 92),(R Z4823 u72 72),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2248 44),(R Z5605 u96 96),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3016,Z6584,Z3016,Z3016⟩⟩,⟨⟨(R u76 Z593 76),(R Z4240 u120 120),(R (R Z7707 u28 28) u92 92),(R u76 Z593 76)⟩,⟨(R u93 Z1533 93),(R Z5211 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2492 49),(R Z5736 u96 96),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3206,Z6843,Z3206,Z3206⟩⟩,⟨⟨Z969,(R Z4513 u96 96),Z969,Z969⟩,⟨Z1822,Z5350,Z1822,Z1822⟩,⟨Z2645,(R Z5984 u24 24),Z2645,Z2645⟩,⟨Z3427,Z7039,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R Z7151 u64 64),(R u65 Z21 65)⟩,⟨Z1019,(R Z4543 u96 96),Z1019,Z1019⟩,⟨Z1857,Z5398,Z1857,Z1857⟩,⟨(R Z2679 u120 120),(R (R Z6060 u28 28) u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u76 Z181 76),Z3764,Z7362,(R u76 Z181 76)⟩,⟨Z1182,(R Z4768 u72 72),Z1182,Z1182⟩,⟨(R u109 Z2121 109),Z5526,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2949,(R Z6456 u24 24),Z2949,Z2949⟩⟩,⟨⟨Z459,(R (R Z4006 u72 72) u96 96),(R (R (R Z7638 u24 24) u28 28) u92 92),Z459⟩,⟨Z1406,(R Z4847 u72 72),Z1406,Z1406⟩,⟨(R u109 Z2317 109),Z5646,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3043,(R (R Z6720 u28 28) u92 92),Z3043,Z3043⟩⟩,⟨⟨(R u80 Z758 80),Z4350,Z7733,(R u80 Z758 80)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5254 u120 120),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u49 Z2524 49),(R Z5775 u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3293,(R Z6900 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,Z7217,(R u1 Z38 1)⟩,⟨(R u29 Z1050 29),Z4651,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u38 Z1934 38),Z5428,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2746 38),Z6132,(R u38 Z2746 38),(R u38 Z2746 38)⟩⟩,⟨⟨(R u14 Z249 14),Z3823,(R (R (R Z7501 u24 24) u28 28) u92 92),(R u14 Z249 14)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R Z4788 u72 72) u96 96),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R Z2184 u108 108),(R Z5547 u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2978,(R (R Z6512 u28 28) u92 92),Z2978,Z2978⟩⟩,⟨⟨Z524,(R Z4032 u72 72),(R Z7663 u24 24),Z524⟩,⟨(R u93 Z1484 93),(R Z4867 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z5671,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3080,(R Z6778 u64 64),Z3080,Z3080⟩⟩,⟨⟨Z900,Z4414,Z7771,Z900⟩,⟨(R u38 Z1725 38),Z5276,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2556 113),(R Z5847 u120 120),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3325,(R Z6972 u24 24),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,(R Z7264 u64 64),(R u65 Z71 65)⟩,⟨(R Z1121 u24 24),(R Z4679 u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2015 103),(R Z5458 u96 96),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2792,(R (R Z6250 u28 28) u92 92),Z2792,Z2792⟩⟩,⟨⟨Z302,Z3864,Z7527,Z302⟩,⟨Z1317,(R (R Z4809 u72 72) u120 120),Z1317,Z1317⟩,⟨Z2232,Z5584,Z2232,Z2232⟩,⟨Z2996,Z6548,Z2996,Z2996⟩⟩,⟨⟨(R u76 Z545 76),Z4198,(R (R Z7693 u28 28) u92 92),(R u76 Z545 76)⟩,⟨Z1500,(R (R Z4898 u72 72) u120 120),Z1500,Z1500⟩,⟨(R u44 Z2440 44),Z5707,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3158,(R (R Z6828 u24 24) u64 64),Z3158,Z3158⟩⟩,⟨⟨Z933,(R Z4470 u96 96),(R Z7817 u64 64),Z933⟩,⟨(R Z1788 u39 39),Z5312,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),Z5868,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3384,(R Z7000 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,Z7323,(R u65 Z126 65)⟩,⟨Z1146,Z4699,Z1146,Z1146⟩,⟨(R u38 Z2044 38),Z5497,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2852,Z6378,Z2852,Z2852⟩⟩,⟨⟨Z354,Z3886,(R (R Z7579 u28 28) u92 92),Z354⟩,⟨Z1358,(R (R Z4827 u72 72) u96 96),Z1358,Z1358⟩,⟨(R u44 Z2256 44),Z5612,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3022,(R Z6600 u64 64),Z3022,Z3022⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4250,(R (R (R Z7711 u28 28) u64 64) u92 92),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),Z5219,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),(R Z5740 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3211,Z6851,Z3211,Z3211⟩⟩,⟨⟨Z980,(R Z4526 u96 96),Z980,Z980⟩,⟨Z1828,(R Z5363 u96 96),Z1828,Z1828⟩,⟨Z2649,Z5996,Z2649,Z2649⟩,⟨Z3454,Z7082,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R Z7176 u24 24),(R u65 Z25 65)⟩,⟨Z1027,(R Z4548 u96 96),Z1027,Z1027⟩,⟨(R Z1866 u108 108),(R Z5408 u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2705,Z6070,Z2705,Z2705⟩⟩,⟨⟨(R Z190 u72 72),Z3773,(R Z7376 u64 64),(R Z190 u72 72)⟩,⟨Z1187,(R Z4772 u72 72),Z1187,Z1187⟩,⟨Z2136,Z5530,Z2136,Z2136⟩,⟨Z2959,(R Z6476 u24 24),Z2959,Z2959⟩⟩,⟨⟨(R u14 Z477 14),(R Z4011 u72 72),(R (R (R (R Z7642 u24 24) u28 28) u64 64) u92 92),(R u14 Z477 14)⟩,⟨(R Z1410 u92 92),(R (R Z4853 u72 72) u96 96),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2321 109),(R Z5653 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3047,(R Z6730 u64 64),Z3047,Z3047⟩⟩,⟨⟨Z830,Z4366,Z7742,Z830⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5261 u96 96),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2528 49),Z5782,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R Z3312 u96 96) u120 120),Z6918,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R Z7229 u24 24),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),(R Z4658 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u38 Z1943 38),Z5433,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u38 Z2751 38),Z6178,(R u38 Z2751 38),(R u38 Z2751 38)⟩⟩,⟨⟨(R u14 Z261 14),Z3830,(R (R Z7511 u24 24) u64 64),(R u14 Z261 14)⟩,⟨(R u29 Z1255 29),(R (R Z4795 u72 72) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2188 u108 108),Z5569,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2984,(R (R Z6520 u28 28) u92 92),Z2984,Z2984⟩⟩,⟨⟨Z531,(R (R Z4036 u72 72) u120 120),(R Z7673 u24 24),Z531⟩,⟨(R u93 Z1488 93),(R Z4886 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z5692,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z6805 u64 64),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z907,Z4422,(R Z7775 u64 64),Z907⟩,⟨Z1752,Z5296,Z1752,Z1752⟩,⟨Z2575,(R Z5853 u120 120),Z2575,Z2575⟩,⟨Z3333,(R Z6977 u24 24),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R Z7282 u64 64),(R u1 Z91 1)⟩,⟨Z1128,Z4684,Z1128,Z1128⟩,⟨(R u103 Z2021 103),(R Z5462 u96 96),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2812 u39 39),Z6276,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z308,Z3874,Z7552,Z308⟩,⟨Z1332,(R Z4813 u72 72),Z1332,Z1332⟩,⟨(R Z2238 u108 108),Z5591,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3000,Z6564,Z3000,Z3000⟩⟩,⟨⟨Z550,(R Z4211 u96 96),(R (R Z7697 u28 28) u92 92),Z550⟩,⟨(R u29 Z1504 29),(R Z4902 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2471 80),(R (R Z5713 u96 96) u120 120),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3195,(R (R Z6833 u28 28) u92 92),Z3195,Z3195⟩⟩,⟨⟨Z944,Z4487,(R Z7842 u64 64),Z944⟩,⟨(R u103 Z1798 103),(R Z5323 u120 120),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2613 113),Z5954,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3393,Z7011,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3729,(R Z7334 u24 24),(R u65 Z130 65)⟩,⟨Z1161,(R Z4710 u120 120),Z1161,Z1161⟩,⟨Z2048,Z5508,Z2048,Z2048⟩,⟨(R (R Z2865 u24 24) u64 64),Z6396,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3947,(R (R Z7585 u28 28) u92 92),(R (R Z377 u16 16) u24 24)⟩,⟨Z1376,(R Z4833 u72 72),Z1376,Z1376⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5616,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3028,(R Z6626 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R Z4270 u96 96),(R (R Z7721 u28 28) u92 92),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1564 29),Z5230,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),(R Z5744 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3237,Z6859,Z3237,Z3237⟩⟩,⟨⟨Z986,(R Z4530 u96 96),Z986,Z986⟩,⟨Z1834,(R (R Z5369 u96 96) u120 120),Z1834,Z1834⟩,⟨Z2654,Z6008,Z2654,Z2654⟩,⟨Z3460,(R Z7095 u24 24),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,(R (R Z7117 u24 24) u64 64),(R u1 Z4 1)⟩,⟨Z999,(R Z4535 u96 96),Z999,Z999⟩,⟨Z1845,Z5376,Z1845,Z1845⟩,⟨Z2669,(R Z6028 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R Z163 u12 12),Z3741,(R (R Z7344 u28 28) u92 92),(R Z163 u12 12)⟩,⟨(R Z1171 u24 24),(R Z4718 u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z5517 u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u113 Z2927 113),Z6426,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3984 u72 72),(R Z7611 u64 64),(R u65 Z434 65)⟩,⟨Z1386,(R (R Z4838 u72 72) u96 96),Z1386,Z1386⟩,⟨(R u45 Z2304 45),Z5636,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3033,(R Z6688 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4306,(R (R (R Z7726 u28 28) u64 64) u92 92),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1569 29),Z5240,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2516 113),(R (R Z5749 u96 96) u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3255,Z6875,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3534,Z7206,(R u65 Z30 65)⟩,⟨(R Z1037 u92 92),(R Z4575 u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u45 (R u38 Z1879 38) 45),Z5415,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨Z2731,Z6092,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),Z3797,(R Z7489 u24 24),(R u65 Z221 65)⟩,⟨Z1196,(R (R Z4780 u72 72) u120 120),Z1196,Z1196⟩,⟨(R Z2161 u46 46),(R Z5537 u96 96),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2967,(R (R Z6494 u28 28) u92 92),Z2967,Z2967⟩⟩,⟨⟨Z495,(R Z4024 u72 72),(R Z7652 u24 24),Z495⟩,⟨(R u29 Z1470 29),(R (R Z4858 u72 72) u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),(R Z5660 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3052,Z6759,Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4379 u96 96),Z7756,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5266 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z5788,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3317,Z6949,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,(R (R Z7242 u28 28) u92 92),(R u65 Z64 65)⟩,⟨(R u93 Z1088 93),Z4664,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2004 103),Z5442,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2782 u120 120),(R (R Z6192 u28 28) u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z3847,(R (R Z7517 u28 28) u92 92),(R u38 (R u14 Z267 14) 38)⟩,⟨(R u93 Z1287 93),(R Z4800 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2199 44),(R Z5577 u120 120),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2989,(R (R (R Z6530 u28 28) u64 64) u92 92),Z2989,Z2989⟩⟩,⟨⟨(R Z537 u12 12),(R Z4043 u72 72),(R (R Z7684 u24 24) u64 64),(R Z537 u12 12)⟩,⟨(R u93 Z1493 93),(R Z4891 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5699,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6813,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z923,Z4448,Z7804,Z923⟩,⟨(R Z1760 u102 102),(R Z5303 u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2586 49),(R Z5859 u120 120),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3351,(R (R Z6983 u28 28) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3671,Z7311,(R u1 Z102 1)⟩,⟨Z1138,Z4691,Z1138,Z1138⟩,⟨(R u103 Z2027 103),Z5472,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2831,Z6352,Z2831,Z2831⟩⟩,⟨⟨(R u103 Z341 103),Z3879,(R (R (R Z7567 u24 24) u28 28) u92 92),(R u103 Z341 103)⟩,⟨Z1350,(R Z4820 u72 72),Z1350,Z1350⟩,⟨(R u44 Z2244 44),(R Z5602 u96 96),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3009,Z6572,Z3009,Z3009⟩⟩,⟨⟨Z557,Z4226,(R (R Z7703 u28 28) u92 92),Z557⟩,⟨(R u29 Z1509 29),Z5203,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2482 u108 108),(R Z5733 u96 96),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3201,Z6839,Z3201,Z3201⟩⟩,⟨⟨Z962,Z4506,Z962,Z962⟩,⟨Z1818,Z5345,Z1818,Z1818⟩,⟨Z2628,Z5978,Z2628,Z2628⟩,⟨Z3417,(R Z7030 u64 64),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R (R (R Z7127 u28 28) u64 64) u92 92),(R u1 Z18 1)⟩,⟨(R (R Z1015 u24 24) u28 28),(R (R Z4539 u96 96) u120 120),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1851,Z5380,Z1851,Z1851⟩,⟨(R Z2676 u120 120),(R Z6054 u24 24),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R Z167 u12 12),Z3761,(R (R Z7350 u28 28) u92 92),(R Z167 u12 12)⟩,⟨Z1179,Z4727,Z1179,Z1179⟩,⟨(R u109 Z2110 109),(R Z5521 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2939 113),(R (R (R Z6450 u24 24) u28 28) u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3998 u72 72),(R (R (R Z7634 u24 24) u28 28) u92 92),(R u65 Z447 65)⟩,⟨Z1403,(R Z4844 u72 72),Z1403,Z1403⟩,⟨(R u109 Z2314 109),(R Z5643 u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3038,Z6704,Z3038,Z3038⟩⟩,⟨⟨(R u80 Z755 80),Z4342,(R (R Z7730 u28 28) u92 92),(R u80 Z755 80)⟩,⟨(R u93 Z1593 93),(R Z5247 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),Z5768,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3261,Z6887,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z35,Z3542,Z7212,Z35⟩,⟨(R Z1041 u92 92),Z4587,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 Z1917 109),Z5424,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2738,Z6108,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z233 65),Z3818,Z7495,(R u65 Z233 65)⟩,⟨Z1200,(R Z4785 u72 72),Z1200,Z1200⟩,⟨Z2180,(R Z5541 u96 96),Z2180,Z2180⟩,⟨Z2973,(R (R Z6502 u28 28) u92 92),Z2973,Z2973⟩⟩,⟨⟨Z505,(R Z4028 u72 72),(R (R Z7659 u24 24) u64 64),Z505⟩,⟨(R u29 Z1477 29),(R (R Z4864 u72 72) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),Z5667,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u44 Z3066 44),Z6770,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z883,Z4402,(R Z7767 u64 64),Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5273 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z5844,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3321,(R Z6959 u24 24),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R (R Z7246 u28 28) u92 92),(R u65 Z68 65)⟩,⟨(R Z1116 u24 24),Z4672,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2009 103),Z5449,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2787,Z6228,Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3858,(R (R (R Z7521 u28 28) u64 64) u92 92),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1304,(R Z4806 u72 72),Z1304,Z1304⟩,⟨Z2229,(R Z5581 u120 120),Z2229,Z2229⟩,⟨Z2993,Z6538,Z2993,Z2993⟩⟩,⟨⟨(R u76 Z542 76),(R Z4047 u72 72),(R (R Z7689 u28 28) u92 92),(R u76 Z542 76)⟩,⟨(R u93 Z1497 93),(R Z4895 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5703 u120 120),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6820 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z930,Z4458,(R Z7811 u64 64),Z930⟩,⟨Z1765,(R Z5309 u120 120),Z1765,Z1765⟩,⟨(R u49 Z2590 49),(R Z5865 u120 120),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3357,(R (R Z6990 u28 28) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3679,Z7318,(R u65 Z117 65)⟩,⟨Z1143,(R Z4696 u120 120),Z1143,Z1143⟩,⟨(R u38 Z2041 38),Z5493,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2841,Z6364,Z2841,Z2841⟩⟩,⟨⟨(R u103 Z345 103),Z3883,(R Z7575 u24 24),(R u103 Z345 103)⟩,⟨(R Z1355 u92 92),(R Z4824 u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2250 44),(R Z5606 u96 96),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3017,Z6588,Z3017,Z3017⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4242,(R (R Z7708 u28 28) u92 92),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1535 93),Z5212,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2496 49),(R Z5737 u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3207,(R Z6847 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z970,(R Z4514 u96 96),Z970,Z970⟩,⟨(R u44 Z1823 44),Z5351,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2646,(R (R Z5986 u28 28) u92 92),Z2646,Z2646⟩,⟨Z3428,Z7054,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,Z7158,(R u65 Z22 65)⟩,⟨Z1021,(R Z4544 u96 96),Z1021,Z1021⟩,⟨Z1860,(R Z5399 u120 120),Z1860,Z1860⟩,⟨(R Z2680 u120 120),Z6062,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u76 Z182 76),Z3765,(R Z7369 u64 64),(R u76 Z182 76)⟩,⟨Z1183,(R Z4769 u72 72),Z1183,Z1183⟩,⟨(R u109 Z2122 109),Z5527,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2950,(R Z6460 u24 24),Z2950,Z2950⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4007 u72 72) u96 96),(R (R (R Z7639 u24 24) u28 28) u92 92),(R u14 Z465 14)⟩,⟨(R Z1407 u92 92),(R Z4848 u72 72),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2318 109),(R Z5648 u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3044,Z6723,Z3044,Z3044⟩⟩,⟨⟨Z776,Z4352,Z7735,Z776⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5256,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2525 49),Z5776,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3296,Z6903,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,Z7224,(R u1 Z39 1)⟩,⟨(R u29 Z1056 29),Z4652,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u38 Z1936 38),Z5429,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u38 Z2748 38),Z6138,(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨(R u14 Z255 14),Z3826,(R Z7502 u24 24),(R u14 Z255 14)⟩,⟨(R (R (R Z1252 u72 72) u96 96) u120 120),(R Z4789 u72 72),(R (R (R Z1252 u72 72) u96 96) u120 120),(R (R (R Z1252 u72 72) u96 96) u120 120)⟩,⟨(R Z2185 u108 108),Z5550,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2979,(R (R Z6514 u28 28) u92 92),Z2979,Z2979⟩⟩,⟨⟨Z525,(R (R Z4033 u72 72) u120 120),(R Z7664 u24 24),Z525⟩,⟨(R u93 Z1485 93),(R Z4883 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),Z5688,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3083,(R Z6794 u24 24),Z3083,Z3083⟩⟩,⟨⟨Z904,Z4415,Z7772,Z904⟩,⟨(R u38 Z1729 38),Z5293,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2557 113),(R Z5848 u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3326,(R Z6973 u24 24),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z87,Z3639,Z7269,Z87⟩,⟨Z1122,(R Z4680 u120 120),Z1122,Z1122⟩,⟨(R u103 Z2016 103),(R Z5459 u96 96),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2794,(R (R Z6252 u28 28) u92 92),Z2794,Z2794⟩⟩,⟨⟨Z303,Z3866,(R Z7530 u64 64),Z303⟩,⟨Z1327,(R Z4810 u72 72),Z1327,Z1327⟩,⟨Z2235,Z5585,Z2235,Z2235⟩,⟨Z2997,Z6552,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z546 76),Z4202,(R (R Z7694 u28 28) u92 92),(R u76 Z546 76)⟩,⟨(R u29 Z1501 29),(R (R Z4899 u72 72) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z5710 u96 96),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R Z3180 u64 64),(R (R Z6829 u28 28) u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z934,(R Z4472 u96 96),Z7833,Z934⟩,⟨Z1789,(R Z5316 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2604 113),(R Z5869 u120 120),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3385,Z7001,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R Z7331 u64 64),(R u65 Z127 65)⟩,⟨Z1147,Z4702,Z1147,Z1147⟩,⟨(R u38 Z2045 38),(R Z5499 u120 120),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z2861 u64 64),Z6380,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z357,(R Z3895 u72 72),(R (R Z7580 u28 28) u92 92),Z357⟩,⟨(R Z1359 u92 92),(R Z4828 u72 72),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2259 44),(R Z5613 u120 120),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3023,Z6606,Z3023,Z3023⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4254,(R (R Z7718 u28 28) u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5224 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),(R Z5741 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3233 u64 64),(R Z6855 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z983,(R Z4527 u96 96),Z983,Z983⟩,⟨(R u44 Z1829 44),(R Z5366 u96 96),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2651,Z5998,Z2651,Z2651⟩,⟨Z3455,(R (R Z7084 u28 28) u92 92),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,(R (R Z7177 u28 28) u92 92),(R u65 Z26 65)⟩,⟨Z1028,(R Z4550 u96 96),Z1028,Z1028⟩,⟨(R Z1868 u108 108),Z5410,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2708 113),Z6072,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z194,Z3774,Z7383,Z194⟩,⟨Z1191,(R (R Z4773 u72 72) u96 96),Z1191,Z1191⟩,⟨(R u44 Z2150 44),Z5531,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2961,(R Z6480 u24 24),Z2961,Z2961⟩⟩,⟨⟨(R u14 Z478 14),(R Z4012 u72 72),(R Z7643 u24 24),(R u14 Z478 14)⟩,⟨(R Z1411 u92 92),(R (R Z4854 u72 72) u96 96),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2322 109),(R Z5656 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3048,(R Z6736 u24 24),Z3048,Z3048⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4371,Z7743,(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5262 u96 96),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2529 49),(R Z5784 u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3313 u96 96),(R Z6920 u24 24),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R (R Z7237 u24 24) u64 64),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),(R Z4659 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u38 Z1945 38) u46 46),Z5436,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u38 Z2754 38),Z6180,(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z3831,(R (R Z7512 u28 28) u92 92),(R u38 (R u14 Z262 14) 38)⟩,⟨(R u29 Z1260 29),(R Z4796 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2189,Z5571,Z2189,Z2189⟩,⟨Z2985,(R (R Z6522 u28 28) u92 92),Z2985,Z2985⟩⟩,⟨⟨(R Z533 u12 12),(R Z4038 u72 72),(R Z7674 u24 24),(R Z533 u12 12)⟩,⟨(R u93 Z1489 93),(R Z4887 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),(R Z5694 u120 120),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z6806 u24 24),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z908,(R Z4426 u96 96),Z7783,Z908⟩,⟨Z1753,Z5297,Z1753,Z1753⟩,⟨(R u49 Z2576 49),Z5854,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3335,(R Z6978 u24 24),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,Z7307,(R u1 Z92 1)⟩,⟨Z1133,Z4686,Z1133,Z1133⟩,⟨(R u103 Z2022 103),(R Z5463 u96 96),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2827 103),Z6280,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z317,Z3875,Z7555,Z317⟩,⟨(R Z1333 u28 28),(R Z4814 u72 72),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2239 u108 108),Z5593,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3003,(R Z6566 u64 64),Z3003,Z3003⟩⟩,⟨⟨Z551,(R Z4212 u96 96),(R (R Z7699 u28 28) u92 92),Z551⟩,⟨(R u29 Z1505 29),(R Z4903 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2475,(R Z5714 u96 96),Z2475,Z2475⟩,⟨Z3196,(R (R Z6835 u28 28) u92 92),Z3196,Z3196⟩⟩,⟨⟨Z953,Z4491,(R Z7847 u64 64),Z953⟩,⟨Z1799,Z5325,Z1799,Z1799⟩,⟨(R u113 Z2614 113),Z5958,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3395,Z7014,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3732,(R Z7335 u24 24),Z141⟩,⟨Z1164,(R Z4711 u120 120),Z1164,Z1164⟩,⟨Z2049,Z5509,Z2049,Z2049⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6404 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3955,(R (R Z7586 u28 28) u92 92),(R (R Z378 u16 16) u24 24)⟩,⟨Z1380,(R (R Z4834 u72 72) u120 120),Z1380,Z1380⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5632,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3029,Z6656,Z3029,Z3029⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4285,(R (R (R Z7722 u28 28) u64 64) u92 92),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1565 29),(R Z5231 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),(R Z5745 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3242,Z6861,Z3242,Z3242⟩⟩,⟨⟨Z988,(R Z4531 u96 96),Z988,Z988⟩,⟨(R u44 Z1835 44),(R Z5370 u96 96),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2662,Z6012,Z2662,Z2662⟩,⟨Z3462,(R (R Z7096 u28 28) u92 92),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R (R Z7118 u28 28) u92 92),(R u1 Z5 1)⟩,⟨Z1005,(R Z4536 u96 96),Z1005,Z1005⟩,⟨Z1847,Z5377,Z1847,Z1847⟩,⟨Z2670,Z6030,Z2670,Z2670⟩⟩,⟨⟨Z164,Z3756,(R (R Z7345 u28 28) u92 92),Z164⟩,⟨(R Z1172 u24 24),(R Z4719 u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2083,Z5518,Z2083,Z2083⟩,⟨(R u113 Z2928 113),Z6428,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3986 u72 72),Z7618,(R u65 Z440 65)⟩,⟨Z1400,(R Z4839 u72 72),Z1400,Z1400⟩,⟨(R u45 Z2306 45),Z5637,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3034,Z6692,Z3034,Z3034⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4318,(R (R Z7727 u28 28) u92 92),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),(R Z5243 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),(R Z5750 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3258,(R Z6877 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,Z7209,(R u65 Z31 65)⟩,⟨Z1038,Z4582,Z1038,Z1038⟩,⟨(R u45 (R u38 Z1880 38) 45),Z5418,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨Z2734,Z6096,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),Z3799,(R (R Z7490 u28 28) u92 92),(R u65 Z226 65)⟩,⟨Z1197,(R Z4781 u72 72),Z1197,Z1197⟩,⟨Z2170,(R (R Z5538 u96 96) u120 120),Z2170,Z2170⟩,⟨Z2969,(R (R Z6496 u28 28) u92 92),Z2969,Z2969⟩⟩,⟨⟨(R u76 Z499 76),(R Z4025 u72 72),(R Z7654 u24 24),(R u76 Z499 76)⟩,⟨(R u29 Z1472 29),(R Z4861 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2328 109),(R Z5661 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3054,(R Z6763 u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4394,(R Z7758 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5267 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R Z5839 u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3318,Z6950,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,(R (R Z7243 u28 28) u92 92),(R u65 Z65 65)⟩,⟨Z1095,Z4666,Z1095,Z1095⟩,⟨(R u103 Z2006 103),(R Z5443 u96 96),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6212,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3848,(R (R Z7518 u28 28) u92 92),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1292 93),(R Z4801 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2205,Z5578,Z2205,Z2205⟩,⟨Z2990,(R (R (R Z6532 u28 28) u64 64) u92 92),Z2990,Z2990⟩⟩,⟨⟨Z538,(R Z4044 u72 72),(R (R Z7686 u24 24) u64 64),Z538⟩,⟨(R u93 Z1494 93),(R Z4892 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2420 109),Z5700,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6817 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z924,Z4450,Z7805,Z924⟩,⟨(R Z1761 u102 102),Z5306,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2587 49),Z5861,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3352,(R (R Z6984 u28 28) u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3672,Z7314,(R u1 Z103 1)⟩,⟨Z1139,Z4692,Z1139,Z1139⟩,⟨(R u103 Z2028 103),Z5488,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2832 103),(R (R Z6358 u28 28) u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z342 103),Z3880,(R Z7568 u24 24),(R u103 Z342 103)⟩,⟨Z1351,(R Z4821 u72 72),Z1351,Z1351⟩,⟨(R u44 Z2245 44),(R Z5603 u96 96),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3011,Z6578,Z3011,Z3011⟩⟩,⟨⟨Z564,(R Z4238 u120 120),(R (R (R Z7704 u28 28) u64 64) u92 92),Z564⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5204 u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2490 49),(R (R Z5734 u96 96) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3202,Z6840,Z3202,Z3202⟩⟩,⟨⟨Z967,Z4508,Z967,Z967⟩,⟨(R u44 Z1820 44),Z5347,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2633,Z5980,Z2633,Z2633⟩,⟨Z3422,(R Z7035 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,Z7146,(R u65 Z19 65)⟩,⟨Z1016,(R (R Z4540 u96 96) u120 120),Z1016,Z1016⟩,⟨Z1854,Z5381,Z1854,Z1854⟩,⟨(R Z2677 u120 120),(R Z6056 u24 24),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u76 Z175 76),Z3762,(R (R (R Z7352 u28 28) u64 64) u92 92),(R u76 Z175 76)⟩,⟨Z1180,Z4730,Z1180,Z1180⟩,⟨(R u109 Z2115 109),Z5522,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2942,(R (R (R Z6451 u24 24) u28 28) u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z452 65),(R Z4002 u72 72),(R (R (R Z7635 u24 24) u28 28) u92 92),(R u65 Z452 65)⟩,⟨Z1404,(R (R Z4845 u72 72) u120 120),Z1404,Z1404⟩,⟨(R u109 Z2315 109),Z5644,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3041,(R Z6708 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u80 Z756 80),Z4346,(R (R (R Z7731 u28 28) u64 64) u92 92),(R u80 Z756 80)⟩,⟨(R u93 Z1594 93),Z5248,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,(R Z5770 u120 120),Z2522,Z2522⟩,⟨Z3263,(R Z6889 u24 24),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,(R Z7214 u64 64),(R u1 Z36 1)⟩,⟨Z1042,Z4588,Z1042,Z1042⟩,⟨(R u38 Z1927 38),Z5426,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u38 Z2742 38),(R (R Z6126 u28 28) u92 92),(R u38 Z2742 38),(R u38 Z2742 38)⟩⟩,⟨⟨Z244,Z3820,Z7496,Z244⟩,⟨Z1228,(R Z4786 u72 72),Z1228,Z1228⟩,⟨Z2182,Z5544,Z2182,Z2182⟩,⟨Z2975,(R (R Z6504 u28 28) u92 92),Z2975,Z2975⟩⟩,⟨⟨(R Z510 u78 78),(R Z4030 u72 72),(R Z7661 u24 24),(R Z510 u78 78)⟩,⟨(R u29 Z1481 29),(R Z4865 u72 72),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R (R Z2381 u78 78) u102 102),Z5669,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6771,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z894,Z4403,(R Z7768 u64 64),Z894⟩,⟨Z1712,Z5274,Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z5845,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3323,(R (R Z6960 u28 28) u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R (R (R Z7247 u28 28) u64 64) u92 92),(R u65 Z69 65)⟩,⟨(R Z1118 u24 24),Z4674,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2010 103),(R Z5454 u96 96),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2789,Z6240,Z2789,Z2789⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3860,Z7522,(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1307,(R Z4807 u72 72),Z1307,Z1307⟩,⟨Z2230,(R Z5582 u120 120),Z2230,Z2230⟩,⟨Z2994,Z6540,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z543 76),Z4190,(R (R Z7691 u28 28) u92 92),(R u76 Z543 76)⟩,⟨(R u93 Z1498 93),(R Z4896 u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2424 109),(R Z5704 u120 120),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6821 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z931,Z4462,(R Z7814 u64 64),Z931⟩,⟨(R Z1786 u39 39),Z5310,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2591 49),Z5866,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3359,(R (R (R Z6991 u28 28) u64 64) u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,(R Z7319 u64 64),(R u65 Z118 65)⟩,⟨Z1144,Z4697,Z1144,Z1144⟩,⟨(R u38 Z2042 38),(R Z5495 u120 120),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2843,Z6366,Z2843,Z2843⟩⟩,⟨⟨(R u103 Z346 103),Z3884,(R (R Z7577 u24 24) u64 64),(R u103 Z346 103)⟩,⟨(R Z1356 u92 92),(R Z4825 u72 72),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2253 44),(R Z5607 u96 96),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3018,(R Z6598 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4246,(R (R Z7709 u28 28) u92 92),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5215,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u49 Z2505 49),(R Z5738 u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3208,Z6848,Z3208,Z3208⟩⟩,⟨⟨Z971,(R Z4515 u96 96),Z971,Z971⟩,⟨(R u44 Z1826 44),Z5353,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2647,(R (R Z5988 u28 28) u92 92),Z2647,Z2647⟩,⟨Z3451,Z7060,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R Z7166 u64 64),(R u65 Z23 65)⟩,⟨Z1022,(R Z4546 u96 96),Z1022,Z1022⟩,⟨Z1863,Z5400,Z1863,Z1863⟩,⟨(R u49 Z2682 49),Z6064,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z183,Z3767,Z7371,Z183⟩,⟨Z1184,(R Z4770 u72 72),Z1184,Z1184⟩,⟨(R u109 Z2128 109),(R Z5528 u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2953,(R Z6464 u24 24),Z2953,Z2953⟩⟩,⟨⟨(R u14 Z466 14),(R Z4009 u72 72),(R (R (R Z7640 u24 24) u28 28) u92 92),(R u14 Z466 14)⟩,⟨(R Z1408 u92 92),(R (R Z4849 u72 72) u96 96),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2319 109),(R Z5649 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3045,Z6726,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4354 u120 120),Z7738,(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5257,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2526 49),Z5777,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3302,Z6909,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,Z7225,(R u1 Z40 1)⟩,⟨(R u29 Z1057 29),Z4654,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u38 Z1937 38),Z5430,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2749,Z6152,Z2749,Z2749⟩⟩,⟨⟨(R u38 (R u14 Z256 14) 38),Z3827,(R Z7503 u24 24),(R u38 (R u14 Z256 14) 38)⟩,⟨(R (R (R Z1253 u72 72) u96 96) u120 120),(R Z4793 u72 72),(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R (R Z1253 u72 72) u96 96) u120 120)⟩,⟨(R Z2186 u108 108),Z5567,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2982,(R (R Z6516 u28 28) u92 92),Z2982,Z2982⟩⟩,⟨⟨Z529,(R (R Z4034 u72 72) u120 120),(R Z7665 u24 24),Z529⟩,⟨(R u93 Z1486 93),(R Z4884 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),(R Z5689 u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3089,(R (R Z6795 u28 28) u92 92),Z3089,Z3089⟩⟩,⟨⟨Z905,Z4418,Z7773,Z905⟩,⟨(R u38 Z1730 38),(R Z5294 u120 120),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2558 113),(R Z5849 u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3327,(R Z6974 u24 24),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R Z7271 u64 64),(R u1 Z89 1)⟩,⟨Z1124,Z4682,Z1124,Z1124⟩,⟨(R u103 Z2019 103),(R (R Z5460 u96 96) u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2796,Z6256,Z2796,Z2796⟩⟩,⟨⟨Z305,Z3868,Z7533,Z305⟩,⟨(R Z1329 u28 28),(R Z4811 u72 72),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R Z2236 u108 108),Z5586,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2998,Z6556,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z547 76),Z4206,(R (R Z7695 u28 28) u92 92),(R u76 Z547 76)⟩,⟨(R u29 Z1502 29),(R (R Z4900 u72 72) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2469,(R Z5711 u96 96),Z2469,Z2469⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6830 u28 28) u92 92),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z936,Z4474,Z7834,Z936⟩,⟨(R u103 Z1796 103),Z5317,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2605 113),(R Z5870 u120 120),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3386,(R Z7008 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3725,(R (R (R Z7332 u24 24) u28 28) u92 92),(R u65 Z128 65)⟩,⟨Z1148,Z4704,Z1148,Z1148⟩,⟨(R u38 Z2046 38),Z5501,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6384,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z360,Z3923,(R (R Z7582 u28 28) u92 92),Z360⟩,⟨Z1360,(R Z4831 u72 72),Z1360,Z1360⟩,⟨(R u44 Z2263 44),Z5614,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3024,Z6612,Z3024,Z3024⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4261,(R (R Z7719 u28 28) u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),Z5225,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2509 113),(R Z5742 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3234 u64 64),Z6857,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z984,(R Z4528 u96 96),Z984,Z984⟩,⟨(R u44 Z1832 44),(R Z5367 u96 96),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2652,Z6000,Z2652,Z2652⟩,⟨Z3456,Z7085,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3524,Z7202,(R u65 Z27 65)⟩,⟨Z1031,(R Z4551 u96 96),Z1031,Z1031⟩,⟨(R Z1869 u108 108),(R Z5412 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2713 113),Z6078,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3793,(R Z7387 u64 64),(R u1 Z195 1)⟩,⟨Z1192,(R Z4774 u72 72),Z1192,Z1192⟩,⟨(R u44 Z2151 44),(R Z5532 u96 96),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2962,(R Z6484 u24 24),Z2962,Z2962⟩⟩,⟨⟨(R Z483 u12 12),(R Z4021 u72 72),(R Z7644 u24 24),(R Z483 u12 12)⟩,⟨Z1412,(R (R (R Z4855 u72 72) u96 96) u120 120),Z1412,Z1412⟩,⟨(R u109 Z2323 109),(R Z5657 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3049,Z6740,Z3049,Z3049⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4374,Z7745,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5263 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R Z5785 u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R Z3314 u96 96) u120 120),Z6924,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R (R Z7238 u28 28) u92 92),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),(R Z4660 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u38 Z1946 38) u46 46),Z5438,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨Z2769,Z6184,Z2769,Z2769⟩⟩,⟨⟨(R u38 Z263 38),Z3832,(R (R Z7513 u28 28) u92 92),(R u38 Z263 38)⟩,⟨(R u29 Z1261 29),(R Z4797 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u44 Z2193 44),(R Z5573 u120 120),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2986,(R (R Z6524 u28 28) u92 92),Z2986,Z2986⟩⟩,⟨⟨(R Z534 u12 12),(R Z4039 u72 72),(R (R Z7677 u24 24) u64 64),(R Z534 u12 12)⟩,⟨(R u93 Z1490 93),(R Z4888 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),Z5696,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R (R Z6807 u28 28) u92 92),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z920,Z4442,(R Z7786 u64 64),Z920⟩,⟨Z1754,(R Z5299 u120 120),Z1754,Z1754⟩,⟨(R u49 Z2577 49),Z5855,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3337,(R Z6979 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3647,(R Z7308 u24 24),(R u1 Z99 1)⟩,⟨Z1134,Z4687,Z1134,Z1134⟩,⟨(R u103 Z2024 103),Z5466,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2828,(R Z6290 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R Z323 u39 39),Z3876,(R Z7556 u64 64),(R Z323 u39 39)⟩,⟨Z1341,(R (R Z4815 u72 72) u96 96),Z1341,Z1341⟩,⟨(R Z2240 u108 108),(R Z5594 u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3004,(R Z6567 u64 64),Z3004,Z3004⟩⟩,⟨⟨Z554,Z4214,(R (R Z7700 u28 28) u92 92),Z554⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5195,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u80 Z2476 80),(R Z5715 u96 96),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3197,(R (R Z6836 u28 28) u92 92),Z3197,Z3197⟩⟩,⟨⟨Z954,Z4494,(R Z7851 u64 64),Z954⟩,⟨(R u103 Z1808 103),Z5335,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),Z5964,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3397,(R Z7015 u64 64),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z153,Z3733,(R Z7341 u24 24),Z153⟩,⟨Z1167,(R Z4714 u120 120),Z1167,Z1167⟩,⟨Z2050,(R Z5510 u96 96),Z2050,Z2050⟩,⟨(R u49 Z2895 49),(R (R Z6406 u28 28) u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3963,(R (R (R Z7587 u28 28) u64 64) u92 92),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1381 u28 28),(R Z4835 u72 72),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5633,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3030,(R Z6670 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4286,(R (R Z7723 u28 28) u92 92),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1566 29),Z5234,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2513 113),(R Z5746 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3243,(R Z6862 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z989,(R Z4532 u96 96),Z989,Z989⟩,⟨(R u44 Z1836 44),(R Z5371 u96 96),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2663,Z6020,Z2663,Z2663⟩,⟨Z3463,(R (R (R Z7107 u24 24) u28 28) u92 92),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R (R Z7120 u28 28) u92 92),(R u1 Z9 1)⟩,⟨(R (R Z1011 u24 24) u28 28),(R (R Z4537 u96 96) u120 120),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1848,(R Z5378 u120 120),Z1848,Z1848⟩,⟨Z2674,Z6032,Z2674,Z2674⟩⟩,⟨⟨(R Z165 u12 12),Z3758,(R (R Z7347 u28 28) u92 92),(R Z165 u12 12)⟩,⟨(R Z1173 u24 24),Z4722,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 Z2084 45),Z5519,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),Z6432,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3990 u72 72),(R Z7622 u64 64),(R u65 Z441 65)⟩,⟨Z1401,(R Z4842 u72 72),Z1401,Z1401⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z5638,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3035,Z6696,Z3035,Z3035⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4322,(R (R Z7728 u28 28) u92 92),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1591 93),Z5244,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),(R Z5751 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3259,(R Z6882 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3538,Z7210,(R u65 Z32 65)⟩,⟨(R Z1039 u92 92),Z4583,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5419,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2736,(R Z6098 u64 64),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z227 65),Z3800,Z7491,(R u65 Z227 65)⟩,⟨Z1198,(R Z4782 u72 72),Z1198,Z1198⟩,⟨Z2171,(R Z5539 u96 96),Z2171,Z2171⟩,⟨Z2970,(R (R Z6498 u28 28) u92 92),Z2970,Z2970⟩⟩,⟨⟨(R u76 Z500 76),(R Z4026 u72 72),(R Z7657 u24 24),(R u76 Z500 76)⟩,⟨(R u29 Z1473 29),(R Z4862 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),(R Z5662 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u44 Z3055 44),Z6766,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4395,Z7760,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5270,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z5840,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3319,Z6953,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R (R Z7244 u28 28) u92 92),(R u65 Z66 65)⟩,⟨Z1105,Z4667,Z1105,Z1105⟩,⟨(R u103 Z2007 103),Z5447,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z2784 u102 102) u120 120),Z6216,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3854,(R (R Z7519 u28 28) u92 92),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u93 Z1293 93),(R (R Z4802 u72 72) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,Z5579,Z2209,Z2209⟩,⟨Z2991,Z6534,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z539 76),(R Z4045 u72 72),(R (R Z7687 u24 24) u64 64),(R u76 Z539 76)⟩,⟨(R u93 Z1495 93),(R Z4893 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),Z5701,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R (R Z6818 u24 24) u28 28) u92 92),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z926,Z4452,Z7806,Z926⟩,⟨Z1762,(R Z5307 u120 120),Z1762,Z1762⟩,⟨(R u49 Z2588 49),Z5862,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3353,(R (R Z6986 u28 28) u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3675,Z7316,(R u1 Z104 1)⟩,⟨Z1140,(R Z4694 u120 120),Z1140,Z1140⟩,⟨(R u103 Z2029 103),(R Z5490 u120 120),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2833 103),(R (R Z6359 u28 28) u92 92),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z343,Z3881,(R Z7570 u24 24),Z343⟩,⟨Z1353,(R (R Z4822 u72 72) u120 120),Z1353,Z1353⟩,⟨(R u44 Z2247 44),(R (R Z5604 u96 96) u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3012,Z6580,Z3012,Z3012⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4239 u120 120),(R (R Z7706 u28 28) u92 92),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1531 93),Z5207,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2491 49),(R Z5735 u96 96),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3205,Z6842,Z3205,Z3205⟩⟩,⟨⟨Z968,Z4510,Z968,Z968⟩,⟨Z1821,Z5349,Z1821,Z1821⟩,⟨Z2639,(R Z5982 u24 24),Z2639,Z2639⟩,⟨Z3424,(R Z7036 u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,Z7150,(R u65 Z20 65)⟩,⟨Z1018,(R Z4542 u96 96),Z1018,Z1018⟩,⟨Z1856,Z5397,Z1856,Z1856⟩,⟨Z2678,(R (R Z6058 u28 28) u92 92),Z2678,Z2678⟩⟩,⟨⟨(R u76 Z176 76),Z3763,(R Z7361 u64 64),(R u76 Z176 76)⟩,⟨Z1181,Z4732,Z1181,Z1181⟩,⟨(R u109 Z2116 109),Z5525,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2946,(R (R (R Z6452 u24 24) u28 28) u92 92),Z2946,Z2946⟩⟩,⟨⟨Z455,(R (R Z4005 u72 72) u96 96),(R (R (R Z7637 u24 24) u28 28) u92 92),Z455⟩,⟨Z1405,(R Z4846 u72 72),Z1405,Z1405⟩,⟨(R u109 Z2316 109),Z5645,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3042,(R Z6719 u24 24),Z3042,Z3042⟩⟩,⟨⟨(R u80 Z757 80),Z4347,(R (R (R Z7732 u28 28) u64 64) u92 92),(R u80 Z757 80)⟩,⟨(R u93 Z1595 93),Z5253,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2523 49),Z5773,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3291,Z6899,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R (R Z7216 u28 28) u92 92),(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),Z4650,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u38 Z1930 38),(R Z5427 u120 120),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2745,(R (R Z6128 u28 28) u92 92),Z2745,Z2745⟩⟩,⟨⟨Z247,Z3821,(R Z7500 u64 64),Z247⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z4787 u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2183 u108 108),Z5546,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2976,(R (R Z6510 u28 28) u92 92),Z2976,Z2976⟩⟩,⟨⟨Z512,(R Z4031 u72 72),(R Z7662 u24 24),Z512⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4866 u72 72),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2382,Z5670,Z2382,Z2382⟩,⟨Z3079,Z6774,Z3079,Z3079⟩⟩,⟨⟨Z897,Z4404,Z7770,Z897⟩,⟨(R u38 Z1723 38),Z5275,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2555 113),Z5846,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3324,(R (R (R Z6971 u24 24) u28 28) u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,Z7249,(R u65 Z70 65)⟩,⟨(R Z1119 u24 24),Z4676,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2013 103),(R Z5457 u96 96),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2791,(R Z6248 u24 24),Z2791,Z2791⟩⟩,⟨⟨Z300,Z3861,Z7525,Z300⟩,⟨Z1315,(R Z4808 u72 72),Z1315,Z1315⟩,⟨Z2231,(R Z5583 u120 120),Z2231,Z2231⟩,⟨Z2995,Z6546,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z544 76),Z4194,(R (R Z7692 u28 28) u92 92),(R u76 Z544 76)⟩,⟨(R u93 Z1499 93),(R Z4897 u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,Z5706,Z2435,Z2435⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6823 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z932,Z4466,(R Z7816 u64 64),Z932⟩,⟨(R Z1787 u39 39),Z5311,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2602 113),Z5867,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3382,Z6993,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3691,(R (R Z7321 u28 28) u92 92),(R u65 Z125 65)⟩,⟨Z1145,Z4698,Z1145,Z1145⟩,⟨(R u38 Z2043 38),Z5496,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2846,Z6368,Z2846,Z2846⟩⟩,⟨⟨(R Z347 u72 72),Z3885,(R (R Z7578 u28 28) u92 92),(R Z347 u72 72)⟩,⟨(R Z1357 u92 92),(R Z4826 u72 72),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2254 44),Z5611,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3020,(R Z6599 u64 64),Z3020,Z3020⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4248,(R (R Z7710 u28 28) u92 92),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1553,Z5216,Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R (R Z5739 u96 96) u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3209,Z6850,Z3209,Z3209⟩⟩,⟨⟨Z979,(R Z4516 u96 96),Z979,Z979⟩,⟨(R u44 Z1827 44),Z5358,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2648,Z5992,Z2648,Z2648⟩,⟨Z3452,(R Z7067 u64 64),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7174,(R u65 Z24 65)⟩,⟨Z1025,(R Z4547 u96 96),Z1025,Z1025⟩,⟨(R Z1865 u108 108),Z5401,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2688 49),Z6068,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3769,Z7375,(R u76 Z187 76)⟩,⟨Z1186,(R Z4771 u72 72),Z1186,Z1186⟩,⟨Z2133,Z5529,Z2133,Z2133⟩,⟨Z2958,(R Z6472 u24 24),Z2958,Z2958⟩⟩,⟨⟨(R u14 Z476 14),(R Z4010 u72 72),(R (R (R Z7641 u24 24) u28 28) u92 92),(R u14 Z476 14)⟩,⟨(R Z1409 u92 92),(R (R Z4852 u72 72) u96 96),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2320 109),Z5650,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3046,Z6729,Z3046,Z3046⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),Z4362,(R Z7740 u64 64),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5258 u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2527 49),Z5780,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3311 u120 120),(R Z6916 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R (R (R Z7227 u24 24) u28 28) u92 92),(R u1 Z41 1)⟩,⟨Z1065,Z4656,Z1065,Z1065⟩,⟨(R u38 Z1940 38),(R Z5432 u96 96),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u38 Z2750 38),Z6172,(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨(R u14 Z258 14),Z3829,(R Z7506 u24 24),(R u14 Z258 14)⟩,⟨Z1254,(R Z4794 u72 72),Z1254,Z1254⟩,⟨Z2187,(R Z5568 u120 120),Z2187,Z2187⟩,⟨Z2983,(R (R Z6518 u28 28) u92 92),Z2983,Z2983⟩⟩,⟨⟨Z530,(R (R Z4035 u72 72) u120 120),(R (R Z7666 u24 24) u64 64),Z530⟩,⟨(R u93 Z1487 93),(R (R Z4885 u72 72) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),Z5690,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3099 u108 108),Z6801,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z906,Z4419,Z7774,Z906⟩,⟨Z1736,Z5295,Z1736,Z1736⟩,⟨Z2574,Z5851,Z2574,Z2574⟩,⟨Z3328,(R Z6976 u24 24),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,Z7278,(R u1 Z90 1)⟩,⟨Z1127,Z4683,Z1127,Z1127⟩,⟨(R u103 Z2020 103),(R Z5461 u96 96),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2810 u39 39),Z6272,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z306,Z3873,(R Z7538 u64 64),Z306⟩,⟨(R Z1330 u28 28),(R Z4812 u72 72),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2237 u108 108),(R Z5587 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2999,Z6560,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z548 76),(R Z4210 u96 96),(R (R (R Z7696 u28 28) u64 64) u92 92),(R u76 Z548 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z4901 u72 72),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u80 Z2470 80),(R Z5712 u96 96),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6831 u28 28) u92 92),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z941,Z4486,(R Z7841 u64 64),Z941⟩,⟨(R u103 Z1797 103),Z5322,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2612 113),(R Z5871 u120 120),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3392,Z7010,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3726,(R Z7333 u24 24),(R u65 Z129 65)⟩,⟨Z1160,Z4706,Z1160,Z1160⟩,⟨Z2047,(R Z5505 u120 120),Z2047,Z2047⟩,⟨(R (R Z2864 u24 24) u64 64),Z6392,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z366,Z3927,(R (R Z7584 u28 28) u92 92),Z366⟩,⟨Z1375,(R Z4832 u72 72),Z1375,Z1375⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5615,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3026,Z6620,Z3026,Z3026⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4266,(R (R Z7720 u28 28) u92 92),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1557 29),Z5229,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2510 113),(R (R Z5743 u96 96) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3235 u64 64),Z6858,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z985,(R Z4529 u96 96),Z985,Z985⟩,⟨(R u44 Z1833 44),(R Z5368 u96 96),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2653,Z6006,Z2653,Z2653⟩,⟨Z3458,Z7086,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3528,(R Z7203 u24 24),(R u65 Z28 65)⟩,⟨Z1034,Z4566,Z1034,Z1034⟩,⟨(R Z1870 u108 108),(R Z5413 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2719 113),Z6080,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3794,(R Z7391 u64 64),(R u1 Z200 1)⟩,⟨Z1193,(R Z4777 u72 72),Z1193,Z1193⟩,⟨(R u44 Z2152 44),(R Z5535 u96 96),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2964,(R Z6488 u24 24),Z2964,Z2964⟩⟩,⟨⟨(R u76 Z488 76),(R Z4022 u72 72),(R Z7646 u24 24),(R u76 Z488 76)⟩,⟨(R u29 Z1468 29),(R (R Z4856 u72 72) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R Z5658 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3050,Z6746,Z3050,Z3050⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4375,Z7746,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5264 u96 96) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z5786,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R (R Z3315 u96 96) u120 120),(R Z6931 u64 64),(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R (R Z7239 u28 28) u92 92),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z4662,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z5439 u120 120),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨Z2778,(R Z6188 u24 24),Z2778,Z2778⟩⟩,⟨⟨(R u14 Z264 14),Z3835,(R (R Z7514 u28 28) u92 92),(R u14 Z264 14)⟩,⟨(R u93 Z1281 93),(R Z4798 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2197 44),Z5575,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2987,(R (R Z6526 u28 28) u92 92),Z2987,Z2987⟩⟩,⟨⟨(R Z535 u12 12),(R Z4041 u72 72),(R Z7678 u24 24),(R Z535 u12 12)⟩,⟨(R u93 Z1491 93),(R Z4889 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5697,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R (R Z3104 u92 92) u108 108),Z6809,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z921,Z4446,(R Z7790 u64 64),Z921⟩,⟨Z1758,Z5301,Z1758,Z1758⟩,⟨(R u49 Z2578 49),(R Z5857 u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3339,(R (R Z6981 u24 24) u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,(R (R Z7309 u28 28) u92 92),(R u1 Z100 1)⟩,⟨Z1135,Z4688,Z1135,Z1135⟩,⟨(R u103 Z2025 103),(R Z5469 u120 120),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2829 103),(R Z6292 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z326 u39 39),Z3877,(R Z7560 u64 64),(R Z326 u39 39)⟩,⟨Z1342,(R Z4816 u72 72),Z1342,Z1342⟩,⟨Z2241,(R Z5598 u96 96),Z2241,Z2241⟩,⟨Z3005,(R Z6568 u64 64),Z3005,Z3005⟩⟩,⟨⟨Z555,Z4215,(R (R Z7701 u28 28) u92 92),Z555⟩,⟨(R u29 Z1507 29),(R Z5197 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2477 80),(R Z5716 u96 96),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3198,(R (R Z6837 u28 28) u92 92),Z3198,Z3198⟩⟩,⟨⟨Z959,(R Z4498 u120 120),Z959,Z959⟩,⟨(R u103 Z1809 103),(R Z5341 u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),Z5974,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3399,Z7022,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z160,Z3735,(R (R Z7342 u24 24) u64 64),Z160⟩,⟨(R Z1169 u24 24),(R Z4715 u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2055 u39 39),Z5511,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2916,(R (R Z6408 u28 28) u92 92),Z2916,Z2916⟩⟩,⟨⟨(R u1 Z408 1),(R Z3982 u72 72),Z7589,(R u1 Z408 1)⟩,⟨(R Z1382 u28 28),(R Z4836 u72 72),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z5634 u120 120),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3031,Z6676,Z3031,Z3031⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4288,(R (R Z7724 u28 28) u92 92),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u29 Z1567 29),(R Z5236 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2514 113),(R (R Z5747 u96 96) u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3244,Z6869,Z3244,Z3244⟩⟩,⟨⟨Z992,(R Z4533 u96 96),Z992,Z992⟩,⟨Z1837,(R Z5372 u96 96),Z1837,Z1837⟩,⟨Z2664,Z6024,Z2664,Z2664⟩,⟨Z3464,(R Z7110 u24 24),Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38037 ok38037)
