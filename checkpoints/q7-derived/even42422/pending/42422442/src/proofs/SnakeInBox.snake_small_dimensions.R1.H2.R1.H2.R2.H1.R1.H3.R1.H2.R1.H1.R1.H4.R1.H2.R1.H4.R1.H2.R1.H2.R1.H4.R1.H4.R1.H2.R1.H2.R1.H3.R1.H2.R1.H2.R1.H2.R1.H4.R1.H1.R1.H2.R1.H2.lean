import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s37222 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 891813887195267128) (lf 57349)) (node (lf 88859811084653856798556166) (lf 7527091316375616405520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7822338331541218279556) (lf 747682760227078164) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 1062926485121859596) (lf 16443547845) (lf 16443547845))) (node (node (lf 22541129293831) (lf 3408255) (lf 1107999865461997648) (lf 22541129293831)) (node (lf 130303739076749) (lf 9371909852132142661672) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 16846258284) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 8560027921910960783380) (lf 16040911023) (lf 16040911023))) (node (node (lf 96216999387275) (lf 918841537910636588) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339772796967) (lf 7527172397661583638574) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309215443) (lf 1130534363923857512) (lf 16309215443) (lf 16309215443)) (node (lf 1144050111280365750) (lf 1071939182068957206) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14429905047) (lf 1008913531800387648) (lf 14429905047) (lf 14429905047)) (node (lf 2056371) (lf 7896161332227578953792) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 8560181037701221892104) (lf 1827027) (lf 1827027)) (node (lf 3522833) (lf 8707800042780114944038) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335435) (lf 3359063) (lf 9076843020541638803512) (lf 1335435)) (node (lf 1384489) (lf 7896125277042280857616) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 828747553654112278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 6125057700878335901710) (lf 15638257863) (lf 15638257863))) (node (node (lf 13490069641) (lf 864780748316999696) (lf 1108019656671527000) (lf 13490069641)) (node (lf 131403384938639) (lf 8264952087519248678956) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 138001058037816) (lf 130306155323533) (lf 130306155323533)) (node (lf 140753462198504) (lf 7674728321559367811092) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1225023080250851336) (lf 918829986596020270) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 100617327796375) (lf 7822239241346715402292) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 6051171642093026263048) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693418338862694456) (lf 101166076067876) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 19059081228) (lf 963886881576763476) (lf 19059081228) (lf 19059081228)) (node (lf 8523341879) (lf 9371909871923351961676) (lf 8523341879) (lf 8523341879)) (node (lf 17114587351) (lf 6789041407241773760524) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 134152767569976) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 1044942872669519940) (lf 10000343173)) (node (lf 128105521160359) (lf 9371729708147047514152) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745221) (lf 1130534359360454692) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108474212521) (lf 134149948997646) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3020005387) (lf 1008885487811190800) (lf 3020005387) (lf 3020005387)) (node (lf 8929043885775664726162) (lf 8265042159511796252716) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449665551) (lf 1130538759554515012) (lf 7449665551) (lf 7449665551)) (node (lf 958579) (lf 90170020102166) (lf 958579) (lf 958579))) (node (node (lf 5570207763) (lf 1008905283517022260) (lf 5570207763) (lf 5570207763)) (node (lf 4362543159) (lf 7896125296833490157620) (lf 4362543159) (lf 4362543159)) (node (lf 12618104419557713788950) (lf 91268592222216) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9445881521099734106334) (lf 1153022670682914852) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 319523) (lf 7895963147455695224848) (lf 319523) (lf 319523)) (node (lf 21475369016) (lf 137997836812296) (lf 21475369016) (lf 21475369016)) (node (lf 1925349) (lf 747674509863337996) (lf 1925349) (lf 1925349)) (node (lf 3457321) (lf 13959364688) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2617368583) (lf 3359091) (lf 1153035867104346182) (lf 2617368583)) (node (lf 15772000427) (lf 7822284270745919422504) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035209) (lf 1130534359494672422) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726093) (lf 9076734911060837531662) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552835717) (lf 963862690173468712) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322573477) (lf 7896017207143898185774) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 1044949473161969744) (lf 123709085556937) (lf 123709085556937)) (node (lf 134705476960436) (lf 17181098006) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 14295408787) (lf 900825483422728227) (lf 14295408787) (lf 14295408787)) (node (lf 864792845495992488) (lf 9371846809433940754486) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 5973401685) (lf 134149546344456) (lf 5973401685) (lf 5973401685)) (node (lf 3326211) (lf 134151559610406) (lf 3326211) (lf 3326211))) (node (node (lf 125906229469349) (lf 7379481334988652527632) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 936833944040112140) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1153022669072302092) (lf 7852597349) (lf 7852597349)) (node (lf 3375425) (lf 135255768875116) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286739) (lf 3490125) (lf 936849883469054008) (lf 286739)) (node (lf 96218610196615) (lf 9371765723749927010320) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630279) (lf 1130504671472320532) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 9003056020057410568204) (lf 1892455) (lf 1892455))) (node (node (lf 9740205138888510980100) (lf 92369916026920) (lf 9076843033735778336848) (lf 9740205138888510980100)) (node (lf 1062952877763674252) (lf 7084333445201925619756) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928820162573) (lf 16846323828) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144045712696983726) (lf 8560036929110215540756) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 783705509597364358) (lf 1008900885470511148) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 30239992635415) (lf 7822338317239982850094) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 1130537662861443182) (lf 1744981) (lf 1744981)) (node (lf 9372058511608756486326) (lf 8707908120375079010326) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1237141) (lf 918844288233209928) (lf 1237141) (lf 1237141)) (node (lf 9224227824150015983770) (lf 9371909865326282195008) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 9002947931467330224136) (lf 1728715) (lf 1728715)) (node (lf 3293461) (lf 1071947978161979430) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1089541) (lf 3277145) (lf 1153055657374416952) (lf 1089541)) (node (lf 31338833174537) (lf 8265096187314162008080) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964805) (lf 137998776336406) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 6789149494732342476814) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 918813493921341456) (lf 9076897090125446414440) (lf 1138699)) (node (lf 1071961176664260750) (lf 7527091331768779194412) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898132676) (lf 1130537659237564472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140753327947984) (lf 8560226080294565445652) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 114908697059469) (lf 1008901984982138926) (lf 114908697059469) (lf 114908697059469)) (node (lf 135801968320663) (lf 7379562419573154644020) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098995421161226388) (lf 8559928836122088685576) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056435) (lf 11006574628) (lf 2056435) (lf 2056435))) (node (node (lf 19059081228) (lf 1008923977362178134) (lf 19059081228) (lf 19059081228)) (node (lf 12953575607) (lf 9371954913417183887446) (lf 12953575607) (lf 12953575607)) (node (lf 23623114840) (lf 8559955859918876213260) (lf 23623114840) (lf 23623114840)) (node (lf 3490079) (lf 114362363281476) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 8707908145663846449220) (lf 11074117765)) (node (lf 128104447385737) (lf 7527082322370501181480) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852041) (lf 16845684774) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 7674674275065304383502) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167521805) (lf 783718705078321192) (lf 5167521805) (lf 5167521805)) (node (lf 64325255864371) (lf 9371864818334892130348) (lf 64325255864371) (lf 64325255864371)) (node (lf 1712209) (lf 1130517868967493702) (lf 1712209) (lf 1712209)) (node (lf 958549) (lf 91269531746326) (lf 958549) (lf 958549))) (node (node (lf 14161191059) (lf 864791188308672547) (lf 14161191059) (lf 14161191059)) (node (lf 4362543145) (lf 8265096207105371308084) (lf 4362543145) (lf 4362543145)) (node (lf 135804116164759) (lf 747672310840082440) (lf 135804116164759) (lf 135804116164759)) (node (lf 9408965512754617893054) (lf 1062939679261392932) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1368227) (lf 6641602564839673528336) (lf 1368227) (lf 1368227)) (node (lf 12953559225) (lf 1130537656016338952) (lf 12953559225) (lf 12953559225)) (node (lf 1925351) (lf 114358605185036) (lf 1925351) (lf 1925351)) (node (lf 3309875) (lf 135253889826896) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9597689991) (lf 3539321) (lf 1098987168514900038) (lf 9597689991)) (node (lf 1417261) (lf 7527172394363048755240) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 16845832248) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676909) (lf 1098956382189322254) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891648401546) (lf 1008913530189774888) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702591025301) (lf 7379517380278345973806) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432081) (lf 1130538760359821392) (lf 14027432081) (lf 14027432081)) (node (lf 8523800663) (lf 8560117995003019984918) (lf 8523800663) (lf 8523800663))) (node (node (lf 14295670933) (lf 918839882200670272) (lf 14295670933) (lf 14295670933)) (node (lf 172627486720042) (lf 8265096208204882935862) (lf 172627486720042) (lf 172627486720042)) (node (lf 53332287332425) (lf 828737104132898824) (lf 53332287332425) (lf 53332287332425)) (node (lf 3482023) (lf 7305739406784581795878) (lf 3482023) (lf 3482023))) (node (node (lf 125905692565637) (lf 8264925050528321617936) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943860034904130) (lf 1044920335097200652) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693637) (lf 8560172032700990390284) (lf 7315693637) (lf 7315693637)) (node (lf 3506497) (lf 135256305746036) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 9076734934150581715000) (lf 1204357)) (node (lf 100617059360903) (lf 7896071233846752313360) (lf 100617059360903) (lf 100617059360903)) (node (lf 5839052807) (lf 1130531059751780372) (lf 5839052807) (lf 5839052807)) (node (lf 7986864231) (lf 81373390077966) (lf 7986864231) (lf 7986864231))) (node (node (lf 9740205152083120300036) (lf 774708755769425936) (lf 1062977062656868440) (lf 9740205152083120300036)) (node (lf 61026049777679) (lf 7895990184446622285868) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124497688531386380) (lf 2097403) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17248936169) (lf 134150351650836) (lf 17248936169) (lf 17248936169))) (node (node (lf 1187857) (lf 810743593928343587) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 8265096203806836424750) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610133) (lf 6789032397843495747592) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986815065) (lf 91270471270436) (lf 7986815065) (lf 7986815065))) (node (node (lf 12416376969) (lf 1144024267454660680) (lf 12416376969) (lf 12416376969)) (node (lf 105565801316524) (lf 8265060189303468556360) (lf 105565801316524) (lf 105565801316524)) (node (lf 1663131) (lf 1098953083654438920) (lf 1663131) (lf 1663131)) (node (lf 3277079) (lf 9003056034351061729318) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 8707755023276515573828) (lf 4630585349)) (node (lf 57728185999397) (lf 9371954874934276915216) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874311) (lf 1107970730551590934) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 8781397854696597929998) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 954842291477176336) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 7379562415175108132908) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 936856485035114564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 1071938082557329428) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940489) (lf 864790088797028387) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 8265006135112823734324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106587159) (lf 6125057697579801018376) (lf 48934106587159) (lf 48934106587159)) (node (lf 3113068) (lf 134151425392676) (lf 3113068) (lf 3113068))) (node (node (lf 19193643022) (lf 6346436645261274316816) (lf 19193643022) (lf 19193643022)) (node (lf 17114325175) (lf 828747552714588168) (lf 17114325175) (lf 17114325175)) (node (lf 17248821471) (lf 7674521151578461880332) (lf 17248821471) (lf 17248821471)) (node (lf 3260709) (lf 17181474884) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 9003083072441500418116) (lf 13221798021)) (node (lf 1044928033423917192) (lf 7084369471799921393704) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147973) (lf 1130511269750145062) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 1153022669206519822) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167751181) (lf 819747502097350696) (lf 5167751181) (lf 5167751181)) (node (lf 64325255864341) (lf 8265105209906579554348) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223433) (lf 1130531063107223622) (lf 6510223433) (lf 6510223433)) (node (lf 7852433461) (lf 8560036930209727168534) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 900819985864613942) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 9371954894725486215220) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 1153012773199069192) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304291655872) (lf 1153049058962374692) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 29140078370853) (lf 7527046280379342618640) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 738675560435449868) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 17181016076) (lf 1990891) (lf 1990891)) (node (lf 3522869) (lf 15972810840) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10134610055) (lf 3391869) (lf 9003056051943247773766) (lf 10134610055)) (node (lf 59926403915789) (lf 9371846801737359360040) (lf 59926403915789) (lf 59926403915789)) (node (lf 630859) (lf 16845946950) (lf 630859) (lf 630859)) (node (lf 1957999) (lf 1153055654555844622) (lf 1957999) (lf 1957999))) (node (node (lf 1140973579) (lf 810742501865848876) (lf 1140973579) (lf 1140973579)) (node (lf 134702322458773) (lf 8264961095818015064110) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206673) (lf 138004547862616) (lf 15101206673) (lf 15101206673)) (node (lf 140204310421719) (lf 8560181045397803286550) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3691175955) (lf 954868679756505152) (lf 3691175955) (lf 3691175955)) (node (lf 1548443) (lf 7822320312737077985344) (lf 1548443) (lf 1548443)) (node (lf 12691792317210438565960) (lf 7305793433487435923464) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3178761) (lf 8707691956389057855526) (lf 3178761) (lf 3178761))) (node (node (lf 8412490009117514285188) (lf 7379508356586416799760) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747322053) (lf 1130538755796418572) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 891789697939456012) (lf 6778560549) (lf 6778560549)) (node (lf 3195205) (lf 7674728341350577111096) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3342675) (lf 1107986671322464312) (lf 1204359)) (node (lf 8486322024707362447522) (lf 7896107262643771342864) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127008023044231) (lf 1130538756333289492) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798631) (lf 9002677718788222386190) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731907717) (lf 878300893047848976) (lf 140753058463832) (lf 9731907717)) (node (lf 131403384971431) (lf 7379508371979579588652) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 1130512370469748792) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906709713) (lf 828743701202665492) (lf 15906709713) (lf 15906709713))) (node (node (lf 44531361882121) (lf 864786796906020910) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015777091751) (lf 9371954891426951331886) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470319301) (lf 630578720528236552) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852597305) (lf 8560036937906308562980) (lf 7852597305) (lf 7852597305))) (node (node (lf 1515657) (lf 1008918477656555596) (lf 1515657) (lf 1515657)) (node (lf 532543) (lf 9371900862525073948744) (lf 532543) (lf 532543)) (node (lf 14832804045) (lf 9076842994153359736840) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 114361557975096) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 8560226106682844512324) (lf 2483200005)) (node (lf 101716168335525) (lf 8264916056523206393896) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 11007123492) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 108861181181966) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624500363) (lf 963859940119330832) (lf 13624500363) (lf 13624500363)) (node (lf 16308936883) (lf 8265006130714777223212) (lf 16308936883) (lf 16308936883)) (node (lf 5436399631) (lf 1044942876092203076) (lf 5436399631) (lf 5436399631)) (node (lf 16577880243) (lf 9003056024455457079316) (lf 16577880243) (lf 16577880243))) (node (node (lf 936828446616682632) (lf 918833285130780707) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737953558581) (lf 7896107282434980642868) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426781003799) (lf 8560027915313891016712) (lf 65426781003799) (lf 65426781003799)) (node (lf 210015244697662) (lf 8560118002699601379364) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1843393) (lf 7084306408210998558736) (lf 1843393) (lf 1843393)) (node (lf 175926223028280) (lf 1130512367248523272) (lf 175926223028280) (lf 175926223028280)) (node (lf 1153045214564942032) (lf 9002749775282748817420) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211559) (lf 129755660517446) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543577607) (lf 3178861) (lf 8707800060372300988486) (lf 1543577607)) (node (lf 1400875) (lf 8264961092519480180776) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 137999850078246) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742765) (lf 8560181040999756775438) (lf 7315742765) (lf 7315742765))) (node (node (lf 112711552835723) (lf 918826693899681832) (lf 112711552835723) (lf 112711552835723)) (node (lf 11363716797751741530132) (lf 7084360467899201519662) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 44535388905489) (lf 140750777180230) (lf 44535388905489) (lf 44535388905489)) (node (lf 134706416615604) (lf 114359276273686) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 5704425477) (lf 1008906383028650038) (lf 5704425477) (lf 5704425477)) (node (lf 106115288703145) (lf 7896071254737473241142) (lf 106115288703145) (lf 106115288703145)) (node (lf 1108007568553853078) (lf 114358336749576) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3219847) (lf 108862791794726) (lf 3219847) (lf 3219847))) (node (node (lf 99517413531813) (lf 9371720687753653223440) (lf 99517413531813) (lf 99517413531813)) (node (lf 680003) (lf 1130504670935449612) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 8560117989505461846028) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 134155988795496) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3506557) (lf 1044949469739286608) (lf 13355901063)) (node (lf 95119232770189) (lf 9371864816135868874792) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772246155) (lf 2056280) (lf 15772246155) (lf 15772246155)) (node (lf 8523735087) (lf 8559964871516177481748) (lf 8523735087) (lf 8523735087))) (node (node (lf 3154255887) (lf 878307491996762156) (lf 3154255887) (lf 3154255887)) (node (lf 9002839869819446395028) (lf 7822284274044454305838) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102158438002440724053245970) (lf 138005219033176) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140204310323383) (lf 9076734915458884042774) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12282159251) (lf 963875879145463872) (lf 12282159251) (lf 12282159251)) (node (lf 1564827) (lf 7822338327135587500096) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 9002893888271801679880) (lf 1810643) (lf 1810643)) (node (lf 3326217) (lf 8560181054193896308774) (lf 3326217) (lf 3326217))) (node (node (lf 30239724216359) (lf 8264952072126085890064) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111478853765) (lf 828747553117241358) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 8560226075896518934540) (lf 15638241445) (lf 15638241445)) (node (lf 3342661) (lf 9002893914660080746552) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 8560181064089500958776) (lf 155653)) (node (lf 88859811120682653817520134) (lf 7822239221555506102288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 1130494775867523092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 1098955282677694476) (lf 16443547813) (lf 16443547813))) (node (node (lf 40133315338247) (lf 3441023) (lf 140751447720016) (lf 40133315338247)) (node (lf 846771849111306380) (lf 9371954888128416448552) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551710733) (lf 15973179502) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114718383) (lf 6789149498030877360148) (lf 17114718383) (lf 17114718383))) (node (node (lf 96216999387271) (lf 954857689941966892) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339772698647) (lf 7896107279136445759534) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 1130537662458789992) (lf 14430134419) (lf 14430134419)) (node (lf 1144050111280234678) (lf 1098960780235833366) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 118209782145171) (lf 1144019869408149568) (lf 118209782145171) (lf 118209782145171)) (node (lf 1400987) (lf 8265096213702441074752) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 1153030365385375752) (lf 1827019) (lf 1827019)) (node (lf 3178773) (lf 8781587019075087368230) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3424599) (lf 1153049060304551992) (lf 1597579)) (node (lf 31338833174565) (lf 8265060158517142978576) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575395639430) (lf 1130504671606538262) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 90169483231246) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261177481) (lf 864770297789153296) (lf 140753863868504) (lf 110512261177481)) (node (lf 855780147877691534) (lf 9371756731943835041836) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306960629957) (lf 1044936279022436408) (lf 130306960629957) (lf 130306960629957)) (node (lf 130857723298000) (lf 891794095985967124) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1225023080250834952) (lf 954858784151683107) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 135801968418983) (lf 7896026217641687826484) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653364932) (lf 6124958618387998687240) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1693418338057388088) (lf 107763145932836) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 19059081228) (lf 1008922875703066708) (lf 19059081228) (lf 19059081228)) (node (lf 516143) (lf 9371954907919625748556) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 8559928838321111941132) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 135252279214136) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 1062957271447437380) (lf 11074084997)) (node (lf 128104447402121) (lf 6715425583125804515368) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166948361) (lf 1130537657895387172) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638012073) (lf 135249460641806) (lf 15638012073) (lf 15638012073))) (node (node (lf 5167489035) (lf 1008913528579162128) (lf 5167489035) (lf 5167489035)) (node (lf 1482805) (lf 9371846803936382615596) (lf 1482805) (lf 1482805)) (node (lf 1504262754050588742) (lf 140750642962500) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 7852679253) (lf 7305649325995941199894) (lf 7852679253) (lf 7852679253))) (node (node (lf 3422740499) (lf 1008905279020490804) (lf 3422740499) (lf 3422740499)) (node (lf 3825655849) (lf 8265060178308352278580) (lf 3825655849) (lf 3825655849)) (node (lf 12618104419557713690646) (lf 6789149491433807593480) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 9445881521099734106302) (lf 891802892078989348) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 352291) (lf 8264898028930557345808) (lf 352291) (lf 352291)) (node (lf 12953575609) (lf 1044920334828765192) (lf 12953575609) (lf 12953575609)) (node (lf 1990885) (lf 9076545758776975998988) (lf 1990885) (lf 1990885)) (node (lf 3457325) (lf 127557308317776) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617434119) (lf 3252619) (lf 1044943972181147718) (lf 2617434119)) (node (lf 11745452171) (lf 7896071247040891846696) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249747652) (lf 1130537658029604902) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726061) (lf 1044913185855569934) (lf 15906726061) (lf 15906726061))) (node (node (lf 774698310208405636) (lf 963877533915988008) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103916265447589) (lf 8264952088618760306734) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027432137) (lf 1130531063778312272) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 7231952421693516349462) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283283) (lf 900825483422752832) (lf 117110136283283) (lf 117110136283283)) (node (lf 516147) (lf 7822338321638029361206) (lf 516147) (lf 516147)) (node (lf 53332287348809) (lf 17180983304) (lf 53332287348809) (lf 53332287348809)) (node (lf 3350935) (lf 135251071254566) (lf 3350935) (lf 3350935))) (node (node (lf 125905424130181) (lf 7527055287578597376016) (lf 125905424130181) (lf 125905424130181)) (node (lf 1613893) (lf 1130517865075179532) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 7305793435686459179020) (lf 7047258181) (lf 7047258181)) (node (lf 3408193) (lf 17181802604) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 8560226100085774745656) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 7379562399781945344016) (lf 127005338443943) (lf 127005338443943)) (node (lf 5839069255) (lf 1130511268542185492) (lf 5839069255) (lf 5839069255)) (node (lf 7449944167) (lf 9076842996352382992396) (lf 7449944167) (lf 7449944167))) (node (node (lf 79791760605864921497911300) (lf 98966985793588) (lf 9076897076931306881104) (lf 79791760605864921497911300)) (node (lf 8707709974640019669132) (lf 7379481350381815316524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 16510050422) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960233) (lf 9002758786880050085908) (lf 16040960233) (lf 16040960233))) (node (node (lf 95667176464522) (lf 1008913530458210348) (lf 95667176464522) (lf 95667176464522)) (node (lf 65424633258007) (lf 7896125293534955274286) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158293) (lf 1130538762775740532) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986913385) (lf 9003056025554968707094) (lf 7986913385) (lf 7986913385))) (node (node (lf 10134659209) (lf 954873085252239432) (lf 10134659209) (lf 10134659209)) (node (lf 12953559221) (lf 9371954901322555981888) (lf 12953559221) (lf 12953559221)) (node (lf 2056403) (lf 9076734907762302648328) (lf 2056403) (lf 2056403)) (node (lf 3326229) (lf 1098969576328855590) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3342681) (lf 7674737355146901635140) (lf 872488965)) (node (lf 57728185999399) (lf 9371900831738748370960) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 1130531059885998102) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 7674593210272011567118) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 918823943845543952) (lf 1153055660595642472) (lf 1006739467)) (node (lf 1071961176664227982) (lf 7822239236948668891180) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8117504253868195217548) (lf 1130538758749208632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852679219) (lf 9002947938064399990804) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956873) (lf 1008913530592428078) (lf 9731956873) (lf 9731956873)) (node (lf 7010591510958326464662) (lf 7527136372163099492404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 9076437670186895654920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056427) (lf 127554355527716) (lf 2056427) (lf 2056427))) (node (node (lf 157234323701774) (lf 1144031964036055126) (lf 157234323701774) (lf 157234323701774)) (node (lf 12953575599) (lf 747682759421771784) (lf 12953575599) (lf 12953575599)) (node (lf 23623114832) (lf 9076464693983683182604) (lf 23623114832) (lf 23623114832)) (node (lf 3522847) (lf 13154058308) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3228003) (lf 9003056050843736145988) (lf 13221601413)) (node (lf 128105521160329) (lf 7822230227550390878248) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 828753601303609382) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 828740402667782158) (lf 15906726091) (lf 15906726091))) (node (node (lf 42334217707533) (lf 810740295393411107) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412501) (lf 7896161321232462676012) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 108862053744710) (lf 5436448841) (lf 5436448841)) (node (lf 958517) (lf 6789149499130388987926) (lf 958517) (lf 958517))) (node (node (lf 14161207443) (lf 864791194952532022) (lf 14161207443) (lf 14161207443)) (node (lf 11511056563710617616424) (lf 9371900851529957670964) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 135804653068487) (lf 8560036922513145774088) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249067233) (lf 1098968476817227812) (lf 17249067233) (lf 17249067233))) (node (node (lf 1400995) (lf 6715389541134645952528) (lf 1400995) (lf 1400995)) (node (lf 17248559293) (lf 1130538755527983112) (lf 17248559293) (lf 17248559293)) (node (lf 1990887) (lf 9395961868) (lf 1990887) (lf 1990887)) (node (lf 3326259) (lf 17181573200) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 140750776631366) (lf 10134560903)) (node (lf 24741897609229) (lf 7822320299542938452008) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044949476249747592) (lf 13154607172) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906480301) (lf 140747018534926) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828891447050372) (lf 1144006675268616232) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915996881045) (lf 7527091332868290822190) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206729) (lf 140754334384208) (lf 15101206729) (lf 15101206729)) (node (lf 8523800631) (lf 9002839852772854530070) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283269) (lf 918841539252813888) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564861) (lf 8265105215404137693238) (lf 1564861) (lf 1564861)) (node (lf 6510288981) (lf 8560117987306438590472) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 7674674288259443916838) (lf 3514795) (lf 3514795))) (node (node (lf 125906229436549) (lf 9371729694952907980816) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 1130531059214909452) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 9002893890470824935436) (lf 7315693605) (lf 7315693605)) (node (lf 3522881) (lf 17181868148) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1044936275599753272) (lf 1335429)) (node (lf 127005875364007) (lf 9371810759746200797200) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 1130533258775068692) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 7305577264003856629774) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731907719) (lf 878296495001272336) (lf 1071984262045827160) (lf 9731907719)) (node (lf 11142112669538808283150) (lf 8264925065921484406828) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912724082885) (lf 882806692436803640) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040927441) (lf 17181081620) (lf 16040927441) (lf 16040927441))) (node (node (lf 9346855575561) (lf 810743601377476654) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104703966975552176150) (lf 9371900848231422787630) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 7231754255613330292744) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986815033) (lf 6789149506826970382372) (lf 7986815033) (lf 7986815033))) (node (node (lf 1220745) (lf 954875276826345539) (lf 1220745) (lf 1220745)) (node (lf 1564735) (lf 9371864833728054919240) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 140746615881736) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293463) (lf 1153049059096592422) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409392645) (lf 3473755) (lf 9002902928456405270596) (lf 1409392645)) (node (lf 57727112224777) (lf 7379472340983537303592) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453641) (lf 1130538756467507222) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 1153012773601722382) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 954852740864573456) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 7527136367765052981292) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854109071898083468) (lf 1130517868833275972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662547) (lf 1098959680724205588) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697043081) (lf 864790095440904244) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651826838) (lf 9371810779537410097204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 90169080578056) (lf 65426915254343) (lf 65426915254343)) (node (lf 25502318700) (lf 135250937036836) (lf 25502318700) (lf 25502318700))) (node (node (lf 157234323701774) (lf 6420223621556246741008) (lf 157234323701774) (lf 157234323701774)) (node (lf 17114325167) (lf 1130504670667014152) (lf 17114325167) (lf 17114325167)) (node (lf 15101305041) (lf 675616915825278988) (lf 15101305041) (lf 15101305041)) (node (lf 3309861) (lf 114362497499206) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7231862348606289805445) (lf 3211625) (lf 1153055658179723332) (lf 7231862348606289805445)) (node (lf 8560118005452542083208) (lf 7379517376979811090472) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 110514274869385) (lf 891803996086911014) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 9002893891570336563214) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000834017446539126980612) (lf 864783491727163427) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987297813) (lf 9371909854331165917228) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436416017) (lf 1071965573368102982) (lf 5436416017) (lf 5436416017)) (node (lf 134706483601589) (lf 101165136543766) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3556941843) (lf 963870386754863158) (lf 3556941843) (lf 3556941843)) (node (lf 106115288719529) (lf 7379562420672666271798) (lf 106115288719529) (lf 106115288719529)) (node (lf 999917328870719638) (lf 101164197019656) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162371) (lf 1153055656032239652) (lf 3162371) (lf 3162371))) (node (node (lf 88255274378863047984037892) (lf 7822194185559232315408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 10403020812) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 7231952416195958210572) (lf 1925315) (lf 1925315)) (node (lf 3408183) (lf 16375513176) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 9076843028238220197958) (lf 11208351879)) (node (lf 1351104630041640972) (lf 7822338313941447966760) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 876619) (lf 13959913552) (lf 876619) (lf 876619)) (node (lf 8523735147) (lf 82473304375316) (lf 8523735147) (lf 8523735147))) (node (node (lf 1140973575) (lf 819749701120606252) (lf 1140973575) (lf 1140973575)) (node (lf 6936804533563976614036) (lf 9371765740242601426990) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1008921229187940496) (lf 130852286480472) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140204310421687) (lf 9002902903167637831702) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5838659603) (lf 954870336271843392) (lf 5838659603) (lf 5838659603)) (node (lf 2056381) (lf 7896107289032050409536) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 7674728314962298044424) (lf 680011) (lf 680011)) (node (lf 3211529) (lf 9002839861568947552294) (lf 3211529) (lf 3211529))) (node (node (lf 8412526037914533249156) (lf 7527082309176361648144) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 747682759824424974) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 8560181039900245147660) (lf 15906709733) (lf 15906709733)) (node (lf 3227973) (lf 882806687940509752) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 140749837107256) (lf 1335431)) (node (lf 8486285992611741450374) (lf 8265042144118633463824) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575462789314) (lf 1130494776001740822) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6912794663) (lf 82472901722126) (lf 6912794663) (lf 6912794663))) (node (node (lf 11342520453) (lf 819734300642795536) (lf 1071986461069115480) (lf 11342520453)) (node (lf 131403384971407) (lf 7527082324569524437036) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871693) (lf 936849887965347896) (lf 130305886871693) (lf 130305886871693)) (node (lf 17248919761) (lf 8560117993903508357140) (lf 17248919761) (lf 17248919761))) (node (node (lf 1224988445433233416) (lf 864786790463569966) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107859607) (lf 7084369478396991160372) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 8559919828922833928200) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852466233) (lf 8707610890496253411364) (lf 7852466233) (lf 7852466233))) (node (node (lf 101165137297544) (lf 1008918479804039244) (lf 101165137297544) (lf 101165137297544)) (node (lf 8523358271) (lf 8265105225299742343240) (lf 8523358271) (lf 8523358271)) (node (lf 123160135106764) (lf 1153049057083326472) (lf 123160135106764) (lf 123160135106764)) (node (lf 3473693) (lf 12348751928) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 8707800059272789360708) (lf 4630683653)) (node (lf 92919941079177) (lf 7084333443002902364200) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933703852101) (lf 16845668388) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257833) (lf 114358739402766) (lf 15638257833) (lf 15638257833))) (node (node (lf 7453250302387237781643) (lf 963877532305375248) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 9371810775139363586092) (lf 12282388627) (lf 12282388627)) (node (lf 7449747471) (lf 1130531062973005892) (lf 7449747471) (lf 7449747471)) (node (lf 16309182643) (lf 9076843000750429503508) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 954862087988478004) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 8265042163909842763828) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426780905495) (lf 8707601867903835865096) (lf 65426780905495) (lf 65426780905495)) (node (lf 210015244632126) (lf 8707691955289546227748) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 15033958544) (lf 7379454313390888255504) (lf 15033958544) (lf 15033958544)) (node (lf 175926223028280) (lf 936833943771676680) (lf 175926223028280) (lf 175926223028280)) (node (lf 843811) (lf 9076536751577721241612) (lf 843811) (lf 843811)) (node (lf 3260711) (lf 134153707094086) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 8781587036667273412678) (lf 2617319431)) (node (lf 3154485291) (lf 9371765736944066543656) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035269) (lf 1044926383417786406) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693613) (lf 1153030365788028942) (lf 7315693613) (lf 7315693613))) (node (node (lf 95117487743109) (lf 918841537642201128) (lf 95117487743109) (lf 95117487743109)) (node (lf 11363716797751741415444) (lf 7379508373079091216430) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 53331750395921) (lf 140754334302278) (lf 53331750395921) (lf 53331750395921)) (node (lf 134706416484532) (lf 10067050518) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 5704687637) (lf 1008913531129298998) (lf 5704687637) (lf 5704687637)) (node (lf 12953526453) (lf 8265006136212335362102) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 9127526408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 114360350015526) (lf 3260675) (lf 3260675))) (node (node (lf 95119098552453) (lf 6641611572038928285712) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 882790748511567884) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 8707691942095406694412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 135255500439656) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 1062963868517204048) (lf 13356032135)) (node (lf 130303739125925) (lf 7896161319033439420456) (lf 130303739125925) (lf 130303739125925)) (node (lf 1053954476615417994) (lf 15570526312) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 17114718443) (lf 6125057704176870785044) (lf 17114718443) (lf 17114718443))) (node (node (lf 122891) (lf 900814488306286627) (lf 122891) (lf 122891)) (node (lf 9002857884217955877012) (lf 7896071250339426730030) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 17181139032) (lf 14430150867) (lf 14430150867)) (node (lf 140204310192311) (lf 1153035863883120662) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14429642899) (lf 1008911876090232867) (lf 14429642899) (lf 14429642899)) (node (lf 2056383) (lf 7896125303430559924288) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 1153029265873731592) (lf 1810635) (lf 1810635)) (node (lf 3178765) (lf 9002902911963730853926) (lf 3178765) (lf 3178765))) (node (node (lf 30239724199943) (lf 9371756716550672252944) (lf 30239724199943) (lf 30239724199943)) (node (lf 125908377247941) (lf 936833944174329870) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 9076734909961325903884) (lf 16443613413) (lf 16443613413)) (node (lf 3162439) (lf 9076680890955053170744) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286727) (lf 3391821) (lf 9002902921859335503928) (lf 286727)) (node (lf 88859811120685952352403462) (lf 7896026197850478526480) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 10403086356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 1107962482066653196) (lf 15369543845) (lf 15369543845))) (node (node (lf 40134926016521) (lf 3506559) (lf 8781695128555888640080) (lf 40134926016521)) (node (lf 1062952877763674276) (lf 6641611587432091074604) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928820162629) (lf 16846274670) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773485231) (lf 7305658332095684329492) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 783705509597364358) (lf 954870334929666092) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424767508519) (lf 8265042160611307880494) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309182611) (lf 1130538761970434152) (lf 16309182611) (lf 16309182611)) (node (lf 1112522164304265398) (lf 1107967979624792086) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782145159) (lf 1144019866924638272) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056363) (lf 9371900858127027437632) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 936823495189987336) (lf 2056415) (lf 2056415)) (node (lf 3195157) (lf 1044926379995103270) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3178841) (lf 1153051259327840312) (lf 1597587)) (node (lf 22542605918217) (lf 9371864802941729341456) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 1130512368188047382) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 8560027918612425900046) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490266249) (lf 900809545336029200) (lf 140753998102616) (lf 13490266249)) (node (lf 1071961176664260774) (lf 7084369473998944649260) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121509793800333) (lf 1130531062167699512) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753462198480) (lf 8560181044298291658772) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 79724190736521) (lf 954858784151855150) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015642742935) (lf 8264961099116549947444) (lf 105015642742935) (lf 105015642742935)) (node (lf 990909030104334484) (lf 78074452492296) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1693417238545760312) (lf 108862657576996) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 2326548) (lf 1008922877850550356) (lf 2326548) (lf 2326548)) (node (lf 8523341871) (lf 8265105231896812109908) (lf 8523341871) (lf 8523341871)) (node (lf 193520556769360) (lf 81373255860236) (lf 193520556769360) (lf 193520556769360)) (node (lf 3440927) (lf 17181376568) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 1098986069003272260) (lf 13221568645)) (node (lf 101716168319113) (lf 7084360464600666636328) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 1130538757407031332) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 17181032462) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1140957189) (lf 1144003925214478352) (lf 1140957189) (lf 1140957189)) (node (lf 31339638579237) (lf 7822338316140471222316) (lf 31339638579237) (lf 31339638579237)) (node (lf 1504246260973486094) (lf 140754334285892) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7852679221) (lf 738672808166719510) (lf 7852679221) (lf 7852679221))) (node (node (lf 5570224147) (lf 1008913530995081268) (lf 5570224147) (lf 5570224147)) (node (lf 4362543157) (lf 9371864822732938641460) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164807) (lf 7305658325498614562824) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445881521099733975230) (lf 8560181053094384680996) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 417827) (lf 9371702673355143708688) (lf 417827) (lf 417827)) (node (lf 141300197744825) (lf 1130531058946473992) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 101164465455116) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 129756331606096) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764917767) (lf 3424633) (lf 1062958370959065158) (lf 4764917767)) (node (lf 15772016811) (lf 8265006128515753967656) (lf 15772016811) (lf 15772016811)) (node (lf 936859236700815496) (lf 1130538757541249062) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307900154029) (lf 1062927584633487374) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918813498284261508) (lf 1008898681950502947) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973625493) (lf 9371756733043346669614) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912724066449) (lf 1130533262801600592) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800691) (lf 7674674279463350894614) (lf 8523800691) (lf 8523800691))) (node (node (lf 12147925125) (lf 918839882200645667) (lf 12147925125) (lf 12147925125)) (node (lf 516139) (lf 8265060179407863906358) (lf 516139) (lf 516139)) (node (lf 6510288983) (lf 7231952413996934955016) (lf 6510288983) (lf 6510288983)) (node (lf 3416479) (lf 17181229094) (lf 3416479) (lf 3416479))) (node (node (lf 99517413499013) (lf 7822203192758487072784) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 85221547114508) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 7674728317161321299980) (lf 7047258149) (lf 7047258149)) (node (lf 3440961) (lf 134156391448686) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 8707800052675719594040) (lf 1106053)) (node (lf 100616656707719) (lf 7527136352371890192400) (lf 100616656707719) (lf 100616656707719)) (node (lf 4899528711) (lf 1130517865612050452) (lf 4899528711) (lf 4899528711)) (node (lf 7047274567) (lf 1153049057351761932) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205152082650513412) (lf 123156241842243) (lf 1153055658985029712) (lf 9740205152082650513412)) (node (lf 1062952877763625100) (lf 7527055302971760164908) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12249124497688531386436) (lf 16846340214) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17248936173) (lf 101165002326036) (lf 17248936173) (lf 17248936173))) (node (node (lf 95667176464518) (lf 1144008871808172067) (lf 95667176464518) (lf 95667176464518)) (node (lf 65424633159703) (lf 8265060175009817395246) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610181) (lf 140754334679156) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913369) (lf 9076843001849941131286) (lf 7986913369) (lf 7986913369))) (node (node (lf 1237129) (lf 963880284506996808) (lf 1237129) (lf 1237129)) (node (lf 12953559213) (lf 7822338331533634011208) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 1153035862943596552) (lf 1728667) (lf 1728667)) (node (lf 3162391) (lf 140748629147686) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 891820484265033796) (lf 1409359877)) (node (lf 57727112241161) (lf 8265105194513416765456) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 1071941933532561430) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 747675609374965774) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033287691) (lf 918813493921603600) (lf 1153056760107286632) (lf 5033287691)) (node (lf 8781505959233624260750) (lf 8264961094718503436332) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707800064226900869260) (lf 891820488761327684) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986896979) (lf 1044916484390453268) (lf 7986896979) (lf 7986896979))) (node (node (lf 114908697059465) (lf 1144009973803499566) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651925158) (lf 7822284277342989189172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653250196) (lf 6124994647185017716744) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 25502318700) (lf 129753378816036) (lf 25502318700) (lf 25502318700))) (node (node (lf 19193315342) (lf 1144037461594194016) (lf 19193315342) (lf 19193315342)) (node (lf 17114341567) (lf 10402988040) (lf 17114341567) (lf 17114341567)) (node (lf 193520556769360) (lf 82472767504396) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178789) (lf 127556503011396) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 1153049061109858372) (lf 11074183301)) (node (lf 828755251310133384) (lf 8264952085320225423400) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745161) (lf 1130504672680280102) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 8560117990604973473806) (lf 15906726059) (lf 15906726059))) (node (node (lf 3020005381) (lf 810740302842593320) (lf 3020005381) (lf 3020005381)) (node (lf 31339638464533) (lf 8265096202707324796972) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 138001997561926) (lf 6510223437) (lf 6510223437)) (node (lf 7852433461) (lf 7305658333195195957270) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161436819) (lf 864791188510081078) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719541) (lf 8265105214304626065460) (lf 106115288719541) (lf 106115288719541)) (node (lf 122609976533143) (lf 8707610875103090622472) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249067201) (lf 8707908128071660404772) (lf 17249067201) (lf 17249067201))) (node (node (lf 1466531) (lf 7084324422609508073488) (lf 1466531) (lf 1466531)) (node (lf 17248559289) (lf 140754333794312) (lf 17248559289) (lf 17248559289)) (node (lf 1892547) (lf 134149814779916) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 15570108504) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 8707908146763358076998) (lf 11208302727)) (node (lf 59926403964965) (lf 7896107275837910876200) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044949476249731208) (lf 16845930564) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307497500845) (lf 9003056021156922195982) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891648401540) (lf 783720904101576748) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702859460773) (lf 7822239238048180518958) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709085524113) (lf 127553751547992) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986667575) (lf 7674737329858134196246) (lf 7986667575) (lf 7986667575))) (node (node (lf 954862087049461892) (lf 954868679756480547) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548467) (lf 9371954895824997842998) (lf 1548467) (lf 1548467)) (node (lf 5973385289) (lf 8707691939896383438856) (lf 5973385289) (lf 5973385289)) (node (lf 3547567) (lf 828753596807315494) (lf 3547567) (lf 3547567))) (node (node (lf 6641602578041397330052) (lf 6715425569931664982032) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 1071941932861472780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 1153029266142167052) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 17181884534) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3162451) (lf 1071957873766629432) (lf 1597573)) (node (lf 127005338427527) (lf 7527172381168909221904) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023060679) (lf 1130534358286712852) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 666610816082149390) (lf 7449927719) (lf 7449927719))) (node (node (lf 11342520455) (lf 783715955024183312) (lf 1099005860212703320) (lf 11342520455)) (node (lf 11142328850567594852366) (lf 6715425585324827770924) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724082829) (lf 1130511270958104632) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248936145) (lf 7231952420594004721684) (lf 17248936145) (lf 17248936145))) (node (node (lf 44531361898509) (lf 819750800632234030) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407757334) (lf 8265105211006091182126) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308436063486623812) (lf 7305541231908302716936) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986683961) (lf 7305658340891777351716) (lf 7986683961) (lf 7986683961))) (node (node (lf 1515669) (lf 954875284275494988) (lf 1515669) (lf 1515669)) (node (lf 4362592311) (lf 7896161336625625464904) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 8707908112678497615880) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 107764488110136) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 1153030369411907652) (lf 2483134469)) (node (lf 57728185999369) (lf 7527046293573482151976) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745223) (lf 747687708499165220) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047028777) (lf 101164599672846) (lf 7047028777) (lf 7047028777))) (node (node (lf 11476787339) (lf 954870333050617872) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 7822284272944942678060) (lf 12282405043) (lf 12282405043)) (node (lf 5436432399) (lf 107762542116932) (lf 5436432399) (lf 5436432399)) (node (lf 16443662515) (lf 140747421188116) (lf 16443662515) (lf 16443662515))) (node (node (lf 14026940557) (lf 878307492533633076) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 7527172400960118521908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 6789140484234552836104) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 17181212708) (lf 2089087) (lf 2089087))) (node (node (lf 1581201) (lf 6641584550441164013584) (lf 1581201) (lf 1581201)) (node (lf 1144019871287656622) (lf 882790748243132424) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 17248821469) (lf 8559964867118130970636) (lf 17248821469) (lf 17248821469)) (node (lf 3326245) (lf 13288276038) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3309929) (lf 936857580050448454) (lf 1105927)) (node (lf 1044936279962468488) (lf 7527091329569755938856) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107132035271) (lf 1130512369261789222) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 7674737325460087685134) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743115) (lf 864783498371137576) (lf 95117487743115) (lf 95117487743115)) (node (lf 11363446580124630417428) (lf 9371954890327439704108) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6510223377) (lf 1130534361642156102) (lf 6510223377) (lf 6510223377)) (node (lf 134705544077493) (lf 107762206408726) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5704425491) (lf 963877534855512118) (lf 5704425491) (lf 5704425491)) (node (lf 12953526455) (lf 7527136373262611120182) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951382) (lf 107761266884616) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3187075) (lf 101166210285606) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414891845003001860) (lf 7895981161854204739600) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 16845471756) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 7674674273965792755724) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 16509747288) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3441021) (lf 1153049061244076102) (lf 13355835527)) (node (lf 1351139264859291684) (lf 7896125290236420390952) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 15772262603) (lf 16846028880) (lf 15772262603) (lf 15772262603)) (node (lf 7449960495) (lf 7305586274501646270484) (lf 7449960495) (lf 7449960495))) (node (node (lf 3154255887) (lf 864785690750451747) (lf 3154255887) (lf 3154255887)) (node (lf 9002857885867424759972) (lf 7379562416274619760686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 138004682096728) (lf 1728595) (lf 1728595)) (node (lf 135805995245751) (lf 936831191771381782) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5838921751) (lf 963875879145439267) (lf 5838921751) (lf 5838921751)) (node (lf 1564851) (lf 8265042170506912530496) (lf 1564851) (lf 1564851)) (node (lf 23220338762) (lf 882780299661443080) (lf 23220338762) (lf 23220338762)) (node (lf 3260681) (lf 7674728331454972461094) (lf 3260681) (lf 3260681))) (node (node (lf 8412526040113556504708) (lf 7822230214356251344912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 10403037198) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 9076689873965052117004) (lf 16443580645) (lf 16443580645)) (node (lf 3260741) (lf 8707746009480191049784) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 8707908139066776682552) (lf 1597575)) (node (lf 8486322021408760414342) (lf 9371846788543219826704) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 963880284776317062) (lf 10403102742) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040927463) (lf 7674521152677973508110) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490004101) (lf 819744752043212816) (lf 1099008059235991640) (lf 13490004101)) (node (lf 105015105872015) (lf 7822230229749414133804) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323589) (lf 1130517868027969592) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248886993) (lf 9002839851673342902292) (lf 17248886993) (lf 17248886993))) (node (node (lf 10035389073414974177288) (lf 878307492130979886) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802102669479) (lf 7379517383576880857140) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 9076428662987640897544) (lf 134705007206597) (lf 134705007206597)) (node (lf 7047159865) (lf 9002758795676143108132) (lf 7047159865) (lf 7047159865))) (node (node (lf 1269907) (lf 1144026463994478659) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 9371954905720602493000) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 1153055654153191432) (lf 15101321431) (lf 15101321431)) (node (lf 3490077) (lf 127555697705016) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 9002947964452679057476) (lf 4630814725)) (node (lf 128104447402149) (lf 7379481348182792060968) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 1130504672546062372) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241481) (lf 9530179598) (lf 15638241481) (lf 15638241481))) (node (node (lf 1155085) (lf 1008885487810928656) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 7527172396562072010796) (lf 16308953267) (lf 16308953267)) (node (lf 5033746447) (lf 1130534361507938372) (lf 5033746447) (lf 5033746447)) (node (lf 9224480056519836713138) (lf 1153049057888632852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 954870335466537012) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 9371846808334429126708) (lf 3825655861) (lf 3825655861)) (node (lf 12618104419557713788998) (lf 9002749773083725561864) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1720444884563640382) (lf 9002839860469435924516) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1335331) (lf 7527028265980833103888) (lf 1335331) (lf 1335331)) (node (lf 175926223028280) (lf 1130517864806744072) (lf 175926223028280) (lf 175926223028280)) (node (lf 106994141370981130044981282) (lf 91268860657676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309863) (lf 135253218738246) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 9002947965552190685254) (lf 4764803079)) (node (lf 11745468587) (lf 7379562412976084877352) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 1130531060959739942) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315497005) (lf 936826793724870670) (lf 7315497005) (lf 7315497005))) (node (node (lf 112709673787525) (lf 954855490918711336) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973740197) (lf 7527082325669036064814) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750363153) (lf 114359611883600) (lf 53331750363153) (lf 53331750363153)) (node (lf 1103514964915290292) (lf 127553416003606) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10182981059645083369476) (lf 1144014371850010678) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416622761) (lf 9371810780636921724982) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348821) (lf 127552476479496) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293443) (lf 11140792358) (lf 3293443) (lf 3293443))) (node (node (lf 125905692598437) (lf 6715398548333900709904) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 1130511268005314572) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 9002839847275296391180) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 17181769832) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 1071971067906162768) (lf 7305658333200028598407)) (node (lf 103915460010125) (lf 8265096200508301541416) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 16846225512) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 90169885884436) (lf 16040943791) (lf 16040943791))) (node (node (lf 122887) (lf 918828892922937388) (lf 122887) (lf 122887)) (node (lf 9002857885867424645268) (lf 8265006131814288850990) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309199059) (lf 17181925464) (lf 16309199059) (lf 16309199059)) (node (lf 135805189939383) (lf 1044917583902081046) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12282159239) (lf 1008911880586788928) (lf 12282159239) (lf 12282159239)) (node (lf 1466539) (lf 8265060184905422045248) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 7674737322161552801800) (lf 2056413) (lf 2056413)) (node (lf 3408145) (lf 936839987864404006) (lf 3408145) (lf 3408145))) (node (node (lf 56628540203047) (lf 7084369458605781860368) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747289221) (lf 1130531059349127182) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 1153035863212032012) (lf 15906676933) (lf 15906676933)) (node (lf 3211591) (lf 1153029269094957112) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548871) (lf 3457357) (lf 1153030368606601272) (lf 548871)) (node (lf 100617059377319) (lf 8264961079325340647440) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670172895966150788) (lf 828747553519894548) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 140746884317196) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9740061023700435124228) (lf 3539327) (lf 9003056057440805912656) (lf 9740061023700435124228)) (node (lf 1062944631225090188) (lf 6715398563727063498796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388872717) (lf 16375832692) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 747678907909849108) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 79174434898054) (lf 963864889196724268) (lf 79174434898054) (lf 79174434898054)) (node (lf 65424767508503) (lf 9371846805035894243374) (lf 65424767508503) (lf 65424767508503)) (node (lf 8929188018558074372242) (lf 1130537662727225452) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144050110474928310) (lf 140747555405846) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 963870385950048390) (lf 1144021520621748288) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056347) (lf 8265105220901695832128) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 8560226073697495678984) (lf 1826971) (lf 1826971)) (node (lf 3277077) (lf 1062940778773020710) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 9076897063737167347768) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 7896161305839299887120) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 85222218203158) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 91268994875406) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454313395251101828) (lf 900827137522073616) (lf 1153051262549065832) (lf 7379454313395251101828)) (node (lf 1071952929991475342) (lf 7379517379178834346028) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886822541) (lf 1130533261190987832) (lf 130305886822541) (lf 130305886822541)) (node (lf 140753462165712) (lf 936830092259754004) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 9731956877) (lf 1008901980485435427) (lf 9731956877) (lf 9731956877)) (node (lf 135802505322663) (lf 9371765743541136310324) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653364884) (lf 6789041405042750504968) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2089211) (lf 114360215797796) (lf 2089211) (lf 2089211))) (node (node (lf 2326540) (lf 1144030862041055299) (lf 2326540) (lf 2326540)) (node (lf 1040447) (lf 9371954912317672259668) (lf 1040447) (lf 1040447)) (node (lf 193520556769360) (lf 666609716570521612) (lf 193520556769360) (lf 193520556769360)) (node (lf 3473695) (lf 108864805060676) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 140750642413636) (lf 10000375941)) (node (lf 128105521160357) (lf 7379508369780556333096) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333810761) (lf 11141341222) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 7231952417295469838350) (lf 7449976939) (lf 7449976939))) (node (node (lf 3020038157) (lf 774711505823563816) (lf 3020038157) (lf 3020038157)) (node (lf 31339638579221) (lf 8265060173910305767468) (lf 31339638579221) (lf 31339638579221)) (node (lf 1504262754050588686) (lf 936857584546742342) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 958565) (lf 8560027923010472411158) (lf 958565) (lf 958565))) (node (node (lf 12013707411) (lf 1144013272338382900) (lf 12013707411) (lf 12013707411)) (node (lf 3825639465) (lf 7896161325630509187124) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 7674593206973476683784) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099197104318) (lf 1044925280483475492) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1351843) (lf 6420241635954756255760) (lf 1351843) (lf 1351843)) (node (lf 17248559295) (lf 1130534357481406472) (lf 17248559295) (lf 17248559295)) (node (lf 1876131) (lf 108861046964236) (lf 1876131) (lf 1876131)) (node (lf 3506479) (lf 134154378182736) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 1071965570348023878) (lf 4765048839)) (node (lf 15771984011) (lf 9371810772940340330536) (lf 15771984011) (lf 15771984011)) (node (lf 8560226109437932765320) (lf 12349300792) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676941) (lf 1071934784022446094) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046280383705464964) (lf 1008898686447255592) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702591025317) (lf 7084369475098456277038) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206733) (lf 1130537660848177232) (lf 15101206733) (lf 15101206733)) (node (lf 8523800679) (lf 828744800714293270) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295408773) (lf 918839888039215168) (lf 14295408773) (lf 14295408773)) (node (lf 417835) (lf 9371864823832450269238) (lf 417835) (lf 417835)) (node (lf 5973401673) (lf 7674674271766769500168) (lf 5973401673) (lf 5973401673)) (node (lf 3449251) (lf 7231952430489609371686) (lf 3449251) (lf 3449251))) (node (node (lf 125906229502117) (lf 7895990169053459496976) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336097181701) (lf 137998105247756) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852630117) (lf 882782498684698636) (lf 7852630117) (lf 7852630117)) (node (lf 3473729) (lf 17181818990) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 9002947957855609290808) (lf 1138821)) (node (lf 127005875314855) (lf 7822284257551779889168) (lf 127005875314855) (lf 127005875314855)) (node (lf 6912925767) (lf 137998642118676) (lf 6912925767) (lf 6912925767)) (node (lf 7047274535) (lf 1153055654421626892) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205152083120300038) (lf 756694357259911184) (lf 1153056758496673872) (lf 9740205152083120300038)) (node (lf 1433647) (lf 7822203208151649861676) (lf 1433647) (lf 1433647)) (node (lf 12248998395249496195084) (lf 2097307) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040960209) (lf 127553281785876) (lf 16040960209) (lf 16040960209))) (node (node (lf 95667109314694) (lf 1144008874291871788) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407855654) (lf 7896161322331974303790) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972254741) (lf 76974940848136) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913337) (lf 1153055655092715542) (lf 7986913337) (lf 7986913337))) (node (node (lf 1515671) (lf 1008916280780783688) (lf 1515671) (lf 1515671)) (node (lf 12685058221) (lf 7896125307828606435400) (lf 12685058221) (lf 12685058221)) (node (lf 2056395) (lf 1044909887320686600) (lf 2056395) (lf 2056395)) (node (lf 3211543) (lf 8781695105466144456742) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 8560181070686570725444) (lf 2483101701)) (node (lf 31338833158153) (lf 9371909838938003128336) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852103) (lf 1130537656955863062) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 8560036925811680657422) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 918841536031588368) (lf 1153056760912593012) (lf 9597722763)) (node (lf 1466419) (lf 9371765739143089799212) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 1130512371275055172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13651122103080490516530) (lf 1062930883168370708) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 14026940559) (lf 819754099167117364) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651925142) (lf 7896071253637961613364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 7305586267904576503816) (lf 1761367) (lf 1761367)) (node (lf 3113076) (lf 130852890460196) (lf 3113076) (lf 3113076))) (node (node (lf 19193643030) (lf 1144037463741677664) (lf 19193643030) (lf 19193643030)) (node (lf 12819292335) (lf 16845438984) (lf 12819292335) (lf 12819292335)) (node (lf 15101321425) (lf 7305586270103599759372) (lf 15101321425) (lf 15101321425)) (node (lf 3195173) (lf 134153572876356) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 1153051260133146692) (lf 13221666949)) (node (lf 1044936279962468516) (lf 9371756729744811786280) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912455614661) (lf 882796796832153638) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943819) (lf 9002839848374808018958) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167489029) (lf 810740296400142376) (lf 5167489029) (lf 5167489029)) (node (lf 64325255864357) (lf 9371900847131911159852) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448785) (lf 1044943975603830854) (lf 5436448785) (lf 5436448785)) (node (lf 7852564533) (lf 747680007421476886) (lf 7852564533) (lf 7852564533))) (node (node (lf 7748434236364146507923) (lf 878307492667850806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974313) (lf 9371909858729212428340) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116066455) (lf 9002758780282980319240) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248821441) (lf 9003056033251550101540) (lf 17248821441) (lf 17248821441))) (node (node (lf 1351717) (lf 7379472327789397770256) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 1130484879725854732) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 135249326424076) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 15838576728) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355786375) (lf 3375485) (lf 8781695123058330501190) (lf 13355786375)) (node (lf 59926403964941) (lf 8265042157312772997160) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 13288824902) (lf 1663051) (lf 1663051)) (node (lf 1067481769849749676) (lf 1153049057485979662) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1171471) (lf 878297596391964716) (lf 1171471) (lf 1171471)) (node (lf 134702859460757) (lf 7896026214343152943150) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027399313) (lf 138004279394392) (lf 14027399313) (lf 14027399313)) (node (lf 69826975031351) (lf 891795195497594902) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237015) (lf 954868685058244672) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 7527172407557188288576) (lf 1548459) (lf 1548459)) (node (lf 6510288969) (lf 1153022668803866632) (lf 6510288969) (lf 6510288969)) (node (lf 3383707) (lf 8560118003799113007142) (lf 3383707) (lf 3383707))) (node (node (lf 8412526040113757855906) (lf 7084360451406527102992) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943859833552900) (lf 1130537656284774412) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 7674737324360576057356) (lf 7852564517) (lf 7852564517)) (node (lf 3178821) (lf 7305793459875714990136) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3277139) (lf 1098979471933505592) (lf 1138823)) (node (lf 6715398561535624495238) (lf 7822320286348798918672) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 118210990497927) (lf 1130537656821645332) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 8559955861018387841038) (lf 7986798663) (lf 7986798663))) (node (node (lf 13490004103) (lf 810737552788455440) (lf 1108013059601662040) (lf 13490004103)) (node (lf 96218744414351) (lf 7084360466799689891884) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 891813891691561016) (lf 130305886871749) (lf 130305886871749)) (node (lf 17248919785) (lf 7674674278363839266836) (lf 17248919785) (lf 17248919785))) (node (node (lf 44531361898505) (lf 864786790262095907) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107957927) (lf 9371909855430677545006) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308436063486623764) (lf 7674476113383164837896) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852597337) (lf 747687704002871332) (lf 7852597337) (lf 7852597337))) (node (node (lf 12416360585) (lf 963882483530252364) (lf 12416360585) (lf 12416360585)) (node (lf 4362592303) (lf 8265096218100487585864) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 9003056017858387312648) (lf 15101305037) (lf 15101305037)) (node (lf 3391773) (lf 108863999754296) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 936856480538820676) (lf 4630618117)) (node (lf 10920940896786378440712) (lf 7822194198753371848744) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 48933166964745) (lf 1130494776941264932) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282128667113555558440) (lf 107761669537806) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624270987) (lf 963849490866135056) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 7896071249239915102252) (lf 12148170899) (lf 12148170899)) (node (lf 7449747527) (lf 138001863344196) (lf 7449747527) (lf 7449747527)) (node (lf 16577880275) (lf 8707908119275567382548) (lf 16577880275) (lf 16577880275))) (node (node (lf 14026940553) (lf 900818892459933748) (lf 14026940553) (lf 14026940553)) (node (lf 1515577) (lf 7822320306140008218676) (lf 1515577) (lf 1515577)) (node (lf 65426915254295) (lf 738665111585325064) (lf 65426915254295) (lf 65426915254295)) (node (lf 210015244697710) (lf 7231952429390097743908) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1843345) (lf 6715371526736136437776) (lf 1843345) (lf 1843345)) (node (lf 1581121) (lf 1130511267736879112) (lf 1581121) (lf 1581121)) (node (lf 17248821457) (lf 90169349013516) (lf 17248821457) (lf 17248821457)) (node (lf 3162407) (lf 127556637229126) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 8560226107782356140102) (lf 1006706695)) (node (lf 1044936279962452104) (lf 7822239234749645635624) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912455614601) (lf 91269867700262) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742797) (lf 891790797451083790) (lf 7315742797) (lf 7315742797))) (node (node (lf 112709673787531) (lf 900812295390167080) (lf 112709673787531) (lf 112709673787531)) (node (lf 11363716797751741530148) (lf 6715425586424339398702) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53331750395977) (lf 1130538759688732742) (lf 53331750395977) (lf 53331750395977)) (node (lf 134706416615636) (lf 108861718052886) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3556941829) (lf 1008906378532012067) (lf 3556941829) (lf 3556941829)) (node (lf 12416639145) (lf 7822284278442500816950) (lf 12416639145) (lf 12416639145)) (node (lf 1108003719927611542) (lf 108860778528776) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195139) (lf 107763280150566) (lf 3195139) (lf 3195139))) (node (node (lf 88255274414894044026257412) (lf 8264916043329066860560) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614467) (lf 828747552983023628) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 828739303156154380) (lf 1990851) (lf 1990851)) (node (lf 3277113) (lf 2097240) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208417415) (lf 3473789) (lf 1153055658313941062) (lf 11208417415)) (node (lf 1351139264859291660) (lf 8265060171711282511912) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 13758980235) (lf 1269848) (lf 13758980235) (lf 13758980235)) (node (lf 8523735143) (lf 675621313871790100) (lf 8523735143) (lf 8523735143))) (node (node (lf 139279) (lf 864785697394393132) (lf 139279) (lf 139279)) (node (lf 9002857885867424759956) (lf 7527136368864564609070) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 138005084799064) (lf 5839167571) (lf 5839167571)) (node (lf 140204310323415) (lf 8560226081394077073430) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10256777044238822162438) (lf 963875884313002048) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564843) (lf 9371846814931498893376) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 8560172030501967134728) (lf 1827037) (lf 1827037)) (node (lf 3293449) (lf 891803991590617126) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 7896017190651223769104) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 16845488142) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 936825694213242892) (lf 15638241477) (lf 15638241477)) (node (lf 3293509) (lf 8781532985775163473976) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 9003056044246666379320) (lf 1204363)) (node (lf 8486322024707295297670) (lf 7822338300747308433424) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035937878814244998) (lf 16845553686) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 675618015336906766) (lf 16577798375) (lf 16577798375))) (node (node (lf 11342585993) (lf 864770297587589136) (lf 140753326932056) (lf 11342585993)) (node (lf 131404458746023) (lf 7896017206044386557996) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724033677) (lf 101165472350264) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153052362330144976) (lf 1153022669609173012) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1225023080250851340) (lf 918829986595848227) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135802102669463) (lf 7527091336166825705524) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 1152998479547695112) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693418338862825528) (lf 1153012775078117412) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1269899) (lf 963886879429279828) (lf 1269899) (lf 1269899)) (node (lf 516151) (lf 8265105227498765598796) (lf 516151) (lf 516151)) (node (lf 17114603743) (lf 78074720927756) (lf 17114603743) (lf 17114603743)) (node (lf 3522845) (lf 130854232637496) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 1153035866970128452) (lf 9463472261)) (node (lf 101716168335497) (lf 8264925063722461151272) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120437257) (lf 1130512369127571492) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241449) (lf 127552879132686) (lf 15638241449) (lf 15638241449))) (node (node (lf 1140957195) (lf 1008895936393117712) (lf 1140957195) (lf 1140957195)) (node (lf 16308920467) (lf 7822320301741961707564) (lf 16308920467) (lf 16308920467)) (node (lf 7449698319) (lf 1130537660042870852) (lf 7449698319) (lf 7449698319)) (node (lf 2007157) (lf 1153055654958497812) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 963869287243235380) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558569) (lf 7822338320538517733428) (lf 35737953558569) (lf 35737953558569)) (node (lf 12617969311018801217558) (lf 1153011673687425032) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 141304358953199) (lf 9076626836764408348708) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 303139) (lf 7822176171160722800656) (lf 303139) (lf 303139)) (node (lf 21475369022) (lf 85221278679048) (lf 21475369022) (lf 21475369022)) (node (lf 1892581) (lf 7674593209172499939340) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 17181491270) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543626759) (lf 3482023) (lf 9076734941847163109446) (lf 1543626759)) (node (lf 11611234443) (lf 7527136365566029725736) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 1071947981182058534) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429720636300764741676) (lf 8560226076996030562318) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112711552868493) (lf 954870334661230632) (lf 112711552868493) (lf 112711552868493)) (node (lf 99517816152213) (lf 7822230230848925761582) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396644407632368042000) (lf 138002668650576) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1103514964915290292) (lf 135249997512726) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12147925139) (lf 1144021519950659638) (lf 12147925139) (lf 12147925139)) (node (lf 12953526441) (lf 8265042165009354391606) (lf 12953526441) (lf 12953526441)) (node (lf 48934106603593) (lf 130851011411976) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 127554489745446) (lf 3318163) (lf 3318163))) (node (node (lf 99517145063557) (lf 7084333429808762830864) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 891797947766325260) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 9076626823570268815372) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 134156257230956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3383707) (lf 1098992666073038928) (lf 1122313)) (node (lf 130304812884133) (lf 8265105207707556298792) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710789) (lf 15838961772) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718439) (lf 738671708655091732) (lf 17114718439) (lf 17114718439))) (node (node (lf 385039) (lf 918828887084392492) (lf 385039) (lf 385039)) (node (lf 1499191) (lf 9371810776238875213870) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 1130533264412213352) (lf 14295916691) (lf 14295916691)) (node (lf 1144050111280365782) (lf 1062931982679998486) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 14429642887) (lf 1008911876090257472) (lf 14429642887) (lf 14429642887)) (node (lf 1466523) (lf 9371864829330008408128) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 891787498916200456) (lf 1810587) (lf 1810587)) (node (lf 3457297) (lf 8560226090190170095654) (lf 3457297) (lf 3457297))) (node (node (lf 88859811120685952419553314) (lf 7379517363785671557136) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670172896167502018) (lf 1130493676355878932) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 1044912086343942156) (lf 15906676901) (lf 15906676901)) (node (lf 3260743) (lf 7674737348549831868472) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p37222 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x71c02481ec8dc30e648c846db8dc2170c36d51f790ee1f0e42f87c2a3eb18140fa51f38a36164a8f8c0af01c547be35886d8a3db1ac430086d8a3d71a2435151e9875e0caa727c5d9004d39368f68e4c9bbb47a48f791eb20f1375e7048dd71bb21c5c6ee4e4d9c96393438b8e4ea3df47a480551eda3da1c7438c8e68a3db398c38d8e6ca3d71c6c84348578fbe215a704ce091c061c646ff4e098e3a1c6c70441d3837e00d413881d2a3d347a483f8719201147a638e8717201d479e35891daa3cb1c9c3a847078d621b72381c7030b961c1a8f1c1c9043f18b410f51e1875644e28efc3db0b2a165c20351dd910e1f761b487ed0fb91f5643387d4a3b7189439f8700a3b30a14146825f01c9475e38086ff0652154a18fc31f0aa5475605780e4a3a7067c07251d189fa1af28e7c0af020d47360e5825f004d472e1828202a143006c2ed5027a04e1c6438b9018a04f409c38e90a0a3930f540338412a38f0ad41c451c58e1e1c3480951c3839218a42ed51c1821a1dc28dfc6cb0d9227d28dec86d0ee546ee08688508ff71fec435877090fb21f443f881aa37332243858c8ca36f097415151b599520b3460b51b38a2a46c643a881d90ce20728d7c045080946b62ed87290d6e164a8d5c1bf2242075a432c8750e421d9e3b3886487d70f4c1f551a990d61fea8d3c30514a546960df81d28d671ca435951a387a6178c21e83ea8d671acc2c951a1859a179401c81d481db097405a810481d303a400780eca32346442d4519f8b320fc4255519d8e4e168437d8744a3371d0c18e82aaa3330e8c07f81b0a32f0e5c1df51958cba1cc28c9c5ab23230efc8c7c84110861fa28c6c3ad0e8d462e2a09189a2461e928c3c5a90a2206928c2c1c70086180c173824503e545fe02784008eb3007c00c81068eaf002c3ac8756892b193c23d40e781661254073442380f2108a8bec5ab228f1cec7e4d0c51075108e1ee854f0c56108a76ec54f22fd3b561d987489ce717dc1ff478983920c6c120821c8ebf17940e940059f920164002805d1dad020e1d88742800b3f2408c8059000a3b62040c75f0f11001602d80051f92016476440058c5e3f2402c805b00ba01548a387b5089e3b7476d8ed51f9201640e480810106015438e87111da63b7c18e821d000a06547394fc9823201747e4917d1f65460e28c851d0b2546062d181baa2ff0ca48af517d9f9201740c78f971f6a1c747db869d1f7d45ee05a8297020945e615e8388a2ef1664257516f856a0cb27e4c18f1f92046402d80551eb63d547ae87b50e3a3d7a808d16f2012402c3889010a2df45bc83c8715211145be38e871321013f268b781191f9145d61ee818108451d263938748a2e70edc0dd47d790ba1f5a8b7c0550c5e0f74211854f00aa1ed40c78fdb9fb645bc7cd91718e263f528b7c7110e3a3e8a8b6c3db038e0144013516b89f6164a8b4c2e105da0e228b3c5fd09460ffa8b2c5fd0946101a3c2c86d0f09458e1c581baa2c3181402884028fef20e43fb47af90da1eba8afc6b10e091ed622a81478c424572003c147071100162f18007000a0004287871d07da3b4c3fb82390ebe3b043d980c703a51d8e3b187b48f171d8c3c540bb833e02ea7e4c05900b6017402a8fb31db23d6c1ee818f0c5e3f247cc482990ba20a28abc0b7020d44968ab8c788f4344943d04fdb9f3a3f3438a8fda883b0f7420e515d87ba107a8a3ced707ba451a8adc6270c5e0a928acc111037545161ee9144a2af1c44646515583b6009a8a9c36f05513f26211854f1f821c547e45151803e061a89ed13d0f41453e33882a8a29b13148a5c7690f4d1dbe3b787a0a2931c9c10f86290c5a1d228a3ced71d924516317841ea28718b410e51418392087a89fc74d079d44f643f883aa27705840b38026a273097415451378b32149289ac3dd084544ce1ee862f084544c60e4862f043d44be27d852a901721fc405478790ba1e1a42dc86310b544b635886d68fa344742b8476d8eda1f42895c86d0fe144a6317821c904321fc410480fa1e220f23b4c769101d1dbe3b7883b0b55449e438883ca24b21fc43751238ece208a890c7f710721eca88fc38d21fd44763f8886d104d1e5e41e87658eca1e5c0d247438e4e1d0a88dc7f110da214a88cc19f020d445e1cd83a515e944563e7886710e9444e12e82a4a223097433681dd0509443e2df8700a21b1dac43c510b817a195487f51098c4a1c02883d0c510dd441643890f6a2070cd41be82aca203072c0e68388a1ff097414447b78f6e21ac3f750fd88ee164a87dc069014e003c08350f980e2041a87bc6cb0e5d43d63b4877f023d43ce3f190f190e61e5a877d0dd077543b60ec838f050543ae3f187cd90e61f32874c3df07c2164a873c56109ee145a872c1510d7e149a871c2b521bd438607b90d0a1bf09741c78388a1bb21c43f150db8c021012086c86b0f6d042e0858017021943663f083baa1af221c423c3bb0fd71db43f547558eaa211c2de47c590be1f1286ac4fb0a4d21c64398870a1a701a408350d187320efc867c1b1219b1f84865c87f0f4143260d890c7910a1ea642187a8a18b21fc43e50c3871e0a12860c3bf217f21f443f87e0a17b0efc85dc0c70fd21e760d3876b8ed61e7285cc0c7216f069c08f90b58f2e21cc3be50b3873206ba858c4750951) (ReplayFast.packedGroup 6 0x8b493644ad895a15ec25952dd8cd61a8a96dc2a10c52450296cc2a110bd4b5e429912b099e468a935c06524d54b5641d85a8a5a70ea41e752d18b521f6c41e52cf8a6a063476052cd856a0bca965c62d04354b2613285daa58f12148d152c58bfa101a961c627226948ee031923aa583205c3ca52bf8b2a149295ec6b124e54aee2cb84a8a573058c0a7486b806e21aa95bc3cf06da0caa95ac5ed07d94ace79485371e654ac602292af8bee100a956c61f0c894aae3ff920324794aa605980e4a54f090c03680a6a54b187c92b52a3839218a410e80270576053a430c8611e414a862cc929f8a4a1624255529d90261fca94dc7ab0ae94a660558756a52b148486d528780de1072928c4d11385485626888bea3af11dc05d5103875e440a8e2c48707d5466e08a8db6a29321fc2f1803b10a644ac1f6487f8bc618da439c86d244521ae24391a290cf17f420148638b02149a430cf2b04563c4242fc629043521763c3800a909f18bc210484d8c421082425c62d23ad210e1d8919a9083019c92848398392452241bc3db252920d61ed921490671c2c8e2475f837e1d7a0ebc1bf03ad07560df81d487d30f4c1f443ef87a60fba102c1c10409104e1ea84128403070410041ff838207fa3f6c441250d1eae3f687aa8f3f1fb43cf47818fda1e0240ac8431029202642188408fbf210c404475b8fbe1d6a3b0c7df0ec11de63ef87788ebb20e43ae4801907220023c9c8390f25201e42f88068f83217c3e0477f90be1dfa3e7c8670f9d1f6e43987da86d321cc1b4480590e62012357c87f0d5d205e43f88168f9321743e4481390c6204a3e5c86b0f951d4e43587528d5f218435745bd909e16f2418c84d0b7920be42585bc8aeb20dc2ba482d906215d240cc8330ae9205e4168574902b20d42ba47db905e15d227cc81909f11f2e40a84f88f93205c27c43698fb60da2159c7c905651d6e3e582b280171d6c00547538ea6002a3aec75d00151d863b0800aa52f189c20d522380ce488a91ac437246948061ee9200a3eb071c8fa51d18e5247420e9c5eb03a512561ef8494a34308c48d0517f87b645fa8c6c7272319459e1ed9166a2cb0f6c8b24e7387b639ca8bdc07322f5053e0ce814e8d7b1ca435e47418e4e1d023a2c7270e891d1e39387468437072410d42198392086223dc3df08f507d60e381f483e7071c0f941ef838e07ba0f8c1c703e1085e0e4821688030f6c200440787b6101a329c72b0ca510861ee842085830734160450787c2141a0f6c1c703d9100e1ed840287ff0f6c1ff514380ee450a930c62b24c11e2603b8788a33b0ec48ce513180f644c28b0c3db22c14a5624f8402a5270df41bb832ca52326dc37589c4a51f13ec2a8428d8f0a0572143c28706de0a32946c45322b9482603181c1247a481490452138882484a945c62b22b94a26037915ca50f00ec90952858c4e457230bc5fd0c2d438e1d790e2a50701b411f922c8f7f1f7c3df523b845648ea940c477095d0c5e18b8388a4e7189493951bba37618da8a1c1c90652450a93fc7570ff948b60e4922ca4fb1804896850923da0b0c0ae521387a6178c909527b8062023293cd0f3077149ae1ea926aa4ef18b418e915ea4eb007c0b641498292164a8f9c51f23e50fb61e983ec84070704101523b8382183c91d52738e7e1bfa938c1130115087e03b81c90652087a937c5fb22591e4602c926d0f2248f2934c1c924d149b6016808ca4d714d4209512983920c7489448238a7a15d44118867106149a618d9128a4cf02cc2c9526580ea44d28e5c601239548b6316922ca4c701ec899485790ae1de291cc54b247149861ee80790a9e1082903c063240d497e2cc8526a4bb007c08747d990fe1f641b447918f2221743ba525b827a143c01d815ca4b30e3c17d52578d621bfa928c53524a14956168851302b949461ea82290c3649441819222883f0f743108459083d14b60e491288a5314a42bc852c811f019c0475253871a0a0a202c3db080949464368412a49f16242c18550a49b0df4151524b86de0a8a924c6230486491e22f922ea48b05dc3f7878d90d61e3291dc3030405185e1ed804b2475023e30b886d0382023a921c6470cbd490635c8388a47f14bc381523d827a05da90fc5cd0b9e009a436d21f10011fc63f8886d0ee6023291dc4a70805129625284990b2548e62a28592a46f011c072523580ba185a919c323064e0e22424c86d109216f210ec1c9043948c63108451245f17dc32251cb8a420ba436e4619836e2a0a048c1c100b6023e30c91ca8003023c0008090a45b0c7410e522b87a600c41f65229a1e21e8a913c265071146f68de87f0a44b00c490c52238382186c10147898c461e2230bc3d50c2e14cc2095221809e066a90fc8390f7948762c184a8a4371744344521987a617b428683eca35f0f7422991ae8ab30b0c36e45578aae16042ac514580f6451290bc4fb0aa9485635886010bb5484e28783eca42348440bb50db87b6436a905c30d2415484690187fe8eef2154046833390721dda198c33106ea0cca907c5f50c8946860df91a0a41b1b5c15c86daa4170704904c60f00c6080a20dc3dd0835481e0e0813d0606080c0bb92058f76480e42e8790a40301d420f42fd83be05ac17cc2fd06da0be28ffc3a723fb1ce48fdd0c7035d44a603d9128a3f3)) (q (ReplayFast.packedGroup 6 0x9c0e482a5188e23bc148810f17e9514e1b88383051216440ce857f033e31fc5e98901187209c447e84af09620f6c01381c90b9e311ca29822128aa074c63787ad0c36019c0868201051e043c07f8bf4a8a7072462388c7044e1a4c63d48fd987209c40ce819f11fa12242458c7318d60f6c01381c90b8e311c201845d08b62eb41288225118d24065e98c7f06e20e0c1448591033a15fc0cf81c722da516401384b118d608841ee848b0bd200dc6378901018e22bca2e898907d6028c3fc8bad0ef2514aa2ec42b085a31ec1248baca8b306740cf9458a8b7028c3218466a8b307c40e385c5004d515e1cc83bc91fb06740cf88fd1202009aa2ad15d08a61144128545380ba022a477c19d033e23bc4768026a8a3083412a544f8c5e01ec99c544d81a2069aa25c20728930d5c12a544782d20d740cd54458cc2199c2ed544387c20f742a954418faa1f92a1fc72b0c9e164aa1ec1cb03920a8a1fac4e307ea11b2a1dc4fb0a4950e6178940ea86f098c154543587b60f7c2545433a6d63f242d4543188da11943109134a85f081c8f4825506fa1a44152542da832203c2d4542b89aa50a6a0c9427901e16aaa12c0f709aa06c489e85ac8f031e0442254238c72508620a8462a83f16242c18554a83b06c4a0dd13d0b51506606381a6a82f081c15354158b7e172433786a2a827192c23d51c1a382080a9acd35927cd504690682f2a81f180c0fa540d84120932155c357041a0932153c2ab06ee0a9aa05d38923294d862389360a81313dc40b54078e96501634193fca7db1bec9f64b1d868a0d0458e54038db63faaa00c20727ff4a4c15253fd87661d1a9fdc3bb27f342fc39c53f7856206ca9fac62d04314fce281814ea7e315e42aa53ef80e6085a9f6c181065d4fae1d3873aa7d316848c642db83a20d1c16d538f8bfe07c28eec151271d453e37582b123ba1ce2432c8650e5d1f1e077914e852b1f1c14a41ef8bfe07ba3e3c7a90f8d06a688681a8a7cf197439953e58da20b62248c47109214f8e10891e8a7c31d7441853df8db6428a9eec6f30df24f6e33486630bb54f6635f872ea7af0e6c39c53d590f64dda9e9c6cb27594f46368872ea79f076415b82f290fb13dc2b086e90a2e21f439c53cd874e4d96374936526ed4f1606d93c4a79709741d982a8a7930f8c29153c783b20bca9e2c0d5004d4f0e0ec824ca7830ad417b53bf8b0612ba9dec81d08de14541f184aaa77717f420253b9902a21e29dbd0ef0e5d4ed6371816f06614ece1dd90dd0e614ec629387df8b1212ba246c7df09194ebe238848ca75b0ac416c53ab83ee0c3a16cc2d90e5d06ce1cf81750dda06cc18893a98faa1e929d3c60108054e963148218a7471a0c1d982a500e60aa29d0c4ff029d207e1128f5e8edb207c3b682daa73f1e7c40f48698fd621a29cec8710e5d4e6e3748738a7330a0c9cbc5ff03e54e5632a8730a727076417a539189f6154a9c7c6bf05ed4e360fc830ea71701cc013538990f220242d253878cd6037c14451f785d21b6a8a5d14b098d09d68fb8274a70b0e9c8648738a70718ac20d51158cf21cea16cd11505b14e068828880a6ff0df4142537d89f6148a9bdc3e322c2123c05e8286a6f31bac36483a126ea1ce29bbc6c90e5d4dd6883872ea6e7207428a537187560aa29b7c40b0a854db63778738a6d70e849b4c6eb0e714d9e0ad81a8a6cb441c39c53638c4608629b0c491100e1e6a9afc62b25111f7e3ef8878a6bb180c0f7535b88f6164a9acc877100e12429abc5270a46013c433535582de1b8c1975353840e0a8a9a8c5f903dd351603c841c9a5f1dfc3d342ad875e0c5c1564d2da6a234bc03380651a5934be9a88d4500c634ba9a8c05900b6017476647fb80b610dc30d808d0ff6104a9a7c5f9269b010c0f852db80e64b6a92ec07124ba061a9a5c7b306660006000808c821302bc0938108a693167c3a2534780ea4a123f8c0310fe24862909c02d24da46f490952b58a264ad29a2c5e10c6d45a600780b522d207ca96cc07325b14d0e016844325e94d0602481f0a67f1f841df533d889618da995c60526554c8e0269322a6771ad416053398c0a014497753378436438c10e431b80ee0c6c10e5335809a180c17881f2a667012c20053318a9a44d2997c60500a2101a24ac0b309294cb6017808ca4e300ac02b9270a4d308e49344001800a0002995c05108091ec63d881d4a653049c8e748198bc62062993c5f708b620da94ac04f252920de025883690330fb41f584f70922201c40c52f1847a4bc2987c5f7261d4c9609391f0a647091c2fc932185ca07ca98fc079028d4c762f883eaa623188498853138c2a00ac0899312a38b17c48e2531b82d20bda98cc4750ca54c5e15a832e8f631ec40ae53158c2a016c08b93138522022c8e08200a6231154900530f88a2100a986c62f04354c2e3bd80d2a6130fac88dd11b0c6d4c1e30181f2a60b0ad41d7832ea607148c980c5770aa94bfe2df915ca5fb0e3c87f52fb82f6053a97cc249008601b497852f78bf207c297ac50f07d94bce29a842f08254bc631185f925df087410d81f321c607c2976c60503e54bae1bb8288a5d318140f8441f80de107a973c13d015600cc93fc3d524fe49aa972c04303d94b8e0378146a5c301bc22c80a68f631e1c3d852df808a117c05344b380b6) (q (ReplayFast.packedGroup 6 0x2eae6038bc3175608ac5d84c07980e328c1168c4a980f08d41148c5a9803333c6704bd78bfe0a040f8499f831a064c4cf947c972b187c923499fa8fe066411085870b1a2e545eb845f08b2154c4cf8c6f183a16342bf852518ee067c0ce806d0392009c29a89a1180a143c635499f8b0e16342a9819906f20dfc1958c1d133e0c0c63b8c6f0a6a025c0ce819f12a62554013499f8b1a15fc292819d033e300462b8c53133e313a5ebc221033251fc5ca8bf9254e029c034806f188e30742c3858d0aa606641bf837906560e0c18182a318ee31bc5fa853524fe28125cacbd7172a4a9c036813100012e566258b9517f304c4049800097af327c6038c21033a161c2bf858d033e117c22c85251926154c64b899f8a1e14d44d0899f012e009a5cacc2100c6070464f8c070b0e1634053806900de2fe42a98c970a6a186c5ca934b0c2e326c5eb842f25cd2e5664f8c070afe16342928c930a1e10a45ca547da8fa51fe006803f000151f663d8199044251f4623822b18cd51f60ce819f039201b4a1c802700020f74098928328f7118c05352838942474a667d283199d51860ce819f28c11ec62f782d30f6151e64e480d113e551de1c18371033e03940748049050951ce0999465807e029aa2cc19d033e072403d8026a53b16442bf819f01d2038c02584a899e7155489a4cd385ca149a044c4250111317e088810a98634a741f54c2d809a51625f6c5df045a18da52ec073021d240652e890107060de40008073054a519452e8901000201cc03a8069175a01c4a398c7317da00ac6188cd3185a317c3fd8cf2a8e723bca384c3198e612dc63746ef82ea1bbc618546d89de042a52eca5d00020034480869928e606ec27584e7033251b2a39ca5d000200344808699026e13a4277946d975a219c63d838306f20aa45fa947528e651b49869470a8eb11142268cb4a8e703fc51e546d99061304637530d80f64c3252ec90117ea31cc25d8c8292032404346868f0b0e15fc2dc81bb0002024c09c490190820004345868f00d201d40398bad28e211ac4808a5d28da26eaa38cc47045a31eaa37c79f10f61cc2a36c68b0d1e0cdc0008093175a04e403a810308d6240451e946b873251a68cc90d9a1964362a33c35b079d5196097810a90bb21740ae47fb8a6a1feaa31c61b240d210600083830b0e0de42c68bd310822fd40898bad00d601b40378c1d054631bc63b85530a6a066493fcc47183a0de41bf8c6706560c0c07a8aee90830154034807500e601c45d68c6f188e307401581c10c3631dc21b884118ce02fc0ca927f027a3012a2fd46328be10ac2208ccaa8c732b465c84351969517ea2f8ccea8c317142e38026a69717f4022845d2695517e2148ceca8bb10c421e8caca87306740cf83db008a009a941c427197149f64de80d113612fb65f68bdea4db0d741264bed896e2fb2647c18103352f46017802b17a126360269438911303444e340878ee6021a383c5d10cdd075602e841283a719248e14001991e31ec63b80010e3a319a000c001191e31ec0e98c7703aa49f40c78c1d033a067c0cc8195175a301402c813d0e0e009c1ed83dd18de11a429a898c8e0f2f4c5d6802b18f60e0c1b881c7037a07241418c39188e094411384b3118e2224383400197a6323c63d81d318ee075493e818f183a0e0c0ce83710b0e067ca218027038e06f40e482831872311c01a822700c606640ca8bad04a2301400088c7111204f4383c77301821d5a0eacc77191e31ec5e981d30e0e311c0ea871119150756a2a802925062eb422681d518d649b40c78c1ca4fb1094220844718d631cc90cc5fd26951c1e383844d08822eb40228c6a8e0f1c1c307945517a618dc014885310aa44ac199945d00022eb2383c227045a30e40218bac83ab48b41108239000230e43b9912b0f5e48641f681d5190e142416185fb0e0d49b602c844d28aa00a4028804f18723014119813d24da1dcc3c287af03aa0b4c643871124fa322aa2ec045008231ac3f68c04a8ab178c2f28c6b00a230e2a29c1e50505393e0ce819f0bae393a9a5c49d08054d0e114808ca43f06740cf921ea26713045fa4c8f83a623be34b8c8e83a70e0c1b8828911de31fc5e9913303a631aa565c6230c89074e0228bad18ee074c2128437089a51520e9c045175a013c6028c7700a230e413880290b0e16340e98221046608bc112934318f6319c623922d0f12188c6458555183a087429b8acb02b60d4454f41d3a696074a9a1c045175a014461c804f0afe16341fc8527146608cc1128c7b188e188c907513397a631fc47780290b2215fc2c683e30bd2122c258945304e230e4021804d175a301463b852508864d0c28787f9171a1de406380010112088402e805b00b231bc6238c1d226610540c0821ca8ab517463d54538afe16441f184b117a631fc24588ef06e20e0c1449455009a30141f1857f0b1a514c63b54558afe16441f184b117a631fc24588ef00520dc41c1828928aa014c0ca8bad1872122c2f48c67045e074c51a87b304ae1fdc1f58425085a51760a38c6ea8ab30e40208c0528aa0b340cc8c66a8ab0dc41bf8a9b03320bcaa29c5250a1e2b12480c901198e11246654901886610dc66e48fd80b248f2477c90128a60dc41c182890b2206741bc857f033e31fc5e98c83187223f413884b107b6) (ReplayFast.packedGroup 6 0x11489a846aa98b0a94a5e82a8a9870ecc39386f90de64b22a60c04b08d94b2688092c9071152fe03a8468a45b01cc91654bd80e60872a5dd4430bb552e60ec8250a96f0ae41c454b581ea06c2a59c175035552c62e185bf0e0952be9b682faa95b39ac73787171ce152ae1c4910104c2176aa54cc8314ed529e0f38286a94b43c40d344c788e203e426784c6a947012c20346b78d6e176aa50c46d08c601bc89a549f80da085aa4ec3f10951526e07b81b0a933079414342dd85ba0e22145c2dd0515524e3219492a92f1bcc2ed5495840e524e0528254a923032c248c4cf0921523e1309318a91b0e54877548b8e5e054435f8528a9131a0ca43c6430d45521605e81a6a9070e640d85481877a1f8ca3fd0f1190551f63429318a8eb1fac1df547383b232b4179545f84c2194a9a9c64326a551760ba81aea8b31624254545582a214a29f6d0f128314e4e0f08256a7170fc4294536d86fa0a2a9a9c0a5269f076412b534b871e079c9a2c25d05094d0e33e86810bb545a60cf9168862b10ac18a4c35847630d25f6c60f17d9300602d934297a72f4c600533987624fb2155c09505554bce1c793928967113425951c580ca4bca01ac03523894bd601d92f48f970f643e547c987b21f2227cc3d909f10ace0e282b28eb707143ad531d87424db262dc06f18b54c4e01e931ca44b110c91252b580764ad2974c6272661409e813870b0e261c4480b4c7b8bfe31ea973c3dd28b14b5e02892e8a56309249a7528388be4ac2427c07b109d47d602891f4a4ff0e9c86590c5241606bc371816f0aa949c61de90f3289948668b086170505484e43d87eb232d482e1d38738a3bb43c443881a523ba1cba8ddc20723d1068625484ad0b1202f42958151034146962cf83b10e89468e2cb84e70b71462e86590c5035e0c1c39c4be78e9a46325f2cbe717ca164a899d18b035d44861bb836b050942860d88d2f02412176055803310b93f262d48ccf9f921ce2663c3af26a532b61be836d03b20a12651c2a5055202bc9c54c9b871e4dfc17a4c9786ee0dac649c66b0511321e0648b6e990703240d34c7f87661a0c3a1430186020a4a63dc049050207d263bc4970946164a637c5fb03a50c5601885e30c1a02343b98771225646a41f6856103a90c4e18a8363062531ae8a681ac98b7115ca394c578bfe09fc0f84c4f85fe0c0c1838e271c8618b410e4c47807a17c41f64c3580da18b499c4c1d9a4a38fc1168e26980b388c71382251a4912860ce819f09412fe6006915c97a30fc42364201a37608023afc071021d015e02b875f175923be1af824c90ff21fc6658cc7087632b243fc87f196a10bc658487f8852109c66e475f97f251fc63f887f084a23bc00091d317a2129c3af48ef812e21fe63f85870b1a21fc000884100de01ac2a988ef18f631bc60e8c77180a14d450c4c05a8be4d2c6398431088e332a477c87f000231fc345806f11dd21fea3f887f18fd2fce0c6855497a75174663842b19612f460cf828101c51d7e61c8c6b007a1d7a4cfc03d0be24692477cc6f190601a4899487f833e038c435c66b01c9206603981048fef0074850475f933e31fc0cf80e501c611f41348281187217c41f591212349015e63f88ef18fe21ac02b84250c2e321a02bc05718f512860e38049004d015e43584a1001a012c023899f18d630149948bf500ae484c63b44a190321fdc1ee886b133e31fca2c875f094221fc5e88bd301152f460ce819f00aa016c01381c7186921fe43588190ebe12843fb83dd28b201fc4cf81cf04a22fcc045805717a1128663f819f0222038c43f912109412f465e8808a97e731fc5e9c773225612825e8c19d033e015402d802717e6049c447475f8fee0f74a2c881910d6267c0cf80eb23a609a40888bd10ebe1ecc199808b00b6015c0938bf297a331fc0cf80eb050230e240cc86b103231fa3fbc86b133e31fc0cf8c6f00ba18343fb881901161dcc199912b0f5e215443f84a101d6515431b44a188fa12842538c73234631aa43fc99f18fe09a4140875f187120660cf8bd08fef017463f819f02221fdc014803101ca129c63547f78222267c63f819f0fee039494180e308fa129c6398269050231ac8d18c390ff21d8c3af47f78222183405e899f00960124a2a8c6b187221fc07482690ebe1eb43d991a90fee104c1f58471099e206243fc04b18d618344cf8c7f094231cc96b887e97a300a4018802f18d630e4253828101d521ae0008bd100e6311c5e8886b17a60004038899f18de30743fd8c7697a321ac5e88c6e97a700ac5e94bd197ea313c63f486b90d6000403d8c5700ea00344cf8c7f0d1e316c5e88c4698b7113c90c4bd199062f4400080551082316c3de83330116321ea3a8c7a98b71854100829117e9315e000807500f601544cf8c7f10d61a3c6298c8318d6311c5fa8c7b17a611149894c53889e312a435c00100ea01ec03c801b133e31fc6238bf518f62f4c60e8c730c1e00ac225931524e2320c3b9877106661924313912b021a2154435920b18d6322c41a9345190d312e24e9160933f31fc11088ef133e51c46258bd7000201ec477899f28e208846258bd7000201cc6378bf5189f130425c8c830d1e31ca625cc7b046630e24cfc99f1759308663d823518cd301e623822918cd2f5e0248bd69763311c61c82251759)))) (q (q (ReplayFast.packedGroup 6 0xf3c4d6874d2b8a2db24d6c055071e0f3cae68685039209744d6801d00e601b41548691184256724d6c21d0d02478407783a7135a06c26afc58d0b0e154a5d5d0cb2b851a161ad838f079e357c1c78055079e097415191130222565c342801d003601a43a686912b3a2eac54155cd94b257161cf95b7a93626b6a9d87a28d0b1a1488c89ac8d0b09741c78727020e44648e780230506079c3425597874e565aac1c2b5065526b64d789ad2b3901568ac835b00a91e7605e879ca5e711a4279521f90f61cca721d5831ac521ae435828280ab01548ac4819831a093202accad1032015262fcd251b3e046471d4819871e0f3c08895b71c860ad490f832f18be18b410d807325e61a74ae280f71032349471a8e3b071208bc08c8e2304f2367a979c0f71a4a4bcc71a4c5f856a317a610cc211759487e15a95b7071e01dc0c4817904360bcc62f85cd0c4607948e6921f2a2e0e22ae5c7a3035d545e5d78c69046a31f2721c1f704324fd410b93ef0c4601dcae58a5901ee386ca8b83071c85572e07b95acab6f527c03682b52b6d57266928d0f022a3562ae3c6d705e957165d78bf7022e31d2ad6cd252a2e4bce11a8e3e80ab0e3c1e780551abf07641268d5f049d32b60ec838f195a4bccab6c2f32a5b1afc0a8951a995b0df465690ed22d31954a9f4d5f83b20e3c0c982f30d2e32b2494c63b0bb5015602a82b5065a0cac3718d5f125624a415a838f02fa06240bc82f323ba079444080272416067c58c87272a59357e02a8111056a0cac0c6832d071e0f3c0be818903020bcc17b92bd18be357c6348f551f3e0a44ad64d5f83ce0444ab691691abe56d607a8e269abf08a469282911abd45a68b48104aadb31241148bae98bf5404ab6405580aa56d45788a3f068603dc62f8e34ab870e3c3ca886f034a069c9ec873102a202f417b865506fa0a22adad5c314b203d462f95b4ab8703dc1ce8c5f1c6a389c18181ab1c7a1e8c38d939cab6b389c69282291c69313e0b795b4851b1c6c397405580fe0b0c0c68193189e0154034806f012e0a32ae0ce351c360c0c713428d81ee38d470d8e271c7a384471c8303027a14d45af8177023615b43c780330519313e0c6838f079e317c62755bf8dd64e12627c0f70e9a313a6a8c1f906863d52627ce351c7a1c5471a8e1b189e4e145b64d3f9a7e3542adec61f0e014f560d2879f27a942d603480a7001e041208dc1a7216a046aaddc51110b94c761d3931d02ea47eaadcc2df071156de10d862d031a0cbaadac151033556ce39c91dd110156c601f8282ab5f0444871951d033e015c42080270caa0384a3b4819833e20645fa55ad98ce38d41c4807101d956ae9f588850f52526aacbc25d0546444c07786712b2e06c2ad4c3ab227d569ea6295a58c460a92ad1d3a527ea1d0aad0c06d2595567e036821cab3b4d2c33e868126861ca4a67559b8dd603dc9c241a3a1e2068aaccc3b722b1565e86393ea8d0b0ecc34255958a221cbaac9c50d1ff94d2e334934aab231224398558fa7ea44c410b80770aad34fe69f82271b354ec62cc93b0ab1b166486a558b8df61d22ac4d4b51525561e371920aab0b1d943f155839ba2044c7225581a45252d29b4c3c10fc243141cd9368a633198498c557f82d20be29b6c38f26da0bcaabec1d9050d1a1e3438ed48d0b1a1c34294ceaaf719ac1435579821638d2abbc0f51c8955d686594b4aae70e5cab8d0f3190555be9148c82aadb545451f556ba452526aab4c1df05f1559e0a881a4aacb53bc3f05563814a13caab0c16505e5557e3358284aabb4dac52c555b830e066aaacc3992935555e0c6944aaaab4dac55655538a5a155aaa8c17f082e155aaa7c7e12196526a9aad20b26aa06baaa6c5790b1212c2aa5c39521e555261a483c0aa8f0734a68554584ba0ecc3418c7f298a18b48895535873654d23e3d3eb0f8e06c2aa1c871272955062458ff0aa7f02f4a9ec731221a069aa9dc87121e2069c39880bd0caa4bf29dfc577277d54e61ba82f2aa6f19ac8ea553590de21ec8c5d18b108d54ce03480a6aa5754ac1df5531a1e60692a97c7e3077d54b61c7838905e607948e6552ba3ba1f8a87ad0f50f4d54a6a0c8a92aa4f134c20584c4aa4b0ee4866d0cd035d548e0ec824eaa4302f48bb551f855e1f62a8ec19d056e437aa8dd50f034954660f2816505f1545e71a93ef1ea94fb607a83a327da06c2a8ac0f52a270e8c0d855119906543e886872eaa1b1f0c3cd550b884611aaa7dc34929f554266418b64aa0f320c586550589c64b72a81c0a508d554068ee87a2a9ff01dc10d54fd8dae0bdaa7dc34114b143ce87983bea92b190ca4a54f9a1964cfaa7bc3f1095953d617c92d70a51524632e9490a9e703dc85c54f1871e0df416f8282a9df432c8cc54eba9d653b61be91dca9d7521414454e984b20e22a73c0f521a153961be836f07064b22a71c37d06de0bd2a70c1e1014a095aa6fc5c70b8a0df41b7826305ee0bd402694dd82be009a9f6d3ed0f45536e15c94d985ea0bdc02681f0a9af0e541df490b9212242c2ed54d58e62534ea3a887aa9a30adc01354cf871e437c88082b90bb553362cc83f128b2148a14ad19907460a52065c65d01951246a3794188197032c8ca8877100e1242a65d0cb0361532632e873110f21daca2654978df2525aa63d4a1001a) (q (ReplayFast.packedGroup 6 0x1e8c8cc564da196574ab25c2a506ae59261be91baaaaf555c8dd5647857646eab22c0ef198d503e021940e8ec3054c0ab8760a43f1f7490f564384220a8ab20c2852c7f0124b1ec5f903e558eea4d836504e558e686595feac6f4d54b0d5635a19643149aa837d0f8d58ce12e910b11021e8c3e35631a1ee441c9cd562f8bf20a1aa7bc4e329ed58b6ae68589233d58ae3cf887b21ed58a688287a2ac4f188ca5e56258772437487b562382b606929f2c15b27c958863f195f4a21743c4438910a8f8f0e9c3e3545d873e5172b0fc6cb2a1d58762df86d8ac3721bc87b510b834e442c3985381a7024daab0cc05125d90b563cc87cf05a94ea68788871034a0b44397431182ea0c449d481aea1d70ee487582d6ac2f17d436c561587560f3ab09c0bd2a5354a40d3561185120a14b07c049260d58361f083db0a45582e024804705e51a16b04868516d9582637586ed1751581e6ea8d6702263922b02c2f7009a0bd2ab0c1df2ac1580e1d381aeac03064cafc55ff874e06c2afec3fd02d644daafdc5990962162429555f9a85e010c1795313884a4c4aafbc41508d557d61ca83b88e5b09b439655f38bf217d417c4055a2b20d6c02a55f1854a0a9c13190d2abdf19c407782a6abdb17442e48704abd713ecae6c3f1226d07ae0f582f8ab57435c39d539da73a1e8aabac1cb03920a92aaec263020d55562d08748a1934fac1d390c8aa0f0aa41528073239d53a61198d52a9bf041ca1e542f85e657840f8522780d2473a89fc20b054d01560888055037530b63959226935b0e9cad54055935a0ad4aaa913f07560e2c02a942f044255d417b82f529b206240c985f927c6545c61694df07114a7627d859907e2148a6ecd0c52a0e0e7c86590c503620c2c07787d904b20aa24d6c38b1a9644fc1d583cf0222555402a955d0442543c35f956929d21a44af789ad018e37624d6c3ab07160f3c346869523e2038c94e943d004652dc4d654e9871644fc1d58d4b2a1e1afcab4822100aa0444af680ef23e2210435f80c7092237145ea90b90caa53a426482b90d4618ec380870f1b9d55761c58d4b227e0eac1e7955500aa55d4aae86810d2257ac15c95ccaabb5064248879b0caa1dfcaae55eba9b2170cae6c7011fb55576063913f2aba0df415282a9298a03bc311811f2b131324351555da27e0154ae694d904b216fca625555a27e0eac1c580552aba352c56a82b52aaa4d54ac482f6abd3572403b82a2aabb01541c58d4b2bd150be1c5913f07560f3c15a913f07560e2ca8786bf05ee06240c98169285e57aa6efc39f29350c2e1d0920b061606ba6ecc841071644fc1d583cf2aba57bca5b91db1bb2377c38c8e0a9bb31c3c3858dd8abdf0df414c82f703260952aaeca832aba573ca0c55ed87160eaca1e82a9054e50dc1be82f702a205940af81692bd6082401393d5134957ae3648a7c935b1a449a181e1135a0be2a5bc729296d57a607b8ad52b7e2ab2ae4c2a9054618a410e516b8b3245aa62fd5c918be044c08b8dc88eab1b043aa55e78d62443c36b513fa27e0d6c8ac55e58a06164aaf1c9991336009a9a0d5e126820bca9aac3a7219643149aa55e185e6180c17b475b8eb616f2aefc26f06d1577633886a6abb70bd42ff94d8ab8b1bac07a9384a9d353a4ae2550da18a482a13bd50d04ed56660fb832caad30594ab455098c86095289fd599227d07f61cd83be83f707f40fd93e0a22b0e9488a513fa27e0154a848afd15725064063825b0f361e7c3e1887b04e6073c17c816926ee2e0aaaac15102d24f5456655098716352c1c59509227e0e8caaa825b2b9a0abc12d83690f4652d2ae6c0c72b8b0bd417b81cf2b9a559aaaac0552b8a0ad4aaa550980aa5422aecc5990951575e3158700abab53bc3ca55d3874e526a2a0c6ed09ee15840ba8540aba318b438055cf8ed62212abac6bf2a1f543ca0c513fa27e0e8caba958990de4f62aaacad52b12431caaa55cdaa1a09ca180c7a30f4e0da43e28300ab8b0154a809588a27f1afc02a913eab87062417955b784623d7aa94c79f243d046e063811aa27f543ca944d4b875a44fa6a1d1090aad34c66a18d310462352a98cc67b263155ae1cf956aab6b15dc29255b38b1615f4292550996320e9ca844d278232349aad8c0c71b3d5426ab59528a2671bb427b9132903f5424795881f1ab95426a84822d04663c42ad7c06900da0a8aad6c17d27c556761be82e1050956066b18f65044a3cd2a84cd33044e35028fec38f03ca56c28fdc6e302de47f202ac05523f60eac8ac55078ce24faa8fdc05523f60eb48ac54a988fe14529f7c6e927094d2e0fc95b4a3f7456402a83c300aa0ea48fd837706ea0e3c088934b03b243b414282f30cd648dc00b91410326188c12b534b80aa0ea48fd81f7071e08649f7949f0c460ea41c983772a0e03dcad69581295147ee02a83a907260ddc1c791fb15e252d43d190f1034e4d2ca845507aad6069c9a59506a953069ca54934b817a324a8fdc055078e47ec722934b01ea2c629a5c055078e3d9402a839306ea0e3cad991dd061a572a8fdc055072603bc5d5cbab0361015602a9158995b0e9c8fd93ea80ab0d6c6568054935b064c12b46858dd22daa02ac38f00aa0f3c34281c9135a0844109934b0e9a56744d783a72b6d5676ad787290e56176a4d6c055071e) (ReplayFast.packedGroup 6 0x55a61ae9568a8fb0994a3e4505857e1412974c07925d155d61c180570caa0dc41444ca3aaea328abbac3a115cd59c60ce9670a28f451c2d44af387360e5c1ca8af2ae7f5cfcb7e97739aea10f46c7577185ea4a541794fd19c7a3f447ae576f86d60cbabb6c017001a03aa93cd279034d4bee0af92faaed735641128f5aaed31804203576781ea5b62bb2d6ff0c895d8e00b800d01c55bceb7985aaaec326fc9e689c4aebf18bc2ed54a3894e528abaed1430aa15d6e11982251efd5d661338652aeaf3eb42168fb6aeab3f346ad82351f355d4eba98a6b0aba29b2ba9c5690ac629eaba8cd5d1aaa10ac6ab44218b7e1082ba7c5890af6149a667cccf0b555d361ba836b05e95d2e1cd9192ae83071cba042dd903e0b7463e8baf2e9308b4624574786fa0ad4a625745a26209529bfc0e503ca4dfcb0552b989fe4ae2b95c4ff030d474615c91d089af5d14b9584d6ae8b2874a1989feae87111481b5519871e0794a8c959d05e55cfeb9f9041085a418aba0c1cb05095cfe21c844520595cf62ff866eae774cac25644d7944a135c50e573982de155ab9bc65500ad4bee28192faae6b0604ac156d589ba136c2b58b8c9a933524b6a89baae6745841ff917f2e63180417c572fadf61a8ab96cd5904523d6ab95c4d728662802b94c63b22815c9e2fa85f905e95c962fb8404ae472dfc0648a12ae430e6ca69571fa24e1cba80ccee720320c347b6559d871e5672b8ec9c5286626dab8dcf291eba08946ad47078b861c1ab8cc5250a4e1b54201571782de3c4ab7fc1c72dfd5c560ef8052ae2715bc5b9571181ba009ab87c2b507620caa95cc2b725715c362e385d50cdd5c2e2ff934ca5f70adc97d541ba83606b2b84c399077d5c1e4ee945d13cd5b9617296e4ae0b1b5417a51d18da64742178d2d70a4a0bc429154ab871e52aab81c5010de21552aa0d54120195c061a18b54adff072412656fda0aa41e421c8d84adf717f41ff54a38bfa528aa6ec04129b95be61d886f32cf55bdea3b8000adeb01bc02180a6ade744f40d74f13a83606ba6b5c399219d0b8ea4b874885bb0b8c16e4d39a96244b269acaa5285a27f2698cd391ad634d411382331a6135ae69c8235045634c269acd35045a3c4a69ccd391ad6088c1178d309ad73dbc1128d6a9a733ce478c82291a71352626e84d7137934deb798d37044e08cc6a44d379a6e08b478b56f39e8e363c1128f849ebf5bcc7aa8f5f046a3502b79d6f31aba08ac6a956f3845a08a47ce56f18aca15ac5c056ef856e057c0a756ed8bf24ab2b75c07100e6560ab74d45d13f95b9e2b789e0adcb45841738528a9a34404a688388aa470d74a9156e3901216aa86ed0dd07815b862b5856f142d3f461488fd0adbf172c2df86d6ab8f071c0e695c6adbb01c4034819aa9a7534c397526d83b249b2ae3c5d90b8e571a877d0ef26ed3f3e7e78dcb04e23ca2b6dc5ab227a06c286cd0d903615b661d1941cadaf15bc2b58b70adab136c534538d873a4e32b69c56513815b461cc941cad9f0bdc35894fdabc253f29acc65d26b11f1e86290cb04ba0ebc3e356cda4525172b65c019001a05b2b64d0f328995b1e1cd90d7a1ae4e6a8fcc0770aa507be96b81ef23f212b2b62c4f50ab55b0e9ae9028ad0b43c443881a70e6202f4b4256c1a20e1cc2b5fc20f04a945ee30186d8858b1b2c1624e6ba2f648ca728ce6b1ca21c6c7384e6f9cd639bc38e8e50ad7b17fc0fa56bba3ea07d42ff84a8ad73066440f56b7801e003408356b583e600642e182c0ad6716843a346b7a1d21adc2c956b185820e22b57c2cf059a3a42b56c5a127f95aae1aa83cead530d740ef809b04995a9e35c82c086230e7c18856a583a22992b23c1792c8d5a8e0c79216a40b481410256a1845a3d92b1ac2271b0d49d693a9236a96b0e94a5a521f875e58d2162c6c9169109ae13582cf058a487ab4fcda51b6e0b4c6e6569d85223d92b4dc5010b255a666ad8d5d086a355a8d6c62b23595a5e1cf83a716d957d612d8368ab33172c90d51fb875e081c1d391bb23f60cb2a20c7a30f4e0da43e282af2b320a4a187c2b1072a57d4a20830eaadf55bca4d54df8042006ca6f5625868a5892b4ac1dd050d5a4e30086dcad23077412749298c7e24a2b47c6010dad5a369149514ad170ff40295689aad6320ab28c38d2ca15a1e8f68526ad0b195414346b58d6a1b62b41c6fb242d5a0688587e2acff1aec28182c0ac670eac1c69632acfb59f45988341164959f61a2833d16b559ee15e832cacf30ac416b5677840e0ebc88955ab873656aa282c5050d7959d66b18dd102323f2ab39c19904a159c639482bf0711211e423873aacdf007c00880e4acdb432c86287c6a1d70ac419c90eaacd71b8c2ab53d1ac4644349e8488783b6026c12b48479102221c9d48846acd3071c0e4824eaccf076c0708286accb00fc072566390de1e540d282cb0e5d58e6b1c87e0acc30e6cb2fc3450779453e375914eacbb02940cd565b86de541aa07c4e30c861aa29d5c24f281e09528a7c3a1067a0ac49059385229e220c07782590faa4eac15156598dd203bc9c25657879a3712b2ac6b10e01594e1d5965186be0f3aac5c3b12b15592631085da97a3190c5e84353875e081c1a996490f52221490593eb0dc619c49ff564986a60e9caff81af01de05bcb248cc6ac9f))) (q (ReplayFast.packedGroup 6 0x13499047d781221ca499a95b30dad0d2e34e8c9082671094099834b0fae4584a5d4bbd8122163c2be84ab17ae12a24aacbbd177233242248ccc8faf2f2c6118955264e1f5a5decc53177a10bc5e04c53886610dc66f4955979602446118bd7069604cc2c7857d09521a744aa4c238122163c2be8c2325ae12ac34c84b098470e141b98c929797308c1a58133178a334421b8bca98470d2c0998c530872308a629cc6517710d2e099809100860d2cb1e961918a65f246684c53826602441a59619008658f4629842b18b5314ebe48cba8faf1f5c63a842f18f11f5e0998c70869704cc1a58c708f7703dc4db434b98a60b0c1bd806b00da02443938381195e10d46698337065631646148303045648ec52d87bb0e260e9c3eb920b21820d2a669c133084a15f42c597c92f964cac8c28cd2995f314c0348caf18fa187464284c117ed32be629801d0e561ca40e397bf0bb617e465d8c5b885233ba629c091008610940538137084a024402180a702660e141b98bb725ae4e1c8b04bb7976e314c666842719bd314e21d842919912ede6578cb3085e32da099c42502662edc048804300de5bd41ee83850b1e071c6298c5b025a02ec0138cf925f64a1a67cc091070a0dcc0f681f30bfe0a22629cc2518ea31462238c78826704cc612d7d318f904ce099844d196e309438597c718a233da612c58507ba071c2be872b0b1e0e1c3028bfda35a33e25dbc133176e1814048842525ae5f4c5e2838506e64cf45de8c53027720dc14441338266110463c4133afa610946128bc500de4bfc04897d3184a2f14212806f00865bd41ee81c7186607cc62e813319c610ec677413383820b0c1e983850b1e04b40998bfd17d602ec030802729ba04ec608885d0a1e33babe9c1c70bf259223b9c69519b502463b98c71012208e411e81c71866180c63e97c5afa631a2bafc031258d30ce395872907ba5d7a5e6c69517991dcebe28baf012208f463e80910ee65efc3168c3324571c743898cf89867024411c8c688ee75f7c6368c8900ba0884394860318661dcc89586d70a1248aabefcc6d0442024411c83150e323282aebc7290e4e575abeecbbd267b111c5e045e18bc24cf2bedccbf0e2e32da915c5e3088a48aa2f0c5e119114cf699e8c7499835f5c6444c518e523302048cc5101225f6639497d719823222bebc71718f148fe3b891a9247e4722660c2e722f53146048824718f92c761ae91f492bf1ca439386ff0e0214bc17f887281230244be28254812318ec0484709963a2d4c19e8b2883ab16dc66f4091838e17e4b2497d718d21c24be2872b0e525efc2ed81d5195e00c4a5d82210e521c9c6288c5519ae02443de8333180107560ea842d198232341c0837b065a0884393895f0e2a31624afc30512be1ba44394cc18e521c9c628c6ff03021c02439c8732391075611087290e4e314430d97d919821bfc380852f05fe52ec911886d03a95f66628822101221ef44009235196d5f5ebe28baeac931cac39483dd2c915f561ee91acafa71c7438c8cf6afa300ac0168bceaf9f188412a57cd80560464045527b8e2e328264ac48b07d5319621a8bc09867111493d4c25888633ba611c44d19992f2e677843917811c26be282550c761c224aaccdb198a10b45e64709838e0e041bd832b2f8a09542fc87090e561ca4bdf85db07ba0e041bd832b044225545d98c4d1846328464c97cd192925562c2858b07ba156c5e58c1b18aa31646328533060e25525e5c3dd297616142c5855b179630cc614808f18492f2e1ee87270606257c4aa86e91796335c6608cf92f9b00c43fd54bba9762f04666842d196d52eea5d8bb7086e32baa5dc42908862ee2384c72b0e521614393861f29761c22be5cca1086a3262655c7110e3a32aabe4d7c9085610d465b57c9999a110465757c78e261c4465057c5848a092463e97c398d21c7463c57c18c4a1a22bdfc72b0e52071c1ed86050bb50fa62f3850d090a0fa2bdec5e30bc232fabddd32b09c24cba618c4850bd230c426f57b980da010c11d80a6af6f13c427380e90d2a3742bdac60121a908063078200af0b0e6cbc257b389d219ac35257b18732464a171c3af05c55ebe3f187e92f5b43c443888092f57461c39751ab8be246aa2f7c0390bde075ab07c2e72c1d5ea62bb9390af4f0dfc1bc832aaf4b5e94bd3906b0866420abd3c43708924182bd2cd931b1a10bc6c1579baf36418481a843b20d53afe16682cf1d7d5e8e16797a18a22292abcdd79b208e109c841579b881210bcbcd579f84463d92bcec2ff021a488a8e4c61b23915e6e81f842920c11ede3db8204af333c9c807979785a63a5abcac151073654c2ac9d59320355e4e1cd93f9a7f207f2ac9d59320515e462ca8522af1f35542148d56af1b16242bd8522af1715dc29154658b3a4e427b8c5810b713c6ebb194649a9b3c6c69d8d6d0446353278dcf71045e08a478d4f719e7608947b857898b32148a8d5d1ab07dd5e1e0d1883ca1ab165486a54af871e0764a57428b871e0df414545a5ae3e1692b1cd63907815e162d48fc9107a211443887eb0e5e1c3c1de5783856a0d4498d57818dd24202bbfc62108354fee1cd93faaefb0e9c9cd577b81fe452abbcc5650b515d5ebab844508723e9abbbc7eb078152561ab9494862b017418a54b3873e52cab23c3572c8d) (q (ReplayFast.packedGroup 6 0x1814048802b2fa22f2c3eb41978f0e2ebc048819125ae19541c283730512236c638809103224b5c32a838506e60a2443e819691b702440c892d708a65bd406f916090fb01a409291ce90a7154c381408f8456023a3c3c6550f0d1f5e5f58bf10e262f623c3c4c903225efc3c397d30c4e1a8a3c3c1912f7e1e1c048819125ae0e141b98289017a01fc26497bf2c3204cc393846b0d4618a43408201147a29c40d395cf22291e1e30e8773990a0fa625b8c70862b2f2c92f42dd9796149a100c07f070a0e1c1bd82dd2a2d064653a83152fa6064403f8201099211b48a2431598da080418a8133032229d4be98c7d2ebe44ac4298a7a862b32041f4820101222f5c18a8c6c87d3064403f8a752fa60804264846d040213245de8133012229a453a97d30322071c63e8c81045a17fc6198c48832306441f497d318e10fa653a83e918fa0f7410084c9177a1ca40e387d70ee61c5c3888d071a1621f431593da8ee70f74395858f070e16142be81c719e233dc2ff870b17f90fa61ee820102661cac39481c70ee6236c4718cbb1a02189c2ed86031a0633bc1f487f50f0e06340c981991856304465282d124b5238e1ee872b0e52071c64286270bb6180c66048db8ee60f743958729038e2f145e386270bb6180c5e4871717811dce10086710caa5622100c20114e91d5664c837b0702187c3118cd718463152100d7d318fa1d544af8201197a1a54662420192be1d5410081910ee6238c5e68bc68403257c3aa820103221dce3b98cd48403257c3aa88db0bbe29b45e782011a121c5c67a42018e561c9c3138689051e291cba481331892016c1004a6d87ba257c3aa872b0e52071c53686090bb6180cbe24a6d8c6601fca8b88db0bbe04cc88d83dd0e561ca40e38c8518f2189c91285db0c0632224afc75511b6177c31981330c1629b453a97d918da2ebc634951700622fb431b912b10aa0ccc63c87170fda30046448091038e180c99a895e97db182c2ef8133038e214c31b8bed046a3134619860324f632a25e7c0910e52317253dcbed189129d60c88c7094db064463888e38122238a523c0910b0a162c317852d00f649a418e8cf292bf30cc60148e388ae04dcb7a48db99021a6c648475583223324be98ce30eaa064466497d319c60f74048872b0b1e1ca41c385850afa071c3019335235a316c6748713193921f6395973c8eab339c38b8cde8323238c33a81910d2232420c8cc7d0cea1d540c8819789722fda0c8c09125b22f546248049032e06442048091045a2ebc034812528f51d5633a8c6d032e064443e86a9097204cc0488729190231f45fb85e90eaa4b643f78c49235208b411591c9175e31a4297918524e646e243ec6750d1a324233ac4b719090c562438bd4832f31b40c88bbd026602443958729038e0c5433a85f9032e121453488db148d065e33a85f9032e05440c881330122071c43e95b30e521b5a43ec1510e561ca42be858b0a56339c43e851311be291a33ac3150bd2065c01d8191026631f430686372292214c287912b258e337a18ac197032204cc18a8ce50cea338c30691490a1e337a18ac7d7032e0544ad98191081204cc04883150c66118c535850f0a2633da18ac19702a256cc0c88bbd0266024418a895f0a2629ac46f8c8101221cac39481c717ae17fc5f58a478c72176a18ac091090e29cc2898d07062a1a2c68142e58e4e33fc9528fe0832f02442be858b032e4cd429182e492bf02446838bd717dd0b960c882e518e9238e0c88c7490fb29ac2868cde8eab00dc64a46758d2e33aa172c2e5090a121c048834b97aa2f5c64042e5832e06445de809105ca29ca18ac4b71a110b960488191177a1c9c53c88db026629a4204872b0e5216141bd83810b16071c23185f92646176c311861f065a154452a86c914ea0e8443e419783222ef42048133012230341728a692b66065c5398c0f08ca14348c28c1685cb0244242848718262f5c5e74197981e30240c88409026602441b98381038e56cc0cb86030bf2578460b8463148d065e0cb87151831065e0cb84090e561ca42c2858b05ca154c8a18c03062a1c7460843158c3e257a172c8e314da176c30f8462832f14bc60687290e4e12dc60a86250dfd06463eb86752fb631e42c5857d0a4619d4172834b081204cc04883150eaa29ec5358469032e1c5c3068c170fda1fbc8d4926b032230ba53dc50d0a1e2f240cb8c168eab5f1433ac2e518f20d2c2048133012216142be858b19761f5c2918d030a1a29ac2348c530cea062c2a98c2b0a6a29ea33acca51a060dcc1c08c1105ee0b4452542e58696318c65d8c7908121d5423481330afa162c3eb85231a061b2c38d850d0e1a2cdc6528d0505ca19d46084c638eaa31e420487290b0a1c9c2c587170e221f5c5e48d0b045a212c6314c5d8c064cd462dc2e72b661b7a3aac7550faf180c3eb475598f20d2c3aa8cbb1a06314c38d8ca498a717b4099819718224bd43fa8787032230ac365925a8eab31e4099860d2f7a5f5c65f875524d630bc0c897c48eab04cc3fe912b25ea305c0cb871d195119d665d85ed18b23174033861b03820f5439392b50fde04348d48c53239218942978d010e060bfc10286750ea9316639487270c5a0c743804c538e521c9c37f87010a5e0c748e48c5c948f29ac3688a4698470cb411491a69797) (ReplayFast.packedGroup 6 0x445449588a710de21e43b5944d0f8e242a453c5d30b9a17142eb919521ee242c87189448f9717bc1ee83db07c2262c3d188990aee1f2c4d4855128861bec0b7895b073e06ba44cc3db07c2229a3e5c52f0bde22bc1ed8609003a13bc05094308a570f6c1f091372a5a14aa2f7c5e10b561f2c2f7860907b620f48788871034e1cc405e865509c612b23e5c2dd0f9620f4449d0f110e2069c24587308f9717842d545ef8bc216ac16e83db107a238c2f7452b8b32583216ec5e10c62257c53485e10c62257c29580bd05ba0f6c2d5883d10e21cc49bb8655095a17be4c5899485bb1784318895f0b56178406180d1019e032405e852b107620f48788871034a1cbc398937721ee054435f85e70d82195424186570bde224c44c94af05b917be43887310e5e179c87881a50bc214ac3048a6d05bb0f741ed902b196232cc2e985cd0b8a0f442eb8817028217bc79382dd1eea0704033861b27c117be0a081bf0bde1eb43a984110f9529b61ee83db28b514ae3048a6d09de14aa536c5e10c62257c534d427034d14ae2f0863112be0f6c29585ab107a43c443881a50e5e4ddc0a886bf0a5222d2523c6c90b4914ae05e85e10c62257c52380c90a55291e2f086550e625b8c43c452b8c12138c2f0863112be14ac1ed859b0b56262c41e452b87be0f6c258852b02a24f540d289950f3e21ec39786bf2c1914ae1ed83e10a5621e440485ad0ad614944ca452b87b60f8439793770d7e14ac4ca4631948e16dc2d98630948f0f6c81f8cb31962265a4afc60907ba0f6c45784ef11b522be2e285d707b6230c4d0805527a243dc36c89a510f214a43b595668faf13843eb45e18c1213241ee83db08ca178405088ae91770e6c1de48af90fa22bc2eb85c50dae0f6c3648faf0f0e3f4a457c015004613243eb80e507b622d44ca80c912be37b45ed85b11175178626483db07ba22bc23285c5004a007400a85d70046291c4d285e12bc6257c05088c31342039406480550d961b646f54a47a7a202844d047d78b2e1f5a4d0c8c300aa251245dc3db1bda2f7445d49978b6222ee2da90e8915f13241ed88af107a43c4438898b131e069c3978731017a195425686c9132922be45785a909920f741ed84650ad626842f08565132e136c05088ba934315944d048af89920f6c1ee8465115e1f5c2bb818d2885263e87888712b22069a457c4c907ba0f6c23284d5099a0284457498ba1e221c4a4581a493130f6c1ee88db81421192304c609131e26242d583db107a43c443881a50e5e054435f852911b52626304898f0992291c41e84cd0b5226242f0856b1315291e26483db21e221c40d38731017a564432a84ad1311229e453852292bf121c242953c91c743c443881a50a261cba304c1b70c1121f61ed83e10b2a21f4453d52d0a4918261ed83e1114e26242cb87d70b6e18244c585232a5a44da304c5970fae18c43c38cfb19fa1822453c8a719061e7c43d872f0d7e21f446dd377131521f61ed83e12f211f5e1ef83db286a45a425547878a1a143ca8d463187b6330c66286098b5e43a22f0c3df07b60f842cc85232bb212ac35f86552c25127e28983ee87d300fca60434b9faa14ec76d43178d320a1a18ac319062d0b962f2863685bb07242ed87f7002a4bba100c4fb2b6a4e420c8d7572ea104ee2fd91ee826714949d3852681233f0c1188f98811f18ac41a408b80a200ac973944e805700ac0458cdf03225efc0489619026632741738ce70e2e1c3404741338e2a1c74047cce90c3e338a045c0910322181496b838506e6022c625813a81170644045808f0122586417393352f7e04cc22e845b089e08040c8845b011e1c7463e42018e4e30246528bb3193232ac3168c4d096608b446d408f8122064496b808f0122022c99a8c0f032258641738ca12f7e1824099916108ba116c2278bc119de3334016823500ba023419988550c6e177c678869b19f9023e1c28373093e1274144408b81220644302857d0b16022c5e58527011d022e0c8808b011f4cac271932e811702440c8961906e60e0498d402b80565f0c045402b811e00ac0c88605012215f42c5918505b9023e0c88605011e1cac1ed8729238632140c88605005646bc1f4419798e232342998c78811f0644302802b235e1dcc63c81910c0a00ac8d797bf0c4a022c0998197230a31c46348c49011e32320cbc7171911022e01581910116117c63e408b984a065c0c897bf0122586496b91612656022c0b483730b0a0e042c582f718fa187c2a8866b05ca329c38a8cf081170644995916100560244302858b230a0c52015c02b0c6200ac63881c7032218146198c4903225efc0489619175e071c3028c330c660804471858507b615f4395858f070e46b41a582e7032e1324304813300b61e1c045833310aa17821a5c02b069618c66128c70869700ac63881910c0a0f6c395858f070e16142be81c7235a48ac634402b881213240c897bf0c0a0f6c39587290056188c8e1846b0122064496b84c925ba4582015c1912f7e00ac63e861d0ce900ae3eb8baf0c6610240c897bf0c62065c048961902661c9c02e820110fa236c471808b00560d2a471c197012204641a548db8ee25e7491f487d896e31823ebc1912f7e189464687132fb231a23c3c63303221814048802d0f0e2f5c7f08c130e262f2c65347878322))))) (q (q (q (ReplayFast.packedGroup 6 0xac61b802f0c161ddc1724b8d80b630ec30589918406043442882e490e706645d741978bd631f2030c5eb1321009663e8c7518a231f40158c3b1892089c394802518e20184439852f24e6065a030cc7d0e521c9c17f9109224900960158c3b1892089c30787290e4e4d1c3138bf700c20b9463c88510e2204346468025040526464c88ce319de11240cc8bc493230664bee844b089a337a4a8c5eb18fa31e43888c591919213615086888ee700ac1c283730506185c49e45eb992217ac34e8691228a1dcc63a45eb9922304c348869d0c42163c2be858b0bd648c434b920f0a4612a463c8c75190231b46448485087614345c645eb8d2e092c110802b0e4e31e46248c75187632145d78c810c2a016c224802f0c8e17ac98a8bf700ea213460a9261191a305c4a8870d0dd632244c885f52c9125460e0820312a22d843dc86e51091305e394834f2c2e1c346444c15805630ec017805b0b0a162c2aa8c0305fe47040464c13992231c433ac6910d3a19d463a4c0f8c3e1bfa606c13501d1300e39487272b79290e5218341148930062df86fe97fb13542d54bf187322fb687981a697c700541448285015e45525f0c015075e097415a90e32a3a067caba960b004e5bacb214bdd875a55525edc37d06de0bca5ecc05125ae4bf49764bd7802a035cb884bcf802a17fc0e94bcd802a12840004b9b973615845cb4bcb97962f346fb84851bcd2f36244848b206d2f2e83d8e01090e410a5e4d115218e46625e3c35126092f0626897b0977b13548c94bb3825e4f2a304d0cb218a42cc30493d694f7167c3a04a7587621d1a536c5a1272126961d489a4935f3914b4e8fe693530eac88949a5869a4c5a4d0cd3f044a08cc7c9499b879a3cac6ae822f1f3925ce1e6825690c321844b982232b6d265e87b85652711169636585a4932b0eb43a1498b84e23f124c4c0c91b9124f61c2893c930f5dac7934981a20e46524b9cf55044e3e7243fc38b10fd25ae2d184f292b735ec4ad8d8292bf5b049f5495b8856366a4a7c0ef128b02f409c493d80560a1249ac02b070a0dcc142492b856a50ba48ec25d11270ecc4494905a31e0ef247cc4cd0b5523a6882883c91c703e485c48df86de352a40cc8190655236e1a682dc918754e41e748b580564bba457c6cd21cd229eb118899a73e145a14ac25b01fe0a52449c683055121fe1a692d290fb07c417c431185620cf437683108fcf0ea419547d7899a502a3e5c65d209d1f060ec82f88c630e6c7e4460982de59aa2ebc0f5074642822e9c4db0b5508de3f387c1046d173612481f28983173426084b71c5517367c184b91c610d2e1a58fb48b5f16742a945699f723c941388dc68a570eac8db44ed8b3a16e21f0ce050a7636ca1efcfab085a3ed21eec5a10b250f6e21484351aed0f4609782a685bb0e2c6a541d5807a46aa011c39f2de5005616e801500460f741ed81d507a221fc26485b7113210a466c41d580460f741ed8bb7099216dc0ea842919b50f461ee83df07b60f844cb979b0b6616bc2c9402387ba0f7c1ed83e10c621324bcd85b50b622edc43f8592802b0f6c1ee801500460f4416e84ed08763e9a276c3dd1f650f4616e83db085e10a47d4402585fe1c02011c02305ba009421383dd1f69009600a8fc080470f6c7d5401d887610a46be401587b615a41e889a50c1213b4474852b002a06d44c08399131654ba00ac015004a008c00e95e305ba0f741ed88c301ca03240428d151a3e344c215869d1a3514ae1e885690a5626922e2d46f034913b62b483d1134a13b4295899a89db13b41e885d30b9a17142eb87cb0e62465487b8655121626844a281352af91f2e2b483d1134a174c2e685c50bae21e443d876b0fd6320ca2688c3121606d44c0945729ae0d144ad8945071e5e0a276c3d10b8a175c35f86d90e5e0b0c43d89a10fd613b23c3c2b5071e4f1a304c56907a22694012801d002a0f6c01181371186064c29585292bc61afca8845ef86a25cd21e8c4c90ad217bc304883d21e2069c05e88710e6219540d2815107b61cbc35f95fb07a222d4a0c890505ba10942e685c5003a00543c380a711be0214322856f0c6a363a3c3c7310caa55f487b893c8c130b742d6c56f0b5917be1e882dd084a13ca1e8c4e9026a15a4264801d00020f6c0da85ab107620f442290cb21e221c43f581a50e5e0f441689457131625ca1e8d0f1034e069487883d1233218240d880fd0bdd18261d3839f0732261c4a7896b126a247439390e3289a23e22f7c1af027a21742f0c1c3038a0da22b4c4c905ba17842b48a468bc317849e884c90ba617342e28025003a00542eb80231342251409a84e92bc611c42f786550cba242c97e892b29de21bc9bb45ef891a1cc22f0d3d10992238c3c387e3107a16b44d084ed836a5c244c042dd8c1217bc3e582dd134a4f444d084ef13110b7630482dd07ba0f6c27688da85bb18243eb87cb05ba178400a802301ca21f44498787132a22d406484eb0b6a37f2449c5b30b6a420a43ec87d1125226666e85b719f507560ea8cfc9127005401186090fae03943e585e1132a22d406484eb17c237f45f185b121d121f62eb87cb0b8a1b5c16e85e10f0e1b2485185b720fd1f2e43e85ef0f9626bc012801d002a008c44c857d0afe1664af182dd112622042f785d30b9a17142eb936b12b6) (ReplayFast.packedGroup 6 0x23c2538cd6b0781294e0e481cb2cd21a2c1524a3786d60caa377c0c7118d15fe2bd865281073054041457d8dee31822adc09b03b60932250c6830e910f6e51886eb140d0b7e0da83db2aea15f41d5951d04ba0e2c1bf960b18120f3c16f82f705e6076434884a12b5e15fc0e38be123ce322c61086ef1a96156a49ec56b148d156e2ad8a5b0dda2a02377c5870b1a15422add1e70ce2161c2c68cad27d605bc442855b0f5224f437795d3136d24f6ae989c087b715f41d5951d04ba0e2c88094b7127a0f6c86181e700922f5460443db87560e2c1e782df127a0a0417c825d296e17ec0e9868d07b64ca20e9c2a903a60a8a49ec57d21c60eac12e838b296e440497e90ed050617fc49e8a53146e07942ff83ab25e226a4324861d1835294e61f852d135128de1d5838b04ba0a0c87681e50afa437c49e8c2321c657240808a3703720634053910101de0b8497e85ff296e0f3c6a58bd52a0a1a6c5fb89a90c5a155c6ee8a5309aa29c41cf941d2b7e15945174a71899a2802529c0551462281cb049384946f15f41d5838b04ba0a0c0f2951d21da438c49e95c921be308c08082e125fa17fca5b82df079e28dc0e994bd0a5a18b4538869b08d6294cbaa874f0cd6100c00e8529179e5b84b6a8ddc979f015450d4a7197ba556a529c69b01de294c33584030039294e53895bf14a528de1d5838b25fa0f3c34689a8927b0e2c12e83ab296e0b7c1ed96dd179d0f6e8f0807313510b7e12e857d07160eac16f94f12aea0e2216fc57d0756547412e838b079e011c60486910756097449e90c3071615f416f8389094215fc023951d18120f3c34a83da8aff01d403d82a287b7097449e90c307160eac2be82df071212842bf83db0b2212a4ad781e7008e11ac0b4840487b70eac12e893d21860e2c2be82df0712067c0da937e803b5d5cb9f801d07b635c24cdc99b146e08c4a744a379a6608d4790493d875615f412e838b008e5474604868d079d15f61c583810e5200ac17a857d127a17ec36b838b070200ac17983ab070a15f4141960b079e058c64e457d836a0e2c1c0802b05e60bd439583850b1e1ca42be83ab079e28dc3bb80e905520a8c4c88bff0c021a542544a3787160e0401582f302a20bd40128729032605a436b97270bf65384a8b806127aa28da64ec02b070a24f4141868d1811326615a8be10e5200ac49e8bff05e9325600b800d01c9324e2b0913299230ad49f14c8d8476567a642c16921a9320615a835105ed31e61be966c98eb17d48964c71aba631be89e8bfc98db1bdc37885da98d7042c6cf4bcf84ba2f3a634c25d22722f3e15190ff179e0a0a632d58511751d960a8876498c7432c8594c618b421d0262ed0f110e20694872872e913322640d24c5baef6466262cc6cb068a2192453c15b114d00d621f803498ab09ec13f838898a7187c35c85da860f0c1c1818f6298a33b7c1828ec8989b027404b802698974b5cb8584ac988b0be496b95fa988301d420e4c3f8c92189c2ed4c379102221487887a9186d30f6437887921961dac61bc1b110bb069442e81a6986703dc23884cf18d530be2ce928e985705e40be8bd685c7192c059847a802b00541714c25802a52aa611c0152a8d307e00a94d098370054a674c19802a4b2260bc01529c9305600a9496982700549ee4c0b802a530a604c0151945128600a84a083a700540e94bff802a31ba5fbc01527b52f5600a9342978b005489d4bb9802a51125dbc01527892ebe00a92a2971b00548e64991802a470a2edc0150bb5009e00a802692ab091cb7648c38716230a4a8d15d0b9211ea494c9291cce12e48334929896e12ec72b487380de4a322e6c0430b99214eb8f85a88eef011c9924755808a10020cbd2cb065e085a012c197004a5f0a33ac60f240d16162c287270b16575c42945eb8e5215f42c586d90db6180429242e58db647b4292419798fa065c1724333802a5bfc49442e5992200942c587290bd6585c2be83330bee148c34e8c79191231d41728c6d175e14342248b36866700543958729066517ae00a872b0e520dcc1c0972706670cccb2485db0d3a255431d86750eaa2ee2199c5cf2ec90b960158c6918760b3c644419798fa0094015872906e60dec1c0818d03260bcc0cb803f02624a9c1958c0305ca585c19942e58b1616142aa802b07020dcc1798c6918f20dec1c0832b183e323418385371645065e0158381004a0dcc1798c91070a163c2be858b05061a5c030819705ca4a0c29285eb0bea0ccc54c8a9d07ca32dc65f851118150cce01583328bd7162c2be852500560e041b982f30e521b7c34e85eb06670ccc61e8c4305a22ffa2f5ca9911e259245db4333a36a0b3c1698c0885cb15f42c5858f070a0dcc0158283070200941798c9100c2065c9418a9b0a4a4f4456241978d3a12ba030c02b18762f541388c80806b00d48de97cc804b009464883cd0b6e4792012c02b032e00942f28c3a804b21cc4a88061032e5d240128c4900b60bfc01582e50bd6214442a91a906661ddc9968c448eef016c01587272bae1c0c29791c9265a30fa2f5c60f0c6d0b964a885eb00c2065c4399749004a066401587270dd60944538402590e6065c0308c910bd62544012802b05ca3104630860f00b62642172c873032e01840158b8d032e21cc030895105ca01640c78c1a85cb)) (q (ReplayFast.packedGroup 6 0xc1c19b835706ba063c1cc8308911f15ac2d44869877a49e43f087e9017a432c40481b10b5603bc264813886130ef43f18871061243dc4784309877a1f8c43890f10392071c9d981a721ee09bc138892f06d20c2478848198d060a92184c3091d811f960d2879182a24352017c02f060e000445086df866e072400981c706ae027c1ae818f032a252c128893305620c449f2897712de13ec294925f0a4e4c3cbd442d39cee3c0c1698ec4805f0c1c1ae86df02220c1c19b8001032a00bc499894b05624f944b781bb0dbb252c49985c70bb20c444bb86d921a900be0e481c7060e1b7c0cc8251032a063c19b822110320444009802101c618cc434852f005e23cc4ac80c71ba2372c6878da51b5a16dc3c884491b9100bea6b87e30fca43c43b3888f0dba13ec01789090b3a43542aa86bf0dc61c7a017c1c9038e031c6878db71b7a36946d6802f061a04f43d8871e8dbb171c2ec81c70dba240c49d80c72d3d223eb11941911e121a608880130042038c2e785d90e0a21a44798953018e372c6e785371b5921a60e494d70fc2432ca2e8907018e36f46e7830d1b59206618386df066e206485d83c0903323cca6b87e910122ff236fc357060d169e6588fde878713542d34307839207340e396692dfe064c653818d014a0f0c1838819066246ec1b583b10dc60bcc36f801b004204141d88393077e1f84862920b125a251c07a83451c691b7e4628897241642fcb304307831a18cc0e486df113a22941ca834110d222fc2b78f6d1dce0c341834869913a0d041ca818d17ba3b4c0ba88b9111e22ac2738868911f49c444848698b3a173c2ec859723461a5c3a584af0e02507a36fc6df11e60e54aa794d68e471a7480d46df97ba031c6e28dcb0e36543a1e1d6ff031a173c0e38ca7032600042ec81cd0786252c36f94df06d60ecc17987011306223c49946df9296246445081c90036008408280f52b810f0e65388a12dfe06340e481cd038e206419891bb07621b8c48c80f5270a260a183c3bd10d21c8a000c6df078600041d483ad06d6173c2ec81cd038e1c04183835b2b850c1e0e4835b11a20c1c6288ed2860f0c341838f5491a33e8c1838ede8dbf0f0c00083a906d607340e386df11a20d6417981932dfd23260e481c71e6a5e7c7d246df8dbe0ea42ec83ad0b9e1c040e38f331e6a0f1479087151e511b7e36f8223078e0d6c7d246df8bb20eb41d485cf0e0207247b28f63078a3d5438a8f5c878700041d583a9075a072400d81c700420f0c4a3890f12ba24b446488eb0dbe0d7c5f78105118a03d47118e271c6a0c0c70d82cd03163842464c1c9038e07e40e88f10878700041d5801b004206d408283a9075a173c2ec88c90e020f0c1e388ed111e55dc44e48ed8026008407188f1112e03d4ad848c980020eac476891307520eac48a83ad0b9e17640e387010dd60cf460481d111920d7c4474c0987863cfa5f7c09f0dbd2a0633889ae911f1bac19e8fa280c3138ca4e40018002312454081b5111e00942e385d90db2163c009802101c60184063970d17de138c8cf849c911f171c2ec86d9038e32a444b8c43004a34340e883cd1812223a540cc490b8e176400086d915023222624c00106e607340e3835b18770bcc0b495c694a707340e383c9aada0bd219dc1c9038e31f461d82271891000619d8a530396006c0e683c900010cee5298cb706760e2c2e385d90db22a041c588f1038e0f2ca8d90291ea6054475f433b94a60cec65bc1cb00360734000c38917ba000219dc3cb14a60cec5ee8dd1038e09c479a4cb19b9a09c47984bdd8026008409880e294a70cec5ee838b07925bfc65b8cb107160f24b7f8cb7002600845294cb78b8e176436c81c9038e231c54087e694a7294c65981b501c5294e0e481c704e2294a659c1c9038e36f468782251b6d32c60da888f28321e54865951529be23225eec1cb039a0e240da8cb0893b1b2c364893a8677015c880849d067523360e481c710c21a5c6a647e79e623d841128d608ddf10f4984433b87161bbc1e483cb119a2f740da81c7112206340e887e7113a0cec7a04bdd87161bbc1e488cd038e07240da889103a2294e6998f2104523c42477cf211aa608947aa48cd836a225a377c6ef119a0e2c2e385d907961b6404f8ca91fd51bbe0e481c70dde23360da888e893b015c24e91008ddf0f2412646df8392071c477449d8222173c009801b19665c3436f8699093a138c8ae86ef014e0d7cb3446ef8392071c128881f0322235a36fccb30026008408880e3071607240e386df07925bfc3778db71b7a371411188cd059e54a2377d6ff0392071c37789870232354c69982231a811b7e1e4970d14a60444009801b014e0084071838b0b8e17641e581932c5a1b7c00980210222038c00d81c7020e537c5ee4a538b8e004c010811101c60e2c00d85d9038e59a452986970db2064c0828bdd9ca22f7465b8f272d5e3e6265bd19b022a5abc6e24cb387963f8a658c013003600840718000995f072c0e6838d2e825cdc1c44cab8d962502654c6cb112d21ae1c680130396071c010886b2e81329e04f96fe994b0ce4b42962099470e541cb89148fcf07240e687e699170ac49f24c238fc6515a60dc4e10b713026321966897ff173c0e485d9039a0cac19883b10dfd24de365893697bb03d44894a818d96) (q (ReplayFast.packedGroup 6 0x1f9a1e2c6df078a2572463c32d066e1b7c1e087e321e200bc0e381c90332207c11083b706c21a5c5d8875119be0e44a428286903301842c495cc852b19e414a47b1805e07240e3971a8dbf232401746cf805e07240e38f251eb2088c7cb46c5805e07247b082231f4100be2ec81c710322374362802f031e06541ae96171fd63a4c79a8ee11fae18c628880390f6100be40c802f0392071c12681931206029436286310b8e176436c8feb1fae32ac2b789368d8b1b1431888190d9e329c0dd46cf8c621b140dd8819005e236431886c50ea21b3c1ab88c7066e171c2ec838f0db226ac36f48dd903207240e396732cd123660e38819005e5d040e488d903321a5c12848d9903207240e38697049d1b1640c86c5005d1b762ce91348c632064017863106ba24fa318c1b9065a20642e381c90bb2071c36c863111aa3cc436e824d1f42064cb5746dd837220640ca83570dba3a440ad896e91ab1b2c49948c79946241a40ccce511aa0e6419688e71306231ca6488d929a60efc40c95310d7e5ebc47081512b1a2372672c1cb038e0004672838d017a0a1432a953c9307071c4c183be99cb072c0e392530001268632e8966933355948cb490986f2161c3a348b3921249c44cc4275a32a197413a48ab934234fc78f822d1ea12296455832d117e069439791870b56054435f88b3242a4e2c452494b92962282671c0f714e1337e39383b12201336e2ca84eb0b7133661cb9624999b43148658ccd035d335e9ba977c99ab07e47194cd3877e1f8c438937699a3432c8629603199b4ed49054cc98392071c4774cc5a5ae01342944cc38a5a5d72660d3a527ea1d0265fc6a70c921aa245ac2550086093a192c06d0086180c45a4321864a0c841c44cbd827a017c3a94cbb85764fca65bc07b19511ec609e87b090c716e40ca8862993311c42ba4c698b3e165432284eb0e9616e2173c2e7260d1fc622187f0919f09f413c9232919706745db9574908f0e6c42346198c320ebca1e825d054608446349139193219c46638399123a22e452788cb119e1cec6569355110a1e5443781a50f524ddc09e95ff00be30da53cd619095918661d7943d04ba0a8c1088c6919661864aba8389071a44e464c8cc7148a58dc4498a668c33097466383af287a0a8c1088cb3017a037c6348bb7033a0e24449827d034e5a143ca883d243e29e490f88f90c3102460488f2699670ebc39491390e56097415189910cd224d2634c3af06da0aec15e8bb718d132661c78c98995f16846574cb189764faa4c5c98b1b91238e26a88e280c316640304c558056315244bc39f112d22be0ad88ae893f00ec24f4caf83025a0a61ac02b186932a601592f089db16542764c53839a314a649c38d2c2912861d984a0991316549be4c7d8bea47ba60bc377182d126e01592f885c7126c17145cd8bf21732628c665291d09ae138826a83f707040fd4301873a0c020d0c59903410c3e19c830e98930e548754c4382ca546261ec3752e8d30ee1a0936898470d74ab04c17870a305a604c5a118da1d125ffc2bd0d79241648285a897df0aec0bc91e897bb037cabd4a53819254f24d5c1c7077a260eb4287e292ef049c14148f191e2515a4aeccaf000125661cc97b1077e045486746cf8392072c36748c98392071cac081991191254e0ca8524929750ac47b494782b60d1463249418392071c6db8dbd0446371249dd6b910c124661cc9570920f252c1ce891891af1a3c15346318c6224ca40cc3bf2a62534c8c891930fc65ebc0a886bf0ac643c443888dd0a52235c0d383f12b222362367c3b310311b160da886a8b7b1b3c36285bc920707340e3838f05e5225619f83bc9117158c2d446318c6222544454631920614241968941120e0e6444583370e3618c4b8b8bfe91170cb44a089030a12241c1cc888b037a549493c95310dc229c409e892d80be56ea318c1cd066e1c3c38d86312672251a483c88b037a546c397886f21960e640d890b300be04f461e4903865a127445c894112761cbc468c8791012223a3c8c6bf0f211f969f885b8865b0cb43f2833711a20e644818c850d7e4eda481c32d0fca23441cc83370b8e176436b8953077a1f8c8788871034a05444968903217a241a4a9c7e5066e24be1cc90ee920f06dc48348d1866e171c2ec86d911a212741cc93b68fcb1d9419683990fc922561a28341125d1f962e385d90db20efca6987e3093a43c43f247658732071c1df876529a50cb619688f3073206dca7c91992936225249fc38f14a524b60e681c724b124560638cb2918b1a2434f47658d7e1f8c3b282f891775c8435f979505f10cb645d88c5073617642e786ff0392073448a8337068a0cc4196816f06d6294c49f939b218e580a48ac8c50736071cb6393b718ca1afc3658151122a24fa462c5d90b9e1bfc49681c9039a071c19b8345065a23144a3492d9846071c8788871034a1cbc87b81510d7e251c48ac35105f122ee45d89ab12ba244ea6b87e12196517245dc39b122622ec3f090c527364dac4a949138682254c487c6e92f25241e9bb88b2913b167c44e48f38b3e501a478c7e12196431418448eda91a1cba475c7e329ad23460ca90d4918b0dac61d48b9868a437487b489d8e96468a183d1272ef100be01783070b8e17641ae86d8912f05d46494309abfe57bc9f5402f805e) (ReplayFast.packedGroup 6 0x242a0d0c9d5299228841df974b29aa534c45d87e32f5e132432a86bf25ae43c40d08a26924328bc46389d5299228842d1875107b20eac1a6892092e3168c4b4c1bb071624961ad961491ff168c47f8a2f118e2754a648a210ea20f641a983ab124320ec485cdd9140923fe0dd88f786ba0e2cb0a48c7874e0e3c16f8a112d020efa456c4bb2f610b7e1ad82de82af0f4c365805f21ee546c43c813d02ae1dac0bb81a725321e3a40ac7a31102482cb0186e302de26921ecc88f0b5216ac513856f09921e7450c43d78f2a20ec43781a72b2216aa1e9c98507a60f641eb88ad0aea205446387ab0f3e21e441e81a70e5e1cc42d580bd2b22461c32a88f70992264c4b893bf0e9a50148cc8924915b0f641eb881510f223fc9ec88ac91ff05444bc48ad87ae0f6440a8879272a0f4c1eb83d90aea1e7c0d380bd2e9e231c41e85ab0992205443c91770e620f4c1eb83d90aea1e7c0d380bd118e20f42d5848911ee25a448583a31242447c47f94191159242e1e988c7107a16ac48588ad836a22b24c2c3d3130a0f641eb89790aea205446381510f3e21e441e81a70e5e1cc42d580bd2b221afc8c38655099226749d889a697ab16841b583710e8e50fc36f4bbd8c020ffa4c2c3d307b20f5c3ed88810f4620f44bfcbcf0b5525e61ec83d71779258e1d886f30e91250e158833d27c9230637d84a087a70f4c46088f712fd23061e983d907ae205c43781b51182015487b8942927f1c34397491b8136591c04a802091cf1394b1648e184c2097c9ad48a391ce1cea183c30721ed208e341967687ab117c831431383f20c4a1e9c8f7037206dc45183d3130a23844b184d3127e23cc48d43d383720f4c47b88e112c625e42b383d907aa0f5c3748822927f0e8c49f4bcfa7d6239e25d95fe87a723dc0dc88e112c614bc1e988e712e10f4e2b683d2978b11d40134bbda58206923c8c87121e206943c8872e97735d8c20e4bb78b3a485a4d5c1c900420ff4292453fa31214fa4d1c04b21b5268620d841d0b7e00342014987880632224bec74b08364e0c4be49838dc614f24bec67f14f525be2e0847a884310041ff800d084124fe07f893e914f1b344534967a1e252124aec2b506a24ce23cec3f10f3a1afca66978d0caa54fc8cf494d868243ba4a5c6bf0e621954a66493f87aa0f5c8a681b091c323dc49f88e09283165c60d493f87b20f5c49bd3b926ed23864708595126e24fc27585b90b3e06e44c2493f83721d2c4c24937874e0f641eb81b9036e228c94d949a92671c3490549158df6155a485c3d907ae15d43d5879f036204540d349078142066a481c477039123de1cc83d907ae51d42ba48e787b20f5c4bc81b7114615d43d595d31bbe2614657894c91c306e44b8482d8d9246cc9bb43d387a60f641eb86c926e620b246ec38b238d2366315887291ab077431f8256919b1b4c01348cb84ba0db415d828521fe012401048c99192413421690749193111421c9034918f0f5c1ec87da917f0ebca00479d8b32546c397815110f21e7494f48b3ae9a560a452c2231eb522861cd9785077a1c5438d937527ad22461b2826f17d922361d284d50cf245f2435c66b223d20d66b182291ec920465e78b3a8fd30134b1e47e78766444a3d8c18f0aad1d962fd864b004d000600088ca8dbf000460440838002020a367c00118991b160008c2a8d6f000461f45db800231b22ecc00117c117560008be28b9f00045eb408f8002023a00ac0010029171e0009648893b000435b43c580025f5219dc00118290cb60008c1285cf00045fb41cd80022f520e5c001287107260008bc4838f00045dc41bd80022eda017c0011069009e00085da80430004013401b98aa07c2009c05105cd000601780010692004c0e4802f038e06f443082210b9e171c66480a10c89004e0e4802f038e06f443082210026006c2ec80212c2e072c6648f211eaa3e8497092df014e1b3c7ca84251f36186c2868c470fde46a49358ed3031614a424e41cb80020d240174021800206f43b24001800206d401081cb038e06f42e385d9039a0bcc17a81690dad072e00081c9005e071c0de88610dbe08842e785c70bb20dac1b9895d03960e3c47b86970c8a028446689a111b21b5c46487e683970dac1b9895d004100060de800110d606f4000893f004306f40e4802f038e21842ec89332c2e23541a386c51e79000601780130042000447b80e31142031c4a041bd83320f140e381cb0dbe231c34b90c3037a0cec2ea87b10fd20cb445f47e9865a01523d8c0130042038c01788f7122a22822eac1bd078a071c0e586df118e1a5c861833b12961b7c46383c5038e07240de81cb0d2e430c3488351066e17541c982a5194517561e087e910121f8c43890f1177a224493888a4837b173c2e383c5005e08844638645014206dc0c781c703921b7c34e8987022210940e5869721860cec19b85d5037a17643d8897d111a242c1cc83bb24e222cc3f184df11b243c440889a3034e069405e80c1019a05542568757246234b23d8c33b0dbe00bc11088c70b9e1a5c2e3864501421ec40ca81c703921a744c383370ad623741cc886891bb25bc266881912cd23660b4881891931b244b748c7805e07240e3893a878b231c19dc6df005e00041c683c52e821a5c19d48c78b8e176436c88c7005e07240e388d50332)))) (q (q (ReplayFast.packedGroup 6 0x23b61a088ec99fb1a747af4cfb8c861aa439f86a299f316fc2034cf785120a1c0268b8c99eb37ec6c581131cc133ce34a919c99e315ac57c4cef830a060c0104ceb83b2430a674c6cb0d922cb2673c67b0ca533962b58cdf9792279266ac56b140533261cd883b23162112662c56b145532f62bc93008cdb194c01346658cda19940134c15982a0082655d3851439329e34486a08fef1bf437a87f6994758f463cd61908d131be15a86fd184931b6a0f865298d71b2428b4c4d80ea155a623c02b2b7130fe34d8288986f0e6c1d2977498572e3405d4781ac324c1c29141238f02048a4adc9510b252326464895a98370fecbc44c15971a475a609d145268e444a35ec5010d792f1e0c08bc698130d740ec809528192f5e0bf8bd697ef11ec2e885c90e012fc612e828297c70d0c9c64be180de155a5ebc17b00412d3e9c089dc964701d40104b1787525aaa585c1cd04260a9a577c33b18fd240e07b8c6a80c353dc03088192ec6240a569c13d153f05dc531d203001528be27986a2945b0b9c3504993a1e220f45fe40f981f206e44c94a278c02504250ccc95239d27de32a954c9327068487080f9132623cc0d08b892ba61e8c87888712832069c39890f7156e02f432a92fd165d264e07c81a11432289c4c987e1219603dc4fb4a2783420e6444e89992ade2c2a50cca1917122f2457d4a1981f222740d08afb14322dea07cc1bb076e03e24b8c63f1236512a07cc1a101f206ec4b88055169a289cb0f8ad0944f25c445b9633175122de3a688b692e3068451384d503420eac2d5883b107a43c4438897107160d6c6a5941923ba31e45694971a83225c2513c1a109aa0e344b485aa93ab1d34a0248318eba20c2492c8e917f920fe5fe87a1a27a377a32dc5ab224e465207cca2701f2196c0d08055169a1e841aa8b6b124a4e045d447a1834201545a686cb162a1e84a878ad08f4301545a6838d1a962ea487b87a12969196e32d835b06aa0684492883f15c22bbc9c08b16907f20fc4ea492583421d343bfc10b01ee391232dc1a10cb628bc54888c7161e543c248942d28521afc32a856f09925334581465b83420e343358d4b0efe2c5c32d892510de21e4865876b101257fc0d381150b55196e1c684dd0cb622049b58aee8eff0e346a581a10efe22344ea483f907e571459149d5969e20feb1495148eff19ac26e87a32a29137687894ea81f32e1c57d8a27034203e4531412189ba50a207ccb870cd6135407c8bfd145a42dc41e883f017a43c4438877f29ee069487b872f02422dcc0a88b2f0d7e02144ea4a6391c62ada523d0f70f424662517cc6f2a2928b65c096f1148d289e0d08a27145a2c5450c8b9e945b068451685d3161622345d04a2d83421d3408585d32aee2c2a2e9c5d328fe20f2513ca2716f51dbe3b79514944f06845c38afb09b6032407c90b694430e641df964d0fc1286607c84cf019242da270c4e1299928463949178905f197c42d882e87a70f4c65e4a0587a630da42ec3d310b91d861e9876083f70f4c0fd400b87a6002a3a9c3d30ea520be1e9882e90630f4c418484987a621223aec3d30eb91d5e1e9875693ef57fc8cc8b168da31b4439949e788de12ba4ead4af14c52706aff8d2f0239269e87a95fe934b16dc823499d8cd653da4c9d19703fa2c5a4c2c83d108a4ea4bbb49798db63f4a4b8d0f7153d252e4a5872e92b325645f84969a21620f21a6c34d0cb50c0612d8300925b0e9ca5a80f504b64e143719440924b43dc5704921a18a561a465c2e71195242e26688d188e2466407f867922950f261c781d9056a0f22463c8d126ed0b2e0e682a883430b2c0d08a2c8eb71f8cb8441a1834223cc4f383a303722844a7c81a111e646644f342cb8eb628441cc88c713ce0b2c0d08683279623fe07794cb1159231e3ad8a1111770e8ca7788ac8eb71d6c3a681a08eb71d6c4f381a10596168c0dd88b78d0624241d99113279631fc393838d2ca239acaa2475b859606843ad828f071a0eb4b2883cf1382042c1aa80ff140a568c66a48ad8fc220ec43783bd102b0a342d4475b93322842165c9d50eb628441e98399034222dc4cc89e711e628b41df94d329aa4644a9887e10fc6224486590f106d206c40d781a702860b2c496475b93aa1d6c4fb93d1144e532451081a10e9a211c4f3868318fe50142c088ad102a0e7c50286f90de6071c36586a118fa3faa456c79510de069439781510d7e497a423c3a323321e8c86596632be92056865919913ce06c4077889304b20dbc3ec8d4b05620d54502475b83421d343ad89e711e625a23adc28f01fe042c72241a1945e06845e489e686170e9c86590c506161f6232dc38b056a477440a461183da4d7466245bd856a0d3c8fd43d984ba0ebc8719597296e24d410982e6834306844fb8a2f074e22dc1ec8a11077e1f8486590c52c0657fc39c873b00be18441e983bf0fc643c4a6994d5034e069432380ab0ec216f21ecc3d9037228b21ecca2f034227dc1d383d9142254c4a69884705a222b4b1c43d9ac662754a648a2121ee449c1ec41a1945e068451688c713aa0b0c45b865b14220e2c3a789248cb70f4c1d383bf29aa534c3f0865b0cb2224486590c50fb2580c39c873b02860c2c35586110eb5068647f8971145e231c4ea94c914420e9c49081a114220eac1ec883b243e) (q (ReplayFast.packedGroup 6 0x168c1e683c704f21324279866b0e9a1a7434a8c51111a33f44cd8c2112d6038406c8bd7119f4c34ac788cf0aad25ae144837d2b1e0604197819703361fdc99a81e70c0a5b2caa69788911b1dbc4b54279a3020f34003827909aa22347cc427989aa09e42b78fc092d731c4520488da1ca17347e186230c8a17e4793822f1ab1173611a8d5884f31dbc51e40078216001a10fc6fd0661068e2808700808f07645ed90ec800f068c023800709f642ec3359667012a06340c985cd182a3f5492f8e3327e63dd435a41a3808e001c85d81a3014a063427d809b0326087c2bb8132843f1f049c841a3808e001c8c090bb0e9a13ec052809b012a06340c98fd51eea100c2928529040232f43159654830b0114020852481cb01ac0379390808f001c8c083c721760e3407280470cd62354b33818516c21bd437e8fe7004e0a2462880d90d22066ca2881c8808f039485d8007008e1a749a782550992235489884fb0346155c8f7925f02a21e5c2d54047a30242ec072804718be03645eb819b02a2135462f80bd1fc503960039181078e42ec1c685a301ca235410f864312e6095401581db041e08345e68f8304f21a6c34a8fe7142248cc636802684f32f340158c5f119e1354808421f843e13cc62f421f8302009446a821f041e45149c885570b0e1bd47499232843f2354ac1833104aa0934880832b23de1a5c8b0827918a65e3432940e5800e460485d80e50e9a23543218255269e44c423584c90346155c37185ab107620f486288710ede350a0d1d13109f6087c03b8551228215dc2e581890db2149a072c5a309e642ec46a9181008e100c012800709f60f1c1c68c5f23a6223464a80e50d2e007c12f8ceb07125a9c0a3933b2f161542023c00d03b625ccb94824c800f011c00381a30b9b060404d85cc8347001c02381a323020f1c85d81810cd61a7434a88d52cce09546288b61041e3a82003c007008e068c2649181071a026c04a818d032630549f9837d187e02f45344007808e068c8c083c721760e3434e934f04aa19acb338007187e097c5eb8dad1fa9011e0d191812176168c4b5956303020f1c1c684f30d3a23547358047187e10547f3c37d04c20cbc750c6f5004d2ffe2808bfe92d7068c2d195632302068c85d838d12d61a74ba28e6a92d725ac0d14d43a41643dc5724c9b843e154a5b0c331065e0aec1068c14911b325412a86410b964502320c3c7071a221c4b9934f23a6039413c801f2d610afe20b807c834746041e390bb071a1d34320866b2cce223406c8bd7057e068c2e6c09522090afe335966701b22f5c00380a5012a064c60a8e3327e60df415f82850b9a1a8c9428d42800f599c06c8bd70336001cb6581d9269e49b464d9131161331d42ab488d98be0a1c25680a5265519068c090bb161202f4320804700fe135487447c1a28a4d7c1984047808e1a5c14089728c832c248c08c95078e42ec1c68641007e02940c681932cca474c0128fd5003e097c7ba8389241a135489285570f825a9a320cb0921762d84320888c96c332547ea819b0ab649b493a488da3021d340b784d51f8215bc5b0888d1fcd190632197450c812c268c0874d21760e3462f818d1612135489385570dea1bf4173911a9613317c052809b080213547e085ab107a43c489385572bce3a84641876f1611449e04a9125814a4d7c0a39010997715e42bb8cbd26be154a003c0e1182a3f54126802b04f2001a320c46508d6012c32084068307060c65d41a398be02f407080d917ae2ff40cd883d02a2068a88dc287051207747495105832632ec60a4bff8dea2ffa023c38d0302066c023923723b2007c0ec816ca2031a4412a50ff85ca149a87ac1dd04a143ae2cd80e523a6499a41cc5a1107244c48fc4d2fa23e34bc14250e981ee0474a52877ca1cf17040f950e5ae5a3e627b2cf651fba089c79a50df8e52199449a4ea19d42143428781931d553a8681e81930a223a8286ec0452ed115fe130857ea19f4c7c2a850c780e601a412a50bf84ba0e349cc911e9f2716347c950bd8f46432c878887110765eaa85dc3cd23013f9e0118ae89fc75e1c2d54007833a001a7efc1d929c643b27ead13123c6155a7e2c6a7197e1a227dcc2890bfe0a0a7d7ca110cc93e8eb3886649f27162cb3f83889f07060c5c683209eeb18fcb484f63889a11046b94f6181fe5b6a7adc69b28460b9a7aac56b17093d4644097ad11093cfe231804508d53c7e2d094049da715e4a2c4185830a060c60a4ec982d257aa762c56f143933966728cc49d2709840134e91a3322792735c46b08d21a6c997828700964762733c26126313946b42883c9c670e3ca394e31899a2892715c62b0c3e11aa713d285028e1a8a70dc5db18c137ee39f8dfa9c231b5460d4e0189f6154403c92169bfb511c052935e9bf731442ed488fac4643c441e888e9bdb11c426684c49bd71bec1984dcfa53a54b4af548c18b4223026dec5550aa205fc9424db3a6560a1a6d6d6cb033536965b89623165135ae7e58e45022e358a6a6c56f141534fe31f86a29a5f01248ea4d2d93de4f445074d1f970a4f445994d0d9a1a28aa689c3f908d1343e02288669a1b4f444fd4d0b942e4f444f84d09833a57925b0c02316c1341e19c8c8a9a0b48dc0cd4c15982a03640104d0386ba4d4a680d19913bd33fe7be83032011) (ReplayFast.packedGroup 6 0x5a4021913b25f6042c27d8d5f2b1e0104335925f1c22310cace8c1505e60f1c0bf84192dea30fc2ab86e30eba333c26492dc8083001c8c0838d10720d6c6a591790082461426b4041a30220e40f481690086563c003838d06b6352c8bc8d5f227643946678041031a029c3718be080870d6c1c68e330d2e010a41cd181071a25cc58b800718422d3c8c0838d162e042c0f484fb0b420eb45f38d4b1fc620e4b2890e9032a063c15f86690c7a0fdc53486a90a52583c2648e510b5530864b98007230207a427d838d227a16845f38d4b0cfe43a40c786692722457465184c90d5230842fa85f72f123252651c5ab107620f48658871233244924b9c007230207a41c6874d227a46448d383a906aa06044b991270b561324651866b2bd64a741f881932c22508c236863d1fcd328e00391810e9a46444b991a703020d5489e838d2336333498685570dea1bf496582e7001a025c65191d8999b0e9c666961a92e746041c691a703020d541d4800703d21d348c8913d22d20294321820d041e23544b9819b179a3f9c0158161142248cc1738027283e33dc32980bd0ce24faca528880a34f001c8c0874d169f46448cd8bc9169d466e5e489daa32327ecb148c92a31745a40528643226211aa89ed179227a46165e496e6a2f327ac8aa8ec52db145a6052864318dd455607f89eaa2931bac4ee5141907a137643884dca27b16a4893c83d10e22f24892d0f713b519e633c89b2a1cb33f487250ebaa02324a6afc3a11abd3396036819699bf231c51541e9800e07a467285a9107620f4865887119264ddc66f4c93a33227aa021d34f03b2548c0c982f3056a324a020c043008131e68139094808301045ed91fc83d346043a6838d1a960d7c89283ad0216063c0ca835b1fc616845f390e90e8a1c9c3349181000e0e342d191271fae5b8431e82bf0d5222ac63c84e303d215148758a68a27726cc5e489c4a26720d47d25127918e26fa892c5a1233a330288dc2331e69441602284069b5b3ab41158e8698f331e445544dda72a13726afc3a513b9324e036818d1fa90c6e8b092190509001e8c080071b5a441418d886b21be4ca403a8d5e863744148c080071b5a09e48878f1f19260eac12e838d23c214ac340831b162e14b42ab858524825742888cd5f00ea5adc99490be9abf324c0c7838d162e0b7c1d5825d0aae16143ac8d5ea1bf324c1d5825d071a478429586290636437c16f8b172b9214b42ab80191abf5a9c6af8388a21f5adc50c82df217d44166d69181000e0e34b2950e98cf61b7a85dc67b004d3f8e1c681991a953e0e27d8e938b320fec2924b219c7a045c6ad44199ebe01f420c864485a30b442888b208ceb08ac33a4e6b8cd6503a6e3c18d03264fcc60a4dad800e1dfa6a1d1ed2875068e0d1855683ab122c0ea4d2f8c7e009a520c35f148129a67dc828703d2173236fc3ad0dbd1d7688486252435044e1d48a1081e7355c0898dc681e303cc078875c8d6b0b3cbcb40078d6a4604003886b017a13545344c7384ba476c16085550b1a0e22637c35f04a9048e1088123179a0e2262ac25d222208240e6967118291ad68c08007075609741c682790d6a0d540c08a1111963154173888c98ab001c35a918106aa09741c682df23c2331c34a86910d1a5844637471383e61a3414246b5a3020e34003827905be09741d583cd0e26223433486970d3628641418c550d6a31be26a8ddc8e2746041e6800704f20b7c1d5825d071a478429586290d2a1a4434682e1223e24d41428c95191a572446a86410d6a1ae426a8f991f861c4c38c908a9197084c10f488d84ba0e3469742e1875609741c683890d1a24d213cc0571082086632a947682470af410988ca800f08642648279000e46041c685a3078e223408584e318de01fc0c9818d05c202f409185aa98df138c34e83cd071a33f44cd930d2b1e39ac97981812c3205a40cd4915830224521eec72707b931b61cf96da8433042c10c4c218be658ba4b3c4150c3e155a467c5772439086626a9181111a0f1c1e68279000e0e3410c809d012e064c0c688cf182a19ac2818bfd0b9a20f44b38288919f46040038279079a0f1c4468219031a064c1c682e1119e1a5c1408090919f5994059825f04f202748e991810e9a001c1c6893523b20e244678c210aae1ae463686910c7a194c6294c6d8d46118c88485ef2c31308604e841508b21a8c34485c103e656746ee42e1812e02744208c210b9a0a0c144802b272e3154a5b82e1183e3d6c05d974f265d17361be814f17190866639838d18be3e6487285cd1f8618f431c869729fe086449a8fe711ba5902446c4d52302001c3a6888c985715e42bb85529843025c04e85890a0630ac3674b618b42562a4b5c50118ed09e608582788edf170c8874279800e09e48c0874d16c21a74264876f12d615bc31a80f71cc529061ad963e84f346040038279031a0f1c1e68a41071a30fc26a8c20987f1a5c97185570c3e19142e185f90e020a14143803f06fa4a9c1954c21948246040038279079a2d840c683c7004a0244b7a80430aae31cc61092dd0c4a1a242e885c10e0231bc0f94c21800e09e48c08a41079a2d840488043014e005c0c696f50aae0e34b3285ab107a21c49ca82890d460984be04b6189aa2232520c74d230125ae6388b0684f300940039181071a))) (q (ReplayFast.packedGroup 6 0x5cec5ee414ba572058c0a5925e97432e843768b66a32713943ce4bed97da53542449192a43b097c8eb521b8dd23f225ccc56f0ad62e620fdc13f03f54866a0c8ace929721c44a54a7989d2037c3358a7917b94076a8f93549ec71be43798f3b838e2f12396c2b10fc61cb43e69678935716644d546c58d8a0aec2e7472d8fc21f8c3ec88710e59388627481ee9b2f31f48f785fb0d4108b61168e209b2b19548ec4d3d8caa54825e2c4ad22ee0fec5e24d3b9a7634f47a7822d1e3935b66bb92189a9f004400681869a7734ec11382331a9d34ee7c882251b2d08d611a8d3b045e08c46ca4d3b9ada08cc80e42359e763d3411a8d3a9aef35dc7b190e49aef10ec22384491aed361e6c396fd086a35f290cd7731b0948560278402a40f531cbb450c7801e431a8fec1952d0e254a8fdc2c5205147e606d9498832f065c1954333804e0cccb5f51e5868251aa8f1c4f70ac214f28decbc917152f8e0809436946f0db451b42bb857605849d047d386d21f4c5f149e7a37a22bc27b80bd1036279c40b51d98b9e470a3b6c56726dd1b360ad86cd0eda22ba8e9c4fb07b9226615a92cd05ea054435f8898a39b4d4479051c989ca0fc4a1851c78d7e55a28e1c4ad095e0ff423b80208e4b0d1439251c1a49a0cd2461c2ab04be30222a0c541231252ca0e9c37506fa0ae40e941e983a229620afc35d03d2057c4614ca38fc224864908ca2a37b4d9c9cf88ae8ab7081cb23878b06ae156a8dcc2c5280546de04980208ab7040c080855b004107a612e81e8810f1d5c0434c0982be059401041e9981207a28dac34521b146ce0af8020a35b034455c48a789ee158445347258692293238fc7250a6e1c7a0e1c1c3038a1f628d5c6cb19ad31ae27b8c6a926f13dc49b498193024e6a8d3c39b26c9466e27b87daa3230d24b6344f98ec213e267bccf724fd463e2ca8526a30b5a04a2b43d9871e0f6244ac39711290cb61d891a50e8e0cb437986f90cf634bc3545179a96219128aac67114e91eae3d58c98a29319549d9513f83b243b47ef952d17b50cee19d91a49883310420d513dadf639cc3545127869243ba892c34524e1444646e93e8a21f5754a2650eb8b6e402a874c1bd0271439681c90790886361a620cc4121bf189c8a282a6a18f003408750bf9f6237442438fca84f709ec5ed4fe7827a2172418c33728ad19fe0b78bb6882316fc33f8082881f103c208883090871d343418842955328040638aa89ec3098c01048df871a352a421c8931086237a728c34f2b0538c68c788f89c2351745524d5f8e4e0ecca8e825d071e224c9d18101000206f4a298c1e85c313341704d3f84c6327249fc37d06de0bda448d44d13990c2e1cd933f2a6a0c2c448873091430e6cbc288a1115a1f8c8628871127e4f5a685cd0b1449055e87b886f2196580c0ab95fe9a1750ac5644cf789ea205a672c83d11f1333626d865a996f1a0489f4253840e094a651d0c52196580c184816f2aa532761d791c68f931a043e44c9b8202040c01041238056048a646c5a10bb61282639c5a113a93156b36961a988f1b2c9ac4c3f8e9a4672610c16f2b952f8640788f897a74514b9c41eb8cd2529a0b5c6d502d607aa5a7cc9b0aa11f2631c86a680171f24005488981922222540c0c901a22762021c4d5008529a607b9154803717fc00d499b807649524b9c3cd133523763a690e8919f19a469f42eb85d6311a461c38f279d0f5622983d4864b0ea446e423b84760c9241cc00701f11e2e12e8cc68bdb4b9c65b407180e24ca224fc5ed093d09e608882788ddf178c377475d873254922ecc38f0bb11c4e07f941c8c831354718452b899a13445b744d7a89a2aea20cd19515490b861d18f6085bf0e3c26e42198f1613e20f4c1bd21d9010e2668a0c808311e4bac4007a3020e34020800705be594c58b80432222437a021c3ab04ba443cae4800d192a42fa003d18100820eac12e8007071a1d34021886b0cd6036449a82852a0e1a440f48355024614ac8e795af218e3d7cacb89c48247097409141e990d609741d595070d221a5407080d917ae0e343358285126a0b7c0f48759239e0a84ad78c6f03e658642e188cf18e507a634886950d0221ac07080d917ae0e3412e866b050a24d416f83ab0a56323462a81f32c3207a429685c3119e0e2423391db242e2f4c6854043a302010416f874d07560974003838d008608641aa81811422232c173911f126a223414280bd071214ac663917b0646586417084fb26050b86686966d0f2a069a10cc00723020104021874d05be0eac12e838d05c21d64b5b8c9d07120b04b5385c30b9610641af888d0d2e1a6c10c441984ba1c4ca6242e1a3020104003804305be1d341d5825d071a478429586810d1a1a5434882e1223e24d41428049191a07a41af86410d720866b198e31202107a6b5a95c88087015c10c95748083001c8c0838d03d2042c41c835b02d2352c0208b17079e230c1ba81d921d6563c8ee888127d6482c54091488083001c8c081e9071a20e41ad8d4b02d2010c20c80411d92135c7188d5f09ba22043d188a289af46040f4883902d2010c20c80412b1e001c1c6835b1a9644ec27d85ab21ca20ec8658c931abe333c371818d197a155c229852488330d6c1d481810bde0ad4672819a8083001c8c081e9071a20e41ad8d4b22f2) (q (ReplayFast.packedGroup 6 0x4b5cb984a6b88da12b46bb8d49127a29aa4c9c99300ee066a4c9ca33193a05444c981a4993b26dc4e296d3286501de6a7942f06ea0adc03b4b0ba28e08741be868110f915768c085a322c658542ae8151030e0e1c1c28c9d13771afca8d455d856a56b41d78c81259a066caf0942f25ae2f340c096b7185a15743698b0b02d5157607c86bf2dbe44d469f846913761574baa4d3f8d3a119432249bb832211a44dd4187856a56b469f8c0880ef353c0c3942f2dba01dc9265253927a280a8a3d42f228e0bda928d7270c8934fe0cf8d3ea28f5b7c006821c90fb531415485bf2dbe5adc43e4a338b4628ca20cc39f083128ce16e81ba93775d4c4dd942d146528be3378a2e942f26c4a648a908abb158c2ae8a16957f15dc2934a17942e543c55f512f813a066a26bc4d716fd423e34e9754912322445064fc98ad62ad277dcefb211e14dc8414aa981922aa2491c5a91076432c1d391471f9257fcb018539124537663758dd923fe4e143ca891e9dab1a0c2cc85a11daa1bc437b81c728fa176c36a83fb225d08560e68214a43331c44e5427784ee069a8fcc263020211dc06b80baa36f14b4acf918b8c5a155a874c3b30e7e1bc48744215a6e20a9c10a8c16993b0ad464e802b05e9461e8418efb0a6a41828a0d15b24c9446e219906296432c847e047df8af21f7a874cc1729893d867ee911b1ac53b166b196a11fb9342e1be836f19e35c9ca6c42f18aee0bc2666cf612b912fb677a853b20a92c4e1be9253182d23361c5869126e20a9c1be82650c465c9c013416bac0a05ac4664b0f8b46135492889ba8347068c2a94b0784ba0e3ca294b0384c6475a576c4fb2bf9150607f8540933b573c48f465981be2672003c0070cb206d407c400791c619640da81730cb22b7457680071792342a576c3a315da3b245e48a69283a5b6c57dc4d51d892bb600383a3179229a40d887a321e242f490c8a2a95d3231c5674ae58ade2afa570c91f035d2b7e04c91b695bb0d6c16e48bb98ba20f21acc38b06b119660b982e103f619640b988bb16f507ee54681fa95b344c45a74a91918e287a0fdc659152205cc0fd88e385c205ca26ec007299227320fdc50907464bec4b288e3101e15bc5b780a109de2f2407f919916fe1e8c3d385a112ba43c443887c516aa069c0d2873103f602f432a8ab3071e1374144813923f2063c5c68ad780ea4e42407d41d1e2616a4407891e91c7001c50688e315652a4632c817305c22a3e4638b789297231c507465982e6266432c817301f213a44638b81074603fc8cc941d0f46252c9204a8d917605ca32cc17311761962544d0cb11592a1e2b589d28cb305cc32c8a87151215ac46f4a8997922e1232cc1730cb22a1e2cc84fb23321aae62e87a28cb319641c788390cd64e1c06f8e6723f213a40f58a870bb64becaa88b8c8cb303fc8cc87a30f4e432c87888710f8a20ec4ae81a5034e1cbc8c38b57156a07ee438872f0e62179c01983a304b603041b4865905261aac0fd4a8782c620e2542c6890c3a1aa2488c86f10f2432c3b581af189e069246fc3a30e250f0ea6b89ca82e70f0c0da88ed12222b641cc88ad1142231c8658ae5216606c402f88df15c25de40b98ae91079237e02f8adf122232bc93d8ad6878723b44ed8a87150a20e45448ad9078620ec86590c528ba2b5c1aa977d11be2b92544c8ed13b62a1c54288390aca0e64a124a8791da33344638add15be50b4a14856f09921e7456d4923897e4b42476c8ed036a23b41ad838b124623b41ad838b15122a3c4e38a870aca15bc07c8a8b1d92174c5464a87938e05a42d4883b107a432c878887123ba320c39782b5151a1afcac68a86951f2a241ad838b29922a3c2b2856f01f213ec54889e31d922782548c16906b60e2ca14950f09921afcbc1957f0a52497c302805125ae462c2014a8f8b5250b441e90f110e247740d38731055e0ad413789dd073e0da2544ca89118e2a3a544c8c724b1248e41c91412ef123b65448399114222b446390cb216606c40b786e10aca15bc491918111da05a41a889071606257458348ed9142231c1cc88ad219642cc0d8892317da23b2491cb1312462c3c48f895d21e223ac5764a89952215942b78cf115f62bd40b492fb1d922bdca6483d71512432c41c8d0309de028487483510302241a874cae72b1e0e7c0d781b102de03bc15f90e89523245c2d4883b107a432c8788871034e069439793770d7e2be4548928d071e5e0c573839f1e26247ca0e528d95f21cbc35f87310caa054405e8a8929922bdc933c4e927612a46933838f2f062a428c9c80911f13f9e878875a923f017c7f381a491db247c47691931605247e02f8aeb123e49eea6b81710fc62ba6878885c91db13ec0b48ec924be2ba435f88ec952320e4a2e80072e0e25645734a87ae0e50b4548945d150d228e86590c5114549d63ca87152a1949ae020802695f7159457d526986a2060437e83310c5e155a1acc3591a95499e4ef941915110f0e2b283c2a4b350ac4f246bb8b965872160c6bb0581495606480c7153522d612788b52d79494e0f0970493ef069c39880bd13ed49062b29712a47f1bb4504521b8aca486a67fccff1de9106620c8b548b5b13442d64c4590e243c40d381a50e6202f40a88655188948de271879c905f179c417522b86822c7a0b1c0df0cd6) (ReplayFast.packedGroup 6 0x465439786bf24be5064512417187560e2c86290cb2cda0c24105889e808705c4021977901f1010e0b885a90b560b0c03b835d038a05a410a84db1daa1e8402144db8a1215bc26d921926d61bac44291ff0f5205bc0cd80a511f621f226dc9d91586136caf58ac882e301dc1ae883b219643140b880f90cbe1f7615a83af040e591cad6832b2d5200840b782632c8a06b232fd45d0cbe1e84bbe8aae82e320f48788077058607140b4821502e23b543d088a282e314243ee883d21e220ec86290cb073e4dac0d781b1121a017c0b8885c85e3159417848a3939a320c559489f96261b4c49f465b944a190432d4859a6ee280a3eed219155d1f661cc944d24ea49c2340c399114508561d78680838b1f640e282150fba21644508ace90b30b0c10a81c50fb21f740f883991ea242f423981b1107a16ac6588ae88fbb1f740da88588fbb231c4e947d9838a085416187a110b207c454387a110b20e643ec87dc90b3231c55a465f9c222ada2f3c9110e6111ce87888712b2a06920f8c3990b525b44789883d21e221c42f081a5034e247c397873102b202ac2f3850b07a61f6c42c847308e2197a0e2c1c5058607c40da80158b5220f487886e1034e02f4a2685a3002a1d447eb40158b5220f443887310caa1a0c15f8a8f118e0e7c274947d16ae4efc35184ad0bee00520f8c1c50b5220f487888710dc21cbc35f81a502a220ec10a81f112960d741d587a1127e59b466f48458b42128478f8683108918268a2860890fb0d4c37183a72c0657fc0b7805f02e2155c502914506110d4e8ff9385133a482a14dd20b2c060c243718bd2838b071410a94c90ad60d4c8c0829b10fa22845cc487d87321f660508869066e2444146429b85863d545bc96d72de2028497d829b0f461ea4438888512661cba14dd6d709ca25b4b0195ff123e03bc3ca8139218a173c9b5830904220a6a1a9c2c3036a0eac03b8cc5116237641a98cd4838b08542b594c9058621f41cc933f219606bc0d880ef112609643ec81c521e6247a43ec7a10d062de450796d72de213a44ae85a11e3e128437886f7038e2116a4486a30c7a43a23d0c38b06b656a2137c91f2c05085610a811104dd0856088887d2856159410a80f907561a043d0426fa85a09ba340c2070bdd137660482f284df16a441e887100ee09bc57485bd286625ca137c26f00ee1d3447b42bf8b5220f446385e1101d09be2d4883d108a21c43f59709119908564ac8fc880ef01dc44f81690d0207c415f8a1701f213741ad94f50da61b5435f826f13761cbc4378879218a20242d584c92992289c3ce8aed014e54cc10a4a2794024dac639864089bb353426e95eb1419285e2b281f09377227c0b482bf03e21a044e6835b0aca15bca7a80f9139e1afc764872f13a2264e8c98878913f0afc0f886810586252c137889f19aa0eac2b588b118e63764662489f8aca03e215fc87d23020d6c13782bf17fa0e7c4dd883c90fb07c48c0826f28561e8641f87a08fbb15ac57247a18ad62aaa137c35b071621f403b41f18f421a040f88a2704dd0abe41e8871142d09be2d4883d10e243c428482c3113e2244397880f0d7e0e7c622835113f907c63d0868112960e2c1ad85a9107a211487881a7017a21c48ee81a50e620abc15a81510caa07c44c994c904de2a443ee84ad073e13249294993a6ee274a3d0c7a10d02264c513c5a9107a21c40b4835b142f4f64a7a49bb90e243c40d3872f15521afc6224993a85a16a441e887121e2142416188f5101e320c397839f15661afc69a835118891e862d4883d10e21a0403b88cd13261e842d4499387560d6c1c585a9107a21c441d942d1325061e17a802b030d264e4b982b526aa57e45748727030d25ce9bb8aaa919b50b49bb8ab490fb0ad4b004681876e46022aec9b1299226f226ac6bf29e901de03b835b23010bc61cf81751e250afe26a80f72db50a6e2b58b56843b14b410e862308d507c696b8a2705f101de8c083ab0aba168c8b18a332c2a0a6c03b815102d2062415f86811ebe33f43488c9d054e579c62681f0857f28cc38180f9057e14b42b2834a857f3d7c67e8691137632720f8c3ab1812446413182eb12e61a44ad34077a2c658541d5819b00ee05fc97d82bf29ea1b5436981cd03e257a466682a7119a0994576852d1a2628ba0f8c3ab2d6e041ca1781f104c630f4ad28972857f2c2c7af869110fa5574153429ba302168c8b1961507561574519899325f60bc40b4816503120a6c66697630d022c3c15f8c5f2dc25c72340c52d0aae579cae885c329b50a6e0c481690b46458c3bb8a1700e601d42ab95e7161e327434091090536068c2c394b6993b0a941be8d0b2bb61a8a587c4c90d2a16ac15294ed1079285e0b48c092232455c13194b714d60a9434a869122121a3465e84af2022135450b4a6b8a5a462c10e42f18b46458c2ae91810756264c0cd8a6b09f653d436a86d3039a2c3caf482a717b60bc46614b0f82fe041c587826305492c3e27d817f0a5a087466186230aee3274264846b161d327645d85aa94d7066c0b7855d14d626dc4df839f217a06ba535c5a322c615748c083ab2c2a264c0cd817f161629acaf482a706fa1a549a08c5e94d7168c8b1855d23020eacb0a8993033605fc0b780ef2d6e041c994942f04c60ae443e86950d220734346941b14d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f63ce80fd036706cc5238af4836724cc26888f70b4903f6011817312662ca2005c7dd001613a434182a711e245140a7802301fa217426881458b320c1c3658b732a3613ec2d08151251e0b9492f40fd829e13a43ee800b0d060a9c4788023102a2ca2066c2b1067a06ca005c7d9029e1f74284802309ae0e9c00588f515662a5c47c84cd08e2486c41d883d2db6333c40b90cb21e203f407d86e52c0606940a284f880170e9c46585ab2db6333c8be883b107a03f407d84bf2196070c87887db2c06069c3568539028a033400548cb899222c429587951195135e26b8be116fd1f660a787dd0fb213a43ce84e9119a23ec482cbc915e923ee5e484d110ba05ca466caff12662dda3ecc14f0fba13a401187d910ba1e7446688a282af4e040ab48cdac3622c686590c5179d1f668fc850912622ccc1d3921b165e22c43ec8b28914713445bb485d804616ac41e90f1034e069405e8139114606641668f98902b15bc2688fc0829f053c482480f8ade2cd2304cb0117922e4a0a7c8150fba182434182a7076650dc0a780a109de04e4bb680eb00960fa4a188643195e08720a7c509101e0e6434183b3286e26142d584c9029e43c43f1965e901f0e64011880f10ba23e2407c939166a1f662b7880e8d0313442b785a48c13182440a84ef014204e405e83990d021b861a288688d03008c0d3879521e220f42d588f90d022d12304c8150dc2182447d856f157a2b0c71896608c130e645e0912507322e4c90d83452cc218245c746e180461b8454c8aa30ade2332370c6e10ade2cf43ec8b34902b2054482c8b9151923ee1cc8345120920563ee84e923f2053c878879f0fc620f443d881528ad23c605083f109ca498c23246098fc21824478414f834a069c0a880bd113e04e40498099031a008415d84ff029e0dd41be95c891ef15bc57a44e5814213941f884650e4e13ec2d095eb1162105c0b08783833e1e0a458c0a107e21394af58465082e0722451cf270272027c97247dd80461f7445888f7156a23ec5bc8be1114523ee01188fa92670e8c07f84d12db523ee2748b2d11f62dc4486c0a1027202f4b1581a691f71094b6b48f78ad622c2476d19911f22bda46fc8f9165522c63ee80230b5220f487888b1165a2ad40d388a3017a13a444f8a611c42074479448b18fba16a441e90f1004622c42d4883d21e2069c05e802309d21f742d4883d21e204e47e080a109a23692458c8a3116123361cc8023120a16a419b883b1992487c54a47dd9172233437083990fba1064878872f0fc61c6ca2b48cd8ad61b82465c0a1128a069a458d623152d228ea2681a502b72de40ad8b2a913f027c09c414982da06740a4487d8a6e3b62422c6f9038d1f5eaa691368f0716642c9847713550bc62b282f08ea72a0451244db9df2420429a905e89ab11c462342f1804627243eb89f2855f4d3417c428d9a9e5db48a880ea83c3305c32941c5813e13bc32189072a16425a098c4190e5d008e161802311da001c095c56511bd010e20c828c80470b0c0e280230732010c2848a89216605bc26a8077813e511a011c1c5008606d403b8023025604c4a6481e10b5616a42648783248107860e2835102d20aba098c1c500ee010c0da802302560d440b48ab7055e5de2060c40b1bd901de0118043058606d40e2816900ee0784a6482f103c2142441d883d219643c443881a7034a1cbc39880cd018209c435f87530a520e7c96b8b590aca3ca203bc043058606d40e281690a1213ec09894c910fa01dc2d585a90992106439787310d7e1954293925f0aee2594295870d06a62dfc25086f710891066437887921961dac26d40778a1201dc41d413189f6142455288f5073e203c2b78ab12bd62acc1eb88f900ef20f409880768047071402181b506ba027c10580230832532444f82f18b5616a426492410f3a2d541788b7a913f53240da81690a120b0c41d883d219643c443881a7034a1cbc39880bd019a030435f86550ea60e7c9338b548833071402181b506ba027c105802302d213ec0cd816f299201dc2d4887d0ade106243ec3a7073e2d7476a8b54883353240d789110f461cbc62e871b0e2e16647ce864316dd01de41d883d219621c462e81af0b321062011c2c302d22a940f0839f033605bc15f81af004615bc3d1898f00ed217641d883d219643c442e90b289ab135442ec399061222b23c1c79d2ef22dea3a9c1b1035e017c09e815d0f061d4c4a4817512e91f761cc933f0612318a26ac16921e21e7c3f1887b07821cbc19b84d48cbf1f84320c7e3026343c4184412ba5f605a415a8351075e56b40c08bc7119653d40cd86f50daa04c404c812b182e009c01082a90c9e02ea26dc1af0613432c0d881c3123d0856a7c90b284170d7415a82072c8e56b4b5480210202098c66341e1954a0bc455b4077956257ac55940438b4645cc03b80f900865de20b8c23d054901de2d181bb0716071427d804300ee0d740b485ab0b5213240b8886f0e5e1cc435f86552afe0bdc294925f03c20ae48b081cd290d05c63d0807706ba07140b481710c8257ac57d4043808601dc41d883d219643c4438820b01f2517418482150aca34d2184c35d0fb9085603b835d038a05a41c587a102e21cbc35f978328322822105c0430b4606ec0e284fb107a21c4878883b00ee0d740b487a102e2) (ReplayFast.packedGroup 6 0x604a1d8c7d1979001e0da812102e6002c000812b000e010c0a786590029010e003800b0002010c090817307460284434833706820d2415f864311aa238c17086db0576135c0608dfb03f6409c38a871b21510b8632c8b41195e2c7a15fca7905c229220fdc797189e3c4a090c001036a291c09041f1a1ee06ce437887921961dac0d8894f034d0486050800b028a223c090865905e22bda0a2c3990dc1048645c8af8808706d400085a30ea205142b1800b0086048400380c1029d010e0b980a110d2010c38941458b461d442b180010016028416186e1018204840a28aff05c22dfa0a2cbc9122e055a090c5630aca486ca0e80ff15fd03067358a788003030400581b300020ecc12e8121036a357c44980ef1826051459481f107324364021c8c70085051644781fb16e243dc0a2887105c907ee1cc91b4836700040da80c10ade06cc0b983a3057e14bc0fd870916520f043ae90ef0c8222b20d9c1b5117206ca2b7c56f057e257465788c7166d0afe0b983a3057e15940038b388adf223c45c8b71060e0cce6578b72818306d400086810ade16a441e88711076202c865800b04ba357c44980ef2da206c41cf90f71636208c46085d3165e0304595416391aa0cca000c1b50001054e8858ce4800316b40058153024200045bb83991172231c59e81f108320e3c397871b2309000600081630b5630ec9b586eb12c23d441a945ab91422d4a0b1c3a702c5000600583a7004a0ebc2ad87c72b2e174c41d82130422058c2d485ab00024cdc266880e82a706d42d6815316ee0e6445c82bf11162cf20b1d21b114225840ab41538b461d442d6800b02a619ac06f84e902c622a423a917682a7445c482860902a6242c0b941539876486c1a2966124f231943ae90d90fc2030c067815300be48f40e18a628b5b06d4340800b0b5a23a441e81210ade22dc0f8953b166522de2b785ad11d2239a454c4e90cd622a2340c681126605ca454ca852f65222e2b2800690c70d442ec45d38cd62f742e980df25f91e0e3c189aa907f044455448158b32470a404c59923b11f661d793fe8cb71654431416389d2058a2e9ca791c4115ce0da88b68ac70e643ec40db81b62c1a208c5c908210b060b98ae2824309a409040078586001a0a6c14d0581157606c921c8047108c6fe400b8046048440a800b0ba62724178c99321ed002e09088150016008c4e889251535002e40a856301f2157400588cb02420bc46578dcf107e2a9a2b1c55d119616642b983f10ac62ff2308c3f1034a069c0a880bd11da4e2c2fd87d68ae7002c0908023060e2a62178c00b119604842ae82f107e22ff42cc8563907a43c443888088abb002c40a88cb024248dc4e742f198e22b0a005c8151196166400580f909f615bc45d85a88017222c41e887121e220ec8658563102a232c005812128ba0bc40d381a50e621cbc05e81510caa1afcafd83fb0e9a43dc01188cd11e22a52268c57313050bc62b1892309a2008c4cb8aa2824350ac00588cb102a23d4090802305e203e427d865b075a1d346398c3f0b425acc56c88dd22d218f43088f650ab9196e32d94c913e622a40ab42f1860e0bc247ac8cb246e0482476d38b2b9a13f436c480993ee3172090c8cb0016008c40a8121285627c4a6490f70d960c1c50a886f10f2546c07c880902a213ec2d5925f1d261b6445885d1143a1d3436f4121902a232c005802311da1d34a6481210ade1e5c2d48151107a43c443881a721ee1cbc39880bd13e60afc35f865512660e7cafd817313da0fec478d47d15dd23b6090868113f615bc473c3a7057d237e4c58f269197232c463881513a6008c4928a9c919b008c4e4976702e5232ea1580230016205446389f521ee0c1c43780f92196232c6868c731d21232e437887921964314404897e9147107c2ab485d83a20d1c7a045139fe6405c2898e98902b06d400547dd80e608723cbc7970b511ab6b3692d48a5717ec36c44d7918e2cfa15dc8c7168d03f61b5965a802b231c596400b802a0aec00580ef004603f429587a3107a23b4172c7a3107a06c446f88f9073e2d5418388c116f503f615d8015001603bc01184d72bfe1e8c865883b11f20b9455940158b4606ec15d84e9002a03f43ee802300160aec00a84e901de040408181c9102a1ab447485a92482168427d84a1108f3a4c8f7925e902b16643ce8b2909a216b4b6d883d073e21c458d873102f236523eec02300160aec00a80ef0fba1f640d8941d0f4643c40d381a5017a05442b788e7120a06cc59e47dd80160aec00a859909d203bc080810303921f74aff87a321e2069c05e92a107fa008427f8c5c8fbb16643ce88a30fba16ac0bc883d2a8647623eec8a318da2d7200ac2bb001603bc01180150fba4f4455a884715f1005601182bb001603bc40a8d1f19d200549e8872f10de0c1c8658b81036223041cf8b56802b0aec0118a97165a15ac00a481580460e9caff941d0f46432c8788871034e2054b118ab52cc6577c398481588e62cb23eecb2d02e642f4a8947d9874e0e8c57f46adabd61ab215dc00b01de43420bcc17905751ab605091c88b4b027ca25400b8b46002c0dd44f981a2272a0a7c8e31655002e005814f004613e441e852b90e20b9487b8a9689f3237c2d584c9121a14aa172d0f110e2513487b8b2a8017053c3ee84e90016)) (q (ReplayFast.packedGroup 6 0xe9c4ac872d02ad291e0278406947f0e6450383bc94730d0c4c541f9919a07e44c54913921623e448988f69463241447c938111e911fe518847e946b0d2447d4a338126027c10d45c58836213cbe7447f945e06d44a7847f27aa25da23fd51b07c6171423f81b5034a1e7c43d9195122e1afc3ca90cb1452097464c852909ea431486581b502ce05842918c9b0aee224c465920b2c0633dc29c896494630f8c0da84e9145e546c2e286bf0caa3b4c9ea978912ed28be7f381a4945346644664a2781be19ac27484ac9447117c022840483ab09c40ea4a15887e28523f6cc6108351c9622087ed223a15c2000c0010e49286e00091ac9023000440843db80020f6a50bc001173528560008c30858b00041624a1180025a5a503c0012cf9281600094fa93f300045b549578002255a45ec001117927de0008a0693d300044f449d780022a4a493c001124d270e0008a228ae300042b844df8002137a4ddc001174926ae0008af0933b0004592499780022d924c9c00116bd262e0008b5a930b00045b6498380022e5a4bfc001145125ee0008b6892ef00045c1497580022c424b9c001174d25c60008ad092d300045cf496580022e1a4b0c00117512566000897a929f00045be494b80022dd24a2c001154124f60008b42927300044fc493380022d22498c001166124960008b50924700044eb492180022ab248ec001158d245e0008ab8921b000456648e580022392485c00114fd24160008a4c91ff000451f48fb800228e247cc00114b123de0008a6491eb000454148f1800229f2476c00114ed23a600089c291cf000453748e380022c3246ec001162923360008afc919700045c548c780022e8a461c001146122fe0008b189177000456a48b780022e72456c001172122a60008a1a9143000459d488f80022c12445c001158119fe1d3879111021e8c90581af0dc619fa443c3490dd521ae118822b1e39214e7c88f4f0446407a411c069297d1e2e2db846c848f0ebc429957504ba59dc43481cd1422091c13f868b040e0d5c127424786ae091a35ec6db0d79091e3c5967710a6208c43481cd057a0a1c43581012aae03bc10383af048e1a443498643049259ec9a386e32f4a59d4655486b90a60a1cb3b8869039a0af43c5820710d6091c8f4855b21f121ae429967710d2073415e878b040e0d5c8f48255013e43e2434c6692d29049605781252cc9214e3c58a19024e1e2a41ec74b233920ee2a9928b0aa91a1e37b86868e57073460b82a88e531ca4395802690735b346414833818e032451a480f83b20e3c87688c325991f761b592ea8fa30e3c1ae88871886308c31d82b905cd1f1e675953721d91e5e379800115fa00045238b308ec31bcc26b472d800258c45c546f380021bcc0db88b916991bce0db872d117200041cc8913164a266416083870de51cb60db88b900020e645a890c127351c4e8cc84710816132c07f914c8e13159c62c46f38b561bae877865f87320f0432f875c8dc30e6cb1246ad9f421c547f446858d0a31e4813901f0e2a42a2342c6bf1066409c84b871b20411a062d083b309420a9413285da8cb335b46bb865921ca10fc820465988965d0a320c0010db647ea30ccd531f3204646e24609822e38d22ecc00115725a9459845ad9f363e747ca844100023e6c7ce8f951d1a1fb428787d08b5700043928b31068e2992136c26d203916a60008b75068a2cea2d1c6c90d96292a2b7d45f004d15ae2b58f9d0e363f322b5c7190e2e3e6a2b2c0012371135e00091bd15f913361d78211249a56b2066c0f701990eee1ca83ba87b303dc9f743bb8e5a0eea1ebd677040e0d5c7ba81cc870f1a0c1d9820706ae22fcb7c82a50df2098c4b88c1686a7081cb25430780020c445ad42f18ac246c4635405580020152046c42501190b96374923e8257000409541e980021a120b9c56118d504ae0f48aac80170f641c38862800305cc2b2800100164604095838d12d216a20b9c00b000220e2095c001001620e4095830702e504ae005812b10710b8687881a50bc21d8216ac0ef12390afe12e838d223e55d47d742bb81922aca0f8cddf2ab22d720d9c0bd10d5054e7308e5d0a6639520a7c4a723ad030616181cf2c3251540604145a80a160c2bb8c7f0de61a0c20881c726321a8425885f7010504861c68b1681830b540d2404386da5dba00ac6e90dda2d72003cc3715fe0e745ae4001836a048406080430016001c0a7800109de230400a8ce92de2214a060c0c102430004050800b000e010c34184ef02421f9a060c0010142002c003839910d20d2419b88ff0c31010e021800b000e0974000814501820e3c681938703f606cc0a98b7e83670e9c90d936b16aa2d6449083d68183010c0a285a3001600042778751014203040d98b2b12622c6c59986eb099a24f41a941b383660e9c0f841b396ba43dc1cf81b2828b002c00080a107320514434834106920aec68188a114b50aee4508b268087002c003825d000202841d7855b029e0aec02184ef0029010e68f8c55165a15ac3564015875e09740508179002a010a15dc399028a21a41a488a1149d07ee8858880829f0e3c12e83510bb200ac4bb8cb282430974449868307661f743219489119e11ac3318c8d2281010e09c82a3042206f200ac103020202840e4817919360fe4a18852908da) (q (ReplayFast.packedGroup 6 0x4b476288f6824713a426481db0366048a0edc1b5041605f2091c1b5075e13a409182a3054a04b434986831d8a23dc47d88ed121623d41cc8980824706d427784e90992048c1a8817d8de6253c48b893115561352091c26306fa06d4ad68bef25262b7c01086e3024616ac0be86f31ebe17648e6412386fa56b4132826306de0ebc60496052bc22a84b6786d3039a048a0d9c69507a105f647b88e712161c2448241238c5a187c889866f0d41044e65b872a81eb038445c88cc81c3038407a89ab0562275c0da89e92ad6506207ac1b513d203841d686cb0e9a30fc07b88dd05620d5458b89d706da031ca0c88a72a521e544ba86550cba432c405882111c606b4030816f111e0cbc2b3840b09a2549a070c1db117d004e0da80130562055a009c0130e9a03d4137892501c206d409090f710f21dac64181a70366231a07ac0e104ba06d41d48121071a565c10980f504f2044c173888d23c219c44d640f5842609741d4838d0f0e0afc06c812281c306d41aa80e104de2f240ee40e181ea55e41378925068e0ac403488f5179258cc47f406984de01a4070817d03bb0b040edc927155d05f65e480e184de06d4090892501c2231cb158c8281c306d40ab8069117e09bc4928013036a0f1c085855d23321e8c878962312e605e42cc817d0042072404d81db01c25a2a0bec35f02fa025410682ab06620cac637807d0056077435c837f0c3e314c37f8c510c9e48e2034c38d04ba0c44663806902260f5a188c1b502ad0ac63a6801284df06d4060c0550241004e12c8111071a2c5c02a801304de0cf41d68d4b0ae63f8cb28833701ee042c1608a8f2b4623fc1588311180a307407c80c10bea444219ec111071a2c5c0ab426f871a2c5c4d5857302ad004e088838d162e055c1d6838d162e0a3c08896512b46352c0ca810b01ee3f8c02a826f133a23e41d1956f0d96307460289971c822904009866b0fae1b6a137c111051e042c07b838d1a960cdc1d6965100aa0e749a58905155a4fdc4a18e6701f223c47c186de84b306d40904157824201545088157133a58a4a4d415782ae0484adf8055124a2844b1481b082af03dc090c8bd02ae27dc09082c304b2230c1ed826e84b306ec1d681bb02420e2c1a6946682430d340dd812102ae27dc49c833d05620e7c9c088c3075a1684b28874511d21b8c37b86f12c56069c05e838d18e60b9c4f4828904b21f4a19ec92313ee24e44a1897f09f64e0446183ad0b421d1449c86cb128625fc19e93ad2992054442389c286273a4c8f74157824214bc1a688bd233a230c3d08157127104860dd834d034204844618313235624e2189c8c310fe4c744fb4121834206ec09089390f4227dca2e86ed02ea1e943ea835911d20d0c18947a183760d3443f4121834206ec1a682c3062227dc36590f710de0d5486581211246466442e838713d10c4e18987a113d10d360dd834d127222f43a688c3155f46ac0ab434d955e27dc3a6834d11852abe17f88bd0e9a230c1ed938104df09bc9b5485d84d224e447483472d862172368d623221a1b42556d56f11d901d603a92c29557286c4a746bd83021bd415e92170d792a3e4d58a8f058104ae095899c94fb044453e4a9b89c602945e848d784ba04bc09a88d70fba0a8a542c0b9071129f60648a9b123903d646180f5117d2196364856110c9123e23884cf091d1fde86f9288866b29f43fb8335150a35fa554c5c318012a9e76293512b012a9635d920e954723eca6488ec95430ad41d78381259a0bdcaf096cf179a1b4c60c4a9d875e470254dc0c701a2270a3a9c269018e1d4a54cc62128292a5e739972e930f2a544c342bb818e0aea54acc89009e43520f2d60b03ca4db2549c63b1a5d0e9654988cd074a232a549c39b072e22fa548c751058a4f7a392c50f0e492a3e4a18974951b24c44c5894312ed19063a88640951359946824a87808a4882116d17f080201140cd4227844e34a471782251c49089e1168d23044e3482116c23304592a163fb84311b1d2a0e53a8cc094ff3c9cbad96351a8d1fde53e8335088e10bc6c043358896112488d407980f20cd43fb938294fb361cb7e844d086e415a51dca3b1792299a53cc5330a6a3c3253bcf73044e214a523d32f05f617f45234a6f9fea40342438dda94cb0e641d188cc94b70d4464748e18706238252cc94b1332223a527c34927f50f7e1ef978f1ab50f7e1ef8443086e3e9a522d699148a3ed42268fb6948b10dc21c8fcc946315245fb8592901f5bec6d9458789e227320c3c2b5030e4f021adca4527a22982034c1b900d20d7c1aa835b0b0e0664527880f13aa28c2527c06906aa4b6c527480f9762203c0068bcc949f06d41c1819f07560a94420c073020d01a60da911907060dc42c383ab00e601a4081961513aa1d3c152869122023d7c42088f52b2e5d8a420c841175a06e460388e8901f2ec4b1e947117590e061c0802b05e51e1e1c6955e81ab203c0ec87d10f0e035415591b2800306ec1d783370002230434186f317c60ad4ad68c09267e432c0d881af01de05bc449931706de0e0caf08c0a80030d241d783370002082c15a88f526aa4cfa000c3370002293c1038cd1267d0ace06f913e810302041594a4f868a2492526c94f2992245a525c5f70bfa1aa2137c881110a4e1487888710f524ddc137472d9196) (ReplayFast.packedGroup 6 0x4514227865918be044403d801f23ea01548ef86090baa455c2c945d5805601448a2844f0c0a18bc4398659003e47d402a91df0c12317c2c485d51a1249922eac05125ce18bc4399145089e196462f807b004202d400f91f5011608e408885d505d60a7408545d598be066c2a39264803f00ac02892e7228a0fc43178873089e022c11c865918be076436e801f016a02dc0b685d50cd61f7a2eac44f18be0444317807b0cce17542a6819a8bab31dc2c985d50b2e0e340dd46dd8c5e21cc2278c5f022201ec0834667889e499462f46598222014403d8659015e1d640104659811608e4028862f10e6451422785c5164217b438e8e3f1aba045c7e146098c5e01ec36e45c59f3218246a945758ea62b221c5d6070716349c6d044d589f6493c2c944c792ce508225fc62f0c46007200cc01f0032043a236c65908da057a248d2870b89123e49f8c1e88d71224aa0432f979222ea0e2c399076e1d4445c81c5146a1baa0e2c8b9128a0e641ae8467124225741c382b5076225c44eb946923321e8c3d290f110e2448c0d381a50e5e4ddc05e81510e321c6c387890d038a057c3b6871302de247419784e91ec5119e45c839906821baa205d26324ca0a8a1f2c40b02bd0f5e88a892487a31b243658b4a87970b940d043c98d2e468a1e3c667038e1ca4b4d43b98c86540a1d6c96b038d0e764e289bf234e26e21c5c117022a34421b6c15f119245847b0433588d60cd40af43339496101215fca6f1ba612146ea401d88ce00740af41918322057a136c3e502bd09ae05b8b2283530f1c1e583888257015400981a9066e2514063812a83530d1c02a81a9002623ea0d4c905066e1d3447a83a704d604ae13481a9068604ac1d481d104d906a648282cd035243da136c74d124a0e9ca0c953d04da1e52137c59921e221c462e81a70e62162469e415f857e057c1ce82bf02be0db45b983ad16ee0e2c137833316e24f444ae8b288667057c15f838b04de0eb45bb836d06650e2e15f815f1bbe1e8c438838b26ee2dc21c5c2bf02be0db45b9879112950db615f815f12960eb45bb859f06da0ee43a5915507920afc0af8c830f2a202c1d68b77129623cc2638af486db09bc1e4847d057e057c4a5836d07150f260af82bf16de252c1d6889d16ed0eb60af82bf091e2ca41e886bf12960f241d683d7234616040b4925e875b0afc0af894b0b6e0f5c0af82bf12960f241d68491017a069c1ed87948923057c15f848f16520f4435f83c90922252c2ca84af02d25d3a248c2bf02be0eb450586550922294c558866b16dd123e36583d087af0f4435f815f057e252c1e48595075a282c5b78c87190611c43cd879f0aea201c27a93c9091d0f4615f815f075a282c397964d10dd0f2615f815f16e20eb4505894b07922dcc2ce86c9004a4ddc9e8950f10de2ca455890cb218a49fca5a936b0b1a135457a43c9857e057c9e68b708773057c15f839d873a252a1d6c15f057e06dc4a542bf837206d445482bf018e0eb4a5287a2875b06e41d688e7036a22a41dc88b71bbe46641378387111d0ee60dc81b507ad0eb60dc81b5102222a415f81d1018e069c3ca879b21961f0cb1d42bf8026222a0afc15f075a227415f43ad87920f4215fc2bf075a12fc4cc89e0857f0ee413784bf057e320c3cd90f10f3e201c3f1887b2ae643dcaa48adb147a0d3ca488a8a87730e541a083b90fc643c464182bf897e0afa2d4c3bf0fc2070c45c87e321e2432c57090d0865b1d2c2cf832c8abb1974a2680d126c1156e0ca8528897f43841e4815f097e06dc50e44bf91e6057a1e4c39b27f2288437183c9075a0e6c0af89cf052a278499f890f0616432c86280f904de57fcb01873b0b3a03bc25f816f0ce2440c40b91452d890f26510855a869f0d3c1e4455b8dc2156c61d826e8ab70eb44f8838f07360ad41a8952a89ab438c13743ad836e057e1cc815f2c4a20420afc3ad04de0d041ca815f1116535c87787e3130643c44389195115a13a49db93b3034e069435f8655017a05449d843ad876e0e6426a888f000243bc1d644d5876e13520afc0250ab6223c1cc962511420e3c431815f140a46122adc3970aba156c1378573868251a22aec397076e16a4a34455b86a20e3c15a91dd2c9d13561478a5889a3135485584d1215d135626a870b0e2e429226ad0ad0e1a4262268c71121450f6e1d390cb218a580c39c977d02de1b8c5db80f887af574c45443d187a22ddc45b81b721c228721e8c1b9116d0eb6b12865e873b06e41c5c1b714150db641c8b6e86b315e47b843538b3a1f921a6d25528f10cf606480c715890c4690394a0857f539c58042aba6565dc2137c26f05550ac62388c5a85570aac5a981b913250aae87089fe84df06dc4c942139a1a56ac0d941dd880e474408941db88065ed420041b393fa283c64589ee82fb436c300802f230611d4201416b89ee21bc43a93bd281104b61d78352824706d427484c9036605f41d781db0d2a2f8c0d981230422081c1098c09056a0d440978695025a1a742778c4109d20aa41b7826517b650bc0b5916103222a8c50b908e825b04b48a995f883b706d40d981db06a206d42748a4d073200047d241db89d213240be41b389de06d401288630de6259449891ab11961a0c5d9412389de06d401283af02460974889855b10c60a8c34a86930de6)))) (q (q (ReplayFast.packedGroup 6 0x110c0af4445888a057a220c44102bd0216042815e893b13640af444d89a6057a225c4cb02bd11262b6815e887f10fc0af443d887a057a1f3c3e702bd111e224815e8877159c0af44398abe057a21bc43902bd10d621b815e886710d40af44318866057a217c43102bd10b6217815e885710b40af44298856057a213c42902bd1036213815e881710340af43df889a057a1c4c44b02bd0e16223815e83e318d40af4145aba607c205ac74d028901a605a806887032a042ba434ba2b6102a0f2c38f03c90c961c288e08643161c48b40d586ae0352187c6830d010bb6999880e85d700c450a40a381465422165d3fd1505061e1a88186856f0edc379400795e6001a150c37307010a7e2fb8a22853b1684343429785861842146c729184909fe394849c84fb1d2c53d4239a50e5dfc23641f58bee48520eec5950b3a2edc27d90d50c5614948ae800d02f9073e0af83df1ce629120dec43b02bd053e07a82c0829b11cc4bb410fa42e13ec86740bb89f6380490b817b0f0502de1a585350a663b7a05aca791dfa14ec84b408b9dae0d2c29b8fbc80d33bc4831853720e5008e0d392291451007e028860500f618bc8a28873089e01a40119131003e04e405a8407011605e40de408b804644c48fa860500a202d4203862f003e022c03d917500ed02d6015805125ce451422780690c5e21cc00f813900f617b406f85cf094e47d435180b50a0644d205ac4a525d25bba00fc62f0c0a01442f692e700564514227801f016a1a8c03d80690242477c3048023226202ec20380b70c96009c89a847b17fe1bd405c86d3283e0c840fa40b7816e164a05dd1df226a02ec01384751a120084133814f008102ee5ff86f50d66507c23b8cee816b18bc30280bb003e0484304805123be451422785b9004602d205dc0bb003e0484304860500a2477c01592e700d2022c11c862f10e601ec2f68475287e44d428192390a8e30540cd898d0d0902ee00f81210c12181402891df25ce451422785b9004618bc03d8407016a50fc05bc4fb226902d63a58688804701a400f802b00a2451422786050c5e21cc05a80b70046192405d812123be182434685b88177181409c82810cdd008e302805100564514227801f00d202d405b8407011608e43178873004604e463d828103a602ec227862f10e604e42038207051a511a05dc44f02724b9c17180eb17c60dac05d91f323060bda05dc54d288d008e0158051228a113c00f8069016a02dc011828101d1008e00f860500a200ac8a2844f00d202d405b84070116081c317807b021e098c05d864b226a009c0a6802323a10536131943707664dc40288605080e09fc45c89fd2702284a087c01f02421824302805123be00ac9739145089e01a405a80b7080e01ec01084ff0213504c2c940b78c5e21cc03d84a7092e128c09c8b030242042401040b5816e00ac30280510bda4b9c8a2808b0472007c05a829f0532113c317887300f60534175819b039e043c2a39134839f04840da86a90d061d420a6c29f0532022c1038069003e00ac02892e700f618140fa827d071205340878121037a59c4165410fa5ce477c30481b7094a4aa42c940b78056181402885ed25ce45140458239003e01a410380b5053e0a64338844f0c5e21cc03d81f7039e04e409091df0c1206e447982cb226a14042c9810f02de062405b8423080e0774ba786bf195a09fc5098c491411043e280819b0aaa0bac371810f13f627b461d89ee84ff048433f89fa821f043c187914f1425043e44d8aaf141102de028914507e218142f68069016a0a7c14c807b23ae008416584232ce2141417686da816b113c351406980a2451422785ed016a0a84351862f24ca01a499784a3011602d414b829d003e00ac02892e704721814317887307ba043c2c080b7056e07d413f8fa2856f0adc17593f2821f128c24b802b0b26140433291f505d6066a084d1350c12342205ac02b00a24b9c8a285d500d24cbc08486050bda146c0878a5d016a19ac045802b00a24b9c8a2932f092e48e4898844f047217b48fa8325262e0ec431783c71f8a18243a845d58c5e4992084c02b0c0a01442f692e7228a01a4997851b021e113c3179265226218bc03d810903531f7c9df84af0aaa11d4750410fa262113c317807b0b2e128c9328cbd0df61bd41918027021e194435481a90ea1043e020810e8a3744c4317807b22e90f762a3854d18ed01a6034851b07ba00ac028801f0baa058405bd2e700f6008464d80b7024218242c945d580f600ac02892e707ba01a4290808b047217b4087862f00f644d405b851fa4721a12034c08b047218bc439819b00560144973862f07ba01ec03486dd0ccd01a6045823900a24514317807b00d244c464d817b22690f760289145003e022c11c862f00f6165428f812107ba326c89a817b120d0f7604582390c5e451428f801f0b2a04848988069920e0604932401f805601448a2844f011608e4302862f10e6044432c8c5f003e101c03485d4864309fc1904069a5ce18bc03d86dd0dc2066c28f81c9016e44d48f983dd0c1201a40dd46e18312199c2ca86df802606ea333c5272662199a36ec4fb24c9175600f860500a2101c01592e70c5e21cc8a2844f0cb2317c088807b23ea015430485d50ccf455c8c145d5990a499200fc02b0c0a0144973862f10e6) (q (ReplayFast.packedGroup 6 0x3ca41758d330dd600bc1758d331e52016402d805d1d823c44792808d1e421e24795871108b502361758d3300b63c4402e8f250c5e01647608f290e361c547988edd1e6500be1758d33047e3cac017860b1e4500be1f182e9011a3cd411f8f2b02760bac699802f06463c9407c84550452507c65e869709510ba61748f35047e3cac1758d33005e3c9422884551e463c9c17784170646048408c81171b6e473c7114323847e3cac1758d33005e3c942288f2300623ca40468f330e1a3cc438a8f210276044404487751052128c39d850923ee39f2177c13b12d2121434b8f2c85d33ca40468f33047e3cac09d82eb1a660ba428484a3104a20ac8d48779246a3c942288f23006208a40448bb7022203e2174c23f1e563ca40468f330e1a3cc42fa87151e420ca479284511e4608a40ca8ec11e523ccc3868f311e6a04ec61c8e7d0e7616d42d881b7104e03e43c2941f24b61acc2ac42299e52023479987150e2502361758d3308be08a411f8f2b02760bac6998f2908a23c8c01887f1011a3cc43ba88290946142463a4229847e3cac30f82eb1a663ca461c822105d23c8438d82291e623c442fa86b1004e1cac228852d261a113c1938323182e30b436b834b18fa0bbc2b642e985d634cc22f823f1e5604ec1758d331e52114479182e91e62489428687f51052128a174c23f1e5611442278c750bea187c6348595254a50ec1748c7c889f08fc79585f505d634cc2288f23006204ec794912d0a12128c4158779011204440608c7c847f0bac79486330e3a1c447908f330e5608fc794871d1e421cac09d8739089e3c8c39287588e733ca438b8f310e223ccc38e8f210d6218cc09d82eb1a6611b48e586011cfa00b404687751052128c28486d68e570bac22f8d328dd70f7c79584470dd508fe110823e8c17114422fc02f1e49116e2118f3286530bac0178d3285d70bac194845f1e56182c794432985d63ca419484590e550ca679282eb0e72118c19486131e5e1a4479a432985d61ce47928f2308b63c9c794818d1d8247143ff882906521cee28784a288b7116c1758f290e763c9422c87528e774b3c79447399e520bac230872b8c163caa175cf2905d63c942198f2b085a1bae3758f268de716748b542eba5123ca4310862b1e561c44799413b85d604ea305c71d08b7066479042eb9e5210ec1758459259e3c92175cf2905d63ccc95987150e263b02175cf29087604ec699802f1e4a11441758f2282773ca421d8f2b0e2204ec799423fa252207a09dcf29047e3b0429a8f250c563cac29787171e6a1c7479892bd1e42457c93b8f2f05fe0d44788860b033204ec031881f1e5a080c2ef810d10a21092194c1931cf908fe0c6823f1a650bae794815f08aa3c9c30f852f24ca388c08b82eb1e5a1a2c379423f805e3c9411f9260805f3ca40178434847f00bc2118f24805f3ca439c802f04421cec29a8ec122863c441148712805f3ca40178ec10a6a1cea017c45b031201747948e7d005a023411f802f1e621c6c389423f9cfa00b47938739081201fc7948ec103361fec78884b9047e48b4711402f8e7201fc715872b1e4600bc3b8810d065257b4297873a8e27063c790432985fe0ca4389445b8e563c8c22d87448edb0d642d747459e523cac3a2871d1e411d16794873b0a6a063c760473b8e721cac791805d00fe3ca43a28f210e76116c3a9c71d1e551cee79a84091e520cd42fb873b0ffe20a4251871b0a1244b479847459e6a01743958f230e721d147988f290ea614443acc1951cf91d4e79484a30e2e209479591a90e77104c309873a8e8b3ca4300912d0a12128c41291a9082618343098f2b0e771a44797473980ba10247948f330a6648d43ff88030e2a1c3441487791e423cc425185090e721ec407c47398222022436d802d05d239f2395c40900fe0f8c23486eb08c91c4e9118f108e1f215c212470b87ca03e2384d14504991bce25d8f2e8dd71a7479a46e1ae121f8c438839926ee16a21edc3db0fc11b360e886cc8a7f10e427b817507ca14fca5946dd8ea226ba06dc7a321960b7c3f0883080370ad41c7957504ba036c97e83af00360a0a11fc23f04820cd2346c1b902411a1e08a81191a410216042844d0bad1a06a2688ba8ccf06f46b4448187ca396a178c33705bd02b61cc937705e224dc27b856110de21e40ac882d2196070c3b581af0362069c05683d309024c2a332d059084e40ea178c2f126ed1926502864911ed196645d94c9118d19464ba897b11e226ec0ba90cd112919265028a388c6b192431a8a0e8c9304842ce81a10b3e4f3450946378fba44e231ac1210b3a06842cf8a132efa441c09085810e5e43dc35f89ef02d2463a308c9b5023a2922304c6bf21aa168a2f6c19f033a1b3a2eac04503b5161e9e68a0e8aeb15e465e935f0b5d047606480f7099e0474a3f877c8ae326e49fd89c48adb1654a1d45679bde37dc29a8db08abf37d429b8dae8a9b011409984008a7714ec2a6903d084e41fa2a6c42d081a411229dd069206606f482e41338b2a04ca28dd04b037a4252282c8df1f9e10b42b441dd8b3a07749c844df9f5a3edc2138fcc89b33eac2198fa689a727744f5937913c9132e224843b1375129e7ae8f59084e3d5a212c4250c6d128e21285708887109426f43ed884a0fb21f5c42507d5104e212841282bf) (ReplayFast.packedGroup 6 0x29947ef86492b26194229fc98b12ee259429f88cc901f004c06a48098d2604dc0c847f5876e03523b5d0ef12e9055640788090fea4bec06081550d924e7406a898b073e28a40d88d5f0d060ecc5f180ef15be4ddc526887909d21daca42805a82ab035429783990d924ddc4a6951b10de255c0aa8159219606c40d7805f01f62a7a407c7f510120354161897712f6202e1a0865e90132b743fac7f50b42275436d82c5036a1fee090810b01ee39023fac0d50fe31fc445c8a8c8fe3281c498892f12651f964bb898b12ca1bb443247d794ee3cf23ead30d169d1f4e8b09770816f37147cc81151c69022e05b808a83a322ec47a81d112491d162cb92808ccb1d1433281bd085a40c23a2d07b20861034832446b8fa61d14235843320611f4e8219091085241923e7c7cf1fe11e1e3c3903c8f9f359c0af90088e771cec81f47b19f623efc2138fd688b736740af90528857116c21547a586063c1a22dc45b086a057c81a442b9b262694215906a8f433e547cb84271f3512c68e7915709611e263c490371ae610d481547898f12057c21590548f1335f42138d848c6718cc7da47879b12057c83f478386ba0ada3bed3b3091649e23bac6e115651d9e90a91f30ea716fc298801722b90e2666e838919d91c862db846c8e3f10ec69b46cd96662e2455d86cd17091be637c840d086235ea37ccd83087e40d2362c19f0041176613685d389ee20b22cdc59d0a5a330c2d74539950a164a235c7452091089653f84891b76370c1128d1c857f29bc23582be8a6317041fd847a8a2b14542ca81ba8a2b39cc25fc3b1208e420c21f8d9287630ec481f84471af50ec60de815f1b1908b61d88595030216cc2cb8351045a12fc09dc13b1f563f0421f8d5a897f0ec40c0857487fb16b47eb871d1fb90ec6060895d03020d440da82b50ea212fc8a287c10bde0dac1fe819b02a205a423f859b076235ec2748447207d12fe0c08c2a82c715dc2bc816287fb5dc4155859922c10ec63a8904686d323d45e488fe863f33cc5b042d7885635ba0b5c97704da253a0b1c31f0aa103560b582d706ce058c06a8399077e1f8c87887e1219646640d780f511fe449c184416387320efc3f090cb2332238cb6489d681ab456409080d506ae4564090809f02d60adc5b085a10d7a19ec0b1436782d60da41b3816b22b2048446082b706a21a0c7cf84bb21a10d9e8ac8121118205ac15b835102460da47cc42d7837605ac16b88c1056e0d4434184e906ce0da61cc800086cf0f047cc8f9f0fc2432c25d948285af05ac1cc83b11332053c99f8351219613a40d881af01de05bc98b970f0df228cc02d80bd034e49e43cf834910f623fc9bb820d0d8a25d2040d19704b602043f14297815a25c213ac63f272505ae0dd8131826224c487b886f219628a449890f710f21dac43a8767103a1f3c43790cb0d9623041c389650b5623dc457897702d6245c2ec82d706ce0d8c13a894f052e06bc0f8871e82d71a0c86585d32796253c0778471102e06b429885390e4104c60988d5f122e0d4415a95ad12ba25941d881230d062f8c09f88790ed629340d380bd02d625dc0bc8f6300422b7c404916f23a20ff425f81c682d721d440e86830d9213dc2b0816b0a2a15dc1f184a112c62114256413f8e624ddc8ca865512ee253c0bc880882631d4c0984081a1e221c41b481a5034e1cbc9bb8033027e057436080808ea723341d1835101fe1d4c48b84e9119a096c1d183b10362008c3d180bd10e24ddca208f6312ed1d4e1a88baa826323341d1895d12ca0b0c4a78471126e25dc0b48753071e320435f81308ea71d4c4a7475987ca13123a9ca1b00450eee36583ba8e8b1104213906c8e5754fc89f44379f623efc2158d6286470cd42db83230e5610d421b90988e77363421590608e731cbc3989419105d14fe07f853e8e57360c83a83df20d51bae1cc970929aa1f8c32a90f1034e02f413884ad17b200ba319cd5b08563eaa26fc435084e355226cc4df09b210a42208fb489e70dac92544ef823e13ca275ca7d022203a448144e3889a3722267c1bb0197048408f801300aa03a453e8dc9099e004c0908a7d01d2032c6e883472cad133e267893c823f18cc275801309de048427180c114fa03a4264811f1b9a03dc4d386eb05d1047e27184eb09de048453e80e9018218cc26480f71b3e047c4d3946d0efa43c4395874d0d06365c63f472b8d02231a389c6e1129d1c464a28cd913ad191e32388488dd71d346e8456f85ce15ba319c4ef09d606ea065c8fb019623b2305c74d132914de8c1968e8a6716546a190d4895312a472e44db89b62fb429b85331dd915b61668eaa8ab3027404b8dc68a1b450c53544a99caa14d470e445f9bde10cc6fc445b9af6109c6c144559b3611046bd444f97e20dac89c433b94a25a2452f432986520cec72f842d1cb10cee1c284331ca90ca672e8e57085e398a191cd931b3610cc6c14307860e379c2148df0860f10cc2208de285df37946fc84411bed0bae86a972b231d0ba6365892485830cec33d8a7484d70c1c4984187871e061a11fc26304ba038a114c59509f64e44135859281c303841604185ab5e029c543803f2a9a061209dc13b088e06f46aa413b9ab2057c7d4408d811a356421a8fb2811b10b42238d5680bb358c2238fca80b7317c09c8120805f))) (q (ReplayFast.packedGroup 6 0x293453687828203224c1b78683054e352c3a682410d41020e0da80cb0a121a0c1d980d5149a011c35096b30e86188c8bc40478c920714a6489970776197a00cc11f09d204d4041828722c204dc00c9145008e064408f86230bf21912041c137025e132c08f8019228a011c27884e90d1e1a6c33486630202032c9e580830596568c2c0857706d60ddc18d895305ad021e8118ffd0852401a00cc137010e235c27880130032233408080cb01aa14244d5833f029e0b0c32f401989e2004c12f80ff023e040406a898b003225941f281750dda52cc21d8129a312150a00cc4f10026040406a80470196235c043825f04c219241c781f901fe13a408f85a106325b94602812900320a0a18cc12f1c51098606a898b06c2354212fc4f10026097c06a810084bf13c40238397140a51a200cc019218e097c5c6875f15ad021e02384f111ae23fc27884e911da11c4472811f09920444097919901fe1e8c3d390f10fb61da40d281a7098a00cc0a080c30816021c69242178d061f9a081c36d228a3b12080c4f10026011c27484c9026a04bc09b8261063204040818369042e1d4400983a5023e1b74ac09133106a5b943b5421786d207ac1c7811f228a085c1a882b50fa60c7418fcacb06d90c7608f869d0321085e0f5811f042e4d8c00684030321040609a8261026e04bc274811f02010b5e32482d68203235c8a2810086330984278812f00260c6446b86dd029d040608f8637089e1a640804319823e4514130812f09e2004c02385ab0ea23e940c78361063a0c642ab91390f2d098609b813509e2011c34786950d260c7c1c781eb25fa0a24acc826106d22644762431f823e13a409a868f050e45840238809228a4a1431388d7001a439c34442478b561902023c31f09e2047c023813510d21a3cabe8013048e13a41439161026e1a54404914511ae56648bd82c508b62a4218fc4f1023e011c09a88690d1e55f4009824709d20a1c8b081370d2620248a288d704aa56648bd855a848f091c065431793560bb65e48984848f1a0c33d87970b4213ec2ed8dbc820345840c8404789960404278811f008e1d4409b8437026a21a40978137099613c4023875109d2047c176916108060c5c18f844f001a063c1ab82471faa1d8218bc8d5023e458441b831704ad0b5e80382d71ff9091e09784f111ae091a023cbb3008d0c7e04f835d02d24d3c34c8e32808f13c406584cb020204d4434831f06ba05a4023431f81961e5c2d0928f27221bdc37891ef03125d3c2b7410189e2047c8a2848f026e04049e1825526220a9c123c9af029d040e46688cb11a2253a080c4cb066e04dc247811f228a13c4080838f2972076434c977f050e4d1489080bd2d66299493c84d68203132c247811f228a13c42748101048e053c081841109b9040e08f91450836480418f86dc8203132c247811f09e213a4080814f0a82040c20d87ed2d661bc41738a2d12aa4482081c57d0f2d04068a2825d22260a9c08081030fe20dac90081c906361aec294454189e2047c8a284dd825e1b72265c4f10025123e09b811f228a1a74a5c825504a2123c274916121ea1a6c27881350996106c2e586d909e21d442ad80ca89971f7487a825529721d4406585a109f61d242ed857f23f9123e08f914509e226a40a7812f079a26ba1bfc8f104da23b21a5c8e304da25d2107c1c7041e22d2185c30b132d0ace1f2906281970acc0aa811f039e04843a680c1058a1b6c3fd8fc713aa1a0c3e485770b061a9435386550c8654a406580bd023212ac9238d6082ab073c090815505bb015416289788567073c0dd415582aa132a0e7c7e502aa0a5c08f84e90ca20b74b9980d50566073c1528191188220920e7c29702aa047c27482b32efe073a159c137052d0a9604f849103210a5e32882b3022205542f3882d0fca0b741bf836b06de150434182a505520d2c35196270c8608f4093880f0a0a0a5c486437f8bce150434186a307662f8c0aa86510fca0b744168727101e1374878887123ba0694397837d06fe054435f93a3054a0aa417c848f03be589a26ec3990d060b743d187e303620f04077864911260a9c1be823d041213722a0c1550ca21f9416e882d104a150441890f10f3e1f8c43d94d726ee25ea418c7e502aa20b404f81a5034e054405e889f24ba066a2a0c97712ca262c2a088cc904b299432488248fcb06d419b882d0ca20b0c0aa87e5125e197a416c82d0ca120be32180a324c60cd22f3c6510bce20b646d80d48bcf06d42f381550caa20b22f3c155105e1954324809f101e0e642f3482f836a0cdc32a815501aa20b6407881187324eca407c97712ca225c4c54651836a055406a881080eb01d454c92648a7f1b2447842b38026203c0aa88111abe299441283370ca214fc407801302aa20446af8a65104a1924159809f0fa223546818407097d1946407801302aa20446af8a65104a0cdc32848258fca51a43b546518026299416f87a30fc628a4a2b8649013e4d3c0ec89110d2e430c9ec94e28a7f055440780131022357c274811f026a04bc09b871305da14fc328869d227e244c0c891451ebd204615b8a8c8a7f055408f84e905da004c3898137025e04d44078d5f14ca14fc328891110221afcb6f8d390e66106c32a88090fba1d0a328c53f14ca0cdc3c1876b0ca203fc1368e369023) (q (ReplayFast.packedGroup 6 0x66a12fc1810b3a097c133859509da485c9c886f50dfa45148ae8017054a066c0b486d90b825e9c012923909ce11ea152c4fb0b3a060490b859506a247f2133c26706a21b6a133c25f0b3a06040cd929504c6064423691450b660cc437e915d002e5b2cac1837906f648e489685c1234611ea131cb09228a31d4198425f830216740cc87c10aa616342c585890aae1bf437a9465037206dc2ba85b9032646748968c750a6e1b6c2e085fb056a53f423584e7071e329c8dd825f0481098607b8e6e84bf03a4043825f10660d2415d425f860e3832120c0810cba02b2108c351036e064c64082f906d65ee42f7420d86a20ad4104818114b64b340db97b92d9e0cc2104c59d06a206040b493910f82296a100c351056a06041008e5106f20dec104820d02d20772106d6cf0556064c2db813a84130d44a4942018dea0d4415a81810402047cb2e8643014a05a43c58335003e5a3c17a4201a5f60ad4611820d0042067c19386f50b3a0d44012822d246614e413384fb0a8a2a4cb6782ab03f3064c0c8408181021a34506408184120e640fc89f3187608045008349137a16f41a789e301022742104c121144a23cc4cc89e284030e6409090ef28ae0f6c50f41f98d1a22e450641e38dd227120b5c9bd04da26fa0aac2870159053e50994d7141104d645c89fb08ce28240c08351117227ec15a8399267e432c64991bb110e2712047c4af0fbe12b4a0f8475011e16ba056c0ad03421a344e6813513a6053c4ec937727a221ec4e487eb12ba0f0a0a7cc3b128e272c4e4814f138e484c9bb414f8b7a2f1c4d886e3149d04d605681a10d1a273409081350cfe276209ac121195e272c3c888ea8247048405681a10246274c34689cd0cfe1e444ec87e3233a0f0a091c68d139a02b40d0812313b246744e5812f872a2532091c39b19a502b6056868d139902b61cc80ad0b51040e09081b9139a274423884c9000a0e0408189cb11a222241d7891b040e098caf882a30ce203bc8a59482820704840dc8c3b139903360dc8084818b26dc4da938113890216002801909920484009808529e622ea042c3a70992006409080c1002603dcae987a3217217845578944800b006400288f30182021408f815509de16640908683099206ec009874d231a31cc4ca858101f202fc1b791fd1a9502fe479889301de42e44a280cd1241021600c800511e613bc34183670e9a2c5c1b780fd0169001608f8019010a03e41f2800512fa020c07b810b0876395a042c005107a020c27380852ab2432c3f080bf29ce535c57540bf81062464042c005107a02fc273808515ee5a24573408581ee001441e80bf0032042c2cf84e70e960e8c8cc93ed2ade1e8c55990f1034e02f404293490e8e1bdc37886930cf6009c737886903d60d82042c59f0e960dac1bb87dd1f72198c34785db0e81020e05f8019000a167c273874b023e132404186710e8e1d0453a8393010a040c062812f1a021e8c3d390f10ed2069c09180bd034215f437882e70fb904be06280050b3e1d2c041867114ea1d1c1b5801909ce02fc1bb8393010a040c08f91e508e246643d190f110e21f6c0d281a709ea054405e828322c24afc42c412381fe11c43ac40c5800a167c3a580830ce229d43a38019017e0e4c484811f13be277409181a502a203144ee8727035e5c1c0b781dd129a2792091d54b13b9040e05f800509ce00642648123020615744e341239a0248a444841038032443c8f289ca810b28344f185731401020e05f8019000a042c2cf84e70e96047c081883d14ea46944be80f90dc602140418480810b132400c811f010a0ac423883e513be130c21d8c590bb2203432f82f113b502162648019010a5eda081c0bf0032040c4ef846713b9040e00284c90032139c1588a0d13c6479450040c5a1961f84a6b40bf83720012042c2b11111020e07f89e2800b001408f8155003204842648083002613ac07b810b0b3238dc5fa90b90926275c8e9808501f223ec1f2835f092238e2002c0190dbe047c0aa80190992040c23e812101ee142485c8055216e275c4a280c5017e0e8c8cc85d70f460014878887105c206943fc849f07de17a43994103803213ba041c1bb0033020c0da84f109d200644a7899911c50066a6484f1036a006404184e90992040c49080d50245040e00c8111036a0c8404184f123ca275a041c1b509e213a400c84c90106040c09b8a4d025e30ec09a4137923a253c18588c6826b157445d412f8aba2482091c8bb123a23444eb4103825e06d4041801909e213a408f87510246060408186990d2639cc0968135026e05ac1a48fa506a2159209bc11f09d239cc7d84103825e006427884e9023e132408185a50a7e23ec1bf88ed27ce11c432e848c820706d4278808309d2047c09b8102826b23b41bf87cb11f504be09b812f289606d4041801909e213a408f8aa302071d44081412f825e0ebc00c84f109d2047c349869d17c6505c153914504220724551831f024617dc0c082008203040c47a95ab11ed020e341801909d2047c097813711260a9c1329145010619bc34c85fd0321020e27884e9003204bc08f813711261a0c15380830202293410480cb07662f8c0e49145040e04d41c1836f06fa066c0a782b71a9e1f4c1798ca90549053e13286832d5a32345eb869d03c6095a09ac0cb031e) (ReplayFast.packedGroup 6 0x58f40f982018b8247aa0e7c043023e1e2c050810b191214bc0c98241039e07e46ee8e09022a020424384bb20a107e67368e531cd21c9470c41cf9ff2407c80b87251d3906ee0218643014a09540218751023e190c0528721066a007e00f825682fb3f5c7d8815f1ac504063eb886b10a503367ec81011fa5021e843903d088241fa03cc17d0f0d016e7e78bcb0ee9010e021805b00f2021c65780cd0ea1021e066808682031c747d0407980b616dc021405b8086006402d804300f202140dd4079808601e40c08bb728ca322437e9145054a4574bd380170182124c01286f28183322486a8a950b3a0094113405ba33a01e40c080c10b3a06e402d81990422064c3e085570dc6468c0804163a14641dc21990aa8203175407390a320ee109c82940e799d25e4c1e840c181820b147f5405b8086060402d810101ce0c8c2158a872e49040602d804300f206041ab81010646457437e84d082031ed42ab842b0bee4ab2073d145043e457202dc04300f20604006805b02a20654b659269192216cc073812d06465eec8a288b281cf009408582b52e4a10ac8a283312f4e28dc459923924a2076434980e7135e390c9ea89e480b7003402180790302296c0cd835700b6058cb1e84e70d323254143842b02024514553860882c7003402d812d825a058c4d284452131058e1ef815f209904b622a8d928203116c851405baf765c9419191451156168c8518d9d07be42aa021c18100b6010c080859d09da0d4c3b685b90dfa4d7c0db8597045a457428a800d2d96076c23641018086016c8ce80790376040409681990326027c123819919020be41c792b12e161aa2080c05b233a010c03c84fb039e0cdc1ab8199032a12fc293925f02c648c4aee8100839f13ec03c8181025a1f040c98abf272104b602d805d80ba3f5a021c05b233a01e45ff818107520d540dc8013025a13ec0da8121079e4adc021914510961bf42bb85830a46149c52592150326071c8bb808d0eee2c82096c12d06aa0ea40da80c1058a4adc6b08fc7228a10c47dd412d86aa1f040da80c102420b1416e8fbb085a3f1a043c1bb039e1d4202dc12d0302016c2ab8087066a1a5c34886fd122a01e45ff817909f64e44a3285770b06148c293804f0bee07d4013856f178a01040fc85cf01c504b60c0805b0aae021c19a86970d222454012807917fe0aac0ca82b1152604b415e87510b3a16bc2da85890ca60dbc1008149150e04ea15ec1b9036a030416287fa8563060402d8557010e0cd437e825f0c890aae0c0805b0aae021c19a819b06ae4ab412fc5f7027502de223842d037a35c2043c18100b601e45ff8199010e027c04d8095016e51942d782110a06097c0104267a02610bc800425f840e377412f8267085e425422691be84cf4004131d0690e32418a12fc385085a06f409582378e3641c2103c6910d2e0104549412ba0060a7c7f740b7810e027c090819900b6060403c8bff016e042c07b8e3b1c7210b471e40b7825a081c34881cd049e181426c4087810e08dc0da81990026048487d8f1b018202dc972812b005d08de043805b122a1d42043c19900fe060402d807928ca06dc10881b9010e07dc03680a7150e14ec2d18ce92a9207c41a48236810f021c29d8241a37e168c674834919c5021e87d829f2c320ca404380f7136a4f444df408783e2214c07b91be80b7060402d81990f81016e8a2818100b60cc41aa808701aa1d42043c181228a016c198835106ae021c236835500f206dc5db9619228a0cc419b874b048216fc31384052d6e012c88182091a76317c51d946b136509065db9145240245740068405277617043518a9d0d11021e0c0914500b60cc41ab92310275016e8a286fd0a961514900915d010e016a113d17f080614c48f9405b841a11b437d802500b606dc11384a51929089e37d805b037206dc23686e318be5124113833706a215c4b0c893a844f51247af84cd227508268df85a301ee089a043c5450dfa4574900854b0df64514043805b80b607e63a881b500265d8a043c5b5004a01e434b8087001a5c9409d417d888e06f46bc40878302149c644819503ea17dcbd384a5035101e60c08079004a021c2ce85b703f22edc10493910dea1bf49af915d001a585c236817d041b08341208ce107be2eea120c447070a2f0a106c389177d07e603c80870b6e07e42ce802503021b6cb6f82b506a2257412f8193251208342d7855706e20e3c2c48501225a49bc63a85370b821994769826321f60ca407b824084c746ec8f5425f8db60d4403c80870b6e06040cd929504c611b20fcc1b7010f01e4043825f0db625740fc425f995e07e60da8750810f06ec06086db06aa0604133818103f2155a03cc25f010e0d540dd808706ae06641a8919d154a1aec00c86a705963f1465f8335250a170c15e83af228a01e2043c08704be0ac436d82b52dbe060400c82d7178e0cc40218a33228a0aac37c873a85af44b463a85fb0d510ac606086da810f097c0c082b1228a155c0fc8181272215dc2ab86fd0dea13ec0da808702d21b5403b8a5b0a4a009c5ca8019197d021e8f69617010e064404f85aa8563097c0c08a3706621bd437e82b1233a07e400c82cb056a01dc8f492511f890b2eb0b852b0d5107e60c093910aee1bd427d80c123da585c0fc852485630604133c7c12a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x51f4549409986ba004c0908019052e05a48fc82fd127e4e8c0a5802081270edc06a86830766004c0908019052e3c7c63f86a7056e244c3c1861f0e0a05a4358957f127e05c202ec05500620edc0098121003200cc3a88399117600047d283570dd501560188055133222fa02ac0550586004c0908019052e1fd42848999101626aa02ac0130242006414b87f50e4e0edc50387970b4213ec02a80bb0b32139437886f7038e2f1406b80dd17ae4e44944813b23fa319c2524055876e281c1cc805524e21c4202ac3b70e2500c61db80130e6a1d44090801900621aa432a86a70ce2257a018c031076e004c39a80330736048400c805500022f2400d965911b901561db873500261d441cd8121003256ac33891490d4900c61db87350ea200cc02a805d083e11447d880130242358c018852f05fe0604770805901121dc43c688fd08fd0176009812100320edc39a87511f9600cc7df81810aae1b8c0fe87e1096e431439b4055876e1cd402180328037004c019839902423f9c0d381a5017a054409c8199013e02640508093031a010c15b82c3056a006c0cb836b06ee24ac17b8289270e1afc32a873310de21dc20c90cb100e14248cc834b117e238c45893ae803700cc009812100860adc16181a502a2069c05e83af260a006c371892b06de0aa433880550fc25c2202ac3992196431441081c3290606bc39e891f12c213dc21c83e50a7900ce02a80330026048400c814d14220efc00981210fc21f8c86590f110e24ea4a4181af034e0694397830901de02f428587db027212d425e80a10fee3eca02ac14d1422015402e898521ae27e202ec75d02ea25840f493fa80ab053450883bd0fc2432ca4180ef0fc643c4862875d02de00cc00981210032069c05e889f02720284049829b14d613cc8c288bb0d021bac09b40338026048400c814d142201541348a2f042a5c2418b87e10fc6432c0e190f12906069c07780fb017a00cc1e9889f02721dec1b4819901a60cfc4c78f9880ab004c090801900ba066404f949f016a0154430934d2e1616fc10040558026048400c814d2562107c0098121005e02840cc80cb00aa0a7c137875a817f11b496b881e816b23ec47f829511e902360468d5b08623ed2042cd591f820f7c046977f1f85017602e87510c923e9405f836080bb004c09080190ea202d402e86430109055eb0c87e908d90536465898b0ea24e0449880bf817e3f5a07ec25122620cd2070c00d255d032e01788612506032c07081bd1f36088c7ae40e1914a3e62065cf9504463d5a05fc0bf0c92038438994c90196004c090801914221d441c780fd1316232c26b81fb26d503f61c783bd24f24ecc3be87e3017a12242418655207e201488582df03d655d49bd86a90d4a1f7414595990c720a32070c0bf0c92004c090801914220b0c07083bd0fc611cc32f40e19316232c9b5888104de053205fca110ea2038405f835d0026048404f801912221cc439786550d7e1aa4ab4864307620ccc03b826f184102fe1ae80130242027c13a8019017e04da070c35d0026048404f827500321d4423e94c9017e032e32c89211876293205fc7d11a06100c1d840b583d21c0c7f64085abee3f1202ac7a10446129a009c0b5017e0384009805522b204441aa808501ee032ca4a84cf03de11f401781bf03a243249c2921f0cee19cc372879510de1ce2065c0bf01c20444226804318821c2c7d940b5817e0384009915902221d3442196b723e20e1c58b836f016a29f427784cf09c502fe088815722b2021407083ab0026015408880cb0e9a1a0c3058be727d21a94a5895ed0b0215dc2c180f90cde47f41e7836f01fa02fc8cf844c81c3044408580f71c8a096c088810b01ee01548ac874d079a038417682ab2a2a0c0471a425b8222042c07b801300aa45641d482a50e9a0f3407083a32a2a1e8c3d387a90f9a1f1444283d70556096cafa8e350526510416482c7125a39040fb82db11ea31f49d542ab80260cba152c1110efd004e009915884cb390408b8fc6848f5a340d342418a0616ba108c11f08c615142da859d0b2600ac10841bb837220f40dd81810662155c9868bc7043f1b6c34241cf8b3a010c0c0863d0c86259c34b8691039e155ca0f83310aaa4c342808c170cd9073e3488697008606044b386430c7a1bd463a80270082073c2d785890a06194ca2f86cf06fa0ddc1b78265033633c4b658196839f1a5c3488041023e190c0db841708a2107c083819b0b6a302485887e915120a1c62f80ad237e169a0a4c1810086047c0a48deb037206ec0e786a2842316d408f84630f16181c91c819305421b6a0e7c1b70302010c10883310dfa1bd40e382e701d2073a108c09d150e1c820e7c181066249bc37a86fd05ce071c0dc938f11664b140e7414983020cc437e86f5146e5e9c41e8043023e08440a482b50bde53f41bd86890c9e16d40c99239066908462ce84fb0b2a50fc344414983020cc4bd386db042220f402181b9023e3cfc0a442118dfa20f42ce85450d1216d4a1f41498302010c3a881bb043e0cc437e97a704221674a3285af0af216242c585030292066c3678227045b21842d180cc844f18f434b8691008209fa10fc59d261a1f54a3285570af216242c595a10292066a108c1bb00860604108804d809a44ba108d6190302010c08f84c7272e) (q (ReplayFast.packedGroup 6 0x317c3388212824711b42fe833501aa1c1c33786b70a56193406e84072d6e0a5406587470726048c07b94ac8247048c1498080852b0e4438380e901aa1c042aa8f930726317c04080ad052749c40d942098332063c05f827d08da17f43948335032a028c06780d506c2586435e81fb05ce1adc013852b01d20e4432680dd12020c5420396b7055a317c1048d0d006219e47f240bf831e06540cc83370146033c0218293041a0cd423680d5017e034c09b84fb01ba161487f862b0da61d948c140bf88da185c106833501aa4eec99596fb22ce19ac0938497078e18bc12896b718be02fc13a42938332035434b868b0242036c54b84be80f31e1c03c8d91087e4112146c0d52e050a2e1cc948085133c9c3438db884fb259cafb4275a52215c2137c04f22c909ae07480b1218508a606a9182808f08a4135842d008d09ae7f884271ffd096e12d842d037a3e9a12dcfb3084e3ea212cc25904b641f4219905a84b70e14217906684b3424c837842d2109090631596df0d0908a68009009081a3fca10ccfb51f8210347d54217842e40dc816842f2081085e10b9055085241e210bc40d087a418a10aca6117020d0c0218b56800309040004211842200020ddc1bb0001073e0e780008293052400040c181820002047c08f0001082e270800084031d1400041fd8b3600020fdc83d000107bea32800083d71db400041e9858200020eec5af000104ce099800083b7153400041d1a57e00020e2c2eb0001070e3048000837314cc00041b7879200020dac1dd000106c695d8000835f463c00041ab928200020d2c27d0001065e196800083230d640004175952a00020b8c1db000105764c38000829b0d4c000414b8cfe00020a0d0eb000104fe4d28000827725f400041398f22000209bcbb7000104c666d8000825b196c000412991e60002093c89d0001048627680008227321400040f5985e0002075cc890001037ebdb800081bb435400040dba346000206bd1df000103562ce800081a7165400040cf836e0002065c74b0001030e2cf8000816b1d3c00040a383720002050c4e7000102662dc8000812716dc00040778b6a000203ac5b3000101ce2d8800080bb165c000405588922de2023c1bd1fdd00ce00085b7025900c611080be805f00042ca87808047208c8e7401d88d2064200dc32300010066000859d0451004e319801309be3e9a005c02f001623ba009c63309be057c6ab400b844608bc6a040018016004c090801900360a5c2848001003a06d43ce898b073e008c161816908321cbc35f958d12ca05d437683e5087604a4a2e402393161c9c503893104d64f4c4b281510b4213ecac683130175007600e801b001600040098121036a29344c58931073e43dc43790cb14520b540d8401d8016004c090801900360a5c2848001058606d44ac898b129e0e7c5268d5f1452233401184710f461e9c07f80cf01861064878898f0fb61da43978731034a131436386c10cae05040ae840f0431006e005801b0065002e00982590016000448b801d1196004c090801900621cb44988351056a56b490f886f027d00c600084d7003b035400dc01304b1002e0008013024206d44ac81311196002c55789308017004c09081b50262232c00584d68003004c0908019076e00c4000801d01aa22e400d892501de036ca41401d8026048400c8001076e00cc14b80470cd6037c5ee8e67144e4efc1fd8055056e076400e40558e4e176c05d404780020074009812100320edc0198297073201545038a3f008e4ecc3f182170d061954b42823d0d4501560b4835d1c6619543954047800200741db87130026048400c8033052e0e6450382b7147e49e49d993b70b4213ec56c87e30912120c32a86bf21e220140d281510a524dec67d96a301450076000801302420edc324801907324ecc32a9279017a1f7401982970a1251a432f82c301ea0adc12e8683053a5312000c3b7003a000406a8073003a0884009812100aa0edc00080d500320a5c284868300ba195402386a480e70edc11086491021000602e805500620edc01983991176231c0009270803b017402a8031076e004c090801d00661d441cc88bb118e23d4000865d04160d5c81282e90e0e14ac814401d876e0354009812100aa1a0c00c829700ba01cc55182b7013e1e0c00e8075105e024a03ac0130242353c03b401d8026048400c829702d2027c00e81df2e2a2f6c0938892803b004c0908019052e05a404f868307662f8c075889f00ea326c00e84ff0c8618ecb8c85290aee457c250409390ce4abc351407387320154049805507661a0caaa86f1053a004c0908019052e2f8c02e8aa3013e026405080b5061e32340898c1700e60724ba791490ca502d60098121003218fc35185fd08d902868f78c7d0bf61a8a04cc07717ae471c9db409387661a0caaa86f10026048400c829709f60e645f183b7066e2814503809f02d201dc13a816f17ae044c0ef956901de049c029851d0d5606aa02ec055076e004c090801900ba0a5c06a8399016a024c05080cb140a026450340cb89f64edc9d986bf0caa51f460d8c8c8143004c0908093076e035405082b6816b01741db80130242006406a839900aa1a0c11086492766195435286eb0389028648980998026048400c82971536027c0b48ed51882026436983350d2e) (ReplayFast.packedGroup 6 0x9ac3d680a902da052c7248e97031a0f4c772414b9f821c5438d86db211a422c29d8077247104e6052809f08fa12740748988826f029404a810908fa1d5424e8137250a03aa09bc0a508fa1d5424e8109012a41e481c8427250a415a084c0310d4503d6213905681d7085c21984412055030619d8a55025e29ca02bc0130c42006402b8bf92e49015e06080130c42015c3228043006203ac675926d04ba44c2075c0cf0182004c31080570c8a171c01880d501d6077c07a80e901c63b4c09140f58062004c31080570c8a030406780eb06ba071c256931f2402066c62f898d010201e438d8bca81d70d7438440c1883e004a02bc25f0332064caf9401381aa015c06080130b7e57cc0c780bb03d503762e28b210e361ab2009c0c1003200c406a8013019602640c881eb0af615440c78c750bb624fc67340138182015c97d801901aa03ac07a861f1806068c0c7818d02fe037400940f58182006406a85570aa2063c0c685010dae0be4995801281d74bec01880d50c72068c394818f031a05fc23280dd0aa2493c2c681910a0214dc3488027127e194a06ec0d50a9231d417c932f024645b2060c05701aa06240f585570c3e02ee06581a280af00640c08351039e07aa00cc1210196006402b80bb01ba030407a81ef0c3e0604b2a40c181aa188422880432caa043a05dc01900ae17dc09080cb09f6035406781930312059c90b81ef0c564c3c22885c70086480405d8c5f094a03dc2268bfa817704dc0a5814e80af03540a680eb031205a463e9216803300640a6819308d9006600c84fb00ae048406580c10176063408440c181aa063c90b862b2caa0d448f640bb8032180429084fb00ae034c06a819b02fe05ec2a780c1005645b402880bb033e04cc2c9841508f2009c369801f03e5030627d8057003214840cd854f02fe1804069803101aa030415086d30176044c1fc841517ae009c0cf943f0081044e0698133041a003c4ad40c189f60064290819b01aa060402b8257198634c42a785eb017614840cd8181019e048406580c50d7e00be19d839929a5006627d80570242032c01880eb01ba044c0ba8151032a064c00c820b228a007c0178d31145e052c533401981ba064c27d80570032072420b820d0181006609080dd031213ec02b80d5242e18ac0b08193032a05d408980eb0196034c0678017033e45741fb8729003248e423c80b3004e1af462f801f005e29ac0fe413782721f8a091c05d033e43f206bc0d5031a107c2a940bf81aa4d7c5f9405783ba063419a4031817e06340188697083e07aa018c123017e064c06b814d0062028c09b8463036e032c02b85fb0bfe0be40e281bb0dc6039c06641c58ede1a1202bc0cb00ee029404e865500ae064c0a68729038a1b6c9cb81f9004e192c28f41f98326053436d8097014a028c06780d50a5e140435e8bf30b26567c371915710c2039c06280f703f1071606580a5013a064c0a680d5041214045f986f5038908260a68f5b0dae0aba0e2d26f0e020be435c8c572d9d06de05f819301ae00c429783fc829b13ec0e84137817e063406a81371976026209bc123017e063406a804301964a240d14123817e063401880d50246485c0a685570d2e0902043c0870a360e1421e90448247035ca1180bf031a00c4315861f03de011c10b96df0e3614ea06bc0bf031a064c018865501aa01142fe80d701321a5c02b81092946101c9dd91af0cd6125c052855718960f1c937862d05f208b2084c1ef11b204da05fc03101aa02fc09181b7066a08340e280d309f6009463b810910cd0716b7d93bb150e00941ee41b781aa1a5c09080db2279048e05f85fd0062033c32a80d502461a5c22881b70c86048404c819103ba154413794a3265e101c0bf8181225a1434b5b82f90016317c4da86d1137d048e05f85fd0062033c32a80d5066a57dc20b8729024601dc0658057075a042420384fb0b26455c32582e318be009c00f81c5033615540b486f50a1a055c0fe41c589f6033c06a81890302108c0e28cc323a24c1c0fe401f803e09520fecd310189042606a800f150e151c0844123817e17f401880a3019e035409080990322036c13794a3265e101c0cd96b702de060412b81fd1a62048c1c5875d1371048e0c8825703fa34c406a80db0caa048c19d839929a9048e0fe8d310245071e3e781c7087e199a0e3cd65088e3fca05fc0d508da1a5c06d80cf017e59d450c8d6a83571b6c6748078817f11b434b80bf0c8612fa05fc0cf01aa11b434b80db01021a2c2f98031014612fc31c8465017e0b9c3318e1b037214b40d5913304e906e60c086f5029906ae2969133024726dc1a089b8817f03a485f40318146033c06a8199032a063c05f827d00621a5c2f98643026206ac0a681eb225a48c40dc82e701d2048c07496748373053406a81ab17fe1c1c35c8361071e0bec1409675024742fc04040318332063c05f827d01aa11b419a85fd082e1ca401883f5038e393c1d640318332063c05f827d08da17f43948335032a0cdc05180cf01aa048c1ae83510a5a06e407487070cde2404325853701ba101cb5b8031197e317c065827483730354173838f0a020a3415c85552caa03745234123833211b42fe80bf031e09f40ca83370146033c06a820906ae048c1738501051a15540dc94a3265e101c07e96b7089e))) (q (ReplayFast.packedGroup 6 0x66405180cf00da46dc02181830bda1b3c00192d910be18a409b80310286116433e81290d5206ec37186f5004e08442c780b308ee2f2c0408fc100b608ec01e80e7266e04fc6e5403d9c0600f4734405b850e016a0a1c04303d61a44231413780aa06348db811f0085000e0c9818d00aa46dc0c180430d9e02a42f682ff01d600a40cc852f00063ac480a8f01007604f40a184570aae419c3168065026d050e297803120fa426c2f4848507d61fbc3c6817700ca050c8334003831a01548db80030086115c018814388b21a8a09fd0e10575000e0c68055236e064c0c180430d9e17b417f80eb005205340cc80cf0a5e155c0ee86e30c5a1bd427a8edb0006400474c80650c2604e609e8009a422104a001c0a9000601947da400385fe04dc751861308261ff43ff912b0f5e480c0bb80090006050c09c8e7f0be24c4c1f6847d027e3acc28b86d7103617ec35786471d5d04fe73f86bf059e0be40eb826901d20d346d341398936118c0498eb4826f00ec09e81770f1e480c3c287570ffe266c2dd81bf08263d0c11d906881d700a47d540ab831a00fc03781930a8a17340678055014e189c06a8099247250fc39f80b3092a1a245d7855906ea0a8a04fc22b28c500f62648115006212b45e58080805301540c681990326033c297809f007a010c29680eb026e3a547718f6700520c349af8ffa8053018cb7a8f37037e04f403780a7007e374c014923d0f1e1e4c3ab87bd0156391c85a9347051e3fdc30a8204826f028c0c98055029a00f4021852f089204e207ad0cb028903ae067809f00de015401e80a7007e010c29696f5031a064c22080eb026e03d40498ebd007a064c02a804301d60534051852f0a1e04e610a83490682295a07ac441037a010c0a68031095a3c9c07a8ea8826f107c04f40f5837a143c16680f51b7e07547c040f5844605ac5398a5701920c0c6d840eb813e107c01e8441037a064c0cc852f028203d201ec03d0332027c22c81930a5e16b201ec09f007a1c7422c8fac807b027c0c9814d0e3a00f2071c0e301d202cc0d8403d8a5e063402a8459013a115c01880eb0bda064c6088ea91d6e12142f4871b1d7204dc7409313007a1fe43b187151d7a3aec03b92390db60b0c97d81d70d9e09c40598da8826f064c297818d00aa116404e8457006203ac38d8eb90c061c6c38a8eb9225a3aea075c50f0e4a00ec251882722561e141f685dd0be217a478481371e99027e04f80eb023e118a09bd25b058607ca07ad0231d3e1c947fe40eb831a000404f86cf03ba16342c485790aae035430f8461044e026205fca43068a0d6a04fc18d0086027c0ee857901aa155c05d80990c3e00140d140bb8aae187c06a80ba813f027c04980b181620e1407540b1816210b40de902e816303d481c409f831a07742bc80d5013204e40a5844120e9026e0078017014d015602a80a50086025404d818d01aa049c05080b1013e10142df915d0345027e0188055014a063406a8ed3017e154a043c0f713e901560438093014a010c04a809b031a035402a863f0c761a64349915d0002068c01080411c3501560c980a5013605c40a680550db6021c0498043031a066405186850dc6161404f8163000a039a04fc075014a025404d809f02061b1491c41038b1202fa04fc503017d015604380930326029404d8171029a06340cc80550206027c09b8ffd027e1c748264137812604dc24580ed1c6630320a5c429084e426209cd035027e10cc8264137a14e413c220909e8207015404380930326029404d8043012a06340cc80cf0d3204dc07480ed0192034408140ed9c0e378438e8e0c80ab025404d80870126064c0528043031a066405180cf00fe020402a869901da132403f839f04c203bc85041378cd209ec0ec838f0f8e548c17981d31fa903b604084c9000a03dc5b389c11cde20fc07687c680ab02040b8814d00aa027e12482f918ea228a02ac05516f21b24a878e330ee9015602a839919a62d8c1a0901a80ab0154224839916c60d049db87172045021e0c980a5013605c40a680430332028c04f8137010e052c02b814f00aa11245b1834102723fc20a7c2171bba404431596550196420a0a5c14d029e4024753814b02b5053e0a680550732053a043c193014a026c0b8814d013e04dc0cc80a3019e021c02a81bd070a0e640b0814f8892053a0b0c031029a015c71980e91bd2112419e4087814a027c0c9809b02e2053409b8031008602540c681990146021c02b8e27042d021e36d808719d20e640a58513029f589459f414b868a48aa043c087202e3acc781824904863d2c7c582cd06062c7a04fc0310326029404d8171029a066405180cf0102027c0a58bcb01d238cc36d91bf208a121484e414b8102053402181bd02961b6c8df814f1ff1052e01880571c6603a40a5409f8326053405280430332028c067809f1fe240dc0a7c44914060d04507414b837a0e1482484891bd102c60518018813f027c09b80a504da11f43aa8031016203a44e988df01a24ac417740b1813e02940218a030062052c14380b12cc9052e122824903b227d409c83390d1a283a09cd00b08824022058c0b1006209ac14289f5071a32945074137814a11f43aa809f01360884018849d026e092412582791e4e06fc7d483e7027209a449a8287133e59bcb3281250166) (q (ReplayFast.packedGroup 6 0xbfc01e90dd0e2e403c7758e9d238a0194955403d87e61b5c38b8fa08077183422e852f1d963a0c7b58065238a1c5c3ff8f7324064374047923d015e0bfc8f384c0806f008c001818d019e015401581ef053e066402191b71eda3da42198f6e804706340678055000600ac0f7829f0332008c01b803d007610b42198141204500ee01e80370c36019c01181c1031a033c02a8003005607742bc81ef053e00042ab8199032614bc22e86cf082600c43fe87ff1052128c020803b1dd10106297861b00ce104c400885508ba07dc14f871700824374882932f02021774212404187e60804057912d1bba12e4726403b81520a7c74d813d0a221d5c80f803921ba023c01d8f38807b00dc30d8067004606340678055000600ac0f7829f032614bc01e84130ffe480c38d871d00820c0c91e8e8e808300ac0f7829f0aae00a4785403d806e008c001818d019e015401581ef053e01140cc81930a5e010c21995332656436c17c803d1cf23b1c78582cd04465e8201ec2f903ee0c0c01e822302020b44740403d8606518c4db80f71c2d00de0118003031a033c02a802b03de0a7c0228199032614bc01b803d008654cc99590db05f2010402d8ea51e8a41c4111863080b70c0c1159209136e03dc70940419cea3bc47618ef304565e8a01ec0370046000c0c680cf00aa00ac0f7829f0002064c22e86cf006200f438e8ef0807b02a422e81c103ba15e40f7829f0a5e018c181871d1d4a04f491e878f0e361d5c838803921ba023c7a2803b81b24b5a01bc023031a033c02a80030056155c0f783e3033204ac38b9005005318048964023819e0154001802b031a06640c9802300524002015c04500de114c0534029808a03542978029014e0394037829f21b6098a014c45307aa3bbc33a8ea28047000c0228055031a06640c9852f0812019c30d81ef053e008c7738efd045600a422e84130062200477f88550bbe1092014cee7081207bc05180432656436c16982f91485008e001818d081207bc14f861b00ce07dc02280550326033c2978023060600a420980432a664cac0159463013e088c7a3402b9b5a1eec70a4029860607dc3ff880324061efc0bb8203027a36b2011c1991f35000e0c68199005203ac0118093005600f401d800308523c1c18187232025000e01d8199031a00a4001802b007a026c0118041060630a461380371ddd010601d8199031a00a4001802b007a026c0118ca1193e00dc800403b807a00ac011809301d600a40c68199032614bc22b80010d9e02a401d8eef0606400201dc1c100ce186c20987fd0f4a3a64773803b027a1d5a01ec0230126000c0148f8c806f01d401b402b8046024c00180291f1a008c0498029031a00ac7834037820648e2015c1c10046024c00180eb0052064c02a8199019e14bc031803700863ad409e802b02ee1e4c3de803d21f603ec725923b1cc500f603f80a10d2643ec1538fd113ba0474575403780c6070401180eb005206340cc81930a5e115c23080010d9e02a40158e991d463ab430d841310da48ea015c03b15a5008e00180eb005206340cc8193019e14bc018802300b600ac83d8f7d1d4e3bd467f803d0bd2018c9138bcb016500ae02d809d004600c400180eb005206340c980a3019e14bc02080ab00563ac4780909b00c617a424280b28057033c0518193031a00a407580030062008c02d809d008202ac0cc8615005639dc7738eff007617a424284b709760fac7778e1f0fde107c085810d1dfa0a3c11581fe8057033c0518193005203ac00180310046016c04e8041015600ac0318615038211f45e58485024a59947578e65015200ec09e82910eae1ee4102402b8a5e033c0518193005203ac00180310046016c04e80410156185404b8055033212ec01b805d1da612c406b802a806f018c01b81251c2a39942f480b2806f00dc2ee85f10bd2178c7328f492122042cb1e92fd269900de03180b31b4e385401b810b07d60a3c3db40b3807604f492283ea81573a1c7c38f89007617a424283eb0fe6216c4099243088609a407184ad027e3702020c05b004600c400180eb0052064c03f80411d0e3e1c7c4803b0bd212141f587f310b6204c92184430976046a020c023005206340cc8041202a0c0c780404183320634014800301360bfc02d85ed012e008c01880eb0326053406784bb0156455c08380410166107c05d81ea8167131c01880d50d3e01dc108827e815724a420f802a8137406418183051e09016e011800301d600a40c98055031a0664067852f21f600f421e840d00b612ec849841f20cd016e731841f1cad00f67be907d1d4e3bd467f8e5d00c6185409e8291240a05da011c0230062000c0758029032606340cc80cf00b6434c01e802a80b7107c34881ea807b00c4014818d019e0354077803d007e5994071805d03623b4c49a8591283e02ac2a9403d895a2f2c0408fc1022a372a015ce2d1c96385472e8e651cc600ec242860f04561bba011c18d019e015404d84c7033e003c01880030052064c0a68199014602e403b869108c600ac01e81b100b6008c071826b126a02ac10f403d816611dc02d402b833e053401580b3007900ae01592391fb502e60f584590d5100f600b800f01aa15ec8ab941f0c9e02e404c873f0d120a8c27983750fba5b3c0f640038052064c0a68055031a) (ReplayFast.packedGroup 6 0x4067803108a2101c9978013001a012c0278a870db6060410e8051001e5adc00586db038601640448091937e26dc4dc8d07136902261c582891d7e290a02cc0d5019601dc06282791461014632186390c7a047c06a8551249e064428080cb0012002c08580dd0189008e00080cf023e00c406a833508da008c0cd81810a8e153c02c80b301220fe40288257198634c4028804b001e1a1436d920d0dae079417985d101120dc423d86b300ee03b2059c11f066a153c23686010d09024608f80a30032101a02cc11f00020cd42a395f708da03541fa83f317ae1ca40914023823e000419a846d01aa008c2c4858b0b1a14042a285370d09008e000811f08da013c0c48335082e57dc067803101aa028c00c802300ba049c1f98729024600840838c09033a12940d4801f02ae087469880c5017e0e2a011c18901aa1554000811f08da028c00c8029009e0cd420b95f7019e00c499784070b82518402c81fb004602e43448299109a094c04880b301d259bc861816c8167000408f846d265e033c01882870165024608f80310d5201dc000846d014600649978029066a033c11a80912a2e48e424a8c5f0102122401640b9823e0422059c02d011320cc93e402383f600c401181491189016608f80310ede032c354402d9b9a02cc08f8dd703320cd470480a31bfe2fac5f48d1b1bf21c347068e0b0196033c03b818f032a36d46d480590a2200b405c852f2472105c25191571056368c3bc8117011102e63818351237e33a408b8a7081671c5c6e54015945615842e940118172032c0598337066a498c236842101464cbc067819500e601dc07c80e101c600441ab83510db6005437480d701765d848df8d3a802b032c62f8d0c802303e406580110dd22e84172828b0029004619a846d01c60384931932f0842004405d80d681c75adc67c9264817733d408a81191a55004619a846d01c203e40659263265e108404080bb01c6101c0078011298e172c2e4850708f60c94141837106e6164a071c5fd10d23f84112827481c3108464a83e919f244d205dc0e90176035e6e18d1d1c1636ac6dd8e050c1e12cc11985e50e1d02ee0408381263a13e205cc33508da108426883110c4e1a9a05bc83f18760aea059c33508da10843428241062102c638186250dfe0ebcacc40af8e06189437f86b9065502a60549078815713f435881ae8153415c29a8ef68007000cbcc409f813e02a4676815f197102a61ef84451969027e5e18bbf08822ed204cc0d501310276940884118bd026e0f181a0812f0a1c2b480ac811f18045de8403001e00344d08951045102363159383011a45740068170811b1d9c8bf4087810e42241ef8d8a810f0e142238d9880c7018c6fb408584ce402203ac08d010901be03790831b2610c4835406f80de111c21a906080df360c2168d8c80cf034c02e933280cb4514944825080b7016c34b806480b7024c033805b00024a1a02dc05b08d9019e04980312efd019604980411a1e006a031cdf1085e37fa02dc05b01c2051a02dc05b1342009427d80d501a608342c9875308064854006811280b739cc1ff8755080216fc5fc833480ab11342258080808302c410b403d84b6086201dc18d011500e602e84ad09561a5c2c18098806f1e2405b8789006e35d42068d7e806f1e24218843f2059008e1d78bef0bde05b2004c027039a0782001c6b50ad90006067818d00aa000c01581ef03ba14040048001004600dc1ea87192d1e41a201bc05500060634067802b03de000400481dd0a020a7cb47871d046d008e00080090046000c0c680cf00aa00ac0f7829f008a064c021932b21b646dc78a8f7b1d9a3ddc7bc8e85046218c2000c0090046000c0c680cf00aa00ac0f7829f008a06640c98041007a0004a99932b21b60be401b84331c5e3c647c882cd0a22021a01bcecf1f0a38b478b813d037e00e416691a104621ecc07889b4800314bc0c9818d0006033c02a802b03de0a7c0118009008200f401d81dd0a0200042ab80a308ba1b3c01881eb0152016c7c38ecf1f0a177c032860d006e104c40088550686109202dc71d1efe3b4402d861323b63e3a02dc13d00ca00dc8e287fd0ffe20a425183410686234c0ac8756807b3a1c38e8e88807701040048023031a033c02a800300560774280857903de0a7c00085570332064c29782ff008628dc37e845d0d9e00c4054805b259a5a4c01d803d1d1239ec74582310b45016e30292d7265e03640d4403d946e0bfc96696930e3a00f2020c009031a033c02a800300560774280858d0aae07bc14f8001008a064c2978c3500da46dc053802105fe02a4b47803b0e3a14bc01e871b1d7100f601e871b1e9d00f601e871b1e1500ee01d8efd1d5a3d1c01ec065027a00f201dc03b0e323aca01dc60d006e1c64781403780ca04e2004c023000606340678055005607bc14f8199032614bc01b803b1eda3a647739001202646dc09e80650c1a0bfc004403b831a033c02a80030056000401b86cf0152008c0ee858d03de0a7c2ab83e30332064c297803b02563dbc74d8ee9186a46dc09e80651e720bfc01ed23d037e00e4531403b831a033c02a80030056077428081ef033200ecb478717200900ee0c680cf00aa000c015803708ba07ac01880010d9e008c0ee85010af2155c0f78199032614bc306803b236e)))) (q (q (ReplayFast.packedGroup 6 0xe403f818d0326136c30f86450bf217d4af98f270a5214ec0018611069233a2004c013007e00040678009003a01040c98199004203a464a840303b6029c2e186010322233c93986848043033c0008009003a03e421d802119da33742178cca8043004c004803f003a010403386170042033c0009227093200bc04a9763024e06640c68023047e061435486a30ee601cc05891830d09008e0098199003a002406780010082185c07c843b007e00849138499005e01b4093818d065229a43748025006201cc252918309fa3774011868480631a7c85280b1015d00be0208127019e072c05381990326033c00080f9005e06640c9818d06520104067800108760214018925722e201a2018c5cb196e1aec53482a10dd214dc039869f0c4a4292017c1af032213f46ee86850876008e939892880430004004801d0082004c01f90db080a4ccc2e185bf024e1bfc0cc8684803b004c01f801d2e4a002401e401d802600fc067801d192a599494180a7032607440c884fd040d00760098001024e00740c98016803b004c0c68009019e000404580f88033033c534843b2f01005e0558c0e8027000400480748017062403e81c88013000400480cf177100260008009019e325420e40098cd6000494b977f0d45001604d85708003035400480430026001402e80a1024e036c05a8001004a00649958017003a268c025849901b25c942028d09003616fc010807b00ca1dbc0058d371a761c34043400b819e002a00ec0170026002400280a101aa036c05a8019265600c414340178026002400280a101aa036c05a8019000201740188127002e4a043ef801d001a008c0c7802f028e09048ae402f8012033c002805d014200c400980d50002036c05a8019002e049c94087df003a5adc9958c5f0a0a02b2011c0d51075007602180d5080a2f5c3b78554802f033c02597632e4a101497f801a800b004c00480170012010c067804d005e028c0118005004a007405b8380800b013400281208047013409080230252020a011c04d0012009401780cf015a0204068801d8012033c026802f01d2048427d80130086035406f801d0046485c087818f01d9013605a809300310126351934718bd00be06984fb002600248b08043019e0354192802f035e05740c485bf0aa6485c2c2915d011a32541b88282805f035427d80d3064a04848b092950c0204cc41b800f05060dc41b98bd5011e135451881b480474a54099800f01a659542e4862b0c3e11ec8c18be517be10cc5f4401d89f6034c0098009035e4d5c0fa86a0802f0ffc2df8401001a457400480131ce61d5400d40138012005c00080330025005e000800900261a740be4013802600240678017000200dc0a3931f0146015c0d586db2d9601e40cd802f237d005e000846c802705340b480d309f6148c00480d5002631f40874013802605340f7818b0039004e0a6816901a613ec29186bb0012010c06a928922ba027c236801702fe3804050858523de25bc91c40098012063c08f80a30032000413e803100260124011804d170a25b455780f7165a56fc1a88b56809b013468f937706a203d4437404d81ee0e9cae990c92ade1e8c33b867321e221c42f0872f0d861ce2024c009002600be19b8ce28027004c08f8009031e00c4000827d00470a34065811f0d521a9431e90ba8027028c08f800900320cdc067801306a23434696839b237e4eda009c11f00120cdc06780310146004c1ae81b31a1a56ac33894868027002406780a3066e09d41b082c30026008c4fe93791425008e1cc91268027197c50740098002033c08f80d50146008c31c86430032002423e812701b6073c009800b00b200bc50789fd14264ddc1d08910805f04d453880ff0782328c2694013819e0064005800100260d2406a85c50c324ca403884170345004e0098b8516ba4ddc1cf8910802703dc0a29385219256fc3d186e50dce19cc4a490f110e21ce2005c0350016299cacd8a5080175c2407a87e08013047c05180230032190c00080cf0012002c009802f006a246419d4035936e26e461d89c4805f190c08f80cb0252042c6b589bf136e04bc4dc401381820202005c11f0046190c000801308ca105c004821d0016032c899400b823e008c32180010026119420b8009043a00bc0678031006a44cc348800b054e58f497b91d525f900d608f80230c8600040098465082e002410e802f0c7218f4067803101460ed4899869100165bdcb1e92f725f60e3c0108b8d296e49aa004c11f0002004c23284170146008c00c86430c7218f401881cf013206e42bd8009043644cc0118643023e000431c8031014600640e781b90c7a02642bd8009019e042c0fd8d6b227500be08f80010026119420b80a30046006432186390c7a033c01880d5001e5adc024912f009a2a240b286db005e1af40e780990af6002410d800b0b4639c47a98f0f1c1e42346ce905300be00d2017c643023e087400580510b4600ba024c0cf023e000400996b708ca105c20480a300460064321863d006205bc0c08189043a013c02980490015014e0298081057e01661a4834313f9014e1c5834918665c02027c04f0092014461980c080a302044db89b906820afa027d6b700a603a402786db241a0792027c2f9038602441328d608027008c31c863d0e52047c05180190c86) (q (ReplayFast.packedGroup 5 0x66400080090146001cbbf846d066e032c0058013003200744278016803b2c7496b4017819e03e4128801680335dfc33592970d45005e38f8004802711340008009019e000c0cc80072efe002c0398077041a11b40c780f900923f042fe84970cc20f1443e80868017033c07c805b08da45840678049050e02b421d8fce800f000c000819900e9000e05180030026001c000977f250e007a003c00b000e0cd400080cf007603e2005c013000e0cd4022800b024e000455484050016000c0038335012a002409380010e0605e440a866b0cc2004c24b804507f601740e580cf004a005cbdc96bb02d20ad405580270c4a1a9c00c82f7031a28da00cc0732305005e0058003000e049c00080172afe495c316824e802f002c0018007066a0254004812700021c0c0bc88150cd6083c0c980aa8017004c0038335008a033c201860100aa3772003c0030c76004c004800100324cac8b081271e76001c13491f502d2005c8e840078012000c31d801300324cac8b08f3b024e08f400e80cf0002008c10093bf01b61a440108c972226042c00584fd002e497cb3d86bf000e24443974021815a47d462f90f9288d006600e80190006033c004824d00561414143802101921dd402e809c80570074011c69700dd0086067850502a900760098001019e03e4941829f024e06340c9801701150066009800300120074010824924920062010c06308be10b41c28df2803b00740108def086a345a010c447085a345200ecdf71be210c468c40198026000c00080cf01f20024126824f25060a7c093818d0326159c00b801907c237c200cc42d0abd004e00082390079000e00080130472000c06780090026010401c80548027000c06780550026000c00080cf024e00640229533014e01ac036801d065200840c980230662113401a40239552101405586ff0c4a12ec12c4021819e0114053806d01f2008421d82b2804310bc1c28f770456400200ec019019e0114053806b0026000407c8b9501150066009800100e9004e00080cf00564e0c9188685252a35140cd40038006004c000938324624042009c0030002033c07c80090026049c00e922f0c3e188c30e84db031a01bc34b820121f2054c1538018803b002400080cf01f2000c0098127066a01140c681932a66029c26d80a9095201b43818aa9146e5e9c20291870dc6049c02e80cf00e6009400e8c7721fe24ac97e8a6903e25e4c51d401d8a323772009c00100260cd4022818d0326100c26d81db1552032c0c84013819e0004957922f001e0034543861f0c4618746a781a50fb2041400c81528007000406780f9001208e40208037008e) (ReplayFast.packedGroup 4 0x1406180cb02624cbc00580e9001a000c08f846d00020044014802c801b0344056400b8252000c32180a5023e065c07e40058012020400380050006028c50988b9299227ec68189d88013001c00280030c86047c052846d07c6049c54d8014800b001c0028409014600241d386e92efa220c862912323c64cfc50740098006001c321811f014a11b41f880810146001c00487350006190c08f80a508da0014000801f066e0d5c1e593fa800f1b8400380810006028c31a800b1426032c0988a0f09ee1eac0948d008017028c0408009874e4f348d5977d19ae260450789ef110a1afc4e681690f520e3c64096e8800f000c08f80a3024e001c509879d0b0d001e0018127023e001c4e283990f3a0d248778a2a800f000c093811f01461e748c8839c800b000c08f83b88007033c00080f90012000c00280a1000e033c34c9161264e0004bbf83e5012d002600180050142001c957800f019e0034083932725060004bbf83e501e638e2003c0050002000cbbf869d0f61001600080030142001494389a10065001626c80030036028402284030c0206642b580cc8007028c00080cf00060cdc0cc818f000e213cbbf846d001210749c1813b08364a5c4d0800d0d3e19ac9dd801d025a1aeca238005019e03e42268efa800b22ac00240098006))) (q (ReplayFast.packedGroup 3 0x13dc3648561102e52a4a94400ba9921cbc87b8abb0d7e061c59940018006028c00586e1074e158c1cf8b5d292a299c003800501ee0d8c1b281110002003c55d800d018e046c13b87950f361e6403f865521961f0c40e8061035a09cc5c2816f045e05cc366815106a2066a007c00301465254533800700ba047c335893510c62ccc36589e7068e2e1416c81511031002e00587952196001ca4d800480171b84005800d800e5064002400b80ba000c0518007000a047c0058abb293619ac3d181a7017a53dc2578b8508de466a005c00700130f6400240078002033c07c4005819e000c08f8007014a190c23680090102) (q (ReplayFast.packedGroup 2 0x1b8400380030186032c0988129000a028c00480c9001a091c57c40098006030c06581310252049c003800501462bdc5bc93ed09ee158444b88a715662d54595838f03d20d440f388988003000437080a3000e001408880092e462dfc0d387950f3e432c43d951528ba2bfc0058b5c801b069c3cc881d0f2a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37222 : (runProg 6 (evenMask 217) (s37222,get4 s37222 0) p37222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h39 h60 h62 h64 h76 h79 h80 h88 h103 h108 h120 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37222 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R Z7698 u108 108),(R u1 Z3 1)⟩,⟨Z959,Z4840,Z959,Z959⟩,⟨Z1760,Z6182,Z1760,Z1760⟩,⟨(R u113 Z2556 113),(R Z7017 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z147,Z3882,(R Z7801 u108 108),Z147⟩,⟨Z1140,Z5407,Z1140,Z1140⟩,⟨Z1931,(R (R Z6476 u24 24) u88 88),Z1931,Z1931⟩,⟨(R u120 Z2820 120),Z7209,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z329,Z4336,Z329,Z329⟩,⟨Z1362,Z5542,Z1362,Z1362⟩,⟨(R u109 Z2121 109),Z6660,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3047 u124 124),(R Z7379 u108 108),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u76 Z548 76),Z4536,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1495 93),Z5732,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),Z6850,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3399,Z7607,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,Z7721,(R u65 Z29 65)⟩,⟨Z989,Z4870,Z989,Z989⟩,⟨Z1815,Z6250,Z1815,Z1815⟩,⟨(R u113 Z2604 113),Z7082,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u76 Z185 76),Z4006,(R Z7830 u108 108),(R u76 Z185 76)⟩,⟨Z1193,Z5438,Z1193,Z1193⟩,⟨Z1966,(R Z6508 u108 108),Z1966,Z1966⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7249,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4387,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1400,Z5591,Z1400,Z1400⟩,⟨Z2182,Z6734,Z2182,Z2182⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7501 u24 24) u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4652,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u29 Z1566 29),Z5806,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2420 109),Z6890,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3460,(R (R Z7640 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R Z7748 u108 108),(R u65 Z63 65)⟩,⟨Z1024,Z5339,Z1024,Z1024⟩,⟨Z1832,Z6388,Z1832,Z1832⟩,⟨Z2670,(R (R Z7115 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u14 Z255 14),Z4031,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1304,Z5468,Z1304,Z1304⟩,⟨(R u39 Z1996 39),Z6564,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R Z7308 u24 24) u88 88),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R u1 Z415 1),Z4450,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u60 Z1420 60),Z5619,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2212 u47 47),(R (R Z6806 u24 24) u88 88),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3258,(R Z7521 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4793,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R Z6004 u108 108),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6964 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3512,(R (R (R Z7660 u24 24) u88 88) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3833,(R Z7775 u64 64),(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),Z5366,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1863,Z6436,Z1863,Z1863⟩,⟨(R u120 Z2763 120),Z7150,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z292,Z4290,Z292,Z292⟩,⟨Z1342,Z5515,Z1342,Z1342⟩,⟨Z2067,Z6606,Z2067,Z2067⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R (R Z7342 u24 24) u64 64) u88 88),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u76 Z489 76),Z4513,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1461 u124 124),Z5671,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u60 Z2245 60),(R (R Z6826 u24 24) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3327,(R (R Z7575 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z924,Z4816,Z924,Z924⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6070,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6991 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3614,(R (R Z7680 u24 24) u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R Z7705 u108 108),(R u1 Z15 1)⟩,⟨Z968,Z4848,Z968,Z968⟩,⟨Z1765,Z6192,Z1765,Z1765⟩,⟨Z2575,Z7024,Z2575,Z2575⟩⟩,⟨⟨(R Z163 u12 12),Z3911,Z7806,(R Z163 u12 12)⟩,⟨(R Z1145 u88 88),Z5420,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1940,(R (R Z6484 u24 24) u88 88),Z1940,Z1940⟩,⟨(R Z2839 u103 103),Z7221,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z349 u103 103),Z4350,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1374,Z5552,Z1374,Z1374⟩,⟨Z2136,Z6692,Z2136,Z2136⟩,⟨Z3051,Z7383,Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4556,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1499 93),Z5742,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),Z6860,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3418,(R Z7614 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z35,Z3729,(R Z7731 u64 64),Z35⟩,⟨Z997,Z4884,Z997,Z997⟩,⟨Z1820,(R Z6268 u108 108),Z1820,Z1820⟩,⟨(R u113 Z2614 113),Z7096,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,Z4013,Z7840,Z194⟩,⟨(R Z1198 u88 88),Z5445,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1971,Z6524,Z1971,Z1971⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7266,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z383,Z4402,Z383,Z383⟩,⟨Z1406,Z5598,Z1406,Z1406⟩,⟨(R Z2186 u108 108),Z6742,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7505 u24 24) u88 88) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z4676,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R u93 Z1580 93),Z5856,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z6911,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3465,(R (R Z7644 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,Z7754,(R u65 Z67 65)⟩,⟨Z1031,Z5343,Z1031,Z1031⟩,⟨Z1836,(R (R Z6404 u24 24) u88 88),Z1836,Z1836⟩,⟨(R u113 Z2708 113),Z7120,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z262 14),Z4258,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1311,Z5480,Z1311,Z1311⟩,⟨Z2030,Z6572,Z2030,Z2030⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R Z7320 u24 24) u88 88),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4469,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1431 60),Z5633,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2231,(R Z6811 u108 108),Z2231,Z2231⟩,⟨Z3263,(R Z7547 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4800,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1644 80),Z6020,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2511 113),(R (R Z6974 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3560,(R (R Z7665 u24 24) u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R Z7779 u108 108),(R u65 Z115 65)⟩,⟨Z1095,Z5373,Z1095,Z1095⟩,⟨(R Z1868 u108 108),(R (R Z6452 u24 24) u88 88),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2773 120),(R Z7155 u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4296,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1349,Z5522,Z1349,Z1349⟩,⟨(R u120 Z2072 120),Z6624,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u60 Z3005 60),Z7347,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u76 Z501 76),Z4519,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),Z5688,(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61)⟩,⟨Z2253,(R Z6832 u108 108),Z2253,Z2253⟩,⟨Z3335,Z7579,Z3335,Z3335⟩⟩,⟨⟨Z928,Z4821,Z928,Z928⟩,⟨Z1733,Z6078,Z1733,Z1733⟩,⟨(R u49 Z2528 49),Z6995,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3618,(R (R Z7685 u24 24) u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,Z7710,(R u65 Z21 65)⟩,⟨Z979,Z4853,Z979,Z979⟩,⟨(R u39 Z1783 39),Z6212,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2586 49),(R (R Z7041 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3990,(R Z7818 u108 108),(R Z167 u12 12)⟩,⟨Z1167,Z5425,Z1167,Z1167⟩,⟨(R Z1948 u46 46),(R (R (R Z6492 u24 24) u64 64) u88 88),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2871 120),(R (R Z7235 u24 24) u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z353,Z4369,Z353,Z353⟩,⟨Z1383,Z5567,Z1383,Z1383⟩,⟨Z2152,Z6720,Z2152,Z2152⟩,⟨(R u60 Z3060 60),(R (R Z7489 u24 24) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u76 Z599 76),Z4586,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1552 u78 78) u126 126),Z5756,(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R u109 Z2326 109),(R Z6866 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3427,Z7620,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,Z7736,(R u1 Z39 1)⟩,⟨Z1004,Z4897,Z1004,Z1004⟩,⟨Z1824,Z6286,Z1824,Z1824⟩,⟨Z2626,Z7103,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z226 65),Z4021,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),Z5454,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,Z6538,Z1975,Z1975⟩,⟨(R u113 Z2921 113),(R Z7274 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z390 80),Z4425,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1410,Z5603,Z1410,Z1410⟩,⟨Z2193,Z6793,Z2193,Z2193⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z7509 u24 24) u88 88),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4784,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1592 93),Z5986,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2471 80),Z6924,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3493,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,Z7763,(R u65 Z71 65)⟩,⟨(R Z1038 u88 88),Z5352,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1847,Z6412,Z1847,Z1847⟩,⟨(R u113 Z2720 113),(R Z7127 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4266,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1323,Z5494,Z1323,Z1323⟩,⟨(R u39 Z2035 39),Z6580,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u62 Z2965 62),Z7326,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z459,Z4475,Z459,Z459⟩,⟨(R u76 Z1442 76),Z5646,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2236 u108 108),(R Z6817 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7556 u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z894,Z4804,Z894,Z894⟩,⟨Z1659,Z6046,Z1659,Z1659⟩,⟨(R u113 Z2515 113),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3570,(R (R (R Z7669 u24 24) u88 88) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,Z7784,(R u65 Z125 65)⟩,⟨Z1114,Z5381,Z1114,Z1114⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6460 u24 24) u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2787,(R Z7171 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u15 Z302 15),Z4318,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1353,Z5527,Z1353,Z1353⟩,⟨(R u120 Z2076 120),(R Z6636 u108 108),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3037,Z7364,Z3037,Z3037⟩⟩,⟨⟨(R u15 Z524 15),Z4527,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1487 93),Z5710,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2264 u12 12),Z6839,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3351,Z7583,Z3351,Z3351⟩⟩,⟨⟨Z932,Z4828,Z932,Z932⟩,⟨Z1749,Z6096,Z1749,Z1749⟩,⟨(R u49 Z2532 49),(R Z7002 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3633,Z7689,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3706,(R Z7716 u108 108),(R u65 Z25 65)⟩,⟨Z984,Z4862,Z984,Z984⟩,⟨Z1811,Z6228,Z1811,Z1811⟩,⟨(R u49 Z2590 49),Z7050,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u76 Z178 76),Z4000,(R (R Z7822 u64 64) u108 108),(R u76 Z178 76)⟩,⟨Z1187,Z5433,Z1187,Z1187⟩,⟨Z1957,Z6500,Z1957,Z1957⟩,⟨(R u120 Z2878 120),(R Z7241 u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z366,Z4378,Z366,Z366⟩,⟨Z1391,Z5580,Z1391,Z1391⟩,⟨Z2170,(R Z6724 u108 108),Z2170,Z2170⟩,⟨(R u60 Z3067 60),Z7495,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4602,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5773,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2360 109),Z6872,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3454,(R (R Z7635 u24 24) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,Z7742,(R u1 Z43 1)⟩,⟨Z1017,Z5322,Z1017,Z1017⟩,⟨Z1828,(R (R Z6354 u24 24) u88 88),Z1828,Z1828⟩,⟨(R u120 Z2660 120),(R (R Z7109 u24 24) u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4026,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1287 93),Z5459,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1984 39),Z6546,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2934 113),Z7280,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4433,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1414,Z5611,Z1414,Z1414⟩,⟨Z2205,Z6800,Z2205,Z2205⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7516,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4788,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u30 30),Z5996,(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,⟨(R Z2482 u108 108),Z6956,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3500,(R (R Z7655 u24 24) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,Z7771,(R u1 Z90 1)⟩,⟨Z1042,Z5358,Z1042,Z1042⟩,⟨Z1854,(R Z6424 u108 108),Z1854,Z1854⟩,⟨(R u62 Z2743 62),Z7139,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z283,Z4278,Z283,Z283⟩,⟨(R Z1330 u30 30),Z5510,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2043,(R Z6598 u64 64),Z2043,Z2043⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7335 u24 24) u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u14 Z477 14),Z4494,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1450,Z5657,Z1450,Z1450⟩,⟨(R Z2240 u108 108),(R (R Z6821 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3320,(R (R Z7569 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z920,Z4812,Z920,Z920⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6060,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z6986,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3589,(R (R Z7675 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R Z7797 u108 108),(R u65 Z129 65)⟩,⟨Z1127,Z5389,Z1127,Z1127⟩,⟨(R u109 Z1917 109),(R (R (R Z6468 u24 24) u88 88) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u39 Z2807 39),Z7182,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u39 Z310 39),Z4328,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1357,Z5535,Z1357,Z1357⟩,⟨Z2107,(R Z6648 u108 108),Z2107,Z2107⟩,⟨Z3043,Z7375,Z3043,Z3043⟩⟩,⟨⟨(R u76 Z541 76),Z4531,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1491 93),Z5718,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),Z6845,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3359,Z7599,Z3359,Z3359⟩⟩,⟨⟨Z941,Z4833,Z941,Z941⟩,⟨Z1753,Z6126,Z1753,Z1753⟩,⟨(R u113 Z2552 113),Z7010,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3641,Z7694,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,Z7699,(R u1 Z5 1)⟩,⟨Z960,Z4842,Z960,Z960⟩,⟨Z1761,Z6184,Z1761,Z1761⟩,⟨(R u113 Z2557 113),(R Z7019 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z148,Z3883,(R (R Z7802 u64 64) u108 108),Z148⟩,⟨(R Z1142 u88 88),Z5411,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1934,(R (R Z6478 u24 24) u88 88),Z1934,Z1934⟩,⟨(R u120 Z2822 120),Z7216,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z332,Z4342,Z332,Z332⟩,⟨Z1368,Z5545,Z1368,Z1368⟩,⟨(R u109 Z2122 109),Z6664,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3048 u124 124),(R Z7380 u108 108),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z554,Z4550,Z554,Z554⟩,⟨(R u93 Z1496 93),Z5733,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),(R Z6855 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3412,Z7608,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R Z7722 u64 64),(R u65 Z30 65)⟩,⟨Z991,Z4871,Z991,Z991⟩,⟨(R Z1817 u103 103),Z6252,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z186,Z4007,(R (R Z7831 u64 64) u108 108),Z186⟩,⟨(R Z1195 u88 88),Z5442,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1967,Z6510,Z1967,Z1967⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7258 u108 108),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4393,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1401,Z5592,Z1401,Z1401⟩,⟨(R Z2183 u108 108),Z6735,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7502 u24 24) u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4654,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5810,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2435,Z6895,Z2435,Z2435⟩,⟨Z3462,(R (R Z7641 u24 24) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R Z7749 u108 108),(R u65 Z64 65)⟩,⟨Z1025,Z5340,Z1025,Z1025⟩,⟨Z1833,Z6392,Z1833,Z1833⟩,⟨(R u120 Z2673 120),(R (R Z7116 u24 24) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u14 Z256 14),Z4032,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1307,Z5472,Z1307,Z1307⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z6566 u64 64),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u62 Z2952 62),Z7311,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u1 Z420 1),Z4451,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 Z1422 60),Z5620,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2214 u47 47),Z6807,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3259,(R Z7532 u108 108),Z3259,Z3259⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4794,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1638 80),Z6006,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2508 113),Z6969,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3531,(R (R Z7661 u24 24) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R Z7776 u108 108),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),Z5367,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1865 u108 108),Z6440,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2764 120),(R Z7152 u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4292,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1344,Z5516,Z1344,Z1344⟩,⟨(R u120 Z2068 120),Z6608,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2999,Z7343,Z2999,Z2999⟩⟩,⟨⟨Z495,Z4515,Z495,Z495⟩,⟨(R u29 Z1473 29),Z5673,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2247,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2247,Z2247⟩,⟨Z3328,(R (R Z7576 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z925,Z4817,Z925,Z925⟩,⟨Z1712,Z6072,Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6992,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3615,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,Z7706,(R u1 Z18 1)⟩,⟨Z969,Z4849,Z969,Z969⟩,⟨(R u39 Z1770 39),Z6196,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2576 49),Z7025,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z164,Z3923,Z7815,Z164⟩,⟨Z1146,Z5421,Z1146,Z1146⟩,⟨Z1943,(R (R Z6486 u24 24) u88 88),Z1943,Z1943⟩,⟨(R u120 Z2867 120),Z7224,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4352,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1376,Z5553,Z1376,Z1376⟩,⟨Z2146,Z6704,Z2146,Z2146⟩,⟨(R u60 Z3054 60),Z7385,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z593 76),Z4564,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1527 93),Z5746,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2323 109),Z6861,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3420,(R Z7615 u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3732,Z7733,(R u1 Z36 1)⟩,⟨Z998,Z4888,Z998,Z998⟩,⟨Z1821,Z6272,Z1821,Z1821⟩,⟨(R u113 Z2615 113),Z7099,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4014,(R Z7841 u64 64),(R u1 Z195 1)⟩,⟨(R Z1199 u88 88),Z5447,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1972,Z6528,Z1972,Z1972⟩,⟨(R u49 Z2902 49),Z7269,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 Z384 80),Z4404,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1407,Z5599,Z1407,Z1407⟩,⟨Z2187,Z6746,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7506 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4690,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1581 93),Z5978,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z6915,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3467,(R (R (R Z7645 u24 24) u88 88) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,Z7756,(R u65 Z68 65)⟩,⟨Z1035,Z5345,Z1035,Z1035⟩,⟨Z1837,Z6406,Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R Z7121 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z263,Z4261,Z263,Z263⟩,⟨Z1317,Z5488,Z1317,Z1317⟩,⟨(R u39 Z2031 39),(R Z6574 u108 108),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7321,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4470,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1434 u12 12),Z5637,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2232,Z6812,Z2232,Z2232⟩,⟨(R u120 Z3298 120),(R Z7549 u108 108),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4801,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1648 80),Z6024,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2512 113),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3561,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R (R Z7781 u64 64) u108 108),(R u65 Z116 65)⟩,⟨Z1101,Z5375,Z1101,Z1101⟩,⟨(R Z1869 u108 108),(R (R Z6454 u24 24) u88 88),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2776 120),(R (R Z7157 u64 64) u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4310,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1350,Z5523,Z1350,Z1350⟩,⟨(R u120 Z2073 120),(R Z6628 u64 64),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u60 Z3006 60),Z7350,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z505,Z4520,Z505,Z505⟩,⟨(R u93 Z1484 93),Z5693,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2254 60),Z6833,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3337,Z7580,Z3337,Z3337⟩⟩,⟨⟨Z929,Z4825,Z929,Z929⟩,⟨Z1735,Z6080,Z1735,Z1735⟩,⟨(R u49 Z2529 49),Z6998,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3619,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R Z7712 u108 108),(R u65 Z22 65)⟩,⟨Z980,Z4858,Z980,Z980⟩,⟨Z1789,Z6216,Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z7044,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3992,(R Z7819 u108 108),(R u76 Z172 76)⟩,⟨(R Z1169 u24 24),Z5426,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1951,Z6494,Z1951,Z1951⟩,⟨(R u120 Z2872 120),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z354,Z4370,Z354,Z354⟩,⟨Z1384,Z5571,Z1384,Z1384⟩,⟨Z2156,Z6721,Z2156,Z2156⟩,⟨(R u60 Z3061 60),Z7490,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4595,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1553,Z5760,Z1553,Z1553⟩,⟨(R u109 Z2328 109),(R (R Z6868 u64 64) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3428,(R Z7622 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,Z7738,(R u1 Z40 1)⟩,⟨Z1005,Z5317,Z1005,Z1005⟩,⟨Z1825,Z6288,Z1825,Z1825⟩,⟨Z2628,(R Z7106 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),Z4022,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1278,Z5455,Z1278,Z1278⟩,⟨Z1976,Z6540,Z1976,Z1976⟩,⟨(R u113 Z2927 113),(R Z7275 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z392,Z4426,Z392,Z392⟩,⟨Z1411,Z5607,Z1411,Z1411⟩,⟨Z2197,(R (R Z6794 u24 24) u88 88),Z2197,Z2197⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R (R Z7510 u24 24) u88 88),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4785,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1594 93),Z5988,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2476 80),(R Z6925 u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3495,(R (R Z7652 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z87,Z3794,(R Z7767 u64 64),Z87⟩,⟨Z1039,Z5353,Z1039,Z1039⟩,⟨Z1848,Z6414,Z1848,Z1848⟩,⟨Z2731,Z7134,Z2731,Z2731⟩⟩,⟨⟨Z270,Z4269,Z270,Z270⟩,⟨Z1327,Z5498,Z1327,Z1327⟩,⟨(R u39 Z2037 39),Z6586,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2982,(R (R Z7332 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u14 Z465 14),Z4490,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1444,Z5653,Z1444,Z1444⟩,⟨(R Z2237 u108 108),(R (R Z6818 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3317,(R Z7565 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z906,Z4806,Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6054 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z6982,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3574,(R (R (R Z7670 u24 24) u88 88) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,Z7785,(R u65 Z126 65)⟩,⟨(R (R Z1116 u24 24) u30 30),Z5383,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6462 u24 24) u88 88),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u39 Z2801 39),(R (R Z7176 u24 24) u88 88),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u15 Z305 15),Z4322,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1354,Z5531,Z1354,Z1354⟩,⟨(R Z2078 u103 103),(R Z6638 u108 108),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3038,Z7367,Z3038,Z3038⟩⟩,⟨⟨(R u15 Z525 15),Z4528,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1488 93),Z5711,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),Z6840,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3352,Z7585,Z3352,Z3352⟩⟩,⟨⟨Z933,Z4829,Z933,Z933⟩,⟨Z1750,Z6118,Z1750,Z1750⟩,⟨(R u113 Z2549 113),Z7003,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3635,(R Z7690 u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,(R (R Z7717 u64 64) u108 108),(R u65 Z26 65)⟩,⟨Z985,Z4863,Z985,Z985⟩,⟨(R Z1812 u103 103),Z6244,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z7056 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z181 76),Z4001,(R Z7823 u108 108),(R u76 Z181 76)⟩,⟨Z1190,Z5434,Z1190,Z1190⟩,⟨Z1960,Z6502,Z1960,Z1960⟩,⟨(R u120 Z2880 120),Z7242,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4379,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1394,Z5587,Z1394,Z1394⟩,⟨Z2171,Z6725,Z2171,Z2171⟩,⟨(R u60 Z3068 60),Z7496,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4604,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1557 29),Z5774,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6873 u64 64),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3455,(R (R (R Z7636 u24 24) u88 88) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,Z7743,(R u1 Z44 1)⟩,⟨Z1018,Z5329,Z1018,Z1018⟩,⟨Z1829,(R (R Z6356 u24 24) u88 88),Z1829,Z1829⟩,⟨(R u120 Z2661 120),(R (R Z7110 u24 24) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z244,Z4028,Z244,Z244⟩,⟨(R u93 Z1292 93),Z5463,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1987 39),Z6548,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2939 113),Z7281,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z406,Z4442,Z406,Z406⟩,⟨Z1415,Z5612,Z1415,Z1415⟩,⟨Z2209,Z6801,Z2209,Z2209⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7517,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),Z4789,(R u80 (R (R Z827 u78 78) u79 79) 80),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),Z5998,(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2498 49),Z6957,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3503,(R (R Z7657 u24 24) u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,Z7772,(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),Z5362,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1856,Z6426,Z1856,Z1856⟩,⟨(R u62 Z2752 62),(R Z7144 u64 64),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z285,Z4280,Z285,Z285⟩,⟨(R Z1333 u30 30),Z5511,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2045,(R Z6600 u64 64),Z2045,Z2045⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R (R Z7336 u24 24) u88 88) u108 108),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u14 Z478 14),Z4496,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u76 Z1451 76),Z5658,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2241,(R (R (R Z6822 u24 24) u88 88) u108 108),Z2241,Z2241⟩,⟨Z3323,(R (R Z7570 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z921,Z4813,Z921,Z921⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6062,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z6987,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3591,(R (R Z7676 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R Z7798 u108 108),(R u65 Z130 65)⟩,⟨Z1128,Z5397,Z1128,Z1128⟩,⟨(R Z1920 u103 103),(R (R Z6470 u24 24) u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2815 120),Z7202,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4329,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1358,Z5536,Z1358,Z1358⟩,⟨(R u109 Z2110 109),(R (R Z6650 u64 64) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3044,(R Z7376 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u76 Z542 76),Z4533,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1492 93),Z5719,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),(R Z6847 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3372,Z7602,Z3372,Z3372⟩⟩,⟨⟨Z953,Z4837,Z953,Z953⟩,⟨Z1755,Z6138,Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z7014,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3642,Z7695,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3672,Z7702,(R u1 Z10 1)⟩,⟨Z962,Z4843,Z962,Z962⟩,⟨Z1762,(R (R Z6186 u24 24) u88 88),Z1762,Z1762⟩,⟨(R u113 Z2558 113),(R Z7020 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z160,Z3885,Z7804,Z160⟩,⟨(R Z1143 u88 88),Z5418,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1936,(R (R Z6480 u24 24) u88 88),Z1936,Z1936⟩,⟨Z2828,Z7218,Z2828,Z2828⟩⟩,⟨⟨(R Z347 u79 79),Z4344,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1369,Z5546,Z1369,Z1369⟩,⟨(R u109 Z2128 109),Z6668,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3049 u124 124),(R Z7381 u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z558,Z4551,Z558,Z558⟩,⟨(R u93 Z1497 93),Z5737,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),(R Z6856 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3413,(R Z7612 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,(R Z7726 u64 64),(R u65 Z32 65)⟩,⟨Z992,Z4875,Z992,Z992⟩,⟨Z1818,Z6260,Z1818,Z1818⟩,⟨(R u113 Z2612 113),Z7089,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u76 Z187 76),Z4010,(R (R Z7832 u64 64) u108 108),(R u76 Z187 76)⟩,⟨(R Z1196 u88 88),Z5443,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1968,Z6512,Z1968,Z1968⟩,⟨(R u120 (R Z2890 u88 88) 120),Z7259,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z380,Z4395,Z380,Z380⟩,⟨Z1403,Z5593,Z1403,Z1403⟩,⟨(R Z2184 u108 108),(R (R Z6736 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7503 u24 24) u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z4656,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u29 Z1568 29),Z5838,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R Z6905 u24 24) u88 88),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3463,(R (R (R Z7642 u24 24) u64 64) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R Z7751 u108 108),(R u65 Z65 65)⟩,⟨Z1029,Z5341,Z1029,Z1029⟩,⟨Z1834,Z6396,Z1834,Z1834⟩,⟨(R Z2678 u124 124),(R (R (R Z7117 u24 24) u64 64) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u14 Z258 14),Z4046,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1309,Z5474,Z1309,Z1309⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6568 u64 64),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u62 Z2953 62),(R Z7313 u108 108),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u1 Z421 1),Z4452,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u60 Z1426 60),Z5624,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2229,Z6809,Z2229,Z2229⟩,⟨Z3260,Z7533,Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4798,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1639,Z6008,Z1639,Z1639⟩,⟨(R u113 Z2509 113),(R (R Z6971 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3540,(R (R Z7662 u24 24) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3860,(R Z7777 u108 108),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),Z5368,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1866 u108 108),Z6444,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2770,(R Z7153 u108 108),Z2770,Z2770⟩⟩,⟨⟨(R Z295 u78 78),Z4293,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1347,Z5520,Z1347,Z1347⟩,⟨Z2069,Z6612,Z2069,Z2069⟩,⟨(R u60 Z3000 60),Z7345,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u76 Z499 76),Z4517,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1474 29),Z5675,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2248 60),Z6829,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3331,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3331,Z3331⟩⟩,⟨⟨Z926,Z4819,Z926,Z926⟩,⟨Z1723,(R Z6074 u108 108),Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z6993,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3616,(R (R Z7682 u24 24) u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,Z7707,(R u65 Z19 65)⟩,⟨Z970,Z4850,Z970,Z970⟩,⟨(R u39 Z1772 39),Z6204,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u49 Z2578 49),(R Z7026 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3955,(R Z7816 u64 64),(R Z165 u12 12)⟩,⟨(R Z1147 u88 88),Z5422,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1945 u46 46),(R (R Z6488 u24 24) u88 88),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2868 120),(R (R Z7227 u24 24) u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4365,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1380,Z5554,Z1380,Z1380⟩,⟨Z2150,(R Z6708 u64 64),Z2150,Z2150⟩,⟨(R u60 Z3055 60),Z7386,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4568,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1528 93),Z5754,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),(R Z6862 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3422,(R (R Z7617 u64 64) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R Z7734 u108 108),(R u1 Z37 1)⟩,⟨Z999,Z4889,Z999,Z999⟩,⟨Z1822,Z6278,Z1822,Z1822⟩,⟨(R u113 Z2616 113),(R Z7100 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4015,(R Z7842 u64 64),(R u1 Z207 1)⟩,⟨Z1200,Z5449,Z1200,Z1200⟩,⟨Z1973,Z6534,Z1973,Z1973⟩,⟨(R u49 Z2907 49),(R Z7272 u108 108),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z386,Z4418,Z386,Z386⟩,⟨Z1408,Z5601,Z1408,Z1408⟩,⟨(R Z2188 u108 108),Z6766,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R Z7507 u24 24) u88 88),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4706,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1583 93),(R (R Z5982 u24 24) u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6920 u24 24) u88 88),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3488,(R (R Z7646 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R Z7758 u64 64),(R u65 Z69 65)⟩,⟨(R Z1036 u88 88),Z5347,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1838,Z6408,Z1838,Z1838⟩,⟨(R u113 Z2714 113),Z7122,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z264 14),Z4262,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1321,Z5489,Z1321,Z1321⟩,⟨(R u39 Z2032 39),(R Z6576 u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u60 Z2962 60),Z7323,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4471,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1440,Z5638,Z1440,Z1440⟩,⟨Z2233,Z6813,Z2233,Z2233⟩,⟨(R u120 Z3299 120),Z7552,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4802,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1651 80),(R Z6028 u64 64),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2513 113),(R (R Z6979 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3564,(R (R (R Z7667 u24 24) u88 88) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,Z7782,(R u65 Z117 65)⟩,⟨Z1102,Z5376,Z1102,Z1102⟩,⟨(R Z1870 u108 108),(R (R Z6456 u24 24) u88 88),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2779,Z7160,Z2779,Z2779⟩⟩,⟨⟨(R Z299 u78 78),Z4314,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1351,Z5525,Z1351,Z1351⟩,⟨Z2074,(R Z6630 u108 108),Z2074,Z2074⟩,⟨(R u60 Z3009 60),Z7362,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4525,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1485 93),Z5701,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2256 60),Z6834,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3339,(R Z7581 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z930,Z4826,Z930,Z930⟩,⟨Z1736,Z6086,Z1736,Z1736⟩,⟨(R u49 Z2530 49),(R Z7000 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3620,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3697,(R Z7714 u108 108),(R u65 Z23 65)⟩,⟨Z981,Z4859,Z981,Z981⟩,⟨Z1799,Z6220,Z1799,Z1799⟩,⟨(R u49 Z2588 49),(R Z7046 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3994,(R Z7820 u108 108),(R u76 Z175 76)⟩,⟨(R Z1172 u24 24),Z5431,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1954,Z6496,Z1954,Z1954⟩,⟨(R u120 Z2874 120),Z7238,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z357,Z4374,Z357,Z357⟩,⟨Z1385,Z5572,Z1385,Z1385⟩,⟨(R Z2157 u46 46),Z6722,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u60 Z3062 60),Z7492,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4596,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1554 29),Z5768,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),Z6869,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3451,(R (R Z7633 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R Z7740 u64 64),(R u1 Z41 1)⟩,⟨Z1009,Z5318,Z1009,Z1009⟩,⟨Z1826,Z6350,Z1826,Z1826⟩,⟨(R u60 Z2648 60),(R (R Z7107 u24 24) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z232 65),Z4024,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),Z5457,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1981 39),(R Z6542 u108 108),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u113 Z2928 113),(R (R Z7277 u64 64) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z394 80),Z4428,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1412,Z5608,Z1412,Z1412⟩,⟨Z2198,Z6795,Z2198,Z2198⟩,⟨Z3211,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4786,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R Z1604 u79 79),Z5990,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u80 Z2477 80),Z6926,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3496,(R (R (R Z7653 u24 24) u88 88) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3799,(R Z7769 u108 108),Z88⟩,⟨(R Z1040 u88 88),Z5354,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1850,Z6416,Z1850,Z1850⟩,⟨Z2734,Z7137,Z2734,Z2734⟩⟩,⟨⟨Z276,Z4270,Z276,Z276⟩,⟨(R Z1328 u30 30),Z5502,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u39 Z2039 39),Z6588,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2992,(R (R Z7333 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u14 Z466 14),Z4492,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u76 Z1445 76),Z5654,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R Z2238 u108 108),(R (R Z6819 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3318,(R (R Z7567 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z907,Z4807,Z907,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6056 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z6984,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,(R (R (R Z7671 u24 24) u88 88) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R Z7786 u64 64),(R u65 Z127 65)⟩,⟨(R (R Z1117 u24 24) u30 30),Z5384,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨(R u109 Z1905 109),(R (R Z6464 u24 24) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u39 Z2803 39),Z7179,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u15 Z308 15),Z4325,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1355,Z5532,Z1355,Z1355⟩,⟨Z2083,(R Z6640 u108 108),Z2083,Z2083⟩,⟨Z3041,(R Z7370 u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u15 Z531 15),Z4529,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1489 93),Z5712,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),(R Z6841 u108 108),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61)⟩,⟨Z3355,Z7589,Z3355,Z3355⟩⟩,⟨⟨Z934,Z4831,Z934,Z934⟩,⟨Z1751,(R (R Z6122 u24 24) u88 88),Z1751,Z1751⟩,⟨(R u113 Z2550 113),Z7007,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3637,Z7692,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,Z7718,(R u65 Z27 65)⟩,⟨Z986,Z4867,Z986,Z986⟩,⟨(R Z1813 u103 103),(R (R Z6246 u24 24) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2602 113),Z7060,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z182 76),Z4002,(R Z7824 u108 108),(R u76 Z182 76)⟩,⟨Z1191,Z5436,Z1191,Z1191⟩,⟨Z1962,Z6504,Z1962,Z1962⟩,⟨(R u120 Z2883 120),Z7245,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4380,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1395,Z5588,Z1395,Z1395⟩,⟨Z2179,Z6729,Z2179,Z2179⟩,⟨(R u60 Z3072 60),Z7498,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4619,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z5782,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),(R Z6882 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3456,(R (R Z7637 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,Z7745,(R u1 Z45 1)⟩,⟨Z1019,Z5330,Z1019,Z1019⟩,⟨Z1830,Z6360,Z1830,Z1830⟩,⟨(R u120 Z2666 120),(R (R (R Z7111 u24 24) u88 88) u108 108),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z247,Z4029,Z247,Z247⟩,⟨(R u93 Z1293 93),Z5464,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1990 39),Z6556,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2942,(R Z7282 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u1 Z408 1),Z4444,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1417 60),Z5616,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2210 u47 47),Z6803,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3237 u47 47) u61 61),Z7519,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z830,Z4790,Z830,Z830⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z6000,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z6959 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3505,(R (R Z7658 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,Z7773,(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),Z5363,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1857,Z6428,Z1857,Z1857⟩,⟨(R u62 Z2754 62),(R Z7145 u108 108),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z286,Z4286,Z286,Z286⟩,⟨Z1335,Z5512,Z1335,Z1335⟩,⟨Z2048,(R Z6602 u108 108),Z2048,Z2048⟩,⟨(R Z2996 u124 124),(R (R Z7337 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z483 u12 12),Z4510,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1453 76),Z5662,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2243,(R (R Z6823 u24 24) u88 88),Z2243,Z2243⟩,⟨Z3325,(R (R (R Z7571 u24 24) u88 88) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z922,Z4814,Z922,Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6064,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z6989,Z2522,Z2522⟩,⟨Z3596,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z139,Z3880,(R Z7799 u108 108),Z139⟩,⟨Z1138,Z5398,Z1138,Z1138⟩,⟨Z1924,(R (R Z6472 u24 24) u88 88),Z1924,Z1924⟩,⟨(R u120 Z2817 120),(R (R Z7203 u24 24) u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4334,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1359,Z5537,Z1359,Z1359⟩,⟨(R u109 Z2115 109),(R (R Z6652 u64 64) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3045,(R Z7377 u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z546 76),Z4534,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1493 93),Z5720,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z6848,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3393,(R Z7605 u108 108),Z3393,Z3393⟩⟩,⟨⟨Z954,Z4838,Z954,Z954⟩,⟨Z1756,Z6148,Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R Z7015 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3644,(R Z7696 u64 64),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3675,(R Z7704 u64 64),(R u1 Z11 1)⟩,⟨Z967,Z4844,Z967,Z967⟩,⟨Z1763,Z6190,Z1763,Z1763⟩,⟨Z2574,(R (R Z7021 u64 64) u108 108),Z2574,Z2574⟩⟩,⟨⟨(R Z162 u12 12),Z3886,Z7805,(R Z162 u12 12)⟩,⟨(R Z1144 u88 88),Z5419,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1937,(R (R Z6482 u24 24) u88 88),Z1937,Z1937⟩,⟨Z2831,(R Z7220 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4346,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1370,Z5550,Z1370,Z1370⟩,⟨Z2133,Z6680,Z2133,Z2133⟩,⟨(R Z3050 u124 124),(R (R Z7382 u64 64) u108 108),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4552,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1498 93),Z5738,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),Z6857,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3417,(R Z7613 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,Z7730,(R u65 Z34 65)⟩,⟨Z993,Z4883,Z993,Z993⟩,⟨Z1819,(R Z6266 u108 108),Z1819,Z1819⟩,⟨(R u113 Z2613 113),(R (R Z7095 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z190,Z4012,(R Z7836 u64 64),Z190⟩,⟨(R Z1197 u88 88),Z5444,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1969,Z6516,Z1969,Z1969⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z7265 u108 108),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u80 Z381 80),Z4401,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1404,Z5597,Z1404,Z1404⟩,⟨(R Z2185 u108 108),Z6737,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7504 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z4671,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5846,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),(R Z6910 u108 108),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3464,(R (R Z7643 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R (R Z7753 u64 64) u108 108),(R u65 Z66 65)⟩,⟨Z1030,Z5342,Z1030,Z1030⟩,⟨Z1835,(R (R Z6402 u24 24) u88 88),Z1835,Z1835⟩,⟨(R u49 Z2682 49),Z7118,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z261 14),Z4254,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1310,Z5476,Z1310,Z1310⟩,⟨(R (R u39 Z2001 39) u47 47),Z6570,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u62 (R u60 Z2957 60) 62),Z7314,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4466,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1428 60),Z5632,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2230,Z6810,Z2230,Z2230⟩,⟨Z3261,(R Z7546 u108 108),Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4799,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1642 80),Z6016,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2510 113),(R (R Z6973 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3542,(R (R Z7664 u24 24) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R Z7778 u108 108),(R u1 Z104 1)⟩,⟨(R u93 Z1088 93),Z5372,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1867,(R (R Z6450 u24 24) u88 88),Z1867,Z1867⟩,⟨(R u120 Z2772 120),(R Z7154 u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z296,Z4294,Z296,Z296⟩,⟨Z1348,Z5521,Z1348,Z1348⟩,⟨(R u120 Z2070 120),Z6620,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u60 Z3004 60),(R Z7346 u108 108),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u76 Z500 76),Z4518,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1477 29),Z5679,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2250 60),Z6831,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3333,Z7578,Z3333,Z3333⟩⟩,⟨⟨Z927,Z4820,Z927,Z927⟩,⟨Z1725,(R Z6076 u108 108),Z1725,Z1725⟩,⟨(R u49 Z2527 49),(R Z6994 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3617,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,Z7709,(R u65 Z20 65)⟩,⟨Z971,Z4852,Z971,Z971⟩,⟨(R u39 Z1782 39),(R Z6208 u108 108),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2579 49),(R Z7035 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3986,(R Z7817 u64 64),(R Z166 u12 12)⟩,⟨Z1148,Z5424,Z1148,Z1148⟩,⟨(R Z1946 u46 46),(R (R (R Z6490 u24 24) u64 64) u88 88),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2869 120),(R (R Z7232 u24 24) u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4366,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1382,Z5566,Z1382,Z1382⟩,⟨Z2151,(R (R Z6719 u24 24) u88 88),Z2151,Z2151⟩,⟨(R u60 Z3056 60),(R Z7396 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4572,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1531 93),Z5755,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2325 109),(R Z6863 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3424,Z7619,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,Z7735,(R u1 Z38 1)⟩,⟨Z1003,Z4893,Z1003,Z1003⟩,⟨Z1823,Z6284,Z1823,Z1823⟩,⟨(R u113 Z2617 113),Z7101,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4016,(R Z7852 u64 64),(R u65 Z221 65)⟩,⟨Z1254,Z5453,Z1254,Z1254⟩,⟨Z1974,Z6536,Z1974,Z1974⟩,⟨(R Z2916 u61 61),(R Z7273 u108 108),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u80 Z388 80),Z4422,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1409,Z5602,Z1409,Z1409⟩,⟨Z2189,Z6770,Z2189,Z2189⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z7508 u24 24) u88 88),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4708,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1590 93),(R (R Z5984 u24 24) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2470 80),Z6923,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3489,(R (R Z7649 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R Z7762 u64 64),(R u65 Z70 65)⟩,⟨(R Z1037 u88 88),Z5351,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1845,Z6410,Z1845,Z1845⟩,⟨(R u113 Z2719 113),Z7125,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z265 14),Z4263,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1322,Z5493,Z1322,Z1322⟩,⟨(R u39 Z2034 39),Z6578,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u62 Z2964 62),(R Z7325 u108 108),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z455,Z4472,Z455,Z455⟩,⟨Z1441,Z5642,Z1441,Z1441⟩,⟨Z2235,Z6815,Z2235,Z2235⟩,⟨(R u120 Z3310 120),Z7554,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z883,Z4803,Z883,Z883⟩,⟨(R Z1654 u88 88),Z6036,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2514 113),(R (R Z6980 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,(R (R (R Z7668 u24 24) u88 88) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,Z7783,(R u65 Z118 65)⟩,⟨Z1105,Z5377,Z1105,Z1105⟩,⟨Z1871,(R (R Z6458 u24 24) u88 88),Z1871,Z1871⟩,⟨(R Z2785 u126 126),(R Z7162 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z300,Z4316,Z300,Z300⟩,⟨Z1352,Z5526,Z1352,Z1352⟩,⟨(R u120 Z2075 120),(R Z6632 u108 108),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3018,(R Z7363 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z512,Z4526,Z512,Z512⟩,⟨(R u93 Z1486 93),Z5708,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2259 60),(R Z6838 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3341,Z7582,Z3341,Z3341⟩⟩,⟨⟨Z931,Z4827,Z931,Z931⟩,⟨Z1737,Z6092,Z1737,Z1737⟩,⟨(R u49 Z2531 49),Z7001,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3632,Z7688,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3703,(R Z7715 u108 108),(R u65 Z24 65)⟩,⟨Z983,Z4861,Z983,Z983⟩,⟨Z1800,Z6224,Z1800,Z1800⟩,⟨(R u49 Z2589 49),Z7047,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3998,(R Z7821 u108 108),(R u76 Z176 76)⟩,⟨Z1186,Z5432,Z1186,Z1186⟩,⟨Z1956,Z6498,Z1956,Z1956⟩,⟨(R u120 Z2877 120),Z7240,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z360,Z4377,Z360,Z360⟩,⟨Z1388,Z5576,Z1388,Z1388⟩,⟨(R Z2159 u46 46),Z6723,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u60 Z3066 60),(R Z7494 u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u76 Z605 76),Z4600,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1555 29),Z5769,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z6871,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3452,(R (R Z7634 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R Z7741 u108 108),(R u1 Z42 1)⟩,⟨(R Z1014 u24 24),Z5320,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1827,Z6352,Z1827,Z1827⟩,⟨(R Z2651 u56 56),(R (R Z7108 u24 24) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),Z4025,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),Z5458,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1983 39),(R Z6544 u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2933 113),Z7278,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z397 80),Z4430,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1413,Z5610,Z1413,Z1413⟩,⟨Z2199,(R Z6799 u108 108),Z2199,Z2199⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7512,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4787,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1606,Z5992,Z1606,Z1606⟩,⟨(R u80 Z2481 80),(R (R Z6947 u24 24) u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3498,(R (R Z7654 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,Z7770,(R u1 Z89 1)⟩,⟨(R Z1041 u88 88),Z5356,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1851,(R Z6422 u108 108),Z1851,Z1851⟩,⟨(R u62 Z2742 62),(R Z7138 u108 108),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z277,Z4274,Z277,Z277⟩,⟨(R Z1329 u30 30),Z5509,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2041,Z6596,Z2041,Z2041⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7334 u24 24) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u14 Z476 14),Z4493,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u76 Z1447 76),Z5656,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R Z2239 u108 108),(R (R Z6820 u24 24) u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3319,(R (R Z7568 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z908,Z4808,Z908,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6058,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6985 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3585,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R Z7795 u64 64),(R u65 Z128 65)⟩,⟨(R (R Z1119 u24 24) u30 30),Z5385,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨(R u109 Z1906 109),(R (R (R Z6466 u24 24) u88 88) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u39 Z2804 39),(R Z7181 u108 108),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4326,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1356,Z5533,Z1356,Z1356⟩,⟨(R u45 Z2084 45),(R Z6644 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3042,Z7371,Z3042,Z3042⟩⟩,⟨⟨(R Z536 u12 12),Z4530,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1490 93),Z5716,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z6842,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3357,(R Z7598 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z936,Z4832,Z936,Z936⟩,⟨Z1752,(R (R Z6124 u24 24) u88 88),Z1752,Z1752⟩,⟨(R u113 Z2551 113),(R Z7009 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3639,Z7693,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,Z7720,(R u65 Z28 65)⟩,⟨Z988,Z4869,Z988,Z988⟩,⟨(R Z1814 u103 103),(R (R Z6248 u24 24) u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),(R Z7061 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z184 76),Z4005,(R (R Z7826 u64 64) u108 108),(R u76 Z184 76)⟩,⟨Z1192,Z5437,Z1192,Z1192⟩,⟨Z1963,(R Z6506 u108 108),Z1963,Z1963⟩,⟨(R u120 Z2887 120),(R Z7247 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4385,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1396,Z5589,Z1396,Z1396⟩,⟨Z2180,(R Z6730 u64 64),Z2180,Z2180⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7500 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4650,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5802,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2411 109),(R (R Z6889 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3458,(R (R Z7639 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R Z7747 u64 64),(R u65 Z62 65)⟩,⟨Z1023,Z5335,Z1023,Z1023⟩,⟨Z1831,Z6368,Z1831,Z1831⟩,⟨(R u120 Z2667 120),(R (R Z7112 u24 24) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u14 Z249 14),Z4030,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1299 93),Z5466,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1993 39),Z6560,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2946,(R Z7291 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z414 1),Z4446,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1418,Z5618,Z1418,Z1418⟩,⟨(R Z2211 u47 47),(R Z6805 u64 64),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3242,Z7520,Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4792,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R Z6002 u108 108),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),Z6963,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3506,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,Z7774,(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),Z5364,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,Z6434,Z1860,Z1860⟩,⟨(R Z2757 u56 56),Z7146,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z289,Z4288,Z289,Z289⟩,⟨Z1341,Z5514,Z1341,Z1341⟩,⟨(R Z2056 u56 56),(R Z6604 u108 108),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z2997 u126 126),(R (R Z7341 u24 24) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u76 Z488 76),Z4512,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u76 Z1456 76),Z5667,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2244,(R (R Z6825 u24 24) u88 88),Z2244,Z2244⟩,⟨Z3326,(R (R Z7572 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z923,Z4815,Z923,Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6066,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z6990,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3613,(R (R Z7679 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3881,(R Z7800 u108 108),Z141⟩,⟨Z1139,Z5403,Z1139,Z1139⟩,⟨Z1930,(R (R Z6474 u24 24) u88 88),Z1930,Z1930⟩,⟨(R u120 Z2818 120),(R Z7208 u108 108),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4335,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1360,Z5541,Z1360,Z1360⟩,⟨(R u109 Z2116 109),Z6656,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3046 u124 124),(R Z7378 u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u76 Z547 76),Z4535,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1494 93),Z5724,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),(R Z6849 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3395,Z7606,Z3395,Z3395⟩⟩,⟨⟨Z958,Z4839,Z958,Z958⟩,⟨Z1759,Z6180,Z1759,Z1759⟩,⟨(R u113 Z2555 113),(R Z7016 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3647,Z7697,Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37222 ok37222)
