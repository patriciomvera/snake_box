import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s37651 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 1153035867104346182) (lf 57349)) (node (lf 385069) (lf 1117009266760155220) (lf 385069) (lf 385069)) (node (lf 53331750412365) (lf 819754093462863924) (lf 53331750412365) (lf 53331750412365)) (node (lf 66528305913909) (lf 882795697320525860) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1006739467) (lf 4496818206) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651826838) (lf 98962489376798) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120885333) (lf 918844280247222336) (lf 8120885333) (lf 8120885333)) (node (lf 8121147509) (lf 140750642962500) (lf 8121147509) (lf 8121147509))) (node (node (lf 30238650327059) (lf 918841538044854318) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228243487) (lf 810742495222071340) (lf 4228243487) (lf 4228243487)) (node (lf 7852597349) (lf 1135023662652096590) (lf 7852597349) (lf 7852597349)) (node (lf 9408965512754617893054) (lf 140746883694600) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15503581351) (lf 116553870213155) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874309) (lf 7527082325669036064814) (lf 57729796874309) (lf 57729796874309)) (node (lf 8389501035) (lf 936833944040112140) (lf 8389501035) (lf 8389501035)) (node (lf 3260711) (lf 1153030366190682132) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597575) (lf 3391851) (lf 1597575) (lf 1597575)) (node (lf 1482805) (lf 1144031961552699459) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 7896107282434980642868) (lf 14295916691) (lf 14295916691)) (node (lf 136905641205973) (lf 1130504672680280102) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13758472325) (lf 136350381572126) (lf 13758472325) (lf 13758472325)) (node (lf 1515701) (lf 116553870213150) (lf 1515701) (lf 1515701)) (node (lf 2056413) (lf 117653516173376) (lf 2056413) (lf 2056413)) (node (lf 141303956283625) (lf 140750777180230) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 963870385950048390) (lf 98966985769012) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1663171) (lf 9150404810258172526636) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 9372081014206750490710) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 1062940778772611080) (lf 3350935) (lf 3350935))) (node (node (lf 15570763940) (lf 138546787147840) (lf 15570763940) (lf 15570763940)) (node (lf 127556839325892) (lf 9297978763947629002798) (lf 127556839325892) (lf 127556839325892)) (node (lf 1067481769849749676) (lf 828747553117241358) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3178809) (lf 1153022670682914852) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 134702591025301) (lf 1144052856904466556) (lf 134702591025301) (lf 134702591025301)) (node (lf 117112149942421) (lf 9372062981116543303732) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528440148023) (lf 1130538757541249062) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 95667109314694) (lf 918828892922937388) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564843) (lf 1135019264605519902) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 139646433230912) (lf 17114587351) (lf 17114587351)) (node (lf 2056435) (lf 1130534363923857512) (lf 2056435) (lf 2056435))) (node (node (lf 1335331) (lf 1144013269854871604) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 9150485875051465343020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577798375) (lf 138001057775624) (lf 16577798375) (lf 16577798375)) (node (lf 3211535) (lf 1098987168514752520) (lf 3211535) (lf 3211535))) (node (node (lf 7315234829) (lf 1135017065582231619) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162573) (lf 9298059828740921819182) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144045712696983726) (lf 828747553519894548) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3178821) (lf 1153051257985663012) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764917767) (lf 3506559) (lf 4764917767) (lf 4764917767)) (node (lf 65424633159703) (lf 95661806960670) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003847) (lf 9298059833138968330294) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775440055) (lf 140749837393976) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1220629) (lf 1116987273641484332) (lf 1220629) (lf 1220629)) (node (lf 499765) (lf 139646433230878) (lf 499765) (lf 499765)) (node (lf 1925349) (lf 9371909869724328706120) (lf 1925349) (lf 1925349)) (node (lf 9335178535360133824700) (lf 140753327317100) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11611185285) (lf 1116992774085738550) (lf 11611185285) (lf 11611185285)) (node (lf 1035945575462789314) (lf 954857685445673004) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257865) (lf 134150821412872) (lf 15638257865) (lf 15638257865)) (node (lf 3522845) (lf 1153012773467504652) (lf 3522845) (lf 3522845))) (node (node (lf 3154436111) (lf 1135019264605519939) (lf 3154436111) (lf 3154436111)) (node (lf 8117504253868195217548) (lf 9150539919346505515054) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986913395) (lf 1130504671606538262) (lf 7986913395) (lf 7986913395)) (node (lf 3359055) (lf 9076897063737167347768) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 90119) (lf 3490145) (lf 1153055658313941062) (lf 90119)) (node (lf 1466419) (lf 1135023662652096579) (lf 1466419) (lf 1466419)) (node (lf 6510223439) (lf 9371765743541136310324) (lf 6510223439) (lf 6510223439)) (node (lf 112434528969722038816768052) (lf 936838892849070116) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13624270987) (lf 112155286855710) (lf 13624270987) (lf 13624270987)) (node (lf 66524279136309) (lf 100059853537310) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510256201) (lf 109957605818432) (lf 6510256201) (lf 6510256201)) (node (lf 8121147449) (lf 1130517868967493702) (lf 8121147449) (lf 8121147449))) (node (node (lf 47830836371463) (lf 107214061436974) (lf 47830836371463) (lf 47830836371463)) (node (lf 17114325175) (lf 7822230229749414133804) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 139646433230926) (lf 7315693637) (lf 7315693637)) (node (lf 17249059068) (lf 140747017928712) (lf 17249059068) (lf 17249059068))) (node (node (lf 100617059360903) (lf 117658683621440) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 810743596881182766) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389500973) (lf 1071941932861472780) (lf 8389500973) (lf 8389500973)) (node (lf 3244331) (lf 1153055654958497812) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64325255864357) (lf 138549404860512) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929188018558074372242) (lf 9371846808334429126708) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461493) (lf 1130512369261789222) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171471) (lf 138546787147806) (lf 1171471) (lf 1171471)) (node (lf 516157) (lf 138546787123230) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 139646433083456) (lf 2056415) (lf 2056415)) (node (lf 1153058410315284712) (lf 1130531063778312272) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1515669) (lf 918841538447507508) (lf 1515669) (lf 1515669)) (node (lf 55531042021381) (lf 918828887084367916) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 10402881544) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 140749836845064) (lf 3547567) (lf 3547567))) (node (node (lf 90068884478223274941366282) (lf 139651063988288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302231115) (lf 95662746632238) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 1044920335231418382) (lf 1957999) (lf 1957999)) (node (lf 3359035) (lf 9002893903664964468772) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (node (lf 9002857885867424759972) (lf 94562295316510) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 100060793143350) (lf 134704470204565) (lf 134704470204565)) (node (lf 113039213253971786519593046) (lf 882806692436803640) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1712269) (lf 954857684640038947) (lf 1712269) (lf 1712269)) (node (lf 1466523) (lf 6443089950) (lf 1466523) (lf 1466523)) (node (lf 942181) (lf 918844280381472840) (lf 942181) (lf 942181)) (node (lf 1711436586065756220) (lf 1108013059937321064) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 417827) (lf 107214598045750) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 7822338316140471222316) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 108862053597192) (lf 16040911047) (lf 16040911047)) (node (lf 3195157) (lf 1098992666072973320) (lf 3195157) (lf 3195157))) (node (node (lf 130304812884133) (lf 1144024269602144328) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124496039062568972) (lf 7896125293534955274286) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1144045712696983726) (lf 936833944576983060) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3342661) (lf 7674728331454972461094) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355835527) (lf 94560953065502) (lf 13355835527) (lf 13355835527)) (node (lf 101717107859607) (lf 954858784151683102) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 100062001217590) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323415) (lf 936856485035114564) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5704425477) (lf 810743593928343587) (lf 5704425477) (lf 5704425477)) (node (lf 1024061) (lf 6641611587432091074604) (lf 1024061) (lf 1024061)) (node (lf 1925351) (lf 9372062992111659581512) (lf 1925351) (lf 1925351)) (node (lf 1720444884832075838) (lf 1130537662861443182) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 15369281669) (lf 1135007169977540662) (lf 15369281669) (lf 15369281669)) (node (lf 1035945575395639430) (lf 963864884700430380) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712016073) (lf 17181138952) (lf 16712016073) (lf 16712016073)) (node (lf 3473695) (lf 1153055654421626892) (lf 3473695) (lf 3473695))) (node (node (lf 34637770711055) (lf 117653516173379) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898083468) (lf 9150548926545760272430) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662547) (lf 1130512368188047382) (lf 16443662547) (lf 16443662547)) (node (lf 3342675) (lf 8707755023276515573828) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 548875) (lf 3195235) (lf 1153055658985029712) (lf 548875)) (node (lf 92487031301390908245950482) (lf 117658683703382) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510223433) (lf 954862082686713908) (lf 6510223433) (lf 6510223433)) (node (lf 136905641320661) (lf 1062939682415673380) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5167489035) (lf 116553870237726) (lf 5167489035) (lf 5167489035)) (node (lf 1405189058732695606) (lf 954863182198259742) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1549304248956272724) (lf 112155421147200) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121032761) (lf 1130533262130511942) (lf 8121032761) (lf 8121032761))) (node (node (lf 10256777044239291965458) (lf 1135002771930857507) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1441187619047702584) (lf 9297969755648862617644) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 1117009263874277460) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 882795691481792520) (lf 3187075) (lf 3187075))) (node (node (lf 12416508069) (lf 10939531328) (lf 12416508069) (lf 12416508069)) (node (lf 7047028745) (lf 819750793988456494) (lf 7047028745) (lf 7047028745)) (node (lf 139104127639725) (lf 1107970729880502284) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309875) (lf 1153029266813255702) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483101701) (lf 3228021) (lf 2483101701) (lf 2483101701)) (node (lf 93089501971846011145191444) (lf 139651063988320) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 46734814781461) (lf 1116991671688085556) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513076) (lf 1130531060959739942) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 25840603750407) (lf 783720896249823267) (lf 25840603750407) (lf 25840603750407)) (node (lf 417835) (lf 109957605818398) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 1135023662652096576) (lf 1728667) (lf 1728667)) (node (lf 1153058410315186360) (lf 1130537660848177232) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 156134677839884) (lf 98962489376803) (lf 156134677839884) (lf 156134677839884)) (node (lf 97926681115941660810297348) (lf 94564442964012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 85221546491912) (lf 7047274535) (lf 7047274535)) (node (lf 3227913) (lf 1062957271447273480) (lf 3227913) (lf 3227913))) (node (node (lf 11745452171) (lf 954873077803057219) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 1116988373153087534) (lf 15772262603) (lf 15772262603)) (node (lf 8523735087) (lf 1130534357884059662) (lf 8523735087) (lf 8523735087)) (node (lf 3350935) (lf 1153030367264423972) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3473789) (lf 1006706695) (lf 1006706695)) (node (lf 9002857885867424645268) (lf 954857684640038942) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098995421161226388) (lf 1116992771199598646) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113039213249465437307715638) (lf 936849887965347896) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 3422724115) (lf 963864889196724268) (lf 3422724115) (lf 3422724115)) (node (lf 2056347) (lf 116554675683358) (lf 2056347) (lf 2056347)) (node (lf 843843) (lf 109957605867592) (lf 843843) (lf 843843)) (node (lf 141304224719037) (lf 140754334580840) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1466531) (lf 954863182198366262) (lf 1466531) (lf 1466531)) (node (lf 98531217821735768226848834) (lf 9371864818334892130348) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15503777959) (lf 138002668584968) (lf 15503777959) (lf 15503777959)) (node (lf 3211543) (lf 1108015258624950280) (lf 3211543) (lf 3211543))) (node (node (lf 1062952877763674276) (lf 963882483530252364) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 112713566560397) (lf 9371864819434403758126) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449944145) (lf 1071941933398343700) (lf 7449944145) (lf 7449944145)) (node (lf 3260743) (lf 9076861025044543668262) (lf 3260743) (lf 3260743)))) (node (node (node (lf 891803995751956615) (lf 95662008287262) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 135801968418983) (lf 1135002771930857502) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951430) (lf 9150548930943806783542) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372063017957968363734) (lf 1130533261996294212) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14295408787) (lf 95668450885678) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 7527055302971760164908) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 1135019264605536332) (lf 1990891) (lf 1990891)) (node (lf 141304358953151) (lf 140754334629998) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8412526040113556504708) (lf 109964249595968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 1116987273641721900) (lf 57729259987013) (lf 57729259987013)) (node (lf 109412288176133265261412394) (lf 698139315498287116) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3195173) (lf 8707745986390446866446) (lf 3195173) (lf 3195173))) (node (node (lf 131403384938639) (lf 138546787237923) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556295) (lf 1135002771931267118) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 1062934734277804054) (lf 16309182643) (lf 16309182643)) (node (lf 3211609) (lf 1153030369411907652) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 9076897092324469669996) (lf 1335429)) (node (lf 12282388627) (lf 1117010368419266646) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 1135006070465888308) (lf 5839167571) (lf 5839167571)) (node (lf 134706483601589) (lf 140748495478820) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9887797121270128132100) (lf 117660831105054) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 136901614297269) (lf 1144014369366392862) (lf 136901614297269) (lf 136901614297269)) (node (lf 190223699558474) (lf 1117004865827602496) (lf 190223699558474) (lf 190223699558474)) (node (lf 136905775554745) (lf 1130537660177088582) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642899) (lf 1144021519413788718) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 7527091331768779194412) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 9372081013107238862932) (lf 15638241477) (lf 15638241477)) (node (lf 3260675) (lf 140748494503944) (lf 3260675) (lf 3260675))) (node (node (lf 12349391012) (lf 136350381572160) (lf 12349391012) (lf 12349391012)) (node (lf 128107132035269) (lf 7822239238048180518958) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307497500845) (lf 698139315632504846) (lf 130307497500845) (lf 130307497500845)) (node (lf 3522869) (lf 1153051257046138902) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 134702322573477) (lf 1144050653250650179) (lf 134702322573477) (lf 134702322573477)) (node (lf 7852433429) (lf 1116991671688233012) (lf 7852433429) (lf 7852433429)) (node (lf 9298276040562678857908) (lf 1130534359494672422) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 9961448981879698046982) (lf 94562295316515) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1548459) (lf 112155421147166) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 1135024762163740736) (lf 14832804045) (lf 14832804045)) (node (lf 1007731) (lf 140754334384208) (lf 1007731) (lf 1007731))) (node (node (lf 157232243326990) (lf 1116991674574110772) (lf 157232243326990) (lf 157232243326990)) (node (lf 125908377215173) (lf 7527172396562072010796) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798663) (lf 90170355646472) (lf 7986798663) (lf 7986798663)) (node (lf 3178765) (lf 140750642249736) (lf 3178765) (lf 3178765))) (node (node (lf 3020251149) (lf 109964249792584) (lf 3020251149) (lf 3020251149)) (node (lf 1679437) (lf 900815588220796974) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 140754333843470) (lf 69826438094895) (lf 69826438094895)) (node (lf 3473729) (lf 9002947946860493013028) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1543626759) (lf 3383707) (lf 1543626759) (lf 1543626759)) (node (lf 31339772698647) (lf 1135001672419213342) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839151175) (lf 900819986267308086) (lf 5839151175) (lf 5839151175)) (node (lf 140204444672231) (lf 1130534360702631992) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10134659219) (lf 94564442988588) (lf 10134659219) (lf 10134659219)) (node (lf 4362575917) (lf 117654187327518) (lf 4362575917) (lf 4362575917)) (node (lf 942147) (lf 7896161336625625464904) (lf 942147) (lf 942147)) (node (lf 9445872513900345131228) (lf 1130537662727225452) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10773348923200854310916) (lf 100066497658934) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768159698950) (lf 1116987273641574444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032777) (lf 129752774836232) (lf 8121032777) (lf 8121032777)) (node (lf 3391773) (lf 140753863868424) (lf 3391773) (lf 3391773))) (node (node (lf 1062952877763625100) (lf 112163273048140) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323533) (lf 1116988373153202222) (lf 130306155323533) (lf 130306155323533)) (node (lf 893009) (lf 140754333892628) (lf 893009) (lf 893009)) (node (lf 3391821) (lf 1153035866164822072) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1188989884648439812) (lf 100066497314846) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7010591510958326464662) (lf 900818886352863262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553853078) (lf 1144014369366736950) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372063017957162926262) (lf 1130537660042870852) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14295670933) (lf 900815593925050414) (lf 14295670933) (lf 14295670933)) (node (lf 8523358271) (lf 783720899605282860) (lf 8523358271) (lf 8523358271)) (node (lf 1990819) (lf 1117004865827766348) (lf 1990819) (lf 1990819)) (node (lf 9445881521099734106334) (lf 140754334679156) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10847144907794593103878) (lf 5235015715) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047028807) (lf 9372062976718496792620) (lf 7047028807) (lf 7047028807)) (node (lf 16040943819) (lf 1130494775330652172) (lf 16040943819) (lf 16040943819)) (node (lf 3326245) (lf 7674584206371291693076) (lf 3326245) (lf 3326245))) (node (node (lf 1071961176664260750) (lf 963886881576763476) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12322785372643846045710) (lf 9372080992216517935150) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 66528306159701) (lf 140747891458070) (lf 66528306159701) (lf 66528306159701)) (node (lf 3391835) (lf 1153035866970128452) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 9076861042636729712710) (lf 90117)) (node (lf 532527) (lf 1117009263874179139) (lf 532527) (lf 532527)) (node (lf 5436465229) (lf 7822239241346715402292) (lf 5436465229) (lf 5436465229)) (node (lf 68727329169461) (lf 891802896575283236) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2885787659) (lf 13086752798) (lf 2885787659) (lf 2885787659)) (node (lf 9076653868811560468630) (lf 1116991671687872542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510272585) (lf 109956397858880) (lf 6510272585) (lf 6510272585)) (node (lf 66528440393785) (lf 140750642700356) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 47830836371475) (lf 107214061289518) (lf 47830836371475) (lf 47830836371475)) (node (lf 8523341871) (lf 7379508371979579588652) (lf 8523341871) (lf 8523341871)) (node (lf 7047258181) (lf 117654187327566) (lf 7047258181) (lf 7047258181)) (node (lf 141304359002361) (lf 738668406630367240) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 12282290311) (lf 116559171977280) (lf 12282290311) (lf 12282290311)) (node (lf 44535120437257) (lf 810743595673223214) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478797) (lf 1044920335097200652) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309863) (lf 1153035863748902932) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 29140480991253) (lf 136350381572192) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309215443) (lf 900818887963639860) (lf 16309215443) (lf 16309215443)) (node (lf 136905641205941) (lf 882796796832153638) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13758734477) (lf 136347495456798) (lf 13758734477) (lf 13758734477)) (node (lf 16711622837) (lf 117653516058654) (lf 16711622837) (lf 16711622837)) (node (lf 1810587) (lf 6443089984) (lf 1810587) (lf 1810587)) (node (lf 141303956283577) (lf 140750776918086) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1237141) (lf 98960543318068) (lf 1237141) (lf 1237141)) (node (lf 1728707) (lf 9297978762848117375020) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 1135043453861691488) (lf 16443547845) (lf 16443547845)) (node (lf 3449251) (lf 140748628738056) (lf 3449251) (lf 3449251))) (node (node (lf 1400875) (lf 138551552344128) (lf 1400875) (lf 1400875)) (node (lf 127557309112518) (lf 9371765740242601426990) (lf 127557309112518) (lf 127557309112518)) (node (lf 1135037413930401964) (lf 882790748645785614) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3211577) (lf 7305793448880598712356) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 134702859460757) (lf 783720896249823262) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007206597) (lf 9372080995515052818484) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975260727) (lf 140748629696550) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1171597) (lf 918841537910636588) (lf 1171597) (lf 1171597)) (node (lf 1564827) (lf 1144026463994478622) (lf 1564827) (lf 1564827)) (node (lf 17047478486) (lf 1135043453861691456) (lf 17047478486) (lf 17047478486)) (node (lf 2056427) (lf 1099005862830047336) (lf 2056427) (lf 2056427))) (node (node (lf 303139) (lf 1144021519816441908) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 9298059827641410191404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 107762541953032) (lf 15638257863) (lf 15638257863)) (node (lf 3244303) (lf 1107994367903711240) (lf 3244303) (lf 3244303))) (node (node (lf 59926403915789) (lf 1135017070347386952) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 9371846805035894243374) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 882790749048438804) (lf 131407344877742) (lf 131407344877742)) (node (lf 3195205) (lf 1153056755543883812) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407855654) (lf 900815587817930782) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 47834326425623) (lf 9371846809433940754486) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775308983) (lf 140754334187576) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3556941843) (lf 1135001675037114412) (lf 3556941843) (lf 3556941843)) (node (lf 8389107765) (lf 1135043453861691422) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 1117002666804510792) (lf 1990885) (lf 1990885)) (node (lf 2089087) (lf 140753327054956) (lf 2089087) (lf 2089087))) (node (node (lf 15369347237) (lf 1116992771199623222) (lf 15369347237) (lf 15369347237)) (node (lf 963880284776317062) (lf 9150539918246993887276) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835899593) (lf 138005084798984) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359007) (lf 1153022669072302092) (lf 3359007) (lf 3359007))) (node (node (lf 7449468967) (lf 1144026463994478659) (lf 7449468967) (lf 7449468967)) (node (lf 8707800064226900869260) (lf 9298113871936450363438) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852679251) (lf 882790749182656534) (lf 7852679251) (lf 7852679251)) (node (lf 3457359) (lf 1153055657374416952) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 8781695128555888640080) (lf 155655)) (node (lf 3691421747) (lf 1135023667417153620) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 900818886352961588) (lf 53331750395977) (lf 53331750395977)) (node (lf 112434676543674628493180980) (lf 936838890701586468) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7453250302387237781643) (lf 5235040286) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524816023607) (lf 900819985864507422) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120967253) (lf 1117002666804314176) (lf 8120967253) (lf 8120967253)) (node (lf 8121131113) (lf 1044943975603830854) (lf 8121131113) (lf 8121131113))) (node (node (lf 47832447049751) (lf 1116988376039227438) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325167) (lf 7896017206044386557996) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 1135043453861691470) (lf 7315693605) (lf 7315693605)) (node (lf 17249059064) (lf 140747420631048) (lf 17249059064) (lf 17249059064))) (node (node (lf 127005875364007) (lf 117653516083264) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047094345) (lf 9150395804158429397038) (lf 7047094345) (lf 7047094345)) (node (lf 7315497005) (lf 1130534357749841932) (lf 7315497005) (lf 7315497005)) (node (lf 3359023) (lf 7674584207470803320854) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 64325255864341) (lf 138546787385411) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 918833286473154612) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 936839992360697894) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 25840603750411) (lf 138551552344094) (lf 25840603750411) (lf 25840603750411)) (node (lf 499763) (lf 139646432968734) (lf 499763) (lf 499763)) (node (lf 1826971) (lf 963886874261880896) (lf 1826971) (lf 1826971)) (node (lf 9445854497302812360888) (lf 1062963871671484496) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12349259924) (lf 98961281540148) (lf 12349259924) (lf 12349259924)) (node (lf 97926681115943860034904130) (lf 94563235004460) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449944167) (lf 90170356359204) (lf 7449944167) (lf 7449944167)) (node (lf 3383707) (lf 891820483057057800) (lf 3383707) (lf 3383707))) (node (node (lf 11745468587) (lf 918844280247222307) (lf 11745468587) (lf 11745468587)) (node (lf 7181279307) (lf 954858784151830574) (lf 7181279307) (lf 7181279307)) (node (lf 8523735147) (lf 1130531059349127182) (lf 8523735147) (lf 8523735147)) (node (lf 3391803) (lf 9076680879959936892964) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 9002857885867424759956) (lf 900814488306286622) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364932) (lf 954863182198341686) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113039213253971786519593014) (lf 1130511270958104632) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 13959807116) (lf 954857689941966892) (lf 13959807116) (lf 13959807116)) (node (lf 2056371) (lf 136347495546910) (lf 2056371) (lf 2056371)) (node (lf 827459) (lf 9150503904843137646664) (lf 827459) (lf 827459)) (node (lf 1711436586065690684) (lf 1130538761970434152) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1351843) (lf 900819991971561526) (lf 1351843) (lf 1351843)) (node (lf 47834058006599) (lf 918828888426643500) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 108859906113544) (lf 16040911015) (lf 16040911015)) (node (lf 3277077) (lf 140751447654408) (lf 3277077) (lf 3277077))) (node (node (lf 130303739076749) (lf 112163272900684) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124497688531337228) (lf 918829987938271278) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449976937) (lf 1044920335634071572) (lf 7449976937) (lf 7449976937)) (node (lf 3162439) (lf 1153029267886997542) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208417415) (lf 94568939094046) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669479) (lf 963865983540641822) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 1116992771199713334) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310323383) (lf 1044942876092203076) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5704687637) (lf 878300895061114926) (lf 5704687637) (lf 5704687637)) (node (lf 12685058221) (lf 6715398563727063498796) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 9372081006510169096264) (lf 1990887) (lf 1990887)) (node (lf 14093884496544902529086) (lf 1108016360619688046) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99517413499013) (lf 1135014320695902262) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 9150548925446248644652) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 17180876808) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490079) (lf 7674584203072756809742) (lf 3490079) (lf 3490079))) (node (node (lf 61026049777679) (lf 6443089987) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806791) (lf 9298122879135705120814) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443662515) (lf 936833944711200790) (lf 16443662515) (lf 16443662515)) (node (lf 3391829) (lf 8781541999571487998020) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3309923) (lf 9076861061328427384936) (lf 548883)) (node (lf 12282405043) (lf 117654187327555) (lf 12282405043) (lf 12282405043)) (node (lf 14027432137) (lf 963869282075672628) (lf 14027432137) (lf 14027432137)) (node (lf 136905641320629) (lf 1071946881670430756) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3020005381) (lf 116561319460894) (lf 3020005381) (lf 3020005381)) (node (lf 1405189058732695604) (lf 100062001020958) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1549304248285167688) (lf 954875276826345536) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 13872496543863466164280) (lf 1071965573368102982) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10256777044238822162438) (lf 1135002774548742190) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1597507) (lf 9371756731943835041836) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304034852) (lf 1135023662652194900) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195139) (lf 891802890870751240) (lf 3195139) (lf 3195139))) (node (node (lf 15637733541) (lf 6442999872) (lf 15637733541) (lf 15637733541)) (node (lf 114912455614661) (lf 7379517380278345973806) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307900154029) (lf 1130538755796418572) (lf 130307900154029) (lf 130307900154029)) (node (lf 3375413) (lf 1153030366324899862) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3277173) (lf 4630585349) (lf 4630585349)) (node (lf 93091568025198314593337380) (lf 1135043456478969976) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135158293) (lf 1135006070466002996) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618382004) (lf 1062940781927301158) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 43432789794823) (lf 783720904101576748) (lf 43432789794823) (lf 43432789794823)) (node (lf 11585104751533025017898) (lf 1117002666804314142) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056395) (lf 1144030862041055296) (lf 2056395) (lf 2056395)) (node (lf 1153058410180968632) (lf 1107999867945271376) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 19059081228) (lf 98966986031156) (lf 19059081228) (lf 19059081228)) (node (lf 97926681115943859833552900) (lf 1116987273641459756) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986864231) (lf 85221680726024) (lf 7986864231) (lf 7986864231)) (node (lf 3260681) (lf 1071964470836232200) (lf 3260681) (lf 3260681))) (node (node (lf 15772016811) (lf 954873085252239432) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 1135002771931004974) (lf 13758980235) (lf 13758980235)) (node (lf 7449731119) (lf 1098963530759962638) (lf 7449731119) (lf 7449731119)) (node (lf 3375425) (lf 8560226089090658467876) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1543577607) (lf 3506557) (lf 1543577607) (lf 1543577607)) (node (lf 1499191) (lf 963864884028997662) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1135007169977516086) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204444672243) (lf 1130531062167699512) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 5570207763) (lf 963864884029186092) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150015983770) (lf 1117009263874179102) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843811) (lf 1117002666804363336) (lf 843811) (lf 843811)) (node (lf 141304224653533) (lf 1071986464089030764) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1351717) (lf 954870335600754742) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 954857684640317484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266164902) (lf 127553751547912) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277079) (lf 140753326931976) (lf 3277079) (lf 3277079))) (node (node (lf 1062944631225090188) (lf 112156629106723) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510062301381) (lf 954858784151945262) (lf 121510062301381) (lf 121510062301381)) (node (lf 909417) (lf 1098963531162615828) (lf 909417) (lf 909417)) (node (lf 3293511) (lf 7305793459875714990136) (lf 3293511) (lf 3293511)))) (node (node (node (lf 145136138895364) (lf 107214061027358) (lf 145136138895364) (lf 145136138895364)) (node (lf 135801968418967) (lf 1144009971319816222) (lf 135801968418967) (lf 135801968418967)) (node (lf 999917328870719638) (lf 9371909859828724056118) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9372063017957968363702) (lf 1071964473856475204) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 117110136283283) (lf 95662008434734) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592311) (lf 783720898397323308) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 1144026463994495052) (lf 1925315) (lf 1925315)) (node (lf 141304358887647) (lf 1108019659154571380) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1368103) (lf 112161125400640) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 1135001672419639340) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 698140415009931276) (lf 16040960235) (lf 16040960235)) (node (lf 3227941) (lf 1153029266276384782) (lf 3227941) (lf 3227941))) (node (node (lf 855780147877691534) (lf 138546787237955) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 43435743043599) (lf 1144009971320225838) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224480056519836713138) (lf 1071941933532561430) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3277145) (lf 8707800059272789360708) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3260777) (lf 1153056760375722092) (lf 1597573)) (node (lf 16308953267) (lf 1135024764781297750) (lf 16308953267) (lf 16308953267)) (node (lf 102158438002440724053245970) (lf 1144013269854847028) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028069) (lf 140748495216676) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11610988683) (lf 10939531294) (lf 11610988683) (lf 11610988683)) (node (lf 1515703) (lf 109955995140126) (lf 1515703) (lf 1515703)) (node (lf 1827037) (lf 1135019264605519936) (lf 1827037) (lf 1827037)) (node (lf 141303956300009) (lf 1107994370387132486) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12282159239) (lf 819754091852234787) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 819749695416352812) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1117010363385905238) (lf 15638241445) (lf 15638241445)) (node (lf 3293443) (lf 828753594659684360) (lf 3293443) (lf 3293443))) (node (node (lf 15570616484) (lf 136347495456832) (lf 15570616484) (lf 15570616484)) (node (lf 1044949476249747652) (lf 7896026214343152943150) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127393965) (lf 698140415144149006) (lf 139104127393965) (lf 139104127393965)) (node (lf 3359031) (lf 1153055655092715542) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3277175) (lf 2483200005) (lf 2483200005)) (node (lf 134702322573461) (lf 1144050657881211000) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 1135006070466150452) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 1098969578946330662) (lf 2023543) (lf 2023543))) (node (node (lf 9961593105863866925062) (lf 94568939257900) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1548443) (lf 954875276826345502) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 1144031961552699456) (lf 16980353237) (lf 16980353237)) (node (lf 1007723) (lf 1062977065811017832) (lf 1007723) (lf 1007723))) (node (node (lf 157234323775510) (lf 1135006070465789987) (lf 157234323775510) (lf 157234323775510)) (node (lf 117111478853765) (lf 900814488709169196) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986798631) (lf 91269867290632) (lf 7986798631) (lf 7986798631)) (node (lf 3195149) (lf 936857579513495560) (lf 3195149) (lf 3195149))) (node (node (lf 59926403964941) (lf 1117002669690388552) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710733) (lf 7896107279136445759534) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773485231) (lf 738675560972320788) (lf 140203773485231) (lf 140203773485231)) (node (lf 3506497) (lf 9076734923155465437220) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617368583) (lf 3408255) (lf 2617368583) (lf 2617368583)) (node (lf 65424767508519) (lf 1144008871808172062) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667591) (lf 7896107283534492270646) (lf 7986667591) (lf 7986667591)) (node (lf 140204444672215) (lf 1098979474550980664) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14161207443) (lf 107213927219244) (lf 14161207443) (lf 14161207443)) (node (lf 532541) (lf 1135024762163740702) (lf 532541) (lf 532541)) (node (lf 548899) (lf 9298113886230101524552) (lf 548899) (lf 548899)) (node (lf 9445872513900345131196) (lf 1108015261108060268) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10773348927598900822020) (lf 100062001127478) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023060679) (lf 1135001672419491884) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196222757368004680) (lf 138004547862536) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440925) (lf 1153003977374351372) (lf 3440925) (lf 3440925))) (node (node (lf 1433647) (lf 1117004865827602499) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 1135002771931119662) (lf 130306960629957) (lf 130306960629957)) (node (lf 860241) (lf 738675561106538518) (lf 860241) (lf 860241)) (node (lf 3457357) (lf 9076861034940148318264) (lf 3457357) (lf 3457357)))) (node (node (node (lf 145140366778374) (lf 100060054863902) (lf 145140366778374) (lf 145140366778374)) (node (lf 9076653869361651925158) (lf 918833285130780702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 9298276005921082507318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372058511608756486326) (lf 1107993270875504708) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117110136283269) (lf 900815587818102830) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309039) (lf 9150368781461153497132) (lf 4228309039) (lf 4228309039)) (node (lf 8929278100447367282850) (lf 1135019264605683788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445881521099734106302) (lf 140753998405750) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10847144912192639614982) (lf 10939383872) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4899528713) (lf 9372080991117006307372) (lf 4899528713) (lf 4899528713)) (node (lf 16040943787) (lf 828747552983023628) (lf 16040943787) (lf 16040943787)) (node (lf 3162407) (lf 1153011674492731412) (lf 3162407) (lf 3162407))) (node (node (lf 1071961176664227982) (lf 116559172075604) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322920481182758551566) (lf 819754092523339828) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 68727329415253) (lf 140754333909014) (lf 68727329415253) (lf 68727329415253)) (node (lf 3473755) (lf 9076861041537218084932) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 1153051260267364422) (lf 155653)) (node (lf 532525) (lf 1117009268907638868) (lf 532525) (lf 532525)) (node (lf 53331750412361) (lf 819754094670823476) (lf 53331750412361) (lf 53331750412361)) (node (lf 112434676557187077582389332) (lf 891802894427799588) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 2885804043) (lf 109955995164702) (lf 2885804043) (lf 2885804043)) (node (lf 1515577) (lf 1135006070465789982) (lf 1515577) (lf 1515577)) (node (lf 8120967255) (lf 954873077803057216) (lf 8120967255) (lf 8120967255)) (node (lf 8121147497) (lf 140754334285892) (lf 8121147497) (lf 8121147497))) (node (node (lf 47832446984211) (lf 95663954444323) (lf 47832446984211) (lf 47832446984211)) (node (lf 8523341855) (lf 7527082324569524437036) (lf 8523341855) (lf 8523341855)) (node (lf 7047258149) (lf 136347495694414) (lf 7047258149) (lf 7047258149)) (node (lf 141304291885304) (lf 1062927584632881160) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 15503646887) (lf 116553870237760) (lf 15503646887) (lf 15503646887)) (node (lf 7047028805) (lf 7822230230848925761582) (lf 7047028805) (lf 7047028805)) (node (lf 7315693645) (lf 1130531059214909452) (lf 7315693645) (lf 7315693645)) (node (lf 3326247) (lf 9076861015148939018260) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3375473) (lf 1597579) (lf 1597579)) (node (lf 64324987412501) (lf 136347495694403) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430134419) (lf 9150485879449511854132) (lf 14430134419) (lf 14430134419)) (node (lf 136905641074869) (lf 1130511269750145062) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 112711552835717) (lf 136352529055774) (lf 112711552835717) (lf 112711552835717)) (node (lf 16711622837) (lf 6442975262) (lf 16711622837) (lf 16711622837)) (node (lf 1827027) (lf 136347495546944) (lf 1827027) (lf 1827027)) (node (lf 136905641238713) (lf 140754334302278) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416376981) (lf 900818892459933748) (lf 12416376981) (lf 12416376981)) (node (lf 1613893) (lf 9371765739143089799212) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1144050653250650208) (lf 16443547813) (lf 16443547813)) (node (lf 3482023) (lf 891813885987192840) (lf 3482023) (lf 3482023))) (node (node (lf 3154485291) (lf 139648916504640) (lf 3154485291) (lf 3154485291)) (node (lf 127557309112516) (lf 900815587818078254) (lf 127557309112516) (lf 127557309112516)) (node (lf 9298226494919463764140) (lf 891797947900542990) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3277113) (lf 7674728330355460833316) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 134702322458773) (lf 810742494416699422) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 900819985864589366) (lf 121510330671253) (lf 121510330671253)) (node (lf 65428660084791) (lf 140748629434406) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 14026924173) (lf 94568939372588) (lf 14026924173) (lf 14026924173)) (node (lf 2056383) (lf 116553870327838) (lf 2056383) (lf 2056383)) (node (lf 23623114832) (lf 1144050653250650176) (lf 23623114832) (lf 23623114832)) (node (lf 2072701) (lf 1130537662458789992) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 100066497396790) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 9371846803936382615596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 107760394469384) (lf 15638257831) (lf 15638257831)) (node (lf 3424531) (lf 140750776483848) (lf 3424531) (lf 3424531))) (node (node (lf 130303739125925) (lf 1144024267454660680) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124497688531386436) (lf 918829986730311726) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 139654017663150) (lf 1130511268542185492) (lf 139654017663150) (lf 139654017663150)) (node (lf 3227973) (lf 1153022670817132582) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134610055) (lf 98966985793588) (lf 10134610055) (lf 10134610055)) (node (lf 93696104730989123407855638) (lf 918829986595848222) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 918834385984782390) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 891820488761327684) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5704425491) (lf 1135014320024813612) (lf 5704425491) (lf 5704425491)) (node (lf 499757) (lf 1144050653250650142) (lf 499757) (lf 499757)) (node (lf 1876163) (lf 1135017065582428232) (lf 1876163) (lf 1876163)) (node (lf 1720444884832141422) (lf 140754334613612) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12148056197) (lf 1116999922186387510) (lf 12148056197) (lf 12148056197)) (node (lf 1035937878814244998) (lf 9298113870836938735660) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16712016101) (lf 135250333057032) (lf 16712016101) (lf 16712016101)) (node (lf 3408159) (lf 1153030365653811212) (lf 3408159) (lf 3408159))) (node (node (lf 7449468943) (lf 116553870327875) (lf 7449468943) (lf 7449468943)) (node (lf 8707854109071898132620) (lf 9371900848231422787630) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986896979) (lf 1130511268676403222) (lf 7986896979) (lf 7986896979)) (node (lf 3277139) (lf 7674737355146901635140) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 548871) (lf 3539297) (lf 9076861048134287851600) (lf 548871)) (node (lf 3691405331) (lf 1144030862041055299) (lf 3691405331) (lf 3691405331)) (node (lf 5436448841) (lf 918833285130879028) (lf 5436448841) (lf 5436448841)) (node (lf 112434676557187076642734132) (lf 1130517866685792292) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1155085) (lf 13086867486) (lf 1155085) (lf 1155085)) (node (lf 66524816023605) (lf 918834384642424862) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120967241) (lf 1135017065582231616) (lf 8120967241) (lf 8120967241)) (node (lf 66528306077753) (lf 1130531063107223622) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10256632915856606773254) (lf 1116988373153112110) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362592313) (lf 810742497369554988) (lf 4362592313) (lf 4362592313)) (node (lf 7852564549) (lf 963886874932985940) (lf 7852564549) (lf 7852564549)) (node (lf 17249042680) (lf 1062931982679457800) (lf 17249042680) (lf 17249042680))) (node (node (lf 127005338427527) (lf 117660831105088) (lf 127005338427527) (lf 127005338427527)) (node (lf 5436416009) (lf 9297969756748374245422) (lf 5436416009) (lf 5436416009)) (node (lf 68726792233005) (lf 1098963530625744908) (lf 68726792233005) (lf 68726792233005)) (node (lf 3211569) (lf 1153011674626949142) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3178869) (lf 872488965) (lf 872488965)) (node (lf 64325524299813) (lf 138551552344160) (lf 64325524299813) (lf 64325524299813)) (node (lf 5704933445) (lf 9150503893848021368884) (lf 5704933445) (lf 5704933445)) (node (lf 134705544077493) (lf 1130517866820010022) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 43432789794827) (lf 139646432993310) (lf 43432789794827) (lf 43432789794827)) (node (lf 1007677) (lf 918844280247222302) (lf 1007677) (lf 1007677)) (node (lf 1728715) (lf 116554675683392) (lf 1728715) (lf 1728715)) (node (lf 1153058410315284664) (lf 1071971070926241872) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269907) (lf 954862087988478004) (lf 1269907) (lf 1269907)) (node (lf 97926090784102505085681668) (lf 954857684640202796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986815079) (lf 129752774959212) (lf 7986815079) (lf 7986815079)) (node (lf 3178761) (lf 936856480001851400) (lf 3178761) (lf 3178761))) (node (node (lf 11611234443) (lf 918844288233209928) (lf 11611234443) (lf 11611234443)) (node (lf 5302214667) (lf 963865983540789294) (lf 5302214667) (lf 5302214667)) (node (lf 8523735143) (lf 1062934733740933134) (lf 8523735143) (lf 8523735143)) (node (lf 3440955) (lf 1153029267752779812) (lf 3440955) (lf 3440955)))) (node (node (node (lf 882795696851353733) (lf 3416479) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 9002839869819446395028) (lf 918828887084204062) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 990909030104334484) (lf 963870381587300406) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113039213253971786519461942) (lf 891813891691561016) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1204243) (lf 954857684640227372) (lf 1204243) (lf 1204243)) (node (lf 1400987) (lf 138546787237918) (lf 1400987) (lf 1400987)) (node (lf 827427) (lf 954873077803106376) (lf 827427) (lf 827427)) (node (lf 141304224719085) (lf 140753058881640) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1368227) (lf 900827140072210486) (lf 1368227) (lf 1368227)) (node (lf 47834057990151) (lf 9150503889449974857772) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 138001997414408) (lf 16577781959) (lf 16577781959)) (node (lf 3293461) (lf 1071986461069115400) (lf 3293461) (lf 3293461))) (node (node (lf 130304812884109) (lf 954875284275494988) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082885) (lf 9150503890549486485550) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976913) (lf 1130531059751780372) (lf 7449976913) (lf 7449976913)) (node (lf 3211591) (lf 1153030367398641702) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355901063) (lf 94562496643102) (lf 13355901063) (lf 13355901063)) (node (lf 135802102669463) (lf 95663954444318) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 954863183003811894) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204310192311) (lf 1130531062973005892) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10182981059645083369476) (lf 819750800632234030) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16980091061) (lf 783720897457799212) (lf 16980091061) (lf 16980091061)) (node (lf 1892547) (lf 112156629123148) (lf 1892547) (lf 1892547)) (node (lf 141304358953199) (lf 1130538762373087342) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125906229502117) (lf 1144021519950659638) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 9298122878036193493036) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 17181925384) (lf 1925227) (lf 1925227)) (node (lf 3522847) (lf 1153022669206519822) (lf 3522847) (lf 3522847))) (node (node (lf 91277957943849737030778894) (lf 13087014990) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523106831) (lf 9371909855430677545006) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880275) (lf 1044920335768289302) (lf 16577880275) (lf 16577880275)) (node (lf 3539285) (lf 9002902928456405270596) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 1153052362060709992) (lf 77978150488493595035746308)) (node (lf 12148170899) (lf 117660831187030) (lf 12148170899) (lf 12148170899)) (node (lf 14027423944) (lf 98962489475124) (lf 14027423944) (lf 14027423944)) (node (lf 139104664576213) (lf 1098968479434702884) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5167489029) (lf 117658683621406) (lf 5167489029) (lf 5167489029)) (node (lf 12416639157) (lf 1116992771199516702) (lf 12416639157) (lf 12416639157)) (node (lf 1549304248956272712) (lf 963882476215304256) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 141303956300021) (lf 1130534361642156102) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10256777044239291965446) (lf 1135002771931029550) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 565315) (lf 819749694476828716) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1144030862041153620) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 936838887815544840) (lf 3219847) (lf 3219847))) (node (node (lf 15637880999) (lf 13087014976) (lf 15637880999) (lf 15637880999)) (node (lf 128106595147973) (lf 7527091332868290822190) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590605) (lf 140747891376140) (lf 139104127590605) (lf 139104127590605)) (node (lf 3391797) (lf 1153035863883120662) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3342709) (lf 1409392645) (lf 1409392645)) (node (lf 93091568025198314593337364) (lf 1135043453861691459) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7852433477) (lf 954862083492184116) (lf 7852433477) (lf 7852433477)) (node (lf 9150688575524852891828) (lf 1130533259983028262) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 43433863536647) (lf 878297596391964716) (lf 43433863536647) (lf 43433863536647)) (node (lf 1564861) (lf 1135017065582231582) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 117654187327552) (lf 1663131) (lf 1663131)) (node (lf 1024123) (lf 140751448268880) (lf 1024123) (lf 1024123))) (node (node (lf 19059408916) (lf 98962489499700) (lf 19059408916) (lf 19059408916)) (node (lf 117111747322053) (lf 1135001672419377196) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927751) (lf 85222083428360) (lf 7449927751) (lf 7449927751)) (node (lf 3293449) (lf 1098986069003108360) (lf 3293449) (lf 3293449))) (node (node (lf 1417261) (lf 963880282359513160) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 1144009971319963694) (lf 15772246155) (lf 15772246155)) (node (lf 61030076637231) (lf 1107970730014720014) (lf 61030076637231) (lf 61030076637231)) (node (lf 3408193) (lf 8707800041680603316260) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 2617319431) (lf 2617319431)) (node (lf 31339772796967) (lf 94564442800158) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653250196) (lf 1144014369366474806) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775538391) (lf 1062950677531951160) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 5570224147) (lf 94564442800163) (lf 5570224147) (lf 5570224147)) (node (lf 1548349) (lf 1135023662652096542) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 1135017065582280776) (lf 942187) (lf 942187)) (node (lf 139104664527069) (lf 1130534364192292972) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 55528357404677) (lf 963870381587324982) (lf 55528357404677) (lf 55528357404677)) (node (lf 98531217785703672605851654) (lf 963864884029276204) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 127551604064264) (lf 1908841) (lf 1908841)) (node (lf 3326231) (lf 140753461166088) (lf 3326231) (lf 3326231))) (node (node (lf 1062952877763674252) (lf 112161125564492) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306155323589) (lf 963865983540903982) (lf 130306155323589) (lf 130306155323589)) (node (lf 909393) (lf 1107970730417373204) (lf 909393) (lf 909393)) (node (lf 3342663) (lf 1153029269094957112) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1188989884648439812) (lf 98966985670686) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 135802505322663) (lf 819754091852234782) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951382) (lf 1116992771199860790) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372063017957968232630) (lf 1130534361507938372) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12147925125) (lf 107214061174830) (lf 12147925125) (lf 12147925125)) (node (lf 4362592303) (lf 7822203208151649861676) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 954875277631717452) (lf 1925283) (lf 1925283)) (node (lf 140204310388959) (lf 140753864188020) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10846928735012479320070) (lf 112155286855744) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436416071) (lf 1144008871808598060) (lf 5436416071) (lf 5436416071)) (node (lf 15906726091) (lf 738675560435449868) (lf 15906726091) (lf 15906726091)) (node (lf 3260709) (lf 1153030365788028942) (lf 3260709) (lf 3260709))) (node (node (lf 1071961176664260774) (lf 139646433083459) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028197523471) (lf 9298276001523035996206) (lf 61028197523471) (lf 61028197523471)) (node (lf 2007157) (lf 1130534358420930582) (lf 2007157) (lf 2007157)) (node (lf 3342681) (lf 8781587035567761784900) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 16308920467) (lf 1135024762163740739) (lf 16308920467) (lf 16308920467)) (node (lf 14430150867) (lf 7527172400960118521908) (lf 14430150867) (lf 14430150867)) (node (lf 139104933028053) (lf 140754334023716) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13758472331) (lf 6442999838) (lf 13758472331) (lf 13758472331)) (node (lf 16711622839) (lf 112155286831134) (lf 16711622839) (lf 16711622839)) (node (lf 1810643) (lf 1144026463994478656) (lf 1810643) (lf 1810643)) (node (lf 141303956299961) (lf 1107994368239648838) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14429642887) (lf 819754099167117364) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 7822239236948668891180) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1135024762163822678) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 882796790993436680) (lf 3318163) (lf 3318163))) (node (node (lf 127555698213028) (lf 136352529055808) (lf 127555698213028) (lf 127555698213028)) (node (lf 114362699792580) (lf 819750796135940142) (lf 114362699792580) (lf 114362699792580)) (node (lf 1135037413930598604) (lf 738675560569667598) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3408183) (lf 7674593222366639472676) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3309943) (lf 4630683653) (lf 4630683653)) (node (lf 101716973625493) (lf 1144052852273938467) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308434414017740820) (lf 1144013269855109172) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 69827109511255) (lf 1130537658029604902) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 11745222795) (lf 900814494413422636) (lf 11745222795) (lf 11745222795)) (node (lf 2056381) (lf 112156629106718) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 136347495694400) (lf 16980353229) (lf 16980353229)) (node (lf 2072827) (lf 1130533264412213352) (lf 2072827) (lf 2072827))) (node (node (lf 157234323775502) (lf 1135006073083625524) (lf 157234323775502) (lf 157234323775502)) (node (lf 125908377247941) (lf 7822320301741961707564) (lf 125908377247941) (lf 125908377247941)) (node (lf 6912794663) (lf 137999849668616) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 1044943972181000200) (lf 3244301) (lf 3244301))) (node (node (lf 3020201997) (lf 1117002666804314179) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162629) (lf 900815589428756526) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773452463) (lf 747682760227078164) (lf 140203773452463) (lf 140203773452463)) (node (lf 3522881) (lf 1153035864822644772) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764852231) (lf 3441023) (lf 4764852231) (lf 4764852231)) (node (lf 65424767508503) (lf 810743593928343582) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839052823) (lf 900819987475267638) (lf 5839052823) (lf 5839052823)) (node (lf 140204444672183) (lf 1130538758749208632) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14161436819) (lf 1116987273641295907) (lf 14161436819) (lf 14161436819)) (node (lf 8389140541) (lf 136347495694366) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 9150548940839411433544) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345000124) (lf 1108015258960576620) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274414894044026257412) (lf 107214598307894) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118210990497927) (lf 1144008871808450604) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835915977) (lf 130852286480392) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473693) (lf 7674584201973245181964) (lf 3473693) (lf 3473693))) (node (node (lf 3154468903) (lf 1117004870861127756) (lf 3154468903) (lf 3154468903)) (node (lf 130305886822541) (lf 7896161322331974303790) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657385143260479568) (lf 747682760361295894) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 3490125) (lf 1153051259327840312) (lf 3490125) (lf 3490125)))) (node (node (node (lf 145140366778372) (lf 4295254046) (lf 145140366778372) (lf 145140366778372)) (node (lf 9076653869361651925142) (lf 98961281417246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272597) (lf 9372062982216054931510) (lf 6510272597) (lf 6510272597)) (node (lf 2039929) (lf 1107993268728021060) (lf 2039929) (lf 2039929))) (node (node (lf 954862087049461892) (lf 900827139535339566) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228309023) (lf 9297942734051098345516) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 1144026463994642508) (lf 1876069) (lf 1876069)) (node (lf 9445881521099733975230) (lf 140753998143606) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12282355879) (lf 5235040320) (lf 12282355879) (lf 12282355879)) (node (lf 57729259986953) (lf 6715425586424339398702) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 882790748511567884) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211559) (lf 1153022669609173012) (lf 3211559) (lf 3211559))) (node (node (lf 8781505959233624260750) (lf 116554675683395) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920481182758518798) (lf 7379517383576880857140) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 68727597867093) (lf 747687708499165220) (lf 68727597867093) (lf 68727597867093)) (node (lf 3490139) (lf 1153051260133146692) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 548869) (lf 3473761) (lf 1153052359779008582) (lf 548869)) (node (lf 167130062766124) (lf 1135023665269669972) (lf 167130062766124) (lf 167130062766124)) (node (lf 5436465225) (lf 9297978767246163886132) (lf 5436465225) (lf 5436465225)) (node (lf 112434676557187077582258228) (lf 1130512369127571492) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 9597722763) (lf 109964249595934) (lf 9597722763) (lf 9597722763)) (node (lf 35737953558581) (lf 1144013269854748702) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120885321) (lf 963880277192015936) (lf 8120885321) (lf 8120885321)) (node (lf 66528440295481) (lf 936857584546742342) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 30238650327047) (lf 95663954616366) (lf 30238650327047) (lf 30238650327047)) (node (lf 12819292335) (lf 810742496161595436) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 138546787385422) (lf 7852630117) (lf 7852630117)) (node (lf 141304291885304) (lf 1098956382188716040) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 15503515783) (lf 116561319460928) (lf 15503515783) (lf 15503515783)) (node (lf 4899512329) (lf 7896017207143898185774) (lf 4899512329) (lf 4899512329)) (node (lf 8389501005) (lf 1062934733606715404) (lf 8389501005) (lf 8389501005)) (node (lf 3162411) (lf 1153051256911921172) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (node (lf 31339638464533) (lf 136352529055840) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 9298059832039456702516) (lf 16309182611) (lf 16309182611)) (node (lf 139104664461525) (lf 891803996086911014) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 918828891447050372) (lf 138549404860446) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2039993) (lf 136347495432222) (lf 2039993) (lf 2039993)) (node (lf 1827019) (lf 138546787237952) (lf 1827019) (lf 1827019)) (node (lf 141303956185273) (lf 1044949473161969744) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1515671) (lf 900827139937992756) (lf 1515671) (lf 1515671)) (node (lf 46734412161093) (lf 900814488306450476) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 1144052852273938528) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 1071957873766367240) (lf 3514795) (lf 3514795))) (node (node (lf 3020251147) (lf 139646432993344) (lf 3020251147) (lf 3020251147)) (node (lf 1663051) (lf 918829986595995694) (lf 1663051) (lf 1663051)) (node (lf 1135037413527748780) (lf 936833944174329870) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3309881) (lf 8781532974780047196196) (lf 3309881) (lf 3309881)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 6936804533563976614036) (lf 819749693805658142) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206549) (lf 918834384642506806) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826975031351) (lf 140754334040102) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1712271) (lf 107213927071788) (lf 1712271) (lf 1712271)) (node (lf 1466539) (lf 117653516173342) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 1144052852273938496) (lf 843877) (lf 843877)) (node (lf 14020088513050675347516) (lf 1108013062084804712) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 352291) (lf 100060054945846) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 918828887218683948) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 138001863180296) (lf 16577847527) (lf 16577847527)) (node (lf 3178773) (lf 1062963868517138440) (lf 3178773) (lf 3178773))) (node (node (lf 130303739125901) (lf 1144024264971190339) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124497688531386380) (lf 7822338317239982850094) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139654017630382) (lf 891797948303196180) (lf 139654017630382) (lf 139654017630382)) (node (lf 3293509) (lf 7305793449980110340134) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208351879) (lf 116561319460899) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730988573316399126) (lf 95662746484766) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12618104419007622332438) (lf 9150503894947532996662) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140204310421687) (lf 1130512371275055172) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3556941829) (lf 1144008871808360492) (lf 3556941829) (lf 3556941829)) (node (lf 8389107757) (lf 1144052852273938462) (lf 8389107757) (lf 8389107757)) (node (lf 1876131) (lf 9298276015816687157320) (lf 1876131) (lf 1876131)) (node (lf 1720444884832141374) (lf 1099009161364930670) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 15369412773) (lf 1135007169977434147) (lf 15369412773) (lf 15369412773)) (node (lf 8486466154191170060422) (lf 9371900847131911159852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241481) (lf 138005219033096) (lf 15638241481) (lf 15638241481)) (node (lf 3440927) (lf 9076861010750892507148) (lf 3440927) (lf 3440927))) (node (node (lf 25841409253391) (lf 116561319460942) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 963865984212058158) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 891797948437413910) (lf 16577896691) (lf 16577896691)) (node (lf 3293523) (lf 8560181070686570725444) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 155659) (lf 3162467) (lf 1153051260938453072) (lf 155659)) (node (lf 7717969971) (lf 1144030866671910996) (lf 7717969971) (lf 7717969971)) (node (lf 6510223437) (lf 98961281515572) (lf 6510223437) (lf 6510223437)) (node (lf 139104933028083) (lf 1044925283906158628) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3020005387) (lf 116559171977246) (lf 3020005387) (lf 3020005387)) (node (lf 1405189058262908980) (lf 100060793061406) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1549291054145634376) (lf 1144024264971190336) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 8121131065) (lf 1062958374113345606) (lf 8121131065) (lf 8121131065))) (node (node (lf 10256777031044682629126) (lf 1116999921649516590) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575929) (lf 9150395803058917769260) (lf 4362575929) (lf 4362575929)) (node (lf 7852564517) (lf 9298122900026426048596) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 140747554865160) (lf 3162371) (lf 3162371))) (node (node (lf 8486322024707295297670) (lf 6442975267) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 9371756733043346669614) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127639757) (lf 1130537656284774412) (lf 139104127639757) (lf 139104127639757)) (node (lf 3244337) (lf 1153022669743390742) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3195253) (lf 1409359877) (lf 1409359877)) (node (lf 64324987297813) (lf 139646433230915) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852433491) (lf 98962489589812) (lf 7852433491) (lf 7852433491)) (node (lf 9298276040563618513108) (lf 1044926383417786406) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 43433863536651) (lf 139651063988254) (lf 43433863536651) (lf 43433863536651)) (node (lf 1007679) (lf 109956397858846) (lf 1007679) (lf 1007679)) (node (lf 2056403) (lf 1117009263874179136) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933496) (lf 1130534362313244752) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269899) (lf 963869282075697204) (lf 1269899) (lf 1269899)) (node (lf 97926681079912863791333380) (lf 963864884029161516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 130852286586990) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 1044942872669356040) (lf 3211529) (lf 3211529))) (node (node (lf 15772000427) (lf 109964249645128) (lf 15772000427) (lf 15772000427)) (node (lf 99740291179273090748661770) (lf 95663954591790) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523735119) (lf 1071941932995690510) (lf 8523735119) (lf 8523735119)) (node (lf 3522875) (lf 7674737337554715590692) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (node (lf 9002857884217955877012) (lf 94563234840606) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364884) (lf 100062001102902) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113038991888536552793096246) (lf 1130512370469748792) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1543675923) (lf 954870334929666092) (lf 1543675923) (lf 1543675923)) (node (lf 2056363) (lf 139646433083422) (lf 2056363) (lf 2056363)) (node (lf 942183) (lf 963880277192065096) (lf 942183) (lf 942183)) (node (lf 141304224719069) (lf 140753058619496) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1400995) (lf 954863187500105782) (lf 1400995) (lf 1400995)) (node (lf 56630151012359) (lf 9298077842039919706156) (lf 56630151012359) (lf 56630151012359)) (node (lf 16577781927) (lf 114359611817992) (lf 16577781927) (lf 16577781927)) (node (lf 3162391) (lf 1099008059235991560) (lf 3162391) (lf 3162391))) (node (node (lf 846771849111306380) (lf 963882481382768716) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871749) (lf 9298077843139431333934) (lf 130305886871749) (lf 130305886871749)) (node (lf 909421) (lf 1062934734143586324) (lf 909421) (lf 909421)) (node (lf 3227975) (lf 1153035864956862502) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13356032135) (lf 107213926793246) (lf 13356032135) (lf 13356032135)) (node (lf 100617327796375) (lf 1116988373152940062) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 9150539923744552026166) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805189939383) (lf 1062957274601717828) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12147925139) (lf 95661806960675) (lf 12147925139) (lf 12147925139)) (node (lf 16980091053) (lf 7379481350381815316524) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 1117004865827618892) (lf 1892515) (lf 1892515)) (node (lf 141304358953183) (lf 140753461534830) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 125905692565637) (lf 109955995140131) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899528773) (lf 9371909854331165917228) (lf 4899528773) (lf 4899528773)) (node (lf 7449976939) (lf 698136016963354636) (lf 7449976939) (lf 7449976939)) (node (lf 3178789) (lf 7674728318260832927758) (lf 3178789) (lf 3178789))) (node (node (lf 131403384971431) (lf 136347495546947) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028331806735) (lf 1116988373153349678) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577880243) (lf 1130531059885998102) (lf 16577880243) (lf 16577880243)) (node (lf 3424599) (lf 9076689904751377694788) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 9076870070726705397868) (lf 1106053)) (node (lf 16308936883) (lf 1117010363385823299) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 1116991671687970868) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 1107975678689460260) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5167751181) (lf 117653516083230) (lf 5167751181) (lf 5167751181)) (node (lf 12416639157) (lf 1135007169977434142) (lf 12416639157) (lf 12416639157)) (node (lf 1007691) (lf 112156629106752) (lf 1007691) (lf 1007691)) (node (lf 136905775554793) (lf 1098987171132375110) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159251) (lf 1144009971319816227) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 7379517379178834346028) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 9298276022413756923988) (lf 16443580645) (lf 16443580645)) (node (lf 3227907) (lf 1062939679260966920) (lf 3227907) (lf 3227907))) (node (node (lf 15637880997) (lf 136347495432227) (lf 15637880997) (lf 15637880997)) (node (lf 128107132035271) (lf 819750794927980590) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127590573) (lf 140754333827084) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424565) (lf 9076861016248450646038) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3162487) (lf 2483134469) (lf 2483134469)) (node (lf 93091568025196665124454420) (lf 1135043458626453624) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5704818709) (lf 963869282746941492) (lf 5704818709) (lf 5704818709)) (node (lf 9298262528114529304756) (lf 1071947981182058534) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 43433863667727) (lf 810742501865848876) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548467) (lf 1144024264971190302) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 1117010363385823296) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040507) (lf 140751448006736) (lf 1040507) (lf 1040507))) (node (node (lf 19059408908) (lf 107214464090164) (lf 19059408908) (lf 19059408908)) (node (lf 112713432342661) (lf 1144008871808335916) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 85222217662472) (lf 7449927719) (lf 7449927719)) (node (lf 3326217) (lf 1107993268392067080) (lf 3326217) (lf 3326217))) (node (node (lf 3020251173) (lf 963880284506996808) (lf 3020251173) (lf 3020251173)) (node (lf 1053954476615417994) (lf 7527172397661583638574) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826438291535) (lf 140747891392526) (lf 69826438291535) (lf 69826438291535)) (node (lf 3440961) (lf 8781587017975575740452) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (node (lf 34638441930791) (lf 1116987273641295902) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 7527172402059630149686) (lf 1761367) (lf 1761367)) (node (lf 136905775538359) (lf 1071957876786708536) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10109185075051545919507) (lf 94568939520044) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 4362575925) (lf 1144030862041055262) (lf 4362575925) (lf 4362575925)) (node (lf 876611) (lf 1144024264971239496) (lf 876611) (lf 876611)) (node (lf 139104664527037) (lf 1099008061853302892) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10773132750418740527108) (lf 963877534855512118) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821732469624815622) (lf 94564443078700) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032807) (lf 138004279394312) (lf 8121032807) (lf 8121032807)) (node (lf 3375389) (lf 1108019656671526920) (lf 3375389) (lf 3375389))) (node (node (lf 8707709974640019669132) (lf 112156629106755) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 95663954706478) (lf 114912724033677) (lf 114912724033677)) (node (lf 893033) (lf 140747891441684) (lf 893033) (lf 893033)) (node (lf 3195211) (lf 1153030368606601272) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1188989884648439812) (lf 98960543219742) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 135801968320663) (lf 98960341893150) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108003719927611542) (lf 1135007169977778230) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9150697582724241866934) (lf 1098986071620747332) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14295408773) (lf 900815587817930787) (lf 14295408773) (lf 14295408773)) (node (lf 4362592287) (lf 7895990184446622285868) (lf 4362592287) (lf 4362592287)) (node (lf 1990851) (lf 963882476886474828) (lf 1990851) (lf 1990851)) (node (lf 140204310388927) (lf 140753863925876) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10847144912193109418018) (lf 112163272884288) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120453641) (lf 9298276000423524368428) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726059) (lf 747682759690207244) (lf 15906726059) (lf 15906726059)) (node (lf 3309861) (lf 9076861011850404134926) (lf 3309861) (lf 3309861))) (node (node (lf 1071952929991475342) (lf 963886874261880899) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920481182758551622) (lf 9372062977818008420398) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 68727597867123) (lf 1130538756467507222) (lf 68727597867123) (lf 68727597867123)) (node (lf 3359067) (lf 9076734940747651481668) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 1335431) (lf 1335431)) (node (lf 8929043885775664726162) (lf 1135024766928781398) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309199059) (lf 900818886755680308) (lf 16309199059) (lf 16309199059)) (node (lf 139104933028021) (lf 828753601303609382) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11610988677) (lf 13087014942) (lf 11610988677) (lf 11610988677)) (node (lf 16711622839) (lf 5235015710) (lf 16711622839) (lf 16711622839)) (node (lf 1810635) (lf 116553870327872) (lf 1810635) (lf 1810635)) (node (lf 136905775456441) (lf 1130538759688732742) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429905047) (lf 819754092724666420) (lf 14429905047) (lf 14429905047)) (node (lf 1630403) (lf 819749696624312364) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1144031961552781398) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 891803990382395400) (lf 3326211) (lf 3326211))) (node (node (lf 15570763942) (lf 138549404860480) (lf 15570763942) (lf 15570763942)) (node (lf 1044949476249747652) (lf 9150404811357684154414) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1135037413930598572) (lf 747682759824424974) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3424567) (lf 7674674287159932289060) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3342711) (lf 4630814725) (lf 4630814725)) (node (lf 134702591025317) (lf 1144052852273938499) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 9298276004821570879540) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827109511223) (lf 1107976778201088038) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 11745222791) (lf 900814488306475052) (lf 11745222791) (lf 11745222791)) (node (lf 1564851) (lf 1117004865827602462) (lf 1564851) (lf 1564851)) (node (lf 138553297895628) (lf 138546787385408) (lf 138553297895628) (lf 138553297895628)) (node (lf 2089211) (lf 1071984265065775208) (lf 2089211) (lf 2089211))) (node (node (lf 1288063580368977934) (lf 1135006070465912884) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 117111747289221) (lf 900814489917128748) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 101165472088072) (lf 16040927463) (lf 16040927463)) (node (lf 3162383) (lf 1062958370958917640) (lf 3162383) (lf 3162383))) (node (node (lf 7315234853) (lf 1117002671837872200) (lf 7315234853) (lf 7315234853)) (node (lf 44535388872717) (lf 9150485876150976970798) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654017663206) (lf 1130494775867523092) (lf 139654017663206) (lf 139654017663206)) (node (lf 3547567) (lf 9076861023945032040484) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 3473791) (lf 2617434119) (lf 2617434119)) (node (lf 65424633258007) (lf 819750793317302302) (lf 65424633258007) (lf 65424633258007)) (node (lf 7986667543) (lf 9150485880549023481910) (lf 7986667543) (lf 7986667543)) (node (lf 136905775440087) (lf 140749837656120) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 7748434236364146507923) (lf 1116987276527599660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 138546787385374) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 9298122893429356281928) (lf 1892581) (lf 1892581)) (node (lf 9445872513899808129212) (lf 1130538762238869612) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12148121765) (lf 1116992771199516707) (lf 12148121765) (lf 12148121765)) (node (lf 127007083520135) (lf 7896161321232462676012) (lf 127007083520135) (lf 127007083520135)) (node (lf 16712016103) (lf 138004682096648) (lf 16712016103) (lf 16712016103)) (node (lf 3490077) (lf 1153011673955860492) (lf 3490077) (lf 3490077))) (node (node (lf 7449468971) (lf 1135019267223158860) (lf 7449468971) (lf 7449468971)) (node (lf 8707854109071898132676) (lf 954858784957300782) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1990771) (lf 1130494776001740822) (lf 1990771) (lf 1990771)) (node (lf 3539277) (lf 1153052358839484472) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1138699) (lf 10939269150) (lf 1138699) (lf 1138699)) (node (lf 9076626847213796245654) (lf 954862082686615582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839167561) (lf 9372080996614564446262) (lf 5839167561) (lf 5839167561)) (node (lf 66528440393833) (lf 1130538759554515012) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1237015) (lf 918829986595848227) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 9371729710346070769708) (lf 8523341879) (lf 8523341879)) (node (lf 7315726437) (lf 116554675683406) (lf 7315726437) (lf 7315726437)) (node (lf 9445881521099197104318) (lf 140754334695542) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11745419399) (lf 13086867520) (lf 11745419399) (lf 11745419399)) (node (lf 5436416069) (lf 810743594733699118) (lf 5436416069) (lf 5436416069)) (node (lf 1941613) (lf 891797947766325260) (lf 1941613) (lf 1941613)) (node (lf 3227943) (lf 1153029266679037972) (lf 3227943) (lf 3227943))) (node (node (lf 4362461229) (lf 116561319559252) (lf 4362461229) (lf 4362461229)) (node (lf 1712209) (lf 7527091336166825705524) (lf 1712209) (lf 1712209)) (node (lf 68727597867061) (lf 828752501791981604) (lf 68727597867061) (lf 68727597867061)) (node (lf 3539291) (lf 1153055658179723332) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p37651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42da8cbc3170a72116c1ab442d81523ebc02b807b0e5a21143a787370f621fd43ea872f108e1f0c18b8e0b08ba0d4c24983f30856465c7d28033065e10b421b83c309321fdc42c87570265465e7cf85450a32032c18e8faf08ba05340228345068e027401480cd0226094c23c818ea32b012409551938d363ef28c8c8010f05463e27f855aa31b151c33d84f10b91462e2ad9189a216205a8c3c02f230b048c7bc518383c605e28c0c6cd22ff167c278862ea2f30c542868435066111e60c0817f02fa0e741d185190ad23c541b583951f5e11e47db8faf0a6a015c18b917922fb44c41ab517b908a1cb403d51799f5e015c22b845d08b63e2c7dd86770bce3ee403d87498e5e211c3a48121024603347bc8439005e08ac07644799e2a015c18e814d00f61cdc3d887d508f2115c22d8fbb22ee19d223cc31706ae14e47dd847920da45de3768fbc88f319cc2dd84fa88ef11dc2528478a2eb01bc8525173883a11d28b8c5e70a4613ea8b7c437066140fe18e903ea2db09848ad516b806200b47ae51698a7211941ab5167a29e015c40e916580f20a06400873484ff09fc15f8280a2c718bc10b85a6a2b705148ad51618efe1d0e41c8742a2bf05140bc915da23e01e28adc53100be05ea8acc5e70d3219da1b0c31f06c1455e4118752a2ab01a41b2425182ca03ec126c251056e09328a9c3990a3215aa31cc4a109360c2437e46338cba1d322d3c63909c618ca2d1c5a709c2168a8a8c5ff0c0232c28a7c52f0ab545362938170a297110425b51498bce18c28a3c30704f145163d8881e82b3050c01b81c302b1450e06c9141810e00a233cc5e70c6919d633a84eb0cf144fe2a7818e8f5f218c15987bf0f5d44f6132885d0f3f210c3cf513b8a8e1bb433951398ce619c413b8472a26f107c2f9482f908e20ba89ac14f035a00a2899c3552263445403d511980ae4462897c25b02f544b60ed85c2a257007c27d51298a7a0d5618b83549fc31a2c3488fe08c170c5c031835682bb143c0ae860b224f1dd4419c8231065449610982d2a2470aec16681cea24305342a584faa23f171c396510f86ee443a88ec0770ee31dc488dc8470e5d1e3e41c878ea227171c40b510fa21e444c03b5119862e0d5488bc077222b1f2c889c8450e59444627d86c10bda12da887c317028a1dec3e5817b0c820d5a420c04906891c8e3918840a21b0c54197510b908a1f2a884c4a3096a0f82883c14302b11b1e35a86c6a20b07cc2e151038a7e15aa87ec6c121f9440618a850307020cba87fc73d0ee543f62f484b6a1f7140c1c2855aa1f30a3c3bd88450f4143de31586dca1eb12e419a83e0a1e71afc260866d0df943c618080b7027943be313861509f543b6173858d0d9543ae404880b0f7543a635e84bb0c3a1b823f7c7ef0ecd439e21c81348dbf12f436f50e58d7a1b7436f85e70a3a13ea871c72f0e2b005438a8712a1c31afc32986fd094a17ca86fc4c50dd243768158802a1b70c2c38050d98a320d0286bc07d09261fcc39950d58a0a05623a6c3090df51c7638e874ca1a7193c264855aa1a3086c16950cf89720f92866c6250d5d432e109827aa19342ec3d150c7863e047c1b447018d7e1c023d2c8230f49431618e814b009600a2861c3950ef143064238748a17f36c46d784b6a17b149c02583428f8f20043e350bb908e1dc285cc457092542de2f38676a1070e5c3bcc54321691c863908778811704bc04547f390461fca3b1d0830ec50d8e18f8362a16b0c7c1b250b38aa207d2852c31f214942c611c85250bd618da857c161005142868508762a15b16a40fc50ab87f242a639287688e571cac3b150a78f322122852c55106c9428e0a6818e8fc31f84850c8591005427e07880f7005142760d581f8a13712e42265099863e0da284bd0850989425618f90938aa20da2848c14d0aa2063a847c703197d423620e84528f8b1f1439ec8390e791e6642c87e08e97208c3a547298e521e62845c6bd0dbd422642387c28fc71d6440247258e4a1f8a395c72b210f200c262508590962012841c85910911fbe39187eea1031f1c4008776a0ff12f41f3507d8ad20e9283dc79710861d6a83cc1ab20a51bee35f86faa0ef1f0c4238818a0eb15cc2cf50738f2e210c4275071835607d2837c5410ad541b627584f10b7d41ae26f84e10b7d41a63938852a0cf02342bf905c90af151c339482590ae21644125065860a2a2a414c725105141261729048a0c740ac42450618d6e16bc372505985c2416282fc14f02a20b4a82ec1ab03a9416e35e82ef0b361b82364c6b50d91416635a85ff0d91415e8218310a0ab1ed43acc84d0eb11e1e17581ab02be414c1ec81d08e231c443c381a8a0a7057c17581ce8f2b21343ca505186420c8c25b504f867e00a2826c0e10bea113a825c06d06c941262c486caa08f084c822c1ab05d60b4a821c84b0f6941061058264a07f148c1a2503d8ede171e422877a8b8b171427485c68f7b1ca43de480f8e22203c26e503b86161c1a3c5c8590f1540e606c8028a06f1074227484b909a212a818c6b7206140d63d9903390b21d8a818c5af060a1ba4817c13d205b21843b5c80b0ed540ae42c8856a05302340ea502785d607423afc85710b21eca393c7270ebd409620484c4a0470b6c09a502185ee04ea80fc3b107bd4076204840f19dd) (ReplayFast.packedGroup 6 0x193402a81450a861454147817b044213442348fa50e930e542b546cfa30a1b3c000805300fa3e2c397846f04ee211c3e191ae8d9f150c28a807b0e5e1cdc42387b10f861fd432686cf235e115c249842b0ad60e547d2803322f23ee42998fbc8d9f01ec39688450e9e1cd440087a70e6e1ec43fa872f108e1f0c142825304ee3e2c14782210d9e3e9418a84688c9b150c28a868f1f7a3ee4299856b08560e547d285b5862a00cc19844799f663ebc18b805708f23e7429e85b5231a1a7c34b8f9f1f7245ec7c5807b0e6e1cd43d888010faa1e0c1ab919d08ae094c3a446458ae6170a2dacfaf0a7a015c18b864d1f3e16d40178f7922fa11748d345b58a7a051402b831700ee446439787370e6a211c3d8880110221f543c18357233a05e40ed91871f76191426e856d0b6a3edc8ccc53f0b85461e29e814502f2076c18b91988c9b3ebc29e805722f63e2c8c3853d028a015c18b807722321cbc39b8735108e1ec440088110faa1e0c8ce817904b6076c8d044799f6611e47d7805700f61cdc3d887d5232e193223ccfb3230a3ecc2a2814d1f5e015c11d8515031f01ec39b87b10faa46b40c784790ad546b68cb8fbb0a8a0c5c13b8f8b08ba0d5c29a8fb70ae605f42e151aba3021b340d590530b4d46867dd91998a82467c27885df09ba16d48d045338bce1b34317430d8cee09dc7c5423b9f663ed4186823b1f3a01542998f9f00f60cbc39788470f8646643bc83951f4a0c540198331086e19e47bc8fbb04c2469e0928f8a8cf30c5433c519980aa05143978735108e20043e1878302f6134429d8fbb0ef20e547d2867980660cc48bc843708d23ee41208f788a6701542a1831f00f61cbc39a884710021f0c3c185330cf2096412d8f8b1f7611bc8d54679828a05ec29d864da3263eea299c53300aa01ec39788470f861cd4400878323321e9c3268f8b0cf2096c7dd846f235d19e602a814502f6258c1478c5f0a7608841ca8fbb08d23e92326c05500f61cbc42387c30e6a20043c191990e5a21143a787a70e6e1ec43fa8259051e088433c453380aa01ec39788470f861cd4400878323321e9c0a2854304a614cc0bd828f1f16134429d82211f7646b43268469234d466602a867d0d123ef47dd91992363094c12c91af08de3e2a8ccc14502f605d429b81db1f6e1bb42e2423b847646160ca8f9e888f04a47bc432f8d4e3ef211dcfb5065e111c11d4841886a10e47d288411ef108ee11d8f8b0a8642d41ca8fa5006601f439788470f860c548c242438eb21d9211dc14d065e42442a1831f1c1a3824029807b0e5e1cdc42387b10f861fd47de919904ba3eec34d91af08ae124c85a83950ace3e9418a803308d245e421b8fb91ef2179c121823b0e1613ec37881b305a546be2a1831f06ce19dc1ca85e71f4a46a47dc519980a601ec39a88010e5a21143a787a70e6e1ec43fa872f108e1f0c14782210cf215a48ba44479f6a19f4344868f1f7a3eec7dc85e722764662197c543063e094c22385331f160cbc88dcfa51ebb0e541b2432f80660cbc03e8e0ba2361f0a326c31f023e0d9a197c31500660cc4197843700fa10ac1e18f790e6a3d7406c880100821e9c147822101f914ce129805300f61cbc39b87350e5a211c3d88801108a1f0c3fa883f0f4e1d3c148828f044219e48d68fbb08be125408a82f71f7a382c3508fb90bc2193c326853321bd46b62a1831f0cc646ae34b83671f720e547d291a9806645e233cc053050a1b3c7d2831500660cc41978469085610dc1e18fbb1ef23d7422f80410cf2044a367c0ff0a860c7c1ca836708ae04ac2498113009210ac33cc0cd01f911a6019833122f210ac7dc85170cf1111e129814d0a860c7c33e86890d1e3eec7dc82770a2e179c7c584fb00a601ec39688450e9e3eec7dc85e70a2e3ef42a18e0d1c12426422b846908d6044c0678f79088e12dc2bc9198888f111c367862ea34f0e547d251a5828a14ec130817a861b0c347d951a18b863eda8cec1450a7a05ea8bdc14504b215be0bd917b0ef50c367d78fb5061a46847cf856f032a3e722b7cfaf00ae0c5c29e918d233a46847cf826d0a8219f402b856f00f5468e0f08178a34319f402b83170d121a3c03d8fbd1f763ee439b87350a82179c3d888010faa1e0c8cf8f9d234209dc7c5845d06ae14d47db86ed02fa17128d0c3170cee44ec22b8fb70a6a0d5a8cfc317028a14f40bd835704a6115c33b519d9f1611748be519b83b603022b7c53d028a0c5c39787370e6a211c3d8880110221f543c1835702f2115c0ed856f0ced46367d7913180ae3eec8989196885b1f4c8c88178861b3ebc7da830d1f3a14f40a28057062e01ec39b87350f6220043ea8783232e0d5c0bd81791f76115c12981db03c610b22b7c4f10bbe170c26e856f1f6d10b67db917723190c360ca8faf00ae3e7c03d87370f621f548cb8fbb0e5a21143a7873510021e9c3fa8545029a10b47b5830d1f1609dc0c781f12333173c7db430d9ed6465c7dd814d062e11741ab84950a6a3edc0f8913f04a60a4408a830d216f1cac09e442d9f5e015c7cf807b0e6e1ec43ea91971f761fd439788470f8615140a68317015210b47c58277031e11e406590b71f4a00cc8c2c331086e461285bc2770a8a053418e8519008a0d141a1842b09720274249802908ae036406d844f0d2e)) (q (ReplayFast.packedGroup 6 0x10a27d2c44522953e2e0a281eb02f10cc618a83309e2b05140bd4e0d85da0b4a216c1450e9e07ac2164e098dda19c2299c06b029a09dc89f407d8a3a14ca03dd1451e2a3e9403d855500fa066a40fc0490051193e3d88737000101f603d83910002115c3278faf00de01ec1c88e0d1c121cdc3d887f5103e3ef48488f8b1f7614b4342855b231e124c27e85011f6a10ac03e4f8b88ae193c7d785511f153ef641f881f00f6094c1358fbb0a5a1a14869464f80f60e4418b852f00ae193c1ab4fb98a021a2c8a74fa59f4a0c7c03d85552126066a03ecfb91f7a1a8c03e509380de424a7d2c07b1e2a15547d7819b00ae01ec1c8864f232e3e928c1c45d06ad451603d8555034142560a291829f6f14c48bb4fb380d242627d2cfbb0a9e3e2e03d85d70ba63ed47de8fb70f9715cc37685be8f8701bc84a47a98ae61b342ce4679a28a1cda327c07b06fa0da61b487ca80f719e403d836b1f66150c18f8f8b0f52017c3e18fb31f4a1a7c7dd853b028a09843528fb90bc219f422f864f1076208c3c0817a9f4b3e9478a518da23e01ca7d2cfb30cf201ec1c38fa4a097150c1b2c31f06c93e2e8258f8a9f3b0c7c036846f06cd1ea67d986790a860c7c03d836b0f523e727cfc4b9089d0d961b583648f871f0c0cc4f6b80aa14ec341918c8f873ecc33c8543063e01ec1b587a980de0d923a9c25b21f21b3a39fc8450e7d1cd601180c08cf33ebc03d837b1e2911e642c87a90565111e3a988230e6501ee7d9807b009e111c037806d1f3a3e2c78a8f9f0cf219f434f86a51f763ee4130853b08be1784327883b107e208c3d887330eaa11e233ccf9f00d23dac78a806d1f1601bc7ce804f23460004130872f0e6a3eec42388010f861e0c8bb84c70cf23e9611d8fa49f3f01bc0348f6b1e2a01b40278f9d1f3e3e2c8d6c259234508ee2a1823aa34705140f08001223e05d2223cfb3088e01ea8bbc14523453de62f38670888f45dc09384471f3a45dc0278f8b1e2a3ebc29e831708ba0d5c3e588450e5a04a47bc8713805e01e2223d177009e01ac0338faf1f163c547b5845d088e00bc067871300e9460622e9180a34f14540e35193845610ec076474f8a6a0fd41aa47138e5a21143a787370f621f5439788470e260c5c1ab810f06a6134c0568014a2ef3e7c7d7804f22ee01ac032811d02363e7481d8fbb23263e7c78a8f6b20763eec2a086770bce3ee434781231f7214f47cf8f79049a00bc1158a8322be468605b9118a33f13c42e15181862e46028bbcfaf1f163c547cf8317009e467c0008f9d0e6e05fc3d887d522d23eec22e83570a6a3edc8bb85c4a33f14f48bd51818a7a46048c8c259233901ee03d8f14a31b1b3c2f0864f107a1e1222ac66304fd1146228849d08a940ee031903aa30f198c23b51858a8245621a2c31d068946063838356a2fb02ec3e7c7430f9d458e27085c2a26312b42538470a25f00f421b80cf0662044c3e090d7908a1d3a85cc4cd098e09640bd430d863a0114186503ba32e1c1c367c1450d9d3d7622b86748ef713b427780288e930c5c1309169233a1c1e8c887d28daf015403c456f8f86211c420432f863e14540228395061b0f741a1427580a601e211dc5190e9101ee7d9823b099a131c03d82751f760c347ce832f00aa096c2b7464d8ef60da6422872d00010c3603d830d1f5e000439b87b10fea151433e84fd0ad2193485c430da26209d68c9807a84e3194c27d418f80ae465a03dc4cd098e0c340c7807b09fa0c340c7854304e206547cf80010e6e1ec441f8fbb0d123834704856b072a3e942868fb904ea094c84883691f79192e2f582d286d300cc18f807d08560da486b42758992131c32586e31f7a1b343834271898e0c340c784cd04e201ee7ce805500f509c6000872f108e1f0c0a684fd061a063c2a1831f1c1a38242b583951f4a00cc2868fb90bce13ec2b985770dae09c484891af0ce611ac18586ff0d9a1c32138c27104ea0b4a36bc4fd09961b5c318862f05d610ac2d183b90659063e8978faf061a13f40c78f9d00ae000426684c70e6a20043c1817903b640ea0c7d185029a3ebc02b818e861b3ed42848fa5063a0c342a18f5c861b3ebc186912f8a824632186c0571f6a141c7dc80010e6e1ec43ea91971f76179c26584c70e6e1cd43d888010faa1e0c1ab919f08ae11741868f9c86d3115c1b4511b8e6e20f63d8883e9023211c40884dc8ca314e418b916908ca1f4c3288801107920de4228836a1733ee43508fbc90831cbc03a447980ea001408944698046029a11dcfb3047611a423c432f865e3e7a326c31f06ce193485c446988d2150c18f856906c91936215884088d311a47dd864d1f3e06547ce814500aa14ec03dc07b0e6a20043c1817903b6150c81dc1e30c8a3eda326c4691f76000439a88010f0619347ce87a7828a0154367c53b225d1936000872f108e1f0c2348fbb0d12150c28a8e0d1c1219341299091216a0e547d28315006645e41988fb9085601f47de41c78ae6168203ed1ab23021b340e681c722c640ec169400180f6000403e464d8a8614543978735108e20043e187a7051e08842b5864d072a0c547d2464d8a8614542b583951f4a00cc8bc83311f7210ac7de86cd0b4d11a62a1831f0d9e3e7402a807b0e5e1cd442388010f861e0c3d384691f3e19e488d4469a362) (q (ReplayFast.packedGroup 6 0x42541ab8fd103263efc28891e724530cc48868419078e1f6c3eb522783263efa912d0c31ff5488e1c68f50a42714648fa50958a6e42528ffd01723fe47ec90951ffa02e3d447bb91ff1fb6488c2e3921b032a3f42911d1ff1fb6485c7a8805124431cb4039521da42e1464024819706863efc1dc81bd0131485e7a88031032e3efa8ffcf51202e47fc7b39217005600c40198fbf1ff6146c90e872d00020dac1c68821201948767a885c72216486c90e8fd12006487e03790c2a42f47fc7b38f51202e014490a872f0e5a42ec2e3910b24363f442a2921d2006485c0c9901b1f7e48649049018a43b473c3a7521b8a6e2022904c2292411486628b86a10ad5485e80b83972427175480651ff9ea2405c0f28051005a020490a872d0e7e02ec1f783f5242647fc806521580e63d42909cf5100a2405c1fa90030ef201bc0398fd10e5a14dc2e38808a4230a04039520f80da1de2906c3b92417144488651fb8a8647ea8fec537005a47f2904c50f02b544062889100a40f14d4016920587d64462901c0f9049548061d8857ca193432414751ff872e400a8e7cf51239e0dcc0228ffaa3fb07ac8af51fb872e45528fcd083201a47de1df91b8a3eb0e541a151f3805a47ba8e7cf5106d60ddc1b991cea3df01448f751f18e6e01d28f7d1170e9d47b638791eb8e7202628f4c3b90829479e01b81bd220d479601e822702b5478e3d28292a3c3017c12c8f14a3bf084c183827ca3bb126c23a51db85d641728ecc0a307c5475e07c9036a3ab046406f4721807e14448e882270f921c840ad51d3837a472a8e8c4370661088e2e98222a39f40347fd85191041473622e837506ad47268e49012a39714448839081066147262e990168447452c80b41a58e5e1cb485d85c702b6441c0bc8f1505be088c0d282fb0e321e7413243e980aa1c4a1f1c3e3093e0fa242cc6ed10b1471e29e806303c60fac3c251b9807a46e28e2c1f10a96428a086c0cf02193ed60308fb4a387183c27d51c18ec204da8bec05d0e9e07948be51bf8426091a8dec1b309f546ee22483468f8b14240408039038202643e2910ca37310dc19651b78d4245fa8dac7ad0ead3dae02d8f6aa27f1a7489f51b38bce1a5470447ff8ae61ffa8d8c0f301bd46ae280868d0ab5435601c90d4a323143419847438e8602ea3eac1e10fa946068608750972f2f540858b969ef3150434b8f78a2e3131c88647438e861c5a8b7c4b922d3113425683e0a2cf1174667516181021c528acc449207d44e666e810b18bd443e1d9808a9c0f380c70384b68e371c6c3c15101877e44327dbc05b1f6d43de2988178a1db1c1c8c550d5877e440285cc53d03c21e163c29128a093147c1a14fb9819a1c527b5d1a30a7a07843c24859a0da38223eac0bb22c205e23c2c7d50f0a05e2426c74b00290d9e2a88366908f02ac38a48458a3a46aa421c53b221d10a682884289077153c89c483980aa457a415c37d22cd05760a1815c885b14d4216475380aa1d4a328c0610ca1208e031918090430c748b7481586f23ee2409c0511f6d202e12d8f6a901301548bb480180be42e23ffc31d22e11d2603187488ffb0c5c8b447fb80c646423fcc14321a91fde35a90ec8fd31af487b41578286055a0adc14302b50cae18a832a865b0c541964333862a0cca0bac14502e90d5e18b835682f305140bc4177828a05da375c6b70dd51b9e35b86e68dcb1adc37247e78d6a41221a9c31706a50d6618b83588d971ad436546e98d6e1ba23dfc38522b101f634a807c8edb1efc3b647618f7e1d823d5c80b0f551f7640588088f63202c3ee471f8f621c7a39bc7b10e6d1e2640087888e37200438d47d390021f4a3edc82b0fb5035e42180d68f2f210c3cb4571909a15c23c8c84d0f211c6642687188fb321343ec47ad90b21eb23cdc8590f351d1641187448fcb208c41d41a9907206a21d7c847075d1cee423873a8e1f21143874571904215c2289c8150a25137640984dc89331ffc24c47d78ff612623d6c7f709311eae3fe84988f231fe424c441b8fd2106a3c4c7e708351d163f2841a875f1f5c1d742b38f5a0aca38cc7ab056508463c8821083531e240d440d78e8a035a00ac71900291c5e38b80148e1f1c3c00a471b8e36005238fc71f002945fe366851d22fd46be278859ea34714f4031919d87da0d523a7c05d0e9d462e031919c831f0dec0c75155863e45528a6c14b229944de360913682b3142c0ac512980c644a236fc6bd0dbd436618e90d881bf04b406f45f38d8217ca37cc6bf0df11bf635f86fc8dff1afc37f43b786420eda0b8c14b02e10d1e18e83468afb1b0c2be46dd8d7a1b7236dc6bd0db51b6635e86d886cf0c7c1b3421f82a2087a370c6bd0dc1460e17486c886870c741a14341863a0d027cec54d1f3943ce18490f2a12301bc84850bd863a42f282dc4bd20b545be1eb8342a1270b1c160827a86a314bc18b918b06a120f620e847083b30e1441e417b8a620514849817a83a7074c15c81d89f7b0e147de5159807a3ef28a5c549216945162b9859c861b147c1865047860e411a3c2c7b10f0944fe37686749c13151c70450fd89921922869c4c121b520f601e90fb20ee3ef23aac83d0ea9424e889855a8fd721343f54fbd862a140c8b74fbb806601e27dac31723053ebe2a7826b22b110a687e84b701b6) (ReplayFast.packedGroup 6 0x1cbc3968457211242ec2e390d70bd23efc8978f9722823d9c8fc84cca28304340c98fd102963d4401990c700fe010c043802901b23e1406091d103b6131c0bc512f821a065c7ed81931fa2052c7a88033062a431c03f880104b244bc88681131f0a0efc066804722823d9a2f4cf5100660dac8bc9019021a15a42b3807f07e21444880815b23a20cc47b382211f0a10ac0438635008213e42f4906d0052130406c8474a18f0fc4086853f00fe3d44027805300aa015c7cb8fd1200607c48639090a3230df48ff515980ce471287dc2532027076c39ac0650e6a0482086d013021a01fa7dcc0791ea13dde018911d24793b760618f66908f47243bb47d780d2452a33cc02f0e26382c7de446988764642086c5db018e403206bc055028a00cc38a83ad07f61c943eb407f821a04a47ed80d71ea23ddc028807f1fa211a48d68f9688d3048c0864445810205d40f4c0b902021c5206bc0d721f63fea0f3c72d0b8e204a06bc0d71ece07a48099017201a488c0f341e99ea20e440f3d23f00fe3f447a88f770e5a171c0f388132025079e39987f30e5a442c06b8f67021a012403f8fd11eee0fc429f8519202e403491191a320060e541a2842b06c2115c249867d2205035e086804900fe3f447bb8f5101ae404c29881e722b2406428083910d1648d433c855a83cf01fc7e88f5101ae404c2988f7706d648d439685c700a23c540f481e71fb5088e275919e83d301fc7e8810d04b2048c7cb41e78252043206bcf771ea200b403f8fd100a21114801853d06f6035c1cc900d222e088a06bc10d1ea21114801837b00fe3f4429e83170a323ddc040802d009203840a280511dba0d0c1dc92350e5e1cb439d87150b8e442c04c817923163ed41ab82e503ce07a4106845901ae0aca222c519021a0fc429f8049072a0d142208445094e1de41b0806d08e91116086851900920e541a2844523ea0fc429f8f771ea20204016808d00a23b7c76d83e51f4a0d8426085c503b601cc397872d0e76171c90e8fb91fb5043603f8fd11ea23ddc0288f85005e11a47ed80730e5e04348448f97108e131c29e85312006404c0369225244f00bc1c391d0908f3ddc7a8805100fe3f447c2802f244d043639690d70b8e1cbc0a291e104b2033c2688175108e0432913c0730e5a171c8bb5215844e055a7dcc07f1fa23d447bb805102f205d429e825920063e5c1cb920e88d33e142348fb92025467629392329f7301fc7e88f51005e3ddc028918d1f6d11a67a8802f1eee0144039807f1fa23d440cb8fbf07e214fc0178f7700a21cbc39690890b8e45dc21484c70a7a406480185170d4a11a41b5856a88d33d4401783f123a23fec1ca91028853143c11780730ee2056a03fc07f20263ddc1f8854b1f723e5c2348ffb032a3f6c9138f510a3201440188429044e48541148f850e5a4064224804922160d141b583950732400c806845d07da0d4a234c07f20263ddc1f8854b032a3f6c0c98fbf08523d440198f7700a201fc80990fb00ea1cbc85d81931f7e14448f38f6700fe404c2348511244d11a61108f5100663ddc028807f202643ec03a872f21764224198910d08560ee48e88f850082064c7df9107036a11a407e50fb870e3d427dcc07f20263ddc1f8854b032a3f6c0c98fbf0852089c266c1231f0912562f5821e88533d44018805100e61cbc85d920920321cb4885815b02ae131c28881bd1ff63d9c80b900d044609a690c901a84473d44028836b072a4674801407f87e2152c03f900300de0d947a88f7700a2088c7fd803300ee0a0440e82690a061cbc84483312132115c7de8f850852122c87d84d322f2406421583150aaa12540d08047048a03247b380fd01023ee224ac2231ff60fc42a5807f200601bc1b28f5100663ddc02880770e5e42247de81291f0910a67a8805100ee1ccc3f984950d2204a47ed426984460fc42a5807f200601bc2aa83a52169088e03f900300de088c2ed8393201901fe2978f5106fa3ddc028923f0e5e1cb41409089221620741ab807f1ff600cc28190fb09020cc203fcf5106fa14bc7bb8051247e1cb48858fb51f2e01ac1aa83ed201a0d5c22b872f21760c5c2148fdb032209a47df814300621fe491e81b51ece01141eb807f019a0482214cf511eee01441be923f0502207440a90190a5e1cb4885835507da40347da8f9706ae115c39783170aaa0a1434881a10ab6133480d8429088610fc2248f85005e03240358f511eee0fc42a580511dbe3b6c7b380810e2a033492084b70af2170c0be812088530fc476f8edb24760f4c1e6842924831bcc261407f8e2a01fc053523f80023d4291ec50523cd48ee293804b068d48e638c87b5062148de27884e10c6948d6016805100ed48ce0258344a46301e439790bb23cd48be1dc910ca40b0e4c91551ff903a4726140800087e30fc48e451c78a22474280bc519073248aa1f8cf5123fe400c1bd901723fe400c29a8f5100ae0fc47fd8519240a3f440f191c702f240343c18399050248ac03b802d1ecd48161f88ffb202e47fc80185351ea2015c0c98fbf245e00c4902900ca45f14641cc922b1ece3d447df803100ee1cbc85d81bd23ce055c287819520323f6c1138f85245b01248ac522b808a20821f8d01723fe400c29a8f5100ae3b74019911900ee0fc41f5872f0e5a422485d85c72216)))) (q (q (ReplayFast.packedGroup 6 0xa427788c525824b241f288c1258a0dac2c284031b02353c03d8e87012a4af2960c2bb059a0754097812d063a00a427388e5096a128c1a183e5025e04b418e802909ea13bc95fc2cd0586170c06381f2a56f0aec16681d511ca04b425582c3025e361c71992bf0052052c27384ef09ea38440de92c11cde4b1474788c5258e22f41a592b711a21df485d923d23ce3aec287856b1dae16fc32d86a10df94b1e0a582bb059a075425a84a3258e23041f292c98732066a963c14b03360e642018eaaa58b42d4961c39503354b0615d82cd03aa38cc0a58e111b0e06f425a84a3064a13341f3876f1182171c1df8eab256e3a3c841819aa56f04bc29e8063256d4afe15d82cd03aa23946c38e33063e3a3c031853d063a39bc01c812f1ab20dcc03b872d0b8e4ade8bb919b82f2466c6d648e5825a04bc0a6854b00520c7418f84f311ca361c7378e8f007245947088191032639546ac8ebb0712015c297850300ee0a0440e855b0d0e16fc77086ed1db5459618e8e6f0a2200e418f8e8f1ab20dcc95e48e5894612d418e83e7257206fc46192bf256e128c25a831d07ce06fc46192bf1afa00fc18f8d7f0a16152c15d85871b2a2394370921906d6441c698877700ae459295fc1bf0a160c7c18e854b0576128c01b83c31cca175c73585871d022394370921906d6350c95ec05724614ae618e92b90382230c1e18e0103264aee2eb8e6aa57335d40c992b78bae360a45ac12d025e22d44598028a56b06fc6ba47e989760bb43f452b3812e04da958c17d0536067a957c0f9255b0a8409552ab86460c7c23952a98a3e147422552a7a0ae1b2a952c79f0f6d4a8e36192a18af212da94fc14f029a07ca94ec6b70f214a6e20e844ca51b09149465299836207e294bc31d06420f7a94ac6170c5213ea275c4eb09be18d2949c3a5073a150c84c52918fc61312253c4ad094e11d2940c6b525014a3e153928aa43b0ae415a817f24394a362928170a51705fc0cc52898536060c0cc5287861607ee32d84c10df907de0fd82c103ed4a16260865b08e94a0e0be827ea503491c36552778cda49da5fed281184a0a2c5fe5281851a0a1c62f527f82fa424c0fa527d8a3605c293dc30b0dfd49e62d89274a4ef047c13e5275860a1ba2939c797046544be070912ea4e3090431847af8d6e18fc10587af0dcd488e05b9222a15b02a4856526f8cba1bf2936c5b10dd549ae0be81f4a4d3082c1448232a4cf40ac90b42b1856206dc11952658c064062931c3a9078d49860c49146a4bf17d48c1525d85f21b9a92dc8551fa148ce2ff9232a4b30b8c30186c8a4af057c10a82468137027c04d525583560c2c0fc5253860a485a928c15f048d493e2d886e88137026c014524d817e0482925c15f0331492628f8344a48f1eac4294729846a1ca43f65245889e12b41f252438b0e0ea436587b18f620f12920c3a9078948fe07c844e904b20942ee523384164062912c17304c5406617190190d91488e17e810b0c8204fc13287678f3e1d9a06fc42101bd487605f81f2a42f16bc37451f98c7a1b9a8e7c2e90afe1b2a8e4c15f233e46b636681d0a33f057c1245141883a11ca11bc797046d44be2fa824aa22b0ea41fd50d780ce00a2864c0a303a9431e85483faa05f0c1481786e6a0e715341b0503982a6073a80dc08d0afe07522dcc5b90dd140668398234a01b216c4259058a0070b1c0e84ffb883a112a7edc5fd0d913f462fe91829f7f418c36443cb812e0f2a7dcc6470dcd3e5e17f863f0dcd0f2e1938f970eba0f2a7cbc2df012e03ac098475d8fb61d723d8c7b110a53e1642887db078d3d9e0e781af0b393d462258edf8092412276ec51d0c6213c42ce4e0d81fe18ec13e483982fa07ca2f4c05506f614f403c911506ad133628891e6887f482411490c887e301440394269908e4792086c04101f901fe1f8807f087e1f5c801810d04d23f6c41c84cd218e14fc7a880790e5a171c70685c309c20a9c2b54269907217a426683f1087e431c086853f1ea201e439790bb241209a480c483987e201fc21f87d720060dec7a845e987e201fc21f87d720063d441bd810d1f7e065c7ed8f5107e201fc21f87d72006064c7e8853d099a431c7dc88390e5a076c2e3910b1db913361f8807f087e1f5c801810d1ea200ac0188033005e00b490b8fbf1ff63e147b38fdb0296064c18e8087239e3f444118f9700ca40e221fc43f06d648fa21fc10d099a0e54801807f1ea21cb42e3843f006200bc01692171f7e3e147b38fdb0326021c7e887fb1f2e019406c90c4887f0434266839520061cb42e38e0d22160e64806836b218e01fc21f8fdb032a3f4429e918b239a17a2706d0c700fe0fc40ed81f11fa2110e29e8178887f0434266872d2216171c1ca900306d6431c1f8853f00fe170c2e284f10af215ec21f8fbf0326435c7e8443f821a1334142872f217615a42b3807f07e23b7c76d81532412066480c915906123834221843f096e1bcc80d4e0d8c6a18bc1098e0ca1af14f476ec7fb231617a61ab85e91f2d13367fd8f5100660dac863807f099a3efc28892311db913367fd84cd20063d44019810d06d6431c03f8193032e3ee47e88fdb0e5a14f42e3910b23c205e478a83571f2e076c2f4c25308ae1cd2266cf51006604341b590c707e214fc03f831f00d20e5c7dc9099201a) (ReplayFast.packedGroup 6 0x8ec7474b4f80ae0dec0c783571db60a6c22b918491cb0aec1648fbc80130aec16681d50b0a23940048d310382142496492d307864ae46a1804925960ee425184b121b22d3c22752d3801223942c282bb059a075469885092592452c6a481c100564b4c95c81590ee61cf496a80c71a654b560408098a5a712d4251832506de0f9c59c52c9801234c428484b509464b4c19283c307ce4b22969cd4307324b2e2eb8d52a5930dac2c2800905760b340ea8d310a1207040638d330f8a0aec16492b91a86054c0248d3506763ef65a480eb160a091c1528b4b09162d32284c5d91a9d00264728585005600242848d7f0a924b246c184ff1f7a4b2c3bb90b505020dac0004fbd805604b409790c5008e35f46b883891f7a4b3632787c8a59300242848d7f21064b22284c0090b0a0dec015805700ee1cbc84490bb0a1235d428592ca8a1304b409790c5008e35f46b88509244d4b2e95a91071ae94aee02b812f018207c46bb83bd8a7a21aa004c8e50b0a00ac00483bd2576015c96585d71b524adc0ed81f11c5e14f40bc886b0efa0dcc85d8e6b02b2012c70752cb80ae00ac2eb92cb1cd6012c7078159242348443bb52cb86e61f1295dd2bb0bae3a2a95dc549216a0dac1c992bb018e175c6d452bb8f8a4aea6e0d11f246921be02a853110d5211e1b5838f0fae3a2a2b7c84724790ef600485d90bae3a9a004c8e50b0a00ac2b7850b23ce1ddc140886f25a2142c8f3877705021dcc39e81c100560ef41b580730012014404c83c11b810ef628591e70eee0a043b9873d038248c491a800901320f041de8da71d0e0e543eb486f8ade142c8f38777050223942c2802b025e420c4379231246a015c02a8da5259a389a437c86f0a16479c3bb828100564b2c968c05700e54b2e15d81c1059a075474b81530576128c16484b1070e3994024824f1b8e113c1178439161121be28591e70eee0a043b9873d038200ac4378dd7813200240394dd386f60e34743486f8a1600ac15d82cd03aa0f0443780491ba60dac1cc83952462015c7434dd38782142c8f38777050207045a7800107e20dec6e0cda70fae3a1a5a7c3b921b214fc15d915324321a9431290e925a6397c1138dd690df0f0c285853f077a21bc90c8e8090df0dac1cb923100ae39922b7c8e50382161401582bb059a075425a812d094612c409792cb25a24314023851b02ca065c1f38b4f0ade0f0c7248e2300aa01cc39685c70d9e39ec2f38697089a18d22b7c53f0576128c5828dc1211648641b5886f1b7a370c02a856e90df128c258886e9b832c1425184b110de2c1416182c91b8637046e98b4d0c620a242f3827b1631374e2b4838716712d3e25184b507ce0aec25886e108a64b545828b4f1692180c0758dd2a5ab0f0c7248e771b8608ac969c58716214b460e0802b05760b340ea84a3096237f40cc805525a61b8470a92d507720f0c9688e010ad2012422790d8a5ab14fc25a84a325aa4b5c1f391530d4e386296bcb4f1c321a9c5a691530bfe17f40268b0501f62d22969c5170d4a4b4496992d58bb201ea969c53f22a615ac700836b0adf14242b7910ca5a314fc1e183c11c02454c03d52cb91ca064c96592cf825e4b360f880c0a59707042c2802b1b3a032c04092cb0e5e1cec04c83c31c020e648f452cb80560fc23e2c3c30f89239647285cf1ab91e3685d878ca573350c0258d3891cb0b3416192b903f2161401588e52596142c2eb85cf0bb23afc6c48ead23f63a4c02b837b24614b2e2e78e12a573161447285cf1c26362401581590eee0a046ae84b50956128c258812f07e2240606090be91cb161415d82cd03aa12d409684a3096204bc862804707ce173c7398d891ba20f0c0e08165160a21be075844d16911616096812f0b0a23940a590c5005221bc48081c12599240625184b507ce0b341618d871da64ae40fa8e3303c6025c48052b98326174c75d486f85760b340ea88e5025e04b425184b5218a0f9c2c282c3118221bc6c38ed31cde0efc75592b9116a4af606381f8a57307948b2c0c71b5921be15d82cd03aa128c25a812f025a239486283e7029600a40a9858505864ae40fa886e91cb161415d82cd03aa04b4161812f11ca4ad446092cb03f207d40a68029063a4af48b252cd8b9e36228b2cd8722ca3842965d2b5025a04bc45a92cb10de3b4c70881e31c6605348b2802890df22d409780c1025a04bc963814d00520c7443752cb916a04bc6c481e5018235ba95ad2cb256a361a472c58505760b340ea84b5025a0b0c251812f07ce0c74014814d03ea4adc96388b5259623946c352cb837a070470852c7a58e07940f08e36a58f12d425584a30962367c0f190bea56f04bc06048e59aee35bc6ba81e1037e22d22c2d2b705760b340ea88e5025a04bc2c281bf038235d40a592c700514b262ec8d80a58f070418f8d7f025e04b40df8d75218a35f46bb92c700c614f4698803306e621aa963c4f309da4b0616682c3220921ae09780c103b6457a2c2c2bb059a075447292b70b0a128c25a83e710d6230495ec0c70779230e17b8310918304b409788c1118600a21ded2bd07820ef46be52bd9b020f0c734486b859a04b4161812f03e622d44378029118a21ac95e88c090df231c461886f257b02dc6d183c31add161695b82bb059a075447284b5025a128c097831d218a)) (q (ReplayFast.packedGroup 6 0x350c6b0850d1aba0b3415d82c309460b242588d3b03ea078c95b8d3300b6083c02381971a6a114c12588b51a7d083e69d8d3923ce40f484a415d9a86357416682c302ba064c0fa8197032634ec0f18d690d9a34fc0a58d43094612c46b0820f008e059469a8453116b10ec1158b84841f04b40978029116a081447a415d9aba145469c8e17077216842b6820f0a2a34e470b83b90b4215b428881bd02861b1401c831505760b24266876f032a34fc6b486cd1a523584124880f045214d40ae8d49064e0e5c5814d299a7e34e415d82c90d9a358412485e10452359434d868f161d083e69c8511037a050c18a8d5d1a520b341618d3b03ea078c29b84cd14861dbc3b981990122171c407878f050a081c3888177041e0bdc16d92389c2f385c266528d8d4e1a9436e4e178a2206f401c87730eee1cf43e392d5221a34cc8fd836f1a9115be00485730ade4a3470b52d7806200b46ba528d8a2a071c2cf853f057612ac16184a30b7e104c2b587030dba1a5c37e4e17801215bc3d4807d1b06354c735802d1c2e383c26685110eee0a049469231246a01546d492cf1c5d4a361b5837322963a2a70bcd531c2e14840e392d7251a01449678da8a51b14840e383b90f5239ac03b872f211244342868ec3251a46e46e5528d808e4a3296bce2f082601548a580771d161cb4063853d22d7171c4048da88adf002403e82cd0576073c2b7916b1b06385c01692d70a8e1f2c76652d7825e04b40a58ec7257e3a2c969c31f215d4afe02b923da22e063a8b5c00905760b340e781930ae614fc95f456f80fa002415d82cd039e385c6a990830ade064c69d456f9a92065c69f903b1aca15bc6b44e17825e04b4862836b22960e046a4836f1a850e061c3837b1cc901f600482cd025a0aec097807d1c2e0e048b590c5039e1ea28b5c36b22960e446a483711a850e0603e83810716353a1c0c12f025a01f41c090c51c2e0dac1c7837d1b0245ac03d8e87247a1f5c3bb8da705020fc21c0c38107120e3c73443819a9e0e046a14e1780fa0e4470b51558ba639ca859c2cd058604bc06090b322a94ae63978072a4e3174c74947a98a3e1ea287ed0a50335413e0ed92b69cb7031c6a74e178ba6357241bc08107ea45f22b7c5470f9514ae2ed8d4e80fb0024166812d057604bc295807d1a62350c28f90c5039e34e491e85d32176357440c85730ade1a2c6b08d690d9a167a2b7c12f025a431469c8505229e176c6a48e171a9d01f6004807d0ade35f48ff85d30bb639cc7348e810ae6396c396910b106e413c732854921321f2c2df84571cf61b8c29690fd2309413e297818f102a3bd473d8e7708ae46ca72dd235018e368a2b7c009059a04b415d812f218a073c2b791ff025e04b48628d750a0a174c8a785db1b1235fc6c08e178726452a2b7c56f025e04b4862851f0ba6176c709807b0f530f540e3407d80120b3409682bb025e19f4348868b0d0a1ea486281cf1c2e01f46c68e5b1c2a3ddc2e9805500a23b9c71d8db304d6471270bcd911c2e3ddc2e9805500a23bac71f92cf1b6901f6097812d218a0c74827807d1b2a38647bb85d300aa4b4a827c12f025a43148278d950ade3862827c6cd0a3e0c74096812f0b3e168c27a904e8f53128c2588e491cee3a049388e7a8a570024192852b0cfa1a4434586850f52128c2588d3f1ac235a46b292718a3a01f42f386cd24e2113277dcefb0a96151c71f4efb9dd6153c71b47a9801214ac00080330d0a1a2c281872f21120cc42e984811df614a429785310066140c198842b25920c7c3d44efb8ba600cc281872f21120cc421592b90e5a442c77a8efb25914ae67758eef00fa3b9a77dc5490ae60c7c2e9872d0b8e1cbc84485030f52204c02a817903b64adc2e08db70dda36d277ac05706ad14ae281812d0a56156c0ec8819103a422485d8281000234c469a8039099a0cc48bc8d39085635840238ef3848a03f2295c5290a5614b477a872f1df600047794ef5a1123bd277dc0011ab93bd6298852f0a5a14ac29485030aaa4ae43d48d5d1de735943e58d688f5300cc8d4910d06620ee421587a91dce3bcc3e58ef48f5314749698eeb0f523bea969c51d0bce01f47778e43259715cc89052c99d363a8403e8e96a5730c7c95c89bf1a923a6c75091a90d2a3a5a95cc31d063e0e825a7c51f169d461629686850ab545fe36682cd057645fc2d38fbd82d6073a5a7c3d506851dee096812f0ef521be22d85e88b0b187422740098012356400482bb059a07542c28b4f1cde361c01591851c22011c7de8ebb07124ae443785d31da521be95b81f110de38ca95cc00905760b340ea8585169e39bc0158d87230a38440238fbd1d760e246e78dad00a219e27dece6f1f7a0dac1b987791d1d3ef673791851c223ef4397872d2112171c96492cb1d1e4ae48cdc12f0a7a20248cd52cb9b9e39bc25184b1089a46e421b83bf1d560e5c04b8b3ca593015495cc1931c654616266877705024ae475d91851d1e015c1b98076a57313343bb8281071248d403b85d31b5a015476992b703e238ca8c2c4cd0eee1f1c140904b246a44046d691fb1d552d3e015804b00924ad47088d591b9e2d3c7de50d980a601ca7dec00107e20dec1c683911b5a3a3c75591fb1d752d3e6c3872f0e5a42ec8859107247a4854263850f1d76395476b86a5169e) (q (ReplayFast.packedGroup 6 0xcdc11d83670caa15be30785f281f7083c0ca904b01f50f2e1c3838d1cd103ee01c80fb1d6a175477740fb91ea12d401c84a321860f84097812d063e083c0a680290056002425883cb1afa0004397908922f2363435086cd22fe3b7407d844c879723d4861820f00720f2c73480010e5e42ec266819300f50f2e01c88f5096a128c86183e1025e04b418f820f029a00a4015800907963924000872f2176064c16682bb039e38042d192090d9a39da1e5c3bf00561754000872f211244048dc8e13008e3742107c039041e002428a831f096a04b4251812f0ade15cc1e5814b218a00a41f0890f82c216821e5c009041e15bc2b980390a2a12d416682bb0946073c1e583e10b4115be2b788f5807223ae6a788738baa35722b7c039041e002428a831f096a0b3409682bb094604bc2b78d7700aa23d447583e1009a01dc39685c7212a21cc6c448eb91ea15bc6bb8055041e04b409790c5072a23ac96b8d8911fb01dc88f909491eb15bc6bb80391b0204b4097836b070635f486288eb25ae1a946c4456f841e412c2b748eb80720d9245ac0491b911a9602a918d212915be01c820f0012145418f84b5059a04b415d84a3025e15bc1f086a510e715cc2d081cf029642ba422c60f0be61a6c36e46a5805a0c7c096812f0d4a052c0148047108a015403b872f0e5a42242e390951d5a39cc8fb8dd0908b1a94097812d063e052c01480471c56388c6de83bf00021cbc84491b88d4b00b43528e2b1c4637f43bdc4cd21024402352c02d00aa01dc397872d2176171c84a8e13099a39ca2b7d0c3041d0f2e1ca83658fae032a107c03900fa04b40978d831aa63a9c717820f1cd643140cd420f80aa00b41df838300ee1cbc39690890b8e4434263880902f2413c6d4403980fa15bc01c8d831d7e354c016820f07961a947178055212a1df43c190bb050201dc1b590b31b520d943bd8049008e39ac2668e0e8d4b0c7c096812f029a15440148049008e39ac70784cd0eee0a041b280c71b510d961b292348797083c03e80391aa615bc096812f07961a9486290fc8d4b01f401c8d53041e15bc1e590b31b0636a475f8e6b0d4a429471746a580a20e1c8fe43cb9b96128c2588393089a360c1b583931cd610dc1e58e0f005a0024000872f0e6642243f9846923723b0c1dc86a5036a168c3668ecc8d4b04bc096831f029600a41b58ebf0d4a4adc6d481e502c22bd2352c009059a0b0c0fa85512132115c76684930cfa45fa1e5c02d23a5083e03e80390ade0b341618e8b257a01f401c8d530ade3afc6c1812f06f620dc0608da8807315bc166812d05760b0c0978039039e43141078d311aba350c1e58d49032607d41b78837256e34ca2fdcd771c6e389c41b8d9e841f15bc063820f059a0b0c0fc812f025a0aec01c81cf029606d40b0815f0326000401492c70e6221cc475890311fa1e3c1708569040e242448782f7051a0c442b6d0eb20490f2e0a5812d025e4b4a107c12f025a0aec1668039039e43140a592d3070105760fa92b6809b00b40198d7c807315bc16682c3257a013495b856f0012057401c84132106083c1c086a4841f080c1008b2b149216cc05b8dae809b00240ae8515025a04bc2d084f309ea00a402680090b46128c15d820f0dba04bc09685150b4213cc27a802909d2057401c856f07fe15fc16682c3059212c42b68193008e05940fa84530bf615ac34d80c704f64b1c352884515da2e9c5bf83cb175521161028af115d62ba457a8287064e3922352caef040a2e922fdc36b072e4adc000872f211217ec6be91a91b1917ee2fd91a91ce639948f98da28bf73a5c77391f31b6515b6004820f025e04b428a85a109e613d4014802b02ba00e42b6836b0bf6380470a80011c1646a22b6c2bb041e00240ae812f025a14542d084f309ea00a42d184a30dba13a42b782cd058615ac0cc869b018e07e42b645fb872e17ec000872f2176482473b84cd1b19083e063820e8bf735ec7268e491bfe015c2c2c5112461083e10783970ade0b0c25580090b461b3437f812f025a14542d084f309ea00a427484f102ba128c25885690b0a19cc7bc883b08e609b40cc804702ca4a6c31a4585859a15bc16181f9041e0e5c004812f025a14542d084f309ea00a4274815d09560b2425884710b0a01360cb8129009916162b6827b03320484023812a8adb0b0c1648193214615b4026420f8012168c366812f025a14542d084f309ea00a401584e902ba15bc16682c3059215ac34b86a5041e064c02680c703f2428c2b6c12304f9083e004815d007215bc063856d1dd638dc6d7853b041d15b672185371b6e083e02888090f060a04841838100ed057628a84a309620f541cc8edf068216842d184e90b0a454a01cc56f1aba34c416682c3007234ec0fa8537256e34cc040805b0faa0fd48418d48807315bc00485151a6205742d1859f0ada04bc09684f509e600a41078d43007204bc09680090a2a167c27a84f3005213c40c9804d1ad21a8442280fb0c6100e61dc8039256e064c6998d39010206f428891e721fe0262107cd431aba0b34161820f0bf634cc0fc81e5116917ee1dc91fb1a9214d40ca81931a7e35842868039062a0aec1648d390492050c0de822923ce2c443b78777101e1f1c2fd8332916b358415d82c90326065469c8d3f049206f41148ae8841f) (ReplayFast.packedGroup 6 0xd2401c806b08e634dc22e8bd51a6e117425584b1069211cc69888410f8a2eea3eac0a9007205cc16182cd03e6078429e8d310102013c8bb87d50f060fb41fa87d31a9e357442091971aca17143768d6890830d2469882cd057612ac258837906de0d2c6a98d430a7e17148a9864503aa35640e08af71047196c23847c58732350c32287c51ab1207e1bd88228bd311742f44731805e04a46b845858ba636221dfc4b50956128c2588d7f037a381a1decda903c238ba19bcdfd03c236720aec5732331055e6fe8fb71c1d03ee38186dc81830b34161815c80fb0fb40f0890280730b34161812f00720cdc03e81f5011f0304065407d8072055c6a780fb1d0e015c1df8d8100fa023c096812f029a0ef403d81bd032a394440f873100520c7473483730b091cc602b873100920dcc734481f9ca2372490892148e6306f403b92310e5e144485d8e69242a22d21dec03900fa03ec0c9808e866f0cdc004857300fa00e407d808f0a7e170c0ab8d4f1d0e015c1df82cd05861cc40f983bd1c551cc6004807d007203ec04782cd05761cc40c981ce8e6315cc28a91a70b3e21148844337807203ec0ab8dd31a9d083e732805707d60fb47398da30ae614fc2e181f1077a388a0abc157041e0efc2018336877f04b409792d7218a013219bc20f01f60cdc6bf83770072446429a8d892576032a19bc07d007203ec0478157077e0cdc1dc8009059a04b415d812f0baa103c73991a7039e052c4f690ae866f083c016803902ae0ee403e80fb011e0024166812d057604bc86281cf234e17542068e131d26015c88c84c72461083e0ab83b900fa00e407d808f00120b3409682bb025e34c41df8d43218a073c8d3887282af002403e803901f6023c25a812d094604bc0ab820f1a7243141f088730a7e052c28a83370ae6167416484b1081235a436687cb0be6276427d43379a9204bc09690c51a860db41ce8cc8841f0aec1668153039e055c69881bd001201f401c80fb011e145425a812d066e34d439885730a7e469c2cf9109108a012410790f501fa1e3e15081988e633524096812f1aba0fac5a388c5118e207c884433790e60aec1668153039e34c40de800900fa00e407d808f0a2a12d4096812f0ae614fc8d3859f2212211418e820f21ea0cdc01488cb087235a43668d60841f0aec251856b251a06620abc03901f6374c01c807d01f6023c0ab8d7f00ae04b4097820f1aea43140268d7d00ee1cbc844910d0baa131c6c4911907da4aec6b7420f80ae002428a82cd0576054c01881cf00ee1cbc39690892216482c6be85d51b1215cc8d3859f108a35dc8d1853d10d635ba0abc07d007203ec0478009096a0b3415d84a3005a1cc40a9877b039e055c1f08e65234e481c73941578072083c39882bb059a054c0e780fb02ae230459c80cb00920cec5a488e50f1e371a0abc31d05760b340a981cf0072002403e80fb011e145425a812d025e055c014814d09ea22f40cc80cb21ea232c2cf884102521e3a420c02d1c4e3a8402a86cd2462143c74b415785760b340a981cf005a00e407d8049066e0cfc59e80cb0f1e371c07580010ee2055a3c7c02d025e015c903923100ee131c39790bb02ae030443580eb1b7a37440be91c48e6300e403e80fb011e002425a82cd057612ac25184b10e62073c7038057005a145490380771c261cb42b991a72216167c884884510811cc6107802d0072002403e80fb011e12d409684a3025e43141f088f50326065c7138e4d00aa01dc397872d0e621cec2e3878f25aa425448048f5805a015c88b8057096a00e4251812f025a43141f0820f005a01f407d808f001223d403b92070e5e1cc439d878f25aa24060c9814b025a04bc48085730a7e469c2e1816102be076c0148929040e26b4146856913b923d601688f4920312d416684ab0586128c258812f03ea240247ac0570326065c70f91a30a7a21ac6d0484180ae243a107c0010e5a442c2e3872f037a06d40168039001201f407d808f0a2a083c420920711ea384c2b991a70b3e4424422890f9bfa468c29e886b1b39211618e853f025a0aec25182c9096204bc0a6912100520cdc422856a91eb481c84481b5005a12d409684ab094612c409790c507c2469c739910d098e44641f690bf10d6064c71b4841837a06d425a812d094604bc70190c507c2469c1b2ce93212a064c713420f807201f407d808f00ae015471381931c0505ae0168074811f12d409684a3025e360c6a98ea71d1600b41bb831700ae083c0b581bd1c1e052c86283e1073e39ac4d589ad011e00a40238dcb1082422438a80e5065905ae6c18d531d4e3a2c107805706ee00b425a812d094604bc1b28e0f029643141f0839f1cd62ce44d68029008e05ac6e58c1d01d601d4705832c86cb083c02b8377005a04bc903807724623afc39784c70e764b546d4886b018207c4717420f80ae0ddc016812d025e0efc73590c51c1e48c42638403223103ee01c807d01f63a9c10785d51d7d083e01c807d01f6354c7538d83025e04b418f820f029a00a40158009096a128c1b283e11cd61dec70785730a42243a3bdc3830ef50d960048573025e04b418f820f029a00a401c82cd0576147c86281cf0b420cdc1b240fb825e04b418f820f029a00a401c8009059a0aec16484b10a2a03ec2b991210326073c2d0859f2212))))) (q (q (q (ReplayFast.packedGroup 6 0x69603e8eab09a635640d28e11025e04b4862802d07263a3c02b83991d7614bc1b580790e5a442c7da8df100ca01ac6d68d311c6506966ac802d034a373c024807d1d56134c6ac802d07323aec28283931d1e090476b868b105509060d28dcf00fa3aac2698d5907323aec28283931d1e04b422480fd04823954348882a834b01f475584d31ab20e6475d850507263a3c02b852f06d634b4389882b0e5a1a2c348868522163b5c72a8edb1dea3ed422b81a51f5e38ca269c77b09a620846d6806917a92086269877b104237c40368bd490432ce4737877b002e01f47558d531ab200c40168e111b0e149c4104d539aa638cc59c8e6f0ef6013c00b807d1d5635646b08d871acb02040f088ea9ac3405c4108527033523ae47592209aa7134c3bd806f17ab3a3c1bd8d5889a71dec03e8eab059a0aec6ac8bd500ce01bc0358dad1d1e37c406481d51b0e00b491a80810e5e1cb4885817f09a6298c52581ff1535134e18b804f030605fc6a9871509a6468447b4d538202040c5c980b706a52f5603e8eab22ca38cc6ac877b17aa37c40368e8f0a7a34c603e8eab0192361c6e0880897ab38cc6ac877b009e01f475580c91b0e07840169235010223ac3964b398ef62f546ac803300de3a3c59c804f002e0b3415d812f00ee1cbc84490bb1a62131c297910d1d760ee40c98e1103a2441c05392b49a631dec5ea806f1d1e2ce46ac8033009e01dc396910b00d63ed46f84bd596721dec6ac803317aa38cc6ac8b3d1d1d2f567198d5900662ce43bd804f00fa3aac034806d1b5a37c40f080770e5a032447580811b0d2cf6027853d0bd237c40328dad22ba202259cc3871ab11f160f0825907e2447c0ba477b801201f40648eaa80fb1f146d68d5900a201f47088031071a01dc59e872f0e5a395485d910b24123b5c3bd8e8f07da44643a783530a723b4c22b8edb23663b823bdc07d1ab20e343bd8d87167a2ce4022831d1a52066259ecb3d17aa3a3a694c12d025e0534037802897ab2ce42ed8ebb1dc21a9c11d4b3d80fa384401887c51b5a014403b872d22160fb485c91190e9e0d4c71985391da6115c76d8ee104d644fa59cc07d1c2239bc288803f07fe128c25a83df0f8a36b43bd8d87025e35641c1805100ee26ac39781b52112029c02092271b9d26ae288803f12074474883407d8ef6361c096812f0296010c4818e3313562ce486280291cde0c7c74780630a7a01f46ac803310d501f63bd8d87025e010c0968b39029600a418f8e8f120638cc16682c31b5a07cc03e4b3996722f546f84b399672240c07f87c5167a36b25eacb391d1e26ac4818e3300ca3dac6d64b3d815201c259cc04f1356240c719806900da35646d68df1167239bc01981e10bb601dc75d872d0b8e05d412c81971ca92ce603680691356240c59c85db1d752ce66f88dad1c660b3416182c9072a065c0f98e5504f2078412c8b9293570e346ac49039ab2240c096812f06ee0e0c7478e6f00de4312481c903009e019c0378dad1ab23a3c1f681931d7614bc89949038ef6361c021814b07fe04b409790c500520c7c74787c51b5a0fb44d78193073d1f163bd80c31b0d1dee04689ab1b5a240c59c877b1ab226ac6d683ff011a2cf475d800900aa05cc0348065032e1f1259ecd59005a015403b872f21121dec4d58dad07fe12d4251808d07ca04b4097855521aa39bc86290bd00d20e8a3bdcd591c221dec75d838f167a38cc02a8f76967b26ac6d6808d00ce00223bdc9ab1b5a02343bd8b399c66019c01c477b9c221dec7378b391207356404689029673356402a8519005a26ac6d683ff096a128c04683e500ee1cb42e3910b167224041a14b39872a3a3c29e918b239a0d5c0bc82531be2115c809477b9ab200b43bd49ab815224a61ff890f811a032a481c3ff096a128c1f28377071e0e0c7478ebb1cde14648fa8901802e002247ac72d03c223ae0a2873f0b8e05e40ba80b909a2040438748e580d24ada423c377108d232e75690951c55231e74988c59be617a471b48c185d21b2a45ad0f110e740d4188484d87d60fbc1f68e9287d712d425584a30962369c85f83eb1b491f167198df11d1e3954755853d06ee45ea284c7c51a66213406385091ab1213643980390f8a34cc0348d4900ce34ec29e80651a6e013c16682c30a2a22d46ae81f503c621346b485410d3615ac1b590950e0e3ed245ac87300721f1445a8d32917b1f2c87248b58ae614fc05f85c290e71f146998d530bb6396a426cd371a76352425582c3059212c46b2828308f611941308b9a8fab213407647c580721f146a4806f058602a416681f300da12ac25887d50a8621cc6ac80cb072e173c6ae8d690b8a0d84376847490e71f146a487d50a8600e403782c301520b340f98873072e191447548738faa14543e28d490a8600e4036856b0a8612ac25883611ad21a6c23a48458a9219123eac52b00721f146a4806f1a76354c7db877d2112067c0cd82cd002e0aec09482a11a6a1efc6a18393229a42f41ea81d48a5714ac6a947c58152032c01c87d51a7601ac69b845d095612c41a484731a620b3415d87c503b607946ae884103aa35640e08a53016e2d52420c54b0c891f1601c87d51a7605fc01c806b1a6e117425584b1069211cc3e28d5d07ea2f523e2c54b0f8a354c32285d71ab11f162a584ab0962) (ReplayFast.packedGroup 6 0x1fe435c8d2c9ac30ee46a988469ab3015c03b872d0b8e1cbc85d9089001215cc04684a3096204bc05381b503961fe435c81571c0205342a5831d0a3e0d1c2ce867921de113a697c009025e3a1c1ec80c5014e36940da81cb00a2380c03b87710ff134ae02880c31b49204e0048573013e02840218041008a0234409872f0001204e00490bb1026370c700850502b61684117851d1ced204e84480090d72371c2348e970a3a168235cc503062a015c297807722321cb488583571ab21ae435d8d2b0286203a3d4c187102649c40468009025e015c297911900ee1cbc39690892176442c1ab85d31a5e35846ac8e730f520f743fc81b5014d356628185db1ab244326b0cd2f011a01140218e731c26140c90585db1ab30ea49144d2d908e04bc32680a7018a231e0e5807a908f0f641ee8e689027002401580330062174c3d44585896a12ac25184b1025e381c2c28e648f5304bc73985851c2519360978da31b3a16161ee842d8396029a1dec055002e00ac435438f83ce01da0c3c039030e019c2168b390072061c033842d00120ef41c7864d0f5200b42c247a98072013c03b872d0b8e43dc0f1803900ce0194463464d8072013c6c18e2f1d7e00b447e438f8f520dec1c78e8a885b061c06380090ae600e40c3806500ce0ef421688130c9a3a2c7178ded0e9201f4763464d877a061c216864d077a061c2168813001215cc01c806500ce01f44238e271bce45b474d48478072061c03280670bb638ac6f587491d65204e01c8067009e076c4098e8b1c4e193487b48138072013c4098d831c5e00b429e915e902700e402785db1b0238ac016915d21ed10b64238ea706fa3a1a0c3c3bd030e10b44098e8a906f208469690e4904312ac16182c9096217cc36686fc902736946bf8009071e48d439685c71f6e389c01c882124e10e3e1c78e8706d60e243bd8e64885b0ef401c804f106e0df4297842d00d6204c016807722321cb48858d6100d635646cd4d61807201ac00483f51ab220846f94d598a5e3ed2409c52f06fa35cc000872d22163ed2216c52f06fa00e40278009059a0b0c0f98d59005a35bc6bb8813085a1e0c6c487d30ae60d5c03e845b1b21356616182cd03e600e41be804f001212d425584a3096201dc39685c71ab2367c84a90bf257e36d42a38d2d1b6d35661be8039009e01dc396910b0b8e0b0c16681f30e9e0df40048fb70bf615cc2e192bf1df5354e281910c906f00e40278d831b5200b41bd80770e5a171c41b8ded00d638bc698c53d101120de6d48d8300720ef407f883700e134b62b986ed0b8120de004837b106e3afc410c54b0ae60efe0bf85c2830f0ef401c804f00120b3416192d70f5201dc39790bb077e061c0bf81f2877f3a2c1df87f91c05061e01c819b030e013c96b8009077a1ea403b872d221634b44108bd51eee1612696c0390336061c035804f25ae00241de87a900ee1cb4885872f2176007c7078d831b5237b42669231106e1ff4735850f1d7e3b1c3ffc7ff1d851ea6891837b1d160e3c1c48e871cca1ea49384bd59b3a1d3c7094b3d87ea4462480c66d08f50ef601c806f077a066a398c393169d0ef6161803900d20b3403781f300da013c004819f120221141de87311b5e174c6d447318e621cb42e38b391026486c75f4b399c5e174c71b48eb87261dea1dec00906d61dec0268b39077a0e247118de310261e0c14090d8877b2ce40268d831bda38bc1de88ea967336a41c48da2920300e447ac069019523ae04088ea90b3369c6f58d811c561cc4016808111e9208632280088e6301dc91a87308fa3425c365477b87aa42f233cc51f063a0e440a684b5025a12ac25184b1025e012469480291c0e01ac2978ddb08ba3ed43e887f30cf249241a383d5074519e6215844909261a2c70a44d3972e299a1f9c2bb0946168c2d0851d0db90906096812f09e613d401441a588222ee203ec5470b8500266ac80091d1e015c0d28e6f00fa384401f84d306d612ac25882411be211cc03c84d3001206941d08e8f1cde01f47088511007e0dac15d84a30e5e1cb4844910b23520cc40c78fb51dae10ac76d85350a2e179c34b8f791da618bc376908a848300247478057034a39bc03e8e110a2200fc269836b0246373c086d1d11c161c4a004c1a51cde01f4708803f09a60dac00480790482373c03e8e1109a606947378511007e0dac096872f211242ec198815b0856088407e810d120100261208dcf063e013c02a8e331a520104004424180fa384426981a51cde144401f836b020b4b348e8407d80fa005c021800881af1a1c2ad407d834a39bc269836b00fa3aac06b8ebb072e3564747803300ae064c03c8e330e5a2cf42e3919a81af35640d28e6f0a06052c269836b025a04bc01980d71d1e0c7c014804f0cf2373c03c872f21120cc48d4842b1de63b5a06bc0570a5e069473780330a06134c1b58241011a035c91a91190e5a0a041fa85c7221620747698ef50ab6115c33e88091c6600240358ee11be221643fe807e81af023426981a500ae14bc7378033062a0dac03e8d2d1b5a01dc88c80390e5e1cb403280670b8e442c6f88e331dea174c8ad8463020a035a120c07d1d56361c12080c51b5909060d28e6f09a60dac03e8d2d00ae00cc03b91190e5e1cb41f99089221648a477a41a580fa3aac0d280c91b0d)) (q (ReplayFast.packedGroup 6 0x15c03b872d2216002428a85730a7e0efc1a48e69041e44641a989af0a72115c2b48e7b1c123a022fdc00904d206d40e580c9063a0d2408683f31b3a01ec1f6839d135d0fce02b80770e5e42ec1a48009220e26ac2638e69041e44621dfc02122550ef629f857309ee13e41de41878ae60aec251818684d300e4004810d04d20e6403280670a7e15cc02b80770e5a442c2e385c30b7e076c2218ddd0ffa38fc3768e42873314fc2b982cd05860e6488241e9810207a21ccc53f0ae60efc01c426980ae01dc396910b0b8e00e4086839904d201ac1f984c70a6a3624918819317a90fce02b80770e5a442c88c835707e611746f943f387ea11746cd439980ae01dc396910b0b8e00e40338065066e0d5c1cc909508ba37721ccc03900ce019446243378a6a14f471b4269869217ec9638442838f007c01085150ae614fc27d856b0b7e12ac16182c90962194c37e92190be504161cc8b4e8183005c01c804300820114015810d020a03040e383f30f0a065413480570f521efc3ff8079066e1cb48858bd48fff39cc8f78da28f7f005c01c8041005637448f78d988f53395c8f78da0866f447419b42699cca371c70182691c990d56397872d2176442c1aa84c70a6a441c7094785802e1ae6061803887e7005c01c80450701071e08680c10a8a005c01c801b001214542b981c72241030635c8105002e00e400c801b0012043428a83f3002e00e40228e231c4e0dcc0158e37018214d459e8d9e8d73041400b8039008a0434004817300aa0e0435c80c1258e1e1439685c7212a05e429e8e928f0b00ac03c46b9802e00e400c801b0a2a0fce2b9853f09f6071e1f981c68bcf14f43c243f38ae6006400d83bd8576128c2df8187917a20820abc05502e601dc39685c72216425446591a31d25041600b8039021a00240828173030e01542a18043008201140158019002e006c00485150796055c1de8dbb00ee26ac397872d036a42242e3920b212a0ee48d38dd0877b01141e580550e261cbc39690890b8e425491380430012131c28881791c26076c00c801b0a2a0aec251857309f6170441b81c78b3a02942cf4157879601540048dc31c021c4c35284290e5a39cc73b85c70ae613ec2f38e7b0a7620244358da2820b043400b9083021a005c01c804302ae0414022802b038e0654000872f211242ec1de8e49238e37fa1dec01700720114020804305760b2412384b1094611340158009077a380423491b91c2a0ee470c86a10d9a3b721dec009066e485490481b51cee46dc74042698a2209a219bc51123c9071e0ab80170072010c0208dbb008a370c2888dc90056043400480010e5e422485d920b220e0ee40da91a7002e00e402085d51ba104160ab80170072010c02080450056388c6de8dfd0a2204120c3c543002e00e40218515072e15ac153819882af005c825810d821a0e44086818700120dac18683871cd504360c38157038e39ac019810d1c5e0fcc74583370a7a015403b83bd22d61cb219bc157021a38bc02a8187038e39ac0198009066e01dc707872f0a42072c0b89089033e08f411f8dcb08d23b0a1f9c157021a38bc02a8187038e39ac0198009025e0fcc00b8069066e36a403b8e0f0e5e1cb40e590890b8e029c8bb8679877245c21f9c31f02ae061c096812f07e6383c0a5804300510fce0c3810d02ae38bc02a81c71cd600cc03b872f2112144419b804123a2372a086c157030e071c735810d063e34a402080431b96383c28880010e5e4224913410d838e39ac0198009025e3a2c02b810d1c1e072c02180a707720f6403b8ea70e5e422488680c3098e36a41c7c3ed2231043602b81c71cd60cdc0208dcb0a22015c019810c866f071c73581e78a2200cc097807713561cbc0da9089245e029a0e3c009025a04bc18e804507ba0c3405381b50396383c01881c71c5e053469480291d16013c033806b00ee36a46f6872f0e5a42ec88591070e9e1ff42878ebf1d8e3bec3ff41c78062015403b872f0e5a42ec2e39107098e20240bc8da903b6031447283a282af061c004812f02ae0c7c2ed81c7005600cc018802f1a52211c33c80a7071e231a0e3c5db02ae061c004833703ce0fcc40981e70012211c18f8d29259e011402080431b46370c700805100ee1cbc21490bb038e39da1f9c18702ae0cdc18f86b91a5201148aa438f8a3e48120f3c009002e013c0378069071e1cc403b8e2303ce368a19bc5db02ae061c00482cd058604bc1f987a9002e013c03481f3071e0f6442280a7036a072c03b89ab066e1efa1c7c38f1c551ea61f985db02ae061c00487a910272ce4715805510252ce616682c3108a03140f948138a62204a1c7c38f1b4d204e00482cd0586211443581f28f530fcc35cc5db030e1ea496386b900a201dc3dfc72d0b8e43dc59c43f3830e055c18f8d29008601042a8806f0a06176c00491ff0f7e36ec6e485d307b237442b992cf1b3201448c289ab1baa06d43e583f28f7f000439790890f7d071e3fc851d036a071a3d4c0a90d73174c25a84ab094612c485f80c51d5919e67008dc30a42072c0b8823d033d055e0c380090f521ae40158033006200bc2c285db001204bc4238d2d014e072c7008dbb0a3e0d1c22486791c2a055c88988148d73176c409808d001204bc697805700ee1cbc84490bb1ac2029c6ac81b50396) (q (ReplayFast.packedGroup 6 0x41549594509a17a0c340e744d3827a079493a4445860a1b9a216c2e90eb2212c09a912f23050fce17680f90c56092a1f6c17d228d0fae819902b0276097437343db85820ad40e843d9810200d43ea43cf85fe41921e5d0dd0dcd0ef618388388733126c25283978c4a48fa1c7c61f0db5021e0fa81f9010e435a1c0c2eb2006467a1b2c2dd1fb50d5632d86ac86a7166c36f42718cb209c219bc043039605c2197c3cf07b612da196c51d259509a601985030a5e01e4415872f0e5a4224885833109023bd2120c0310a0a20aa117c439045e03b2107c05521ed07a602491ba83cf15242df41c78a5a19fc2ad4187845e056a00bc0172169055e19a83a4821b1a2c2ad40c18b7e196c839404f8c3a1b72004c3d50b39000600482cd0586000428480c11a66013c6a78157021a35242a1832f1a860dfc0c38d3b03e607840f381c71771079e1f786451ab9071e00080c11a66061c69d81e105860b340f9810d1a920c7c0ab8009025a0b2409781e7038e052c0cb802900da0d7469b827909a5071e000810d1a92055c2848009065e0b0c06082cd030e07cc6998d3b03c2071c0948198838f350c25184b1038d079e6998d3b03c20b0c16681f30a120cbc6a184a3096201040e3cd35089a10dc5e941878002013c6a781570a1200240868d49065e350c1bf831f1a52064c0208d391a6a1c840ca8d3e821b055c000804f1a9e03046998509001204b425584b1025e0d241f683751ed634ec0a681931a72061c6a1831d008a00a40358d3708e61174563818302fe04345cb41879a9e0dd41a484ab09620c941ce81951a7e1c8469a81231a6e11cc8b341578002013c295410d83b607940f08d5d108234ea060c00101861422053c0a30b3901a603185e6809f00040648508809b14f403185c7225a05e2001c03f0a22441a000c00901820004001810d070204146e94003800600e403480cb063e03046948009021a0004082804d070e388a026c10d00020c7c0608d29000600e4034800905860b340f9820f020a01341c386a51ce5000e000836b00120c3406483ca80030304004810d0a2a0b3409682c3025e000c0268001063e150c694839723f607cc2b58845258e23e4014804f00da032416182cd03e64b1c47b88fb059201dc397872d0b8e1cfc05390951aee367c6ee8e4303d21a9c13c8b92814f12d425584a30962362471b90bf088a37ca000c009021a0304001804d020a000428a8e65014e00e4010801f009e01dc397872d2112171c0ab80671c4e425474985730a7e16fc27d85c3030e076c2ce867902f1055e2558001094612d42588009021a030400181051cca029c6bf804d0072013c03b872f21761334703872d0b8e0e641b240a7801204bc1ec80c5014e36940e5805103ce380a001c001038e3a1c00181c70002002408681570482064c7018545029a030428a857304d2399418e83dd09f60ef42ce42699a56079a120c001038e055c0608009021a04bc71380550482054c0e58585032e029c0198e4d077201dc397872d2112171c196910d0d9e10ac28692c88483071c0008e2700aa055c004810d1c0600c403b872d0b8e425474985730a7e030c96041c782ae030c18f80c11a52071c02a80511b3d071e161831f018234a416681f3025e04b41348029029609040ab810d00120cbc2a185c3038d09a60ab810d00120cbc18f80c11a520b34161812f009e01b403481f3041e4b1c0e381cb032e029c1dc8337006601dc397872d2112171c196910d04d210ac26391b702f2390a19bcde31c4639cc724853722f509a6019910d098e14340bc8e3a841f150c32241c7838e175473488cb006645720e3c12f1c2639cc01889ab00ee06d439780a7211248320abc03911ea03040008039038e055c027801f0042002408685151afe00b403b872d0b8e032c0338e27212a3a4c2b9853f04d1071e02780211d0e3604694806d00d200b47158deb10b2369c3e28e5082af00e40ab88f5007200040868009038e000a0abd1090072013c000810d00120e546bf802d00ee1cb42e380030a7e0e6403380651c4e379c75087cb234a3a6a001c5d51d250006060810d0012015c0ab802d009a000c6c080010e5a442c8cb8d910a8217546c487cb1b29000e004810d0182055c02680310066000c28a820f00f6380418e83dd018619347b583ed22fa37f4709814d0a8a15cc134c5bf0b3a061c27d420f801204340608157006604bc0e58193014e0f744238e231ed6030c6d1404d806200cc0978105009a38041ec842c82af015c060810d001204bc134820f02ae04141ec80c5014e06d40e580770e5a442c5ea89ab1b461d3c7394157841e09a402b8349018204340ab8193018601dc396910b17aa0cdc1f5884d0e9e3ab219bc05700ee1cbc8448009025e44641aa8535036a029c1dc83dd241639ca0abc0c3066e0d2488c83eb109a055c715420f84d2002408685150ae614fc107859d0b3e0ee41ec83dd036a072c1a9800907ba0f6429f85730b86076c1c7817f07e50e3e00483dd00ae01dc4d5872d1c46171c221435380ae01ec70080770e5e1cb484485c7221a131c88c83ed0b8636740ed81f1088637f2107c10d0a7e00242b9826900ae030428a82cd058604bc1de83bf00ee1cbc84485c3018607cc89085fb014e064c1dc83d9041e482c8868d9d00f6131c1c7420f863a) (ReplayFast.packedGroup 6 0x16bc5eb50d7843209f286ac5311e29434e17c90c3851a0c4285fc7b3205647e2856c63f215942e6143828b18711c6e18b871aa1670a3463a41bb837611e2159d2730565429625e90a4a15f187435650ad85fe0a241058445205e1ebc42e80a903461e7c91281f2a14b165430d86d89bb70c246ed5083897a1b7c36e858f0b2a470a83dc54309f5419e76e8b60a0cb187436c41ef82fa0ef40fb82c703dd1c6e031871b0885413e2b4819ea037406c1de504b8bea40da81eca81050e2a4a80dc2c707d9404e1438c788ecf0ba43b3500d84320fb2801c421083e087a7f0c0a907793ee631d92249f5f0bfc323913d0f093de60c481f284df09bc0f94f7784320b4a77dc611226d368e819902b1b460b1c6cf4ef3a0b2418c8fc4eef8a36074a775c5cd0d953b9e2bf83e29dc33a3c25690f49dbf17d435646218c4218446954edd85c203ac09a4edb81d6499276bc7b51da70bcc1884ecd85d21d644258ecc9b3f0c146cf48f585fa23d2766c73f20ce1b2a763d00d1f2d3b0e17f92169d7f150433d42318f2e08c23b3c759109604d4115918284cb042c1328767027508d683d82349cb7188427d46c785d21b1c39f460d86460c7422540418086010412346079cb61eca264c60d0992181a75dc2f9242d34ae2dd8d2a9d67152c2df4daf82ca36ba1f5c2ff07d61d5a756c30502753aae176862b09761b82753c30507d53a86182813c9d3728c42d789ec9d2f146c28b824c8cef16a405481f689e313c427486769d271074747c33521353a2e93d86fb0982153c33b4dad9b5a1ba20f7c6ed03dd3a1e0a7814d03e93a0681686e69cf714842cf41ef83de09ea73bc41d09720cd4225467f8cfe098a739c4e90b3d385e8158e170d6e0bf4819902b027a097c0548479034607e2737c5af16ad39ae16381f884bf0bfc222825f027503ee176861f01f527564ea89d90051368e18290332056368a734c30924dd399612385250495396e81584449caf148483a4db581ea36d272ad21716ad394632e827c9c9b410c8c143df89720f7a724c54d0ce538fe10987fe9c77438c03c46c78ec21b1a71bc49b0899383629f8e0c9c6741541884e2f82be0a841c04e2b85b604da713c4390d25388e08d926084730b1c11c81d09ba30bec6e84045868e48ec02281ce9c3f13b427985be9c330bac31485970db5369e31d80ff1b4d385e2d492749c2b0ba409a4717884619543098d4e835306a438b4e138b5e328a6d2c3051b4a49d2708c2ff24cd37c61828df09b370ba46cd4e0f842609e26ffc08d1bfd36761748d9c8d8f215436346ef8cee1bbc8a04e0d8a821c02705c5410ce5382617481350ec2496a703c3050f0a042c6d24e038b663422700c0e1025537fe393873e9b330ba46cc4df1835607cc83880a90b5237c409e4dfd82da0e026f9c76704cd37c681692749a730c2c69c4ded87821b2a6e7c2131b1a411c3608dce9bd712e49224de7897240da6f1d1270c11377616e86c89bb719b43804dd581fe04ea6e9d2171591374631f926c9b9f084c82383070d86216225ac4b50af9372e3128dc981f209326e3c15f03a5370e2de90da9a7316f42dd8d388c731c0c32e86390db937063118167049936f617691c89b7741448724db582ca09326d9c62b10d536be07a82469b5b2cf44314da9823a0d7423b4da7888a3696816813a9b471114706813a9b43127425683e69b130be46c44d9fa4ea42b409e4d9d8d9641a439f4d9b90961d6439f86cb011a15fc8ed4d9990961d64175842d0e7e1b2c163901a9b231b0c0d782d29b1b0bac0b686230491362642488551b0f0fac59e4d838aaa067a6c0c16d0c4609326bfc12d042a41126bdc2e91af604d26bec5630c461aba6bdd069230535de19a929a9aeb03fc0954d7385ea0bdc5364d718ae607426b7c2c705720b346994d61858e0ae41244d5d87460f541d04d598ad21aca6a7c2170be5235e46b88db09f535262c48b4a9a87085c30990e09a7f196c8694d3b842a00a269cc2eb208a417c10b84fa919712e419a88cb089534a63358d289a6f42641d14d3586161afc33586671a67417c8de82d29a5f0824163826302e607f2696c2f705e62a4a426c15f0335093e426824e8bdb17b427d4d2b8b7a13ea694c66709f52f5620f844a972f06bc9004b4f85e6415a59ec7bd06212ce68c189ab81c217d422848fb85ee04f247cc5bb240123d6085813a91cb0cd446248cb895a0f7a463c5870d95231607c8450917b059c0d0486b866a114242cc4fb0cc2062c13d484d858e075a330c6570cc213ea423c15f034121160d581d0885300ec21448418d6e437a134c37104d108be01d822e8f8b01543e2483985ba4a9a41bc37b257d0ac616f82b0904301548bd48138606493a0e3c501038d061e28781868fff0c2493b47fd805e43623eac2eb233d0fa61c883e88f9700ec90a47bf807e472a3c4c05b22ed1d1618d87888d770c6c3a2441b8636106a108c149042115c635d85708e23051c38841a9828e06a21d7c319075d1ea617292b28f0b0bfc7dc438f85da0e3a39fc2e9026d110e03184428e430e1c8d44469807a11a2030c0610ff90d9e3428fe0866f148419b41e98a4607a2037c06f06cd19e6025914c8c9b0c14819902b0bcd17ee92990dd2049179e222813b0c7603fc23a4585861616f40c090708a57103c26245118622)))) (q (q (ReplayFast.packedGroup 6 0x99c299879d03b61c4438c400b8eee0a043ba874b22fa3e04117800b08511fd67ac837b20111a967e686a5200d1f263e4837b071a40023e4cf4b06ea3d12398cf1906f63ec21e8c3d120020dfc7f8464f844e08a47c44493870e3fc2221c4431e720dfc7a54443871a0e1c7fc444186de0dec79c43d186920dd48f0430d861a1f2434f869b0aca0dac794838d06f63f647eb920523f63e7490f8f631eda3e3c7e2802d00a23592186c69f0d363ca434d869f0f920c347c783d11fae1a5c7f185650cfa15a422184930c9e1fd21e8c69b0d3e1f241868f8f232a484c1dc80530aca0f447ec92050e6247ec7b18fdd1eda00b404080750e5e1cec0e0809887a31a6c2a086970d3e15943e4830d072a465490983ff1efa0d1472f8e6308820f4495f8fa488831f242b283950d361a5c34f830d232a0d142a092131efa110425c8e5f1cc643ec19792bf88d60d8287dc5650a820f948398779076219541df4f7da32a0d1425c8713a06e0d82221c42b08720d140248f7c861b1f2434f869b061a3f5c1ca8f9c861b1a6c34f8057061a110c7e2430d8f921a7c34b869b1fc615a40c98fa10a1e00c49188f63202e0c347ec85d91fb9110e34f869b0e261cb42e3910b0c16115c29e869f0d361e248c5844321f63db2389c0570e26048c7be449388ba124a3e4c69b0d3e3f5434b8fe31e521c843e4873700664afc03a805700a63f5c7c785691f39182e29e860aa57f1a7c34d92bf1fa947867fc836f2001449e30484cf23c1000e0df800282b7449c0ad4fd39fa60e1c79251e7a3ce4972960d29120454afe1c38f28a1bb131486e84449e233c441b78f12a57b12b424f844aa57712e422552b78146074a840c03f241242041994ee7900a1d64425873f1182023477352b59c2a090c09d520384260a5c90152b38c3e48d2953c829100d4a9618586faa403163c900528d8b2a189c370528185ae430a863c0b7218d49de1708134a3ab0a9c6ac4db381f236ca134c05704d145f601892d0a01b0b6c8ea4db585de45f247cc29b201916e61508db4884f06cc47c4187860616e201dc03b030d087610e8426859b0b34000857f05760752743c03100f5179e18285e6810f3a1c043527385ba4a023d7c2ff0f5d210e0318842a4e30bfc5c84e3385b638ca889c12d222537f628b8dfca4df198c238526d85ca04da8c3c11f230d475617291d49a1f343c66f847d19b5343e24184891a1d499e93289b708fa26ca6e5c2a51b954996241848913f149863d48b149c6738cc09b442581de1092834d0690fed40a6216873f058e40a292dcb91176a381c5d6524f900a13128e2d1c5098949262a884faa48b2f8c23e8beaa47f2a8c23e8aa0a47712b424f844ea4730b9409a523585da1b828f3d1e710c10f2e1e584c4888f052c223522f85f221028eac2e9166946c621091b08a230b942884447829e0742212c42523a9043e223810ea4530a140954e0f823e383a913c5170a36092265bc63f0c8e32da11cc2eb0471489610a8120a4430bb494a86e0a4370b6c46151f7829647da395c72b027148561a1801909f54836643848d196d482e0508028a36308548d851d5842a4752903cc990f522cca8fecc5311ea32e28fbc14d033147d63ac87a8a3e7147c1a046678612199c89151c5a14204ea655d1c5196e122c655406780ca019c70751ef975a23d45c84d3ba0be34ec16951e78fba13128f2c0650255474e571848b15a91e3e0af878ea0af0d9416e9056a3a30bdc85b51c7a38e32bc2448c8aa39b0bcc13151cb90e604f28e4ca470516295a8e3c48d091632128e2c48508fa32ba8e1caa7237b12145514d9fa05640cc0d583071b3d443614f855f221946ee76e824311e9396e3088e5aa0cb12ec83251b985f20bdc57051b7897643bc36e513385d21d64425873f0d96023489942358c0208d28d9d0630d9546a608d818904fd468e28a851d0d5544360c2819e8bd744342f550758a2a41d289ec5250c6130d661a913d187530d62ff8c34a3430a740be90930779467e2928636a33701ac8515101a20230ea6e0c2a31b8146661438c3aa2ff130437f45eda0a217b425b517d8b2e186c36d517b898249ea0b2c2a102ca06628bbc5ef043d099617e8264a2e312ec225516b864e3fe2806c1172019459e31292029f5f042c7d751658bea08d26d1c3071b4530d62fe8c34a2bf082c11a515d97120a1c5ce511185ba1b2a2a6c54d2221456e17e830518f1369e183817d060a0fb46d3827a9a93352467d858b16e535262c38d4886a70bbc1a945eb8bd634aa8aac20b05e63b4c9528262a2a70bbc30786dca29b0bbc169423585c208d476e5147a0b6166c3768669172e43ba044c089076d44fe32d9172a27b180468951338afe074a897c66d22e544b676687b4a25717c4212821ea16742cc60a90b9180942ce89590b9216544ae65e8289189d448e10d827a9be305f41838df08467082c119511f91ea347288ec17d060e41c26d6c2f91b59109e21385f2a23343dc37451138d820874169510d89ee009c10f5109a06640ac6cf41578ad2055a08ac2d721a5044608a800b0221441630e905aa09704d48c180e1209544061438c76a1ff0b8c46350fd9dba41a492c50f785d2216c4318b3d8ece2cf2871c6630d61013e25d804e9c07437c7018bf2846b03ac11a40a582c202940e950df8b62) (q (ReplayFast.packedGroup 6 0x3964034c1e300d21dc62d78bc28e97388436182cf0d820b1435f84fb0e7607d472c871383c61c4c034473b8d7e387a398c2cf058a1afc2d481e300d207d4389c5af12311bd636186c102960c7c6c18e530a3641ea352c6c30d7e079a286c5bf1abd133e1c48fba88cb1cbc844872084b30b2c1628279095212bc0a5819f0a36143412c855f0a7e150c23d84651ace39747208df7103e3a7a232c2c5059609e426784650c9f0b3c16281f50d7e38a474a825b0d49119616782c503ea1afc3278ddf1c72097423286870b6231ca327c6bf04b6193c6fa86a583c61a1e5cf8b9b0c7a2e8a327c25b08ca1a2463844cf859e0b140fa82cb04f238846f08e4f1cb2098423284ce8bdb3a141b98d6c84b3052c16582c504f2067c28d850d0d861b04235825909f517a64b689570c7a259212cc31f05960b1413c85c10bda15a412c8d411c42378472785e91c95096625484af063e11ec12c8ddf1c52390422d825d12ad096618f85c1095212bc23d82591bee40ec6f44259863e1afc12c896d12ae259431e8d671d3e39fc2f4c0330bd117b625484af063e11ec16582c504f21afc4a689b71392191c72e8e4104b237da2e0c5331a8e0dec733453386de0e1c6a6450d8d861b0425486bf0a8219ec95584fa8923388472c84912129133e0f18b9a8993398c3438efe898f174c75744938ba63bc2236c6c30d7e11b2248ce4f00c63882236c5490b9111ae36186c102960c7429384fa8887174c76a44418bae38d2214c5470b810f4e35f85c4879b176c71643458ba63a521a1c5db1d5d01a60f18068861f0c3c2e98db0861f442c2e38fb71c721d3c71442918a06140473c426f837e441a133c40f0b0e1f4212bc50306e2453a12ac4350a1a1822117c5310ab5083634b914883d70b1c13741d78b6221020acc2e70b121f42088c6bf1a7104163da80c18eb2212c873918280570a2c7694017837e240a005c49b2281001634d800b000a003e22084931e89001634d8697061a0dac00580050882110c007838722ea3c8a007cfff1f963ce47f8819323f63eb47b9803107e21dc490440058d360c340058017001e3fe41b5802b1ee6016c0f084411e723fc47ce8f9104b21f140ba80050f02455c089845720e500ae8fd84411fe1005e34d836b070e0dbc00b8f9d1e89005e34d830d00160dbc1c3836b002e143421a84431e1e3d148fd825900be3c240f081750efa1e04844915720e6115c089800523d20cca00bc69b0d2e0e1c7ac400f87fe110a005c69b0016003c00b87c9071a487c79140179f9e487c3e4400f80161a6c3e4800b0d36003c75a838d1ad1003e34d86970016003c088801706d63e74060830d0aca150433e8159071a01ec0a5919d217a10ac082822b1f060d8418e802a82b3003c34d86970016044400b836b1f3a030418e830d0aca150433e8f190296467485e842b020a08ac785836100571954235802b09f5041612c828f0f4204142e38800822340441c68f58802f0c3434d800b06d63e7406082590aca19f4114850f002e0d14215828f020b1e8c3d0882f0b8e449a060cf95071a3c3a015c3b11f49005e015843e801f002c34d8eb9071a35b2005c31d06d615942a0869b202e002c8fd8105001e0b1415e86c1059e1b0c6dc80c109f64854778814b029a0f540eb8e1d1c8e07f477281c303d622ca007c105001647ec1b58f9d061a1a6c0078df91b6e487c7218d69005a1f12007c36b0016003c005836b0a82005a082c00b202e1a6c082921f1ec1041680b869b061a0dac0058f9d1eb6365434b8f691b2e19f412c800f0056012c21f8f5e801f003c2b286970a820d141a183d3079a3e94389400f88d641ca005c67d0d361a5c2b2830d0016405c082820d00aa08bc016918d020a1a6c80b822f0cfa1a5c2b2830d0016083402a8111001e094c32e918b1e2a05d429b81db0b8a401a088c02d041a01543fa836b233a1cc4039d2112411003e082869b202e08bc016867d0d2e1594186800b041a04441ea83cd077201543fa854108560cfc0ac80730e5e1ccc39d90c1217620bc3d292090e62003c1108171059a0dec02a8ea50d4a3e9437a906d0cf6171423681db1f2609640ba400f801e05e426384cf0c11003e147825704aa0774007415988561a6c34b87f5061a099c016805506f64014039822b02b21cba133c37b1f01003e26482930d6a0b740ff8099001e11e40768757026908be1bd8f6482231fd41b58343217a00ac39892090eee0a04088420d86f63f32088c02b00aa01ca082c69b0d2e1fd433e8565061a002c80b869f0a823d14791853d1e0235a46b683ff06d619f40cc91f70ef6467485e8f5308560ee41e983cd0382041478781231e163e7c81b80350456129420f85ed0222094c33d8427041a1cd4784420d8f124b5439e877e82b300d40e0873b218203b40078098822343e48c5410580c611743fd82590efa1e0439d91570f4a1fcc08881130522124400292d523a1002e80b836b03261cc43fa800b00920d0c08283b902b200c490487730eee1cf414092d100623d940de8dd682b33c047a98159037a00dc3b9843f0e7a094c96a8f0922b2173c7aa400b8c9e002c7858f01006a00ec21f8775041a478a005c03100164822106c2f30eea20cc3a5876f0a1e05cc31d800b1ad63c2c780830f087208bc0de8609001e033c10684d51e1e) (ReplayFast.packedGroup 6 0xb142a481f51abe071c0f1835b177d079e36086bf1c91077635f806306f2465c3058f5d1acd072e1b88468838f0b3c16286bf03ea357c0f18bf70c8e2fa20bbc1772316076c0f18d4d08da357a0b5c25900ee019433e81790d16358a062c07700ca03146a3852702d505e636086bd02f105ae36186bd0bb6175c6a880091ab5031603b80650a62140c06282570ab635341b585d30d9e357a062c67d0a1a35b203bc06504b201dc3be908903ce077403280770b8e205c062837d03ce175c3c1828100aa05ac36186bd052208fc0e38d8f03963b6211fc06500ee171c40b80c506fa453c33e805504b2174c2eb8783050205ac3e9860b08ae1afc11f83310cea151c14a8443066e362a198c6c30d7a01fc6c981cb839639ea11fc6c30d7e16fc1ac8eec83cf096403280770f060a042e38817018a0df40f3805502d6175c40a8d8f07a60cdc76c41e78a4e1b0435e823f0c6e44f422486a30685031603b85c7102e1e0c140877d2112019412c80c503ce0cc21a1c3e91bb1079e0f3846a818b0314198c1dd0522015419884cf0d1639e2198c391045d077636086bd047e149431b913d08561a8c742810d8a060e242da40c587fe1b0435e810d03ba0312086c6c10d7a04340eec23f227a1a8c0ee410d8a620cc4475877b1d320dac0864331841e0e4c2eb8e90841f149c16782bd094212bc8ce922b089e07541cf41e78bb63a242a484c680ef01941c8807683bb124c3528ea4818b13fc2808ed91d6223ac74c407780ca096436086bd018a01dc11f913d0d463a1401981e680ef015403280c503ba207414084cf00aa096403280c5103a0a0484a820f03b60cc48b68de5024a01dc0178dc4866339d436186bf085239fa0eec29100aa42542988f1504a6083c0ed85d70ab619f41a181c7075600cc18a820f0406077402a90950a623c540a286d70e5e0a048448d53066216d21d5c6c10d7e39fc42b8e7486871afc2e28ee886631af435f85fd0bf213741d5857110b6374466341e78a061b0435e823f0a4a18dc89e842b0cfa0cc483b822e818b01540329095018a079c1a143d38a4e1b0c35e823f02be3b646c783dd0b49079e0f3806482f308fc89e40c580ca3edc02a909502f22074140816b018a079e10781db07a503166d880c51b1505e602a909508d6149c18e806504b2065c36184b30d820b4425484a10d7a052c2eb81790a8e153476a8e9507aa169440a884d1dd21a6489e41798bae015484a846b03ce15240bc41e788d6154c4758ed482f311ac10781db0d7e17142a9406584b2065c0a58d571c621a1c24881e708ca0c74025846b0a5215242a38e8d1d961d246f7874b0f0620246d5806500aa1b0c35f853d1d9614ec0bc81db0b92152491e8e8c8a7b1b0c36086bf0a8e215c2e482530a79119612c81971cda12443438d57054200cc71880550d821af489e8ec508ca01e229ec1db02e9079e0f3849104b2065c6ab8e3100aa3b0484a8783050214f47dd8e6c8a7b38c402a8ec1212a1e0c140816b1b0a010c3e9853702960c7429392051d1a44a41fa8fb51b5637bc03285c083cf09640cb8ea903ce1754760439f847a19e20f3c259032e3aa424886871c621b0c35f871303ce065c746853d08d60d641cf8eca8a7b065c7468d57029613b42a38ecb0e9237bc1cf804b106e0196032802d005e36148a18dcc873f3a3429e8d571d52015435f8e6d073e00cc36b88430e5a33a42e3910b1e2a191c30547139c621b0c16782c50d7e07cc6d585c91ed61524746449184b2065c6ab8491070e39b2367c6c3059e0b1435f85490fae07cc2e4449184b2065c3678e8d09220a8433c46cf832e0dec6ab4687854e09622e0ce3100aa23f4760449188d6152476084911b0a072c2e78ebc892311ac2a48ec1059e0af404681d511d61754754425984b2067a1acc6c10d7e19c4339845704a614ca12cc359092212a416282cb095e052c28d86f504b2157c2a085610a7e09ec2e084710d7e143434386cf18c6316c383c63d1dfd1b3e35f828b191e32dc77f46878d7e317c6748cdd0c8e3bfa327cbfd188a302c1448c8a8b830b2c162827b0296146c37a84a9095e0dec74f84710c9d143635e86bf0e0909660a5851b0dea0d6424882590d861b0423584fb0a1a399c01985c10d821afc36786870d363a92367ce291d3e1e9c3c185e985021b5a286c4a9058a1afc16584af0a1a0dcc367827b0e0e17a42b489c9129a191c23889b68bd31afc2f487130d1228ea389c4a9095e191c31f8471143117a616582c504f612a435f84af08e217a2383c2cf058a1afc720873b03ea1c4c77646cf8a1a0dcc25084af0d9e1a6c34b8569089626cc21a8ef88d9f1b0435f86878ce2047c3394533a1da182a286c6c10d7e389429e850d1cfe14cc338867308ae094c2e0918b0e0e3bd2299c69b1d09143671287730f4d0d666c184910296355c28d86f51a9a0d64235850d1a8d0d6669e853d00c60b3c16286bf0596157c2a0853f04f6359c0fa8d5f0d9e096c0f187830d0e2e8c3e984570b5e0d62286c6f50d861b0427d8d4d1a7a1b0c35f85330e62143237ac6c30d820c7c83d44918dea392c23584911c9e1dd62a1819e89231bd4725846b1a820d246c18e530a8214fc72e84910ee71e0c3a5c7d3031d1bd60cf8d410dea393c1b98e21059e0b1435f814b0a361d2c2b0853f03ea))) (q (ReplayFast.packedGroup 6 0x383a1a2c0d306d610541a28805109623042bf820f0192034c3628321063a0f9c25c849b06fb0dac18f831d091a499c0078a0504d21c221a2c3ff098908fe0a381490e31083e0698489041e43f41ff84f309da13940138021003613dc0128937019208fc4ea89ed07520cc42bf858d1b8e235a198c7b1118108fe06380c907fe034c36284f309da139418f84f7063a27b411f88d70b3e16243f38f311fd23dc4428837d07ea20a42ee423f93da13b427983ff01a60c7c18e878702be371c48485c3226615fc2d98feb104e17741be8f3283c727b427b84e509da13cc44f899521e20814484878711ad034e069823f03c6083c4ff41e38036009c0128021047e0d0c4ea833105d21b1427984ed09ca13dc18e81e313da0ea42ce88c70b0e214442987db0e4e0f1c70a87a9011a038446b84511b8e18c21a1c31d0646426c12c839a83c70e2c0f14269863e0c8c411423f86621314134823f03c60c74402875910961cfc460808d0afe0c4e20983e284d3034c13488050eb2212c39f83c3118109a619884c4847f0cc426280d3063a201413483dc81a7034c19881e3063a0c4c11f8805098a0d0a189c3ab068a0c4c4ff43ab81a6104c0f1439b897218321c5c31f063a15a41d0434586620d142628369900a0d3e3ac884b1c2a10e48c1431387a62732069c3690662078c18f831d06463fe47f280d307361a6c7fb845b142a11c42608a311c3e27b42d78ff481a70cc418e831301a63b9c262431386620c741c540d3863e0cc418e8fe50d6a0c4c2628803100a1d644258e150e7e460c46080350a0e0eac048858307761eb406985e308b210cc3a2841b13ce219c26e834f0e3d0eae8c18e15087227321b4c331068a0f5c198834506d202341e683ab063a0ba42628805109623047ed857f07c60f7611f89cc87570c744ee83ab07c50f361e9834486d30d140f183cd07ba023420983d306620da21eec331068a0f5e948873e87a70ba413343cd86620eae2bf839fa12e23021b4c3690d8a0c7425f838b898a08fc402436986420c741f389dd06d203847048e15139a1d8442a91830bea18321b4c31d0646122c22689cc868b0cc40f1831f063a0e741a1c9ed05d2009c010801b004a104c92189d486630cc40f1433785f20c42198c3ff03d10cae4fc848514090c3e51d848b141d0a461748759109637b439f42578812103c4e5423f8eb2212c59c8e1483d30c7418f839c83c726e40f184c505d20c7440188050eb2212c70a918301c217d422889b31fb6095c4df41e393720c7c19183ff0522216c3b289af080226b40f1823f03d226cc24d848b08e226fc32d88870bce2722148c3ff05d20c743ac884b0e7e23040468ded0afe0f8c4d642698eb2212c70a843b230509662fa80e11af5095e87e8927054a40cc443897104ab35d4810423f86420c7494b83e10afe08f60468d9c841f10d421b8d7a83c70c8418e832303c507a6190831d0646499c0f1c4b908960f7c1f085f50afe023436341dd863e0c741c6837b1fc9005e2858016838f15cc2bb81f882b7143c01f815b04a9063e20e8e37228105e6315920282ef103c2048cc882d71a3421f4145900a4092086c45d1bf5031673186911da101de36086bf0a9e09ac33940618d7a1afc38440338b6616c466b402d828a1c6a008c82d1062203c39e801101310026016803306d645d40198009005a064c6a683911d1900ce0168193001200cc7468077068900ce016819300c2052c03285210a4a03142a886c30d7e00cc2eb85d30b7e3b52019c0331d8a4b348bc40c5818a002401681930296399c73680650a42175c73840c5801200b40c986c30d82052c18e85272242019474a85d31d19019636186c1063e4922004c00900c300b40c98d570d861afc2e98eb31abd00261bd8369001200b40c9806508d6153c76586c30d820c7429391211d8206140c085291dea1d3c03084571b561cd46f7406580ae002401681931cda00cc03c872d22161cbc84480650e42063c7628ecb0d2a3b42032c72d221601940c78eca80ef1b0c35f8eb280cb1b0c36086bf0a9e0194339845702fa3bd429a85c91d81002601686c30d8214bc1be8077063a149c89080c523221a4436186bd231e176c2e98eaf00123b52062c02d00ee1b0c3608527063a44840c885d31cb101de03b80c5021a140c019882b0cfa143477c410d8a0600cc02b86c10d7a1494267882b0e5e19f4844862f08560432062c0771cf2149401686c10d7e175c73885d31cea387c965407786fa14bc016819104d2392c8ff91aa80cb1b0435f854f0ce100b612c806500ee34f40168e25018a09a471440c5863e1b0c25982d1095212840a580c51c8215342908440818b0e2428180330d821af42968685230a076440c8dbf211208f408691790856467c71e402d80ee0194235802d1c521524062402d80ee01941e6807700ca34f41be834908d605ac016802f1af236fc1eb81e91c7a205440b910b031e39042a380c7061d05ae03b80651a7a11ac41b8e410a8e03162e98e3880ef096415380650a6201dc12c80c5102e171c0bb825302d6442c40c81791ac614040ee8d4d038e0dac1c2838b1a8e35443bd820e838f358c12981e71ace178418f9089028a1b0c36084a10d7a12bc0a581c708d613ec6a3844b0a420c5421a8d5b1022345c2c1832a838f094c0f38d67059e) (q (ReplayFast.packedGroup 6 0x229431e8898809b0e2c18788030eae003c010801b05b6078c09b84c5138602341ff84ff087e0132187c01b0042078c18f82572056497431d9033061e408407f8477063a0dd41ee8805101a1d643de90230a1e0cda18ec45f143d0c3e007838b110d095e26686c50a1a22bc00d8021063e0c74191830f097613dc226839d01f20b6c2098943051a095a187c30f07161432187c30f0035143e07092288a1b003c4e444f794820dd451d420f8f7a00e616d802a8043006c27b89a904d2267401084c10a1d008628684f713521afc010820f00724142286c1e90a19143e242898c89ef220c371850f100640ac27b92748a1f143400d831f063a0e74209852b12ed143600789708a171c2c3f445078e160d4a12bc8c321d6095a1fad033205640841fa925c8a070be418f925d0c7611dc07f9021242e223212bc25709890cde16d833689ef26a42d7897e83af0c0c0eb44e581c204d2220c4e509ee0c74220432b8656122c23e8a1886434424843404d86420c741f0804d07c514060df8ee489ff13fc4e5840b135d13fe2008405135913ce17f8840898f46cc93a404d89e6139426385a0800701343b7800289db02a448744dd81c2023409944cf85ca070409b44cd83c62902263c4bd0b3d12fe20788408967006c0078409135d128607f834289270b7446343c7853a4a0a134c3c706ea09a41c59266878f078c1e344918e060d4a232c29f08c911fe3ed880687d347d440241dd89820c7c19181dc864f100426241dd823e240207ec5a907f5034e0f188aa804f100c1d48f84804b100c931401b8036289c4ca82db01a613cc27684e509ee080c102890911ae04d43ac87b5005600944ae828d02fa1e3c49b40259186227a00dc01b1462265416d80d3026a11fc3ab401b81fa26540f18a2d01a60c743818f7f09e613b427280270042006c27b8025040a235c1778353009e27544ff832707d103f64ca81e3145a0a9c16d80d309e6139407e861f026a1d5c0ee847f14621c0c07d838f093616843ea91d5108e0afc4dc80050df911fe8158ebb13d9077630f81dc81fb009c00d831d064603f430e917088db410c461444385f2110a235c4bd01f511a630f82ed0495119610983091ca1110e16b90bf21a5099610582890c82099221fc321063a166c051907e81a7003c21f80d3145910fe00789b901c21af421d89ff01d610fc1c58a268883114421d8630887f10fc44f8937001e26e418f8021063a265416d82f7073a04ac209803901fe276409d876520661d643d987a9040600ac46d8909208e257221fc2a1126d10ee18e8323086712ec2264429a0aa04d220dc2a302be09321fac0ff0c7611da1f4c38b13710f7693383d7863e0c7426283ff07390f3638486ac831f268c0c78a0b091628dc1e3c00f0716270a0c7c31d031e28dc1cdc6251189063e18f831d090a287c07c818f023e03fc455896b05b6408481a802a841f26540f189a3097a25dc20784bb130e126c18f8323091611f44ce898d08e6083c44180ff0686252201cc0c900710dfe0f189c286cb418c1b24207837a081c266426f8a1609ba103c78d040d07be18481ee83bb416c10288da801f0c7418f81dd07860dac27984ed09ca0dec1c3856b0cfa0f347e9800f000a48647f78fed07ae0f741bf8375073616741e38fe887bb13cc276831f063a09a474d85bf1fd50f5e2f0838706f60c7c18e84830912202c7e381931f4600c428792090452378a1e6c31d063e07741e1836b09ca13b42b586a7001d0f0e1bd8391070e3f9a1c2c4c1096d0df61b783791e5d0dd630e83c283bb0dd40ee831d063e0dac276836f070a0df479e43c793b2161c516437583ba13cc272831f06ea115c1b7848306fe0e6c1e189d90b3a28b42c38f3e87870c74191917086eb077427984e5063e0c74191836f07860dfc1cd844b097616741ba8f3e87871394276836b063e07741b783851e7a15ac7a0831d06460f0c225849b000a11c21e1c4e509da0dac18f81dd06de0e1479e856b086a0a9c8c38f2512a6261c33e831f06de0e1479e831d050e00147a185e104b6056c78f81931e210dfe9328a1508fe27fa1bed219001d0dd64e88587143d077627284ed06d60c7418f8f2b06f23cbc2b581dd001e001490c8f3708b60dd4244837d131a261c23b812308a10df618e84e509da0dac18f8f2b06f23cbc2b5800f03ba001490c8f3708b60dd42448205082a0e6c1bf926506fa1304384437f8736416c4674375863e0c8c4ca8a15040a11c446d84c10e12416c20a4269898209a21a2c3851e790d0e17e91c4841f0c7c191926e83c7034c0f181dd83ba0c7c18e820f1e560dd4796420f86fe0dbc79d41dd870e07720f1c20f068a27fc0f1834313b1078e0f183450786289c27984ed09ca13dc1e388c10fee41642bf88d7126e03246e343c7841e0d144ff82e909e613b427284f710a6215439387bd0f52235c44f8995118600ac146895d126e0bac90141e3868a0f0c513820f13fe0ba436284f309da13940138021003613dc01285f50c62460c07c82a11092214c42a90330e4e1ef40f1899513aa00ac3d4895d11ae084c175925087870f0c70a876110aa083c1a289ff05d2009c010801b004a0d0c46389d48787083c1a289ff01c20f0c2fa9183109240cc153812b01fe227c81089948787038418e8450877741a43d443ab852e) (ReplayFast.packedGroup 6 0x4a7a0adc1f902b607ca1dfc37d1e550e4608582890c820bf4820438990e604ea1bfc39b217a372a1bcc213052e092a1acc34b07f90a0e141875686a306cc900432da06a43c2195c6690cca0182191c08d20a50c7e3af833681a706ac84e81f320ba034c0e7431d85b610a419b430f8eb2212c82542cb8ad24332162c4c508fe0f1215ec4c10df10aae3ac884b1c2a41343644283a06643c213dd0c721e107160e281c905a509de36e849b09461bf482f816a84eb0bbc8a98db52116164403040678a8e422c2b9806684e315cc2a4806084db212442990330e4e04f4135ce1507b21cfa134c1170236048a007c00f2441096e0078d3a84af003c8db4241801e396a117c00f228d08a6007908283d3003c69541e7801e1882088c00f0221078e0078d3283bb003c6b741d9801e373a0c7c00f1a5105ee0078d34810f003c043416b801e09c20adc00f25950496007832c821f003c42c410d801e198206bc00f213d031600792948137003c04d4079801e44d203bc00f224101a600790ee80cf003c8724061801e13ea014c00f0051014e02980cf021e0182032c52d01ad018e260865b0df10046008860880c300c413a403b8f7a00ce1438ed280070184001401780661dc45dc400380060194752837b1ad9000e01d8ed1002e019c007801700ca3a9401d8ed100c601e436186c10d7e01a4778853f000613ec03b89c480f31a7c22d8efe80ef115c36086bf0ce21c1c4dd40038a7e002470e86c30a32145474280031dc901a62d4817300ca3a9416782c50d7e07d40344067832a391a031c03b1da201947528017001238740ca8e471ada018c3058031222d00ee0328ea50012387425486bf095e14141bc80671de200ec77f847108b61a1467085af06a100ee0328ea506f2005c35f803b00ee391c1ac84df00f219d4129826d021a14ca03cc0651d4a019c77883790012387422b860b00f200c46b6403b86f214bc0048e1d0a0a19f434c855b1df2206440b90bb221600ec7da8dd9024a37ea033c0651d4a0de429780170d8212a435f84af00ce391c2a580c5107609ac34c867b1ada3be422b8ef523122052062c00f0d821b0c0328ea500ce391c890854b029a0de42aa8017050a12a435e84af1dfe11c422d868519be337435486230bea396c2918c2119b23a1421b901904160a7462d406786f2002470e850500c6019c77f91852312465a033c063001238741bc852f0a0a151c1ac867d045e05ec40b82532216019a03cc0091c3a1b0c35e87cd21761fe40da85cb0b3e3b92032c0791dfe12a416282cb095e019474280c51bf611d422f806f1c8e0a0c1308c5b070e35b2062c06500f23bfc062920f1da1031674280170a5a1a140ec81251bb1019603285431da2056c03c80650aa2150c723818f1ad9019603c8eff018a3b440048e1d0a0a05ac8c28819217635b401887f9031e391c0a680650a3e14020c7c0091c3a3bfc7688505230a00c42f4881c82d70314768815b872235b2062c6c30d8214641df90b480f3005c14280791da20c3414d818e80f335b47ce8dfb002e002470e803100a60e4403c872d0b8e031433e807703ce391c12990d4818b3e746fd80091c3a00c41c8805300f20a0440e8505045e45d47234017802e00240d04017802e031473180091c3a35b415e82cb02d63bfc0ee8ef904921ab411485e1184a24e43a9815b06f6391c7428ea50a3201920eec00f02d63bfc6b680091c3a00c436186c10a2e077427d86f50a8a3a944378e4683bb05ac77f8d6d1cc6005c06280091c3a0534723825b0ea6252c11383871bb248b4742416b801e005c73180091c3a1b0c36082bd059615040c785650d2e001427d8ef9049208a449240c59cc619f4062818f0d123bfa00bcd6d03d23b440ee814d03c63a9403280091c3a398c018825302d63be42918e8507121474772806f023e37ec029801683d307740a681e31d4a019473180091c3a35b401885170a323be474292090eee1f1c39041e3801e07740a68e630012387436182cf0d820af416581e31da2151427d85170a3214549138ef90bda3b940e88229037e2c0a0f1c34903ba002470e8d6d0d8212a416286bf059612bc0f1827d048219f441d41e3801238746b681dd04ee132412041dd84a6002470e8d6d058a0b2c723827b04f23e74752918b0f060a048be418f8d821afc70540678a8e1b0435f88570cf6115c1ab8379000a3b42020c00f060e06ac10990471afe04bc16680410052019c7bc4177858e0ae41234123801e027490540d3801e1484965404d882205da010c00f0cce34aa00dc2ab0621003e00d804d04d20c7c191800f114a121424588991126130423980d3024610ea007c01b009a09a4007832b0042078c0c780e120461d6440284c507fe07a4259418f8036013413484410876063a007c01b009a008418f832303ba130423980ff204240cc3d9880307ae003c00d804d04d200844df80391299013600d8021063e095c026830f063a003c4df888709160fd44d9875706fe1104070902286ff0c3c07c800f08760dfa1c5c187205a43c21bac29723bd0c7618e830f009a006c2418485137d0c7600d830f009a26dc2468a18861f006c010825703d20ffc2628803206640ac28180210036095c0f483ff098a200c815925d101a1ef4819804d061e408422f8a190d120cda187c04d04ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c091402180160082007c00b001d095e00582568483002c120422f801608ba114c00b045107a600581e883cf002c0f341d9801607620c7c00b031d13ee00584fa82d7002c0b5410f8016043a086c00b0219035e00580d6818b002c062409b8016026a034c00b00d1018600580608053002c014405f80be46922e9c64b0db9172e16184ab0dfd17262c388388b83058c42245bf897a1b822dac0cf00b21c3a2d2c05901021d0a2d0c657043609f207ec0a901f9001635680050d65167617c91188b1b153c81045838a9e3752096c1ab077901de18386c10d7e427436181ab03e641ac03b40d3860e06ac0f981890d7a0bbc069809b025a3dda069c2ef0d7a0c1c0d582cd21a2034a2b8c4c10cb61c0c18586fc8ab70a94234453d898214f22a7c7652066212c40191110bb213122a5c5d9222113de16b84f6838b00240e2437d86f60df20f5c2bf03d514f608f912e8a07159c277405580aa425223fc4bb08fd05e617681788a0312f4946420d8a2e08320eec2c103b913fe2c98b9689f71af46dd44f9857e34ba087c307021d05460a885ea845f08bc1a944f7850e455227ac30b1d15076614c81d889df0a8445e4037806e48c2273c5151bf912fe1529166888f0a7c87142cf854236ba0eec2cf03b907363769172829f130486d835106550536260832b0df9052e381804e8283368c3d9401f85de166c864400b8282002c0a7814b003e111c0e9902705de13fc29e808d029a0bd40e6414d8296244c27b873f11da1d84281885520b2242a00fc1410016053c0a5814d003e0ad417881cf011a07362a78e32803f15fc000814f02a2007c053c6bd2299007e05382eb0a7a080c0a5891309ee007c476414d8282002c25f81cd11e215fc000814d029e05440a584e70d7a1404169897305e2066c4c8854b0aaa103c0f285dd254e14aa273c08d0afe36744cf44bf8afe002c27a84e7029e052c0e782ef05d6267c49088c121fa214c4c187271c2a03842ce84ef09ce053427c814b09f6066c2b5863110d50506005814b028212fc280899f226620144bd9025132112fe27f84f509ce053c0a589730ab6053c27f857f000205340a8808d039a36744cf86bd05a60bc418589a5018607dc4c885a9097d13fe0a5814f088e074c81382ef011a028c4cf873f0ec2215427f41418282002a299c30b05a505060a0801f0a65154e06181ce8a67153c29982db0aa61404514853b114d154e27a84e7029e052c2a9808d03a6156e0e782ef0b39154e2998e328a9f0a148fb41418296053c0a686c52266029c3b282b505d607cc0a080a909ee007c299854e89ef0b6c27b45358a6a230a053c4f509ce053c0a581cf014e111a2a7c13d10f115361058fae8a9721fc4c88973027a428429545498dbe1b84350870a8a7b05044904455853e1152281c29f23ed1106811826d81fe38020e0c5d50989050627d8441085624f449c81410d1e1104215893d0282140c17b81c0828321940a08d7b1bba2124819887505ee04f48108059019e09b2220c4fb088224cc2a58938888313ec220853d14511106220848b140e0b64447453da1fa27ea220ca33127243f450041c185b6052c1888019107238cc3da81c1226611021ecc29507b1091e1248259048d14d63d99033205606da298c2870a1b0b745a786c888db17d416e8ddd10aa1ef401542d985ba0a342369058803f0a6c8fb400ba3ee002c27d88df0536266416c828512c20bcc29a40199c9a0c42005c00b23ee139c27c867d00320a843184019a3ee0a6c00f801923ee0a8429982850a1a152444d450d8a52284428689588a530b6c29d450d84ca1214499401f8cfa002c00f91f6836f3a8433b9274803f13bc273814d003e13e40a5829b0542049c09486350976107422692c509de13e48a0850d08ed006633e800b23ee13bc273814d003e13e40a588bb10fe0b9414d82a1024e04a44a289210c6a066c13284bb131210742268529036e130400c41b7928a19f427784f902962694339863f0f5e06dc7e145298cfa13bc273856b09de053427c814b25861c2c37784768017002c27d91f7050a0a6c15081290a5214cc2988535914214ec51145318a6614c429985290a7a21d4499891d0712042c29a854b891624b229ec5330a7a256418887b50eb23b742428535129d14f6105853d113608d444784bb089e10742a4c485112914f61058265046a14d44fd853b862238cc3d987bb011a40cc3ee813d098a02a41ff80ca8a6b12ec227841d1422234428889cf10d612344da453385ee0bcc43c45318a520c443da884b0a6222dc82c88e28a630c443da87590a6228a449e84850a223b7450d89df1bce281a298c3110f6a1d6426788388a5f04f4296c0a90195002e27d91f71332002c43f4019a58a4502005c285029a00640a5829b0542049c0948945033624841058265046a26244c1841d08a23e7c2279213001514a616b82d9116d143626086728a0b0b9c2c484110fa1140e45085ff10e914062cd82ef088d13fe49090ff12e513ee15391f689ef0a1c8998ed6899b082c76d44c9853a12ce2b486ae895303fc7564455823e115223fc61d206d11ce260913e88b71c2c845444191be22dc2ff88e2887f063c3a6443b8cd20af221bc28722bd10a6201911487fb05840cc43f58c56475a1eec5431f650f660be90ca87af04b409780290d72) (ReplayFast.packedGroup 6 0x1b1426c800d000e132c3818ef70c0a20d439b80751ad518062b78a211316052c17786908aeb08e433e85750d9d0de617683788aeb08e42ba898b05b60bdc34f853a8aeb121411c422b853604aa008c22b099e00422b7c56f04720c6c18c929d100a13143b2885b110249d475083ef12f915be11c831b06324a7440284c510b60be42ea86e88a6b122c50644fb897601a436c44d3880227ba24fc0e124ed119e34382388437086c2b7431f8cbe19540304239913a264c11c8a2f06320c6c35b87ab10c2497431d84990eda1eb43d9831f144a0cdc233860d1d42241c12e80a92342256a18fc993047228bc18f8285066e1ecc815925d0c7e0a6c4ad431f847228bc18f8907113a0e2c4f54467932608e451782f90d6e0c6c18c87ab093221843b684d2863f0c7c4ad889d02fa264c11c8a2f05b6369c29a82130d150c7e4c98239145e0a2c31f831f24b90f1e18d83190cf508e64c9849f13fa08e450983c7090228921e3c89d05ee127c4fe874b14561c0c233895b0bd624d44f58edd0eae40cc09d90f1078e241a233c4670e9628ac38182391426227424f89fd237624d430f82a50d59119e11c8a13113a0c6c18b863b0cba119c4ad449f8e9628ac27d8a251326127c0a544fb913a1d2c515899309f608e450982f70aea10f44ad45758e9628ac2ba8179126915d64f5874b1456264c27d82e105ee0c443d9903321e204f448380a900161a8a288c4bb0dba1b6415b85950b1e063c21f913703d113ee146828b126a05e44ad443d85b6042c1c443c9812e0bdc7194239898208e44c9843d21b60f2221ec74b145610f42fa84fb0c4e18a428844fb887a13ec2fa874b1456185430b851193fa24d43a487ed0ec23b7221ec43d113913ee4c981e9079110f627d874b145610f44c982db0e06289435282f711861ed43ac851113fa3b747198935011a15d22bdc4231a9d15d6102820311b241e448345118f6a1f643a58a2b13260c5418c84bb0dc215fc10288d920b6275c4f58403078913ee3a58a2b1326127e17786a2887b08e426086fd13260c2c1e4c203120d093e35f86ff0b960ad427d84b70aea422a11cc23905b6264a11cc23901fe19b44ad865b144a264c352889d05e60e2211cc66d12b6196c51286650cd21d2c515831506321d3c4fe824f227608e4195843d126a0bb470c80c50e6a236436d84bd05ca15fc4eb8097079247043ef443d85c2082c300828901d61ca43a44239a27627f44ad8a25047224d411ac20b051208d211cc5bb120e15ec2b986f70e9628ac35f82ed0e6a1b6c25182d30472080446c424f8e9e27f4336895b0cb628943a58a2b13260b6c35282f3087a127c25e89d7007238cc28887b5011a23643ac8edd026a24d4070824f035e16442be424f85de19a419580c50b2e05b4127443d8e9628ac4c9865b144a1a943a789fd0cda256c334843d06560bcc01c87b50eb23b7449a800f0b2a165c3a9443d85e61d2c51580390f6a1d6476e893505da10f42fa86e10b22163c3a9c8d90a22275a21ec31506361ed43f5843d01c24ab23a7c66d12b61d2c51584c113260bcc32d8a250d4a12ec20e86650cd222743a7873522760aec17792a311b201a419585110db216544eb474f8c7619b44ad874b1456264c32d8a250d4a0b6c46187b320660bcc25d89eb21e204f448380a906160fd492a893511b213dc288817313ae07f40a782b90a011d362cb86e08e9722744f5899305d21ad418d83190f5a1e443ab87b310921d947158e1521e202344838ddd11861b2c115857f099e24d48ed88d8878f0c2c07f81fb1426042c4ad865d078d1a0634086c88e930c5418d80eb08791d163aa81128e87104c7704467821623d43f784668d33102434c473d93d211f44f2473b8372201239ac6ed00cd1bbe37788908e63266c24589848e4327cc20486990c6a16a469f8914858b0c5418c840f05891c7e19a8413257a0f8238dca1d090a28d2389c76511e91a6681287e10d311c1e2ff850c8deb126c37e46ef8916228a36bca2108fa2832367c6cf142e122c4fb46cf890a11f450146c7912e11f444846c3931611f44c246a7a04a2792352c28505160a344ad8e3f12691a8e10288d88d3f0a2c146895502f224ba34cc31706320fda34ac20511cd1a4610288d28d1b1c0c4d3468b851a24d2224c59b20b611248ec4687881225f2342c311133518d618086348cf746d470a46779c1a15aa33ac0d700520cfc22646738146166c6e34671a302044a330c5d524e918d605b86348c9716a492a46398b5e36b231bc213052e1ffa2f3c3350bce17d446592bd0afe08f487a4635862e0c64855813c8c430c6c18c84990eda04ea309c2dd11851836756813b05ee269a305c2dd0d6a0c6c18c87ad0f66212446186098d1e37722fcc587118117b63b290f08bd70bb430f863883730c6418d87908353051c0dc81a88bd30c1c93f45e7897235ec8c180e110a637fc8b443df8972187495e844b07be107c2c7806089cf30d461c8d110c06348a1c0c55f02be409c2738381035e184c03043d587aa47ca2f1c2f905ba0c44344868f1f7e49722f0c30b20e107862018ebb0b5e20920bac1e100b605d2069c51d0aea0182005c00b01a50536005814c829f002c0a7443f801610fa134c00b04d109c600582708657002c19540678016019a13ac00b04e9010600580408247)) (q (ReplayFast.packedGroup 6 0x8e418d83190f5606e44298805098a00dc00885f5230610244f9403786320c6c24c8761001a03841e3927701f224fa008c00d00220b6c17489a08023114418c831b04721eac429800d002215fc460803713c20cd47cf89c1083a120c50e403786320c6c11c87ab10a615fc46081b9100a003401b401184720c6418d84990ec204dc046923b0372201426283ff0f56214c215800d219e0044460806593c200de19389f2802308e418c831b09321d8409b81b9100a131400683c113c225d4003c319063608e43d58853230606e440284c509321d8409b83c1026a1ef426d84d9000e134426584d705ee0c4430580108027003411c856f06360c6451f86b505d20f1c24c87ab037203843b08853100a04dc8c186cb098a02346f685f521ce15fc1ff89e31bd62832006c2d5006e107425d800d0026130403292a900ea1b7430a8067057a10ec127406780ce09c4238407589820ad415d86ff25460532032c4c1083a12ec35e86d92116189c15a82bb029a4a8437f4013806e00343f484bb05aa08e42b78941002628e424689c700ca03846bb89e300ea422c4d382ef051a0f244734075847215fc16240658ade1fa44a082e106360c6409a87570eb21eb43da82af2186269a009c56f006e013c4d382ef0d29003601b82d5047215bc03a800d002628e423f80e1026a070c9484013801a19f4385400d80ca0bdc16a803700ea07f400690330f66430c015853d0025003611c81fd001a0b5426082f7006e408407f91730cda08ec146853a8477107425d8239002600e43da8759026a0384227862b204a24aa009c4bb07ea247a006c2f7006e10ac16a8457002600340038803100a203481987590f7a408409a90c3005619c407641fd85aa13043818037047208ec262820323a2200c4868205015240cc18588e12042427407f81cc80cb15bc346899b05aa00dc03a8239071a019429e894704160a2434382d5006e12ec29e894705fa130420e8239098a0d0c401880501fe40cc3cd875922e604f409a863b0de21bb4332866901520384131897d089e05cc31a862711e607740fe438d8ade269a0e1c56f0aea08e203ac2db05c2019625d83f5124500de0e18065006e0b6c28f406583860bdc28f403783860b5411c851f00ea0f5426283ff006e0e3407f846f20420e8c819869b0f66019411d438d806e08e40e1851f07aa13141c6813501c204ac34e8600871b00dc11c82d50386147c1ea84c50ade1d643da80650476196c2ba4065847219f4245802b0a6a19b44a840378386147c16a845706360c6401b87570eb240cc3d687b502760c4407f852300c900de11c81c30a3e0f54262813501c200dc1c480ff02560e3411d848b0d4d0e362b78703054a283476e89408477183411c4037850a35d401b4075847615bc11c89c713621c0c24589bc80cb11dc11d8457062a39f414282390256038409a875900ca493a01bc1c30476147c16a8457047215bc26c8315001a001c26890210c421d948198759100604dc26280371cfa1a24324883f23e2351201bc457047601d4032919d006d08ee2b782390912123450687031405019603a856f138e0194381823a806f003426583171a9638141c6803680eb15bc26c800d000e134418b836b00ca0e5474e8d4b0d1201d488d864880cb01942ed8ec880cb15bc26c800d000e134426586890c9220fc3f28737103601d40328d548a4715bc26c8013001a1344344825d0e8a192228fc56f04721a3439843d5901a1ef44028759100640cc28f41c383860c6418d84990ec21ef43b683d50a3f0b6c17b84d38622119e28f902087ab08e40dc880508ce13121a0c2ef06a60d048f985230db5070e11c8315062e0ab47418ea309a6131475b880507261d641ea919d026e3b8c70d81c30cbe0bbc1a986db0a460d0232fc239119a122445f44d385aa08e426986018c02183620489ee8c0308e4245840913c914d62b782390a6a28e2269c56f0472134c2bac40913e9134e33e84570ade1364006800709a2196c77e8649107e1cdc6b5838d00e90b5611c82d50d8608e416a86cf0aea1c0c26983171d460c5474182af0c02001c6b5860d098a474475b8803072640cc29d806f02761f14722460d8472102439e44d38c02134c18d831909321db43de860d05ee408418880ff24510de630f83788c1b08e416a86c28c0308e416a860089a708e416a86cf0aea1c0c269860185b61b0a269c0e104720c6c18c81350eae1d6481987ad100a0abc262813b0252134c73045758ade1b5c11c44d3862a134418b8e831d4635ac1c688211c8a176c90f8ece85ab15d418d831905aa285c30684d301c204d43ab875920661eb43da88f5055e258c09d813d0c0203fc054901b121a43c44f7460d85b6266a269c2d50aea0c6c18c84d3011a04dc3ab875920661eb43da860c89a70b542ba8239142e120c4de865f101a134a32fc2d50aea08e450b8483137a0c6c18c876d0f7a134c40187ad0c1b0abc09d80ff02561806142868489a708e426283ff1dc2134c4ed42d58ade0c6c18c860109321db43de876105aa269c30682db05ee0c4428fd02301fe143a16ac61d09761c0c0a59065056a0b5409a80e108a2113c28f84a50dfa1bfc2b9816a8c0315d411c8601090615bc30289c70cbe278c33dc41302ad197e2b78239058a162c2bf88e705de43a2302c61d0856) (q (ReplayFast.packedGroup 6 0xea41fb834908e211dc20b80ff0f5a0abc09d47a382be026c6e387a30f41206e04d853903aa074c0d7807902de018240cc6bb0029205e5ec85fb17ed1f4653385af14e5012602487d0887b0bf421e471f89721c7a1c0c2a3070100f601e91928f4f100488a47738bb21e9a2dac7030b6916de18385b689970bac92b40f781ee132a1ecc2f70ee5086e32b821a87af0c1c1ec430f85d20c3a13bc70304ed006616d801887130bdc1c4410585d20412161c2c307ad01061758040902b1044665481185ea0be417b8a728ebf1d7c7cb480f901e32442028c80901f102c2008c8290171ea4595480985da031436e48018812103c64847ff8f522cda3fdc5fb17511fde06783c8876f06b40d783b68feb1c0c03141c38602070a107c20f10191fce0eb8ca88fdf026c82946238e2e188c030443b909610ea3f6c40903ad10ee8e7843a8fd710440eb47e58fca170a284d0bd0a12074219ec4b9067a11323f2c1af1ae111ee26086ed08f50f3e5578ab7079e485a1c2c6bf070910ce20e84328fc3145477747df8982376a3e9c17720a51f46824922d0dc1181e0af86068f93458c88146f78dee067a0cdc16303351f1618f86ac8f4714743d1479d8d621e7435942d389620b4a3d8c11d0255030606087648f57046409547a78b9e175c80547a39ece074a3d0c15f1ac2414a1d0c35b07411e76292831e895f075429081ce85a712bc89582d28f1b16c45674789a1221a6c2a2919b08ed1e1e1418edc8f071224675477f85d21dfa3c0c40f03ad1dfe060885a87eb12ec1fa477d898216442cb81110656436a3bdc0f91d251de620e847100da45ca3b9c2f905e62a623b8c24f17a11db61018bc48ec712f400747558eb205123a9c3a908020fe23a8d0eb0a551d3e84290248e9b07a40a7474b8e1a43ca3a4ce7704b23a4a3a2c24f150d1cf61e087388e77114485e81d28e6f2a8476e8a768e63107425d82ef0c3a11fc874905b1ea11ca676e8c0e8e4311d4238811d22951c6e6598edd18351c566218edd1a311c3e6428edd18151bde2b586f18a360662377c805101a1ef426c46e585de186c3a646cf8a72170203ec07d0c8a1b3a299c6bf035614ca36dc2f725011b5e0ea81d3008e01e2367c1af03a91b1e0888086811315e404446c39762122c5d546a797622e441448b7e8d4b1a9460b8cc30c0632ba352d151183217f460846a3a30e45d422a469f85f2200c6c3880c8b3312748ee45938b32164c030469d8c3e416a1dac08b094e0ed418f469985f20c0c9384695a2621abc3bc85638aba158c0304691884611d2120c41d04820c7c346c33d25751a2e14e81988d0f108c2f94685994a3e5c6244375823e0dd2338c2a102be4a2a336c48b17a500ce16b80328cbf20343de92808c13047430446598916327a324c2d7098a43ac86140a78432029a31acc9b192649646064621849e29f2306c1ab039d182e550848b154d0e5e20e84b9072d182608c80288c0f05dc8d6824c8c0b057c82981d30d9a3582300c53f03ed16de0be829b2245013e177804e8b6b36d40b545a589162d7a2bac16b254909d63818db504ea454c0f48659254915be38182748a73165c2c880608a6b16cc21445238c0e00e228fc80d00770b5c01d44db860e49aa26cc2dd0ece230a26bc2e1026d134627191ae899f15fc6d044cb867e1142237d0f1194110ee3ac902887d741643b190f083531b048684007800e06a21f4c0070b690f2600385a484d7001c13543c7800e38ea00ac00700290f06003870e872b001c408438d800e1c5218dc5b70dca14e41fb43198b5236b2171c2e304cd0c5e7668804862b084c21642d58b6602dc87890a908510b161928450857b0a946c0424785d6057c1098246855b06ac88e83bd0b5202a4214425f873e173c917424f881216bc917423b8812056211cc0ad100a044e3ac884b022507f61808409038702dc85b41b98f66212430483108227001c1748e15026e231c067803523d901d618286b7206640ac12f847880cf084c14a8da680cb1d5c42484cf118100de1f4852a80270c1471983eb1c55004600385ff00b241646bd8853019e039c39381130e7e45843a8400d8eae200c424873f1bda1312003c0070ade08e418d8319115a004444b86c7090a120c451800d0f661eb435a86051151003600382390022225c2418885090a228c363888105b615bc456800d10f63b4c14388771b9618940af91d511ca21b43818889077622a2006c0070472004444b8483110a1214451856f115a197401b800c8023001c440856f115a08e400980651146004437740658ade001c45684c10cb6222c2b78007115a08e434c85a90b66436c4384037800e220416d856f115a0c5418b86b5055e22a41888703050a3a8c74183950d61004e00382390f761f74812888a802300e429e887a801b222c11c873b2049001e18d83190022003435a82e909321eac3b0885323061b2c8738007130900360088013001a08e4504848b08fa28d43908a1c8023004c00680110d6a00dc50e8065146a14f44b489f300ce20343de80391341019e812823880cb003450e80130e4208e201bc011055a1ad400682390906270401b876520661d644018137026a131404680e107fe3b84032403780221ad4006823908ae1c6c1578013062e04ec47a80ff08be25a414f865d04fe1f0c74e4011801a) (ReplayFast.packedGroup 6 0x49ec37e85bb0b690646381804f03220b3c3fa84c103f6196c2d482bf05860b542018bdf08e21d5c8118edd01c2156c5c442cf8e06013c1b382d517ce2e745ef88f523761d941678b8886cf1c0c0278d0318d233fc47a91bb0eca30bc167c75904ee0a9481182bf01c211a20c8c7031cd21974319829f093615bc29f86b0811305ec35e808903220c2c0d487ef03560c2c17b82ef0d7a38cc90d808d0f6641740e784af059a40cc0e2813d0152056c2f786f50ba5064617b817b036a0b6c0c882cf0db2130416182d5120a2e7401c828b0f6a38cc1c48759011a025404880ff020e040481183c101c21dbc3e687d317110b3e68282d517dd0646177830905860b545f782cf050a0a345c4815f10ea1f5443287e5035e164425a408985ee05ec17786bd094a0c2c0d581a90fde38cc90d808d0f6a1ee482e82cd039e12bc3ac87d9105215fc36986cd0b2214cc81180e108ba1304363832b225612dc86d83a70b5202240f9819101960ffc1e285dd064a10cc1b387a088bb155c201845c8fdf06ac8598d7f0ebb19c43f7445d875206ac18582f705de0b6c719921b071202343d987b520ba0b3425790330f321d643ec8533027a408c05480e124aa056c2d481110be20fdc42c845d0eb906a60d5830b05de002c06180bf0d72417425781a90a7207a40c585e0894b0bdc0bd81b505b6129436c84c105860b544828bef173a00e414587b51c660e243ac8095012203fc083810120460f04070876f0f9a1ff45c447cd97de00e43db87230f6a1e5414582db0442224425d841d22e6113c31d85f50d261fe411946d98aae0b544448be68aaf3414681888118d112960bd82c305aa2fbc1678285051a218c5c442cf85b61292161c20317ad078e14d901a82f7078c0bd84f9059e4a1c16144f994aa0094564448f83d249ea167c2cf040200945eb42cf96ae0b5457c42c3840a29545ab8b6905aa2be4185821b163e23d421e82870eca2c343ac80fb1a86408c24d80e124f637040f4417b83c60b6c125820502f6295446a8b5708ae43cc26082f707520b542018b1f15f200e4145830b22f61ecc3da87b71c660e2437e85a90f321d643918095012203fc08381010c760fdc811838d01c21f343f885571c4e123a125cb71004a34120bdc20514aa2d5c5b88b6905aa22140bd8af883c71c0c16d820514aa23545ab8b7105ee0b5457c82c309820b3c58f803905161ecc3da87b71c660e24819879b0eb21c8c04a809101fe041c080813d20460e3405480e10fe2123c11a8b0d04960a840f1424b8982100c86d85a908e1078e176830b0d7a18ec37686690cca13e4732824b065607740f186cd0969123e22b8b61097610748b9844f0c7617d43498559091d0b3e29e863716c2223c58642c3840a29545ab82d515f21c0c5b88b69110a05ee36c8b0d05da084c14b92b107ae0fb4167922702360b0c0bd46d985b60a34252d21b07121ed407f875920460384115421b9cd21974319829f094a126c2de85bb0436018430d91a30db122568098c3c883310641018af8912700cc3da875920463b74070847f1a291f4e0af82a10fa522465f78a6d17be2e24447c28d1dba223682a921a8dab23d48dd8765187a1d6430f902301c2106a24ec49d0b2214e436a85b50be5222e1c6872f21b122265ce8bef110229b2443cd2515c2220463c488596e229544408b1e9107120465647fd85de0a8426e472d820e1cb43fe4881851610f243fc8c306220bd453648638faa084c0d78dbc8f4330e40758d1088bf117c3494149828e052423c475d9a1a3b7461b4419840208145d743658832491c7ed429d85f20d948fc410d860e05f414e810d2245162e896861280370bdc31f828b205e4974054885d10c607dc3cf87bd02e6006c13142ab85d20aaa12ccdc702ee15fc142883882ef057c82987a104b205da012c58b012e1ea43ae80248f5f0b843d744dd8c0a1374303487b850e10f243cc34907ed148e31f85228b830bbc2cb85c090ef1b345ea8538814f06ac18380a6877f0f0c1df4543874a150c1ce4875830a492a3fbc7f71c29155e2ab855906ad21ce067826a90e317fc146801884e70b746c4849282f709cc0bd486f8eae1d643b0902b100a215493a8eeb09890c565d3818719210a6614c831490db1ea459342438486481a433c20514852196177886490b312ec2bf86cd10b24902432c2131b221f5242cc32508a520de3d48afc82d305a40f4427785d61afc381861f071e36d42c88276838710040e147d584260c2414a87d5018a19ac0c290ca905f06c441b4681858e0ae412542d182be1e8426e824c83b30764168882e8bc70b7417c85e303721ed4815884b0d0249723afc75f0055215e17982f715192136054812c908b17ec648484399362ca411d8c908023416442490331d5a0044750483fa1b63ee40fb483b81ce038c1e44837860e4492396c3c10e5920d605e8833817e00a2418c29d02fa413a417c29900811df615a8ecc8d9f0c2c260927b0b76053437e86650b7a0bbc36746c785de0c2c0d58d7f0d8e128c00082cd0afe027c81386e1010e05b430b81e88d8f0c2c0d5877d23b6409c04f816d0d8d20ae4158b24905b02a43d3482b8bf62c6a006c2e90019209e19c8450904b161c1cf482381fe4ad2410c4091571207e3f18326903b0c9c2d988030f321e9a238c7992066)))) (q (q (ReplayFast.packedGroup 6 0x2b7c2c382cf10723674142808d040629b412c8177207900960038013004a092c0d581db1be2006c131885b0eca3aec2228ead04ba31a2131c2db0eb2212c09b8493011a31dc829919881df05ec07784ca8497076c102801b16e60a1424982731092368c58f4025800e004c16d82f904062fc4482858709263674263884910a602542d790330e4e3ab43fb813c802b1e9400a4013800e004c552824b004a098c1538323182a07849298ca283c3216c43087590ed612a40f0426384b2313c17781db060a263c371870b197a18fc703902f088a32d4054885b10ba218413887590f3e1dac60a90b31d5a1ebc105823524ee038c26b808504c632b40708035011a00b4219872d0c1a417406588eb1e89009659880251945092e0098aa5175e0b5465141e19c0249da00dc2db05f21adc19b8dad0f6a16bc11f83668027001c13a824b04b2006c191801315022a4c01982870f660c7481580e101d61e14568847f15b1004e19182a704b2170417781db0632004c703808d20ba18342bf8591070230bc61b81e1063e155435786cd0f390e0616d82870c720e0218cc31918d10e0616d82f90d6e00cc143820b0f6a0d9c0a387188647187c338817b0646106a1b3c2db05f20cdc7198389063a1ecc04a80cf20660f2409e4271884a05ea00dc25900362b7454980390f6640ac75d8ac880370b6c12c81ab04e2341400d8c6884e30b6c75d85af10b636b43ac827121650c8e01180208497092c15382cf040a2d5c18ccebb0b5e216c6d287590881092e16d82cf040a092c5ab85af206236946d680a901fe0a14145901b163d0b3e1028a548037006c145831884eb001c37185c508320b3c15382ef0d6e080c13a8bd714da0ea475d84030b5e0b6c42d885f1b4a36b43ac87910e4a13741fb915d0692118c8c38be6859f1b8c2e2870b04eb1adc101890517ae29b41d48ebb0b5e40c442d8da51eaa02cc05687590f2238ac06a8095111505b629a90a721fd04462b281630341021e3818274801f0bbc0d581d120ba0c2c35f8d7f02da021c2de85bb0222128c007421b8e06086a161c2a5058509660be88f9025a0a6c12c42c38702211a138c3231c5505a614f865d235246840be88f9033216dc2f480bd02d200a212cc0bf017a0ff4014417b83561d7207ec4770b3209c484540f58cd61bda027c0b70a6900f61c692b8804303bc07a8028800f013c0108cbf154a263c65183a905aa100c5d7803d189e0bf417485870d6a231c6ce83311092214c04a809120661eb439388f5027604f470a8101020e10c400a826b0d76082c26a800708f100f665f802516620ba4463825910910086027803d01fa2b7c5708ac90b0e124c101884910aa29b43cc87bd00420ab46964021835636740468839050a414c540803315264ac40be911d0fc2008207ec2f701fa0b540bd82c31a4e161c24988391092214c142903307810b0e1d482c3059e06ac1b3845d0eca1d644258e2b092602348298c3a88bb1174142830b0d7e06ac17b813d015207cc23a82eb1afe05fc3d1447585ee04ec07f8c3b180a161c47a9273186e105c942445d85ee0b6c1888e330f661ed404690330eb2212c166813d2046124c05480e11876495415e811086cf0bdc1b38285050e31dc249876710a61d941e0c727074f110409d436785ee0b6c18883890f661ed407f90330eb2212c76e84931a2631dc239911e859f0c2c35f81ab05ee0b6c38687ef062238cc3d987b5011a40cc425813d092602a46918c7724aa07cc44085bb02e63474260814d0dfa12bc31d82eb09ee30ea161c2f7025a02a409e87690e4a0ab212cc799055905ee17b8bf10b0e124c42488531b3a20e48198727011a04ec811825901fe0384115915c81fb341c68485871b3a20e4101808d050a2f5c12c8c2f10e20a1c6828c69256205f488e8565004100f66a4841909f20bdc07e83a9004a100c5b988d5092649cc42488531b3a20e419890330e4e02540488285027604f481180ff01aa02a405983e90862406c3a3826b163e00f429840fd840a2d5a027c04f154a330465182d5004a2ebc59881a905de313c07e8cbd0e06052c0c89287195a30548dd8cb481fb1af407e8c150d8e32d447a84810eca32b43ac87fd0fd103f617e823504ca32b465a841d09821b3c0448757206604ec09e80c381fe02a423a86ed24a9022625d82e105de49dc09b80e1011a113c366905c809f02245708d0905aa00945f98b750186029c63c80fd187a187c152817b1b6a013c1c78d150b221b543e28d1e82f700945ba80fd187a0a9416a8bf302f6347c2128605249605fc04d417b854a0bbc36a8d1501f2181a07ec287087a224c68f40c3804a2dd41778ae105aa2fcc0d5840323720b6c69280a718f2221c14580391a3e38cc3da808d0eb21e543ec905d039e408c2bf815301c2490419280c30fa630f2061c235046634542fa84bb2119029e17781ab0016030c05f80bd0d72073c0538161005102260bd8089159203f43818275038b080c53641918e060e3c30f82a50b2216d435640fd88060ea417782db0d7a2b741018a6d061606ac0d487ef1a5a2a4c1888e330f661ed404687990f361d643ec905d039e0b3481181c501c2082407e8ad90d8e0b4c5408edd0d9e216456840fd83560c2c32091cd02e6178407e81f2811305ec0448703032209d618582750936) (ReplayFast.packedGroup 6 0x1ba442d8759027e080c5368b8904c62f7a09fccad1dba3052053c0670dc6001c283801280cf019c0538cc080cf019c05380070d8a423c1a9801280cf004c0538cc1000e028c2cd8dc7000e0bbc2cd80a320ba2ebc0338c4f05f6328c2d98cbd20b617d48598c1505c2082c5529223016e32d4260801f03a6068c16081af02a6149411982b306561e4c24b870120661e2c3cc83fb0b8604fc0f685db1c1a09847644067800e0bbc2cd80a320ba416c0f08cbd003e074c0d78525031e019c034829b030a424a053c0a7000e0bbc11780130d3a028c2cd905b06a643a482e85f50e0634545708263187908be0538013000e0bbc051859b20ba071416d800705de028c2cd905d045e31d46828bef0496371c85c422f85b6001c1a9870b05de028c2cd905d077234b40da820317ae24145ce8889051600e414183890f661ed407f90330eb204f4056822917be38ac09a80e907d247aa114c4c1043308bc8b940a78432001c17780130d3a166c1a990e90e062b8461e80a704e1086610c80071a4a06a41018bee8433001c33e82190026416c1a980070e1606a40f0c7df0c6e14f40f042198026001c1a9867d0e1606a40e2800706a619f438581a920b617d42cd80a30406371c5f382f701460b6c5c4828d10fe0e243d987b720661c8c09e845f0152156422d8bbc83c313ac91b85c28317104c2248ee081430284660410d817a4a6206fc21901e2037a050c38b1945019e4418cb4800f062c598800703162a92003c0a1087e001c25e818b0542043430f8337256633042c7859500ce313c7038cb502e31c5c21b410d8542001c25e818b197a0434660870b06b2019c2c78c4f101218fc0c0902f033e02a4300410d85420bb435e830b088232d42408cad0c5603e412883f307fa0b1c16480bd017e096a050c18b154a08d421f818b182a0b7c0c58007066e330425e8c150142313c0868171243a0ae415a820b054e0cdc6608305034206642b2855f02e608a40f08cad215e419431d858f048232d40858df311e9078610583051dba1d5c0f0903302763a8405481f90b521bac31d825d22ca1ab2114c2b9056a0adc19b8cc10da21a6c7038e17196a1d5c3438edd00c232b41a8847f03e20cb2086c18b000e02846278337198212f460a810d02e3054c33c8e07196a05c4656861d1ff505c610580eb1dba1d5c3ad8ea7046104361538007066e330425e928f034215942af854904521b342c7869b00c2381c10e8cb50d0e108c15f82c71c2e1d5c76e8cad08fe19d405e832c81430a9c25e817d256244340cc85650cf205c4050810d06a215cc2bc83e6821b0434030423583162a9421f818b000e305465e83c1189e42cc1328235196a328c65682b1029f10741c084c1029e1d34332861508a50ac665e82df097a330438587af24a642b442d82b50f2a1b742fa82b087db104c46543c1800e062c14d83ed1982369c1e08ca287db0a6c0be8199033e146c33384a903d2109c1f6445b8826032a21fc18b07af08045d742cf894a14442c785950c2a07a421f418b840a062c58f8419059e2d2c25e82db14aa0f5c5ba8e0716d239bc6d68285050e0a2c5868b7106b2187c38b858f0b2a10de030831f0abe1aba1ebcb1f066e2dc4442802b16d21ed42208759161a10dc833418b8832081452a818b16ea0a6c5ab8da7078340c41638fe08317081420c82cf16960f040c58b0c878308141678b4b08320cdc5b882db14aa0a341c480ff07810d6617692b308b50c8e2038358831712f414b818b246a0c8c1eb418b85da0c2c314818a89ab104c19a9292896b1b9c681864718d112a62ca83230b6e0a6c0f485e8894b109c28884fb0c4e16f421f44758e0642940a5861d20ca0adc15a90e10b1e05ac03086fb0a7e1aa222ec0e90791114e73b8720888311042c785950e9a0cac30b857a888312f491a84270ec618a42de814e886f139420e84bd089e0cf430a874c8703189c346418b8c2e0e040f490cb06a2062c06243c185360f021fec30b05da0fcc7358501097a1af42dd85bd0e6a07a412b8069083e44dc37985bf08a60b2419743ed831e17a21e0c3ed056e05f4941819f0332146c1c0c4bd0e6a0d440c74367815a02ac5eb433786161c0c852833704520adc1b381e906a201821b3c7030c1e438219bc4e90b7a15d2196c0f101ae048c88743238b1e16540c743198b2a1d8a167c3b9000d0a0e5f3824b1a0509ce39a86fc835b4a240d6802084c710dc76e8263173909c65f98d150f0e3422131c28318d1092e196887e839b0afc0a0c2c7042e056a012c1410621001e0038013157a325c67d8025039a33f41258c6504e230ac17582031c0e2f2c67b82630b15073601286bf04e630ac0e68275861605ee6bf817a84e733ec0128271849631940da8c9704160a1c17b82dd0d6a274c01983890f661ed4083903308f2044c042813c849709640e6c24b192d004e0038abd000e325c0098cfd05b6080c5e58205169609646328e0719ee0734131c28704e230aa0e6cdad0b5e33b2009c007039a325c17b86bd05b6092c18581a9010e319467c87ef005622041c487b319ee03fc819879b0d9e1b1c09e8c2b0152004a125c203179507360038025992e08145a54013898208d41058cf5039a20fa003c025154a001c0098025197e0ba42c38e13098d03be15080ee804b001c17c8013004a)) (q (ReplayFast.packedGroup 6 0x35404a88188057001452e8b8b001a122c5c28b8705b614f45be802b05161eec1c487dd01fe14ac1148b80801b00145bf8005040a2ba2002c0c502e2001413c800d1022098c14c825d05ba0bac3628709050608d45f282b184be17542ec84c685070a0c5cc839704ce2e5214cc0c502e2001413c800d1022098c12e82dd05620a6422e42b182e203140028279001a098c16e8d89222215fc161429997ca099c1cb8bd084bb097417586c5054a1c24211877f053211f440284c5050619845f64283888e15a4351425d85d60a943bf81050912184c21d8765204209743738bc30ad2211a131c279018a05c4002800d14e60a0c152877f08fa122492e8a6b14c618ec2128262801b0bac5308bb505622eac1cc86252406496c1cb841d174e193400642b1976a1dfc93a82eb054a10ec3b288051d4213141f78ba884f303140b8800504f20d44229841b07820ac45cc43c1818a05c4002827906a2106c1e0845d854a153c81088f501fe2f7407c812a8783031432d8171000a09e41a884530781106e22982a50836108a229c46501fe1632211c2dd04ce0b445ca441b854a106c23e82dd04ce0b445e4441b8cb6094c1e0c2a50a9e408407f84772122492a1acc54f11e90d4617482a504ce2e9c168c0a302ed0ace253859908ee0f941ad859284f309e4141c2b114d109e613c847d14d509e615284250cb6122453182639b52070604d8176800b05c406282a503820d6421f82630c4a1b143848d59000a0814577426386b205c40e0843f08361dfc1028aff0cc2097a0e0c1c104c60bdc13c8583255d09e60e08263083609e423e842284f3098c31b82dd040a099c4588aeb04924094579426385662bb20e0c2d1148505c6062817103822ecc12d80c5056229c40628be3248a06d431b865b1742098c5e7840f068603fc23b90910f1d098e48883b9049240945ed424985ee200c40290330eb2408409e90231c56016408080e908bd070614182a504ee1a7430f827906a2092413183c106f2038481187570eb240ac40281c124e90f0612783c10a562f1c23e8bc887831adc16d82f71006201434f90330eb208fc5cc8b9b204204f48118e2b02061172124c2a504ee1a7430f824904c61adc16d82f7049e114c40188050d3e40cc3ac823f1732408409e83c12045114e2958bc484c7098c5e842778c3e1c0c07d8277071e36d424d82bf0b2212740b586ab0a7e1be21a8c69d174e14ac4019033087e187c15287030bd60d548f742798d3a187c1528a6504c714ac13c880482e303140b880f90c4a4abc07f835114e22ecc81087650eb2098c43583971782120c5f54351a55e03fc07c82a505da052c1fa817907e6085409091e506b2496c810876520661d644018e2b125213120b8c0c506b205c41a843c19c5603a407283c882e30f042368453084605c425182498c3e0bb415282130cc6115412481930d5d128e16d820515e22bac57f869f0a5505c630f82ed0b7e16542c782a502e111b630f82a50e060d54211845388fa106e1028af48783114c235843e86b3219c53040c5818a0d641e08bb105ee0b74102854f04ce2bec09e8bcd0152028c20d8be101f21f4a20dc48908b62efa1f3c05910e604d21e0c0c506b21214246848b07820bdc2f182dd0a9e04ec09e826701fe0f9c07c841b052e04aa20dc46d083609045dd446d80b20b745ca88ff04d700ac08087b50eb209aa20dc41d01f21dec7cf846d17250f9e5f28bc717ba18dc20d8bd287831b0c24b8ba505d21d241338ba686b3298453785e314e60d64242848d14d6298c31b874914be299414582f30b910d661e08a6e863b40cc8158ea7204204f493a8e33063a04041f78358818b03141f384a317ea12145f544a389461214241847d177e2f846d98179179a0fec5cf44a3892e2fa4246848b17762f746d9817917922e6c107852a892f2ec42428bac88bf4b54040873c8847081457b43fb881e0bea1f3ca6f090a29aa062c3e7018a2fd45d9848d09162f045f1877b179e14ac4019033204203fc95740c587ea0fec36180c5102e122c5f28bc7081e006c34490dc818b0fd438582ed097a1b7c36e858f018a108c14b811f0cde09fc2a8847688a72e9c01b8aec887f1fec5da43fb87ea18dc21f83fb17622e7c5e682f7081e14ac16d8343100a03fc3ac853b0893143c811443f8c6e0fd4211c41b0cda2f6220dc40907f62ec45f08489040a47445df8afb0152104c1fec0a301950fee2458bab17320bdc145852887cf29bc53883f50783122c53443818bf62e0a1acc03507910d465d9820515f90bee085834285a308ec53342c985ca139215cc40914cd0ace11d8ba8843f17c410f42b181f2189420d42838fd203e417582a10c0d09e63ac82d084e71cfc460808d099d09c690684850906322a131c837179d0986175823484b72fe41278bda81e746c407980db1f3d092e15181768483104c2f34235854a189425f92030d661ab410b8ebe8463130469f865b03ce114a117c1dd03e906ee35a8065107206ec71941ed897219d20f0c11721ad06be14f812a831f02b402c8112830b139c7f1413f858206bc0a640a7894612ac13985ca80cf0b04163829b04f1004e08d81170135001e03380a70026001c82d861b0c1e0bbc051859b20ba1b8c2e284ff00c243a434e910d000e416c2fa82ef0146166c82e869921be) (q (ReplayFast.packedGroup 6 0x18dc22084d3071e0ca45a683d50a550ca624580390ea22d2205dc07501760c7626e85a509c902ee07282ed0d7a02ec14b84a7023e04aa05dc07509a60c7405d902506a10c7603a838e834f2cdc2fd8b2a82ab20343de88c3050a03a6402875920460384401903304a902ee16d880d0f7a00e434f8b7880eb081403a82a501d203940aa80bb247d05560748101806e2a7205dc2771542122454d4075840a03a43054059a056111435b805900ea040432181a701761d041d7838d072a12641948155085e144a0fbc2a505da1af42538378828f1a7c26282f7063a051c03a40e9840a03a40fb8cb3059317ec64f42b3819e0f2213bc7170c3e0bb418c85bf0b1e0c7c124c5630d5d07de07280e903ee122423e82a5006e09242fd8ca11922097638b861f05da0c642df858f086d092630f82ed193a32ec64783190b7e1c5c2c780610ac6117a0fbc0e9091633142fd8ca4820b0c1c27440e9840a039407d80e9020903ee1858703054a187c07d833703ee126c37f91a70d65041665580370882324a074c30b01ca03a438182a50c3e03ec19b81f71a86126c40086ff098a07a440285210eb20b2412640e981ca122c655803708823262072c25d01ca294452c8a4f06d24092072c24904ee097417480e501d20ac45b340e985ee04141a7921b100a0a1415940e584ee0ba4124825d03b62cdc45c8b2d10de0fbc060813701d203941e445118aca22f2124c27704ba0884174851105ee092429288c90a9e408409e83e70eaa2d4a292c2a505ee0d3c40282b3898a176413688c084930bdc174822106a20924464854f204a4084159813c84930ba424584e511ba18dc13390250492134a288c25d071e2cb4152847d09122cbc2758b2684ef097459a827716f6093c5ad427784ba2d9413b82a508fa12245b684eb1685143e51e86b7047d140615287170cb634fc2de85bb03d2188c74b86ae84bb097428082051551140612e8205079b00ac0ac4375879a09b492f425d86ea097428782050947331c2fd8ca686eb097428082a508fa128c1ba823b040a3282251c7e709460bf4136450f8a1e0a9427c847d0912081465c84eb1919143e10282a509f611f4244850709d608ec65045078476320a280c20509f708ec64f425d84ba13e42458205198513e61028cb084bb08ec102825c86eb198c1ba44eb8e2e196c69f8d7d03d113a60be83aa879317ec75683c91d41139626e8b6a89c3214c3ee832689bb11f42428b6289a72c742458b20899f31447038cc48957042c1c444a985562012253c2131c460084097882e83f307e40f985bb032605ac357422f83d208ba0eec19303b912963ff8c9c871f2cb42458b3280e301c401041d58d7e0c2c6bf82eb01460754166853283ab0bac0d580a3013a10ec0ea84af071e00a2251c23b040a312224ec4f30b5e293a11cc0b304710fbe17483ee88db104426243c38bf631220c6c7650eb248e2038c18d00e102760d880bd0766027404543bf882643d21c7c0bf02810c6626f84e106310df6176814a868b0efc1e1837d068907de381838e830306042af819e83bb07dc0f9853f03b9117e1ad8d5c88bb327c2d78cb288a715842b3806083eb07a40fa443b83560bac7de41a18ad20682211c4111919106e3c18d1888030f9c09d43ef90de04d21e0cae70fda2b321c0c5b30f190d465ac848b16a50b0e647848d19890ace3f183e6853343c465340c185d20302147cd0b091a335213bcb6509162dda131ccc3091a323212ec6591949048e52b848b14a1040e091800d02060972091c00d0406048a125c40f104108a61028a4e824708a4006824b0246200413181fd19220f4c6534263854a187c13b81fd0fe5048e00682290496048c131839703fa329c64f8ca90efe49e2131c1fd04c5048e180871708d6196c21282a5072e07f46538c9f0912320c2098da9024609b43f39183165610e441182b284db212442990330e4e04ec1368e1484ef1c0c1aa424b84ee2aa4174823504ee2aa401581591492028c1254277851e2a74152840f0402075c524827715550a3e2358aab04d700ac0eb4229801a08a413581038406040a135c00d045209ac101800d03fa329c65282e9091612341338c9f19061d24648426b84d60a0e101800c84d70034135822884f321b4640426b83fa32941fa865884c708043398b2a84530034114825d84062a8a114c00d0452080c5538aa905d2182c24680f9083a2a6c747823584ce2a72114c00d04060fd4305417188121044557410383fa328206ac20304022922015c409153d0036002800d16fd005616d82f70a56103c4018805101a474481987590f7a408447a8e2b06220164081828f0102025400a400d800a00ac5c682db14ba0bdc474854f204204f400687b5020a1d641f3400d801a001452e82db00562e341338b8101460bdc2a7813d0152408407f8613050a04ac06580e107fe4a4470a402b800a003416d8a5d05ee00ac5c0852b018b200c402880d20661d643de84d2805700ac0028a5d06a61c0c1c08b8e805700145c58a5d16fe0bdc0158b8d05ba06e42f1848b20662e3c810813d018a12145c340c580b22e1416e88e90a7a09ac5be402b800a2e2c242800516fe003416d8b8b14ba0bdc474848b00562e3c35b850717022e0c19383a90802200c40287ad23a20f2c81987590bca02cc0569021026e) (ReplayFast.packedGroup 6 0x40cc8158805204a32846528ba9194e0c04409813b195203fc0dd436997560d660fe8c9e85bf00340fe8c0e80b305e402c821504872cb401b8c92842b001410a8759100a0da2080c101149106f616f8289037a08ca10ac215048501660bc8059165a00146088aa1193e13ec81285fb09f220146598759066e135c8e3808d08b501660bc800505fe122c1dc81db000a0d4442d8765100a13148128c0f12f22cac65282df1dba43f43ab8761194e0cdc6548ea11d5a49d407f85ad0b5617442e6805903c631221a8c48b0eb20d3c76e8c19182e303c19b83298bf6306a18ec70f0eaa320a17fc7370eb2201401584c483df0a6c0f7414785b600cc0a387b2820b0b6c105810485db0a1c255417982f20bb418e820505b60d445a488c9065214ac2078803100a474410190330eb20bfc81043519dba1d5c3ac90330f6a20141019021006614ac57880ff03c62c6218ec2db000a081458281550a550bb60bc82ed040a0c745a98329a04a080c401880d15ea40cc3de9021006603fc0f18b1c863b3b7487e87570eb240cc81587b5100a408401980ff098a080c81285d524ea0c645798351066e2d6a18ccb2503c62bfa17fc135107604da176c005040a2c2423e848b16162c3c5839025040617ec402800d16260d3c2b88b1083771c0c32d87f5214a07ec11182b501f905e60bc81bb1dba1d6440282050597409452740d581aa219a13bc215165a090e76e8b00842b1ea491c8c9301d630320f0c8050eb23b740ddc20514a105e6002815682cf117493a4157840a29120a0c29f23520c1c0f080288247202c648410d897212dc1d981ec820b0a1c0dd40fb8c3a0fb419a84130a8616541ef40f985364a0a079ce11109101d62048b52802b0bfc3c286e90b5e3282002c22100ea0434110807501f6088403a800501e6040c22b80f9002a19742418203054a0bb41658b26802b00541108075000a03cc081845709061c2410182ed164e18948ea40f9802a088403a800501e6040c22b8483020a03e43128203017621ac593410588fa115c1768b6506b22c7200ac0150442041200ac22100ea040c22b8005002a05e410182ec802b088403a8103090603cc00a846b024636cc58b8e07168900561108075020611f4079867d08ae02ec0a0837d119200545a4414181e6088415280750206115c18e84c507fe048c1f992af06fe0854090856900da0e8a091c45706520c62079c22101e601d408640f3844201d408184850246001407984570282059c0ff815682cf12140ff8cc282af09c41dd82411931050611080750206120c2428123000a0c0407980f9085605045a085f510d62d340e18b5882832ddc17481f72305048e1108075000a03cc081812303fe12140bc845704e231446d9824311e9048e11080750206120c24280f308ae048c46e8b411b6600545a6410d81aa0012079c22101e6041603a80fb84020012079c22100ea1374081407580ea03ec6e5816701f2189491d82a50d0204140a092af02ca09dc09080f306fe15a48ea90cd0e12168c0b5865303d215f2082c2a501f205e41fa8469255e09dc91240fb821a0de4082807501f603e452c8a4f02ca0b6c8e48a4702ae3b4c286841d0f7617d47cf87dd064e29321bcc07501f604141fa820502af295c2428a52821b0814082c0fb00ea2a9c524810d15520eec54e91bd01f23a4c2468a9a81f701d408282a50c4a4abc0b280ff030209dc07d90212066200c0a0812101e60dfc262856907fe34da0a0c62501f20fd41cb850106fe1c248ea40fb80ea041413b92af02ca372c0b382a501f218940ab80fb02820484079825106d320042624277854a03e43128681017e05fc90e81f3057e12fa0a0ceab08d20afc10a924d028103ee95780ff07ea09dc07d84c482af01d408292af01fe059458a834307fe09dc5978483164e055c05d4277872e20020fbc84910a640cc39381f684ab1d640d84065a06601920fbc13b036340cc35a813d02920f9a082c07501f20a84082810d02ca09dc10281f704a90596150821302fa23e47118165005202f40d883bc84ef048c09580ff04ba1f9c424903302760bf4626848518a1097665c84851985094640280fb10961f9c65c810b18a5048e5998485165d043615080f90c561fa475583f304a23724340870b057e085c10a816703d2056c0868832820b0a8403a80f907ea041409580ff0246408410281f7a0661ecc2a78b7700722c8a091c07507ea03ec386841d01f2131409181f705ce09747cf880084bb17d431686190d922124819813b1d5a0bf462a84c1091d07de2118e93006e210a091cb33091a14ac5938e93165103ee40188052066212c810813b05fa314c3f38b1481cb3154703847d196502ee58a8b2907f62cba03ac0bb00ea07dc52d80e501f6048a0fbc075017629440728277054a07dc523847d14a60974526840f093909de03a81230177039405d80fb01ca02ec0fb807504ee0c6419485fb16a90ca623e8e0716390c665b3847d16dd0bb6596847d165d09de07280bb03ee01d40d3831d065220ac26283ff05b602ec38b80e50c3e0a9403a82ed03b6051c3ab90231c5603840468469049a1a0415f8369063212f42df827702b6163c8ce91e5063e1a541f043698bf614ac5a34329854a09742958b50863b0bdc1528803100a40cc3ac83a6817701d4072831d0176))))) (q (q (q (ReplayFast.packedGroup 6 0xc1417e83011006201407f8b3718aa2ed43ac80bd017e49b438d80d7011a037c07b874300521c2c19f8433015242dc1828c8f06022ed405f8363018e478201bc02d000a29240158037098a2a74402875902aa1cda016c059015200b403a82f7027a40cc401820504bd01d6102815705ee02a409e90330f661d9414184d92502078403a820315f507861018afc80eb055c05482f7027a1d943ac91d105063b7403a84750631055e05482f7027a1d943ac902301c240cc3d9921b050a47948e880bd040a1d64715808d204603841ff82f7000a055c26c8edd00664a0403a84b922de0cfc0148421022e113c591861d1641055e2048b06805b078402c800502ae035405481db045240944018805101a1e643ac884b0f7a408c715803301ce038c1028a4d10d2291c24987530f4e02441278a590b52296c10d87df14ae294c146834d005a00f414d817d1e35045e08b80de83c3016406a8005017a02fc1028a45149e093c8128a5b100a20340f087590f7a035c7158033011a291c3a181690a7a292c52b848714a509a6377832684c7179c653410585e60412128cc9b03862eca0f2c1e5174a0fac64541e5848603ea0f1cca71766090c64641bd894a327440f8ca883672ed464782431951051e8e881e5245d0406202848d19dd02ee53d832714f9024e16c8bc080db243c715405980b201b4080814701262ca457682d51655024e01b8201174d01660368101028e016457681fd165501660368101028e016405d809308ea078c0d3c2011765024e0d3812f0125069e10080fb974a12345d840bb840210fa049c201092d01b6080814700b20014036809301f62ca4580852b05c60b844018805166a1e6c3ac84bb017604d490380e1090a12345978279083a130429e8433089e498419c861505fa082c14481e9107d03ee0498037034e325420e853d188e00146068801108603ec26284bb193220143ac8795247249b407081bd089d069e01b8485193203ee4008843098a42841b44093834e00dc4228c9c80db04040a38059000a01b458082e1034e2cac81288050eb204dc09a808d01c21d0c5938483091a2cbc1188b3280db04040a38059012601b412880fb036632e40f1c2410a0a141a0d9c4830366141c64640fb81f6078a128c12f04620d740ac826283c709448128ca081f7115c2418251204a320c1208ca680db11d40a78271066a104c1ce929300da078c07d8ca1204a20143ac9239059e49b207dc485194a314420482fa812702740ed8005012609a407d84830586090425142c385ca07bc6478c8d07de1f9c437873f006a038c194884884d30bfc1ae8159094503ee65c824106f1024e04e81db01f6024c138837d03c609a422d409385fe0d74262809305850df61be8cbb0bf632821bec485099d03ee0ed80fb0c3a0df41bc8483191e17ec641437d897240dc1ae80e1098a1f8c91c43799976321c049846c817715c410d80ba86d315c410d8c9511ea311a0dec5f503790d7620884091905024e40190331d5a20143ac82e5247249b404980cf065340cc35b830502920f2207bd02b2066187423f80f71f3e1084014811b04d6005447a8cba82370a7c08d812a84d70f0c62a41ef8652303a0d9c3bd02fa0a6c95881b30cce114a080c14700b22924080815582aa29841358aab153e0f348128aa9100a11d43ac8aa72472121424680e103dd05560aa83cd15520cdc0a791c282ab02745558a9f00560f3481285af09e62aa44018805151240ac3ac9061247218ec0708155154e121424681ef95463a4c54d41558282187407b4147828e07bc02c820502aa0c641b4837906fa04bc1018af6825f104c19a839d0d7e10742608e9305fe0d74078810d825e04321bec20315dd0de624684110406131400686ef06f10da618c848509060da4120820306f32bf423a8afa86d300145a08b0308ea0df218cc20315fe17ec579414783de051c102815585b6055412fc52b204a2d1a0a3c1ef00b2051c0ed8205013a12e412f831906d20de41c6837d04820bfc5b6438d89720de42468411098a1bbc5b68b77046310741184379800a2c445838b0b204a1074254436983b608140a3825f06320c2c002845709060da41bc867b06fb2d0c59d86ef20490de658882411605097e2fd8b5b0482097c2088b3a828f076c102809d05ee00140a3830b08ea053c1b48b0b16aa2dac32f902486d30814242848316822d6419a8413204a0e7494988030f8601b481981f311ea019c5904147840a00141b483190bf62c1c5aa814705fe2c6c59d86a3091a2d6218cc00516262d748128803101a40cc3de9021006603fc18c4369890a120c1b485fb16b203ec59d436996f203ec5a242ff866a104c749839d06ba035a0f7c1ef01a90b2e1018a6e83df016400281ef02ae081452682cb05f20bcc52d8a470a7a294c24282e314ae086c52c42cb949a0b2c1718a58859708a4812824f101a296c3de80332502291c10d8a5683df0164102809d03de0b2a167c0e1011a45ba14cc08d0e8507be40687bd100a212c0028a45149e00cc1278a4714b60a6452b905914b207bc167429990961d6425c84750cba29640a082ab067e09ca121c301016e101485b421585322eca0bcc46f175901660bc8059048605e410a805980b205e417f836915410bfe002847d09160bfc00281bb85be3b7487e87570eb2) (ReplayFast.packedGroup 6 0x3b340a24101820200141858219037232346418c0b204a0bac18b41b985b60bdc121848b037207dc819918320421a3c44681b08487000c002817b184d086608081e5191a320c3a7905883cb0bdc0abc28d0a51040e00d80c50126040400281ab05de06a4000801f0a1201342628805101a1d643de864f24360c746059277090a03842198c86820300145579025100a203442587bd02022ad482c8ecd05d629e2080c1a9151600e454d4093818a04040498bbf03fa334a049c101018a006c10c80930506302c24281028127088404981570c9e090c0f28c8c84870c0417082d9239602dc14742198202031410c800d0506095210cc101018a090c10c825583fa320a10cc1010602122c1708005018a006c36d828d090a1eec1c491cb0fba03fc05b84c5199e130466682190099090e17088f7174a0bdc36d828d0f6a1eec1c48e3323961d643ee9277204a20ea11cc2550f6907960f28c8282af122c0ab8c85090a14f4643415785b2121466d853d19bd024e0498ba48203031454d820314c50316159848d0452090c15d810102ae0b6c20880c50989055e15d8ca5132e330c6288411204a0d0c11c90b6820312341598243057600140ab801b0356000400f82e5082a040485b880501521d64065808d1c56135c60b42bb85fa0bdc62842b3803600140ab848d15961014262880505662a0c00082b08567055c246800515961014262880d0f7a2a9c01982591529090e176815682b302a436782d324aa07cc8ba847a82af0564246824302ae2ec2121c283091a006c241848904062f845f484110a7a131428f8b9e82b31234553848d0595055e1218ca4828f00e41018a5e824720343de88051096416409192808037001400d814702ae323c6748ab705ee0964294828b18c5055e0a381571916093c6694157828e001400d81ab02ae17ec1768159003e0b0c2918c8282b30564291863f101e43720acc5fb18ae103c18283cb0c7e31620abca9b049e2aba00dc1470036323c1018bc28037051c00d8bbf0406322a00dc1470e1600140ac8485043e006c1a9815712de302c0088c8c82af178c1018bc08037121410f81570036075c101880e80372e945db828d003505663858147000a05641a982ba828f0acc0028147091a33145728411098a201440687590f7a09647159023243631f404680e1050e1f4c62042ed84b20012159c005028e076c2468411098a200c402880d206640ac3ac87bd03ea494c6cf82b31d4e486c81580051b3e1a12159cead18a2257c7159023006a0aca0facaa7049e2b2a024c4bb089e0124225414785da07d424681470fd62ec20a3c2cf050610440a341f583ea0bb62468cc504062fda0fac0050e160d4c24682e503ea075c00641f5898a20143ac880305c20b3c26b9277006a038c0fa42e588162052167c2cb154d0b0e63085e318890aee54d85e31569051e0a384c50dde2fd2158cae31b362a0a157cae71b362a1a080c10109890aa618a8c9c80430a8401084ca85330a5c02042798eda07f43b842778a9e14ba13ac2dd056109c635f827484c7028c829400f8542211a000c6bf0616027c6bf800f106a15fc2cb81cd0002411208ec6bf098210742398119023a043608681ec8203102c080425f8aba0e820eec51b03b900b617b802c813f027c21d423b88ae040a053c2bb014d08ae0068b88845306d4002421f8442040a06ec0dd043d01f62a3807c83730b740dc421b8d82174a008cec7002107d60eb832883c30cd417f839d07ba0e9209acacd0eaa04d20ded0631025069e1c087d0831b45d41a24159955a2adc3c08a6282af307400687811851055628e863081cb039465d412385ea29c207dcc4305da31fa07bcc17090a304a06fccb10916330a03accc7196643f460d40679966122c662405994ee2a8487e8aa8806f42dc2628301100a1d6407a402d860a0c045da4005805a01640548005006e019c40090b7098a1cac157830505fa200c40281bd0f321d64091827700ea2ca458a83a90ea614f43c88463165d01d60168067006e01640548801216e0aa426288050eb204d4070872b01fe0bf43d4822b188d019e0338075006e00b402c80a9000a03dc07c80df029e42dc26280fb05fa0c044028b35162a2bb4425905902d22cca0a7c3ff06ba102413140fb805a019c00280f701f2037c03a803700b202a485b815905fa069c62980bf0a7a13540b4827081f33b7487e8759028a329a07bcb01181e08ec60c40df996213ec596406780ea00dc0168059000a019c1ff835d0812037c64f8335073a0e9409783dc81bf122c652833708fa06ea033c075006e00b402c80a9216e131439582f105520bf4180880501fe1d6409b8135011a038406f874301ea03dc76e8c4b02fa0a6c958866700ce159c0fa40f780b202a485b802d098a20143ac830101ea00141a88c1081eb003476e8baa81bf00dc02c80a9216e00b4180807501be11d407d8475029e09c206fc03700b202a485b802d098a20143ac872b01fe0c0417e8075000a1c3c06f8edd1756312c19b817d053603d407c40df8912304203ac03700ea00b402c80a9000a07bc25190fd01be0ffc1ae84090bce327a06fc159216e0c1459b4075806e00b402c80a9000a07bc03a835d08122cac6548ea10eca06343ac80e101d649b414c8c9e80eb00dc01680590152001485b84c50e56)) (q (ReplayFast.packedGroup 6 0xbbc00f8023061600040d48053100201dc5fd80f705fa0d0c26086cf05a6030c85b40778072004400280230356007c0298801098a201c41488050fb21e543ac88030f3606a4000830b05de0b8424584d724ee023407082cd039e417429981530afe082406e807705fa0a2493490b7015249540f985a902e619fc2ee40779892311c625924109760c942264053800a004401181a90036000418586e30356007c177803906d60bdc0f285290516300448d8bff204a10241d485c11006201440391d120661e643ac87d9105202a405980ad204238ac8119255011a025406785a903d20b3482e83e9078e0fdc2ef91130a6615fc3e0865122ee125492085dd03963d5a011c0050022014c03380ef00ed0086011802080ef00e40f782f70a520a2c60485fb1801019e00282590021014e01c848b03ca014c164806680a70014008803903ca06ac00f82ef09761c2c36e85f504b20b8440084c5100a1d643ca8137011a073c0a9926904d500e6002801100722b2c029807704420ac40a240778072014c5718aa705b6006c54190fd15a609041338abe80a700e4002801100a62b2c553800103522a0c812851f1529014e01c8ae503ea00e6002801100a600e453b807715520ba403e81d5046901f60028011007201dc554805314ee0bac555825915123e5c766885a80ef00140088053007229dc000850b09162a8201cc053000a004403e80bb01260bac020807700721ed476691d280ef122c548404185d606ac14b80410012154c03b40bb80a6001400881ab003e03140d480010176083c53a40c580fa0014008825905b6029c3af848b15ad029e54c824f151d01f602980050022006c03e80a70d7e0c2c176817b150a29d4120803921d602ea053c005018a0bac053810300722a642f18a9682071ecc3da902b1d9a0abc7cb8a96814f027c08b8297106a01dc020407d8856014c00280110356007c03e80010176040c53d407d8e161fa43108a8680a70884029807d00b2014c54f807d1552416442987dd003609041938a9c80fb014c1108005002206ac177801f153a01f40d4848b154212ec053852b100a1d6404484b1200614ca053c1a906160bbc0d580a721161b74299821b0b2e054427a85e080fb00140088053155606ac00f8a9d0a56200c8158f9704b22a22029c011051a122c03e82ed00a62b543838a9080a7004403e82ed000a006c0c480530316049e051809d022b078422d40538312004403e81150e1a0c2c002828d00360dac20781571e963f6422b84c122f6049c09486fd0b763e547c1832b00a6058c03d4189802201f4176801b082606240c5c85710e22b020c4c01100fa045438682ed0616001417081ab018e07cc0b9815709821bf431d84f704ce2a5a0abc2e1090a055a0a6d17b0b7605320abc26715b5045603e80050022096408a4147819607cc0c4809a822b0b841ec887115ce1d7c54b40bd817e02f406b8117106a0cec9498451074a047c94d820d0b3101f600280110356007c03e81a90496045442b8648822b004400281a90916040c2428327158e2a3c56286cf083a00cc82a80888207004400281ab003e092c0d482ef100a20343ac87d90f7a38ac8118039011a03845478a9120ba0ea42c2857f0b220f1403482c480fb001400881ab003e01f455c824f158501f62958803101a1e643de811525022b3c15683d8802301f400881470406040a0a3c07d00222f645d882f7204a048e401880520661d642338528820707f465240e385c2201459e880c80fb0b3c008c07d0022121410f82df00220a0a049c48b14fd01f6049801180fa038c00d8011091607941ac8103090a048c209812f0bce32e2091c0af1002425c82c4103800a040c051818a820707941808801098a42dc4018805015202dc81987590276135c93b80ff011a03840658485194213048a083930865038e00d807d091607940718bb317560b8c1208ba681c70014177801b002201f424582e1044207945d48bab204a12ec40287590f2a135c93b808d01c20b343a18485175a107429e8385089e2e4435383b70bea40e411940b59092214c8198727027a13b426b40af84a2329a03ec01100360dac002848b090a048c1018aa3153e00ac43e8aa1098204bc29e85b3204a2a740818a891006201440e83a905de0a243cc8759016a02bc1fb84d724ee0d24046809501c6450441e83c7024e01f4793412389162984533802d0ada051a081c10315522a7c54e84e120b1040e17a812310e22b341938ac0805b29ac29e8a688023040c008800d090a087c10181ee8023040c01681570022069e5da81fd19510046081802d090a055c3858005005a00441a98159900221042d8843e8207040c049c00d0406024a081c159020620440d34159820605640d3ca6115562aa40de905882b3040c43883c104b5040e081881115560c0c53041038e1600141a9810310021314401902b15561ba42d88a6082074a043d987bb20561f740819025159d040e0d386e882032ed464e81c319510046080838b12f20044653410191de00445d940c5950a178c543409394ee121410f401b800a006c062809302022acc669810319ce0ba481282671996075461286ef1915040e0028093018a0404559801b061606ac17781a90002007c62f804d05fa0d0c85b80ff02b244e2080c0c50126006c08181008373) (q (ReplayFast.packedGroup 6 0x5e2088409002d01a617b813d0a9e343a033c0050b36416c8ec80a5207d012e1dc82f705b608a48e884c5100620148198759204238ac8118081006a4b5439c83e9047e1adc1018916806704440d0907d02c20d1a00dc00b000a00cc00d804b014600e41ff8041013a107406580bf03da035c3d5404b8066002c01c83ff00ce012a00dc03308ae002c10f803907fe006c033c2f70002001417790e908fe1cc42cb859101c203c418f90231b521d5c04d90330a5d00ce0058001000a00cc38482610096028c00d809d00ce0ffc2088409022a335413a8cd680cf00140ed82db23a213140548803100a40cc3ac8059204238ac81180cf006a0ca409680fb1a41006e002804b0146000403383ff0822102400d8017802e307c66a859d19ad019e10184c5001a1bbc12d404b807210242078cf104ea33ca022c039081e09e2020c2f7050a14a201cc3d5098900ce00082f7000a0bbc874859b07aa13141ff804d0a520a142b4819f0f860e8a015c41300370cd438f83bf07c6150c30880d28017001400d81ab006600ac00580a3003e2aa4262839f100a15fc3ac91db00b21cda005c033153a00e4019800500362a7454f802b0002021c55585af098a13cc4018a890f3220b40054033800a006c0d58041003e01140338033158a43f4025403380ce00140d5801f008a00cc8128413000a028c0658001100a212c4608259054e413c2b491590ee500ce0028171098a201476682eb00660d3c53f4033901a1ef400290fd006609645484067800a06ac00f8045048205c49278059897202743ac884b1d9a44cc155842104e648748624045800a2b34127902515ce20340ea87bd00b22a12020c2db00360004020804500d20b6c8128805069e099c55d404585b601140338805204a01a61338ab880cf1b1400281ab0eb2212c76691332046460c0e480e10bea114491d8339054e15a48ea86af0e1205ac376857c808b013492780050eb2212c89980232045010616d80050082011456a813501d603bc5424045800a011455c8ac50a5620143ac8edd009703bc53e4045800200140439025008a20143ac8edd01de1d12020c04105b60014000804b159a40941278135100a203457380e10eb21ef435f830b1c56023402c8a8505d6027c25f82bd23b635fc41a81cc80b300140198259152d012e0008005010e18740258ab9159e103c8f3863b054e12ca025c001000a0bbc874857f09761b9430e808703564094402880d0eb21f643de8e2b2046023407081cf08a2113c02583250842107c41a815b0016032c15f80a707fe12fc019924114f50106000804100b22ad42448ad480b30164557848915890166002804d0002021c26288032056011412c8489079d01161278ad68083013400281ab008200b407092c080832b341278ae70082196c2608d3f083a1c82020cab509062b6a016c2ef0c3a14242284023a30642f44d5401b8002001400d8023005600b42488aa900822a6c2628241100a011402c4041808212245504045854a3662020c11d09062a8a016c01b00462a74016803987a62aa2016c01b004600ac000800505de1c0c0a58db5154200b423e8aa30cb61fd409f8da90446011407e825f0232206a016caa1153a105454d834122d5008e10180050046028c00682b9098a201440687590f7a408c76e803301c229a452f8743005a120c531402380020014101800d0572299426282e3100a29c43ac82ef1dba052c534401b803600ac53081d71555006e1018a67049e29ca008cca108fa327a000c001004600e40028011003601a402080a30826075409380cb01520222020c005002203bc011803900d2019c15d80010082326460b82e30129010680e84c5100a212c0208c2d092630fa034c001004600e40028011003601a40518413013a049c06580a9017e022404f8029084a01dc655408980ee305c07c8cae80ef0bdc8e8813d0812153c6854069800a004412c8092808314a41438c6b18ce09a463d4001800a00440d5801f004600e402082bb015a0c2c000901d098a42dc4018805101a02a481987590fb21ef492a813b0b7616f407f8069011201dc60b40899dba31bc0198cae80d30bbc0d584bb04ae01a4370857f0b2e21dc0ad8325083e02246189241185902b60208005002206ac00f8093804600e415d901d098a200c8158093198a485c6524093824600e203bc4490a51010600280110356007c011803903520c1c005901d01520c848e88cc48047001400880ef00461c34020809300ee006c04a848b015a104c2f385a70d4a327c2049010815b20042628805109641644608587181902563868011061600e400d8c53194e097406f9025081213048bf812f10060d0c2d48c9b0f3203fc1d48879228101060498011000a01dc011801b00821c3487980950826049c65540959002025460c88251819025640084c5100a212c82c84851971024e01180050022019c077801b00720bdc294828b03ca0b6c603848b04ce300c1208bfe80fb331c1e98c9c80ef001404982eb0046019c03b801100fa331c0dc8ca88127008c03380770036121403e8c1b198e01d465d82e104ce1d2464e407d8072019c011807704d60bf4002863f205e0f2c05483ff07fa200203bc039000a004417b81e50a520a2c0778c070bc63022029c3070356045c05e8146804700e400280110356) (ReplayFast.packedGroup 6 0x7242fa8273084e00b41a784c5100a212c8c187591c2a0ba435a880313023044625822505fa0d0c0838479216e0214089402d853e19740a085f302de043a00bc4c5100a128c00b8d9b00e9005e0d584c506421df440240158022001400680090016000440084c510062014819884b002a00cc00b802d000a32c407c8c1903b20a9427591fc802f00cc004801700f900ce00080150016002440084c5100a1d640088005001a06ac1778087002e1c6c04f81d9054a09ac07283430e2e109407f883502560384099808d095e41741da853906b601c200bc00b0012200426288050eb20044002800d060a210422e8edd01de07ba00ac00910021314402884b002200140068001002a021c00b802d9d9a0bac2fc8634802f32c42448c8c802b00240088015191e122465940158016002440084c5100640ac8198005001a0c141e581b71d5a367c31d917501fe09ac23b8014802300040028011002e006e051802a802f00440008005001a06ac004800b002e1b1440084c5100a1d644258ecd226638548c182b5039203842fa83212476114403e8339054e15a482781f90d5e07c42be816a802f00440068009001600040028801098a200c40290330eb2005c65384a30bf600b400d91fc805b0a7c0ec865d1832014c93b80e10256031c92a81eb0b76079c77d8248802f002440084c5100a1f643ac800d00020014177808721d218742bf8017193a32a492083250736114424f8c1a802f000400282ef21d20034043800b098a200c8159033002206ac004830507960c846cf8ead0c760afc13580ff1df6005423b835b0a710046002800d03560024008801f002e01644028036802f001400681ab0022007c00080090016108c26284a310060474819825923f900460028009101e131440287591096005c0058009101e13144028759000200140068011194e17ec01686a3003500b66468483197100461bf81ab010e00b4070927703dd0036019800d0012002c000867d0082104c01c8049098a102464f801101f211f411d81ba8093200c0259033042900e6002849106a612f482d86e5034e1714350860f007213fc1d18061098a0d6c2048010808300cc006800900160004002804903c60104025c8050eb2212c07a8e15230610e41ac4049892206cc01c804186ba131201cc803100a40ac3ac92750b6203d2019c005001a028c000802b000a0004005800d220a12e400481e30082200c0198039206623d40244041800a00048828009006d00e625c80a310062014819875910960aac70a84ad04e6038419f8040806f053c262403390062014819830f02f10036004800b000200340198101007202bc40082e90d6a00240058229098a00dc401880520661d6407a8301015602c409d8149022500e6002819110021314401880520661d6407a90f10e520d62006c00d0012002c0008005006600e40578801000200240058005098a200c40290330eb2212c70a873f2306038404685f52476114419d81a7008201241a188f501fe11cc0bc4049989207f45c84041822e06bc08d80ff005201e409c80a9011500e6177814b034d00ce004800b060a1b8c0ac4023891232c200dccc718a612842394017a266008c70a400d8012002c40784c5100620148198759001a03d48788c830912327a006c00b0012203c262880510961d640008005001a078c17491830d96385439f85f50afe0384046873a801b203c262880320562014177861d029601240d982a9082e49d494e85b107522ea2004c00b0002001400480170772028c248800d03aa006c1ff80390eca1d64811854f01c20ffc0198ee1081234040758c3280730bdc29740338812010200dc0050452474426280a910062014406804b20661d643de90211c56408c90d803501024b5439c83e912760a1c0968966801b08a40058009002e0ee40028001092200cc01c8203001a006c20490fd17a500e600582290012005c1dc8005000212440198203007101166cc87648083104466a403987fe006c2f38409034900ce17b82db23a21314401880520661d648108e2b204600d404092d50e720fa411f86b5122243c44f840178002001400b803907fe013402085690b0a413c019817f0746426432d8d3f03ce1aba00bc039002e080c17b83ff001a02d42a5801b88122f6a00bc001000a0bbc0a5804500020bdc03480048013002c17b80050452006c00b81ab00ce0ee4051801f00da0ffc0208077019602a409e87650ed61d64430902301c204ac004854f0111002605180cb017e0b3404e81ab05d6027c8ed81cf0052182400480db09860cbc94940898cc21c5203bc00504520ee40d5801f00da0ffc051807705ee09da03bc00504520ee40d5801f00da028c20d83ff05ee032c054813d0ed62184330406d85ee0b6c8e884c51006201402590330eb240847159023010200d496a87390a1e0fa2033c0050036002c17b800100ce01a6294828501d213141ff803280cf0114005404b900a1d6481188032066408442582f705b6038c8c184390361011620a804d23a2131405488050eb201b200bc00b008a012c1ff801700ce011402583ff000a028c17b80cb015204f42a7820304b5019e00280a300020d4c2cd84bd20b60f94372860f0d420ec41d9806107460d7c04740178016006c022804b07fe00140518067002e088411d852d00d1)))) (q (q (ReplayFast.packedGroup 6 0x2c418080f8836302f409b82d5027d01e603c86b2835f00e40b481ad80fa06ae101813e835306a40a28203018506a610082050161069e7618124826b053c2d18415201e101c206813481e703cc3f341a58072034a0d0c4df1ce5014602880571ee9064632b85b68027004c00d418f8e3a08420c5c0f50776030a0c4c0390e19061603a80f8806f1c340a5803682f702a42fc810082f3161c059417182ca03bc08488f501ad01be1b0806f0ee905be077802c82cf02c487880b482c7041c47a8124800300046b94161800222520adc0011c05056600084e682af00048dc41518002456a0a7c0011a91052e00090b2829300048ae4147800234b20a2c00115f105060008a6c827f00045f841398002348a09bc00119f504d60008cec8267000467c412d80023012094c00118c9049e0008c5c824b00046274123800231da08ec00118f1046e0008ad0822f00046364115800232b2089c00117bd043e0008d12821300045b44107800232d2081c001156104060008abc81fb000454940fb80022a0207cc001154903de0008adc81eb000464b40f180023222074c0011979039e000893081cb000458640e3800230aa06fc001182903760008c3a81b7000461e40d780022c7a069c00116e5033e0008a54819700045ab40c580022d2a061c001166103060008b60817f00045b840bd8002341a05dc00118d102d60008ca2816700045e540b180022eba057c00117dd02b60008ac88157000461740a980022b7a053c00119c902860008cc0813f000457040998002349a04ac00117e5024e0008b74811f0004668408b8002338a044c0011845021e0008bbc810b000459f40838546211a040c6691b8501f60008cbe80f30c3476f8ddc8037057c1759053035a46fa003c0010056001c1eb8b30800f00045d78aa5003600046518c15000e32fc1f58cbc803700045d78cb5154a305465180010b6602dc16a90f1192e1d943b487590e4a3b741918cad00363222029c02b004501060008cc1197e3bcc65e402b80020104003805300ce30ec68e8adf005621ec63b402b8002001c036802b02d22fc2015c001000e30ec6838001000e16cc05b82d521e233ec3b2876901461d643928edd0646344c0158ce480db0004003820516e5019e00080530082019c0368c3715023014102843d040623d4586828504561d942c2811110963b3489985f92306072490e8161185617d4213809d00c205ac10e802880db0004029806d0616019c6968079035601f41428287152643f43b38c6d0eca04f409d826d015203fc2fc81f3025631940bf832c80fb000403c81b51a5a0b7400c8a9304163b6c568831110721ed42c38059157901e60008d2d00f20a1c1028b1e80f300041028a5500330b7435a921b1c66006441c87b30f6a16042c387591c2a039c11284790106026439c82030e2101b60008069036a019c696807500da080c8ae406d80020b7435a921b0f660524101806d17cd01d600081c480cf000403a806680ef063c09d407580a601040b48053008201a40da83090cba080c0008d73053e29b45f3890521fa2f7c03687670eca04f409d826d015203fc2fc827d04fe04ac5e582c703060cb2036c00105ba0e2490d81090f661ed4089903306ce04f2034c0010831014e000800700a634746938adf040601b45f8820504b22dca029c00100a601d40348c3c80eb00048dc90f700e201d490b84b480eb000468f887b18f1014e000805300cf081410180671619014e0298001237243dc1028259000239545ba40718002374c5704053800246e4701820317e6014c536406d800230ec016854d18ed01a60008c371502381c6024053a1ee49d2020c205008101360008d7310e1010600080411a360004020804d00d10106000806900720a34020806d1a390106000803900822dcc56f888118ee080c12c8bf0808301a4020803900020a3482c884910aa1e643de8481090e080c90d8ab114aa2b845368ac900a60ffc2098abd0b0e0ea4939845907f20fdc054864a80a70004146905910aa1ef490d8ac9040629b452a8ab115a2213c3cb85ff05ae014c0938a93157a49a42c383a908061efc198406da0b221543de921b15b101a60008c39000230dc0008a8100022c344408203180a019e12c822a80970bdc16d921b071208e43d94041800200e4020804b1a3600e4020804b0002013656e8b7110f6080c63a825917dd012e00084431a3a0be44384041808201260008c388083000401c82f9186e24c461d863d23f20a7442d88610eb21dac54082e905f2100481740398002001a01bc0010b4e0612019c0011912308c1468ce2805b0004880402380022ebc0508aa4803f43fc31a40178d6a0d9200ac001189e32f41328aa480230004684400d8a8a09fa005c65b0d610026185839b1b96350c1cc8527091d001613f85a104fa049415b82c721620742000c011000a00340d5800900160054051801f0046104c06580a9002e075401680010812327c87e8c0e8003002c0048011000a000400680150356007c05180230826032c054801703aa00b4262872b100a03fc3ac8e1501c20a9c095402d996203e460c40178946005c0168409195100b6750876b018221840b34023800a00340d58015003e000404e80110012002c114835d098a20143ac884b002e075418e802322663b348c1919d056e) (q (ReplayFast.packedGroup 6 0x145c2b2806100720194040845102b1020601c808080cb00e402280610a2e159403280818e1a4042032c5650a2a0114030851b00f6038401c83b90102161c0a780dd045a0192040c0390e1a403a032c03907720a143f0808d02621d643b087b510aa43fc0bd921b00f901862b391e8808b159c1ff851b0a321454022806107c64adc0468d9d014e162406540618ace01842b280f5040a0312022c567014e00e405e403b808a00ec0448f38808b3d140528ff0806b3d4c80280851ff9007603d8e87007e3cb2008c0bd006600040ab80ad017a004405590f724ea056c6f880108027020409f400b8066036a000c00b0162000401c809d0026094c022801d00ca035401a813f0776051201ac1ff034a032c43890f10eca00d414881df02250076058809d053602cc3c7801d0362060c0e040b38072002c012802a816300e401280b1001502760058039013a0094058c1650055027601c800b013a028c012801b00550276005809d0406051204ec2050015019605781ff017d011605981ff0189002e01c8013008a0094003800b04b2030a005c039004a041c074807d0902045405a8309012e03d40be829b2562027407f86670332002c0ee404582ca011405a403585d21ad43ac884b0e32385439f91831fa200d406880ed0bee063a022c0f901620c0401c807d016e011406180b101f20c0403e80650279011614b80450279013e01c807d0bf221243cc804f01690166174884b118e1f9c07a80590185004e0b48005053e001c23280130351040e11e817682033d2c0429000818b03d4062813281ff0a6c0be92b10dee150429f85e8802b005406f404d809a02ba078c0a10c8e0492071c0ab01760a1c05a40c5818a03c407f812901c60a2c17982dd06221ed40af913281c7038c2ff853081ff03c407f810110e2038a080c0c5006603c207fc2f7020103c601c813681d7030c06b8109087a033a073c205018103261b5835680070e1c00140a7880e000a052c3830005026e1bd800281130ddc001408586e6000a034c3710005016e1b7800280770db4001402d8ab2000a00dc2a100350096002874a8043016c0e4401d803a008200fc3050049002e20981e0800b00140b480050072002c00f8231037a00ec002801f046200b404490fd050e045a01dc147000a007c04e800b03ae00b469f84c101f604b407380ab040a03940428ed3050a09b408888c103d215fc03480a50c11007e00581d7005a001469f85a90982196c00f842b107a0d2404d8147007603ec07181f7092500ee0a3803b025204040e18105003100ee249884910aa00ec064409b81be02d407a8403075243fc85383f6803f00b400581d7000a076c01c809b01be02d409280f5022a007c10584030752161c30180eb0662009c4278207046d026e01680051a7e16a400584c10cb6026c0e184931092032414380fb014e02aa064c0bb01fa029e20184708137051c016800b013602260a3802d040a0064044409b8b92038a044c0a701f901d606f8125099a0452016c039015201f400580dd05ae06bc01688c307121ed407f875908e6043a002c039035a002c0d48075007200140448001036a026c1158149003101d603a8088814f002c07d828704163b6c08d40058cb60c243ef811f053e14f435180050991026e10180898016130432d86bf011203e2047c16701f1022606f80b1016a02dc0b680f5011e04540dc92588103019c115400b854a002c01c85010112020403e40898016140401c81ab010310940d487b10381002e01c865b01c2002c27584251b5202040d58d7b0bea12ca040c03901f201f4058820102ce030c3b282eb0136212c8e786d68017130400580811a7e16ec311871703d2196c2b286ae8017000c32d800b0d5e0914916818d0339002e00586370f12018e3c781a88017130432d8063250e0224005815d082a0d54390922d01923682044c1fb00c6000c01c865b0d621ab429f922d0c460f442b9920f0112166480f8134811f10743bc917302320432034c6550d21018620680028053033c01c8709034a01a415381810a220bdc11080390196023c04e80a7230644442fa857f0b72109c0b580610e2e085c10e817100521d9490e842c814f0a9c136408f85ee07640a780c503762302045c10b020d02260af82bf05820f6c6c681d4810f0d2c001c00301e1021610287b30f6a40cc03bc2f700ee23ea019c295048d000e0018039014e080c0448087024e0814042803305320792044c203010e08140428089050e023a044c039014e040c17b8205010a00642c582eb011100ce01c808b014e00cc043810305ee21c4047c0ef011100ce04780390116029c16e82f500660734093828b03cd00ce17a8039014e0b7401981e7916a040a0e6c08f0072029c14b82eb042610b42f6810282270ea413d4067809a02bc0008141044243f4089829f0d8a073403341e58d46019a026c04d016106ee0dd81f683c7038419e418b831601f20ecc2dd05ce030a0ebc2e105b6037a0eac26322890746185822e839b198c29e83748397162405f410f9dba043a0e4c5371f15071635b86b50131070e07a80e3050e04a20dec0df022a43f403e4097812e009a0ddc49310a21f6c2c3840324820ea44298727204610c493941b1807206c405440278b0e009c2fc41b9909240cc0b341b782b6171480a41b3828e) (ReplayFast.packedGroup 6 0x3e4c02b8021010a3e6c01e8f98806300c410280f901160492018c0cf01ae042c0844017802a00ec3e180330072005c7a280311ea6053c0df85d90212032c7a58413010d00c600980430616000c019803920ea167c7aa81c70baa031c7a54017802a00ec00980430f860c2c0ca8003006600e400b8fd700ae02147ee90750b3e1bec18684f0802f0054021817f0076048406c80cd00260c2c0018033007200c402b8017004202147c38f89007b41d42cf86fb0d2e13c2018c0150076004c02187c3006600c402881f1200e1754063900080630c2c00a80390042021480480452009005e1138031028600e402b92d1007a1cbc39990c121761e9407687cb201a08140308107016a0a4c1d68016808b41d426886fb0d2e13d2021c033035100ee0018033002600d40d4403780ce030a019c015032a00cc0098271002a000c0c980350056018407c8125020e44cc3894035800a062402f4027804e03d2019c0150a8a4244851806b002600e401a8005008a00dc01981ac806b001c03280339b32040c168876502f2080c047401d807200043844015806a005401c829f08aa000438485690d1600cc03781a9060e05940c8867903ba031c00e4035802a00d4019c001001a00e40198259004a014a01ac015007200d4001829b033200ec003802b0cf249f407f805d0316010c189403b802a05940d440358072009418383ab023e0a6c01d812a802b01a40c4804d0366004c01c8015098201cc0da8063006a052c01f8077025e06140d880c50b92013a03bc039040606f2039c04d03510056034801500c701340314069809a004c0028063000d019601c81ac809b004c032806904e20134038c06100ce01b607580bf01860a2c06b404d83120c2c260805f0a060132034c0650312004c00a800300bd0056015801480cb004c01c800500c2019c032802b01f2049402cc107037a23d402c876480cf1f9c4249033040a058c07c4065802609c418580c30006157c0148d4303a10186009803900fa00ac138806c80bf0c2c0a6405d8072068401c8e571cf613442bb81d109b6004a022c4c12281004e006801305ba00e43848045035217140ad8203012a0504263857f0bae05e495b81b702be065c0a48fde808b004c022800d040a017404f809301de036c0b0801880bb004c102805d00721c24022800d00be01c4067885b01de212c07d9183050e3b1c2fa80f7054e01e202fc013040a01140068039038a017c06580ef01c60064055405f85ba494c42d8861047e1dac03b405d801a004c02280fd01760474929820501ae03bc87b812c808f081406b801f81de00aa009c12501f2004c083810b008a04ec009810701e202840228e80802702840068013022a003417480f9014202d409280470b5e03cc42d84c70186212c2bf86c924b217d471780de802702d420e80130972011c155885a802702d402a80f4801b00e403e809900ba0a6c02f803900fa00ac06e809900ba0b6c05480bd001a04e41c5828d003e004a006c00d007220c4012405f807201f404c805d00be06940ff8165027d017e01c807d0132017401c80a9017a06ac426903080bb0b6c01c80bd040a16bc0d580d302de36b202dc0b524a6028200ac015020d011e75d81a6807706640cf804724f90096012870921e6008e0d480230356080c0338033045500363518189023e1a8c01d829b0006003201dc6a3007600b407f80e9040602ba01dd0f3256206da006c03b001a15aa01dc00320dd007601d801c80ab0ba4463885110521f6c42487992056161c35a83a924a6100c2d7802720c20c6c0c3842924821eb42ee83f7012201a4230805d01721f3c0644035809a000c185906f006a1be2026c0030ced01160a8815701f100fe09f804d045500d629f87c88007011400185190ace00fc8ba8080803b04047fc40038a3214542b38565007e45d400181890069000e28a851b0ace105495b803f22ea007428c85170aca000c02d80551fda3cd47d480570109016e01c870d1fa901562b2803900aa146c28c868300b6034c0df8fad1f56173c38286ed1f4d016e2b28055003a146c28b85890bfe17f40608dc901c901560e581388007146c2b38415077200fc8ba801d0a32145c27e8002807f00743784021806201ca001c0030042016c21a8f1321023c92010c0211e6a016c7a040218136000c7f6401d80f6159c28b85150a360154032920f00c215940ca801d09c613f40018f171e423c347a7803f086a0ccc3e085c7004205d402f8f4d04a601fc89d8f5280cb15940c4808900f6146c28b84fd1e3201947ac408980f6159c001401d80f6159c001807b003a01548fd851b0a2a145c27e8f031e0a0194783408580624844137407b8a3214542b281891ffa159428c851b003a01540c491fb1e723eb4018826f0eee0a041f88f7280ab00e402a85650e1901562b385150a32146c00e805500f600d47f88f391f5a00c4137876f018e171c6988f7280f706547e3809b1e3901562b380030a36145428b84fd00aa3c4c7a08f3f00cb00fc04440558ace016a00ec51b008a146400e807b032a145428b856709fa015403280851e8e022613784350eee1f1c0308332810b000c02ac0811fe63cb47e4826f0ede1ddc2e3828100aa3fd43eb83f11edd02060408f2d01363f92040c00300b63cea032c0031e91018615080450a32))) (q (ReplayFast.packedGroup 4 0x66a005c147000a052c0da800b10e203ea005c01920ae012a004c0070296075c0098189007201f407c812501d202d406f801700ea1ad417e85ff20b2082c9198849109e11e4070879b0f2e1c8c0d1839124d2041c0a984c103a6073c15a86fd0dfe18ec33486650c8a1a4c0f48155104e00b2003c003001d00060028001001a001c0048221001600240da8001001a00e400a801100aa0314051801a802b003405a8017003500260008039001200ac07c81070142037c1828040801300e412c8024800f000c00440058006001414f801d0002111c0038009a56206a2003c00d0006001c01580f900b6216c42591830bea1aca003c0030105001600280090006001c04181a88013018400480f9003e019c0674009802a018401c80090056016200bc08d0146009a004c015002601840018083002e0814014810911ea00243b2834f01cd005e0018083006d00560238124800b00140094003800600e40008023000605f400a4003802a00e40198003032a064c01d804302fe00c401080170f863c647c68fa11f62048406680d91ef600bc968872f218200f40a58221049a03b4030806d0856162431784d11f8100f62b4809a8043010c01d80330312018403380c3005200aa00bc033007600c40098043061600540ca800300721f0c00b8f0f1f1e) (q (ReplayFast.packedGroup 2 0x1f409280c3016a037c03a8097083a48cc0f180f4800706a40098009006a000c277400980e206a2003c001000a00e400380090016080c01f400b800a06d40008007029600240a3800b007204e407b80190091002e0008013000a001c004802b0982062418586fd0c7600d400180390016048c06e84f702e6) (ReplayFast.packedGroup 1 0x140008007000603a410280be800700e400981a90006052c00480350016051c10280d3019e0064072400b8072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37651 : (runProg 6 (evenMask 217) (s37651,get4 s37651 0) p37651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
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
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [60] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h44 h46 h47 h56 h64 h72 h76 h80 h84 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u84 (R u76 (R u72 Z184 72) 76) 84)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37651 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R Z7775 u64 64),(R u1 Z3 1)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4662,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2032,(R Z5590 u103 103),Z2032,Z2032⟩,⟨Z2962,Z6362,Z2962,Z2962⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4211 u79 79) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1411,(R (R Z5242 u79 79) u112 112),Z1411,Z1411⟩,⟨(R u44 Z2245 44),(R Z5708 u96 96),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u44 Z3055 44),(R Z6566 u64 64),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z524,Z4388,Z524,Z524⟩,⟨(R u29 Z1567 29),(R Z5432 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2524 49),(R Z5821 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3263,(R (R Z6730 u64 64) u68 68),Z3263,Z3263⟩⟩,⟨⟨(R u84 Z969 84),(R Z4525 u96 96),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1830,Z5512,Z1830,Z1830⟩,⟨(R u56 Z2736 56),Z6070,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3503,(R Z7264 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3803,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1307,Z4691,Z1307,Z1307⟩,⟨(R u109 Z2116 109),Z5611,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2986,Z6408,Z2986,Z2986⟩⟩,⟨⟨(R u72 Z286 72),(R Z4242 u79 79),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R Z5261 u79 79) u96 96),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2316 109),(R (R Z5726 u96 96) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3089,(R Z6598 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R Z564 u79 79),(R Z4426 u96 96),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5451,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z5862,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3328,(R Z6813 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R Z4547 u96 96),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5530,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R Z2783 u120 120),Z6126,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3581,(R Z7521 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1349,Z4732,Z1349,Z1349⟩,⟨Z2171,Z5651,Z2171,Z2171⟩,⟨Z3009,Z6444,Z3009,Z3009⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4334,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1490 93),(R Z5283 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),(R (R Z5746 u96 96) u112 112),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6660,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z830,Z4467,Z830,Z830⟩,⟨Z1759,Z5470,Z1759,Z1759⟩,⟨(R u113 Z2603 113),(R Z5988 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3384,(R Z6853 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u24 Z1111 24),Z4583,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1940,Z5549,Z1940,Z1940⟩,⟨(R Z2835 u120 120),Z6190,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3632,(R Z7560 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1380,(R (R Z5224 u79 79) u96 96),Z1380,Z1380⟩,⟨Z2203,Z5670,Z2203,Z2203⟩,⟨Z3034,(R Z6531 u64 64),Z3034,Z3034⟩⟩,⟨⟨Z459,Z4359,Z459,Z459⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5306 u79 79) u112 112),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2507 113),Z5778,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3209,(R Z6686 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u84 Z921 84),Z4502,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1812 u103 103),(R Z5489 u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u84 Z2664 84),(R Z6018 u68 68),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3458,(R Z6970 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u24 Z1154 24),Z4615,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1972,Z5569,Z1972,Z1972⟩,⟨(R u49 Z2895 49),Z6252,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3680,Z7730,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3762,(R Z7795 u64 64),(R u1 Z8 1)⟩,⟨Z1254,Z4667,Z1254,Z1254⟩,⟨(R u56 Z2038 56),Z5597,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2970,Z6370,Z2970,Z2970⟩⟩,⟨⟨(R u65 Z233 65),(R Z4219 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1417,(R (R Z5247 u79 79) u96 96),Z1417,Z1417⟩,⟨(R u44 Z2253 44),(R (R Z5712 u96 96) u112 112),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u44 Z3062 44),Z6572,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z530,(R Z4404 u112 112),Z530,Z530⟩,⟨(R u93 Z1592 93),Z5436,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),(R (R Z5831 u103 103) u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z6747 u64 64) u68 68),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z979,(R Z4530 u96 96),Z979,Z979⟩,⟨Z1834,(R Z5516 u112 112),Z1834,Z1834⟩,⟨(R u56 Z2749 56),Z6086,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3521,(R Z7291 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1322,(R Z4702 u112 112),Z1322,Z1322⟩,⟨Z2133,Z5616,Z2133,Z2133⟩,⟨Z2990,Z6416,Z2990,Z2990⟩⟩,⟨⟨Z300,(R Z4247 u79 79),Z300,Z300⟩,⟨(R u29 Z1468 29),(R (R Z5266 u79 79) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),(R (R Z5731 u96 96) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3099 u108 108),Z6608,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4436,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1732,(R Z5455 u96 96),Z1732,Z1732⟩,⟨Z2575,(R Z5875 u68 68),Z2575,Z2575⟩,⟨Z3339,(R (R Z6838 u64 64) u68 68),Z3339,Z3339⟩⟩,⟨⟨Z1065,(R Z4552 u96 96),Z1065,Z1065⟩,⟨(R u45 Z1873 45),(R (R Z5534 u96 96) u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2787,Z6146,Z2787,Z2787⟩,⟨Z3589,Z7528,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1355,(R (R Z5211 u79 79) u96 96),Z1355,Z1355⟩,⟨Z2182,(R (R Z5655 u96 96) u103 103),Z2182,Z2182⟩,⟨Z3020,Z6494,Z3020,Z3020⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4341,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1494 93),(R (R (R Z5287 u79 79) u103 103) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2492 49),(R Z5753 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6667,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4472 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,Z5474,Z1765,Z1765⟩,⟨(R u113 Z2613 113),(R Z5994 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3413,(R Z6860 u68 68),Z3413,Z3413⟩⟩,⟨⟨Z1139,Z4588,Z1139,Z1139⟩,⟨(R Z1949 u46 46),Z5553,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2839 u103 103),Z6202,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3641,Z7589,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4193 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1394,(R Z5228 u79 79),Z1394,Z1394⟩,⟨Z2229,(R (R Z5682 u103 103) u112 112),Z2229,Z2229⟩,⟨Z3042,Z6538,Z3042,Z3042⟩⟩,⟨⟨(R u14 Z477 14),Z4369,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5418,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2511 113),Z5787,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6692,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u84 Z925 84),Z4507,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1817 u103 103),(R Z5494 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u84 Z2674 84),(R (R Z6026 u64 64) u68 68),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3464,(R Z7035 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z1165,(R Z4627 u103 103),Z1165,Z1165⟩,⟨Z1976,Z5574,Z1976,Z1976⟩,⟨(R u113 Z2927 113),Z6260,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3706,Z7736,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3767,(R Z7816 u64 64),(R u1 Z14 1)⟩,⟨Z1278,(R Z4674 u112 112),Z1278,Z1278⟩,⟨(R u56 Z2047 56),(R Z5601 u96 96),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2975,Z6382,Z2975,Z2975⟩⟩,⟨⟨(R u14 Z256 14),(R Z4227 u79 79),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z5251 u79 79),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R (R Z5717 u96 96) u103 103),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u44 Z3072 44),Z6584,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z535 u12 12),Z4413,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5441,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R Z5844 u112 112),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3318,(R Z6796 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4534 u96 96) u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u44 Z1838 44),(R Z5521 u96 96),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2769,Z6094,Z2769,Z2769⟩,⟨Z3560,(R Z7361 u64 64),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3845,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1328,(R Z4708 u112 112),Z1328,Z1328⟩,⟨Z2145,(R Z5629 u103 103),Z2145,Z2145⟩,⟨Z2994,Z6428,Z2994,Z2994⟩⟩,⟨⟨Z317,Z4313,Z317,Z317⟩,⟨(R u29 Z1477 29),(R (R Z5272 u79 79) u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),(R Z5736 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3103 u108 108),Z6620,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4449 u112 112),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1736,(R (R Z5459 u96 96) u112 112),Z1736,Z1736⟩,⟨(R u49 Z2579 49),(R Z5954 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3353,(R Z6843 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u93 Z1082 93),Z4563,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),(R Z5539 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2796 56),Z6156,(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3613,(R Z7538 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3877,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1359,(R Z5215 u79 79),Z1359,Z1359⟩,⟨(R Z2186 u108 108),(R Z5660 u96 96),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3025,Z6502,Z3025,Z3025⟩⟩,⟨⟨(R u1 Z414 1),Z4346,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1498 93),(R (R Z5293 u79 79) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2497 49),(R (R Z5763 u103 103) u112 112),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3197,(R Z6672 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4487,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1786,Z5480,Z1786,Z1786⟩,⟨(R u113 Z2617 113),(R Z6000 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3424,(R Z6876 u68 68),Z3424,Z3424⟩⟩,⟨⟨(R Z1143 u88 88),Z4600,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1957,Z5558,Z1957,Z1957⟩,⟨(R u56 Z2846 56),Z6218,(R u56 Z2846 56),(R u56 Z2846 56)⟩,⟨Z3647,Z7625,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4199 u79 79),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1401,(R Z5233 u79 79),Z1401,Z1401⟩,⟨(R Z2236 u108 108),Z5695,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3046,Z6552,Z3046,Z3046⟩⟩,⟨⟨(R u76 Z489 76),(R Z4378 u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1553,Z5422,Z1553,Z1553⟩,⟨(R u113 Z2515 113),(R Z5794 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3244,(R Z6700 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z934,(R Z4516 u96 96),Z934,Z934⟩,⟨Z1821,(R Z5500 u112 112),Z1821,Z1821⟩,⟨Z2705,Z6034,Z2705,Z2705⟩,⟨Z3489,Z7132,Z3489,Z3489⟩⟩,⟨⟨Z1193,(R Z4641 u103 103),Z1193,Z1193⟩,⟨Z1989,(R Z5579 u112 112),Z1989,Z1989⟩,⟨(R u113 Z2939 113),Z6274,(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3726,(R Z7740 u64 64),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,Z7846,(R u65 Z22 65)⟩,⟨(R u93 Z1292 93),Z4684,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),(R Z5606 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2982,(R Z6398 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R Z270 u8 8),(R Z4232 u79 79),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1443,(R Z5257 u79 79),Z1443,Z1443⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47),(R Z5722 u96 96),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47)⟩,⟨Z3082,Z6592,Z3082,Z3082⟩⟩,⟨⟨(R u76 Z542 76),Z4420,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5445,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z5852,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3323,(R (R Z6805 u64 64) u68 68),Z3323,Z3323⟩⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R Z4542 u96 96),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1856,Z5525,Z1856,Z1856⟩,⟨Z2779,Z6102,Z2779,Z2779⟩,⟨Z3570,(R Z7391 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1342,Z4727,Z1342,Z1342⟩,⟨(R u44 Z2152 44),(R Z5644 u112 112),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2998,Z6436,Z2998,Z2998⟩⟩,⟨⟨(R Z321 u8 8),(R Z4325 u96 96),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1486 93),(R (R Z5277 u79 79) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),(R Z5741 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6628 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z4458,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨Z1752,Z5464,Z1752,Z1752⟩,⟨(R u49 Z2589 49),(R Z5974 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3372,(R (R Z6847 u64 64) u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u24 Z1098 24),(R Z4572 u112 112),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1924,(R Z5543 u103 103),Z1924,Z1924⟩,⟨Z2807,(R Z6168 u64 64),Z2807,Z2807⟩,⟨Z3617,Z7543,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3881,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1368,(R Z5220 u79 79),Z1368,Z1368⟩,⟨(R u44 Z2191 44),(R Z5664 u103 103),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3030,Z6520,Z3030,Z3030⟩⟩,⟨⟨(R u65 Z434 65),(R Z4351 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1502 29),(R (R Z5298 u79 79) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2502 49),Z5768,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3205,Z6680,Z3205,Z3205⟩⟩,⟨⟨(R Z906 u20 20),(R Z4494 u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1791,(R Z5485 u103 103),Z1791,Z1791⟩,⟨(R u56 Z2645 56),(R Z6010 u68 68),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3452,(R (R Z6882 u64 64) u68 68),Z3452,Z3452⟩⟩,⟨⟨(R Z1147 u88 88),(R Z4604 u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1966,(R Z5563 u103 103),Z1966,Z1966⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z6232 u64 64),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,⟨Z3672,(R Z7711 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4206 u79 79),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1407,(R Z5237 u79 79),Z1407,Z1407⟩,⟨(R Z2240 u108 108),(R Z5701 u112 112),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3050,Z6560,Z3050,Z3050⟩⟩,⟨⟨(R u76 Z501 76),Z4382,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1557 29),(R Z5426 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2519 113),(R Z5808 u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3258,(R Z6708 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4521 u96 96) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u44 Z1826 44),Z5507,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2719 113),Z6052,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3496,Z7207,Z3496,Z3496⟩⟩,⟨⟨(R Z1198 u88 88),Z4652,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1999 u47 47),Z5586,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2949,(R Z6290 u64 64),Z2949,Z2949⟩,⟨Z3735,(R Z7747 u64 64),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,Z7789,(R u1 Z4 1)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4663,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u56 Z2033 56),Z5591,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2965,Z6366,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4212 u79 79) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1412,(R Z5244 u79 79),Z1412,Z1412⟩,⟨(R u44 Z2247 44),(R (R Z5709 u96 96) u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3056,(R Z6567 u64 64),Z3056,Z3056⟩⟩,⟨⟨Z525,(R Z4392 u103 103),Z525,Z525⟩,⟨(R u29 Z1568 29),Z5433,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2525 49),(R (R Z5823 u103 103) u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3291,(R Z6734 u68 68),Z3291,Z3291⟩⟩,⟨⟨(R u84 Z970 84),(R Z4526 u96 96),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1831,(R Z5513 u103 103),Z1831,Z1831⟩,⟨Z2742,Z6078,Z2742,Z2742⟩,⟨Z3505,(R Z7271 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1315,(R Z4698 u112 112),Z1315,Z1315⟩,⟨(R u109 Z2121 109),(R Z5612 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2987,Z6410,Z2987,Z2987⟩⟩,⟨⟨(R u72 Z289 72),(R Z4243 u79 79),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u84 Z1454 84),(R (R Z5262 u79 79) u96 96),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2317 109),(R (R (R Z5727 u96 96) u103 103) u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3091,(R Z6599 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4427 u96 96),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5452,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),(R Z5866 u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3333,(R (R Z6817 u64 64) u68 68),Z3333,Z3333⟩⟩,⟨⟨Z1042,(R Z4548 u96 96),Z1042,Z1042⟩,⟨(R (R Z1869 u68 68) u108 108),Z5531,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2784 u120 120),Z6130,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3582,Z7522,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1352,(R Z5208 u79 79),Z1352,Z1352⟩,⟨Z2179,Z5652,Z2179,Z2179⟩,⟨Z3012,(R Z6446 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4336,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1491 93),(R Z5284 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R Z5750 u96 96),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6662,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4468,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,Z5471,Z1761,Z1761⟩,⟨(R u113 Z2604 113),(R Z5990 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3385,(R Z6854 u68 68),Z3385,Z3385⟩⟩,⟨⟨Z1114,Z4584,Z1114,Z1114⟩,⟨Z1943,Z5550,Z1943,Z1943⟩,⟨(R (R Z2836 u103 103) u120 120),Z6194,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,⟨Z3633,(R Z7566 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1382,(R Z5225 u79 79),Z1382,Z1382⟩,⟨Z2204,Z5671,Z2204,Z2204⟩,⟨Z3035,(R Z6532 u64 64),Z3035,Z3035⟩⟩,⟨⟨(R u14 Z465 14),Z4362,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1507 29),(R Z5310 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),(R Z5780 u112 112),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3211,(R Z6687 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u84 Z922 84),Z4503,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1813 u103 103),Z5491,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2668,(R Z6020 u68 68),Z2668,Z2668⟩,⟨Z3460,(R Z6991 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u24 Z1155 24),Z4619,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1973,Z5570,Z1973,Z1973⟩,⟨(R u49 Z2901 49),Z6254,(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨Z3684,(R Z7731 u64 64),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,Z7804,(R u1 Z9 1)⟩,⟨(R u29 Z1255 29),Z4668,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2041,(R Z5598 u96 96),Z2041,Z2041⟩,⟨Z2971,Z6371,Z2971,Z2971⟩⟩,⟨⟨Z244,(R (R Z4223 u79 79) u103 103),Z244,Z244⟩,⟨Z1420,(R Z5248 u79 79),Z1420,Z1420⟩,⟨(R u44 Z2254 44),(R Z5714 u96 96),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u44 Z3066 44),Z6578,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z531,Z4410,Z531,Z531⟩,⟨(R u93 Z1594 93),Z5437,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),(R Z5835 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R Z6763 u64 64) u68 68),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z980,(R Z4531 u96 96),Z980,Z980⟩,⟨(R u44 Z1835 44),Z5518,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2750 56),Z6088,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3536,Z7312,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨Z1323,(R Z4703 u112 112),Z1323,Z1323⟩,⟨Z2136,(R Z5620 u112 112),Z2136,Z2136⟩,⟨Z2991,Z6418,Z2991,Z2991⟩⟩,⟨⟨Z314,(R Z4248 u79 79),Z314,Z314⟩,⟨(R u29 Z1469 29),(R (R Z5267 u79 79) u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2321 109),(R Z5732 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3100,Z6610,Z3100,Z3100⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4439 u103 103),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1733,(R (R Z5456 u96 96) u103 103),Z1733,Z1733⟩,⟨(R u49 Z2576 49),Z5899,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3341,(R Z6839 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u93 Z1070 93),Z4553,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1879 45),(R Z5535 u96 96),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2789 56),Z6148,(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3591,Z7529,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1356,(R Z5212 u79 79),Z1356,Z1356⟩,⟨(R Z2183 u108 108),(R Z5656 u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3021,Z6496,Z3021,Z3021⟩⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u88 88),Z4342,(R (R u72 (R Z402 u68 68) 72) u88 88),(R (R u72 (R Z402 u68 68) 72) u88 88)⟩,⟨(R u93 Z1495 93),(R (R Z5289 u79 79) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2493 49),Z5758,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6668,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4474,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,(R Z5476 u112 112),Z1770,Z1770⟩,⟨(R u113 Z2614 113),(R Z5995 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3417,(R (R Z6862 u64 64) u68 68),Z3417,Z3417⟩⟩,⟨⟨Z1140,(R Z4592 u103 103),Z1140,Z1140⟩,⟨(R Z1950 u46 46),(R Z5554 u112 112),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2841 56),Z6210,(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z3642,(R Z7596 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4194 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1395,(R Z5229 u79 79),Z1395,Z1395⟩,⟨Z2232,(R Z5684 u103 103),Z2232,Z2232⟩,⟨Z3043,Z6546,Z3043,Z3043⟩⟩,⟨⟨(R u14 Z478 14),Z4372,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1531 93),Z5419,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),Z5788,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3237 u47 47),Z6694,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z926,Z4508,Z926,Z926⟩,⟨Z1818,Z5496,Z1818,Z1818⟩,⟨(R Z2675 u120 120),(R (R Z6027 u64 64) u68 68),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3465,Z7087,Z3465,Z3465⟩⟩,⟨⟨Z1167,(R (R Z4631 u103 103) u112 112),Z1167,Z1167⟩,⟨Z1983,Z5575,Z1983,Z1983⟩,⟨(R u113 Z2928 113),Z6262,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3708,Z7737,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3773,Z7835,(R u1 Z16 1)⟩,⟨(R u93 Z1281 93),(R Z4675 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u72 Z2069 72),(R Z5602 u96 96),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2976,Z6386,Z2976,Z2976⟩⟩,⟨⟨(R u14 Z264 14),(R Z4228 u79 79),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z5253 u79 79) u112 112),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z5718 u96 96),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R Z3074 u64 64),Z6586,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4414,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1659,Z5442,Z1659,Z1659⟩,⟨Z2548,(R Z5845 u112 112),Z2548,Z2548⟩,⟨Z3319,(R Z6797 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4535 u96 96) u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1845,Z5522,Z1845,Z1845⟩,⟨Z2770,Z6096,Z2770,Z2770⟩,⟨Z3563,(R Z7369 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3847,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1329,Z4722,Z1329,Z1329⟩,⟨Z2146,(R Z5630 u103 103),Z2146,Z2146⟩,⟨Z2995,Z6430,Z2995,Z2995⟩⟩,⟨⟨Z318,Z4314,Z318,Z318⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5274 u79 79),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2325 109),(R Z5737 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3104 u108 108),Z6622,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R Z4450 u112 112),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1737,(R Z5461 u96 96),Z1737,Z1737⟩,⟨(R u49 Z2586 49),(R Z5958 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3355,(R Z6844 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u93 Z1083 93),Z4564,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),(R Z5540 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2797 56),Z6158,(R u56 Z2797 56),(R u56 Z2797 56)⟩,⟨Z3614,Z7540,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3878,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1360,(R Z5216 u79 79),Z1360,Z1360⟩,⟨Z2187,(R Z5661 u96 96),Z2187,Z2187⟩,⟨Z3026,Z6512,Z3026,Z3026⟩⟩,⟨⟨(R u1 Z415 1),Z4347,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1499 93),(R Z5295 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2498 49),(R Z5765 u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3198,Z6674,Z3198,Z3198⟩⟩,⟨⟨Z883,Z4488,Z883,Z883⟩,⟨Z1787,(R Z5481 u103 103),Z1787,Z1787⟩,⟨Z2626,(R Z6006 u68 68),Z2626,Z2626⟩,⟨Z3427,(R (R Z6877 u64 64) u68 68),Z3427,Z3427⟩⟩,⟨⟨(R Z1144 u88 88),(R Z4601 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1961,(R Z5559 u103 103),Z1961,Z1961⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6222,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,⟨Z3649,Z7688,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4200 u79 79),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1402,(R Z5234 u79 79),Z1402,Z1402⟩,⟨(R Z2237 u108 108),Z5697,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3047,Z6554,Z3047,Z3047⟩⟩,⟨⟨Z495,(R Z4379 u96 96),Z495,Z495⟩,⟨(R u29 Z1554 29),(R Z5423 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2516 113),(R Z5795 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3245,Z6702,Z3245,Z3245⟩⟩,⟨⟨Z936,(R Z4518 u96 96),Z936,Z936⟩,⟨Z1822,(R Z5501 u112 112),Z1822,Z1822⟩,⟨(R u113 Z2708 113),Z6038,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3491,(R Z7136 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R Z1195 u88 88),(R Z4643 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1990,(R Z5580 u112 112),Z1990,Z1990⟩,⟨Z2942,Z6278,Z2942,Z2942⟩,⟨Z3729,Z7743,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3797,(R Z7848 u64 64),(R u65 Z23 65)⟩,⟨(R u93 Z1293 93),Z4686,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2107,(R Z5607 u96 96),Z2107,Z2107⟩,⟨Z2983,(R Z6399 u64 64),Z2983,Z2983⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4234 u79 79) u112 112),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R Z5258 u79 79) u96 96),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 Z2313 109),(R Z5723 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3083,Z6594,Z3083,Z3083⟩⟩,⟨⟨(R u76 Z546 76),Z4421,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5446 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),(R Z5854 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3325,(R Z6807 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R Z4543 u96 96),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨(R Z1865 u108 108),Z5526,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2780,Z6106,Z2780,Z2780⟩,⟨Z3572,(R Z7396 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3855,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1343,Z4728,Z1343,Z1343⟩,⟨Z2156,(R Z5645 u112 112),Z2156,Z2156⟩,⟨Z2999,Z6438,Z2999,Z2999⟩⟩,⟨⟨(R Z323 u8 8),(R Z4326 u96 96),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1487 93),(R Z5278 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),(R Z5742 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6654,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z4461,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1753,(R Z5465 u103 103),Z1753,Z1753⟩,⟨(R u49 Z2590 49),(R Z5978 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3373,(R Z6848 u68 68),Z3373,Z3373⟩⟩,⟨⟨Z1105,Z4578,Z1105,Z1105⟩,⟨Z1934,Z5545,Z1934,Z1934⟩,⟨Z2828,Z6178,Z2828,Z2828⟩,⟨Z3618,Z7544,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1369,(R Z5221 u79 79),Z1369,Z1369⟩,⟨(R u44 Z2197 44),Z5666,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3031,Z6522,Z3031,Z3031⟩⟩,⟨⟨(R u65 Z447 65),(R Z4352 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5301 u79 79),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2504 49),Z5772,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3206,Z6682,Z3206,Z3206⟩⟩,⟨⟨(R Z907 u20 20),(R Z4495 u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1799,(R Z5486 u103 103),Z1799,Z1799⟩,⟨(R Z2652 u20 20),(R Z6012 u68 68),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3454,(R Z6931 u64 64),Z3454,Z3454⟩⟩,⟨⟨Z1148,Z4611,Z1148,Z1148⟩,⟨Z1967,(R Z5564 u103 103),Z1967,Z1967⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6238,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,⟨Z3675,Z7725,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z4207 u79 79),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1408,(R Z5238 u79 79),Z1408,Z1408⟩,⟨Z2241,Z5705,Z2241,Z2241⟩,⟨Z3051,Z6562,Z3051,Z3051⟩⟩,⟨⟨Z505,Z4383,Z505,Z505⟩,⟨(R u29 Z1564 29),Z5428,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2521 113),(R Z5809 u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3259,(R Z6710 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4522 u96 96) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u44 Z1827 44),Z5508,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2720 113),Z6058,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3498,(R Z7214 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R Z1199 u88 88),(R Z4654 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2001 u47 47),(R Z5587 u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2952,(R Z6292 u64 64),Z2952,Z2952⟩,⟨Z3738,Z7761,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R Z7790 u64 64),(R u1 Z5 1)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4664,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2035,(R Z5593 u112 112),Z2035,Z2035⟩,⟨Z2967,Z6367,Z2967,Z2967⟩⟩,⟨⟨(R u1 Z206 1),(R Z4215 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1413,(R Z5245 u79 79),Z1413,Z1413⟩,⟨(R u44 Z2248 44),(R Z5710 u96 96),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3060 44),(R Z6568 u64 64),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z528,(R Z4401 u112 112),Z528,Z528⟩,⟨(R u29 Z1569 29),Z5434,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2526 49),(R (R Z5829 u103 103) u112 112),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z6743 u68 68),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R u84 Z971 84),(R Z4527 u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u44 Z1832 44),Z5514,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2746 56),Z6080,(R u56 Z2746 56),(R u56 Z2746 56)⟩,⟨Z3506,Z7285,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1317,(R Z4699 u112 112),Z1317,Z1317⟩,⟨(R u109 Z2122 109),Z5614,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2988,Z6412,Z2988,Z2988⟩⟩,⟨⟨Z292,(R Z4244 u79 79),Z292,Z292⟩,⟨(R u76 Z1455 76),(R (R (R Z5263 u79 79) u96 96) u112 112),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2318 109),(R (R Z5729 u96 96) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3093,(R Z6600 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z594 76),Z4430,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1712,Z5453,Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R Z5867 u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3335,(R Z6830 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4550 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5532 u96 96),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2785,Z6134,Z2785,Z2785⟩,⟨Z3585,Z7523,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1353,(R Z5209 u79 79),Z1353,Z1353⟩,⟨Z2180,(R Z5653 u96 96),Z2180,Z2180⟩,⟨Z3015,(R Z6447 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R u72 Z383 72),(R Z4338 u103 103),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1492 93),(R (R Z5285 u79 79) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R Z5751 u96 96),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3158,Z6664,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4470 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1762,Z5472,Z1762,Z1762⟩,⟨(R u113 Z2605 113),(R Z5991 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3405,(R (R Z6855 u64 64) u68 68),Z3405,Z3405⟩⟩,⟨⟨Z1128,Z4586,Z1128,Z1128⟩,⟨(R Z1945 u46 46),(R Z5551 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6196,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,⟨Z3635,(R Z7587 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3923,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1383,(R Z5226 u79 79),Z1383,Z1383⟩,⟨Z2209,(R Z5675 u112 112),Z2209,Z2209⟩,⟨Z3037,Z6534,Z3037,Z3037⟩⟩,⟨⟨(R u14 Z466 14),Z4364,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5311 u79 79),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2509 113),(R Z5781 u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6688 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u84 Z923 84),Z4504,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1814 u103 103),Z5492,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u84 Z2669 84),(R Z6022 u68 68),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3462,(R Z7008 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u24 Z1158 24),(R Z4623 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1974,Z5571,Z1974,Z1974⟩,⟨(R u49 Z2907 49),Z6256,(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3703,Z7733,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3764,Z7810,(R u1 Z11 1)⟩,⟨(R u29 Z1266 29),Z4671,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u56 Z2042 56),(R Z5599 u96 96),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2972,Z6372,Z2972,Z2972⟩⟩,⟨⟨Z247,(R (R Z4224 u79 79) u103 103),Z247,Z247⟩,⟨Z1426,(R Z5249 u79 79),Z1426,Z1426⟩,⟨(R u44 Z2259 44),(R Z5715 u96 96),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3067,Z6580,Z3067,Z3067⟩⟩,⟨⟨(R Z533 u12 12),Z4411,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u24 Z1611 24),(R Z5438 u112 112),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2530 49),(R Z5838 u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z6774 u68 68),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z981,(R Z4532 u96 96),Z981,Z981⟩,⟨(R u44 Z1836 44),Z5519,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2754,Z6090,Z2754,Z2754⟩,⟨Z3546,(R Z7319 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3842,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1325,(R Z4704 u112 112),Z1325,Z1325⟩,⟨(R u44 Z2138 44),Z5622,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2992,Z6420,Z2992,Z2992⟩⟩,⟨⟨Z315,(R Z4251 u79 79),Z315,Z315⟩,⟨(R u29 Z1472 29),(R Z5268 u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2322 109),(R (R Z5733 u96 96) u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3101 u108 108),Z6614,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4442,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1734,(R Z5457 u96 96),Z1734,Z1734⟩,⟨(R u49 Z2577 49),Z5935,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3351,(R Z6840 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u93 Z1076 93),Z4556,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1886 45),(R Z5536 u96 96),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u56 Z2792 56),Z6150,(R u56 Z2792 56),(R u56 Z2792 56)⟩,⟨Z3593,(R Z7530 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3875,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1357,(R Z5213 u79 79),Z1357,Z1357⟩,⟨(R Z2184 u108 108),(R Z5657 u96 96),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3022,Z6498,Z3022,Z3022⟩⟩,⟨⟨Z406,Z4343,Z406,Z406⟩,⟨(R u93 Z1496 93),(R (R Z5290 u79 79) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2494 49),(R Z5761 u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3195,(R Z6670 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4476,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1783,Z5478,Z1783,Z1783⟩,⟨(R u113 Z2615 113),(R Z5996 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3418,(R Z6874 u68 68),Z3418,Z3418⟩⟩,⟨⟨Z1141,Z4596,Z1141,Z1141⟩,⟨Z1951,Z5556,Z1951,Z1951⟩,⟨(R u56 Z2843 56),Z6212,(R u56 Z2843 56),(R u56 Z2843 56)⟩,⟨Z3644,(R Z7604 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4195 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1396,(R (R Z5230 u79 79) u112 112),Z1396,Z1396⟩,⟨Z2234,(R Z5688 u112 112),Z2234,Z2234⟩,⟨Z3044,Z6548,Z3044,Z3044⟩⟩,⟨⟨(R Z483 u12 12),Z4374,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1533 93),(R Z5420 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2513 113),(R (R Z5791 u103 103) u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3242,Z6696,Z3242,Z3242⟩⟩,⟨⟨Z927,Z4512,Z927,Z927⟩,⟨Z1819,Z5497,Z1819,Z1819⟩,⟨Z2681,(R (R Z6028 u64 64) u68 68),Z2681,Z2681⟩,⟨Z3467,(R Z7127 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z1174,(R (R Z4632 u103 103) u112 112),Z1174,Z1174⟩,⟨Z1984,Z5576,Z1984,Z1984⟩,⟨(R u113 Z2933 113),Z6270,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3715,Z7738,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,(R Z7839 u64 64),(R u1 Z18 1)⟩,⟨(R u93 Z1286 93),(R Z4676 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R Z5603 u96 96) u112 112),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z2978,Z6390,Z2978,Z2978⟩⟩,⟨⟨(R u14 Z265 14),(R Z4230 u79 79),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u84 Z1441 84),(R Z5255 u79 79),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z5719 u96 96),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3079,Z6588,Z3079,Z3079⟩⟩,⟨⟨(R Z537 u12 12),Z4415,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5443 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),(R Z5846 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3320,(R Z6798 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4536 u96 96) u112 112),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1847,Z5523,Z1847,Z1847⟩,⟨Z2777,(R Z6098 u64 64),Z2777,Z2777⟩,⟨Z3564,(R Z7376 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3849,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1330,Z4723,Z1330,Z1330⟩,⟨(R u44 Z2150 44),(R Z5633 u112 112),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2996,Z6432,Z2996,Z2996⟩⟩,⟨⟨Z319,Z4316,Z319,Z319⟩,⟨(R u93 Z1484 93),(R Z5275 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),(R (R Z5738 u96 96) u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6626 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R Z4451 u112 112),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1749,(R Z5462 u96 96),Z1749,Z1749⟩,⟨(R u49 Z2587 49),(R Z5962 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3357,(R Z6845 u68 68),Z3357,Z3357⟩⟩,⟨⟨Z1095,Z4566,Z1095,Z1095⟩,⟨(R u109 Z1917 109),(R Z5541 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2803,Z6162,Z2803,Z2803⟩,⟨Z3615,Z7541,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1362,(R (R Z5217 u79 79) u112 112),Z1362,Z1362⟩,⟨(R Z2188 u108 108),(R Z5662 u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3028,Z6514,Z3028,Z3028⟩⟩,⟨⟨(R u1 Z421 1),(R Z4349 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1500,(R Z5296 u79 79),Z1500,Z1500⟩,⟨(R u49 Z2499 49),(R Z5766 u103 103),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3201,Z6676,Z3201,Z3201⟩⟩,⟨⟨Z902,Z4491,Z902,Z902⟩,⟨Z1788,(R Z5482 u103 103),Z1788,Z1788⟩,⟨Z2628,(R Z6007 u68 68),Z2628,Z2628⟩,⟨Z3430,(R (R Z6880 u64 64) u68 68),Z3430,Z3430⟩⟩,⟨⟨(R Z1145 u88 88),(R Z4602 u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1962,(R Z5560 u103 103),Z1962,Z1962⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6226,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,⟨Z3651,(R Z7696 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4202 u79 79),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1404,(R Z5235 u79 79),Z1404,Z1404⟩,⟨(R Z2238 u108 108),(R Z5699 u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3048,Z6556,Z3048,Z3048⟩⟩,⟨⟨(R u76 Z499 76),(R Z4380 u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1555 29),Z5424,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),(R Z5797 u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3254,(R Z6706 u64 64),Z3254,Z3254⟩⟩,⟨⟨(R Z957 u20 20),(R Z4519 u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u44 Z1823 44),(R Z5502 u112 112),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2713 113),Z6046,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3493,(R Z7144 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R Z1196 u88 88),(R Z4647 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1996,Z5584,Z1996,Z1996⟩,⟨Z2946,Z6280,Z2946,Z2946⟩,⟨Z3732,Z7744,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1299 93),Z4687,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2110 109),Z5608,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2984,(R Z6400 u64 64),Z2984,Z2984⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4235 u79 79) u112 112),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u84 Z1448 84),(R (R Z5259 u79 79) u96 96),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2314 109),(R Z5724 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3085,Z6595,Z3085,Z3085⟩⟩,⟨⟨(R u76 Z547 76),Z4422,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5447,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),(R Z5855 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3326,(R Z6808 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),(R Z4544 u96 96),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5527 u112 112),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R Z2781 u120 120),Z6114,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3574,Z7493,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3856,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1347,Z4729,Z1347,Z1347⟩,⟨(R Z2161 u46 46),(R Z5646 u112 112),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3005,Z6440,Z3005,Z3005⟩⟩,⟨⟨(R u72 Z329 72),Z4330,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1488 93),(R (R Z5280 u79 79) u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),(R (R Z5744 u96 96) u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6656,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z4462,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1755,Z5466,Z1755,Z1755⟩,⟨(R u49 Z2591 49),(R Z5980 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3375,(R Z6850 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u24 Z1107 24),Z4579,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1936,(R Z5546 u112 112),Z1936,Z1936⟩,⟨Z2831,Z6182,Z2831,Z2831⟩,⟨Z3619,(R Z7545 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3883,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1370,(R Z5222 u79 79),Z1370,Z1370⟩,⟨(R u44 Z2198 44),(R Z5667 u112 112),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3032,Z6528,Z3032,Z3032⟩⟩,⟨⟨(R u65 Z452 65),Z4357,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1504 29),(R (R Z5304 u79 79) u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2505 49),Z5776,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3207,Z6683,Z3207,Z3207⟩⟩,⟨⟨Z908,(R Z4496 u112 112),Z908,Z908⟩,⟨Z1800,(R Z5487 u103 103),Z1800,Z1800⟩,⟨Z2662,(R Z6014 u68 68),Z2662,Z2662⟩,⟨Z3455,Z6951,Z3455,Z3455⟩⟩,⟨⟨(R u24 Z1149 24),Z4612,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1969,Z5566,Z1969,Z1969⟩,⟨(R (R u56 Z2861 56) u64 64),Z6242,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,⟨Z3677,(R Z7726 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R (R Z4209 u79 79) u96 96),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1409,(R (R Z5239 u79 79) u103 103),Z1409,Z1409⟩,⟨(R u44 Z2243 44),Z5706,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3052,Z6563,Z3052,Z3052⟩⟩,⟨⟨(R Z510 u78 78),Z4384,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1565 29),Z5429,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2522,(R Z5810 u112 112),Z2522,Z2522⟩,⟨Z3260,(R Z6711 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4523 u96 96) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1828,Z5509,Z1828,Z1828⟩,⟨Z2731,Z6062,Z2731,Z2731⟩,⟨Z3500,(R Z7247 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z1200,(R Z4655 u112 112),Z1200,Z1200⟩,⟨(R Z2002 u47 47),Z5588,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2958,Z6350,Z2958,Z2958⟩,⟨Z3739,(R Z7762 u64 64),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3761,(R Z7793 u64 64),(R u1 Z7 1)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z4666,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨(R u56 Z2036 56),Z5596,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2969,Z6368,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z221 65),(R Z4216 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1414,(R Z5246 u79 79),Z1414,Z1414⟩,⟨(R u44 Z2250 44),(R Z5711 u96 96),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3061,Z6570,Z3061,Z3061⟩⟩,⟨⟨Z529,(R Z4403 u112 112),Z529,Z529⟩,⟨(R u93 Z1590 93),(R Z5435 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),(R (R Z5830 u103 103) u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z6745 u68 68),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u84 Z972 84),(R Z4528 u96 96),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u44 Z1833 44),Z5515,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u56 Z2748 56),Z6082,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3517,(R Z7286 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1321,(R Z4700 u112 112),Z1321,Z1321⟩,⟨(R u109 Z2128 109),Z5615,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2989,Z6414,Z2989,Z2989⟩⟩,⟨⟨(R Z298 u78 78),(R Z4246 u79 79),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R (R Z5265 u79 79) u96 96),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 Z2319 109),(R (R Z5730 u96 96) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3096,Z6606,Z3096,Z3096⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4432,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1723,(R Z5454 u96 96),Z1723,Z1723⟩,⟨(R u113 Z2558 113),(R Z5868 u112 112),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3337,(R Z6835 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4551 u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1871,(R Z5533 u96 96),Z1871,Z1871⟩,⟨(R Z2786 u120 120),Z6138,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3586,Z7527,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1354,(R Z5210 u79 79),Z1354,Z1354⟩,⟨Z2181,(R Z5654 u96 96),Z2181,Z2181⟩,⟨Z3018,(R Z6448 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4340 u103 103),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1493 93),(R (R Z5286 u79 79) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),(R Z5752 u96 96),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3180 u64 64),Z6666,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4471 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1763,(R Z5473 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2612 113),(R Z5992 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3412,(R Z6858 u68 68),Z3412,Z3412⟩⟩,⟨⟨Z1131,Z4587,Z1131,Z1131⟩,⟨(R Z1948 u46 46),Z5552,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6198,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,⟨Z3639,Z7588,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3946,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1386,(R (R Z5227 u79 79) u103 103),Z1386,Z1386⟩,⟨(R Z2215 u47 47),Z5677,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3038,Z6536,Z3038,Z3038⟩⟩,⟨⟨(R u14 Z476 14),Z4367,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1509 29),(R Z5312 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2510 113),Z5786,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6690,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u84 Z924 84),Z4505,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1815,Z5493,Z1815,Z1815⟩,⟨(R u84 Z2670 84),(R Z6024 u68 68),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3463,Z7029,Z3463,Z3463⟩⟩,⟨⟨Z1160,(R Z4624 u103 103),Z1160,Z1160⟩,⟨Z1975,(R Z5572 u112 112),Z1975,Z1975⟩,⟨(R u113 Z2921 113),Z6258,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3704,Z7735,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3765,(R Z7811 u64 64),(R u1 Z12 1)⟩,⟨(R u29 Z1267 29),Z4672,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u56 Z2044 56),(R (R Z5600 u96 96) u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2973,Z6378,Z2973,Z2973⟩⟩,⟨⟨(R u14 Z255 14),(R Z4226 u79 79),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z5250 u79 79) u103 103),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5716 u96 96),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u44 Z3068 44),Z6582,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R Z534 u12 12),Z4412,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u24 Z1617 24),Z5440,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2531 49),Z5841,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3317,(R (R Z6778 u64 64) u68 68),Z3317,Z3317⟩⟩,⟨⟨Z988,(R (R Z4533 u96 96) u112 112),Z988,Z988⟩,⟨Z1837,Z5520,Z1837,Z1837⟩,⟨Z2768,Z6092,Z2768,Z2768⟩,⟨Z3547,(R Z7352 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3843,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1327,(R Z4707 u112 112),Z1327,Z1327⟩,⟨(R u44 Z2139 44),(R (R Z5627 u103 103) u112 112),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2993,Z6426,Z2993,Z2993⟩⟩,⟨⟨Z316,(R Z4252 u79 79),Z316,Z316⟩,⟨(R u29 Z1476 29),(R (R Z5269 u79 79) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2323 109),(R Z5735 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3102 u108 108),Z6616,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4447,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1735,(R Z5458 u96 96),Z1735,Z1735⟩,⟨(R u49 Z2578 49),Z5939,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3352,(R Z6842 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4560 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1894,(R (R Z5537 u96 96) u112 112),Z1894,Z1894⟩,⟨(R u56 Z2795 56),Z6154,(R u56 Z2795 56),(R u56 Z2795 56)⟩,⟨Z3596,Z7531,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,⟨Z1358,(R (R Z5214 u79 79) u103 103),Z1358,Z1358⟩,⟨(R Z2185 u108 108),(R (R Z5658 u96 96) u112 112),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3023,Z6500,Z3023,Z3023⟩⟩,⟨⟨(R u1 Z408 1),Z4344,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1497 93),(R (R Z5291 u79 79) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2496 49),(R Z5762 u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3196,(R Z6671 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4486,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1784,Z5479,Z1784,Z1784⟩,⟨(R u113 Z2616 113),(R Z5998 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3422,(R Z6875 u68 68),Z3422,Z3422⟩⟩,⟨⟨(R Z1142 u88 88),Z4598,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1956,Z5557,Z1956,Z1956⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6214,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,⟨Z3645,(R Z7611 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4196 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1400,(R Z5232 u79 79),Z1400,Z1400⟩,⟨Z2235,Z5690,Z2235,Z2235⟩,⟨Z3045,Z6550,Z3045,Z3045⟩⟩,⟨⟨(R u76 Z488 76),(R Z4377 u96 96),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1535 93),Z5421,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),(R Z5793 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3243,(R Z6698 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z928,(R Z4513 u96 96),Z928,Z928⟩,⟨(R u44 Z1820 44),Z5498,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2682 49),Z6030,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3488,Z7129,Z3488,Z3488⟩⟩,⟨⟨Z1187,(R Z4639 u103 103),Z1187,Z1187⟩,⟨Z1987,(R Z5578 u112 112),Z1987,Z1987⟩,⟨(R u113 Z2934 113),Z6272,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3719,Z7739,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,Z7844,(R u65 Z19 65)⟩,⟨(R u93 Z1287 93),Z4683,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,(R Z5605 u96 96),Z2083,Z2083⟩,⟨Z2979,Z6394,Z2979,Z2979⟩⟩,⟨⟨(R u14 Z267 14),(R Z4231 u79 79),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u76 Z1442 76),(R Z5256 u79 79),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2309 45),(R (R Z5720 u96 96) u112 112),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3080,Z6590,Z3080,Z3080⟩⟩,⟨⟨(R u76 Z541 76),Z4417,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5444,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),Z5850,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3321,(R Z6801 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4541 u96 96),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1850,(R Z5524 u103 103),Z1850,Z1850⟩,⟨Z2778,(R Z6100 u64 64),Z2778,Z2778⟩,⟨Z3566,Z7390,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3850,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1332,Z4724,Z1332,Z1332⟩,⟨(R u44 Z2151 44),(R Z5638 u112 112),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2997,Z6434,Z2997,Z2997⟩⟩,⟨⟨Z320,Z4318,Z320,Z320⟩,⟨(R u93 Z1485 93),(R Z5276 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),(R Z5740 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6627 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R Z4452 u112 112),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1751,(R Z5463 u96 96),Z1751,Z1751⟩,⟨(R u49 Z2588 49),(R Z5966 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3359,(R Z6846 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u24 Z1096 24),Z4568,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1920 u103 103),Z5542,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2804,(R Z6166 u64 64),Z2804,Z2804⟩,⟨Z3616,Z7542,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1365,(R Z5219 u79 79),Z1365,Z1365⟩,⟨Z2189,Z5663,Z2189,Z2189⟩,⟨Z3029,Z6518,Z3029,Z3029⟩⟩,⟨⟨(R Z429 u13 13),(R Z4350 u112 112),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u29 Z1501 29),(R Z5297 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2500 49),(R Z5767 u103 103),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3202,Z6678,Z3202,Z3202⟩⟩,⟨⟨(R Z904 u20 20),Z4492,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1789,(R (R Z5483 u103 103) u112 112),Z1789,Z1789⟩,⟨(R u56 Z2633 56),(R Z6008 u68 68),(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3451,(R Z6881 u68 68),Z3451,Z3451⟩⟩,⟨⟨Z1146,(R Z4603 u112 112),Z1146,Z1146⟩,⟨Z1963,(R (R Z5561 u103 103) u112 112),Z1963,Z1963⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z6230 u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,⟨Z3663,(R Z7704 u64 64),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4203 u79 79),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1406,(R (R Z5236 u79 79) u96 96),Z1406,Z1406⟩,⟨(R Z2239 u108 108),(R Z5700 u112 112),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3049,Z6558,Z3049,Z3049⟩⟩,⟨⟨(R u76 Z500 76),Z4381,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1556 29),Z5425,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2518 113),(R Z5802 u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3255,(R Z6707 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R Z958 u20 20),(R Z4520 u96 96),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1825,Z5506,Z1825,Z1825⟩,⟨(R u113 Z2714 113),Z6050,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3495,Z7165,Z3495,Z3495⟩⟩,⟨⟨(R Z1197 u88 88),Z4651,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1998 u47 47),Z5585,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2947,Z6288,Z2947,Z2947⟩,⟨Z3733,Z7746,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1304,Z4688,Z1304,Z1304⟩,⟨(R u109 Z2115 109),(R Z5609 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2985,Z6406,Z2985,Z2985⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4236 u79 79) u112 112),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u76 Z1449 76),(R (R (R Z5260 u79 79) u96 96) u103 103),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2315 109),(R (R Z5725 u96 96) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3087,Z6596,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z548 76),Z4423,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5449 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),(R Z5856 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3327,(R Z6809 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R Z4546 u96 96),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨(R Z1867 u68 68),Z5529,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2782 u120 120),Z6118,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3575,Z7514,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3857,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1348,Z4731,Z1348,Z1348⟩,⟨Z2170,Z5650,Z2170,Z2170⟩,⟨Z3006,Z6442,Z3006,Z3006⟩⟩,⟨⟨(R u72 Z332 72),Z4331,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1489 93),(R Z5282 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R Z5745 u96 96) u112 112),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6658,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z4463,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1756,(R Z5468 u112 112),Z1756,Z1756⟩,⟨(R u113 Z2602 113),(R Z5986 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3382,(R Z6851 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u24 Z1108 24),Z4580,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1937,Z5548,Z1937,Z1937⟩,⟨(R (R Z2834 u103 103) u120 120),Z6184,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨Z3620,Z7559,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3884,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1376,(R Z5223 u79 79),Z1376,Z1376⟩,⟨(R u44 Z2199 44),Z5669,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3033,(R Z6530 u64 64),Z3033,Z3033⟩⟩,⟨⟨Z455,Z4358,Z455,Z455⟩,⟨(R u29 Z1505 29),(R (R Z5305 u79 79) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),Z5777,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3208,Z6684,Z3208,Z3208⟩⟩,⟨⟨(R u84 Z920 84),Z4501,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1801,Z5488,Z1801,Z1801⟩,⟨(R u84 Z2663 84),(R Z6016 u68 68),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3456,(R Z6958 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u24 Z1152 24),Z4614,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1971,(R Z5567 u112 112),Z1971,Z1971⟩,⟨Z2893,Z6244,Z2893,Z2893⟩,⟨Z3679,(R Z7729 u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4210 u79 79) u96 96),Z194,Z194⟩,⟨Z1410,(R Z5240 u79 79),Z1410,Z1410⟩,⟨(R u44 Z2244 44),Z5707,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3054,Z6564,Z3054,Z3054⟩⟩,⟨⟨Z512,Z4385,Z512,Z512⟩,⟨(R u29 Z1566 29),Z5430,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2523 49),(R (R Z5818 u103 103) u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3261,(R Z6712 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4524 u96 96) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u44 Z1829 44),(R Z5510 u96 96),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2734,Z6066,Z2734,Z2734⟩,⟨Z3501,(R Z7256 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u24 Z1203 24),(R Z4656 u112 112),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2030,Z5589,Z2030,Z2030⟩,⟨Z2959,Z6358,Z2959,Z2959⟩,⟨Z3741,(R Z7767 u64 64),Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37651 ok37651)
