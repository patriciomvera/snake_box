import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s24214 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885450816) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 963875879145553984) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 891789696731316236) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638241481)) (node (node (lf 1188989884648439812) (lf 109961363914776) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 90673421238059478307651596) (lf 738675560569667598) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960662733) (lf 129753513033766) (lf 130306960662733) (lf 130306960662733)) (lf 7986815033)) (node (node (lf 14026907785) (lf 7822194193255813709854) (lf 14026907785) (lf 14026907785)) (node (lf 9002839869819446395028) (lf 1107976778201088038) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108003719927611542) (lf 1098969576328527910) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3408175)) (node (node (lf 118208171532435) (lf 112161729380396) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575925) (lf 101164197019656) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668572) (lf 1062963874422947908) (lf 140752589668572) (lf 140752589668572)) (lf 3383707))) (node (node (node (lf 1597587) (lf 14228414548) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 116561923440716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 936856484162600974) (lf 1646665) (lf 1646665)) (lf 1067481769849749676)) (node (node (lf 13490135177) (lf 7822131141761518780444) (lf 13490135177) (lf 13490135177)) (node (lf 34637770711055) (lf 828747553519894548) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432137) (lf 129754720993336) (lf 14027432137) (lf 14027432137)) (lf 135255903944894)) (node (node (lf 15944596496403) (lf 98966650126366) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968320663) (lf 1098979474550980664) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 1062957271447273520) (lf 778333) (lf 778333)) (lf 3375425)) (node (node (lf 1677910025) (lf 105564793733166) (lf 1677910025) (lf 1677910025)) (node (lf 4228309039) (lf 8707610875103090622472) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 1107999870830952518) (lf 1990891) (lf 1990891)) (lf 878296495806578716))) (node (node (node (lf 13221568645) (lf 6715326495137909162008) (lf 13221568645) (lf 13221568645)) (node (lf 12416508041) (lf 698134917183275016) (lf 12416508041) (lf 12416508041)) (node (lf 128106595147913) (lf 140747420860436) (lf 128106595147913) (lf 128106595147913)) (lf 16577896691)) (node (node (lf 10537246859) (lf 7379508363183486566428) (lf 10537246859) (lf 10537246859)) (node (lf 4362477613) (lf 1269808) (lf 4362477613) (lf 4362477613)) (node (lf 5704933397) (lf 134153707094086) (lf 5704933397) (lf 5704933397)) (lf 3195149)) (node (node (lf 99516071190661) (lf 954849988058923038) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719541) (lf 127557308735592) (lf 106115288719541) (lf 106115288719541)) (node (lf 999920077649821850) (lf 135253889826864) (lf 999920077649821850) (lf 999920077649821850)) (lf 3375437)) (node (node (lf 1269787) (lf 7527136372163099492404) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702584) (lf 8560172030501967134728) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 1153055660595642472) (lf 15638241477) (lf 15638241477)) (lf 13087522846))) (node (node (node (lf 4764917767) (lf 7379508360984463310872) (lf 4764917767) (lf 4764917767)) (node (lf 15772000427) (lf 747682759690207244) (lf 15772000427) (lf 15772000427)) (node (lf 42336231399437) (lf 936856484699471894) (lf 42336231399437) (lf 42336231399437)) (lf 1103514964915290292)) (node (node (lf 1171471) (lf 7896125283639350624284) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 90170355744804) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 135255768875116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3522847)) (node (node (lf 47832447000599) (lf 98967589650476) (lf 47832447000599) (lf 47832447000599)) (node (lf 1007679) (lf 1108016360619688046) (lf 1007679) (lf 1007679)) (node (lf 6510338127) (lf 1153030368606601272) (lf 6510338127) (lf 6510338127)) (lf 3375457)) (node (node (lf 990895282651873420) (lf 105565330604086) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1630403) (lf 1107999866670202888) (lf 1630403) (lf 1630403)) (lf 6912794663) (lf 900827139535339566)))) (node (node (node (node (lf 1138821) (lf 13422362691) (lf 1138821) (lf 1138821)) (node (lf 10773348927599370608674) (lf 8265105220901695832128) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1630279) (lf 8707908114877520871436) (lf 1630279) (lf 1630279)) (lf 15906726091)) (node (node (lf 10268778631) (lf 963853888912998424) (lf 10268778631) (lf 10268778631)) (node (lf 130303739076749) (lf 891797947900542990) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 12348489776) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 958521)) (node (node (lf 13959807116) (lf 6715398556030482104350) (lf 13959807116) (lf 13959807116)) (node (lf 31339772796967) (lf 13959913520) (lf 31339772796967) (lf 31339772796967)) (node (lf 794711) (lf 1062963872409681958) (lf 794711) (lf 794711)) (lf 3211569)) (node (node (lf 118209782210711) (lf 116559775957036) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 127552476479496) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 140751448604740) (lf 843877) (lf 843877)) (lf 864780748853870616))) (node (node (node (lf 1409359877) (lf 14362001475) (lf 1409359877) (lf 1409359877)) (node (lf 12282355879) (lf 14227767374) (lf 12282355879) (lf 12282355879)) (node (lf 7047028807) (lf 82473304375316) (lf 7047028807) (lf 7047028807)) (lf 7449731119)) (node (node (lf 11476770955) (lf 6641602571436743295004) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 1062934734143586324) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 108864805060676) (lf 1728595) (lf 1728595)) (lf 3187075)) (node (node (lf 46732801155093) (lf 7527136360068471586846) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 1044942876092203076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007711) (lf 140750642249776) (lf 1007711) (lf 1007711)) (lf 3506497)) (node (node (lf 3825410069) (lf 112161863598126) (lf 3825410069) (lf 3825410069)) (node (lf 12953575599) (lf 114358336487432) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 1153049061244076102) (lf 1990819) (lf 1990819)) (lf 963877533110681628))) (node (node (node (lf 11074183301) (lf 711652309242986520) (lf 11074183301) (lf 11074183301)) (node (lf 15637880997) (lf 882790748243132424) (lf 15637880997) (lf 15637880997)) (node (lf 128107132035209) (lf 9003074038853966594068) (lf 128107132035209) (lf 128107132035209)) (lf 16577880243)) (node (node (lf 112710479093899) (lf 7527091322972686172188) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282405043) (lf 13288824902) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 15839395948) (lf 64327135043605) (lf 64327135043605)) (lf 3244303)) (node (node (lf 117108525670533) (lf 8265105202209998159902) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719513) (lf 134154378502260) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321693) (lf 140753058463792) (lf 6510321693) (lf 6510321693)) (lf 3359055)) (node (node (lf 1286299) (lf 105565196386356) (lf 1286299) (lf 1286299)) (node (lf 141300197744825) (lf 9076680864566774104072) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676901) (lf 1153055660864077932) (lf 15906676901) (lf 15906676901)) (lf 864785697394393132))) (node (node (node (lf 11208302727) (lf 7896026202248525037592) (lf 11208302727) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 891797947766325260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249052438445024641036) (lf 9003074039953478221846) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 7986896951)) (node (node (lf 9961593105863866925062) (lf 10469621788) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101716973740197) (lf 1062939682415673380) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839052823) (lf 135256305746036) (lf 5839052823) (lf 5839052823)) (lf 3309861)) (node (node (lf 47830836371463) (lf 100067101294636) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564861) (lf 936825697433911304) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 8781695115361749106744) (lf 6375989279) (lf 6375989279)) (lf 3514795)) (node (node (lf 10551960982613777399822) (lf 116560447045686) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 1153049057083326472) (lf 46734412161093) (lf 46734412161093)) (lf 15638257831) (lf 11677491246)))) (node (node (node (node (lf 1138823) (lf 13690830915) (lf 1138823) (lf 1138823)) (node (lf 11611185285) (lf 13422411848) (lf 11611185285) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 107761669537806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15772246187)) (node (node (lf 10268778629) (lf 116558433779736) (lf 10268778629) (lf 10268778629)) (node (lf 1062952877763674252) (lf 1071941932995690510) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898083468) (lf 15570108464) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17249001711)) (node (node (lf 10134659219) (lf 7822203200455068467230) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 130852286480432) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794709) (lf 882806686598234160) (lf 794709) (lf 794709)) (lf 3359031)) (node (node (lf 7896026205551489900690) (lf 7822230230848925761582) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953559197) (lf 135249057988616) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 9003074065242245660740) (lf 1925349) (lf 1925349)) (lf 107212584894488))) (node (node (node (lf 2483134469) (lf 15033172035) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 117661971955796) (lf 15503646887) (lf 15503646887)) (node (lf 4899512329) (lf 101165002326036) (lf 4899512329) (lf 4899512329)) (lf 7449976937)) (node (node (lf 7453250302387237781643) (lf 7822194192156302082076) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 891797948437413910) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 130855037943876) (lf 16309199059) (lf 16309199059)) (lf 3350935)) (node (node (lf 99516071190675) (lf 8265006123018195828766) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655861) (lf 1107993270875504708) (lf 3825655861) (lf 3825655861)) (node (lf 1810635) (lf 1071965570347876400) (lf 1810635) (lf 1810635)) (lf 3195205)) (node (node (lf 101715094462601) (lf 116559910174766) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292319) (lf 1098953083654111240) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 1071984268622545000) (lf 7047258149) (lf 7047258149)) (lf 774706000279396382))) (node (node (node (lf 1105927) (lf 86871619387416) (lf 1105927) (lf 1105927)) (node (lf 127555698213028) (lf 1071941932593037320) (lf 127555698213028) (lf 127555698213028)) (node (lf 1044949476249747592) (lf 13959872534) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7852679221)) (node (node (lf 11611119757) (lf 864776895597117468) (lf 11611119757) (lf 11611119757)) (node (lf 16308953267) (lf 15570526312) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 2097360) (lf 134705007206597) (lf 134705007206597)) (lf 3440925)) (node (node (lf 7822122132367603810436) (lf 7379481350381815316524) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 1099005862830047336) (lf 12416622745) (lf 12416622745)) (node (lf 15101305045) (lf 1108019656671526960) (lf 15101305045) (lf 15101305045)) (lf 3539279)) (node (node (lf 1286173) (lf 12080234548) (lf 1286173) (lf 1286173)) (node (lf 140750441922748) (lf 8707754990291166740488) (lf 140750441922748) (lf 140750441922748)) (lf 1892455) (lf 94568939372588))) (node (node (node (lf 13355835527) (lf 864774696573861912) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 1062934733606715404) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082885) (lf 108862657576996) (lf 114912724082885) (lf 114912724082885)) (lf 16577781975)) (node (node (lf 11745222791) (lf 123155772080156) (lf 11745222791) (lf 11745222791)) (node (lf 101716973625493) (lf 91269867372582) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164807) (lf 1153022670682914852) (lf 135804116164807) (lf 135804116164807)) (lf 3227943)) (node (node (lf 118207768879251) (lf 7896071249239915102252) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 9002650693891923230728) (lf 1564851) (lf 1564851)) (node (lf 1827031) (lf 9076897063737167347768) (lf 1827031) (lf 1827031)) (lf 3408241)) (node (node (lf 999886538786652302) (lf 7822320312737077985344) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681115941660810297348) (lf 1153055654153191432) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781959) (lf 12080930868)))) (node (node (node (node (lf 1204363) (lf 1335374) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 117661166649416) (lf 99517413499013) (lf 99517413499013)) (node (lf 963880284776317062) (lf 17181032462) (lf 963880284776317062) (lf 963880284776317062)) (lf 130307900154029)) (node (node (lf 110511187370117) (lf 6346391615862070296604) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941189316623) (lf 10403086356) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322848423038629232654) (lf 2097200) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 140753999085790)) (node (node (lf 14161207443) (lf 7527082316872943042590) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 114361558589496) (lf 101717107859607) (lf 101717107859607)) (node (lf 696345) (lf 140749836845104) (lf 696345) (lf 696345)) (lf 3359035)) (node (node (lf 1253401) (lf 100067235512366) (lf 1253401) (lf 1253401)) (node (lf 864795044384964764) (lf 747672308155727880) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1925351) (lf 1044949476047650886) (lf 1925351) (lf 1925351)) (lf 10200834072))) (node (node (node (lf 4630814725) (lf 7379400274593406222360) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 107762542403652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 129752305074196) (lf 128106595147973) (lf 128106595147973)) (lf 202317522370664)) (node (node (lf 24740957888517) (lf 7527055294175667142684) (lf 24740957888517) (lf 24740957888517)) (node (lf 8781505959233624260750) (lf 1098963531296833558) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309182611) (lf 13960265798) (lf 16309182611) (lf 16309182611)) (lf 3178761)) (node (node (lf 117110136283283) (lf 918821190637289502) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953542169) (lf 1071965573368102982) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 127557308317744) (lf 1826971) (lf 1826971)) (lf 3211591)) (node (node (lf 101165338640532) (lf 7379517383576880857140) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564831) (lf 8560117987306438590472) (lf 1564831) (lf 1564831)) (node (lf 7852564517) (lf 1099009164921700462) (lf 7852564517) (lf 7852564517)) (lf 918841536971112478))) (node (node (node (lf 4764803079) (lf 7084333434206809341976) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 698139315498287116) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1062931982679670806) (lf 13758980235) (lf 13758980235)) (lf 134705544077493)) (node (node (lf 112710479093893) (lf 900805692616146972) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638464533) (lf 16510050422) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364932) (lf 135255500439656) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3408159)) (node (node (lf 7822230220957885309060) (lf 95669054717996) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 499755) (lf 1099008061853302892) (lf 499755) (lf 499755)) (node (lf 14832803997) (lf 8560172056890246201400) (lf 14832803997) (lf 14832803997)) (lf 3473755)) (node (node (lf 103914386137229) (lf 7379562420672666271798) (lf 103914386137229) (lf 103914386137229)) (node (lf 581699) (lf 1044949471886901256) (lf 581699) (lf 581699)) (lf 7449927751) (lf 13087637548))) (node (node (node (lf 7305658333200028598407) (lf 900803493592891416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416781) (lf 140747891376140) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871693) (lf 17181212708) (lf 130305886871693) (lf 130305886871693)) (lf 7986913385)) (node (node (lf 783713206178758790) (lf 7084324430306089467934) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322458773) (lf 1044926383417786406) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 1153055656032239652) (lf 135804116066455) (lf 135804116066455)) (lf 3391789)) (node (node (lf 100615582834823) (lf 900814488709169196) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466523) (lf 8707538817509052563464) (lf 1466523) (lf 1466523)) (node (lf 193520556818524) (lf 8781541999571487998020) (lf 193520556818524) (lf 193520556818524)) (lf 3449251)) (node (node (lf 303139) (lf 7822338327135587500096) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 13959790604) (lf 125908377215173) (lf 125908377215173)) (lf 860263) (lf 12214362166))))) (node (node (node (node (node (lf 90119) (lf 13087801408) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 12885540928) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 1044912086343614476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 128108541542600)) (node (node (lf 9740205143286557491204) (lf 7896125281440327368728) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130303739125925) (lf 747682759824424974) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 130853024677926) (lf 130306155323533) (lf 130306155323533)) (lf 974905)) (node (node (lf 9530605704) (lf 7895981169550786134046) (lf 9530605704) (lf 9530605704)) (node (lf 9002857884217955877012) (lf 140748629696550) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553853078) (lf 1153022670817132582) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3457327)) (node (node (lf 118209782145171) (lf 954857684640317484) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575917) (lf 107761266884616) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942032) (lf 1071971073677705284) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 810737553325326360))) (node (node (node (lf 7158066364012550996100) (lf 14227767363) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109418018) (lf 117661435084876) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4899528773) (lf 1062963870799069198) (lf 4899528773) (lf 4899528773)) (lf 130307833036972)) (node (node (lf 1138699) (lf 8264852999531353325596) (lf 1138699) (lf 1138699)) (node (lf 61026049777679) (lf 882790749048438804) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206733) (lf 134152767569976) (lf 15101206733) (lf 15101206733)) (lf 17248821441)) (node (node (lf 29139004465171) (lf 7084369466302363254814) (lf 29139004465171) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 1098979472403497016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761931) (lf 1071964470836232240) (lf 761931) (lf 761931)) (lf 3408193)) (node (node (lf 3825410071) (lf 109962840309806) (lf 3825410071) (lf 3825410071)) (node (lf 4228309023) (lf 828737101985349640) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 140751448621126) (lf 1925315) (lf 1925315)) (lf 878297595318222876))) (node (node (node (lf 10000375941) (lf 7084261376612771282968) (lf 10000375941) (lf 10000375941)) (node (lf 15637880999) (lf 10402988040) (lf 15637880999) (lf 15637880999)) (node (lf 128107132035269) (lf 9002839851673342902292) (lf 128107132035269) (lf 128107132035269)) (lf 16443662547)) (node (node (lf 11610988683) (lf 7527082315773431414812) (lf 11610988683) (lf 11610988683)) (node (lf 1369129474381430828) (lf 12349300792) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7852433477) (lf 135253218738246) (lf 7852433477) (lf 7852433477)) (lf 3244301)) (node (node (lf 117108257235077) (lf 963857187447881758) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639157) (lf 129756331991148) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 17181573168) (lf 1810525) (lf 1810525)) (lf 3391821)) (node (node (lf 237595) (lf 864790089736650804) (lf 237595) (lf 237595)) (node (lf 1441187619047702576) (lf 8707745983091911983112) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241445) (lf 1153056760107286632) (lf 15638241445) (lf 15638241445)) (lf 783720904101576748))) (node (node (node (lf 4765048839) (lf 98966247473176) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 85221546786828) (lf 11745452171) (lf 11745452171)) (node (lf 59929625468997) (lf 1153030366324899862) (lf 59929625468997) (lf 59929625468997)) (lf 1103514964915290292)) (node (node (lf 43433863536651) (lf 112160655638556) (lf 43433863536651) (lf 43433863536651)) (node (lf 93089501971846011145191444) (lf 882795697320525860) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653250196) (lf 17181802604) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3178789)) (node (node (lf 30238650327059) (lf 7084369473998944649260) (lf 30238650327059) (lf 30238650327059)) (node (lf 417835) (lf 1108019659154571380) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 1044949475108126776) (lf 6510338079) (lf 6510338079)) (lf 3408225)) (node (node (lf 8117414155484147122316) (lf 109963377180726) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 140751448113160) (lf 1663171) (lf 1663171)) (lf 16040927463) (lf 918841538044854318)))) (node (node (node (node (lf 1204357) (lf 13423370312) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 117660629778496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 47834058006599) (lf 9003074034455920082956) (lf 47834058006599) (lf 47834058006599)) (lf 15906726059)) (node (node (lf 1122439) (lf 10201186328) (lf 1122439) (lf 1122439)) (node (lf 846771849111306380) (lf 114359612325902) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707800064226900869260) (lf 13153894448) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 860217)) (node (node (lf 13959807112) (lf 7084333437505344225310) (lf 13959807112) (lf 13959807112)) (node (lf 31339772698647) (lf 13959651376) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510272537) (lf 1071971071664439334) (lf 6510272537) (lf 6510272537)) (lf 3391797)) (node (node (lf 118209782145159) (lf 8265105209906579554348) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094009373) (lf 129751499767816) (lf 4094009373) (lf 4094009373)) (node (lf 843843) (lf 8707908145663846449220) (lf 843843) (lf 843843)) (lf 864774695835664408))) (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (node (lf 11745419399) (lf 14362001486) (lf 11745419399) (lf 11745419399)) (node (lf 4899528713) (lf 90169885884436) (lf 4899528713) (lf 4899528713)) (lf 16040943791)) (node (node (lf 13624254603) (lf 6715389547731715719196) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971407) (lf 1071941933398343700) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839167571) (lf 13960249412) (lf 5839167571) (lf 5839167571)) (lf 3195139)) (node (node (lf 29139004465157) (lf 864777995108745246) (lf 29139004465157) (lf 29139004465157)) (node (lf 1515577) (lf 1062957274601717828) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 114362497417264) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522881)) (node (node (lf 3825410057) (lf 963865983540903982) (lf 3825410057) (lf 3825410057)) (node (lf 12953575583) (lf 1044909887320358920) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 1153052359779008582) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 10940022812))) (node (node (node (lf 13221666949) (lf 7822131139562495524888) (lf 13221666949) (lf 13221666949)) (node (lf 15637717129) (lf 891797947497889800) (lf 15637717129) (lf 15637717129)) (node (lf 1044949476249747652) (lf 1153055654958497812) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16309182643)) (node (node (lf 10537246853) (lf 7822239228152575868956) (lf 10537246853) (lf 10537246853)) (node (lf 12148170899) (lf 13288562758) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 15973613678) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3522835)) (node (node (lf 117110136348821) (lf 117658348077086) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639129) (lf 17181573275) (lf 12416639129) (lf 12416639129)) (node (lf 6241820749) (lf 1071986461069115440) (lf 6241820749) (lf 6241820749)) (lf 3408207)) (node (node (lf 1302683) (lf 7822320306140008218676) (lf 1302683) (lf 1302683)) (node (lf 141300197728441) (lf 1153029265873731592) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547845) (lf 1153055660998295662) (lf 16443547845) (lf 16443547845)) (lf 900827139401121836))) (node (node (node (lf 13355786375) (lf 8264961083723387158552) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 114359612309516) (lf 1417261) (lf 1417261)) (node (lf 12249124496039062568972) (lf 1153051257046138902) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7986667575)) (node (node (lf 10671480971) (lf 7896161312436369653788) (lf 10671480971) (lf 10671480971)) (node (lf 101716973740181) (lf 1071946881670430756) (lf 101716973740181) (lf 101716973740181)) (node (lf 7986667543) (lf 17181868148) (lf 7986667543) (lf 7986667543)) (lf 3326245)) (node (node (lf 47832447049751) (lf 7527136367765052981292) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548467) (lf 6051171642093026263048) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 9003056044246666379320) (lf 15101321431) (lf 15101321431)) (lf 3539297)) (node (node (lf 86441664369572064459407374) (lf 8265105215404137693238) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 55531042086981) (lf 8781713103371979554824) (lf 55531042086981) (lf 55531042086981)) (lf 16577847527) (lf 819754099167117364)))) (node (node (node (node (lf 1204359) (lf 13691805772) (lf 1204359) (lf 1204359)) (node (lf 15369347237) (lf 8265096218100487585864) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821732469624815622) (lf 13959806990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1071986469458493610)) (node (node (lf 1122437) (lf 8265105198911463276568) (lf 1122437) (lf 1122437)) (node (lf 8707709974640019669132) (lf 1098963530759962638) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61029271330887) (lf 15838576688) (lf 61029271330887) (lf 61029271330887)) (lf 17248936159)) (node (node (lf 12013707411) (lf 7895990176750040891422) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 135250333057072) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510256153) (lf 114361557778480) (lf 6510256153) (lf 6510256153)) (lf 3408183)) (node (node (lf 7896026202252887867526) (lf 98967723868206) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058221) (lf 17180983304) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 1153051260133146692) (lf 1990885) (lf 1990885)) (lf 954846689523949592))) (node (node (node (lf 4630618117) (lf 15033983072) (lf 4630618117) (lf 4630618117)) (node (lf 15503515783) (lf 123159530176596) (lf 15503515783) (lf 15503515783)) (node (lf 57729259970569) (lf 107762072190996) (lf 57729259970569) (lf 57729259970569)) (lf 7449976881)) (node (node (lf 1155085) (lf 7895981168451274506268) (lf 1155085) (lf 1155085)) (node (lf 1071952929991475342) (lf 114359612391446) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 134153572876356) (lf 14295916691) (lf 14295916691)) (lf 3482023)) (node (node (lf 117108257235091) (lf 105563719991326) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558553) (lf 114362498113606) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810587) (lf 1098987168514752560) (lf 1810587) (lf 1810587)) (lf 3293509)) (node (node (lf 101715094446217) (lf 117659421818926) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564855) (lf 1107960283043069960) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 1071986467645800556) (lf 7315693637) (lf 7315693637)) (lf 774708756708950046))) (node (node (node (lf 1006706695) (lf 7379472332187444281368) (lf 1006706695) (lf 1006706695)) (node (lf 127554490237064) (lf 1098963530357309448) (lf 127554490237064) (lf 127554490237064)) (node (lf 1044949476249731208) (lf 129752439291926) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7852564533)) (node (node (lf 13758603405) (lf 7822284264148849655836) (lf 13758603405) (lf 13758603405)) (node (lf 16308920467) (lf 15838961772) (lf 16308920467) (lf 16308920467)) (node (lf 121510330671253) (lf 129757942218856) (lf 121510330671253) (lf 121510330671253)) (lf 3473693)) (node (node (lf 7822230220957885309074) (lf 7822203208151649861676) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526425) (lf 1108013062084804712) (lf 12953526425) (lf 12953526425)) (node (lf 15101305037) (lf 140753863868464) (lf 15101305037) (lf 15101305037)) (lf 3490133)) (node (node (lf 10478164998020038606868) (lf 116560312827956) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 140750441922744) (lf 8781541966586139164680) (lf 140750441922744) (lf 140750441922744)) (lf 7449944167) (lf 107213927071788))) (node (node (node (lf 11208417415) (lf 7822284261949826400280) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964941) (lf 1071941932861472780) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323595) (lf 13959987236) (lf 130306155323595) (lf 130306155323595)) (lf 16577781943)) (node (node (lf 11745353871) (lf 6420241643651337650206) (lf 11745353871) (lf 11745353871)) (node (lf 134702591025317) (lf 882796796832153638) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 1153029267752779812) (lf 118211661586583) (lf 118211661586583)) (lf 3309863)) (node (node (lf 87421443301511) (lf 8265006130714777223212) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564843) (lf 81372987424776) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 936857587298123844) (lf 14967038111) (lf 14967038111)) (lf 3457393)) (node (node (lf 999903581552459926) (lf 7896107289032050409536) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681115943859833552900) (lf 90169349013516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577781927) (lf 12080144436)))) (node (node (node (node (lf 1335435) (lf 639043) (lf 1335435) (lf 1335435)) (node (lf 125906229502117) (lf 123158724870216) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035937878814244998) (lf 882783596853985294) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 130307497500845)) (node (node (lf 1253513) (lf 6420178592157042720796) (lf 1253513) (lf 1253513)) (node (lf 61026184060967) (lf 738675560972320788) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322920480632667160590) (lf 108863999754296) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 140753999085758)) (node (node (lf 14161436819) (lf 810734799580200990) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 1044936279022436408) (lf 135802102669479) (lf 135802102669479)) (node (lf 794697) (lf 891820483057057840) (lf 794697) (lf 794697)) (lf 3391803)) (node (node (lf 13745439023113) (lf 7379562416274619760686) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592311) (lf 6789149491433807593480) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 1062963874557165638) (lf 1990887) (lf 1990887)) (lf 10939990040))) (node (node (node (lf 9463472261) (lf 7526974227183351070744) (lf 9463472261) (lf 9463472261)) (node (lf 12416508069) (lf 13959913595) (lf 12416508069) (lf 12416508069)) (node (lf 110514274869385) (lf 134150351650836) (lf 110514274869385) (lf 110514274869385)) (lf 202317522370608)) (node (node (lf 42333143932933) (lf 7822203199355556839452) (lf 42333143932933) (lf 42333143932933)) (node (lf 35737416622125) (lf 140747891458070) (lf 35737416622125) (lf 35737416622125)) (node (lf 8929188018558074372242) (lf 127556637229126) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3211529)) (node (node (lf 86321931657349) (lf 7822338308443889827870) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543157) (lf 1098987171132375110) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 129756331606064) (lf 1728715) (lf 1728715)) (lf 3227975)) (node (node (lf 828746454143238280) (lf 8264961099116549947444) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581121) (lf 1153022668803866632) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 140753461969006) (lf 6778560549) (lf 6778560549)) (lf 107212987547678))) (node (node (node (lf 2617368583) (lf 95667712540696) (lf 2617368583) (lf 2617368583)) (node (lf 3154485291) (lf 698140415009931276) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 1098960780235505686) (lf 15772246155) (lf 15772246155)) (lf 134706416615636)) (node (node (lf 112711552835717) (lf 7822320292945868685340) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 16509788278) (lf 64325255864357) (lf 64325255864357)) (node (lf 990909030104334484) (lf 17181769832) (lf 990909030104334484) (lf 990909030104334484)) (lf 3440927)) (node (node (lf 1237015) (lf 7084360466799689891884) (lf 1237015) (lf 1237015)) (node (lf 1007677) (lf 1108015261108060268) (lf 1007677) (lf 1007677)) (node (lf 14832738461) (lf 1153029269094957112) (lf 14832738461) (lf 14832738461)) (lf 3490139)) (node (node (lf 846763051944411276) (lf 7527136373262611120182) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 614467) (lf 1062963870396416008) (lf 614467) (lf 614467)) (lf 7449927719) (lf 810743601377476654))) (node (node (node (lf 1122313) (lf 7822320290746845429784) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 698139315632504846) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301381) (lf 11140464678) (lf 121510062301381) (lf 121510062301381)) (lf 974965)) (node (node (lf 9597722761) (lf 7379472335485979164702) (lf 9597722761) (lf 9597722761)) (node (lf 6936804533563976614036) (lf 1062940781927301158) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951430) (lf 882796790993518630) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3457325)) (node (node (lf 118207768879239) (lf 109962706092076) (lf 118207768879239) (lf 118207768879239)) (node (lf 1400987) (lf 1153003977105915912) (lf 1400987) (lf 1400987)) (node (lf 141302345490641) (lf 9002902928456405270596) (lf 141302345490641) (lf 141302345490641)) (lf 3187075)) (node (node (lf 319523) (lf 7896125303430559924288) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 129751768203276) (lf 117111478853765) (lf 117111478853765)) (lf 860261) (lf 13087719478))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918844288233209928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 7896161332227578953792) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 8560117989505461846028) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449976939)) (node (node (lf 1188989885655097350) (lf 112160387203096) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 103915460010125) (lf 85221681004558) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629957) (lf 135251071254566) (lf 130306960629957) (lf 130306960629957)) (lf 958569)) (node (node (lf 114358739894408) (lf 8264916051025648255006) (lf 114358739894408) (lf 114358739894408)) (node (lf 9002857885867424645268) (lf 107762541953072) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510272597) (lf 7305793449980110340134) (lf 6510272597) (lf 6510272597)) (lf 3506479)) (node (node (lf 100615985488007) (lf 963864884029276204) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575901) (lf 108860778528776) (lf 4362575901) (lf 4362575901)) (node (lf 140752589668560) (lf 1098992671441977412) (lf 140752589668560) (lf 140752589668560)) (lf 819744752580083736))) (node (node (node (lf 1089541) (lf 14228676692) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 123158993305676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 1071971070053826574) (lf 57729259987013) (lf 57729259987013)) (lf 130307430383788)) (node (node (lf 1006739467) (lf 86871887822876) (lf 1006739467) (lf 1006739467)) (node (lf 91276186993368266130636814) (lf 891797948303196180) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15101206729) (lf 135252279214136) (lf 15101206729) (lf 15101206729)) (lf 17248813248)) (node (node (lf 29139004497941) (lf 8264961087021922041886) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 891820488761327684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007709) (lf 1098986069003108400) (lf 1007709) (lf 1007709)) (lf 3440961)) (node (node (lf 31337759285257) (lf 7822338317239982850094) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228243487) (lf 882780298319101960) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 8707908146763358076998) (lf 1925283) (lf 1925283)) (lf 810737553593761820))) (node (node (node (lf 11074117765) (lf 7379409281792660979736) (lf 11074117765) (lf 11074117765)) (node (lf 15637733513) (lf 85221278351368) (lf 15637733513) (lf 15637733513)) (node (lf 114912455598217) (lf 936857584076898324) (lf 114912455598217) (lf 114912455598217)) (lf 16443662515)) (node (node (lf 13758472331) (lf 7822230220953321111580) (lf 13758472331) (lf 13758472331)) (node (lf 1466419) (lf 13154607172) (lf 1466419) (lf 1466419)) (node (lf 5704818709) (lf 17181491270) (lf 5704818709) (lf 5704818709)) (lf 3293453)) (node (node (lf 117110136316053) (lf 10603839518) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107974297) (lf 129756331729004) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321749) (lf 1062977062656868400) (lf 6510321749) (lf 6510321749)) (lf 3457357)) (node (node (lf 253979) (lf 7822284277342989189172) (lf 253979) (lf 253979)) (node (lf 1441187619047669808) (lf 8781532959386884407304) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443613413) (lf 9003083094431732973676) (lf 16443613413) (lf 16443613413)) (lf 878297596391964716))) (node (node (node (lf 9597689991) (lf 7084369463003828371480) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 828747552983023628) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 8707908120375079010326) (lf 59928551661581) (lf 59928551661581)) (lf 134705476960436)) (node (node (lf 43433863667727) (lf 954848888547295260) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025198314593337380) (lf 891802896575283236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 135255903092846) (lf 1761367) (lf 1761367)) (lf 3195173)) (node (node (lf 47830836371475) (lf 7822239236948668891180) (lf 47830836371475) (lf 47830836371475)) (node (lf 1007667) (lf 140753864188020) (lf 1007667) (lf 1007667)) (node (lf 6376054863) (lf 1062963873617641528) (lf 6376054863) (lf 6376054863)) (lf 3473761)) (node (node (lf 10551960965571011592206) (lf 112162400469046) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1728707) (lf 8707908112678497615880) (lf 1728707) (lf 1728707)) (lf 16577798375) (lf 107214061289518)))) (node (node (node (node (lf 1335429) (lf 954875276826345539) (lf 1335429) (lf 1335429)) (node (lf 10773348927598900822020) (lf 123158187999296) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47834057990151) (lf 936831195394785294) (lf 47834057990151) (lf 47834057990151)) (lf 16040943819)) (node (node (lf 10268778631) (lf 7896161310237346398232) (lf 10268778631) (lf 10268778631)) (node (lf 1062952877763674276) (lf 1044920335231418382) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132620) (lf 13288128560) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1007731)) (node (node (lf 13959790728) (lf 7527055295275178770462) (lf 13959790728) (lf 13959790728)) (node (lf 65424767508519) (lf 127553751547952) (lf 65424767508519) (lf 65424767508519)) (node (lf 712777) (lf 140751448358950) (lf 712777) (lf 712777)) (lf 3424565)) (node (node (lf 6715326495144419672198) (lf 117659287601196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953559221) (lf 130851011411976) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 1153049061109858372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 900827138058944536))) (node (node (node (lf 4630585349) (lf 15033172003) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 15033172046) (lf 15503581351) (lf 15503581351)) (node (lf 57729259986953) (lf 91269397528596) (lf 57729259986953) (lf 57729259986953)) (lf 16040911023)) (node (node (lf 11476787339) (lf 7527046286976412385308) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 10403102742) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933395) (lf 127556503011396) (lf 5704933395) (lf 5704933395)) (lf 3219847)) (node (node (lf 46732801187861) (lf 7822284265248361283614) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558581) (lf 1071964473856475204) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 1044943972181000240) (lf 1827037) (lf 1827037)) (lf 3547567)) (node (node (lf 84122774184073) (lf 11677581358) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581247) (lf 1062924286098276360) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 1153055658313941062) (lf 1876069) (lf 1876069)) (lf 10469531676))) (node (node (node (lf 13221798021) (lf 7895918115857467949080) (lf 13221798021) (lf 13221798021)) (node (lf 15637880969) (lf 114359612276744) (lf 15637880969) (lf 15637880969)) (node (lf 936859236700815496) (lf 101165136543766) (lf 936859236700815496) (lf 936859236700815496)) (lf 1108019665060905138)) (node (node (lf 11610988677) (lf 7896026204447548293148) (lf 11610988677) (lf 11610988677)) (node (lf 16308936883) (lf 1704091) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319301) (lf 16376266868) (lf 134704470319301) (lf 134704470319301)) (lf 3375389)) (node (node (lf 117110136283269) (lf 123155906297886) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 1062977065811017832) (lf 12953526453) (lf 12953526453)) (node (lf 6241820701) (lf 1099008059235991600) (lf 6241820701) (lf 6241820701)) (lf 3457359)) (node (node (lf 1269907) (lf 109963242962996) (lf 1269907) (lf 1269907)) (node (lf 106115624304824) (lf 936857583271591944) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547813) (lf 1153056760912593012) (lf 16443547813) (lf 16443547813)) (lf 918828892922937388))) (node (node (node (lf 10134610055) (lf 100065759117336) (lf 10134610055) (lf 10134610055)) (node (lf 26941055131685) (lf 114358605537292) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124504285601153036) (lf 11006246948) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16577880279)) (node (node (lf 11745222795) (lf 116558702215196) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447573) (lf 1098968479434702884) (lf 103916265447573) (lf 103916265447573)) (node (lf 47834326425623) (lf 17181884534) (lf 47834326425623) (lf 47834326425623)) (lf 3162407)) (node (node (lf 87421443301523) (lf 864785691690139692) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548459) (lf 639585917098639368) (lf 1548459) (lf 1548459)) (node (lf 1843423) (lf 9076843020541638803512) (lf 1843423) (lf 1843423)) (lf 3162467)) (node (node (lf 122606218043535) (lf 117659958689846) (lf 122606218043535) (lf 122606218043535)) (node (lf 97926090784102505085681668) (lf 9003074032256896827400) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040911047) (lf 864790095440904244)))) (node (node (node (node (lf 1335431) (lf 117653516173379) (lf 1335431) (lf 1335431)) (node (lf 12148056197) (lf 116561655005256) (lf 12148056197) (lf 12148056197)) (node (lf 118210990497927) (lf 129751902421006) (lf 118210990497927) (lf 118210990497927)) (lf 1941613)) (node (node (lf 13490004101) (lf 117657945423896) (lf 13490004101) (lf 13490004101)) (node (lf 1062952877763625100) (lf 1107970730014720014) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028197523471) (lf 15972810800) (lf 61028197523471) (lf 61028197523471)) (lf 17248936127)) (node (node (lf 14161191059) (lf 95668115193886) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 882806692436803640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 696393) (lf 1044936275599491120) (lf 696393) (lf 696393)) (lf 3424567)) (node (node (lf 7896026205551489900678) (lf 7084369475098456277038) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685058205) (lf 7305649318299359805448) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 1153052359644790852) (lf 1876163) (lf 1876163)) (lf 963877532842246168))) (node (node (node (lf 2483200005) (lf 5829873772398985314328) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360903) (lf 123159664394326) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047028745) (lf 108861583835156) (lf 7047028745) (lf 7047028745)) (lf 7449944113)) (node (node (lf 24740957888523) (lf 94568469331996) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071961176664260750) (lf 1044920335768289302) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 135253084520516) (lf 16309215443) (lf 16309215443)) (lf 3547567)) (node (node (lf 99516339626131) (lf 900806792127774750) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543159) (lf 1044943975603830854) (lf 4362543159) (lf 4362543159)) (node (lf 1827027) (lf 1107994367903711280) (lf 1827027) (lf 1827027)) (lf 3342661)) (node (node (lf 828746454143238280) (lf 123156980039726) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819226783) (lf 140746615554056) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 1099008065410072684) (lf 7315693605) (lf 7315693605)) (lf 878296495940796446))) (node (node (node (lf 1543577607) (lf 7527046284777389129752) (lf 1543577607) (lf 1543577607)) (node (lf 127555698213000) (lf 1107970729612066824) (lf 127555698213000) (lf 127555698213000)) (node (lf 5302231115) (lf 130851950936086) (lf 5302231115) (lf 5302231115)) (lf 7852433461)) (node (node (lf 13758734477) (lf 7896071240443822080028) (lf 13758734477) (lf 13758734477)) (node (lf 8929043885775664726162) (lf 15973179502) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206549) (lf 130857453863016) (lf 134705007206549) (lf 134705007206549)) (lf 3522845)) (node (node (lf 7822230218758660702340) (lf 7895990184446622285868) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 864792845495992472) (lf 140753058881640) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101304989) (lf 140753998102576) (lf 15101304989) (lf 15101304989)) (lf 3359067)) (node (node (lf 10478164998020038606860) (lf 117659824472116) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 140750441906360) (lf 9002902895471056437256) (lf 140750441906360) (lf 140750441906360)) (lf 7047274567) (lf 11544059948))) (node (node (node (lf 13355901063) (lf 7896071238244798824472) (lf 13355901063) (lf 13355901063)) (node (lf 26941055082509) (lf 1098963530625744908) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 129753378816036) (lf 114912724082829) (lf 114912724082829)) (lf 16577650871)) (node (node (lf 96217938911371) (lf 6641602572536254922782) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025301) (lf 891803996086911014) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653068487) (lf 1153049058962374692) (lf 135804653068487) (lf 135804653068487)) (lf 3326247)) (node (node (lf 100615985504407) (lf 105564659515436) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564827) (lf 936830095480487944) (lf 1564827) (lf 1564827)) (node (lf 1826975) (lf 8560181070686570725444) (lf 1826975) (lf 1826975)) (lf 3482023)) (node (node (lf 999903581552459918) (lf 109964048269376) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 117111747322053) (lf 9395634188) (lf 117111747322053) (lf 117111747322053)) (lf 15503777959) (lf 864791194952532022)))) (node (node (node (node (lf 1597579) (lf 1597518) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 963882476215320652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 1044913185855242254) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 130307833233612)) (node (node (lf 13490135177) (lf 6641539521041959993372) (lf 13490135177) (lf 13490135177)) (node (lf 61026184060943) (lf 747682760227078164) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322920488879339945998) (lf 13960151096) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 140753998954686)) (node (node (lf 7748434236364146507923) (lf 7822230222052832739358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 1062950677531951160) (lf 135802102669463) (lf 135802102669463)) (node (lf 794649) (lf 114362363183152) (lf 794649) (lf 794649)) (lf 3440955)) (node (node (lf 1677910037) (lf 7822284274044454305838) (lf 1677910037) (lf 1677910037)) (node (lf 4362592303) (lf 7231871349203642138632) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 1071971073811923014) (lf 1892547) (lf 1892547)) (lf 10201096216))) (node (node (node (lf 10000343173) (lf 7895909108658213191704) (lf 10000343173) (lf 10000343173)) (node (lf 11208532105) (lf 129752774959212) (lf 11208532105) (lf 11208532105)) (node (lf 128107132035271) (lf 135249863294996) (lf 128107132035271) (lf 128107132035271)) (lf 202317522337840)) (node (node (lf 42334217805837) (lf 7895990175650529263644) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719405) (lf 11007123492) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 129755660517446) (lf 1744981) (lf 1744981)) (lf 3293449)) (node (node (lf 99516339658901) (lf 7896125284738862252062) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639449) (lf 1107994370387132486) (lf 3825639449) (lf 3825639449)) (node (lf 1728667) (lf 130855843250224) (lf 1728667) (lf 1728667)) (lf 3293511)) (node (node (lf 101165338640520) (lf 100067638165556) (lf 101165338640520) (lf 101165338640520)) (node (lf 11806208975238779568176) (lf 7305793433487435923464) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 1153051262549065832) (lf 15906709733) (lf 15906709733)) (lf 10940039198))) (node (node (node (lf 4764852231) (lf 6715425574329711493144) (lf 4764852231) (lf 4764852231)) (node (lf 11745468587) (lf 10403020812) (lf 11745468587) (lf 11745468587)) (node (lf 1053954476615417994) (lf 140747555078166) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 134706416615604)) (node (node (lf 112711552966797) (lf 109961632350236) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864341) (lf 2097307) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 130857722298476) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3473695)) (node (node (lf 30238650343447) (lf 7527082324569524437036) (lf 30238650343447) (lf 30238650343447)) (node (lf 516147) (lf 140753327317100) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 936857586492817464) (lf 1826911) (lf 1826911)) (lf 3539291)) (node (node (lf 990878240020267148) (lf 864791189248278582) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 680003) (lf 1071971069651173384) (lf 680003) (lf 680003)) (lf 7986798663) (lf 819750800632234030))) (node (node (node (lf 1188963496369373188) (lf 7896107267041817853976) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 90671650296583557193433100) (lf 698140415144149006) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323589) (lf 107763280150566) (lf 130306155323589) (lf 130306155323589)) (lf 7986913337)) (node (node (lf 14026924173) (lf 7527046288075924013086) (lf 14026924173) (lf 14026924173)) (node (lf 9002857885867424759972) (lf 1071947981182058534) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999917328870719638) (lf 891803990382477350) (lf 999917328870719638) (lf 999917328870719638)) (lf 3522861)) (node (node (lf 118209782161559) (lf 918828887218683948) (lf 118209782161559) (lf 118209782161559)) (node (lf 855787295240175770) (lf 90169080578056) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 141302345474257) (lf 1153030369411907652) (lf 141302345474257) (lf 141302345474257)) (lf 3219847)) (node (node (lf 1351843) (lf 112163071557696) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 135249326424076) (lf 117111747289221) (lf 117111747289221)) (lf 860233) (lf 900827140743299136))))) (node (node (node (node (node (lf 1106053) (lf 13423108168) (lf 1106053) (lf 1106053)) (node (lf 10773132750418740527108) (lf 116561118134336) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670172895966150788) (lf 936857583540027404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040960235)) (node (node (lf 1188989885655097348) (lf 954846689524039704) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 130304812884133) (lf 882790748645785614) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 17181229094) (lf 130305886822541) (lf 130305886822541)) (lf 7852597305)) (node (node (lf 114358739894408) (lf 94568603549726) (lf 114358739894408) (lf 114358739894408)) (node (lf 1499191) (lf 108862053597232) (lf 1499191) (lf 1499191)) (node (lf 712789) (lf 936856485773213734) (lf 712789) (lf 712789)) (lf 3522863)) (node (node (lf 118208171532423) (lf 11543363628) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074925) (lf 13959757832) (lf 4094074925) (lf 4094074925)) (node (lf 140752589652176) (lf 1107999870696734788) (lf 140752589652176) (lf 140752589652176)) (lf 819738699561877528))) (node (node (node (lf 872488965) (lf 14362632278) (lf 872488965) (lf 872488965)) (node (lf 10847144912192639614982) (lf 963886874261880910) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 1153049057485979662) (lf 40136939708425) (lf 40136939708425)) (lf 1957999)) (node (node (lf 9597722763) (lf 6420241642551826022428) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 114359612375060) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123159329734856) (lf 17181376568) (lf 123159329734856) (lf 123159329734856)) (lf 3162371)) (node (node (lf 46731190542357) (lf 100066161770526) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 114362363895876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778315) (lf 1107993268392067120) (lf 778315) (lf 778315)) (lf 3473729)) (node (node (lf 1677893641) (lf 7896125293534955274286) (lf 1677893641) (lf 1677893641)) (node (lf 12953575607) (lf 891787497708060680) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 8781695123058330501190) (lf 1990851) (lf 1990851)) (lf 918841536836894748))) (node (node (node (lf 13221601413) (lf 7526983234382605828120) (lf 13221601413) (lf 13221601413)) (node (lf 12416491657) (lf 828747552714588168) (lf 12416491657) (lf 12416491657)) (node (lf 128106595131529) (lf 9003056024455457079316) (lf 128106595131529) (lf 128106595131529)) (lf 16577880275)) (node (node (lf 95118293049483) (lf 98966515908636) (lf 95118293049483) (lf 95118293049483)) (node (lf 3691421747) (lf 13154345028) (lf 3691421747) (lf 3691421747)) (node (lf 7852433429) (lf 15570960488) (lf 7852433429) (lf 7852433429)) (lf 3162383)) (node (node (lf 99516339626117) (lf 116558836432926) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526455) (lf 130855843618926) (lf 12953526455) (lf 12953526455)) (node (lf 6510321741) (lf 1071984262045827120) (lf 6510321741) (lf 6510321741)) (lf 3539277)) (node (node (lf 221203) (lf 8265006135112823734324) (lf 221203) (lf 221203)) (node (lf 1441187618913452080) (lf 9002893888271801679880) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906676933) (lf 1153052362329145452) (lf 15906676933) (lf 15906676933)) (lf 810742501865848876))) (node (node (node (lf 10134560903) (lf 7527091320773662916632) (lf 10134560903) (lf 10134560903)) (node (lf 15771984011) (lf 882790748511567884) (lf 15771984011) (lf 15771984011)) (node (lf 12249124504285601153092) (lf 8781713111068560949270) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 2023543)) (node (node (lf 9961448981879698046982) (lf 963856087936253980) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93091568025198314593337364) (lf 1044925283906158628) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7986667591) (lf 17181818990) (lf 7986667591) (lf 7986667591)) (lf 3227941)) (node (node (lf 30238650327047) (lf 8264961094718503436332) (lf 30238650327047) (lf 30238650327047)) (node (lf 94905178124558540946620442) (lf 630578717843881992) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 8707908139066776682552) (lf 6376054815) (lf 6376054815)) (lf 3490145)) (node (node (lf 10551960982613777399830) (lf 12214452278) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 8781695088973470040072) (lf 1613893) (lf 1613893)) (lf 15638257863) (lf 11678277678)))) (node (node (node (node (lf 1597573) (lf 13691543628) (lf 1597573) (lf 1597573)) (node (lf 12148121765) (lf 112163608428616) (lf 12148121765) (lf 12148121765)) (node (lf 98530627489893313900199942) (lf 9529851918) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040943787)) (node (node (lf 110511187370119) (lf 8265096191712208519192) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062944631225090188) (lf 1062934733740933134) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 1703984) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1007723)) (node (node (lf 82814444134824463330082835) (lf 783713201815928862) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424633159703) (lf 129752774836272) (lf 65424633159703) (lf 65424633159703)) (node (lf 712729) (lf 9003074048749571244070) (lf 712729) (lf 712729)) (lf 3506485)) (node (node (lf 7895918115861830975622) (lf 123156845821996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559213) (lf 134149546344456) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 8781713136357328388164) (lf 1892581) (lf 1892581)) (lf 83568118751256))) (node (node (node (lf 1409392645) (lf 15033720928) (lf 1409392645) (lf 1409392645)) (node (lf 12282290311) (lf 8265105231896812109908) (lf 12282290311) (lf 12282290311)) (node (lf 7047028805) (lf 9932505108) (lf 7047028805) (lf 7047028805)) (lf 131407344877742)) (node (node (lf 13624270987) (lf 774704903049543708) (lf 13624270987) (lf 13624270987)) (node (lf 855780147877691534) (lf 747682760361295894) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 129755526299716) (lf 14430150867) (lf 14430150867)) (lf 3293443)) (node (node (lf 86321931657363) (lf 7896071241543333707806) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772813337) (lf 1098986071620747332) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810643) (lf 1062958370958917680) (lf 1810643) (lf 1810643)) (lf 3178821)) (node (node (lf 101715094462613) (lf 7896161322331974303790) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819292335) (lf 1071931485487235080) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 1062977069367787624) (lf 7047258181) (lf 7047258181)) (lf 13087506460))) (node (node (node (lf 7231862348606289805445) (lf 8264852997332330070040) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101166211170440) (lf 1062934733338279944) (lf 101166211170440) (lf 101166211170440)) (node (lf 1044945627757707400) (lf 108861718052886) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2007157)) (node (node (lf 13758472325) (lf 100066027552796) (lf 13758472325) (lf 13758472325)) (node (lf 12282388627) (lf 1704059) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 16510484598) (lf 117112149942421) (lf 117112149942421)) (lf 3391773)) (node (node (lf 6641530511650192507012) (lf 6715398563727063498796) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288703129) (lf 1071984265065775208) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241755165) (lf 140753326932016) (lf 6241755165) (lf 6241755165)) (lf 3490127)) (node (node (lf 1269899) (lf 112162266251316) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151800) (lf 8560181037701221892104) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15369543845) (lf 918841537910636588))) (node (node (node (lf 11208351879) (lf 7527136356769936703512) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131661) (lf 1044920335097200652) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124504285601103884) (lf 107763145932836) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16577880247)) (node (node (lf 10671480967) (lf 117658213859356) (lf 10671480967) (lf 10671480967)) (node (lf 134702859493557) (lf 1107975678689460260) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426780905495) (lf 140748494602276) (lf 65426780905495) (lf 65426780905495)) (lf 3211559)) (node (node (lf 100615582834835) (lf 7822284272944942678060) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548443) (lf 8707502788712033533960) (lf 1548443) (lf 1548443)) (node (lf 15101321375) (lf 1153052358839484472) (lf 15101321375) (lf 15101321375)) (lf 3342691)) (node (node (lf 855771350710796430) (lf 123157516910646) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681079912863791333380) (lf 1153051256106614792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911015) (lf 900827139937992756)))) (node (node (node (node (lf 1597575) (lf 117660831105102) (lf 1597575) (lf 1597575)) (node (lf 15369412773) (lf 8265105225299742343240) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575462789314) (lf 135249460641806) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7315497005)) (node (node (lf 10268778629) (lf 123155503644696) (lf 10268778629) (lf 10268778629)) (node (lf 1433647) (lf 140747891392526) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339946054) (lf 16509747248) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 16577847519)) (node (node (lf 12013723795) (lf 6715425577628246376478) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 891813891691561016) (lf 101717107957911) (lf 101717107957911)) (node (lf 5704851481) (lf 1062950674377408560) (lf 5704851481) (lf 5704851481)) (lf 3473719)) (node (node (lf 7896026205551422750854) (lf 7527091332868290822190) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12684992669) (lf 8707601867903835865096) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 1153055658179723332) (lf 1876131) (lf 1876131)) (lf 1008913529116033048))) (node (node (node (lf 4630683653) (lf 6715317487938654404632) (lf 4630683653) (lf 4630683653)) (node (lf 127005338427527) (lf 90170356359204) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912455614661) (lf 13959856148) (lf 114912455614661) (lf 114912455614661)) (lf 7315726385)) (node (node (lf 42333143932939) (lf 7379481341585722294300) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071961176664227982) (lf 1071941933532561430) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 17181474884) (lf 14430134419) (lf 14430134419)) (lf 3383707)) (node (node (lf 117108525670547) (lf 109961766567966) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825655833) (lf 1062958374113345606) (lf 3825655833) (lf 3825655833)) (node (lf 1827019) (lf 140750776483888) (lf 1827019) (lf 1827019)) (lf 3162439)) (node (node (lf 84122707067016) (lf 7084369478396991160372) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564847) (lf 936849886690082824) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 140753327751276) (lf 7852564549) (lf 7852564549)) (lf 819744752982736926))) (node (node (node (lf 2617319431) (lf 94568200896536) (lf 2617319431) (lf 2617319431)) (node (lf 127555698196616) (lf 698136016963354636) (lf 127555698196616) (lf 127555698196616)) (node (lf 15772262603) (lf 135249997512726) (lf 15772262603) (lf 15772262603)) (lf 134706483601589)) (node (node (lf 95118293049477) (lf 105563585773596) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 16509747227) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 134155988795496) (lf 134704470204565) (lf 134704470204565)) (lf 3359007)) (node (node (lf 7822230220957683957892) (lf 8264925065921484406828) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516157) (lf 1071986464089030764) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 936856486981173304) (lf 14832804045) (lf 14832804045)) (lf 3391835)) (node (node (lf 85837127663780156267462668) (lf 123157382692916) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 565315) (lf 1153030365385375752) (lf 565315) (lf 565315)) (lf 7047274535) (lf 11543273516))) (node (node (node (lf 13356032135) (lf 105563317338136) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416805) (lf 1107970729880502284) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 135250937036836) (lf 130305886871749) (lf 130305886871749)) (lf 1112522164304265398)) (node (node (lf 96217938911367) (lf 6715389548831227346974) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460757) (lf 114360350629926) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804653068439) (lf 9003074047650059616292) (lf 135804653068439) (lf 135804653068439)) (lf 3375405)) (node (node (lf 118208171548823) (lf 7527172396562072010796) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466539) (lf 82472499068936) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 8707755023276515573828) (lf 1843297) (lf 1843297)) (lf 3252619)) (node (node (lf 8191210140077751713934) (lf 918839882334961728) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 108861046964236) (lf 112713432342661) (lf 112713432342661)) (lf 1908841) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 963886881576763476) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 7896161338824648720460) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 936849887092736014) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 130307833233580)) (node (node (lf 1646729) (lf 711654508266242076) (lf 1646729) (lf 1646729)) (node (lf 25841409253391) (lf 85222083657748) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709085556937) (lf 127555697705016) (lf 123709085556937) (lf 123709085556937)) (lf 140753462083774)) (node (node (lf 1220629) (lf 7896017198347805163550) (lf 1220629) (lf 1220629)) (node (lf 135801968418967) (lf 1062950675384467512) (lf 135801968418967) (lf 135801968418967)) (node (lf 598041) (lf 1044942872669356080) (lf 598041) (lf 598041)) (lf 3350935)) (node (node (lf 31337759301641) (lf 8265006131814288850990) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592287) (lf 936839991085285384) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 1098992671576195142) (lf 1892515) (lf 1892515)) (lf 13087473688))) (node (node (node (lf 11074084997) (lf 85772107743256) (lf 11074084997) (lf 11074084997)) (node (lf 15637733541) (lf 130852286586990) (lf 15637733541) (lf 15637733541)) (node (lf 114912455614601) (lf 17181081620) (lf 114912455614601) (lf 114912455614601)) (lf 202317388120112)) (node (node (lf 9887797121270128132100) (lf 95667980976156) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362477615) (lf 11141341222) (lf 4362477615) (lf 4362477615)) (node (lf 5704933445) (lf 130855172161606) (lf 5704933445) (lf 5704933445)) (lf 3326217)) (node (node (lf 117108525703317) (lf 112160789856286) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362543129) (lf 140750777180230) (lf 4362543129) (lf 4362543129)) (node (lf 1663131) (lf 134154378182704) (lf 1663131) (lf 1663131)) (lf 3342663)) (node (node (lf 101165338624136) (lf 7379562419573154644020) (lf 101165338624136) (lf 101165338624136)) (node (lf 11806208975238779568176) (lf 936856483759947784) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 9076897090125446414440) (lf 16443580645) (lf 16443580645)) (lf 10603749406))) (node (node (node (lf 2617434119) (lf 7084360455804573614104) (lf 2617434119) (lf 2617434119)) (node (lf 11611234443) (lf 738675560435449868) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 8560117995003019984918) (lf 1679437) (lf 1679437)) (lf 134706416484532)) (node (node (lf 7527046286980775231620) (lf 918820091125661724) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325524299813) (lf 747687708499165220) (lf 64325524299813) (lf 64325524299813)) (node (lf 1098995421161226388) (lf 134156257230956) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3490079)) (node (node (lf 47830836387863) (lf 7822230229749414133804) (lf 47830836387863) (lf 47830836387863)) (node (lf 516139) (lf 1099009161364930670) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 8560181064089500958776) (lf 6510338135) (lf 6510338135)) (lf 3318163)) (node (node (lf 990895282651873428) (lf 8265006136212335362102) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1614019) (lf 1098992667415445512) (lf 1614019) (lf 1614019)) (lf 7986798631) (lf 864786796906020910))) (node (node (node (lf 9740205143286557491204) (lf 8265042148516679974936) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90673421238059478307651620) (lf 10403037198) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 13960003622) (lf 114912724033677) (lf 114912724033677)) (lf 974953)) (node (node (lf 14026924169) (lf 774706002561171486) (lf 14026924169) (lf 14026924169)) (node (lf 9002857885867424759956) (lf 1098969578946330662) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951382) (lf 1044926379994775590) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3359023)) (node (node (lf 100615985488019) (lf 7822338316140471222316) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548349) (lf 9127198728) (lf 1548349) (lf 1548349)) (node (lf 123709958095056) (lf 1044949475913433156) (lf 123709958095056) (lf 123709958095056)) (lf 3416479)) (node (node (lf 1368227) (lf 954868679756595264) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 882782497342357516) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638257865) (lf 12886237248))))))
set_option maxRecDepth 524288 in
private def p24214 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cee1858f1889c70eb46f1444187c2179c220841a89bf137c29784e2880b0f7c20246c99e0e104a074c0e90d921cea7a0c55903b93cfe2c8862e9e6b0f7c0238f3485d70bb4175837c861b07ec1864f3d85ea054a79dc59d0b3e008a79cc3d9061e13bc78c8f079e0e1cf279bc3e10b7a011c21c8f35890e100a793c5c11e4d3cce27885409e6315c434f4f2f80b21772796c64506f93cae00c80de9e5307ec02b830d8bbe0c32043c6070c4102161db837c8003021400080869e4f10e43014f2587ae00b41f84f238c0e18ba73ac1af1ce93c06780861c9e431b3c36c4eb784ca0df2398ceb70e613c7e0ec81569e3b00b428144d589aa196a78dc1fb0bbe0c3c1134f1983f617841134f17877215d434e4f1585320892789c29701f13c4639e8f07044917761ec85dd09ce104a787c3b91e1b15d42374f0b9c5a1ce2784c6770bd60562783c75f0de53c1614d82249e07187c780c5a10cb5140e1eb85b709860fc2280c5010a6a140a77fc0771ca13bf625784fe9df719042e585aa9df313141f84df187be37c2779c30f1de513be2ee84ef08251af63af86bc9de707ec7794777875a0d3a364c7770d913bde005800703193bd60fd82251d76020a779c5d700be089a20bc3e1082d0c16038841a86030c141b583009de31544777c56b0afd3bb60bb857309fd3bae09f855909b93ba622185c10c053b9e1c0838312c130c629683b30d3906560d581a7186106460ca801303213b966758c7905c230fa332c111029d197e2a8857e8c4b19942c9865e8c4718942c886228df71dd437d4ee38caa281a37ec72d0df93b8612d82a89dbf173c10e44cf899e150276ec6410cb93b6e32085cb0cb907d61b783690ade07d211cc3b1076a08e276cc56d0afd3b5e1d783229dab16a40114ecd8222063a69ec6291849082e0fc803104f6082a0f9c1cb0756378c0f98d3b8222055269ccd3b1a7a18c469c4137826e3b32769c5f304713b4635185849d9f0f7c2a88553080d38fe1c783ad07a1161e71f81f28b0b161c29685848e2b1de438a4ecd8ab20f120f0c1c903c13b2e2b7857e9d93080412f80229d6701647594e9d9bc63a72186c30d044d3b1e1d483cc9d8b0a5c3174ec38bc210461ec84109ae31a143458d709d830f6403184129d7f0dbc1bd828a9d7b07fc2f785aa9d771bb435c4eb981021b963728eb78efa1aea75ac6930a813ace1ec84111d63020439bc7370ef61ae2757c2bf191d3ab61ce83be9d570e741e043ef87ae0fba754c77b0e6d3a9e299853f09113a960fc820a9d470abc3174ea1845618ba74fc5e30c053a761a9814e9d371b0c3734e998c5e09741be4e978222054274ac3b908dd3a4e0bb857303ed3a462ba83b90d3d37de1d88df69d1f155c1fa84889d1b15c433a869c9d1707141d1815d03cd3a260e283a501ca07a2743c57907863a163b387690e5111be0e581f282b315b40ac446b84ba0ad21eac46b0a4611ba0acc6a3075a1a7a0a9c153001605621e9c3d506d20f4a356c04b08011aae00286ad0d553a0e306845c883f01d41f084f90be2107a740c3b70d4139fe2e083fe9cfb16c41054e7b87661a6a268c4cd09a2150273cc2d106f939de02581549ceb04440c94e73886e397a738c3df03fa01340114e6f895e1502736c4391cc139ae2e38485080d39a654885409ccf173c02684028e671d7c3994e658efa1b92731c43d1cc3179c72f46eb82260df2358c6b10dd502c60e780b088330f8420c4e5f87c2106a72ec5ed1cb717d41584e5187c2394272cc21100451ad637085790d6a1daa723c019032d1b5e72386d69caf126472ac6b30db9394e11c85ef0be61a82728c5f50835393e0ff82389c9b045c0c64e4b8222063224fc49f0afd37662aa8dd89c930e5c0ef47498ac2152424c85790e92391e3c087609c8b052409b80229c8704cc0a1802283bf15640ef4e418aae136a71fc11706f938f61f0841e9c770d4c70b4e3987c217d420f4e2b839238aa71bc1ff0bea08e271ac39107a11b0e3bb86c29c671bdc718c7810e9138be320865a9c5b1df4398474d8d9e1d8a359c6b30e991be63bf86f89c57156c1c881e09c531ccc3af86e89c4f0e3c7094ddb8ab6376a712c70d0ef21b42711c6070c3d3886669863319a9387e12e82b09c3b17943014e1b8b7e19742cd86029c331a143448c9e9947328c3458cd68ee71acc3b94e17871e0f326f0c35307990d3e1a78de09c2b0804101837c9c2709741484e118e460f026fdc39b1bf5383e39186cf8efe1b3a706c20f07260a2a705c38312f51c2e3bf870a9c130f8c1f285409c0f0b1c1734e0587fa008a701c2c91bfd38061c288dc9bff09741c9837c9bfb0e5409e83c48dff07840ee839502a91ade39086b70dfe1c441548363062937ee16383149bf30d2c0de4df7839605d40f94df58bc637ce2df86029be3172c202476d8dc61bb63bd86ec8e571ad439547078d6a1c1a354c6a90eda1632381c7750e0537be3c086fe9bdb04440114deb839607d26f4c4af09b9379e3908de58f021b5a36fc7690dbd378e1a68de1871a0f326efc393051937761af82809bb7072406e8dd9872e07826ebc5610af1077e0e4813f03bd0f1e2d08599039607cc0bb81750ced0f160e481de86af0f1c1ab83c49bab070c2a4838503a5374e0e28563073e079a6e8c0a1037d373e15f86290c79) (q (ReplayFast.packedGroup 6 0x40fe1d686a307a13d0e0ac8551206e0eb42b6869d1e133c242f58f42a07b052c1e2503b87520f4281cc3a9056940de2b58580a06b0e1c2a580bd206704b40eb503181e61e02817c5510b0140b61a983d2a0571a8c1d68e348e0f1c1c3a850298e8a1b4a813c5f10835409622e8540a04703440f050218516407e130861ca03b012c70c501b84520aba80cc55503c1405e03a84188e6f015c21585e101061cdc20950158b763f1a809c05300f940460d28fc5201f1b940004ded80da37b2806c5e10449402e75c8fc6a0131af4000500782260b52802c06f1d993d360368f4d032d400e0158eb91fe1400676682ad031203e27d4cfa90d753ffe2b6869c9ec301c47b44ef980523d843988ef89ffb011408645b7899216da150c54b093a1acc3aa429f8b6200ac2eb80530d761ae473286ed0eb208343b38ef5044e0b1c1c3829f05421c6437b82809ff73b141124ff98b363d0a103c2d9040d3f8e2e78fe29fef16e4170807d0dca08327fac5731bd53c7e0218f1e9fe7011c2004ff18b623f1a7f7c5cf009a101a7f6c3a7069d3fae0558e828c1f183c1344fe9804e3f9e02980809fcb044417881549fc70134202447188e215027f0c4370ed13f7e2e084430ed137c60258df08ed3011c3b44fdd87e20fbc2a584ab1fb711b43a287549f9317047e44f058bb63c127ecc0771cd93f5e2ed875e9fa70b6c7e94e6180ea39827eac5bb07dd3f2e2f38fca9f9f176c0138fce9fa716e41064fd185920c9a7e7c2a31f9b020475d82249f9710f41824fc98872100a7e3c03104ea3a927e2c03705b208327e1c05f0616089a7e0c52d09fd3efe1c98e129f7b05c408e4fbb8a6a15fa358c7350d6208327dcc4c507e13ede2178fb48e7f1cfc2094fb58b763a9471483f09f670e3c1e68fb186e60a427d7ce65041911060358440892304f41ca855b07890f2635283c90d41122e245853109213b3615685ef1c9d0a5608882951d9938e625c8649023901860308e389f5b0d241e640e9874e0f3a02ec05d1e8a0a740744fab85920bea7d4ce2d07dd099613285aa9f4f135c2034fa58b321872054c60f015209a27d1c3ab07a13e862f18f229f3f0ecc1be4f9d86da07827cdc31703253e6617a84d89f2f17b471e4f958aa2136a7c9c3b91f2315d46f5475d8c0e1d727c7c139023916de2db83f09f1b0da41944f8b80823e262e084029f0f14dc2c14f8587220f127c1c2cb02393e062ad81dc9eff3c2c2094f758aea07c27b6c6e10a553d762b781f09be3135c6f84f3980d61062788c45901613c1e57285408d5f1abc379487d8a12147443e4efb80b63d7277ac5d7044939f67838f189ca716f43014e198b8e100a6fdc3af0649328e06080228f0315bc6f5477f8d460f4a3bec55503b91cfe39f86f5044910762fa841c8ef7015c77a46ff83921bfa3bcc5d91e211b2603186c88eeb07fc729476f9c32328a3b4c3df1ee91d9e0298f5c8ebf015c78a475d87be3bea3adc0631e7113be1ec84ee8e77018c39d475983f239f20e9c1c303a507a60e281e8841307e4104420783f2081a106c1f9041907560e181d483af070c0eb43ed87ae0fb21f9c3d707e51d5e1968dfa83d707140f541e7838a079a0f2c1c503c908860fd822088270f64209422583f60892111c1fb0445103e1ec840e8e5b10bc7b6410f8e5a043a370c72d0dc11b5639686d48e371da438d47538ed21d9a3a7c7690ea51c7e3b4874e8d7f1c7c35f46af8ebe1aba39ec75f0e791b163af86c48e8b1dd43a2470d8ef21c32365c77f0d951a9e3bf86a68e871dfc3a1471d8f021c72388c7810e211b063be86c0800b1dec002458d8ede1632295c75d0a551d563ac852a8e3b1d54295471b8eb614aa365c7570a550d9e38e83668d4f1c6c1b3410f8d96043a002c6a700091abe35780049e0717147814f7d8b42187a7a0c1c91e813dee2f684169e8b01747a24f798aaa3b2a78cc0631e313cbe2158f2e860b0f84182423983fe08e276fc1fd1dbd082e2da820a9d87018c7614e9383963a4a741c3e31d053a262b48e888d5b0f7c3564f778752385a735c3df1cd539fe1ef8e7e9bb307246ec411d839a0472134c20104d111761f1845c83b707240ed41dd839207720f1c1c903c508760fe821c88030f7c200440787be101a20ec3e108390b5610182d489770f9425d41f1839607c20fbc1cb03ed07be0e581ee88070f7c20143ff87be0ffa7a8c5f11ea13a361d98e8c9c6f01dc71b4e6787be399a7bac47f08053dce25784fa9ee305b4011429581d6008a147c28f06da0a527b7c43b1cbd3be62178ef89edb00dc77c4f6b80d63da62f68e5e9e6b171c79a4e03875e380a37ac71f0de93d7e22c848c9df30f5c2d78ef8877b383c1de4e3987b23d7a269c0771c71133e26984ce9ecf07ec15182249ecb171430e43f187ae0fc2113c1fb044d3c460fd8f4505463c42769c07303fe0c847694f638b8a38ba7b0c029034e020a7afc4e908253c160fd8f049ebb175c78a4f5b80e238f27acc6090a813d5e303861c9eab3aec03e4f3389ea3cca7a9c5e70842397a7a8c3e100ea13e420e4f4f8bce106e1f0806b08351b1e3bd86c69e9b006407c4f4b8bd2180a38cc7810e320d9a793c5e71e4d3c560fd8f148d9313a43644f498c5e168433b4f478b7a021a7a2c5d9092a10427a1c5a10c5d1b261ec85e10d92) (ReplayFast.packedGroup 6 0x72445685330a7a04b426d897e85bb14cc29f848f1302119458a8b2f15460b744b047c584f20dbc1bd82910f8a178c29f853318e62604774848e8f971cc404047c58bc611945718ee918e51e8e20887a30f6b073c0e587b3855a03e23d1c07b0205132626482e112bd1c2673287088f430c6477b46818f8a040a208c63315a90bce0e681cf05e610440fe8e71100a008c3e9868104f22aa2340c5330a7e123c1bd81c906ea29c45ab868105622bec14d87e3017a1e8a340c23f0c6a2d32208c2f306de0dec14881cd06ea073c3d98681149e1ed420882b103fe008c3d087cb155318cc53947cb88ca2c3a3d0ca4f03921e845388ae901761f2a208ca4f039a073c86e8aa908222d5c574829b00622bec0ff87cb0045104686e81cf039603e40e681cf0fa207fc01183df08212c3e1ef863316592aa686e81cf039629cc14e80f914ad293e52790db14e11a063d982f306de0dec148853f039a0dd429981cf091e0f7c01181ff05621f143e890dd149e1a045384a4f84ea09e457447d18fa20a7414c8afc8fa314fc29c85330a7a2a0c14d8e688f8b073c0e580f88f670bcc1b7837b052214fc0e683750a66073c0e58b0f14c62c445708a4f04f6123c1ef802303fe0ac457890dd054603e454242f386de0dec148853f039a14cc0e781cb05e62c3c531880515c209ec527848f07be008c0ff859f0f662bc43e2820b160e1b8c2f080630dda089414b80f90fa203945424a4f95c209ec0e681cf0f6a11945848b0507be008c0ff8597149e100a402ca63161e14fc0e68533039e07f47388023091e2c141f084650b6600cc5838aa9100a0fbc04f8735148a1afc8714aa9884a109c586824b14891a065308a5714be0a6413b90dc85e70bcc1b7837b05221a040e681cf0fa609dc13c8a5f03fa008c535827907c229a40e781cd04ee297c7388a6714c22aa403185e101fe29040168427151d2aa62d1859d06f60dd47514a8f839e072c07c82971f9928f675d80808fa70dbc1bd8291039a073c3ea87d900451f3e1c287cd873e0f023dac1cd039e1f343e780228e9729ac2328b268823072c3e987cf0f6a0394543846514ad0bce1b7837b05221a040e681cf14e22bec179802303fa165c2cf8ae90e962cac3e28b37147a10443778e651fe2180c5a64a4f888611141294a3d83fa027c129844316851f1672f843b887610e4129474b95f607f45748a710b3e405437186ed1686104459b8e5f1cc6027c1294411839e072c2f0806308210bce1b7837b05221a0457d8a710c4e073c0e583df07c22cac59b80330bc2018c1798ae904ea16ec752874b0dc50bce57d83e1166e018c2f083df165600cc2ca81cf039608741798b4d0496293c21380810d721d2e37684119e2a08947898a8e85e72bec1f08b3700c617841ef8b2b006628f41bd81c103920dd421285af05e62aa4399873d07e20fbc20884130a96118425585650d961d2c24e80e105320abc3d180bd0f892aa63798efb151e03fc5a142f387be2cac1f08b37084a17dc57d80630066293c12a82f105e602045548b590d7638b42db4681839a073c0ff802321be29c48708ae9047608fc58e8b4d0d022d743488b5aa1c30f7c595803304ea1f2e3e58b4d07be2cac2dd803307c22cdc1228a4f084e43823e5c3e1166e0f7c59584250eb21f2c374809f0d7a293c871c0590101437e299853f07be123c86f82770fb1438602c900aa1bf0f7c86f82790f9e1194571823f0c6e2ca286fca5f047e18dc53750dd839a073c3e287c30045436e13b8a5ea1b302f40ea50d784520d2c12a50d5828a0d440dd50d38a8e02f40ea9029218d43462e385c509b11c9638a8724a19f152482250cd8302061c01150cb895e136a857c2f9215d432613182b4a18f151c83e50c5876215cc0c4846ea187166c2c78660a183114c22685e71c7942fe1d8817503dd42f62b9817703e142ee2b9817708dd42e61d8818503dd42de3a68578a16b14ec29b84fea167182422e50a387060aec85150b186da0da482cc22b20b111c62b88470a15f173410e50ad8456093a855c34b045e093a854c4a702150ade2b8869c85670adc1b982b2a14f04fc7a0508d872a4232852c09b04ad428e12d828093730cec19a89b8a14304fc26d509f8b86087284ec3b70d3d426e1c182c1077d42662aa8dfca12f034c0ee50958caa2852849d005021537861d48de0a1230af412d8617017a0a02847c25b01ca0aa2172c70d05c9423609e81daa1170394383c2a90e0e1272844c3a9069d421e17a865c8c8f191c25d426d84da0b8a842c31900e6392a841c2a90dbe1c1281bc551206d0d8e1b182e4a1030db41b4836b04520ac434883249c57034c715507f84b60af4140507d88aa11b283dc351037d41e62b58582a0ef19ac18a4235846a3b5a7d6c3a71f5941d61a383cca0e30e3c8385073841e0b2c17d5071875a0f32837c4a30aa615fa835c0cd20d541b612e83b7056941ae0618022a0d3083c12750678cd61d5a832c0d50219418e0ad81b6a0c31c5436d505f8b96100a82bc39720ad417607e8ed8a0b712cc08e505981e20aba82bc555204541562b480e503d5414e1c783ad1bc1414625784fca09f03440ed504d88aa1272825c2f50c4941262b78df6a0630ed481850478be2105a81fc38f207d411609281d2a08716f430e85990c05410618183770519))) (q (ReplayFast.packedGroup 6 0x1694090448d8b8e0104222848c861b0c345624a4d9c520fba398c63514e51a0629f85390a6614f453482751e0d0bd656f8299150104861458620820f0dec1ba81cf03961a0409082f5056203e408342f58d0229345298b3300b22c3c5608a6b05ea2d040e681cf03fe1cc4639827504862c645748a9500460f7c593842715392a5602c8a950096109c5934ae996322a9c574820785e6081a54ac2750102402c35d85bb1cca2c9c1038aee8e631a0417a823f1681048654a80030c0e0bd43408a531682178c3178a4d16660164587837b06ea1cc4157812115ed1cc600182f50d022d041bd836f0e6208fc14547318b7a3d1c3988ea6952b1a0417a8b410006108454a4b0f839a073c52f8e7114812bfe2de8f5695f716f4711473187be178c0e681cf03fe008c1fb860287db1cc41f64a538d020bd45a0853f0d0214cc73684890006294c1bd836f047e0a2c3114a5394a61a045264ab981023aec7824a5394a61a045354a5394a63d4c55c4aef80962a9a574caa7034a2c6255dc0571eaa3c1255ccac10d02294c00185bd07c214fc1bd81cd06de14cc0e78ab909122aec3038621051607f472c4abb804e2bdc02b80810d721bb47828b46957339b4529468185ea1a045684aa98bca1a82550ca6115fa2bd402e8a8294cf3a146eb46818d02040a520c027005a299a340c36f06f61a041458a41039e0dec1ba81cb01f208fc15846819482000c55084a10b7a0dec1ba86811e960ac24cdc9510582266a550c62300052a762dd900a95273a6c05f4a41800629045498a52952f10ac2188b2494bf00ac0138a5e952716f45498086952b16f474f4a938bc62956250860294a70bd45684a51809242ba520c2f514822b42525c0591d623cba524c69116a92906001836f06f60a2c2e486070bc6180c250861c85eb000c1bd81cd06de073c17a8a4114a22924738828b07cd29262108f69086a292c2128a4894a3293417a8a41084210b45998f61020d293e5268433164d29065208ac0948f18d459644ab86f60dd40e781cb01f2396c18244618d7601f2150c4ab08c20a82520c63515a9257607c81028f8b18d459c43e78b8e0f9a2e8ce5104a50176052849500b90c6e2e4861c85eb2b04001837b039a0dbc0e782f5063629242e38e71051618d47118a5087cf11f4043431b9582000c1bd81cd06de073c34586850cfe0f9c738828b0f8a174453a8b2115da400c31a805700a62d7c57f8a9306363b323e2ca7715de400c31a805700a62d8458087b5152917467b185c707be07340e7861f0c46169470243e78a6614f458a8b2f0ba22cc217ac00307ce1a2c342867f05ea14cc29e8a4714a629542e8c5c51ec6190484384da85eb000c560867f0d1600b44ae82f50e5e3aa431a85d1149e1f14520805912ee143c0414a7194e217bc2f58b0094e32d842f98afc8f8b1f142f685f116c1293e02b80808ba32b04001895d0c6a19fc2e885d50bae1f14520cb39167a1a4459f495d8cfe18d435d8e2d0b5e25724bfca970d222a524bbc05908251f1629c853d039e38f43e28b0109fe2d8453b90011fd22a523e2c41f12ee1a443e28ab692ef1f1455d42f5805a16bc1f3872d07e2140c25e8ac3000202040cc82f500ae072457f8f3d15390bd60408059000206840cc81cd039e07fc11d82f5154a013c4bb42f58392072c842815305ea2ae24bbc3e1004525760168f1d07de0fc422f84bd12ba2d7c5b1869116c925762e28f631eae2d8242ac6071d7920161ef83e1089d1f8e0e681c90a6614f40a88f99029d1f4e2e3848c8f8b068400047b384320a2a3a5c1cd039e169c76a448d88fa100a208c1ab01050de60e681cf1e750bce372807c85bb403c105400395822b4c179836f06f60a44208800306f2025429e8533008200f426d853f091e0b7413c874b08ca25fc262848d1ed22a923a5c0411589132605280be891b14fc29983e70846123c4bb43798006290a186cac9084a2b4216ec53f06de14cc1bc8a41008200fc01e848f149e18dc53782dd061a1d2c04b824d10aa299417d833d12b90c362f184491be50b7652c8a5f14ce0dbc29983790a7a29d418184e10991000e0018a5c824317845474003800618dc568400384f21044179802506de0dec148853f039214cc1bc82dd040a07e42da8fc70dc61ba435e830d0f66123400183d900b2402c03e8427164e2d240258303154e0b84454895d016e04840024003861a01ec01280030842041c7b087c4800716d47e386e90d7a1b9c361827920163fa400180bf0e962a2c59984391ec11ece16e85b51f8e1ba435e841105e600940e781cb1cc61f4c8058fe900b2015c54487b315e91f4e186842b0f8b0dbc13c837b05222cec102836f0a660de429e8431164a012c1818aa509ba0b84263895e861b16d47e386e70d8609e4012830d017e000c80584211be91e8e2158b32861b16d4012830d00961e8c21084430872402c02c8b328f4716d47e386e90d7a198455381a70002404c2158a8b1ec22cca330c5e31dd10c3623285bf0b6a178c3a58603084210f4805805916490b76208827905e600941b7837b052214fc0e685330a7a073c3d187c51ce201242e182150492123c16e87d308ca2c545798aa3034a015c03e86b90dda0c34598864109b619823e9c5e312ba37cc21087d3153a2a8c55080570b660cf47d4807c8fa7) (q (ReplayFast.packedGroup 6 0x14fc29c85330a7a39a407e8b4684670a24129422595c62a8c2e48289043a0bc412a410780ba041c1128025005a00ac0148ad30392073c1f380df05122b8c54d85c7080e135c561422584662b4c347805901021aec716822508be1a32112c05901021aec7328e2d15a6181c05981c9039e037c13582890eb2089457185c70c391a3e56981c9039e2ccc24180fd01be2a24135828900a62b9404086e50eb108ce5698607019a033c119468d8d020f9a119c0450086011c05981cb04661aec040800100b2015c02a8199164a2a945728af5156216bc80887a1162d08ce5698e6504662a8c57185b1041a188417085c5165d08ce7168ad3044a2a942db8b3b0b8a1882112c5af07ae070402c85d501023acc35c8ea908261b9c346868f146e07e4354410780ba041c11987c501662b4c0e081c9039e01642ea8eb301021aec35c8e2d1cca3aa42098635147e1cc43738b2d044a121c3ac875d84d6037a373c5650b5e1b9c1f74731947e159405981c1008e01145968aeb0b5e3f54373c4551fb9174e1448c7287cf120c2438b2684672b4c012802d005618d4112c1c9039e2cb41128aea820f017456981c9039e041c2e98025005a00ac5828ae1044b121c14480de820f03f4584405d800601740378225020e2bf4578410780060174037822515a629ac11983e7020e009c3988a62820f175c001805101021ae43768ef5020e0a6c58386291d65041e001806f00da041a1f3c00300a22c345378af9169e009c55c422594d62b4c112823387ce10ac3738b34844b01745698607000601b40378a6b00a208941198a6915ea2ac401380810d721bb477a8ef3052e0c2c59e423380060144535805d00de01b45698607044a1d74119869114f11d7601380810d723aa45248aac8eb72c043488b02844b2cd45378af9156a009c2f0875b01022d4c35c8225061508ce5378a5b14c229dc216875a80bb29ac119805d166a2a245838a6915a61b9c7f486b90dda3bec57a800314ae1f12373cb33084210cc5768b2480bb29ac001805100ba10b42ea86e700e61d7401380811d661ae47548a5d00e6292453e4a5d800601cc569849514922adc52bc6070bde3a82524c5d500c125fe303877988fa18723aec5d5085a295c52d8a5d0d723aa403046e78baa10b4001805115a60dec1ba82af0dce009c5318a5714c21d9c3bc86f314e61cf430384130616139c53b46e7800610b4028853f0a7214cc29e80810d721bb43738a8515063c147348a4b12fd1b9e216800300a2020435c8ea90dda0dd41bd82af15a63d143738b110c0e0c2c5258b128dcf10b45698efb1542181c3178a4b14e11a062d783ee80bb000c0288b0d14de2a34013842b01021ae4376805d156a01cc57c85b98bc21d7a02ecb0d151a29bc001842b00ba2d3c028802701021ae475484ef14922d4a119ca6b00060144569837b06ea297c1f380810d7639942dc823304560aba2dccb35160e1a043ac8ae48467000c03d82530466014452f8ad314d60f9c04086b91d5216e43738a810ba6400c39846e79e462b4a2dcc00300f6094c119807300a2297c5698a6b07ce020435c8ea90d76399400a8b0d15ce29bc5468ab5202a402c02e84ef165216e45a78b530eba2d421f3cebf0dce10ac59a843316662c941f387c495032a047a28aea8ba71b9c5838a85161a2c442e984951d6529ae001807b00ee29ac1294aef886e1f4a548cb0d08662c12535c375000601c41bd8077055e01445698a6b06f22c3c5488b11160a2bc45428b0d14c610cc7e74a9195de2c54548863515192c5652e86b90dda2bf43b38fd7169d2bf657c863515f92c3e21b8aec95df2b4c2108aed086a2ace2188b2894d7000c5848a6b086a2d02535c05100ee039e03a807115162acc5358af714ba009c052829901cd29767f48a5c95db11f47334ae995422bc2561c68515d92a7633a8328952b17bc7914a7f81f6000a3f0c1cd039e1f82529c1cd039e168c2d28022861717ac3174225852e1bb411240e781ce1ae2110c299033e0c2c8098ebb0441266e3b68ea48ffb07340e781ff00ee008a363c5bb0072162e75c8ea481cf07ec36386ed044a0884073858b02c600123f7c00701f11f9603780f88f1b2c245a38f0515ed041e59c8ab7020e2bf23a5cde707811b9e586842d160d1b2637d872686f317b4791412188561b22083c1a109d21cda001c107013e000c0838acd091a0dec1b7837502421b9c14582130422083c30c81fd0496091c1bc874b0b560f841e6830d0fde1ff4561809b06721e32373c003020e2b3456081cd039e1b9c0fe85c9007e08f4125821d00460f84246837b06ea03fc53f82af1bc60c3455f829913351b9e0018107159a12345628ac1020e2b340908a5d08be00cc55e8275202a1b9c36184c90fc9293601c85bb149a40523f2c0ff14fd04860838093039a073c09087e18b2a165c01141218006041c1bd81cd06de073c52980230b461f8412581208fc3073c0e68a530046168c0018621039e0734529802307c20de40018107159a1234560837b06de0dd4145823d152a1f845928af3153a0ac459680ff05361f945434a9586f60dd454a83e1166a2be41bd837505622d3c07f829b151a1f9624a87e48fc30f841bd837515d20ac407f87d10fc210943e24ae986f22a761bd8375152b03fc1578f2294a7000c1bd836f03fa) (ReplayFast.packedGroup 6 0xdf2544c39f07362492174c37d05d20a2a543c2cd06f92a162c9858f0ced29d61c98a74950701cc3ba4a818e963a2a53fc047080d29f60328f7494f716dc6ff4a79815a09a253bcf1706163a4253ac28d05d20df2539c57507721a820a5c14b03c529c631685aa94df19bc2d547678ab21d9a535c56703d129a61cf81e894cb1cac1e14a63867e0f02530c15b20ed285e1ca8a1694bf05ac2b381e6842f085c12b4a5d872a0f1252dc20f04ad14f6212853c8443015c1104a598716434a208c0570821292e2158a4a94af10bc77c4a5380723eda527c08d2155292625790a0948f0e248224a4180723ed201bc0371f7128fe08b8f9a90fb146c43e41c780b63c52087c1c7021d1e8e1c587a2947b00e47ea4a3b80c6403251cc4311e3928de1cb9022942f156481e497787561e023fec67f1ae11f4e1c881de890b172424244ef8b9613ba3e8c4471f15107603b841c809b013476f47c5875642ea116c3b70c5a08b470f47b58a8e15e21b1c36304f91e8e2a790d88f43153c1de90d88f1b153c1e08e0f21b11d9e1e281e1014e39123afc22f00ca094a3aec2291dad1d6e068908c8e63034c853472d82ba374a373c3730d630da4146468f872a077a346c56702be079a2eac3af2035174e22a854b0a5517460ba83b1064516de1bb836b041e0a322c4c55b03c112160228289043911de23b84850a8114fe2e288548a7b00b42d785d50a7a020c35d86b91c5a3aa41f8850712ed14f62ea802d0b5e14642878f7f07e108e611c846e83b3010c0ec8f2b1e3d14ce02b8ef489df012c7d344d7888e3d3a24ac0390b760fc2249c51f0a3a143c50b4107839a073c083443d8b8a3c0217ac06d01f1009601282f514850f9e1a9824e85f3019453f42f58116000c0808acc838316ec01c85b705c21ac2073c5e100c61bb47fd405d807216ec752402595a610f402e80e7004a2a5c29c87a281cf01742108ad3004a179c729405d95a600942de80e70382179c02e40e781ce07060e08ac881cf039c21e802515a60f843fe8f3707ce0be42498ac507c21ff40e781cd004607f417a81c9005a020435d8e2d151e16241f7845f01be09ac29e42f585ea2bca249c057157d0be61f0843d0ffa0be402b805315050be61ba83e1087a1ff41bd82af07ce294c073802515a63cdc2f3862f05f10bd60e481cf15be0bd429986c687cf039c0128ad31e6e0f8421e87fd06f60dd40288071055e0be42f38f2285f32c9c3c6802d14790bd656f8af300561f2c7ea40e783822b0421e800300a2005c59987fd01cd070621e8025039a07240e0802700520bd452f8a5904922994249815705f20f9a249c02505ea0704013802914b2290452f824914ca135c1f3c68914e90bd60e0802b157a2b4c21e81c1005a07240e7828907ce037a0e0c059087a009456981c9039e125427781c10a72120c07e80df04d60a2404086b91d522a043638a871e8a2cb20e0c4ef092a016421e802505ea070404086b91d522a2c7a28b46838308fc0ff80b3039a073c037802307be016404086b91d521aec71681c1168e28ec5938c730bb23f542dd8eb3082611542498fdc85eb0bd457b44ef892a2b4c01285bd0c0e187430f848304d60a246398ad3090e120c277453d8d8e2af2277c0590d8e2c9a24ac00315a6009424a853d00da01bc2f1860700b2020435c8ea90dda18bc14b900d155e13bc3ad453d8bc6181c1bd83751d46178c3038ea10005125602c80810d723aa437680031582009429e853f00e612542c485d914e6402c11f8a80892b016404086b91d523acc209849509d22ada24ac49509d229f229fc40915d21f44806453d80b2020435c86ed000601bc56a8f05157d14e622187d28a67117c3ae443d800e000c06680cf0c462b4a17ac057043e020435c86ed0f190a7e2dd8fc4844b179c2de805d887a180a012c07b15a6017401284211e6a2a44112842d0866293c1f38b25053e001c02285d0853f0f8456981c9039e1ff406f8af301fa09ac14485d7150e2b8c3af802b0eda1d62112c02500ba2b4c2108f351565041e0fe804500450096568805d00f62b4c0e481cf020e0f8414f8025005a00ac01487fd07ce089406f85390ba50a7e083805d15a60bd414f85330d1e0a7c56983e707c21ff43da8047008601145438aa315c6014c04081a70d763fdc732853d165d14ce02e810705ea0f8429987fd008e291c582453380ba041c17a8ad30a6614e45a38635161114ce5828af30a7e015c29980808a73171c7f04533960a1f44346429f95a60f9c05981c10392073c003805100ee01c406f86e705122bbc571808114722bcc14f8a8685eb041c02e8ad306f607241ba81cf0a7214cc003805100e20abc373848306f2037c135828901021b1c57082f50d191b9e58486e715ed14ce29c810700ba2b4c299868f8e5a2bdc02b868e8e5b0dec1ba837901fa0aba347c5d70d1d1b9e5458a3d0ecd1a3e569837b06ea0de454782ae8a6714e408383e100ba01ec2998af11612015c347804504a51a3e5698483039a07240e7802301be07f413586c715c114ce29f87d10a66014c040868d8d721bb477a8afc8a7f0384299c6350a6514e602e810707c21ff4022804300ee2b4c29c8a9f15362a9c31a848315561ed453d80530d8e09ac31145398a721aec716872c8a7b1d642e2826b010d14e60d380008a67)))) (q (q (ReplayFast.packedGroup 6 0x14c426c4fb78aae136254dc3ab15353ed62a88de89eb343447ac861c9e433c840f34fa985822c421dfc32d077d3e9e2f3841696770e0459d4fa38712074a29ec0590a7912ae7b084aa9f1f0e147c74b3986962ce255bc133156d12e61c490ce85a70b4c25c4f9f86f6009430a836f05213e6e0158c7286c70e1c1b1429580da0a523d0c38b0f413dfe1c28f7e9f3315243d74f91871607527c7c38b12e93e2e008800701bd3dfe57e81d49e0304c4780468d873e1a327b8c2cd0cae193236bc6d70af129fe3b185788c27121c53f426784ce184a7aac53b0a6213727a9c46519153d3e09e81be9e8f3a141ab4f3b822a0542763c1fd1e7512ce1c68ec682970e540a542cb89660b2a79fc4b3032d1e361c5878c9e7b0e140ea4f3b84020a3279bc54510493cae30a80249e0312dc7804f1f82fa0c8a78ecde716210bf61ca8ac305fe0bf40fe8aa49dab07f476a41e58ac61ad40f24f15842a013a4f9c51b13e53c4e28d8a189e0f033c01142cb85963e3a780c2cb1f793be60c8811c9deb15242a388e29de729cc1dc8f5108dd3bae2a4854511d93b7e04f810a90d7010c4354ed583fe093a766c6cf0f453afe1c990409d7b171c1ff4a7f8b8e29fa168c3b30cde0b4275cc385070622d2759c51d1d651b5e36b81e6953f0e7c54f4eb38a1214444464ea785923e7a751c1b705e206f2750c17709f93a7e2a389fc9d370e540e48a8d9c2a2a341be4c8380d6042a14ec29d0532320a32dc1fd0406196a425c51d0a22212a738c511128d162606985888cb716a42cb865a9cd3158c1cf8e5b8af21b5c0f44e59872a07242d08a79150d21ce28e8872954f1d2c0f449f18a3614444f848738a2221ca320c2ff0c820c061808aa69ca7169c2ce86769ca3156451b4e418026001c0ab4e0f8f46383c5884e298136042a712c07309f92d2632a8b4896a3193c5a841618c4a2d1c6a9415f82c2057a36dc3a30db538162e6865c968f2d1c4eb4a498ab229226fac0830dcb1b94752484f8ab207820b0c161109d2bae1088aea9ae3156426d4c7b81ae04ec0ed4c0f86aa329a5b2c31d06a9045e18f8116836306c42374b638406007c00a818f06512d86128824f0142180a5afc5712139045e08b864896bb0d4410a8097049d192632482d4965b0e8c5964b5b8712153481948a3838607144514ae98ab604ec5744b3982de2ce254dc573153503761cb80dc96b3056c76b4b578ae63bf2173c38105cd2ba606c81dc8e2b2eac2148ba6864b1c2c19246db8db61c545744b5584b60e1c3534b5387223e8a574c2c7065e2ba25a8c11f05cd1c965128617131d0c4e163839b165e1c9418947578eae0cb43928b2e969f0cec1ab4b4d825a30ea18dc28b0c0e0c6a5a4c3890d5e2cc218ac32f06292d1e32a8a329687191432e4b419c4a291a59fc6751df9271e5a08b3f138d2d0619d833113bd0c9608f82e285a30b441924ae184520ebc70f44b989721932538c3a720e91dee0fe81ff04a11abe0968a7081b7084406d828e8ca70f643574367885617843bd42e585ca0d9a328c3b315c1163632886530b192cfe19a89ba960f0ec458346af80c61abc51d4b3d8baa0ddc3ae4b3b86760f0259cc2cf0eb90aae1be80ad855602b259bce911e2e0f1c1854311855e087c1884b358b860a3a599cb210a763a3a598c3890a9a04b40e94b2f87360f0252fc3a314bd1c3636781d28da31b4438682e2965b05ac2b3831520c2079a595c5bf0cb929c671282e6942718ac53845d186a21742447c557091e14ec270487f90fe147c28c8a1290ff223c28a887e9653188c67149498906188a0b0c16102ba2522593c5a10b3219da592c4af16430fd47204b1d8b8a187a58cc5710d412c5e257855707ea136258ac5990c3d06160c2817f0045174616485d0962712bc0c9460f8aae39ba056c0ad0c1d28be28c8a2e8d931b24588c38307850c0617d85cd05fd01161ca8147060201140ed4a6f84b629ba557caaf05010c9e1648326961f19dc5394b09875637aa583c573031207da537c62914dd2c0e29684da9553178c5544b01896e13f257ece0f07812be612e828c80d315340344a7d8a9a0e14034c12703a501960328069055d08d60bc823486470b24191406780ce29f257bc46f00da37aa57acc7b181e0a8c64a465b8cb60bf2579c37705152bc625d854095df1c443664a8b876e2a2a575c0d705150c9e0c4832695d3057418a414b8ab2052a573c39b06660f02572c6a519312b8e3528ca680df15d41dc806e86070ddc1814ae18cea1a8256fc62d1d012a2e316862b15151b2636490a28be70edc31682b10be629ca2e8c2290ba12b562fe863e95a705ec20a850095a314bc29d848e959b05141658ab69587080c5464abf84c20df20f1c1731ee1037606e81e295730ee40708f90956f05b482d4ab5895e3baa559c1cd059637fa492c0f712492ac63528f16955f1bec369471f8e3e1ca2555c5751bed2a9e32d82fe954b04d40a380229547383c1e14aa1873e0cfc3a5868c953f379c0f44a9ba19a11ba54bc607051901be3ba806f1f212a462c78f3e93d70df4130862e84cb0ddc1b6837b04c9213e449816b109d249607a802290d704c4011415f90d627ac0af8924951f1dcc3934a8d8596008a545c3931bfe385416685aa94df3a241d2908283c7156c0f146738ce629ba132ce1504ca) (q (ReplayFast.packedGroup 6 0x1a5c2a4800f023e42dc6ea400f87c620cc00784eb00410f861f188330a121ea21efc3e31066158c34b83e107ca15c427e815b1ba637943b083df1f3215e21efc3e31066103c1ef8a491e6e15e239fc33b1d091cd61c28b2e8d7f2c3c2074697801e200a235c0f3076a11aa310c5730ab9103e20783e31065169e1d9869e8b4715c4828429d81c20a72007c5a3075a38ec00745a38d2e103c419459d990a33941518c168b2b0e3c6f0429d853a2bd2273c0d1051513560ae86d6801f1a5c419800f081f14743cf40218b2a169c1ef87fa803b144440f401797ee31c413d8cbc801f0d4c04d80210d2e20cc2ca800f002e0ea4844807f043a095c2ca859d0c06128420787d910261ebc52c881c802f00842ce8595002e295400e401786a6026c2ce8595002e003c12b8255043a3fb4727401d86a6026c00b800f003a0eb4587807f01be2572010c4d509ce168c210845f004216541f08017001e0f7c00e8cab1972332c3108c73043a027c1a68de309661cfc0854621947a00e439787351d521afc7a28c1301f6438c5c345a390162c0c83044e787be139c24543cf87520f3a26ac5a30b2a188426a473f875603e234bc02102b103a61c680e88abb03cc78f4503873e3ea2273c5a30b2a187a26accc9081f1f6430b881286cf0d4c03f430d8d4a3342073c2c1208d01fe1c883cc80430c3440580210942168c2ce8ec50e7d00861f185a30b3a18bc14b873f094e20cc186859507c2169c1ef83e5210a008403f869309f61e540cc80e719522e14564802d0002382435d8e2d0a06330426a88250d49039e1f1883307ca0f84402807f0d2613ec3ca8199061a0f7c1b3800101ce1ae43cb8cb486cf0f941f084fb1722139c41540e787c620cc1f283e10d2613ec3ca859d0b2a0c342d185a700b200b40408a4b0d761ae456c8e2d01ce38242818c8519d2090c26a81be80ff0f841ef8ced172632dc662802d149500862ce85a30c5e0a5c39f908520ee1a4434b8021033201fc729822907c20f7c5c98cb7198a321c016836680ff0f8c2d1859d0c5e0a5c39f84a7210a201434890770d2e008481681990aba0f841ef84e500fe0ab45c98cb7198a321c016873680ff41dc08180b307ca0f8427e815b09ca0f8c41987a7061a0f7c2bc8c99172632dc66287610ec60164016807f0e6e37943a186b9190e200c754823f1ba6103c63c87b90c16431a010c3e310660f84010801707ca1e443ca508587c620cc1f08021002e0f9484180ff0f2a3e4c2b884fb0f2313f433a818c8e7f16742ca873f0c06331c668867f0d22333a39fc3e119720f8c419830d07be113422580a10f2a09142728c7f0bc2018c39f455d87c620cc2ae85610ac6157c3c85083813a129a83bc0f31f2541d63468de70f9941861f083df195632e42128cc68f4f150c3d381c91c11411e2a483851fb9102e20584969d0b3a141e050459d9a1d8a820c627092d13862ab84e0a07b0ecc2ba846f1e2e0c741e947a78a92151c3d35023875a0df23cac51d0a121e52587c5a30b3a15d41dc8f931bee11bc079862f161d0aae16a82aaa02b39440aa81da8297034c0a54ff581a238326b8c3df07ca35c2797c3b71c3d03a61a080e89d430ee485d4da98ab6425a596c2c7066219ac596482586a637423fdc65d09bd13ae40184eb0a222092275c3e107be1474284879f105629240a284eb02ee05f43d7815b0f821fec1c28dd31bce2cba1f1c3e30b3a16541f083df1b5216143518603089a09340508c9d10060cfc3cf4da987c616742ca8c4f894a180a3cbcea91e5d0f8e1f083df07c6129422543e390160c36210859d0b2a180c1ef8ea10f2e0f8418683e31b511e5e627851b0a3e1e5a627c09b189d3f0e1d58ff48907120c31042c384ea0b0c80a4da987be36a421184291b1936a61f083df1afa10bc6d447098bb63f0a161c7090585313e1ef83e12046313c6bac42b086a10c46ba50338ae215025e0c42308522f02811c5950b3a10841f090330846408a819c5950b3a10841ef83e1177a10a43018bc0979f10bc5e75023885e180c5e746d78ac60e8c36b4b0f8b3a169c0bb8b0e9e3f0ed46f54ea187c2313c80843e387c60f942bd8cb38afa1502627c421160716742ca860286070e4c10783031c19205e1a28f1e8f77083c147479187c20f943dd88170a3a3a843c849eb871a0f4240fc509103d182e2da89ea8b17181c30582b481070154041419f80b200ac2c540838056067c04144eb895e2c0c82844e989d2313c2758cc289d313a42738c56987732cc61984c3187532ce26384c51965406e26d905f09b940062da9000a023331c2148cb8a01f1d8c6eb4fcd80ae3f327f2c05900520694041465383f6194a4ecc0491fc926fe2d784331e4926e64dc89d9066226fa73ece7d1d8140362f081c70eda0172800c2771d493fee2e58fb484730c6411c4ff78722076a2f7c5e30bde094a7f4ce0b20ae38027f0c39d057e0f0c1ac82a89fbb0e7c2b18e8694df03945374b2f866a2cba6ffc56f075611ba6fac02d0b660fc24f5c2771be91bc61c98dff13d51b0e7ee8fe117ad13d627a90468993071c26486c30de13f862188d7c9fbb108c2158bca9faf009c0404fd580560202760c5e11d8117662ec86a89f9f0b6c6c24fc7a06218ba551caa31ba93f162a985809f7b2e942118ba69f730e44427453b8a76) (ReplayFast.packedGroup 6 0xbae0c6882e85271fc400f800d02ae1eac72285970b52198c5a6882085030cfc19a8784831b063414982810f56080c0fe879b05d60cfc17782ed05f6047c1c281ff04060f0439087231bca1b3c0e9852110321f243de8e8b1d121d2c3fb8b590fcd0bb63d58281052606343cd833f05de0e4c17687d485df1e6c2cb800d003e16a432e814f0fe23ed40928e4518850bb61b782930f360cfc14082eb0ad61eac3c68ac1101e20842a984af0a820bdc28f8806831b0bb4195829305021eac2cb800d003e16a43cd82eb15820634410865d029e3ed2175c39f07361ef454e87f6831b0d0c2b5832b0f362b0441084af09fe15441008015003e06340e587c90772150417582ef1ea90bb6195829305021eac1c2800d003e1e6c191811f029e0bb433a87c90fee1edc3de815d0e6a1d2c39185210e190c8e195879b064620842cb85a91f6a1974177879b070a19d43e487f70f6e1ef40ae874b0ad22062191cac1073619d43fb429385021eac3f683510656165c2d4865d052620841c287f116622d24367835d1c210a4e2b58551081e3ed40d790510f12197a140cbf30b2e16a4140865d0fe21eac19187ab104e0a043f885970b52197434687bd05260da436687110fbe1fc419d90490fee3c341cd82c714c11a3619d838506461b3c39187cc8647203c2a783850b2e00340e98b31023e20842a88ed909be12942014293901e0cec3e487bd073e2cb43fb83b31c2a0a4c3c687d485273cac7634281904e1eac14083930f921ef41cf85670df60a4c3668de50d1a297c0f3879b0fee056c1914293901e153c1c285a50b2e08040fe81d501660a4a37dc281072608040fe80d505150a063d587d517e60b041c2880f0f4602f470786d306be1bec60a828097e715b4837465b840607f432d42f7801a007c1fa8b210a760bdc0a74b2b8cea13fa191c1ff040607f41a2832306d2196e17d81450cb52bd67428bfb1ca62bd23eec39b073a1edc3c887dc95eb2fcc13b8bf48f93072c3e44ac1870a2bd254ec3b103fe080c0c48a9c957b158c2a483c10feb1ca43a985788f6f0e7c1cd87b68f2307fc10083b50f211fae226824d08951f7e3cd850f104d1f261dc8e14865f0cbc3f587f506721e123e1c7c90f860b043ef47c9857a0afc3e443e7875a0f9a3e3cc150fa91e96252865e87cf0f9c3d28b2b0faa2af41c68391158230bc3e3879a95830d4c5954abd8faa0f9c100820306fa07f455e8277158130be006801f0366053a3e3c1fd0fe21f1c3d54c158c2e203a595cb2b0f491f1e09287c696571dec2cf85970fb7027c30147a587ce1e940fe87d5193209dc63c47c7985e09dc61547a587ce080410187a506fa07f455e8ac104ee1f523d2c3cb1da91e4607982ae87cf009470a83e7071a1e942d281ff040216a40fe877b0f8e2cac3c880fb1926328463a8c8119be0abc60a82db05321f6a3d2c391071a003400f83cb1d3a1fc42cb85a90cba07f477243e787220e342cb81ff001a007c2d481fd049e0f9c1e58e9d0cba3a9c0fe87a49d4f1e6c3f885a50b2e049430f8c3887cf07fc0fe83e68f8f16943c885a903fa2fec6508c751d0a2cac3e382db19bd3a6e1008203071e3b1c795837c852718741494e738b4a165c6ed83970c3a3b1a6fdc1ff040637ea3f6c09b1da91e262cf80151ce51e0e0e2856908aa3f6a197c783065e0cb43c447838f060ccc3f647a59dca1e9254fca9f06ad3a167298c7504ea324a729c27b04f231b2722c7f10caa208218ac2c70629202e2f38f5a856b0ad440582ae977b2f045de474b8e96079a6f6c011000e37b264fcca50cfe327a721c56f1f89387e1da80f303dd382615d8eac9bdb15bc0f180ef03e135c62df8e2e998b0ea46f14cc181d6003a609c3910aaa406460983c4994737ac57b876685fb006400982fc990f19c433685aa98e302cc7064c139bfe2b244bb4bf78ada1a8c1d6869c8d3315c434c4b0f8ade1e04007846e960737947444afd870a0cfc57acafd00d1266e252858487e300ac02b899b044d0266141828706f9023e04c808f004500ce01983f0817f09e405f4ac9814e010c0074ac39bd62a961b481e08d6309743588e1e953701c420c4a8d9df63aec8094a8b8c0e17b42d5407d80a6009c03e4a598ad63dca52ac16f02f20f82525cea70ced284e30480ab08b911ce2398eb4801f003c6f6495d801e2a6a17ec00f05f924960078ac290d7003c5464855801e3a6a419c00f10d520ae0078aa4830b003c0c241e3801e078a40fc00f1425207600789249027003c5454265801e0992339c00f0ce51d9e00787669017003c42a453f801e14fa402c00f2199200e0078e428ff7003c72247d9801e41aa14ac00f05291f060078ec88b57003c2d54023801e008a2ecc3d90bb11ee672f859908b91ebe73180071f911ea60358f6e8f4f1e9c5c2842317051e9e218842b19511e7e02084008f2f189476d84da8f2b273c30b89608f2316f430f475d80ae3f52332ce4b0686199235fcf6102151a5e84a89cc89d70ce483a440f895e13621f6c25d0baa0ebc1be875d004a01b430a810705190f961d68b1887c70ddc1b682fa87c3003c0628f0687bf003c0658ca285a33d4c5fa4107801e041c0014021805a0fb4040401d801e0b44509400f8d7e1f041f18833081e0f7c00e800f07c204fc6b8400f87c620cc1ef801d0ac6))) (q (ReplayFast.packedGroup 6 0x330c03a8e6c804f00a40308cd9014a31dc1248ca515b2012c0908c57047e321408881ab03fa10ac0cf8c1700da2b240078bfd015e009c00087370d7213943768f19060e065c0f684cf01023f8a0cfc0a518ee018466c823f190a10ac1248ca50356325c2dc90090de504860308cd9014a31dc1248ca5033e330c090823f1909067e014806119b2029463b8249194a10e46f8868919d102960308cd9014a330c7ec80be814b00a40308cd90856012c6678fdf0a722ff467085b504f6067a040c443199d01860148081199e081c210802908fe11f45fe8ce100c231dc16e81990342121c62b40618992081c21080290bae0a8405286bb0d723994754844507ea333c21b847f08fa330c5fe8ce100c2082c62b878518ed121e088804b07ea11fc23d86ff1d2d029610384210f6e2ff40528445810200a2150cc970bee01ec2438bfd04aa081c21084451986016480182a118ed121e2228486891b315c5648c16890f329403d82070bee00a4228847f09de1a1a040c4ef010111163f6820684eb01dc7b44207805237c404040bf901e3212052c47f199d00a60148c96810f091c3f340818d0a33a2014cccf040e33640148c770c6a339426b85cf12fd00be1568a94805300a460b8207005e02946708b9119b20204661842d00b2333c80180fd17f902060188c8519b202042fa82ad1e4500be66c84d7091a333a014c02f00522e4401ac445199d00a60178421005231dc1038cd9187a00d40298fe7200602fc35d8bfd19c239942e384870eb209ac0438080817f081c052c63719b100be0148c77040e33640178b9100a618dc6708f3517fa400c0528635085a001c6728f69198500be02080a5005e2ff2052c5b1014a09d437d863708be3864670402f9e6a135a014cc3d0b9e02fc017802917fa2e4466784450ed1135e31b8ce0817f135c5c8823d09ae2e442e7820719b2321477d86ef0d82333c222848d1cce1da4670845f17fa029405f44d7840e336461e81a7151a132664282a184761f9a103cc3d0542305c64b82071986135c5c880291fb232140188c771cda01d462b82211031081e64b82a1182e30f46678fdf08862ff401784c9190a1b14733820718ed1b162648c851fbe2ff4052845f08fa338405f86c50dd208fc1058c7689933f7c5fe84430bc200c463b8aed1cce338422f8279099120661248ca4854330f440c8c77047e321464b824b04922e446528029199e06ac55d82a0903330f44078c85192e333c7ef8fcb17fa330c103c275006a09145c88059048632940d582068a6714cc661480f8062325a343c68719d10a6621f80818c6a3392018c031198602045c8822580d6333c21f8ce51cc618d466c4081853233640408cb5005600c46618225100f305c299cfcb199d0a660408cb50062330c31b85330c6a338414b837919c9020602b803119860a6466c80811e0a3bec6728c171ec21fb621b8cce810300ac37786ed1cca02047f8900108422ff479a8ce0853300c47938cc2844b0a643f6900119c214cc66c8225199d14ce02b84330a661bb404042258062089466147ed8dd21af42188fe6854319846724031854200c42158b908543206415085e100c600ac66787ed17fa1d447e685b50eba0a5c6708fa119c91fb601582a11fbe32d42dd87ed0dc61cbc8008ea5147a3384135845f0c451fb62f086ed038e201a150c06319b216c441082a117221d443f68cce85433364410863515ae2b6c667880f1fe21b8c37486370dda3aa43998ce11df63b0c760848d0aca32d452682a10929208666c842d10332e44018c031199d203e66c87ed085a00c45c847ed97fa018c3f68b9101021bb42dc880781fa305a040c02b0d7202023f6c5b10fda1b8c397863719c2123465a803900ba1254106826b097a19543f8cf0319d11fb637680fb1df6305a018c5e1020203fc5fe8c1704ea00c40e384c9201a1bbc22f8cb51cca1f443ac8cd88ebb1d7475d879a8fcf1a2c65247df815611d474147dd83e207bc2968aa48327002c00381928fb707343ec8f9e8fab09742ea47ab8ae21eaa189c38106251b2615d86c889d70e0427547c988562f023dec2bd14dd1ede02b8fd68f5705f459f479b80ae3c1217ec00b05f9103e2a8840e8f0b06bc4ec426586e60992255c071095511e623c8a12887f10fc7b54313865a0c4a364c39d0d911dee0ff8b628ea300c480547078aea3bca27bc571190e1a721f6c6a51d190cbe7868cc11f250c8e1ce85210a461274383875106b2299217ccb030ec10bae04d810c85031f541408293871e3b1c30a802504070804101902285030a043ff82bf0fcd0a0614087d506461ffa140c7d50f0a08040fe84e70f5607f410084e7070a0a0414987cd0e421c8c6f286cf0f360bac6e9819d1ba90a4e3c887bc85030cac0fe820109ce1e441dd859703fe003400a801f04061dec76a8281065e053c2ea8dfb1dae0a4c07d82f91dba063c26f84af051e13dc23b87d085030cac101839307da0a023c2c7d50f0a07f410084e70f551e163c887850fee0cd43ee838503fa080427382eb157a1ef232dc3510cb5139e1cb84e68f13167c2cb8c4e8f0b0d2c3f6418d831a1ffa386c63719c51bee0188a931d491a362528eca8783153c7bf435d8b3e165c3bd87db1da90b9e19682c705cd0c8e1d48e9a85ef0e1455142ef81ca34f2176c5491bad) (q (ReplayFast.packedGroup 6 0x129432f8ea1090f208c28c879c890718a424d44818f7e3de43d6447d831219d45ab4329855a0ca2239c4a51da22002222c3d907b615a472b81e8887307141ee83db0a561b840f344378f9a1c846f2839f0e963a2c0ad8b2b0ff110462528eee87d7154c24f43e7813a06da197c81b0ada0cbc41484a50cbe141c411432f865e15a40e283dd07b20f6c252857f0b0a14bc2a184fd0d46056c400839f03ce2b2c7b6432f894a0de4411832f0afe16142aa86a30f5a20041c285850d4620042b481c507ae0f741ed8cab159e10e42958cc70e561a2c3e643e1813a06ea1efc11f036d0de62a8835d8ada12942bf432f8a86152c24f8810861f17c43d44309821e07da16ec2bf208d0a865238aef06290a7e1ed83dd0d950a6619a83370662217a14ac1fd1f3a02c2149c12f03f90a0e03184230bba3c2c24a428188fa3af20a7c01b029e0554063884e824f0e5c0f04035806a049c41c812d10f5049e092812911b500d64608861024e272a006c00d006909ee00687da8497003427b423b801a0cba112c00d159108860068dec811f00340474219801a2952103c00d190d080e0068b0e8403003465141ff801a304a0fec00d07bd07ee00683e0803b003400e41ed801a25720f1c00d10650696006882a830b00340c2419f801a078a0c6c00d103d043e006881c81c7003433940a5801a1d9a041c00d1009017e006880280ab00343fd403f801a1f62011c00d0529007e00685aa80370034011401580be3c6a006c20103fa020c02a800d09ce1e443e18014801b003400ac201010607f427385a50b2e005430f801b09461f1c649401b810600542aa8ed8802b0054041400d807e020c0068015840207f427380550149003610081fd09ce01540ff800d002a006c2aa856d0f860edc1588855055e0d741aa801f04a61e242c18eef01c5007e2b68555001a007c07d80ff0dfe160c77880e38d221dea052c5a50b2e187c352810e807f020c07180550b3e165c0ff82010b5207f47398b610d4a00fc1a585550cba0634722819f0f860edc052905d055d067e2cb85a50c3e35343e387f7033e128c777419f83fe34042cf8015003e16a40cb867718b60c3c6a840e381c639242cb85a50c3e043a071c5970b5200fc32e85a503fa3914739861f1b9233e40718d52831b15542cb8015003e429c09f8ab509ba137c0cb8535036e15fc050876882431284086410f83fa338c64c8c7901c709dc14040bf8e56298a043c5551ddd020e04387ff031a1a940418c98814b07fc0fe809b04a61e2408640a38bbe003a043c29307cd020e160828081030e542c440618c5203941918e6880af1a94671405587220724101403f872a196a01ac8031c9500a610c8924804f095401f8250801f325c0078cd9004e32d401484331722333c2128299198500a60148c96806302cc0814029801e336431a8ce50062321401a8b91005233843458ca500ae014c02a8c1718ae0c648024057801e33643458ca50062321401a8b91004e32d402b823b18ed015e01682770c1614645294029801e009c01a8029089e00c46428cb5172200b466c860706f20ab460b8fe70d7638b451c868119d2117c7b24031804e32d401a8b91001e336456c8057006218d463b8ce503fa01846618a570d0a30f46748a510b9a18dc6708ced15160a1c14186951e5901860078035004e00a4204844e806b003c66c8c97006a3214018808718ed00d664b800f19b22b6431a863719ca33846678ced0c0e1a1467485c50a7e190c30e848108e500ce77f8254805300cc5c88035001e33640138cb5005a38b4340845f137e12f43428ce9087a00a46704035992e1aec0138cb500662e44016800f19b218d47f38ce5182e3d8429e8cc28067003c66c8033190a09043f34033901e31dc0138cb5001e336401a8ce10b92325c0308cc30c6a33943038ccf0102305c0198bfd0512120a019c5af1df6018c2eb86f30e7a104c3778e2d0a0e00ca040c0ff199d01861128c96806b003c66c80298c6e325a007c00f172200a40308c84801f00a46428035103200a46428027196a00b4040800f0de61af42084081804e10c465a400f8052321402b8027196a00b43e5800f1986020462b80751cc6333a040c00f198600a46428027196a00b46678fcb192e088460b400f8052321402b8027196a00b47588029190a3c64184830714760a5c39d8c57010631dc7608ec309ca003c6708fa10b3a29cc7a6400f80ae009c65a802d03f616cc6fa83ef001e1aec208400f8aca315c0fe8027196a0f5c56b8adb07d600dc61e808100921aac05180e3001e305a041c029017d0206256810f0ba500a60138cb5048a2e442188029187a009c65a823f18ee16ec1228b910486329464b81ff0102330c02c875117fa020c35d8e65014a333a041c027196a00b47f38083091902960138cb5047e31dc2dd8c97048a2e440408cc300b21d445fe802d20020174670826b129102060138cb5048a2e440168243194a325c11f8c7701021aec7168e65092a400402e8fd3097a338413587f08103009c65a8245172200b47f388068053009c65a8245172200b41218ca5047e31dc0d2829f0dd21af48098c170a66109c7f24027804e2e440148cd9010209146424081805233640138b9100c3092c01acc97006231da014c027172200d4103402780c233640908c57004e) (ReplayFast.packedGroup 6 0x235a3c4c5490a8a234a3c3c4ff09f605ec7b442039f2605dc2b982031dd91dee2e18602885b32e46638425085a32ac0208b8687f30fec2274037884212f42d683f9196e3c9401b8b93035a30fa3b8c0411c311d9e020804b036d1d661c283da8ea3114422685c1080d1d261308290810b09740424743873e2cea39dc66d0e760b5455f82068e7f1584826473b8b1e164c2c882d51d311c762b18e5a8c1b183438dc0af08b90a66746873b0e3a0a6438d473d86161a7a38ec2990e39062e0c5818300351cee7468c0e8e6f15dc1f6471d867e0cec42e471b90ca0cf44db47079dc6272206bc0d714911bfe2978fc0899f432c76d84ce8c330d0c7e840d7a0be2ad200fc61b0c32007a063c0c701ad1bee73b803d089d0c261da830881af035c04146f38a6202c236dc25d0db51b86108828e8db70e5c57546c986a2083c04690ac8d8b2cec4e846b582f61ad2343c0c70d0d1b060bd84fd00d606da25bc3810e7e15e21e2c51d0a22221a093c3970a5e12dc09383c501ae055235ac17100351aae145828f0b7a407a354c511140d1a568138efc8d173acc51788928d0f035c00d46818c2e11b2339c6291dc119be3b5872b169d196e314904c8c870e240ea463f8b263df2305c5530af61502303c3351d550fde1fb848a8bbb0e5c63d44ef8ac613ba2e7cb311461163630b86c8829305242c64005829200122dcc1490d5116ce0a486aa8b63158451545af8ac2222229fca87149514ae2a488ee86670ccc54044ef8ac2250a1d3c3a7068e01fa243c5690c5203947448e55209911f636d8e8a88cf097457085d50c4e038482643db857e0e747434061857e01821ecc2bf06ad0d6e1cf82bb1e3a3a22176d0450f690a7e2fe8dce82930f6c1ec814908ce1424176881506b63e4c14f42ed853e13bc23e84670a3a0ee417681490a920f641ed852b0ac21d242bc80e10ed63a4c39584870f1514ae233851d053e0ee485d878e89df119c14f83b909dd0f7e2f885ae86b703843a4429f853e1efa176c29f0f7e0bb423387c50a7d0bb62958466853f119c2b181490a920a7c1b0835b0a3a146c3ce88090b62079c0ad881b013a0bb43b186cf07be074a176c46705da05222d8c4670ac605242a486b4853f05240e184670a92158c14f8a7e89df42ec27745af9c7a107c0388f748b5702741fa84a108a516a61c2816b0ace1d2a2d2c3b30cde1a822cfc39f1efd14ce31483a5211d0496092833d1c0d05260a48533106113261d5857309923f0a2cec08d0035165e2508b3283ef15cc04181f68b0712bc1fa8b21089a050c0998415003607ec22c8e8e8a6714cc3d6457f87022cba299c5330afd036606480d9003515fe28888228a770fd4250853b091114ce299853f8a1220a2299c52b0a6614f652483fb061e05ec0b8801b095e15640e485710a8202ac85345338a362022187ca49027e15c477e9051061e06da295c51d0f3913be28e84ee8477105402a41ef877208ea0efc1df214e0dac1b480cb018207ba27bc13d1e0242340fe817b011206da277c5110f25135e1cb904e899f15646f444c9844a11ba193c3b90cea0c9a263ce5503d112b625b8181026a3e0a24fc16f02f207f20f7cab7092a067c0f7449b8fba125607780eb003512360cf8f0e852b11ec1d8855903de37ac0bf853703fa0a541eb447b81de42e2197c32f1f25119e0a4883087af01547a0432f81de119a100c391075608020a4c149065e20a20a4c5070292200441185510ada1a8c2c043d589463b2a197c32f02922002197c3d7065e11ec22f83d50d4632dc81b8e7f0802336c0208435172511ee351856b065e0f5c65b8581206e161423d83ff0d5a20342e58c3f098e33aa0a4cbf302922042243c7350f0d120e554860289033e4c7b0870688e7128c778446781d601546d444458ad63bf221cc05f00360ff426d43dd882e10642c780070805080e27e85f1060905261ea81490a3e1e720a4c3d50292080c2fe839f21321fcc19d8515104639243eb86170582426c547863e87ab0cbc40442038292117c1ee41498f7e10e41eb87ad0aaa080c222854b1046119c3eb861707aa02cc0ee83b9029208ea233c56f072e0ee4100420388721eb43df832f1012080c3eb861705821d0c3b88ad4840715541cb8dd9018e0f1406b83b9040511161eb83db08ce11a430b80b31bb21f5a21cc4450ff20ecc2b683850f7e10e4818839d0fd111161cd83850f7e15b41dc843987b20f6c8188deb0fd2206c07082bf0c520f0c38f849a886f0e1419c83bd148d0f7640883dd0f5a0e7c1978809087210dc3ce881b088a038407287e908e61fe43d5850d105111ce1c283d907b62cbc19a87210f1a38c43eb84970c4e41b221bc56d070a2a8419f8829095e10da1eec3dd087315a440d43dd8f5a153c1c2839f065e0f5c41183dd0872379471881e703d2056c07084730e461b3c0e98a7d023e1e7456381b701221002239c385073e0f641ed850307861f5c15f87e920da410440d44398a9e0e141eb83db0d9a1d040ea87a31662119c05987d70fe618543dd43dd870a0e7c0e283dd07b61c6c38e84390e521b340ad87cd03a629f4195811f03721e72197c32f0f7e15b41dc8f931e1e2bdc07080eb091a1574252865f08e60cbc243809d033e43040258dd1065612043f4838507b20f6c75587211c62120c40d448d8ada))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce4070906d055e189c24b84130c721854809828f1f7e08f411f83551771104e2fc85fd0825208642d8487111511160ad86750889203e0e48397010909a64108268815309a4054880e828f3c3c23d8f9302fe07f40a3849490570db42ea46f18e4237bc770453f9bce20721ebc53f06ee1bc21acc39120750a561ac88d080ab11ec14a80eb014a0f5c02a836b019607f40c2905a90530e0c413c2c11fb9208e16088f2835306a41764821815a203a409c2011d65203e5938a728683380c56e83410d49202601f827b059e02123b2c1851e1d1d360688343041e38341f1825f034a022c117906885ff0ddc1b682fe8d8f0eac0688a371fee1a06296807f15ee39d4237461d895e40ca2c5c74d1bad1576160835680cb0194404435f8c2e0b0409b42159e8e375a05fc21504ad019603285730aba02fa09bc3831c1e0d7c3404113813e0432032c7650a3a044c03285470ac615e43b5872b10ee140c42b4065817e147403281138ac6044c31180bf076e18743f6807f026e22446f1865110c6127632a8cde8227158c05f8113093a33142a385630af21d8c367886d107e218c1d186430b161c7224ec5470af21d8c36787611c6202fc3fd83410c4e20fc407886308aa1274321858b81c202cc2c5461d90ae151c2bc87631d9a20fa1e7c34d079d139e1cb80d11c2618741cb825d01a21722259c25d09cd10ce07680f100350a6628188aa8437140c45440658aee1a941db857104ba09ac56e8299213a0e4c55988130b92086c01f828d18f2014403285bd0b8e2e4c66d8cb708661b1a09bc1c9095e15647dc81372066030411580f11d060aca089c3910392097406882e9010a139c2c58ff702260844078814e826f0e447dc813703f90ba606882e886830d04259481f857a096c1d284550c52422a340c7a3017a2aba293c09304a502fe05f88088353149c34040bf853a06a405f87651f86038428e888b102b15843da86290ec238c439f47658a3a21420d4c1a9053b147442d41a9817e151c2b185790ec2379474483a503ce056c40a83c50ae20eb42578efd0352151c1d2871d0ac615e43b08de51d120a7431386910eca38fc4c34815878a15c459f47658eca1dcc40a48198a36147442246118c221172408cc8f19960a6c63f47ed8c2e215a3e3c617120d1f0e30b89688f831fb427d474b8ac60bb2308c61106f91cde2b087b48e5b147428d851110f51a1e3e086868b530e8c2d4453b8aae14ea092c38902491b161c990728d3f0e043e14651869a1892174cf7704ba0ea47cf838f05d118661cf874a89cb1cd441a43598f4625b205fc69f017e158c1ac87c70af21d846f2885b0e5a15dc1f6899886b3204434f80bf073e158c2bc87611bca079c0ad876b0e5639a4072835909ca19d41d986190d8913962b185790ec237943968e6907b303944f343598d3e02fc73482a781ca222a05fc0bf054e147442342a7817e245434f8571017e13941ec86510e6e189c183851d0a8e15e43b287730ec238c46f7839d109211546e78497057e0f6c2fe83591cfa0a9a1ecc3d90e6f158428e884887b3151c28e85790ed61cac1ec88408d3f02fc74f869f10b2242c2b185790ec23794745873713291a7e39b8e9f017e1d642bc87611bca1a7c40c8e8b126520664918e8913b91d662b0856312551a7e43788711086151c17c40bf90121a7c40f80bf10b626b42a385610af21d843b58e310e5620644ac899907062b9a05fc69f103e1d64410880f017e12b477348219116151c2b085790ed61cac41088568d3f207c34f8758817f0e742a38561017e15e23acc80f0a8e15842bc87611c6220643b5872b0eb222fc39a89988eb314742a385610af21d8471888190ed61cac3ac4821873a0aec58840bf817e1daa3acc3d90eb220da1ecc33507b11a7e0e585770d3d207e50189fd1d3e207a3d4c0cd01861ea240cc5730ca22c1c3138818903f15842bb86a51d2215e431387611c622ae439f48158c2e2052041c08308dd20761c18e088d3f3c3c0c08573077212b486283970d4a1a7a379c03f1c1912b62b984ad0de6032c0608495010607c2379c573095a051c24d8083092a1bca40dc03f05212066070873e828f0e540a381da902b0af431d48118a8e2022407c51d111520361cd839d1331202628e88848de737ac1b986f31585099e22d8266900f179c27d480581c2056c0f2473b8082101a185c30b0c5d1a7e34e873b0d3d0c2e1308a96856f0c2c15b480386a609520e0c1c1195520064908655128d1ffe2de8b348e933c8c3a447fb8ae219423fccad11f6d1fde1f18e0c8e931d2431747f38a921e4a3f8caa90ef51fb676984fc8fd3105403c47e78522172430e47dd889a11440238601080d1dee12a877b049d1f6e2188a408fb3084c12941a98ae21dd471b8e24832b06545b981a9170114de2968537091d1f5e2c78fa48dd71bac69c458b875209741c78e270b92162c30e46eb8dd636bc31a8db28dd718cc31b8db0839b073437547cba0420a3a2e4c2910b920a2a093c4af024d007e73c801e8d0f006c34380b08f8f151c4d447c38712235a3dfc435085e2efa184c57302ee0c2217cc2f91bad1eee0a28b248f6f17c42f284508d33081c34c47ad895e13ec03a8efc8f53020c787479d8a2223b23c9c51b11b912662b0845509311e4608f8b248f1f146c49a478b8a92) (q (ReplayFast.packedGroup 6 0x1244059898d0b1a288a1e2ca171d65052e27b867300ca052c03083c48ce713dc032814b10e5192e325894a8bbb1d6c2ee464b89ee285c42545dd810201922d8c2bf057a23e214ec29d1325048604e81208a27026c834429d89c60a72285c6f3037d135e2a4854511750a7614e850913650a7614e8147122a158c4d0851b0a22268c4d887bb13521ed43b08de51ba6056c04e90d48993375c48744578582229a1edc2bd0ce5051e1ed81471d4214244ea43df8aea0ee457b81fb02410f6e0a381d087af03547c980eb0aea0ee4862808300de036c04982110c36043412984a109050b5632582d482eb0eac03f414782ea051a193c3df1f2e29ca0bac1751f2601bc78780eb16ba067a180cf930aea0ee453c80ad078e29ca0a3c1470a3a0ee46f18876856f14244f9426980ca078e2ad8f85099207820a3c3bb0aee20c40a381d083ab15841ed417389ae28dc2ee812f0a6205ca0e8c51d10c5051e0a381d1053a078c7508509117907460e88549070a0a740ba83b90aea3a847c98af701d61bcc13487630ed61b3c39581d50e6a02cc4cb80bd0e72253a134c509134e1cdc4d541d183a2020445f8269064e0ee42b983bb039615dc3528e91056e216c4d8899907362bf2154cff90c1a2bc2134c85b0a1626ca0a3c14703a315dc1dd883083270e7447388cd055222ca0a3c1d100ca0ee41dd81cb0aee1a947488f170bd609a40e880650326051a0e8c19303a2020449a426987260f5a0e8c3bb0aee1a947488081032615d41dc81cb056e144a0c9c1930a92074422b4193877615dc35281931d1a16c20c9c3bb0aee1a9478b8e910bd63d241dd85770d4a3a442ba83b903960adc1ce83db0ac2222c57e8a28828f3e4c075857507722bdc28e883f028e06942ba83b915ee3c3c0c989251f260e5450b8e5904d20c02320c09302190d16284851111d505d685f834502ea11ec32044578a3a019441f8895070a248a15bc60f08ae0ada49ac83f0a1623ba289c83f0a2623b22d8c3db0abe16c21fbc4a101de12540fd83f687b70e142a483da8b5f157c2d7432786860c9a491c55f07b5078e6fe908d019603040f148db8a92231a154c38305510f2e2b083da84d3072c51f826906f90c5e1d581cb062e0c741e5837d015a29ca468c3a520a9127e853813f093d0ac613282b08873155c21c421984320b3c0fd453b9e46163c711448b87ea3a3c22b848b163a14ea460c36b1f191efe0058007032d0b463df82d0915730a40d08b728fdf2f642148bcc8e07012c20146639ff22a44331468b80121fba0f7c14d03dd07c60cc868a82f305e40b7803e83c7067c297852d08de07c41b880ef092a078c08e46dd9d12039436e8de50e061c843148fe0911303b486442cf859e04cc82d426d870e1c2c13686a6910f128476f487b813637e2082c09b020921c61c5909090c30e2c30b80bd0cb638cc83f485f8942122a23ece8b08fa1b6433d885e8d17143c345485f8e160492199c39b0665217604e84a10209216625083f5218116967fc85a4909f026c0db4847908e07a2424c1e7108f37943908fa88d93293c12f86f2859b02740de42b586ee0b3415a4687a06a04b4368464181d6026c37981b48a7f14fc744449b868a1902154c25b0c520aa438187270c0d05ce0688495093605cc343413186a204c2362c3970bba03440ed87f7025e10ca24fc49f036904c636481310d892116061803f0d6a02240de48398daa075a357c38916b61954357483586a23742419ce1f01e605b40b9803f0fed0bf604d82fc90631a9441742fd845a0d2c11490d715c21dec300801c808b423417e8f4f008a03042ce482f8aea0ee459b46418d1e0b246fe813d072a1904618482195661b2612e86c885cf04b4173481f81ca196a40dc0b303d203843fbc09b02051f9619d909a8b670cec75544618b661182379c1310282006a173c65505cd1b2636486f28f330d2c59e4739841e0d443fb45a9866a16a238fd03102b22fdc35185eb1ff240f433b41f58fca094a0c3c78103ea3d741b981870302206a31ccdef1f260384770440b8aca115420540838ae6020a2fcc569103d13762a884dc82cf059c20b4135872a297409a81fd03c1131e2a78617017a1e8c814907c893b038c3504497865a16a2233c54f1e79104e20484968823003c33d867f19ad0b466bf843117b108f672f83051905059e54d813682c735d45de41378bda3bfc1594005800a225a05dc5650cb500160028885205620fc2a7903f10ae1fb43d180bd0da61d1483e888a800b21dc44b8005110a02ec31188570fda0b0409b883f02c621440a3805510c6189424e889082c70b0428187270ee62b5444084a5199102ee1d9888520ae20fc1c280bb10a240c4862885b0f02225444582bf073a03842b283c30e3e196a05dc88510420e7c44585690faa119c07084c6800b21dc442886d000a21441dc903110b61e0444582bf01c218a419180bb0c461fb464940bb857e0e6c4429057107e0e141e187230e4e1b3c3b981d50c7602cc30a82d1191e0a3c2528e66800b21dc436839b110a001442b87ed058204dc7d4883f0e421c9c2aa8de50ee6297c44a8ad508222202002c885104221dc82b883f070a21b41cd8799110a0edc12e888b08aa15a419a8735078216a430c87210e4e02cc05d80b702c6059c6f28e310ee600142d981e90d72) (ReplayFast.packedGroup 6 0x64c02284590a1219bc2a4847f1bae0bdc4a187910f1d0d0607a834504e60d8c2a48193068225121b1c193008a23d41b1839b122e1eac284891e86c70b041c2854907861ca43a98dd712350d160c988a4865b0cac08f80b307c2129c08242b986760ff20a2c381073e1d843b58de50e56374c2bf8145078509ce0c9890683530a7417c89c281eb03d40c98273035224b4469896f0e9627e20d4c789008a0f1415c86d30d9e1d143b181a90ac615e20d4c8f9125202f40d442b9876a10e2139c0f50f1214444698045138a27fc6eb87630d9e190c4f880b310b90236196808c81eb11c407a854904e60ae428889831bae01843b0876b12a637943958dd30afe056c3cc8964857311c407380f484e70114073851112bd03d607a84710992139428885030e461c846f28dd302b61c9c3b9870b0df238c41cf8563038a23946eb80610a46149426b83450ae209c446587fb0cea189c209850084e30cec1608381058e1c6412c82b90c4e18ec31e827304e21a141b142b9876e3a0415c8667043e0c4a272c39f0ec21dac6f2872b1ba615fc588814582b60512264c045118a22a4160854507063f7224dc93906be23fa096c8f512320d7c44e4081832619cc14c83af08fe0bdc096808088ff0e742644471832611c43398299075e14440404471808a144448e44678b62208a14cc193113e0a646eb4459853a075448d4457876a25bc21ccb3112b50ed63d1894913f204b44e043af8ec61dac367872b166224041abc2c1169d0a660c98357113105160a2879905310a5614a89f68613155c2a084590871098e6b282771a25064e2848aab06120ebc4f683090a1241dc0a38f9301c22aac1d781df08e20cc422b83a103260ed478941938326119c23f826313f511fe3c681d5143911c618485091e1e3e4c075819f01220ebc0b683df1e25119e4b882bb83aa26120c9c8b311aa0aec0c94457861214241d7907713650ff62a48214876b3e4c07583b90aea2bdc02f8824875f42f407780eb00be05dc1f384af04050856160821486af0cec3b5872b0ab90d06160866f1bad0c2675082cb8a22142451842c9944e26bc0ea8a04855737bc1ed42639402158443041bb94e606c67fc82aa828b0afc22b410f9266185c1608d4e80cb1efc7c58e4701bd011616b8865004208d40a2810f0776011403285770d4a00841a88927066a0b0468c410f808a043a0a2c045036103de04d90d4808b0084022868f211205141a8809b01ee08d40f38263073e3ea43908de50375098e16581bb9ba6056c0dd423586a20b241148b39046a2d7400d80ed04c617520f3c509141503de010809b06a20114347814501ee06ec0ad81e7073e374c6f287211f520b2e6f28721116a1cd44b441e780424224022868f03ce158c3c5857883cf158c3b08de51ba60b2c0f342e98736249a087c065198a24ca022c021021e15dc1db82e907761a946fe84f7093614b434e8a851c5e0d4402242e9998a1aa2165c3a313c10ad62a2898881ef0ebc07b41b180ca241a087c7bb021e0194738410f8f3a0084844851101ce281a07bc229102d03d628888b0812f152445a408d82d61862033c04720bd01967c9802101ee019404b808c80cb03dc033802101ea1bcc2bb8cc5156215d41da81b10ba2025c542819f021e019471c8e2f0cee0bfc2f940f780420d440108f9301ea03dc285408d9e020c22032cacd033e006c04690d48043008416b88650aee0d0401082d710ca147412e808500ca16bc7fa82e90596008416b88650a3a097449187c90af21d843b1876b1bca1b3c395884310ce0ad452f883718e2119a174c0650596008416b88650a3a0974491864b11060d5c43483350f6a1dac39587cf1fea20f2165c02105ae2194174851d119a248c04280650b5e15e43b08de5112a214452f886c856b13944204085876e2acc1c980d5056a3e7c04242b58726097406a80c50f660a442e482b5003505362a288908103375c4a04021804214743118577110a1fb4475805680a714740328894804324d41fe887d05ae2194062872d0aae12bc010808b029a04e426d8cd115ba11c2010c3fd010224d439687f31246206416b886519a212f4062802101c203c40f2814d02b60b2a010cb9308be3064081805308fe32dc218802087fb24d42508cd0818b098c0768459018a02c215ac0f1056905360fd801b07fa05340498f14846f03c411b44ef8abe13ba132c62d0ce20f9211bd039056608dc13247c98a92151c41d416382c635d43e48bce817f024c05f486f85a60632433c83b10ce1cd44374949871615240e9492385ae41dc43244b1831a12c449149358aee23ac35249238d223dc40c648eb85ae331443243cf871a0f3a3d9c25d07261eca473c075064d23362a4883e90cb14240a548439086297c43248bb91661ef447348a18216042404481fa8297138c0a548758f7a222a2cec0910b3921ce6e884a1013a0484085884d844a06f23e0ce370f81212e28d8a108f7714444c4474d8a3627d239cc549114919ce2a485451141192e28e884c8bbb15144a343c58a22234a1abc51d10e9052e14e8357028e052c1e282dd0b1b018447443c5853a235c2a482f914050d5e0a3829d029624cc45281d51289052e325856302961774040875b0a3a220c43a87b5057e1dac3958357066a1d34434414b8c96052c50583c5211a))) (q (ReplayFast.packedGroup 6 0x3840844097811a018451b85430d8a1d6c0b989210702025a046c8d7053202342c688be811b0a5414c81cf1dea3bac046852b03aa1fca046c0610ac60e0404682fd119d0a6614c82b50e7222fc15f88e90c523e4c0708322856b0a541c082990aee20c444d83cb113d0a66030883311490a564638299052a163414e429980c2035c452429582620182139c09b06a2296a136c0c304ba074c780803f0d6a02247518dde8213040c841810881eb0e0407a426986a2144a10dc39104d107961c085b283c71cb443f41d3819a1eca0e2c39103c5052e16b814a8237046c16a4193870a2af20a3c559099d050e37d8154826706bc33240d79066051a030c1e50286158c06b8193013a018409987d3038a074c02288b512c21ed43b186cf1f46047c6e881b70692056c36b896883cb04cc0e2898083a715242a388ac838b018406b810f032704cc28d897a828709cc099c06103ca02740c9813306a6074a087c4a109160d4c08788868267079404e806101ae1f4c02288c7075a064c0e288e90436188c47186170bf222fc28488ef0f56233c1d18331058e0d4c6e88de1037a2c7c68b811f028604cc1b6815b04da10cc38983108437035c04e84a107ea0754860844d08a6004c40588a083a715242b185790ec61b3c4a48f91023e02cc0da88050205064e03083ad01ae1f4c0c981e506a637441e6811f06fe1ce445289450b16074a0f2c06101ae15dc1a9809b03ca095c12785e90c0616f457a81bf037a04cc039822503f642a20f2c06101360d4c06b8045037e050c528821d0b861dba0bdce631ee5035e06b87ba82df21340df410f813a21346e840d780c2020403082cb01ae14443ce816f06a60274166810f02fa0e8c4f4416f8a362852087c563037e06f408f815b1e42252206bc1931ce102de477850711d902061d6836680c30184040810f027e3d0406580b70a7a035a05bc0b703cd043e05b80450aee189438386a519d502de08780b7010226042a385630fea1d0c1e2410f84e602de087816f00c202dc0c9817b061e39c20bdc17102f607f48538e70839f0e7c2b184b6821f02dc0408061021e02042888a20821f04fc5248f41008e030406b86b507cd02de05b810f02df151c414412d873a2452087c193016e02042bb86230d4a043a05bc081144602dc1c1808100c2064c022855f127e273c04689e502de04fc7a081fd01120d2c24f41238a8e073c4e840b782460e0c05b8547104d02de0408509016d048e02281930102048c2bb86251242251c32a86230d4a185c6e4412b9bba1f92091c93d0a0a24ea07ac39b077d02de2888a1e810302dc4ba80b70326020407a8932810301846d4812f15d2034c04040b780c216241b68da9025e2ba4069873102460e7c05b82b50256038438e40b78b120db46d4812f15d2034c1cf8563016e04ae788801b0112040a091c19300c21cc42ee858906fe36a40978ae901a6020404bc94507962452040c4330fed018609185490386020403080e1032601143ac809702561c742bc81e506c20e8c3b087631c621b3c14a8457025a25ac4b1845509321eac36584ed12e104b60228081024604ac04b854900c2038438e81930eb215e43b186cf08ae0e8c3d189db0f5614244fd412b810225d40408123008a27240958a07012e152403080e10e3a0e8c07a89e101e21eac15d82b68257152459886cf201e280a04bc081012d048e46b80818436018404080e10a9239a205bc0e1108d0206040821b00c2064c022812d016e0d140c9806104360204022812d06c602de2a480e10326066414b80ed01e2126c6eb87610ec61dac71886cf0e56375479e8b310afe04ac09182b911fa1ec448088f709321cfc05b816f0c4e006c3fd809112060cec206865308c20d2c1148b9a82df05bc1674081843601840c9829908ce0a6417682f701010bb60c9804508b10a662a48193008a03b4078829911ea23fc6eb87630ed60ebc367872b00be3cf42bf80b311ee165c3d588fb0a1a240a14cc54903260a6439487531bae251214cc04503260d5c490421b8532158c03080e1073e07a46f28721008a2cec10d42998326011444e873905310aee04e885884e30e7c2b18549096d073e17c829c828b280c17c89a081eb280c3de89a080c3073c0a2806101ea25d42b182ed13f903d603080f503ce07543a641cf80c2235a0a2c061012f064c4994061812e0d0407a8061028a09c4284851b039e075415d895483ab02742508582839f25440ea8978828b03d41a0809701ce01860a288a700c222ba0a2c5630a061ca43a987b5028a22e43de88de828b140c3908de51ba6056c2848145095e15c428d832d013a0ed400c81cf06121eac3e087e8865b22dc3de88d8828b22ec45e4097868203d404b814501ce09c61c285490ac615dc13887610ec61dac6f286cf0e56374c6ea8f3d0f9a056c19642718f6a375c4be41458ac6011413888ad115205143da42718ac6140c39487530f6a230c2b185030e521d4c3da87230e4e1dcc38586f90e420b041c1839f038a3f74292850911c21eac2b882711191025e1a080f5012e039c06285090a3625ec1da898c878b01144b04097868203d402283c5012e22a40a28dd7115d0f1647485030e521d4c0628dd70a1214ac3c983b5813a0fd42508b25089a105402f4345868a23ca1b1c35f121a0d160ea849a85ef) (q (ReplayFast.packedGroup 6 0x13e00f8091146a02440a2838101ca08848249031131a23bc4f689b31e1e3e4c3038a2b064e05b407584950e46046c01f870b14320b9c0278a3081cb0cec477894b0ada0e7c3e787210e4637943678b311462197c2518a2b144615a440d83c08123007c04888f1131e1a940a3894d0b5227bc07282fd1369039615f8c98812305140728221209215bc81883b91e1e3e4c037832702b605b407584950122052c2a8865f00be1a3425181bf0262399c108824902c625ea0a5c14b03ca141c4d8414b8e421c44833850713d103960a2814b02c2128c25280e5029b143449b40e58676159c3e785070e4237947188a6901c203940a689891452288450a906d0c4e102a072c56706761f3c3908de514d203841c086190ada40bc07281670a1a25ea0b3c15b20da059c34884e881cb159c19d83810c32056c1cf887b01c905862b6865f029a05842d4850713d20bf44c4414d829a05862838946829b141c4d886dd1451052e05b84bd0a1a04b20a3d0771061051600f89d7118e27541c28145124241248188f0f1f2626f4406899313a2056c070866b066a181c15f86290d6d05164b089d50b5226f417e89930dba2742098c25300622aa4774412d803e23b446e837911e1048e219810a82370a7c54781e48213026c83240e78d22099c10340d9876e1fec33a8328819303243fe8d6b0d0636fa064c64f0cf61ff43448d6c80cf04fc55a90a71492019c57481b71f02032435a40458ab6036400d804503c103762b8829881b7007c0b0406192ea185c4fe4053803e2832018c4df1c36094a010cb2516a22c5a00fc01f0062008200fc01f00620742022c36d1e2100de1cf82e8803f1474022801f006221dc1c0833b00a6216c01b80db10a201843a1880f0966037439182c5040a0c9206dc037018a0edc00f85770a1211ac07986a5112a18ac0fb824b0c36036a030c031107e007c43b827110a1014e0228031003e21dc1ce8b3b0e461b3c01b85091bb62254466883f026205cc7d14045808a018400f887710ae0cec0298037065e222c0a6821480a7007c030887706760e0402288510ac618640ad803700a6216c062851111220b5c284851b112a22042b884af09fe414411d814680a7018400f805310ed0116030883f029615dc00f80451562199c030869f10ee142407988951eea2c1c0ad875710d9011600f806110ee215c0738850803f048c018803720ee38ac02280d5010a007c08488db10c626f426a89208213147401b8e2b006220fc01880371c56048c02280d504ba0e3c148801f0a123e7c1d6837d010a17245a1811b058a0a2c10288950ae211dc436833107122334084811f09c204c200fc3ad003d0116018812d0a3a0112096c51d006e048c83b812d0ac638ac01888cd0af21d8c36781450262215c41f894902e7047c592851b1101051601b81231c5641dc01884ef0a1214ac2bc87630d9e225425c88ee808b0114431401f845a09741c78e271f3e007a091c51d024605140b980370a120f5c44a4145828a05cc466885b10a20be44454173a0a6048e091857500c2052c10d881282970184466812310ae216c2848f0f1f262254445818901c2375c436876107420aaa091c12d02960184091414b80c2216a0a2ce2b006d04c62888890825b0184428412390ea215a084c6d11f4503be40f8e5511a1039652f81e907b2266204bcf3908320236038810280a70e040188851054e025a01bc0310a12014a018c0610062165408480ef0aee1a9401883b7006e158c04680e50a92278450181e70d52375c2b88f3103aa1d8436b862713fa38c40ad845508264142084c0ef0aee1a9474681e681df018401880ef0262023401b839f03260cd413889bc81df018417e8030806f01840188595006e01840188833076e2084490403780c200c4419893300c200c44198511128e00c42bb86a502e60edc030883304ba00dc157821f01de15c434e86670626249a077c509129500de0728031076e0184419809d0842066407680f100be2e4c0db80010a121aec71680371296035e5af862b049500c601880d701ca018408483ad01de0d3c09189ce8213023406b80310a9214240a581a900620a7406b82dd0119035e030905300c200c406b893300c2035c046850902961162018c06120a600c404682710a920512018c06120a600c2077c0d5024100c6072809d011a152428480ef0a2204b4084892f125624b40ea8dd712521d8c40a86cf01c200c43214109811a1424077812d01ca02342a4839d06763dfc0598121021104b628885491216243c15a8a67025905f60be887a81df039404680611f263c3c75080eb01de067c47380cd009e1444164404f80be02741fd8dd107f209240274109926604244a28737127d0ad648987ab122105de0bb81b6852b067c17a40e58a360394030859505290a6634884fe852b0edc14a80611042273214ac29513ea09c4046429580c220cc49b40978ac60e7c04b40e5852a023428d806120a60394284814b1399039616b89a3053226e44fa83a50712158c55380e510950a662888509142a1eac50c429580c2414c28d8577106224da0e7c6910f0d05ce17e8060825b1cd45a782bf121104263b5872b025a2cea04bc33b154d0236046905300c10236030808d02e628dc3628543012e05144994097811a01840688a370a86376c04b85771cd2) (ReplayFast.packedGroup 6 0x31c0ed818115ee1f1401d8de3029d00ee01e803b1fed008e1d581ff072238ac054805508f6091c12581db03c214b46fb8b0908de03ac011817f034a05d45a98049064e0c5c25386ab028502a67c982510d8e03cc06580c1092a02a40e6425187560e440ed868103c1092e1d58391048e076c0f0852d1bee2c242378023007a0432123c0cb01821d920e6c3ab072207242c383ab072214b40e68f8482f305e4098423b82e60cfc006402987260df44358029019a0dac579401f888e01042024005803e00120afc01f02bd088e00f8b468437007c4514215803e1c92101c01f138d07de00f8a8883d3007c41641e7803e255a0f2c01f1369075600f8a2483a3007c4dd41c1803e277a0ddc01f13dd06a600f8a32833f007c4c54193803e28220c5c01f1469062600f89308307007c4494173803e225a0b3c01f12cd053600f898e8267007c4824123803e25ca077c01f1459038e00f899e81b3007c4a640bd803e286a030c0070026405200ecae1045202f403087ff15fe0a3c124801c80c31f5457080bd00c208a406c80e3071e03fc25280670d4a0a1c66d870d1931038e05e8229052e0c1c07180ef049a091c6638bf918e6323c63f8ff10bae1db411140ef817a0432071c229017a2b8407187ff0039038e1148ae104a2084c00e40d9817a2b8407180bd15c2018407781230faa3d841cb838f04ba383411480d9050e1d7c079901119a209441a586910d261a94460865f026600d461b40d9817a03bc0868ae1017a0a3c10980d8824703bc3ea8ae1017a084414782291eae16f42e385c51ec2094c01e8c37085a31cc0e08ccc81df02f457087d5045203fc077821100cf019c14740ef8faa2b8417e80ff01e203cc25380bd00c20e5c1c7825d1c1a08a421980ef04a609541098e67024623040998119029a3e54312414d90de2b82091cb651dba048c0a981150aa21362091ce39031903be57080e38bc61ffc30140d98452091c00e40bd81a2007c3ea80a715c2183411480bd071e0e4c14280fb04a6093c2f7834b000a03c407e80cd007e036430080f106de18ac0c680e311820b4c0c180230c4a430426886931726069c61f40d986d6180c70d85c101de062c06c40ef9ec20dbc07786a50d221a4c4608023023215042a8800f0f4e00d46158c33186a30ec1418c2c81df161424940bd8faa03c440440679eae16f4129406184ba0c6c709400d824627d4006850d1415003609189f502e6007c506856b20de27f409184af14060034338816709fe29644d0815b090224cc2b480ee801b007c09189f5141a15ac32f85fd20de27f42a88a0308aa12bc03388d70a9e00344ba8f8f00c2188c05e846d0e8e1b540eb811f1f6a136c6f985cb0ed23022006c01f141a40dc2b5865f095e15448378123029a40c41db818901e203b407e830504f6414452c8f590cea19b47df828f001a38147da418984ba41b4157869104ea29620a6c01f141a15ac501906f13fa26840a684871265053609189f5095e080c0a640678246019c4fa81738a2a281a0b3c67115bd019e09189f50a3e21dc04d8066829b147c43b4123803e28340a6856b094a197c09141618ad60faa091c123140e146443b4129825231220a6c01f02ce282a091c01f141a053409189331d4205845054123803e28340a6855313fa150c50181a9024641f430a81928247007c0d48a0d094a05342a185530aaa235c2a88a0702e6282c50181890ad227f404e87410e8e38c436a881f16b626844e48f0103a6048a0c9c01f0352067c50684a5029a150c2a9855511ae154450381731416280c0c4856913fa11540c984bf098211a43a087471c621b5440f8b5b03ae26844e4837f04da384a0d4c01f141a129404e81a8833f007c50684a5013a067c0d4c0b30219067e00f8a0d094a0d940a685430aa6155446b8551140e05cc5058a03031214b4297809d14da033406186b5059a13f40db832b082a1bcc35789c88327007c50684a5029a150c2a9855511ae154450381731416280c0c4856913fa11540e1809d0ba61d5436a86b3103e268408680b304da2d6c4e4418993fa25d47c780610c4602f45a2907d0f061d1c260883882e7007c0b3ca0d029a05862a88507140d053600f835d1419052e8188a76828b0e141de8a7c8263083c1c98e0d0d923eaa096c3691f6104ae00f804f141902de80b84191e7239040db40918aa60f52027c01f012228d4048804f04d602dc2b688ef13aa0cec4a5839f05821f943d0872314461b3c251865f0b9d02460278091028e007c072812b025a0412095c01f01ca04ac19d8105129a159c1cf83830f9e1864390815b1bca29ac0708798825b253424b89ee8257007c19d894d136a14fc5164105803e23c2072c01f13ad0246027826b012202de82490311e1e0c040b683991f260ee40e5837d0c9206ea048c04f0ada039405b8091020a128c1f5814d06760b042b38a9f0237038471441058a0e0d7c51040918ada197c2518105127e02444a2410586760e0c2b3849706be18644f2815b10f502de02780e5016e15b425e865f094604141cf88a4820b0b043f288e3025a1c9c30b877315a90396463811b01ca128c49082c1073e159c58889d30e421c8c2a68de50d9e3e4453480b301c2041208dc56d0cbe128c072c35f139d024616083830a9e02f430b845508da1d1c39586fd0255)))) (q (q (ReplayFast.packedGroup 6 0x1b3c4bd8937005227345088b310ad228540b7888106660ce427589e30c32111450c416f805223741c283b7017a15b41dd902f009e197c3d584af039e26e483688890c3203c407f805f20c505b681880bc828f051c6e0867f1b99051e342867b1b85038e4d1814713e902c62018ffb0801021625280e280530e4c0e983b7010a09745598433055e02c4115827b0051056e0b5818a827b0d6c077412596820492060c13d072a423417d83e3036a0304065837100e621520a7c3b7031a0ac209bc1370835051e35180ea823b024c7fe411784ae3d2c12740eb87a60d4c1d483d106d640c404a80eb2162045c0a3855309463f1483c814f0a6a0644244811d03f5051e4cd83a907a20db41e98585028e090407f82ae828f0ea41e8836d012a42c409a811701d627ac8188147032240dc31290370d8630ec50a4147800a03ac0b641359cba397a08bc99b07520f4404a90b101d60dac8188117026a03142a984a31f8a006c83c85351df104d608b8095080610042c9858f206e19dc5fb4117812a03ac81880931dee011c08684a3022705b400240eb875238d44f5856d01d503ee32a88ec81d740bc0a940e3838a027407d810a812b0d1c538908107a501be2ed8f66805f355c6ae8427176d009e2508112804741dc01186a51d223c5c2f58147047615d41dc81cb00ce34640138e950c5e3c8c5b2826114e9009e011814704761a94033805303ca0e747488627029a207431c87208047009c7c983ab0aea3c3c83b806f06421a840178a71071e05fc86281db01c2008c0778135020a062c0a683f70aca21840ea402781c6009c0e6814d026a027c2509064804f3e4c0758f0f0aea0eac0c28347012602543f8802681c7008c08283ab1bc63c3c0718a73022e199c0ed8f9302b6072c0e18de301c203bc0ea80e50c520e240b7838f1c7629c41be8005037609641d082c7062a1c4c38b86a70d6614a432d416f83aa188c0b7814c81c7076c7c980e10046038c08280ef029a07540e68861218a15940c540e3875641dc5488f5701c638ec002850f03150256005809507bd076e83b81e4839b41dc0f283ab1bc604d4011810501de3e4c07081bb07420f6c38086f910e2075425081c3057a03941638b0b16a9071604e84a5021906c63f784350856366209dc13b01b1069666a8b8d088232fa0cecb8d034231520cdc52f1f7506061d9849c82eb314c5c5819b187105b645581a7033a2dda0acc0d903ca1b74077414f8a623e1a0a1c6ff1ddd04ee07781d5090e0792058c25f018602c422d87e6824715b41b9825d04c21cf47ff405580aa048c15f81e6826b00f401a851f02e5038e7c980eb0772020c3d486e080cf014c15f81e480ab0af416080e2806b00d4787816d1f2603ac2ce848d20ee2aac0378055037e0124127405586a6051a01ac03500aa019a048cfbd086210ac68d405581223e4c0758f0f02da16747508221206215bc09a80550aaa013c379907a826b3e4c0758f0f20620a54824806f1d42077c5ae804e81771c5421584351a5902467c980eb1e1e05b42ce8221094607ec0864067806a003202acf0f02da3e4c1dc81cb00aa0aa4539405583960f1c3239024807b02f401a89f5007a02f40a1839d057e3e4c070856f07722bdc787803500aa019c2aa9057026a382c4dc8ead0e4237bc048816d027607f43be409190f20f6c4294067817a380402a803d02860e7415f8f9301c2284431489e3029e25ec378860680ab00f405e9049110100f605e8f9301d615bc1dc8af71e1e40c40e58067218a05fc2d281850176155402a81fd012212ec0ee8541007a183422e8a730b323b4c18e877a8177284405e806702860e7415f8f9301c218a446e838501760f0c3908def1dc225ea033c9e3017a3fa405e8143073a3e4c07086070e4237bc03388dd20ae05645084067817a050c7c980e100ce28441ce87211bde05661ed897a829f02f4818806f20ae00d40a7888080cf019c05e8eaf0285019e05d80bd028640c425180ff01fa01bc15f839d1422283c314854f192a10dc033820f139902ee0ac80bd218a0ec43c080e1070a050c1ce82bf07861c847188a11143202ec5074159817a11ec2b783b108de05fc01f878101d606142518640829f3a84134804e827708842b78555052604ec24a8ac2806b06042fe81750756378c01190310d4605640a79037105e198c0a9899b0d2e00d462541818756378c4bb80eb004637fc818871f0f8a07b404986a302b22fdc53b8e43206e198c2f5841f0b22054c4cd83ff0c06058c01a8697188d05d61a3877e82df185c15e8d4a829f05647848bf68287053c0a180910009053e818814f02de15bc3d2414f829e40c44d8416f8a3e268a0a7c1432062146442d4143844240c42b78ea11f263c3c075816d052a16740a7882f0d46050c252865f0d1a43044ce8555009620d40274143a062050c4d1414f8a0e3a8481889b282873a84818850d136503ee07d816e81e7163c58a40c78f8e24fa054ca991486066c556403b950a2fda011c0a900460eac2b9846f0302080457b8fc3038a43140ff8391039208543118621095a12540fe803b03b6043402484a70362108454182230c4a33dc6a68dc517da1d7468740a981520e441d580230ae611bc06381db0402071486287c502ea07cc3c286db0d562a0c12940a987220eac011857308de) (q (ReplayFast.packedGroup 6 0x38c2e085bd0b7e163c30b8185081e274c4c48a291cbe398482b81871c8223b44a3829f036e001201bc45f006202a430b846508c61804071832b0b8617042de85bf030a103c4e9898914521b9c82b87ff019a030c4768083128e0a7c00283530696003401b8f7e853f117c092848713d200744d841858c02129a054c24d0b7a180416a4079849a08f401d4031849a16f430080311f4e0b5201dcd9b03ce2f6a018c6011f4e00ec018835508be001414f83b305a6061418e856d0c02090c126859105ba0ba43ff801d01fa01f454880790b4e02a401f857d022a1502174c50f04810b9e5b481e7180d061600683b3053e15b422f832b0d42061416b801d15210b765c381e719710b5e22f8eb9018e2a841204185a0ae06147739075018d00c601d829f0c02038c121824d0b8617042de8fa705aa185c006804f20ae262409f803085ab00f40ef8bd0853f09342e086010d4a117c253829e8077117c3008353000a124c1a3803a85a715b42c8858f1f8e3c3c5b286a085a30c1408540a98fc2010c054401f889a03ac2e0801e830b40ac2aa8a37001a26341608bf3030a288a167cb8b03ba00f40f98cd3195e1ebc65e42cb8cfe359a164cc4505c2367a162c1e71b390afe0748e19056d089e562803d044d0aee6cf8bdf03ce361215ccd7903e62f1207dc0fb118d0ade0da8be503e6369215ac04f00190ace3e189e485630ac45e1820117c90ac601e81dd1b150aae1558bd103be2f0a155c03d03e635da154c29d1b150a9e6398f9b00722efa150c8b50c2e238a14fcd89007a2f8a113c2271711097e7f9879f0219096612c857d046b097c663413d80ce326209dc1e7177504c609e81b1155604c409d413d80a604f40d8413180a606c4098813d87da08d402741318362014c09e80d507da04c4027413d83622aac06c814d00a604f40f241b1847604141f6802300a605cc06c81b103150a7610081df1b490a66011829581b205740dd428b9c56034435542878b42401c55f4285997232ac0f08cc685072f8c0f38da284f707cc0ef8ba484430804110427597d208045e5422784022e0a105cb8503be2e0a0ffc00f0d06327a0fecfb51e7e13720fccd871b42079c5f041cb8486072a03ec0ab00f9072e12486b08293414c0a6407d88ea117200bcc6d03f201f41268243039607f40ff81f3007a34d40a48cfd1a3616fc2ef8fdf0cc230046988df30b321de469780170b6a082c30283f10dc619a42dc41ff839607fc5cc8ba717660a0c33d8ba5176217047ef86611be62d9c5d78599044e1de45d642278bc2018c0fc85b50416181437186ed0bb219a411341fd839617940fe8ba703be3ba45d241fd8bca07cc01e8ee91a35072e5d481f31a550526699867b1a6901f62f38c6d049a090c03e8b991e4e2e9401c85bb17523f2c5b686030b7a16fc5d68bb10cf62ecc5da81490d222eba0a4c1f90bb6016c30286ef0dea05247d7407d848600f403e8f2719f501f613a803d0bce02f463681f91e4e34747e58c1b0c0637cc2de8d250cf6349c0e58bff0d2201f20e5c5e71be6349433d8d270c0616f46908fcb160a090c0ff80bd03fa072c13d800503c6223423a84f10c1509ee60d83510d22348c15985db00b60a8c30286f5029226420e5c4f50bce180c2c98df3039600141a9834b0cee103c35241cb83963e9a13ac03d1e4e34a203ec07d0d761ae473286ed0416016c6a540418082100c2c7841a84e31a94677426d97020684626426986be0412133c2151651060e24981fd030509461288cbb03be32b212fc2011955096665b820119b509460f682011951092e6cf81df1b09091e2a8901a8483185c4c6422183da346a107c42107dd00062108000807b10c401e4201885e00f20ffc515007907f6286803c83e710ac01e41ed885200f20f3c42700790786212803c83bf108c01e41dd886a00f2098c351026101861cb8060809f0eec02741db819a1902037c2bd0a65016e02d806e83a7033442240bb870e1a1a048c03d012239fc05d41518d1600640a841cf8a2e00f2092c3a302ba0494290847c824b049433d82a0839b18442a041cb88ea183a0cacecf1ddd022e049808b003504660df81950009045608a8119022706dc08941c388f211740578102836b17f401e41b1870a41d20c9c1a10fb63182017c02f0079006600c801301f106361688453007905fe17f886a82df06440af8c6482db06440af8c5882c705ac0c94145829a046e07787bd03c9007e00f840701a60432075c451036200f2074c1630079038e1f4803c817b147c01ec11b13ea05fc01e814511ba038c523854f141e2cc450a80bd08e6143c50c40e3939a038c0b788810a322852071c0e302da03a2071c0bd0d4603ac7a1403d807a1b346f28937142202f408d8e8901c505fe440816fa05a05b635180bc828b051481580bc828b27d408dc11b007a24dc36e8a108237268c0b782c1017a046c0b7826b0946188c0bf8a0e8237063450780bd0aa605140b6839f02de22042818eef0e4228646f2811b14d5051605e818d02da0e7c0b78383067e2a845078a1914220b047788569142a0ccc54f814513c6038446e882b0b1106360b782c108be05bc13581858c4605fe30b8c9282db05b449b416f817a05bc82b897a82df05bc39188dd070a05b44bd893700521f3419d89cc82df23741c2816d017a) (ReplayFast.packedGroup 6 0x6142f1869a8073035401c406780ce138c352811d0b86180c2f18c9919c618cc673411d803a019c25084e30619033e352823b194d019e00e85c30046013410e81d70012001c08e80cf0942040c73180f90a6e09043528e1b111e019a120c3a90275007600e8241075a0f341c681d70231090600e86a504cd007683886a520d200741018ca6803b04c41d9801d072e034451b82910a5a30c4130873c841b09ec01e8ba684172c9c34d420981a63faa0fcc0d105d5073668c835101b5054612a80bf0399024e049815083472ddc0d1826c83df3fdc7dc8d3a83a30cf419b81d083af093c12a8049213d06ae03d81ab04d90736115801a838f171c39d41939fde0a3c2e38f56830f077401e8d8c830b005470e4153873e21220a8c047021904ee00a8482819b173476e40cb9a6e078469440678c4a088c03340839ac204ec6ad401f821a032c08581b7052601c400f40178446189400b4079974a2e9c0f08baa80c707cc0f681df16fe32443e88c8a807700ec224805d8bc6016e00a8602807710fc04f803680733ecc3524037853a0aa40f68d76805f32bc0ef8cbc802b03342e0860100723bfc12285bd007600dc03c801503f21a44319808317b9005606685bf0b82180401c8eff048a0aec00a867d005d00e603c85c3019a31cc00a85c10b7a16fc300858f00ba35946c08db51a1200e47e986e30dda018c20d830517b6308c794805b0d223382031c015019a16f402e8d650b7e36d42e18c730b82360401c8fd30dc61bb468486011b36018c51d81851e0a054a02ec079019a00542df805d02a21a446898d3f0cfa35020a8c05d0b86033463980150b8216fc300858f0b5a061c20d83051cc20a9c0a88193038e016c60f8c250e1230320e3c03d173d016e02d803d17b9064e6838d8300b630820a8c6ef1cca08340a886ef1cca08340c9803d176d064e16d8ccc830f170430081859a3a077c695405d8b5a16fc2de85c1002a03342e18c7304ee017437186ed0b1e1804127841b00f2061440886331b3a28ec685418595221a4414b8c7f147636846ae867d1b3d017602e820902a33f3c6ab40798b86033463980150b8216f42df86010b1e0544127841b1b6e36246868d431b46017437186330dda01e46dd4153852e2a446d94151819a170430082451dfe054201bc0371a3905461418d8880bb00e402e82631fa634fc13b8db48247079415e814c819b18042df85bd0b82033409184a3013602f40024123894e040404d87f903c5033630081231dfe0332091c0150c02163c3bd40cd8b8202a2061c02b05e63f4a033c06717e102a6105803d03e632a2051c0af014e123a033cd9703ce36b2018c03103e600f46be403197ae077c5e54017802e2f1c0ef8bd4802f07cc01e8d7a802b028c30085bf0b7a170c12680c3002e3984018824300ce16b401e8b9717422de45f6803909860fcc39786ed00b600545f58ce10d222fba00bc0a30c0200f40518017049a170c2df85ad16fa02a45c740678146180401e80a300ce030c7e58017049a170c2de85bf0b5a2dac5b780a916e1028e03380c31f9617046088123019a005c12185c30b8216f46578c6f18fa00ac80086330dc632c437686910146071a0a5c02b05e64002091c24d0b822e0a066c5c1196d030e06685c1018632a2066c0170b7a170412680c302462f0c2df8bc7019a18cc5e286910cf62f22091c60103e50336061824d0b822f2c6be85bd0b82030c6c980c30b86170467986010b82005c06180cd0056400437186ed14761e6c14b8a911b2903361218d05049a07cc5ce40c38c0200f400b824d0b8616f42df85ad01862e545ea8bd1015300e405440c38c02077a033c5c3049a17041538c73002e090c2de85bf0c0216b40618067019a2f6c054d00109861ba439980a8819b00f4061c0c31b022efc683900104ee1b8c37486ed0d7a1e6c6c18f611842071c80985df039e361c7a8819281870b745df81f31ae502a601883f2807700ec6c04083858a360a03cca3b052e2a4200bc5c30c02005a033c03d17bd00de5d481e71a5500c60338037006216f430080e30b1e01e42b68351068616fc2de824d0b86170430080830dce1ffc75f80d100522a443508a85081e1ea44a38a291362054417740838c2e163c2c989890f86103c1208677082e19ac0fc4067806e117c0188351000a0d342df860101c617040338617001a020c2be857b015226242078a1709be07bc16b40a986a20d0c2e185c10b7a16fc37387ff019a030c75f85b70726034401487e3039a2a4479d86a1081e2a12041c5bd0b8616fc1a6800d08be0d4400285c10b22185c0a580831312103c50b82d68107048c6ef40678c0216f422f824d059d00de3008031069a16f422f85c30d4a129c22f8db71696350c10a80670dce29ea018c601049a17042de85bf006e00c404180a909be088a054cd3f1b6a0aec31986bf1b71020e30085bf0b7a170412680370b8631cc018811f0106008c22f832b00760aec2318465042a0b9c07280d901a20b7c08281d70d9e1c8c3e7805306a60d1c0028125037500c62e1803718e600c430080e3049a17042de85bf0ad6103c054803b0576119430b82e713a60614021898901a2054c0ab81af1601061616482e103ce2dd2054c0370c02020e126858f05a100de300845f049a16f41678601049a117c01b8fcb0062))) (q (q (ReplayFast.packedGroup 6 0x9e42b8860f1ac635a43ef8c04804f18dc0da84a1191d00860a680230236036200bc01707762b9200bc2c1029900060b98001003a008c010873109222ba42ad80d31bb636a4090812f002e009c08184330a762a44202821d014607d2013cda9025e376c069855b0b3a00ac062853b1ebd005e000802109221cc400b8026805736a40978ae9011203fc0224021802e0074010802b042a188c3528d4f1b8e18d46de402b8042000400b875b1ca2009e00e86a50446189406d8dc10c6a372a010c001003a0084362839701a239443a481f90136129c0c985ed089d0086311821500ae005e0008e2b01020012000c17300421ddc0109053029a03940108017012a06ec0108017020a009c000836d1bc1009e00e80a5214900060109053009a081401180d90746041410d8331002e0ea400e809b06a6009c1158001005606a40168d59177200e42d5813503ce357a01cc01d042a188c6b3402d803a06d431b85ab0c460b2c0de844f083e3382015c331058e0e2c25e86550d5e1894591826f05c9000619882c7003a2e8c68a8d110bf606d401680010d7638b44df80bb041d005e01081e5002e0d4c0a482bd037603941988c88802f00840be81e520a605340109053003a0d2404d8257009a08140138231043e3eb41bf81050046096c15e80d903d2062c1d285670056185410a801701c20a9438087050df21b7c13e81eb016602e405a816902ca217c230830500f1005e117809b110e040c20e8219002d00ae01180d9057a096c102827f0dee37bc03780ee804304c401581051f1e013c01c8053029a008c0fb82030d4a007484d82c10e4606ec13480e51a92073438581d5058e00840da404f80ce00e4056801d01360d4410b40398072019a015c02300a6056402a813100a2014c02780ad0b5a15c4352909d04d6007404d8be904261f6467a90050056309c372901280ab04c40288053009e15c435283b70d3a199c056801d036a02740dd80e50626087c3ec4051803a09ca013c01d0136200a00ec01d0486008c028802700b201541d6807f020a026406c405989c6015600e8243004e033a028c01d04520144033801d047e03c40988051803a08a4013802301b205cc287818b028a00742f48229047e0e3c18587fa804f00742f4805100b608a40288055003a08fc04d806518da05f47f68349045e0194829819909a6009c10a86231a2e2eb46978059018635340418624804f008c0138887003207ea041c34920a6043c10a8623037a345c769868319c10196829812280ab01440be801d047e090c032805510f603c40bc812a80cb007412186a5047e026c0cc8271176a346401580010d7639947e98d5300ca1a0c6aa4065802a014400e83211ae203dc76e405f841a09ec68d405180a2414c1dd801d048a17a411f83ad069e005412186030182393c14b80650206043409080ed08860854311811900be088c3128cf71a9a36441618c0a80cb03cc00e85e9002a180c0288083075a0d3c121836701820f34829802301fa043c6e8805f0c46019411280e70ae205ec71440fda0a621cc0ec8dd081e7007412180fc818301cc1664083a05a014600e8245048608fc02881090d4a020c67880c10405020e07980510106047408483b7003a0054122819909a604445bd8c6300b2052c0928c6a823b008c08e82c10312058c0e0411d804604cc0b3816b033d0446011801d021208ac028819702220472092cafb0416187a08ec01d048609140df4083803a04241158051047e090c122802318da020c0cb81110d4a346462082d901ca030606080388107014435280828213014400e80f30bd2393c03986a500aa020e0418c5c80a3007411f8243002a03cc12281990bd215c405686030d4a38dc727805515a62ed468c805100e631b48288d710186354a079c01d048603ca056c6a5015903ce00e823f002a091407981090942045a079c11d003a03cc1158015048a008c08c86a5022202b40cb411d803a03f612281bc81e7007412285e91c9e01cc0de40f1872e03446ed86aa803b007404d8015013e180c0c285990bc6060c34c83e50d49020e01180d902b606ea01cc02301b200340dd818b009e159c0b5802902a6053200ec01d0072020c0788e2b0722092414582150c46048c64940f18106007406bc105014b008c06c8347069a0d4c04cc1bb01ca04940b940838d4a04f401cc01d00720924041828f0dce097457c82af071e03f41864083829a020c00682c115c9020e01180d9002a007401c8cc5075202541a980e5037605cc092815d020a07241ac8e2b0722085404c8083055e0df40a780f10c8a3934052822318d102b61db80d68133005400e86a506a6020c0a78cc506ee026425a85710cda19341e48625015a1eb40858e6309f5026600e80390d4a0d4c04a802302be064462940838bfe09940c140398b7a020c1168f2f1eae03540138602803b00742de80390132020e0798082813300e4127801d0b7a0a241168f2f0ef6009c7ab40838c7e053a01cc039049e007430a80250b7a047414490690422043408185391f961a940f28083004e2bfc096823b040606f473d83b3063e0262096cd6f1a320a6c68140838d4a180c0c280830bc639ec101411d8072019e02a8ae48073093c00e90710c4603cc271877b090a009a00ec24f0b86007403380d5021a04b425080390c06) (ReplayFast.packedGroup 6 0x40403080591fbe00045c481f3197500063b4859100fa163c79a8e671fe6397c1ee806b00fe12bc00081c906de0dec1468f8a80e701a40418b0d175607cc0398d2c810701a40ee8a4503da2e9c039ce5f07ba01d40358f331df9013e31380b10c6234b40f98baa808301640308034804b019401287d72086013c0208622809f08f414240258c2a399c75e901d1c321dc403981130016001c04190430fae149c0128e5f0632013c01a8b1281073af403bc06900f101ce80e87710231013e02980511eb20a02020d04300821dc43eb841b04a1010630a80250fae410c02880390002010401a801d15da0a0480e85c71e6a133408b825302260c640274041860a3bfc1198102807b010468f803d175501be66a81dd1719013e181835480930ae401e8bd2802b080431a8d8e801f003c0508015204e0124050841b03fe10441a890c28093028403584af016a06b434a4015801e0284128400f8142005430185e7030a093400786831935006e00d804906a20b3427c800f0d063272024c01b0067179c02d401b806601bc040804d003620d473f401b802a01ac04a84fb00ae3c0400c80e70036023c226403380d6050404a84fd035a0084226801a8043170404c401b80d6016c0c2880680330204026802100361f5c02d803306a20062019c081009a006c0278623037a04340b881d2803702040378021003606340d981ad013a3d8c3b74021804201bc040804d08790086010803303720204026806f038e013c024844b01821a24125404f8fae028402d404989f20322019c081009a01bc0e380a1049a02ea010c02100de02040498e6a804306fc0db8171012a01ac3608081009a06342de8aff0c461f5c30187eb049213e458c8369007e1f2a00cc06b01160064311401b809639aa00cc0a1035e02743db808100de021c787866d03b6055c735818d0b7a090c0a780190215004e04680a7021500460098011109d004e04d8035006606bc0098095031a024c05c825e8027026c01a8033035e3d4403a83511dfe397c80b82530b1e01ac0b884f31cce041c05a90c30026087400487b901761502009c107042200fc00d8103015e00040a34011806a026c0de835106a600442cd858f0be217d4381825300920874010865d0026020c15a4013816e055c035811509fd004601a8e5f013606f41a983510656047c01a80110026001c03b8253040a399c158841700d601cc0ab81c9009e008410e8795001a0acc2c88381058e117417185410e1e1c2c254874f0e4603d4160898913021954071854b099501ce0358083019a3bf201ac09b003a399c12b835106a600d435681af027e168c15a4035813603ac00e8e6704a6095c1a580c306a2213c01a801d1cce094c03980890f7e065c200811501710226039801d0146011c081900501120244058c2b70c6e18cc6d381f317cd022603480b1011212bc3cb40c38136185470c87d70502407401c80250016001c3b38e4f20ee02c40cb806b09a103066ab81df1ab900b6100802c817f30741008c1a800332cc00040bb84b2000205cc247000102d67ca8000816307f400040ad97e60002052c1610001028e0588000810f021c0004085810a000204ec143000102660ca8000812b066c000408d838a0002045c3eb0001022652c80008107103c00040819dde000203fd037000101e676c800080df3bc4000406b8ad60002034c5510001019e2b7800080cb1a8c0004061894a000202cc4a30001015e2c2800080ab160400040538afa0002028c57b0001013e2aa8000809b154c00040459972077c655404183ba08045d240398c12070a016c001094610fc0208d210c62348a015c00117e60012014c0010ada0edc09d4021a0ae000200ec44f01d1005e0d581a2800300840008199003a06c400b838f14e20072010c01d074e007400083ed03e2394400b401d804200040cc81d1003a0d54571401d802e0eb470b801d01ad009e2f68023804e397a00ec021000206641d680290ae2005c1c78023039203447158ff71c6a018472881271c960a1c2738775002e00040cc801d01ba0f9410387d9013e078a014c017000200a472881f0805304140528e17002d008627186a509c6008409e402780d60232010c029002f008400b8095075200ac0828027004a00040cc801d0072031402280990a320e3405281a9017e00b4026813901160542026c17f05fe4162016c0010042005c04a8045003a066401581050132029405f851903520e3401c80c5005a0ea401380250cae196428784b1046e062c1f289251d6e081a022c02301b100e60158105029a03bc26381d4805b008c06c8021002e02540158105000206641e78098802f005c029402b802e00347158623004e324c00b800d004e38ac311801d19a6009c00b800d1c56188c31a8cdd002e0034010809500020664011802706b20ea403f82951c56188c015802d1dee378c0f780250d22082467086790072156430e403981ca00040cc81a90ca234ec094402d8ae2000400e8c6518b206d431a8c67013e1a440ba8ce11dfa412c33c8c68805706ec0118001052a066400e818b032205b40b7866b0c6a33843488c66804f005c10a80271c560032013c2150042005c0008199003a008c08280d9001a05340778095071615a414c81bb1d161b64367806903520cdc05280271636317c68a81910c66)) (q (ReplayFast.packedGroup 5 0x23405980151002167c07d401580160cac001808d016600542cf82a1116a0b046a64015928e031c6c884c5189100460008003011a026c08580ad10161f72007c0652059002e0428002801303ac226804b0041001e021801301bd0016000834b2125000e00180ad000201dc12f40038006000400285e70089001602d8003846a00060308001013600ca000c00100b2018408180150006001402f8031004a005a002c00f000201640308023012e12ac2cc871b0021000e00a80610006163c2e085c700460072001c0150002040c007805900c21c0c20180090016001c001802900220f74013800500b500a638d87b9216616647aa8df30039009e02c8113002a003c03480610082063c0338055004a0076037804f056d0056030805d004e0004081805900c2005415682531cce007200ac0270002040c02c80611522007473384030bde001c014868a801f0184007805d002a01643eb806100b6003a00ac00f002a003c2fb806100b200d41ff802d002e01ec01781a50c6632f2017c02f0c66077c658402d80c201640318c8c802b00042208fcb0205003e03080371dfe1024016801500b200d41ff8001007235146018d1f004600f467f84650bda03fc79c800f017e351c09b802b0546073c4d24039806e00b400a80271c4100de0308059006a0ffc128402d802a018402c802519b500560308059006a0ffc00a80250fae00b401180cb0c6a00e2016c0591ead00560308015005a00ec158402d8c6e01840138220802b018400a86310c6e0804691401580c200dc1588015005900e66ca81e11b5500d62c7805900c2008c02d8035006702f4015402780020184013402980ce094c12b82391c9d008e00080610045004603580691cdd0016000810300b217942f3806114e600a43458f890151000603080050002040403580111f4e01440184011800a01440084005800a014c000810100c200e401980308073014c008c001020201840c38274800b004403e859902020004030800500b60072002c07d0b32164402c8feb020200e4055800100c21ee420b8075216a3874158803d008e01fc00240478202020a008c01100e6018402d85e30bce0004080805f002f0aac319804903be0ae2008c011005601cc023800102020184158803d003a005c80b8f7b010718cc0ce401780c20004080801d1dfe016408a802b095e13cc089804302aa005c08982f104a50046039800102020164030801d0106105c7bd858f0b320604008408380c2016403fc17d002101ce0308059004a0152023c54106ea000408080610276089a000cfdf00c201647f980010ed2164403e858f008e040403982bf0c6e) (ReplayFast.packedGroup 3 0x2000c086810b170e00140d081a718a2089461b4005800a00aa001c09f000500160008079009a026c003818d00123fbc001808d01d6184c005843b000a1baa004c00100ed001e0008077001a213c000809b0006007c0468009015a001a004c0090002026c001800d109e0234021810b01aa202c3a8400980060234006884f0086000404d801f0026015c085800b1d42029400c809d0012037c3488071039603e2006c09b0002000c009810b011a003c112806d002205dc04080a5003205c4043801b0d6a150c01f8093001a1894005832b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24214 : (runProg 6 (evenMask 217) (s24214,get4 s24214 0) p24214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h40 h44 h56 h60 h62 h64 h72 h80 h84 h88 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s24214 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4547 u62 62) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5726 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1760,(R Z6973 u88 88),Z1760,Z1760⟩,(R u84 Z2670 84)⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z5019 u62 62) u126 126),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1119,Z6114,Z1119,Z1119⟩,⟨Z1964,(R (R Z7418 u16 16) u80 80),Z1964,Z1964⟩,(R u60 Z3061 60)⟩,⟨⟨(R u72 Z392 72),Z5215,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1357,Z6442,Z1357,Z1357⟩,⟨(R Z2239 u108 108),(R Z7575 u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3538⟩,⟨⟨Z551,(R (R Z5479 u62 62) u126 126),Z551,Z551⟩,⟨(R u29 Z1501 29),(R (R Z6782 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7743 u40 40),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4666 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z957 u20 20),(R (R Z5800 u62 62) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1818,(R Z7129 u40 40),Z1818,Z1818⟩,(R Z2783 u120 120)⟩,⟨⟨(R u84 Z187 84),Z5066,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1165,Z6190,Z1165,Z1165⟩,⟨(R u72 Z2069 72),(R (R Z7439 u16 16) u80 80),(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z460,(R (R Z5245 u62 62) u126 126),Z460,Z460⟩,⟨Z1406,Z6522,Z1406,Z1406⟩,⟨(R u45 Z2297 45),(R Z7647 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3614⟩,⟨⟨(R u44 Z574 44),(R (R Z5540 u62 62) u126 126),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1564 29),Z6813,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),(R Z7774 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4925,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1023 84),Z5954,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1854,(R (R Z7237 u64 64) u88 88),Z1854,Z1854⟩,(R u113 Z2921 113)⟩,⟨⟨(R u72 Z275 72),Z5117,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u56 Z1216 56),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u44 Z2140 44),(R (R Z7458 u16 16) u80 80),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3373⟩,⟨⟨Z499,(R Z5285 u103 103),Z499,Z499⟩,⟨Z1440,(R Z6606 u40 40),Z1440,Z1440⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7665 u40 40) u88 88),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3671⟩,⟨⟨Z618,Z5599,Z618,Z618⟩,⟨(R (R Z1629 u16 16) u64 64),Z6842,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R Z7841 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R (R Z4248 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4981,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),Z6050,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1931,(R Z7354 u40 40),Z1931,Z1931⟩,(R Z2996 u124 124)⟩,⟨⟨Z300,Z5159,Z300,Z300⟩,⟨Z1327,(R Z6354 u88 88),Z1327,Z1327⟩,⟨Z2187,(R (R Z7481 u16 16) u80 80),Z2187,Z2187⟩,Z3467⟩,⟨⟨Z522,(R (R Z5441 u62 62) u126 126),Z522,Z522⟩,⟨(R u29 Z1476 29),Z6694,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2384 45),(R Z7704 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3758⟩,⟨⟨(R Z721 u80 80),(R (R Z5661 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6861 u40 40),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2591 49),Z4384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4583 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z905 u20 20),Z5738,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1765,Z7022,Z1765,Z1765⟩,(R u113 Z2713 113)⟩,⟨⟨(R u72 Z172 72),(R Z5030 u103 103),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1140,Z6134,Z1140,Z1140⟩,⟨Z1972,(R (R (R Z7423 u16 16) u80 80) u88 88),Z1972,Z1972⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z5223,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1362,(R (R Z6462 u40 40) u88 88),Z1362,Z1362⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z7607 u40 40),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3546⟩,⟨⟨Z557,(R (R Z5492 u62 62) u126 126),Z557,Z557⟩,⟨(R u29 Z1506 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),(R (R Z7747 u40 40) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4687 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z967 84),(R (R (R Z5821 u62 62) u103 103) u126 126),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u44 Z1826 44),(R (R Z7173 u16 16) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u56 Z2797 56)⟩,⟨⟨(R u65 Z226 65),Z5089,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1172,Z6214,Z1172,Z1172⟩,⟨Z2083,(R (R Z7444 u16 16) u80 80),Z2083,Z2083⟩,Z3318⟩,⟨⟨Z475,Z5259,Z475,Z475⟩,⟨Z1412,Z6546,Z1412,Z1412⟩,⟨(R u45 Z2304 45),(R (R Z7651 u64 64) u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3618⟩,⟨⟨(R u44 Z581 44),(R (R Z5557 u62 62) u126 126),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1581 93),(R (R Z6821 u40 40) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),(R Z7786 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4929 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1030 84),Z5990,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1863,Z7284,Z1863,Z1863⟩,(R u113 Z2934 113)⟩,⟨⟨Z282,Z5129,Z282,Z282⟩,⟨(R u93 Z1281 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,(R (R (R Z7463 u16 16) u40 40) u80 80),Z2156,Z2156⟩,Z3385⟩,⟨⟨Z503,Z5298,Z503,Z503⟩,⟨Z1445,(R Z6618 u40 40),Z1445,Z1445⟩,⟨(R u45 Z2333 45),(R (R Z7677 u64 64) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3680⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5606 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1639,Z6846,Z1639,Z1639⟩,⟨(R u113 Z2555 113),(R Z7847 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4996,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1091,Z6066,Z1091,Z1091⟩,⟨(R Z1946 u40 40),Z7389,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u60 Z3003 60)⟩,⟨⟨(R Z323 u8 8),(R (R (R Z5170 u62 62) u103 103) u126 126),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1335,Z6382,Z1335,Z1335⟩,⟨(R u44 Z2198 44),(R (R Z7486 u16 16) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3495⟩,⟨⟨Z530,(R (R Z5452 u62 62) u126 126),Z530,Z530⟩,⟨(R u93 Z1484 93),(R Z6723 u40 40),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2397 45),Z7719,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3763⟩,⟨⟨(R Z748 u16 16),(R (R Z5691 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1723,(R Z6873 u64 64),Z1723,Z1723⟩,(R u113 Z2605 113),(R (R Z4415 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4615 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z921 84),(R (R (R Z5766 u62 62) u103 103) u126 126),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1788,(R (R Z7072 u16 16) u80 80),Z1788,Z1788⟩,(R u113 Z2726 113)⟩,⟨⟨(R u72 Z178 72),(R (R Z5040 u62 62) u126 126),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1145 u88 88),Z6154,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1976,(R (R (R Z7428 u16 16) u80 80) u88 88),Z1976,Z1976⟩,(R u127 Z3242 127)⟩,⟨⟨(R u65 Z434 65),Z5228,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R Z6478 u88 88),Z1381,Z1381⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z7633 u88 88),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3572⟩,⟨⟨Z561,Z5514,Z561,Z561⟩,⟨(R u93 Z1529 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),Z7760,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z4092 u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4703 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z971 84),(R (R Z5841 u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u44 Z1833 44),(R (R Z7191 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u56 Z2841 56)⟩,⟨⟨Z244,Z5095,Z244,Z244⟩,⟨(R Z1196 u88 88),Z6258,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z7449 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3328⟩,⟨⟨Z488,Z5263,Z488,Z488⟩,⟨(R u60 Z1417 60),Z6562,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2315 109),(R Z7656 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3633⟩,⟨⟨Z599,(R (R Z5570 u62 62) u126 126),Z599,Z599⟩,⟨(R u93 Z1591 93),(R Z6826 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2526 49),(R Z7804 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z4193⟩⟩,⟨⟨⟨Z88,(R (R Z4935 u62 62) u126 126),Z88,Z88⟩,⟨(R (R u84 Z1037 84) u88 88),Z6014,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1869 u108 108),(R (R (R Z7299 u16 16) u40 40) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u60 Z2950 60)⟩,⟨⟨(R u72 Z287 72),(R Z5140 u103 103),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1293 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2179,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z2179,Z2179⟩,Z3454⟩,⟨⟨Z507,Z5421,Z507,Z507⟩,⟨(R u84 Z1453 84),Z6662,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2356 109),(R Z7685 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3688⟩,⟨⟨Z671,(R (R (R Z5630 u62 62) u103 103) u126 126),Z671,Z671⟩,⟨(R (R Z1656 u80 80) u88 88),Z6851,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2575,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5004 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1102,Z6082,Z1102,Z1102⟩,⟨Z1951,(R (R Z7402 u16 16) u80 80),Z1951,Z1951⟩,(R u127 Z3042 127)⟩,⟨⟨(R u72 Z332 72),(R (R Z5185 u62 62) u126 126),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1347,(R Z6402 u88 88),Z1347,Z1347⟩,⟨Z2229,(R Z7521 u64 64),Z2229,Z2229⟩,Z3501⟩,⟨⟨Z542,Z5458,Z542,Z542⟩,⟨(R u93 Z1489 93),Z6745,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7730,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3827⟩,⟨⟨(R Z772 u80 80),Z5710,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1736,(R Z6882 u64 64),Z1736,Z1736⟩,(R u113 Z2615 113),(R (R Z4462 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4642 u62 62) u103 103) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R (R Z5777 u62 62) u126 126),Z926,Z926⟩,⟨(R Z1813 u103 103),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2770⟩,⟨⟨Z182,Z5058,Z182,Z182⟩,⟨Z1154,(R (R Z6174 u16 16) u80 80),Z1154,Z1154⟩,⟨(R Z1999 u40 40),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u65 Z447 65),Z5238,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R Z6502 u40 40),Z1394,Z1394⟩,⟨(R u60 (R u44 Z2258 44) 60),(R (R Z7642 u64 64) u88 88),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3589⟩,⟨⟨Z565,(R (R Z5530 u62 62) u126 126),Z565,Z565⟩,⟨(R Z1552 u126 126),(R Z6806 u88 88),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2511 113),(R Z7770 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z4113 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4911,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z988,Z5915,Z988,Z988⟩,⟨Z1847,(R (R Z7197 u16 16) u80 80),Z1847,Z1847⟩,(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,⟨⟨Z264,Z5106,Z264,Z264⟩,⟨Z1200,Z6282,Z1200,Z1200⟩,⟨(R u109 Z2128 109),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3351⟩,⟨⟨Z495,(R Z5277 u103 103),Z495,Z495⟩,⟨Z1425,Z6586,Z1425,Z1425⟩,⟨(R u109 Z2321 109),(R (R Z7661 u40 40) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3644⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5588,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6833,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2531 49),(R Z7812 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z4220⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4968,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1042,Z6034,Z1042,Z1042⟩,⟨(R u109 Z1906 109),(R Z7338 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2992⟩,⟨⟨Z291,(R Z5149 u103 103),Z291,Z291⟩,⟨Z1321,(R (R Z6342 u16 16) u80 80),Z1321,Z1321⟩,⟨(R Z2183 u108 108),(R (R Z7477 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3462⟩,⟨⟨Z511,(R (R Z5429 u62 62) u126 126),Z511,Z511⟩,⟨(R u29 Z1470 29),Z6678,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2362 109),Z7691,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3738⟩,⟨⟨Z714,Z5653,Z714,Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6857 u40 40),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2587 49),(R (R Z4364 u62 62) u126 126)⟩⟩,⟨⟨⟨Z139,(R Z5013 u103 103),Z139,Z139⟩,⟨Z1111,(R Z6098 u64 64),Z1111,Z1111⟩,⟨Z1960,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1960,Z1960⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z352 u103 103),Z5211,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1353,Z6426,Z1353,Z1353⟩,⟨Z2235,(R Z7565 u64 64),Z2235,Z2235⟩,Z3528⟩,⟨⟨Z546,(R Z5465 u103 103),Z546,Z546⟩,⟨(R u93 Z1494 93),Z6774,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z7737,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3861⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5718,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1752,(R (R (R Z6938 u16 16) u40 40) u80 80),Z1752,Z1752⟩,(R u60 (R u56 Z2633 56) 60),(R (R Z4507 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4548 u62 62) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5730 u62 62) u103 103) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1761,(R Z6976 u88 88),Z1761,Z1761⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R Z165 u20 20),Z5023,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1128,Z6118,Z1128,Z1128⟩,⟨Z1966,(R (R Z7419 u16 16) u80 80),Z1966,Z1966⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5216,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1358,(R Z6446 u64 64),Z1358,Z1358⟩,⟨(R Z2240 u108 108),(R Z7587 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3540⟩,⟨⟨Z554,(R Z5481 u103 103),Z554,Z554⟩,⟨(R u29 Z1502 29),(R (R Z6783 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2485 u80 80),(R Z7744 u40 40),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4667 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z958 u20 20),(R (R Z5805 u62 62) u126 126),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u44 Z1820 44),(R Z7147 u40 40),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z194,Z5068,Z194,Z194⟩,⟨Z1167,Z6194,Z1167,Z1167⟩,⟨(R u72 Z2071 72),(R (R Z7441 u16 16) u80 80),(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u127 Z3300 127)⟩,⟨⟨Z465,Z5247,Z465,Z465⟩,⟨Z1407,Z6523,Z1407,Z1407⟩,⟨(R u45 Z2299 45),(R Z7648 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3615⟩,⟨⟨(R u44 Z575 44),(R (R Z5549 u62 62) u126 126),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1565 29),(R Z6818 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),(R (R Z7775 u40 40) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4926,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1024 84),(R (R Z5970 u16 16) u80 80),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1856,Z7245,Z1856,Z1856⟩,(R u113 Z2927 113)⟩,⟨⟨(R u72 Z276 72),Z5118,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z6306 u16 16) u80 80),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u44 Z2150 44),(R (R Z7459 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3375⟩,⟨⟨Z500,(R Z5286 u103 103),Z500,Z500⟩,⟨(R u84 Z1441 84),(R Z6610 u40 40),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2329,(R (R (R Z7666 u40 40) u64 64) u88 88),Z2329,Z2329⟩,Z3672⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5600 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6843,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),(R Z7842 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4314⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4989 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R Z6054 u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1941,(R Z7369 u64 64),Z1941,Z1941⟩,(R Z2997 u126 126)⟩,⟨⟨Z316,(R (R Z5163 u62 62) u126 126),Z316,Z316⟩,⟨Z1328,Z6362,Z1328,Z1328⟩,⟨(R Z2188 u108 108),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3488⟩,⟨⟨Z524,Z5443,Z524,Z524⟩,⟨(R u29 Z1477 29),Z6702,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),(R Z7706 u40 40),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3759⟩,⟨⟨Z722,(R (R Z5670 u62 62) u126 126),Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6862 u40 40) u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2602 113),Z4388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4584 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z906 u20 20),(R (R Z5741 u62 62) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1770,Z7028,Z1770,Z1770⟩,(R u113 Z2714 113)⟩,⟨⟨(R u84 (R u72 Z173 72) 84),(R (R (R Z5034 u62 62) u103 103) u126 126),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨(R Z1142 u88 88),(R Z6138 u40 40),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1973,(R (R (R Z7424 u16 16) u80 80) u88 88),Z1973,Z1973⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z5224,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1368,(R (R Z6463 u40 40) u88 88),Z1368,Z1368⟩,⟨(R u44 Z2249 44),(R Z7608 u40 40),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3564⟩,⟨⟨Z558,Z5494,Z558,Z558⟩,⟨(R u29 Z1508 29),(R (R Z6788 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2497 49),Z7754,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z4079⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4688 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z968 84),(R (R (R Z5826 u62 62) u103 103) u126 126),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u44 Z1827 44),(R (R Z7188 u16 16) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u127 Z2828 127)⟩,⟨⟨(R u65 Z227 65),Z5090,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1190,Z6218,Z1190,Z1190⟩,⟨(R u45 Z2084 45),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3319⟩,⟨⟨Z476,(R Z5260 u103 103),Z476,Z476⟩,⟨Z1413,Z6550,Z1413,Z1413⟩,⟨(R u45 Z2312 45),(R (R Z7652 u40 40) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3619⟩,⟨⟨(R u44 Z585 44),(R Z5560 u103 103),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1582 93),(R Z6823 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),(R Z7793 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R Z4182 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4930,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1031 84),Z5994,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1865 u108 108),(R Z7291 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u72 Z284 72),Z5131,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1286 93),(R (R Z6315 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2161,(R (R (R Z7464 u16 16) u40 40) u80 80),Z2161,Z2161⟩,Z3410⟩,⟨⟨Z504,(R (R Z5301 u62 62) u126 126),Z504,Z504⟩,⟨(R u84 Z1447 84),(R (R Z6626 u40 40) u64 64),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2334 45),(R Z7678 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3682⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5610,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1645,(R Z6847 u64 64),Z1645,Z1645⟩,⟨(R u113 Z2556 113),(R Z7850 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4997,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,(R Z6070 u40 40),Z1095,Z1095⟩,⟨(R Z1947 u40 40),(R Z7391 u64 64),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u72 Z328 72),Z5172,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1336,Z6386,Z1336,Z1336⟩,⟨(R u44 Z2199 44),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3496⟩,⟨⟨Z531,Z5455,Z531,Z531⟩,⟨(R u93 Z1485 93),Z6734,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),Z7720,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3764⟩,⟨⟨Z750,Z5693,Z750,Z750⟩,⟨Z1729,Z6874,Z1729,Z1729⟩,(R u113 Z2612 113),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4616 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z922 84),Z5769,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1789,(R (R (R Z7074 u16 16) u40 40) u80 80),Z1789,Z1789⟩,(R Z2731 u125 125)⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z5042,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1146,Z6158,Z1146,Z1146⟩,⟨Z1994,(R (R (R Z7429 u16 16) u80 80) u88 88),Z1994,Z1994⟩,(R u127 Z3245 127)⟩,⟨⟨(R u65 Z440 65),Z5229,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,(R Z6486 u88 88),Z1382,Z1382⟩,⟨(R u44 Z2255 44),(R (R Z7635 u40 40) u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3574⟩,⟨⟨Z562,(R (R Z5519 u62 62) u126 126),Z562,Z562⟩,⟨(R u93 Z1531 93),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R Z7762 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z4095⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4704 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z972 84),(R (R Z5845 u62 62) u126 126),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1834,(R (R Z7192 u16 16) u80 80),Z1834,Z1834⟩,(R u56 Z2844 56)⟩,⟨⟨Z247,Z5096,Z247,Z247⟩,⟨(R Z1197 u88 88),(R Z6262 u40 40),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3335⟩,⟨⟨Z489,(R (R Z5266 u62 62) u126 126),Z489,Z489⟩,⟨Z1419,(R Z6570 u40 40),Z1419,Z1419⟩,⟨(R u109 Z2317 109),(R Z7657 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3639⟩,⟨⟨Z605,(R (R Z5575 u62 62) u126 126),Z605,Z605⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z6827 u88 88),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2528 49),(R Z7808 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4956,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z6018,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R Z1870 u108 108),(R (R Z7302 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u60 Z2961 60)⟩,⟨⟨(R u72 Z288 72),Z5141,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1299 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2180,(R (R Z7474 u16 16) u80 80),Z2180,Z2180⟩,Z3455⟩,⟨⟨Z508,Z5424,Z508,Z508⟩,⟨(R u84 Z1456 84),Z6666,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2357 109),(R (R Z7686 u64 64) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3713⟩,⟨⟨(R Z694 u16 16),(R (R Z5636 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6852,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u49 Z2576 49),(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5005,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1105,Z6086,Z1105,Z1105⟩,⟨Z1953,(R (R (R Z7403 u16 16) u40 40) u80 80),Z1953,Z1953⟩,(R u127 Z3043 127)⟩,⟨⟨(R u72 Z334 72),Z5208,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1348,Z6410,Z1348,Z1348⟩,⟨Z2230,(R Z7530 u64 64),Z2230,Z2230⟩,Z3505⟩,⟨⟨Z543,Z5459,Z543,Z543⟩,⟨(R u93 Z1490 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),(R Z7733 u40 40),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3829⟩,⟨⟨(R Z773 u80 80),Z5711,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1737,(R (R Z6932 u16 16) u80 80),Z1737,Z1737⟩,(R u113 Z2616 113),(R (R Z4463 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4643 u62 62) u103 103) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z927,(R (R Z5781 u62 62) u126 126),Z927,Z927⟩,⟨(R Z1814 u103 103),(R Z7108 u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2779⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z5059,(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1155,Z6178,Z1155,Z1155⟩,⟨(R Z2000 u40 40),(R (R Z7435 u16 16) u80 80),(R Z2000 u40 40),(R Z2000 u40 40)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u65 Z452 65),(R Z5239 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,Z6510,Z1395,Z1395⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z7643 u88 88),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3591⟩,⟨⟨Z567,Z5532,Z567,Z567⟩,⟨(R u29 Z1554 29),Z6807,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),(R Z7771 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z4114 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4912,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1017 84),(R Z5923 u40 40),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1848,(R (R Z7199 u16 16) u80 80),Z1848,Z1848⟩,(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩,⟨⟨Z265,Z5108,Z265,Z265⟩,⟨Z1203,(R Z6290 u64 64),Z1203,Z1203⟩,⟨Z2133,(R (R Z7455 u16 16) u80 80),Z2133,Z2133⟩,Z3352⟩,⟨⟨Z496,Z5278,Z496,Z496⟩,⟨(R u60 Z1426 60),Z6590,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2322 109),(R (R Z7662 u40 40) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3645⟩,⟨⟨(R Z615 u108 108),Z5593,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1606,(R Z6838 u64 64),Z1606,Z1606⟩,⟨(R u49 Z2532 49),(R (R Z7814 u40 40) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4977 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),Z6038,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),(R Z7340 u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z292,Z5150,Z292,Z292⟩,⟨Z1322,(R (R Z6343 u16 16) u80 80),Z1322,Z1322⟩,⟨(R Z2184 u108 108),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3463⟩,⟨⟨Z512,Z5432,Z512,Z512⟩,⟨(R u29 Z1472 29),Z6682,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2364 109),(R Z7696 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3739⟩,⟨⟨(R Z718 u80 80),Z5654,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6858 u40 40),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2588 49),Z4370⟩⟩,⟨⟨⟨Z141,Z5014,Z141,Z141⟩,⟨Z1114,Z6102,Z1114,Z1114⟩,⟨Z1961,(R (R (R Z7411 u16 16) u80 80) u88 88),Z1961,Z1961⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨(R u72 Z380 72),Z5212,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1354,Z6430,Z1354,Z1354⟩,⟨(R Z2236 u108 108),(R Z7568 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3531⟩,⟨⟨Z547,(R (R Z5471 u62 62) u126 126),Z547,Z547⟩,⟨(R u93 Z1496 93),(R Z6778 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2469,Z7738,Z2469,Z2469⟩,Z3866⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5719,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1753,(R (R Z6941 u16 16) u80 80),Z1753,Z1753⟩,(R u60 (R u56 Z2639 56) 60),(R (R Z4508 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4556,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z5732,Z883,Z883⟩,⟨Z1762,Z6986,Z1762,Z1762⟩,(R u49 Z2682 49)⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z5027 u62 62) u126 126),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1138,(R Z6122 u88 88),Z1138,Z1138⟩,⟨Z1967,(R (R Z7421 u16 16) u80 80),Z1967,Z1967⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5217,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1359,(R Z6454 u88 88),Z1359,Z1359⟩,⟨(R u44 Z2243 44),Z7588,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3542⟩,⟨⟨Z555,(R Z5482 u103 103),Z555,Z555⟩,⟨(R u29 Z1503 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7745 u40 40),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z4074⟩⟩,⟨⟨⟨Z35,(R (R Z4668 u62 62) u126 126),Z35,Z35⟩,⟨(R Z959 u20 20),(R (R Z5809 u62 62) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1821,(R Z7148 u40 40),Z1821,Z1821⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R u1 Z195 1),(R (R Z5071 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1169,Z6198,Z1169,Z1169⟩,⟨(R u72 Z2074 72),(R (R Z7442 u16 16) u80 80),(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z471,Z5253,Z471,Z471⟩,⟨Z1408,Z6534,Z1408,Z1408⟩,⟨(R u45 Z2300 45),(R Z7649 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3616⟩,⟨⟨Z579,Z5552,Z579,Z579⟩,⟨(R u29 Z1567 29),(R Z6819 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),Z7782,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4927,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1025 84),(R Z5982 u88 88),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1857,(R Z7257 u40 40),Z1857,Z1857⟩,(R u113 Z2928 113)⟩,⟨⟨(R u72 Z277 72),Z5120,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1254,(R (R Z6310 u16 16) u80 80),Z1254,Z1254⟩,⟨(R u44 Z2151 44),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3378⟩,⟨⟨Z501,(R (R (R Z5290 u62 62) u103 103) u126 126),Z501,Z501⟩,⟨Z1442,(R Z6611 u40 40),Z1442,Z1442⟩,⟨(R u45 Z2330 45),(R Z7673 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3675⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5601,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6844,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),Z7843,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4991,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),Z6058,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,Z7383,Z1943,Z1943⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z320,(R Z5165 u103 103),Z320,Z320⟩,⟨Z1329,Z6366,Z1329,Z1329⟩,⟨Z2189,(R (R Z7484 u16 16) u80 80),Z2189,Z2189⟩,Z3489⟩,⟨⟨Z525,Z5447,Z525,Z525⟩,⟨(R u29 Z1479 29),(R Z6706 u64 64),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2393 45),(R Z7707 u40 40),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3761⟩,⟨⟨(R Z746 u16 16),(R (R Z5678 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6869,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2603 113),(R Z4392 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4595,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z907 u20 20),(R (R Z5745 u62 62) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1783,(R Z7060 u40 40),Z1783,Z1783⟩,(R u113 Z2719 113)⟩,⟨⟨(R u84 Z175 84),Z5036,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1143 u88 88),Z6146,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1974,(R (R (R Z7425 u16 16) u80 80) u88 88),Z1974,Z1974⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z5226,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1369,(R Z6470 u88 88),Z1369,Z1369⟩,⟨(R u60 (R u44 Z2250 44) 60),(R (R Z7611 u40 40) u64 64),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3566⟩,⟨⟨Z559,(R (R Z5497 u62 62) u126 126),Z559,Z559⟩,⟨(R u93 Z1527 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),(R Z7758 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4701 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z969 84),(R (R (R Z5830 u62 62) u103 103) u126 126),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1828,(R (R Z7189 u16 16) u80 80),Z1828,Z1828⟩,(R u127 Z2831 127)⟩,⟨⟨(R u65 Z232 65),Z5093,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,(R (R Z6234 u16 16) u80 80),Z1193,Z1193⟩,⟨(R u45 Z2090 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z3320⟩,⟨⟨Z478,Z5261,Z478,Z478⟩,⟨Z1414,Z6554,Z1414,Z1414⟩,⟨(R u109 Z2313 109),(R Z7654 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3620⟩,⟨⟨Z593,(R (R (R Z5564 u62 62) u103 103) u126 126),Z593,Z593⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z6824 u88 88),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2522,(R Z7795 u64 64),Z2522,Z2522⟩,(R (R Z4183 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4931,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1035 84),(R Z5998 u40 40),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1866 u108 108),(R (R Z7296 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u72 Z285 72),Z5132,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1287 93),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2170,(R (R (R Z7465 u16 16) u40 40) u80 80),Z2170,Z2170⟩,Z3451⟩,⟨⟨Z505,(R (R Z5305 u62 62) u126 126),Z505,Z505⟩,⟨(R u84 Z1450 84),Z6654,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2336 45),(R Z7679 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3684⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5615 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6848 u40 40),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R Z7852 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5000 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1096,(R Z6071 u40 40),Z1096,Z1096⟩,⟨(R Z1948 u40 40),(R (R (R Z7399 u16 16) u80 80) u88 88),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u127 Z3037 127)⟩,⟨⟨(R u72 Z329 72),(R (R Z5176 u62 62) u126 126),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1345,Z6390,Z1345,Z1345⟩,⟨Z2204,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2204,Z2204⟩,Z3498⟩,⟨⟨Z539,(R Z5456 u103 103),Z539,Z539⟩,⟨(R u93 Z1486 93),(R Z6736 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7721,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3765⟩,⟨⟨Z768,(R (R Z5696 u62 62) u126 126),Z768,Z768⟩,⟨Z1734,Z6875,Z1734,Z1734⟩,(R u113 Z2613 113),Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4627 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z923 84),(R (R Z5772 u62 62) u126 126),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1800,(R (R Z7077 u16 16) u80 80),Z1800,Z1800⟩,Z2734⟩,⟨⟨(R u72 Z180 72),(R (R Z5045 u62 62) u126 126),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1147 u88 88),Z6162,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1996,(R (R (R Z7430 u16 16) u80 80) u88 88),Z1996,Z1996⟩,(R u127 Z3246 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5233 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,Z6494,Z1383,Z1383⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z7637 u88 88),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3575⟩,⟨⟨Z563,Z5521,Z563,Z563⟩,⟨(R u93 Z1532 93),Z6797,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),(R Z7765 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4904,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z979,(R (R Z5855 u62 62) u126 126),Z979,Z979⟩,⟨(R u44 Z1838 44),(R (R Z7193 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u56 Z2847 56)⟩,⟨⟨Z255,(R (R Z5100 u62 62) u126 126),Z255,Z255⟩,⟨(R Z1198 u88 88),Z6270,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3339⟩,⟨⟨Z491,(R Z5269 u103 103),Z491,Z491⟩,⟨(R u60 Z1420 60),Z6578,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2318 109),(R Z7658 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3641⟩,⟨⟨(R Z612 u80 80),(R (R Z5579 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z6828 u64 64) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),(R Z7809 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4957,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z6022,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u45 Z1873 45),(R (R Z7303 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u72 Z289 72),Z5142,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1304,(R (R Z6334 u16 16) u80 80),Z1304,Z1304⟩,⟨Z2181,(R (R Z7475 u16 16) u80 80),Z2181,Z2181⟩,Z3458⟩,⟨⟨Z509,Z5425,Z509,Z509⟩,⟨(R Z1462 u124 124),(R Z6670 u64 64),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2359 109),(R (R Z7687 u64 64) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3733⟩,⟨⟨(R Z695 u16 16),(R (R Z5641 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6853,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u49 Z2578 49),(R (R Z4362 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5006,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1107,Z6090,Z1107,Z1107⟩,⟨Z1954,(R (R Z7406 u16 16) u80 80),Z1954,Z1954⟩,(R u127 Z3044 127)⟩,⟨⟨Z340,Z5209,Z340,Z340⟩,⟨Z1349,Z6414,Z1349,Z1349⟩,⟨Z2232,(R Z7556 u64 64),Z2232,Z2232⟩,Z3506⟩,⟨⟨Z544,(R (R Z5462 u62 62) u126 126),Z544,Z544⟩,⟨(R u93 Z1491 93),(R Z6756 u40 40),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7735,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3830⟩,⟨⟨(R Z774 u80 80),(R (R Z5715 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1749,(R (R (R Z6934 u16 16) u80 80) u88 88),Z1749,Z1749⟩,(R u113 Z2617 113),Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4644 u62 62) u103 103) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z934,(R Z5790 u103 103),Z934,Z934⟩,⟨Z1815,(R Z7112 u88 88),Z1815,Z1815⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R u72 Z185 72),Z5060,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1158,Z6182,Z1158,Z1158⟩,⟨(R Z2001 u40 40),(R (R (R Z7436 u16 16) u40 40) u80 80),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z455,Z5240,Z455,Z455⟩,⟨Z1396,Z6514,Z1396,Z1396⟩,⟨(R u60 (R u44 Z2261 44) 60),(R (R Z7644 u40 40) u88 88),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3593⟩,⟨⟨(R u44 Z569 44),Z5535,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1555 29),Z6808,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),(R Z7772 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R Z4115 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4915,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1018 84),Z5935,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1850,(R (R Z7200 u16 16) u80 80),Z1850,Z1850⟩,(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩,⟨⟨Z267,Z5109,Z267,Z267⟩,⟨(R u56 Z1205 56),(R (R Z6294 u16 16) u80 80),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2136,(R (R Z7456 u16 16) u80 80),Z2136,Z2136⟩,Z3357⟩,⟨⟨Z497,Z5279,Z497,Z497⟩,⟨(R u60 Z1429 60),Z6594,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2324 109),(R (R Z7663 u40 40) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3649⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5596 u62 62) u126 126),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1627 u16 16),Z6839,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2549 113),(R Z7836 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R (R Z4246 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4979,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1920 u103 103),(R (R Z7342 u64 64) u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z293,(R (R Z5155 u62 62) u126 126),Z293,Z293⟩,⟨Z1323,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1323,Z1323⟩,⟨(R Z2185 u108 108),(R (R Z7479 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3464⟩,⟨⟨Z518,Z5434,Z518,Z518⟩,⟨(R u29 Z1473 29),(R Z6686 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,(R Z7697 u40 40),Z2382,Z2382⟩,Z3741⟩,⟨⟨(R Z719 u80 80),(R Z5655 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6859 u40 40),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2589 49),Z4374⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z5015,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1116,Z6106,Z1116,Z1116⟩,⟨Z1962,(R (R Z7413 u16 16) u80 80),Z1962,Z1962⟩,(R u60 Z3056 60)⟩,⟨⟨(R u72 Z383 72),Z5213,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1355,Z6434,Z1355,Z1355⟩,⟨(R Z2237 u108 108),(R Z7569 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3534⟩,⟨⟨Z548,(R Z5473 u103 103),Z548,Z548⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6779 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2475,(R Z7740 u64 64),Z2475,Z2475⟩,Z3868⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5723 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R (R Z6944 u16 16) u80 80),Z1756,Z1756⟩,(R u60 (R u56 Z2645 56) 60),Z4516⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4582 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z904 u20 20),(R (R Z5736 u62 62) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1763,(R Z7001 u40 40),Z1763,Z1763⟩,(R u113 Z2708 113)⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R Z5029 u103 103),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1139,Z6130,Z1139,Z1139⟩,⟨Z1969,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1969,Z1969⟩,(R u60 Z3067 60)⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z5220 u62 62) u126 126),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1360,(R Z6458 u88 88),Z1360,Z1360⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z7589 u40 40),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3543⟩,⟨⟨Z556,(R (R (R Z5486 u62 62) u103 103) u126 126),Z556,Z556⟩,⟨(R u29 Z1505 29),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7746 u40 40),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z4075⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4686 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z960 u20 20),(R Z5817 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1822,(R Z7162 u64 64),Z1822,Z1822⟩,Z2787⟩,⟨⟨(R u65 Z221 65),Z5088,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1170,(R Z6202 u40 40),Z1170,Z1170⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3317⟩,⟨⟨Z472,(R (R Z5256 u62 62) u126 126),Z472,Z472⟩,⟨Z1409,(R Z6538 u40 40),Z1409,Z1409⟩,⟨(R u45 Z2303 45),(R Z7650 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3617⟩,⟨⟨(R u44 Z580 44),Z5553,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1580 93),(R Z6820 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),Z7783,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4928,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1029 84),Z5986,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1860,Z7280,Z1860,Z1860⟩,(R u113 Z2933 113)⟩,⟨⟨Z281,(R (R Z5125 u62 62) u126 126),Z281,Z281⟩,⟨(R u29 Z1255 29),(R (R Z6311 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2152 44),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3382⟩,⟨⟨Z502,(R (R Z5296 u62 62) u126 126),Z502,Z502⟩,⟨(R u84 Z1444 84),(R Z6614 u40 40),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2331 45),(R Z7674 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3679⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5603,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6845,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),(R Z7845 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4993,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1088 93),Z6062,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1945 u40 40),Z7388,(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2999⟩,⟨⟨(R Z321 u8 8),(R Z5166 u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1330,Z6378,Z1330,Z1330⟩,⟨(R u44 Z2197 44),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3491⟩,⟨⟨Z529,Z5449,Z529,Z529⟩,⟨(R u29 Z1483 29),(R Z6719 u88 88),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),Z7718,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3762⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5685 u62 62) u103 103) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1712,Z6870,Z1712,Z1712⟩,(R u113 Z2604 113),(R (R Z4414 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4614 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z920 84),(R (R Z5759 u62 62) u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1787,(R (R (R Z7070 u16 16) u80 80) u88 88),Z1787,Z1787⟩,(R u113 Z2720 113)⟩,⟨⟨Z176,Z5037,Z176,Z176⟩,⟨(R Z1144 u88 88),Z6150,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1975,(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),Z1975,Z1975⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z429,(R Z5227 u103 103),Z429,Z429⟩,⟨Z1380,(R Z6474 u88 88),Z1380,Z1380⟩,⟨(R u60 (R u44 Z2252 44) 60),Z7624,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3569⟩,⟨⟨Z560,(R (R Z5501 u62 62) u126 126),Z560,Z560⟩,⟨(R u93 Z1528 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),Z7759,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z4091 u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4702 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z970 84),Z5838,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u44 Z1832 44),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u65 Z233 65),(R Z5094 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1195 u88 88),Z6242,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3325⟩,⟨⟨Z486,Z5262,Z486,Z486⟩,⟨Z1416,Z6558,Z1416,Z1416⟩,⟨(R u109 Z2314 109),(R Z7655 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3632⟩,⟨⟨Z594,Z5566,Z594,Z594⟩,⟨(R u93 Z1590 93),(R Z6825 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),(R Z7803 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R (R Z4184 u62 62) u126 126)⟩⟩,⟨⟨⟨Z87,Z4932,Z87,Z87⟩,⟨(R (R u84 Z1036 84) u88 88),Z6010,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1868 u108 108),(R (R Z7298 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2946⟩,⟨⟨(R u72 Z286 72),(R (R Z5136 u62 62) u126 126),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1292 93),(R (R (R Z6319 u16 16) u40 40) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2171,(R (R (R Z7466 u16 16) u40 40) u80 80),Z2171,Z2171⟩,Z3452⟩,⟨⟨Z506,Z5419,Z506,Z506⟩,⟨Z1451,Z6658,Z1451,Z1451⟩,⟨(R u45 Z2338 45),(R (R Z7681 u64 64) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3686⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5623 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1654 u88 88),Z6850,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2558 113),Z4336⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5003,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1098,Z6078,Z1098,Z1098⟩,⟨(R Z1950 u40 40),(R (R Z7401 u16 16) u80 80),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u127 Z3038 127)⟩,⟨⟨(R u72 Z331 72),(R (R Z5181 u62 62) u126 126),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1346,Z6394,Z1346,Z1346⟩,⟨Z2209,(R (R Z7511 u64 64) u88 88),Z2209,Z2209⟩,Z3500⟩,⟨⟨Z541,Z5457,Z541,Z541⟩,⟨(R u93 Z1487 93),Z6743,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2412 109),(R Z7729 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3774⟩,⟨⟨(R Z771 u80 80),(R (R Z5700 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1735,(R Z6877 u64 64),Z1735,Z1735⟩,(R u113 Z2614 113),Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4628 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z924 84),Z5774,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1812 u103 103),(R (R Z7080 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u56 Z2750 56)⟩,⟨⟨(R u84 Z181 84),(R (R Z5049 u62 62) u126 126),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1148,(R Z6166 u64 64),Z1148,Z1148⟩,⟨(R Z1998 u40 40),(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z446 65),Z5235,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,Z6498,Z1389,Z1389⟩,⟨(R u44 Z2257 44),(R Z7638 u88 88),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3577⟩,⟨⟨Z564,Z5523,Z564,Z564⟩,⟨(R u93 Z1534 93),Z6801,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),(R Z7767 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4909,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z981,Z5899,Z981,Z981⟩,⟨Z1845,(R (R (R Z7194 u16 16) u40 40) u80 80),Z1845,Z1845⟩,(R u56 Z2853 56)⟩,⟨⟨Z256,Z5105,Z256,Z256⟩,⟨(R Z1199 u88 88),Z6278,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3341⟩,⟨⟨Z492,(R (R Z5275 u62 62) u126 126),Z492,Z492⟩,⟨(R u60 Z1423 60),Z6582,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2319 109),(R (R Z7659 u64 64) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3642⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5587,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6831 u40 40),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2530 49),(R (R Z7811 u40 40) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4964 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z6030,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z7305 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2982⟩,⟨⟨Z290,(R (R Z5146 u62 62) u126 126),Z290,Z290⟩,⟨Z1307,(R (R Z6341 u16 16) u80 80),Z1307,Z1307⟩,⟨Z2182,(R (R Z7476 u16 16) u80 80),Z2182,Z2182⟩,Z3460⟩,⟨⟨Z510,Z5426,Z510,Z510⟩,⟨(R u29 Z1468 29),Z6674,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2360 109),(R Z7689 u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3735⟩,⟨⟨Z696,(R (R Z5645 u62 62) u126 126),Z696,Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6855 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2579 49),(R (R Z4363 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5010 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1108,Z6094,Z1108,Z1108⟩,⟨Z1956,(R (R Z7409 u16 16) u80 80),Z1956,Z1956⟩,(R Z3049 u124 124)⟩,⟨⟨Z343,Z5210,Z343,Z343⟩,⟨Z1352,(R Z6418 u40 40),Z1352,Z1352⟩,⟨Z2234,Z7558,Z2234,Z2234⟩,Z3527⟩,⟨⟨Z545,Z5464,Z545,Z545⟩,⟨(R u93 Z1493 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,Z7736,Z2435,Z2435⟩,Z3854⟩,⟨⟨Z776,(R Z5717 u103 103),Z776,Z776⟩,⟨Z1751,(R (R Z6937 u16 16) u80 80),Z1751,Z1751⟩,Z2628,(R (R Z4506 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4652,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,Z5796,Z936,Z936⟩,⟨(R Z1817 u103 103),(R Z7120 u40 40),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R Z5065 u103 103),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1160,(R Z6186 u88 88),Z1160,Z1160⟩,⟨Z2067,(R (R Z7438 u16 16) u80 80),Z2067,Z2067⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z459,Z5241,Z459,Z459⟩,⟨Z1402,Z6515,Z1402,Z1402⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z7646 u88 88),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3613⟩,⟨⟨Z573,Z5537,Z573,Z573⟩,⟨(R u29 Z1556 29),(R Z6810 u40 40),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2514 113),(R Z7773 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R (R Z4116 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4919 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1019 84),Z5939,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1851,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1851,Z1851⟩,(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩,⟨⟨(R Z270 u8 8),(R (R Z5113 u62 62) u126 126),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u56 Z1210 56),(R (R Z6298 u16 16) u80 80),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u44 Z2138 44),(R (R Z7457 u16 16) u80 80),(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3359⟩,⟨⟨Z498,(R (R Z5283 u62 62) u126 126),Z498,Z498⟩,⟨(R u60 Z1432 60),(R Z6598 u64 64),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2326 109),(R (R Z7664 u40 40) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3651⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5598,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1628 u64 64),(R Z6840 u40 40),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2550 113),Z7840,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R (R Z4247 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4980,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),Z6046,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,Z7347,Z1924,Z1924⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z298,(R Z5157 u103 103),Z298,Z298⟩,⟨Z1325,Z6350,Z1325,Z1325⟩,⟨(R Z2186 u108 108),(R (R Z7480 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3465⟩,⟨⟨Z519,Z5436,Z519,Z519⟩,⟨(R u29 Z1474 29),Z6690,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),Z7699,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3756⟩,⟨⟨(R Z720 u80 80),Z5658,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6860 u40 40),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2590 49),Z4378⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5016,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1117,(R (R Z6110 u16 16) u80 80),Z1117,Z1117⟩,⟨Z1963,(R (R (R Z7415 u16 16) u40 40) u80 80),Z1963,Z1963⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨(R u72 Z386 72),(R Z5214 u103 103),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1356,Z6438,Z1356,Z1356⟩,⟨(R Z2238 u108 108),(R Z7572 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3536⟩,⟨⟨Z550,Z5474,Z550,Z550⟩,⟨Z1500,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1500,Z1500⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7742 u40 40),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3875⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5725 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1759,(R Z6972 u88 88),Z1759,Z1759⟩,(R u84 Z2664 84),(R (R Z4546 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24214 ok24214)
