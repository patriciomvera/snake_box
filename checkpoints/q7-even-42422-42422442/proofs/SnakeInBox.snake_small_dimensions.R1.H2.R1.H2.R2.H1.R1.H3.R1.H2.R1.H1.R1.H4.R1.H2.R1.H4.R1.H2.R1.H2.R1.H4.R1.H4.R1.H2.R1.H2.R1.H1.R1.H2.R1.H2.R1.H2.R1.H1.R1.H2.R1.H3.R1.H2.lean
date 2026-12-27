import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s39032 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408145) (lf 57349) (lf 57349)) (node (lf 119307280490633) (lf 918834390481076278) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825655849) (lf 7896125284738862252062) (lf 3825655849) (lf 3825655849)) (node (lf 1777879) (lf 1062946278478807052) (lf 1777879) (lf 1777879))) (node (node (lf 9739988966106397196292) (lf 3522881) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 819734300642836496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 8265105209906579554348) (lf 4228309023) (lf 4228309023)) (node (lf 9445746397716005191888) (lf 129753378816036) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 87420906365067) (lf 3383707) (lf 87420906365067) (lf 87420906365067)) (node (lf 130303739076749) (lf 1008889885857480728) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564335815) (lf 1071941932593037320) (lf 14564335815) (lf 14564335815)) (node (lf 860201) (lf 134156257230956) (lf 860201) (lf 860201))) (node (node (lf 12147957909) (lf 810734797835231262) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025198314593337380) (lf 6715398554930970476572) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448785) (lf 101164197019656) (lf 5436448785) (lf 5436448785)) (node (lf 7986798679) (lf 1044949474571255888) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597587) (lf 3391773) (lf 1597587) (lf 1597587)) (node (lf 10478020865789331144716) (lf 13690830915) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864792845495992472) (lf 1008901980485435432) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827037) (lf 936845489046421518) (lf 1827037) (lf 1827037))) (node (node (lf 9597722763) (lf 3457357) (lf 9597722763) (lf 9597722763)) (node (lf 1035927981061849222) (lf 95667175669776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 175926223028284) (lf 112161863598126) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990891) (lf 13154779204) (lf 1990891) (lf 1990891))) (node (node (lf 44531361898505) (lf 10939924496) (lf 44531361898505) (lf 44531361898505)) (node (lf 11142328850567594819598) (lf 6715425574329711493144) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1044953874766020804) (lf 10403102742) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 893005) (lf 828759099465728036) (lf 893005) (lf 893005))) (node (node (lf 47832446984199) (lf 1008893184392585246) (lf 47832446984199) (lf 47832446984199)) (node (lf 134702322458773) (lf 8264961085922410414108) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564352149) (lf 6789149491433807593480) (lf 14564352149) (lf 14564352149)) (node (lf 7852466233) (lf 9076689898154307928120) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 13221568645) (lf 13221568645)) (node (lf 105014031999119) (lf 684626310882066448) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548459) (lf 13690830888) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 8560027921910960783380) (lf 6241755165) (lf 6241755165))) (node (node (lf 81000834017446539126980612) (lf 3473761) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3020251147) (lf 8265060158517142978576) (lf 3020251147) (lf 3020251147)) (node (lf 565315) (lf 7896125296833490157620) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 130854232637496) (lf 16443580645) (lf 16443580645))) (node (node (lf 792713258540826760) (lf 810737553325326360) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8781442908838841073806) (lf 8265060162915189489688) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162629) (lf 16375832692) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911023) (lf 8560262117887677497380) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985488007) (lf 810742501865848876) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 10603528222) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098997070428668052) (lf 8707691939896383438856) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 17248936127) (lf 8560262142076933308496) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 4764917767) (lf 3391797) (lf 4764917767) (lf 4764917767)) (node (lf 29140078370853) (lf 7084252365015470014480) (lf 29140078370853) (lf 29140078370853)) (node (lf 499765) (lf 98967589650476) (lf 499765) (lf 499765)) (node (lf 14967038111) (lf 828759098526203926) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552966797) (lf 3375481) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068532857727317475340) (lf 6420178589958019465240) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1876165) (lf 123158187999296) (lf 1876165) (lf 1876165)) (node (lf 7986798663) (lf 118761215164496) (lf 7986798663) (lf 7986798663))) (node (node (lf 29139004497941) (lf 878288799225069596) (lf 29139004497941) (lf 29139004497941)) (node (lf 7717953587) (lf 810733698323644444) (lf 7717953587) (lf 7717953587)) (node (lf 114912724033677) (lf 1044936279022436408) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662515) (lf 8560118003799113007142) (lf 16443662515) (lf 16443662515))) (node (node (lf 48932092846103) (lf 864786796906020910) (lf 48932092846103) (lf 48932092846103)) (node (lf 135801968320663) (lf 8264925058224903012382) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 11812306956) (lf 135804250415255) (lf 135804250415255)) (lf 3326211)))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 1138821) (lf 1138821)) (node (lf 972861642219094152) (lf 1008913531129298998) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362543157) (lf 8265105202209998159902) (lf 4362543157) (lf 4362543157)) (node (lf 14564384921) (lf 82472901722126) (lf 14564384921) (lf 14564384921))) (node (node (lf 9740061028098951421956) (lf 3260741) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 56628003266567) (lf 1008885487810969616) (lf 56628003266567) (lf 56628003266567)) (node (lf 12953575583) (lf 98967723868206) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564909264) (lf 17181212708) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 96217938927759) (lf 774698303698001936) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707655931444491223180) (lf 7084324427007554584600) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564253833) (lf 828747552983023628) (lf 14564253833) (lf 14564253833)) (node (lf 16040960235) (lf 17181818990) (lf 16040960235) (lf 16040960235))) (node (node (lf 12147925125) (lf 864777994168983582) (lf 12147925125) (lf 12147925125)) (node (lf 134702591025331) (lf 7895990175650529263644) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027432081) (lf 127552476479496) (lf 14027432081) (lf 14027432081)) (node (lf 16577781975) (lf 1107999869354557520) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 1409359877) (lf 1409359877)) (node (lf 103914386137229) (lf 963882483530252364) (lf 103914386137229) (lf 103914386137229)) (node (lf 105565532897432) (lf 12080021544) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827027) (lf 7674674275065304383502) (lf 1827027) (lf 1827027))) (node (node (lf 13624270987) (lf 3359063) (lf 13624270987) (lf 13624270987)) (node (lf 57727112241189) (lf 7084360451406527102992) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197744825) (lf 123156980039726) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990819) (lf 15570698344) (lf 1990819) (lf 1990819))) (node (node (lf 1225023080250851336) (lf 734172511369134104) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 105015240155303) (lf 7896017195049270280216) (lf 105015240155303) (lf 105015240155303)) (node (lf 1044953874766020744) (lf 11007123492) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 130307900154029) (lf 1044931881579905060) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 87421443301523) (lf 107214061027368) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 112160655638556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443482329) (lf 1153012773199069192) (lf 16443482329) (lf 16443482329)) (node (lf 1693418338862694456) (lf 8781587028970692018232) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 11074183301) (lf 3457321) (lf 11074183301) (lf 11074183301)) (node (lf 999903581552459926) (lf 6715299469142098378768) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564827) (lf 15033172008) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 11812388886) (lf 15101304989) (lf 15101304989))) (node (node (lf 95118293049483) (lf 3162467) (lf 95118293049483) (lf 95118293049483)) (node (lf 11611234443) (lf 702645107438092312) (lf 11611234443) (lf 11611234443)) (node (lf 1614019) (lf 8265105214304626065460) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 114362363281476) (lf 15906676933) (lf 15906676933))) (node (node (lf 936845489248239752) (lf 864780748853870616) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106114751783085) (lf 711654505716105244) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947140) (lf 747687708499165220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449944145) (lf 8707908128071660404772) (lf 7449944145) (lf 7449944145))) (node (node (lf 6715326495144419672198) (lf 864785690951942188) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 6641602572536254922782) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106587207) (lf 1153035862943596552) (lf 48934106587207) (lf 48934106587207)) (node (lf 140753998954686) (lf 9003074071839315427408) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 11208302727) (lf 11208302727)) (node (lf 55528894308389) (lf 711647908646338576) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953559221) (lf 7527091331768779194412) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 7305739397988488773654) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7527046286980976582794) (lf 3473785) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 7526983234382605828120) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758931077) (lf 8265105227498765598796) (lf 13758931077) (lf 13758931077)) (node (lf 16577798375) (lf 134154378182736) (lf 16577798375) (lf 16577798375))) (node (node (lf 10182836929063844724740) (lf 864780749122306076) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16308936883) (lf 10469310492) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 1044953871208480856) (lf 121509793800333) (lf 121509793800333)) (node (lf 1108019665060905138) (lf 1153049059096592422) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 48932092846089) (lf 13087653934) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076626847213796245654) (lf 7896017198347805163550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8191327264458147414166) (lf 118756651761676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 1138823) (lf 1138823)) (node (lf 972878684850651272) (lf 12885426211) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35737953443865) (lf 918828887084204072) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272217) (lf 101164599672846) (lf 15101272217) (lf 15101272217))) (node (node (lf 84122371432581) (lf 3211591) (lf 84122371432581) (lf 84122371432581)) (node (lf 88859811120682653817520134) (lf 7084324422609508073488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564855) (lf 7527091332868290822190) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 114360350015526) (lf 1925349) (lf 1925349))) (node (node (lf 711647915559436422) (lf 819744752043212816) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1433647) (lf 8264916047727113371672) (lf 1433647) (lf 1433647)) (node (lf 14027366537) (lf 738675560569667598) (lf 14027366537) (lf 14027366537)) (node (lf 16040943787) (lf 792724804888477732) (lf 16040943787) (lf 16040943787))) (node (node (lf 47830836387863) (lf 918823944785068062) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916265447589) (lf 7527082315773431414812) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 6125057697579801018376) (lf 1728595) (lf 1728595)) (node (lf 7986913385) (lf 1062977067220303976) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2483134469) (lf 3522847) (lf 2483134469) (lf 2483134469)) (node (lf 990895282651873428) (lf 14362632278) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499755) (lf 918834384642424872) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 101165002326036) (lf 1728667) (lf 1728667))) (node (node (lf 15944059559947) (lf 3359067) (lf 15944059559947) (lf 15944059559947)) (node (lf 31338833158153) (lf 7084369458605781860368) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197728433) (lf 100067638165556) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047258149) (lf 16510222454) (lf 7047258149) (lf 7047258149))) (node (node (lf 114908697059469) (lf 878288798956634136) (lf 114908697059469) (lf 114908697059469)) (node (lf 131404458762415) (lf 100065759117336) (lf 131404458762415) (lf 131404458762415)) (node (lf 12175328511995280900106) (lf 12349300792) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1067481769849749676) (lf 7969822192339821985828) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615985504407) (lf 112155286634531) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772796967) (lf 123155772080156) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443449493) (lf 1062946278210371592) (lf 16443449493) (lf 16443449493)) (node (lf 208914994790460) (lf 8707908139066776682552) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 1006706695) (lf 3391789) (lf 1006706695) (lf 1006706695)) (node (lf 319523) (lf 7895891089861657165840) (lf 319523) (lf 319523)) (node (lf 855787295240175770) (lf 7084333445201925619756) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1826911) (lf 114359276273686) (lf 1826911) (lf 1826911))) (node (node (lf 95117487743109) (lf 3359083) (lf 95117487743109) (lf 95117487743109)) (node (lf 15771984011) (lf 6715317487938654404632) (lf 15771984011) (lf 15771984011)) (node (lf 1613893) (lf 112162400469046) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 17181474884) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013707411) (lf 918841536568459288) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544912) (lf 6715326497336932417564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 100344827939107644646129676) (lf 828753601303609382) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 202317522370640) (lf 828759099599945766) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 7896026205551489900678) (lf 11544059948) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107859607) (lf 94568603549726) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254295) (lf 1153051256106614792) (lf 65426915254295) (lf 65426915254295)) (lf 17248813248))) (node (node (node (lf 13355835527) (lf 3391803) (lf 13355835527) (lf 13355835527)) (node (lf 88255274414894044026257412) (lf 6715326490739862650896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 105564659515436) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457315920) (lf 91270471270436) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 17043571204107) (lf 3219847) (lf 17043571204107) (lf 17043571204107)) (node (lf 130303739125901) (lf 774702701744554008) (lf 130303739125901) (lf 130303739125901)) (node (lf 12027736550504384708614) (lf 10402988040) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 129756868477016) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339626131) (lf 10940022812) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 6641602571436743295004) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 6789032397843495747592) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852679221) (lf 972878686393663544) (lf 7852679221) (lf 7852679221))) (node (node (lf 10330573028832560971784) (lf 819754099167117364) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953558581) (lf 100066161770526) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 17181016076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211529)))) (node (node (node (node (lf 1204363) (lf 3408153) (lf 1204363) (lf 1204363)) (node (lf 1302683) (lf 1008911876090257472) (lf 1302683) (lf 1302683)) (node (lf 106115288719541) (lf 819750793317302312) (lf 106115288719541) (lf 106115288719541)) (node (lf 761883) (lf 127552879132686) (lf 761883) (lf 761883))) (node (node (lf 684626317392527492) (lf 3342663) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005338427527) (lf 6641611572038928285712) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581121) (lf 7527136368864564609070) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 130853024677926) (lf 1925351) (lf 1925351))) (node (node (lf 783713206178758790) (lf 918823943845543952) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11142112669538808283150) (lf 7527055291976643887128) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15638143185) (lf 140747891392526) (lf 15638143185) (lf 15638143185)) (node (lf 893035) (lf 7969741127546529169444) (lf 893035) (lf 893035))) (node (node (lf 47832446984211) (lf 10603749406) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702591025317) (lf 7084369465202851627036) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 8560027915313891016712) (lf 16309215443) (lf 16309215443)) (node (lf 7986815033) (lf 1108016362028974190) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 4630814725) (lf 4630814725)) (node (lf 10551816850382935736334) (lf 15033172035) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 417835) (lf 918839882200645672) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 135249863294996) (lf 6510321741) (lf 6510321741))) (node (node (lf 42333143965709) (lf 3318163) (lf 42333143965709) (lf 42333143965709)) (node (lf 10920940896786378440712) (lf 7527136352371890192400) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1153027620231151800) (lf 105565196386356) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 114361557975096) (lf 7852564549) (lf 7852564549))) (node (node (lf 97316510998665) (lf 878296495538143256) (lf 97316510998665) (lf 97316510998665)) (node (lf 131403384971407) (lf 7896071238244798824472) (lf 131403384971407) (lf 131403384971407)) (node (lf 1053954476615417994) (lf 14496784472) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 7969876235535350530084) (lf 1957999) (lf 1957999))) (node (node (lf 118209782161559) (lf 123156241842216) (lf 118209782161559) (lf 118209782161559)) (node (lf 30239992635415) (lf 810734797835272222) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443285653) (lf 7305739390291907379208) (lf 16443285653) (lf 16443285653)) (node (lf 17249001711) (lf 8707800059272789360708) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1543626759) (lf 3359023) (lf 1543626759) (lf 1543626759)) (node (lf 1368227) (lf 6346382602065745772560) (lf 1368227) (lf 1368227)) (node (lf 4362575901) (lf 8264925065921484406828) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 130851950936086) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552868493) (lf 3441009) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403964941) (lf 7895909108658213191704) (lf 59926403964941) (lf 59926403964941)) (node (lf 1459221259480481796) (lf 8265105215404137693238) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274567) (lf 129755660517446) (lf 7047274567) (lf 7047274567))) (node (node (lf 1220629) (lf 13087473688) (lf 1220629) (lf 1220629)) (node (lf 105564995960976) (lf 7895918118056491204636) (lf 105564995960976) (lf 105564995960976)) (node (lf 130305886871749) (lf 17181311131) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852679219) (lf 1062946280223637542) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759301653) (lf 963877534184423468) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968418983) (lf 7084333437505344225310) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 6051198665889813790732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 810742502000967812) (lf 8264852992934283558928) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362592311) (lf 7896125292435443646508) (lf 4362592311) (lf 4362592311)) (node (lf 123709890961617) (lf 108862657576996) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 25840603750411) (lf 3441021) (lf 25840603750411) (lf 25840603750411)) (node (lf 103915728511117) (lf 864774695634141208) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027382981) (lf 828747552714588168) (lf 14027382981) (lf 14027382981)) (node (lf 15503777959) (lf 17181638744) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339658901) (lf 89620801191966) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638464533) (lf 94568469331996) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898083468) (lf 82472499068936) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662517) (lf 140749837828152) (lf 16443662517) (lf 16443662517))) (node (node (lf 101715094462601) (lf 12080021539) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953558569) (lf 105563719991326) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973401625) (lf 7969732107153134878732) (lf 5973401625) (lf 5973401625)) (lf 3195149))))) (node (node (node (node (node (lf 90117) (lf 3440913) (lf 90117) (lf 90117)) (node (lf 119309428007061) (lf 918834384642531382) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825655833) (lf 8265060166213724373022) (lf 3825655833) (lf 3825655833)) (node (lf 14564384921) (lf 140749300662284) (lf 14564384921) (lf 14564384921))) (node (node (lf 9740061023700435124228) (lf 3547567) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1368103) (lf 864770297587630096) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 6715425586424339398702) (lf 4228243487) (lf 4228243487)) (node (lf 1013431976714764496) (lf 130852890460196) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 96216999387275) (lf 734170311808974864) (lf 96216999387275) (lf 96216999387275)) (node (lf 130304812884109) (lf 6420241640352802766872) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638077639) (lf 1098963530357309448) (lf 15638077639) (lf 15638077639)) (node (lf 15638249700) (lf 135255768875116) (lf 15638249700) (lf 15638249700))) (node (node (lf 99516339626117) (lf 810737553727979550) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337364) (lf 7084333436405832597532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223377) (lf 107761266884616) (lf 6510223377) (lf 6510223377)) (node (lf 7986667575) (lf 1062963873080770640) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10478164980977407000588) (lf 13691805772) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105565532897460) (lf 819754091852234792) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810643) (lf 1044931880103510030) (lf 1810643) (lf 1810643))) (node (node (lf 11476770955) (lf 3490125) (lf 11476770955) (lf 11476770955)) (node (lf 8486322024707295297670) (lf 7895990169053459496976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 175926223028280) (lf 7896125293534955274286) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925315) (lf 13288996934) (lf 1925315) (lf 1925315))) (node (node (lf 44531361882121) (lf 9664225296) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318524510375) (lf 7084360455804573614104) (lf 97318524510375) (lf 97318524510375)) (node (lf 972891882010476680) (lf 738672804676984854) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 892973) (lf 882802294994272292) (lf 892973) (lf 892973))) (node (node (lf 84023517438318590189256710) (lf 94568939094056) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 6936804533563976614036) (lf 7527136358968959959068) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443400389) (lf 7969741112153366380552) (lf 16443400389) (lf 16443400389)) (node (lf 7047159865) (lf 7969930289725995352120) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 10000375941) (lf 10000375941)) (node (lf 122606218043535) (lf 6346364587667236257808) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548443) (lf 963882476215304232) (lf 1548443) (lf 1548443)) (node (lf 761885) (lf 1153051256911921172) (lf 761885) (lf 761885))) (node (node (lf 86321394720907) (lf 3490145) (lf 86321394720907) (lf 86321394720907)) (node (lf 7181033515) (lf 117657408552976) (lf 7181033515) (lf 7181033515)) (node (lf 581699) (lf 8265060178308352278580) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 134152767569976) (lf 15638241477) (lf 15638241477))) (node (node (lf 936828446616682632) (lf 810731500307120152) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8781505959783715651726) (lf 117657945423896) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388872717) (lf 16509747227) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877742) (lf 8781623046772594769956) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171532423) (lf 819749701120606252) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104703966975552176150) (lf 963857187447570462) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269451923604) (lf 9076626821371245559816) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577847519) (lf 9076770976141740277840) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 4765048839) (lf 4765048839)) (node (lf 24741763391493) (lf 7526974222785304559632) (lf 24741763391493) (lf 24741763391493)) (node (lf 4094009373) (lf 7896017206044386557996) (lf 4094009373) (lf 4094009373)) (node (lf 1826975) (lf 972874286602321942) (lf 1826975) (lf 1826975))) (node (node (lf 6346382602072256233604) (lf 3408249) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068532865973856059404) (lf 6641539518842936737816) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1613957) (lf 8265105220901695832128) (lf 1613957) (lf 1613957)) (node (lf 7986798631) (lf 127557308317776) (lf 7986798631) (lf 7986798631))) (node (node (lf 29139004465157) (lf 89620666974236) (lf 29139004465157) (lf 29139004465157)) (node (lf 92487031301390908245950482) (lf 819740897712603164) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306960662733) (lf 1044942876092203076) (lf 130306960662733) (lf 130306960662733)) (node (lf 16577880275) (lf 8707691956389057855526) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759285257) (lf 918829986595848227) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010591510958326464662) (lf 7084360459103108497438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 101164465455116) (lf 118211661586583) (lf 118211661586583)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 1204357) (lf 1204357)) (node (lf 972878684850667668) (lf 918839882200645667) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 31339638497305) (lf 783720896249823272) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843417) (lf 90169483231246) (lf 1843417) (lf 1843417))) (node (node (lf 84122371432583) (lf 3293509) (lf 84122371432583) (lf 84122371432583)) (node (lf 88858040197222780681601030) (lf 6420241635954756255760) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1581247) (lf 7896017207143898185774) (lf 1581247) (lf 1581247)) (node (lf 1153045214430691536) (lf 11812519974) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 96217938911371) (lf 774698305241579536) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488486540) (lf 7527046284777389129752) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15637995657) (lf 936833944040112140) (lf 15637995657) (lf 15637995657)) (node (lf 15906726091) (lf 135256305746036) (lf 15906726091) (lf 15906726091))) (node (node (lf 6641530511650192507012) (lf 864780749256523806) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 8264925057125391384604) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556881) (lf 129751499767816) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781943) (lf 140751448440912) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 2483101701) (lf 2483101701)) (node (lf 121506572181645) (lf 1008918473160097859) (lf 121506572181645) (lf 121506572181645)) (node (lf 105565532881048) (lf 963869282075574312) (lf 105565532881048) (lf 105565532881048)) (node (lf 1827019) (lf 1153051256509267982) (lf 1827019) (lf 1827019))) (node (node (lf 13624500363) (lf 3408215) (lf 13624500363) (lf 13624500363)) (node (lf 31338833174537) (lf 7527082309176361648144) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197744817) (lf 8265105211006091182126) (lf 141300197744817) (lf 141300197744817)) (node (lf 8929278100447367282850) (lf 15839133804) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1225023080250834952) (lf 878287699444989976) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 97318524477583) (lf 8264952076524132401176) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044953874766004360) (lf 11141341222) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 130307497500845) (lf 1062946280089419812) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615582834835) (lf 98966985670696) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 7896125283639350624284) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832836757) (lf 828759097586679816) (lf 14832836757) (lf 14832836757)) (node (lf 1693418338057388088) (lf 9076734934150581715000) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 13221798021) (lf 3162411) (lf 13221798021) (lf 13221798021)) (node (lf 999903581552459918) (lf 7084234350616960499728) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1466539) (lf 1008923970718318632) (lf 1466539) (lf 1466539)) (node (lf 1810637) (lf 101165136543766) (lf 1810637) (lf 1810637))) (node (node (lf 112710479093899) (lf 3195235) (lf 112710479093899) (lf 112710479093899)) (node (lf 15772000427) (lf 6346382606463792283672) (lf 15772000427) (lf 15772000427)) (node (lf 1630403) (lf 7527136373262611120182) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 118760409858116) (lf 15906676901) (lf 15906676901))) (node (node (lf 1204243) (lf 864774695835664408) (lf 1204243) (lf 1204243)) (node (lf 97318524526737) (lf 6346391615862070296604) (lf 97318524526737) (lf 97318524526737)) (node (lf 100344237589254090412032012) (lf 828752501791981604) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315726417) (lf 1153049058962374692) (lf 7315726417) (lf 7315726417))) (node (node (lf 7895918115861830975622) (lf 878307491996762156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669491) (lf 6715389548831227346974) (lf 135802102669491) (lf 135802102669491)) (node (lf 52232775721031) (lf 8560262102494514708488) (lf 52232775721031) (lf 52232775721031)) (node (lf 140753462083774) (lf 1153051260938453072) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 13355786375) (lf 3506487) (lf 13355786375) (lf 13355786375)) (node (lf 29140078338053) (lf 6346391609265000529936) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953559213) (lf 100067101294636) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 7969822184643240591382) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7527046286980775231620) (lf 3506553) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577771) (lf 86871619387416) (lf 130304007577771) (lf 130304007577771)) (node (lf 1630279) (lf 123159664394326) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 135253889826896) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321931657363) (lf 864776894858919964) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388627) (lf 963856087935942684) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 1071984265065775208) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 1153051258119880742) (lf 2007157) (lf 2007157))) (node (node (lf 10330428896601853558792) (lf 963865983540641827) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653869361651826838) (lf 8264952079822667284510) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 129751768203276) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3162391) (lf 1204359) (lf 1204359)) (node (lf 237595) (lf 12886237248) (lf 237595) (lf 237595)) (node (lf 4362543145) (lf 11543085096) (lf 4362543145) (lf 4362543145)) (node (lf 778333) (lf 108861181181966) (lf 778333) (lf 778333))) (node (node (lf 9731907717) (lf 3227975) (lf 9731907717) (lf 9731907717)) (node (lf 88859811120685952352403462) (lf 7527046280379342618640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 100067235512366) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 118758396592166) (lf 1990885) (lf 1990885))) (node (node (lf 783705509597364358) (lf 864770297587589136) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 61026049810447) (lf 6641611576436974796824) (lf 61026049810447) (lf 61026049810447)) (node (lf 15638143173) (lf 828747553117241358) (lf 15638143173) (lf 15638143173)) (node (lf 15772246187) (lf 6789149506826970382372) (lf 15772246187) (lf 15772246187))) (node (node (lf 47832447000599) (lf 918821190502998046) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447573) (lf 98966515908636) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761491) (lf 792723703497785352) (lf 1761491) (lf 1761491)) (node (lf 7986913369) (lf 140753059053672) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 4630618117) (lf 4630618117)) (node (lf 990895282651873420) (lf 14362001475) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516147) (lf 12214255656) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 114359142055956) (lf 1663131) (lf 1663131))) (node (node (lf 24740957888523) (lf 3391835) (lf 24740957888523) (lf 24740957888523)) (node (lf 57728185999397) (lf 7527091316375616405520) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197695665) (lf 7896026217641687826484) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852630117) (lf 2097328) (lf 7852630117) (lf 7852630117))) (node (node (lf 97316511015049) (lf 89620398538776) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403519221903) (lf 8264961083723387158552) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772262603) (lf 13154607172) (lf 15772262603) (lf 15772262603)) (node (lf 130307833036972) (lf 8560118002699601379364) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 118208171548823) (lf 112161125400616) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772698647) (lf 8265105201110486532124) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443482309) (lf 1098975075229401096) (lf 16443482309) (lf 16443482309)) (node (lf 208914994659388) (lf 8781695115361749106744) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 1543577607) (lf 3457325) (lf 1543577607) (lf 1543577607)) (node (lf 352291) (lf 8264825971336519286800) (lf 352291) (lf 352291)) (node (lf 1548349) (lf 7527055302971760164908) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 118757322850326) (lf 6510338135) (lf 6510338135))) (node (node (lf 112709673787525) (lf 3285391) (lf 112709673787525) (lf 112709673787525)) (node (lf 8633859947400709554314) (lf 7084252369413516525592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1459221259950268482) (lf 7896125297933001785398) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 9003074085041038983332) (lf 114362497499206) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013723795) (lf 10200834072) (lf 12013723795) (lf 12013723795)) (node (lf 105564995961004) (lf 7084261378811794538524) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344827939109294114897932) (lf 1044926383417786406) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 202317522337872) (lf 936845490657034278) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 7896026205551422750854) (lf 11543273516) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669479) (lf 7895981169550786134046) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 1153052355618258952) (lf 65426780905495) (lf 65426780905495)) (lf 3162371))) (node (node (node (lf 11208417415) (lf 3473723) (lf 11208417415) (lf 11208417415)) (node (lf 99517413499013) (lf 7084261372214724771856) (lf 99517413499013) (lf 99517413499013)) (node (lf 12684992669) (lf 7896071249239915102252) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401323098192) (lf 11812503588) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 17043571204103) (lf 3375485) (lf 17043571204103) (lf 17043571204103)) (node (lf 103915728511141) (lf 783709901133512728) (lf 103915728511141) (lf 103915728511141)) (node (lf 15503909063) (lf 738675560167014408) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 130856380121176) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537312403) (lf 10469531676) (lf 10537312403) (lf 10537312403)) (node (lf 29140480991253) (lf 6715389547731715719196) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707800064226900869260) (lf 78074452492296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958565) (lf 1044936280431722552) (lf 958565) (lf 958565))) (node (node (lf 84122774184073) (lf 819754092724666420) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772813353) (lf 7896026205547059920926) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 6125057699778824273932) (lf 1777753) (lf 1777753)) (lf 3293449)))) (node (node (node (node (lf 1335435) (lf 3424537) (lf 1335435) (lf 1335435)) (node (lf 1269907) (lf 1008913531800387648) (lf 1269907) (lf 1269907)) (node (lf 101717107974297) (lf 864786790262095912) (lf 101717107974297) (lf 101717107974297)) (node (lf 778323) (lf 129751902421006) (lf 778323) (lf 778323))) (node (node (lf 1138699) (lf 3244363) (lf 1138699) (lf 1138699)) (node (lf 819750800901554310) (lf 6715398548333900709904) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1441187619047702584) (lf 105564793733166) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 135251071254566) (lf 1990887) (lf 1990887))) (node (node (lf 1187857) (lf 918813493921603600) (lf 1187857) (lf 1187857)) (node (lf 11142328850567594852390) (lf 95667712540696) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14564335753) (lf 10403086356) (lf 14564335753) (lf 14564335753)) (node (lf 7315742797) (lf 8560036937906308562980) (lf 7315742797) (lf 7315742797))) (node (node (lf 30238650327047) (lf 13087522846) (lf 30238650327047) (lf 30238650327047)) (node (lf 134702591025301) (lf 7527091322972686172188) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 8707601867903835865096) (lf 14430134419) (lf 14430134419)) (node (lf 7986683961) (lf 140753864360052) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 9463472261) (lf 3326245) (lf 9463472261) (lf 9463472261)) (node (lf 10551960965571011592206) (lf 15033983072) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11584834534455200006170) (lf 12885426216) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 794717) (lf 792723704303091732) (lf 794717) (lf 794717))) (node (node (lf 42334217707533) (lf 3375457) (lf 42334217707533) (lf 42334217707533)) (node (lf 10920940896786378424328) (lf 105562780467216) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1153027620231151792) (lf 7896071253637961613364) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852564517) (lf 118759604551736) (lf 7852564517) (lf 7852564517))) (node (node (lf 114908697043081) (lf 783709901133471768) (lf 114908697043081) (lf 114908697043081)) (node (lf 131403384938639) (lf 8265006119719660945432) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 15570526312) (lf 1679437) (lf 1679437)) (node (lf 7449960495) (lf 8707745998485074772004) (lf 7449960495) (lf 7449960495))) (node (node (lf 100615985488019) (lf 123158389325864) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 819741997224230942) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854691524) (lf 7674674271766769500168) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 17249001695) (lf 1153051260133146692) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 2617368583) (lf 3408175) (lf 2617368583) (lf 2617368583)) (node (lf 1400995) (lf 6420169578360718196752) (lf 1400995) (lf 1400995)) (node (lf 532541) (lf 6715425585324827770924) (lf 532541) (lf 532541)) (node (lf 1843423) (lf 135249997512726) (lf 1843423) (lf 1843423))) (node (node (lf 95118293049477) (lf 3457393) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403915789) (lf 8264843990133075312664) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679557) (lf 112163071557696) (lf 1679557) (lf 1679557)) (node (lf 7047274535) (lf 130855172161606) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944596496403) (lf 963853888912908312) (lf 15944596496403) (lf 15944596496403)) (node (lf 105564995944592) (lf 8264852999531353325596) (lf 105564995944592) (lf 105564995944592)) (node (lf 112713566560397) (lf 882806692436803640) (lf 112713566560397) (lf 112713566560397)) (node (lf 7718199347) (lf 1098975077242667046) (lf 7718199347) (lf 7718199347))) (node (node (lf 48929945346069) (lf 1008900880973979692) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968418967) (lf 7527055295275178770462) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511405016791359471638) (lf 82472767504396) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3227907))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (node (lf 1026919682631049378) (lf 774698303698042896) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362592303) (lf 8265060173910305767468) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474265) (lf 114360215797796) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 25840603750407) (lf 3473789) (lf 25840603750407) (lf 25840603750407)) (node (lf 130304812916909) (lf 918817891967893528) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564253893) (lf 936833943771676680) (lf 14564253893) (lf 14564253893)) (node (lf 1908841) (lf 134155988795496) (lf 1908841) (lf 1908841))) (node (node (lf 10537345173) (lf 774708756708950046) (lf 10537345173) (lf 10537345173)) (node (lf 64325255864357) (lf 7895981168451274506268) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 90169080578056) (lf 1712209) (lf 1712209)) (node (lf 16443547829) (lf 140750643134532) (lf 16443547829) (lf 16443547829))) (node (node (lf 119307280507017) (lf 12080930868) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953558553) (lf 7896071241543333707806) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288921) (lf 8560027917512914272268) (lf 6510288921) (lf 6510288921)) (lf 3244301))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 119309428007049) (lf 12214255651) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953542185) (lf 117658348077086) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272279) (lf 7674674273965792755724) (lf 15101272279) (lf 15101272279))) (node (node (lf 9740061028098481635332) (lf 3178821) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 30239724216359) (lf 918813493921382416) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575607) (lf 7084360467899201519662) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942040) (lf 134151425392676) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 87420906365063) (lf 734173610343907344) (lf 87420906365063) (lf 87420906365063)) (node (lf 6936768500368374268044) (lf 6641602569237720039448) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027382921) (lf 698136016963354636) (lf 14027382921) (lf 14027382921)) (node (lf 7449976939) (lf 17181802604) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537312389) (lf 810734798842003486) (lf 10537312389) (lf 10537312389)) (node (lf 101716973740197) (lf 7527055294175667142684) (lf 101716973740197) (lf 101716973740197)) (node (lf 1513262256791060496) (lf 114358336749576) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16577880279) (lf 1071971072335528016) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1089541) (lf 3490077) (lf 1089541) (lf 1089541)) (node (lf 10478164998020038606868) (lf 963882476215304227) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864792845495992472) (lf 864790088797028392) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810635) (lf 1062946278613024782) (lf 1810635) (lf 1810635))) (node (node (lf 13624254603) (lf 3539277) (lf 13624254603) (lf 13624254603)) (node (lf 31338833174565) (lf 8264925050528321617936) (lf 31338833174565) (lf 31338833174565)) (node (lf 175926223011896) (lf 8265060175009817395246) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925283) (lf 13960085584) (lf 1925283) (lf 1925283))) (node (node (lf 1224988445433233416) (lf 13087408144) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 97318524510351) (lf 7527082313574408159256) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044949476048404616) (lf 738675561106538518) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7315497005) (lf 891809494249029668) (lf 7315497005) (lf 7315497005))) (node (node (lf 84023517546404981246148614) (lf 107213926793256) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 105563585773596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14161584277) (lf 8560036922513145774088) (lf 14161584277) (lf 14161584277)) (node (lf 1693418338862825560) (lf 8560226100085774745656) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 11074117765) (lf 3375401) (lf 11074117765) (lf 11074117765)) (node (lf 855771350710796430) (lf 6420151563962208682000) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564851) (lf 1008918473160097832) (lf 1564851) (lf 1564851)) (node (lf 1843421) (lf 90170020102166) (lf 1843421) (lf 1843421))) (node (node (lf 95117487743115) (lf 3514795) (lf 95117487743115) (lf 95117487743115)) (node (lf 90068884478223274941366282) (lf 123154966773776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 614467) (lf 117659824472116) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 135252279214136) (lf 15638241445) (lf 15638241445))) (node (node (lf 7674638247921714299016) (lf 819744752580083736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8781505959783715618958) (lf 123155503644696) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928820162573) (lf 16510050422) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976937) (lf 9076770951952484466724) (lf 7449976937) (lf 7449976937))) (node (node (lf 118209782210711) (lf 864785690750451747) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407757334) (lf 1008893184392364062) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269854576788) (lf 7969885227341442498568) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 140753999085790) (lf 8707908152260916215888) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9597689991) (lf 9597689991)) (node (lf 55528357437477) (lf 85771570872336) (lf 55528357437477) (lf 55528357437477)) (node (lf 499757) (lf 8264952087519248678956) (lf 499757) (lf 499757)) (node (lf 1843297) (lf 1062946279149895702) (lf 1843297) (lf 1843297))) (node (node (lf 7526974222789667537028) (lf 3424633) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11068532865973856010252) (lf 6715326495137909162008) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15369543813) (lf 117661435084876) (lf 15369543813) (lf 15369543813)) (node (lf 6912794663) (lf 129756331606096) (lf 6912794663) (lf 6912794663))) (node (node (lf 83417800140907063963435012) (lf 878296495806578716) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282405043) (lf 864776894657396764) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323533) (lf 1044943975603830854) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880243) (lf 1153035864956862502) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945329673) (lf 918829992434565166) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925158) (lf 7527082316872943042590) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 107761535320076) (lf 135804116066455) (lf 135804116066455)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 1335429) (lf 1335429)) (node (lf 7969822186296669536392) (lf 918839888039215168) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825639465) (lf 819749693805658152) (lf 3825639465) (lf 3825639465)) (node (lf 15101272217) (lf 91268994875406) (lf 15101272217) (lf 15101272217))) (node (node (lf 9731907719) (lf 3342661) (lf 9731907719) (lf 9731907719)) (node (lf 88859811120685952419553314) (lf 6641602564839673528336) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819292335) (lf 8264952088618760306734) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 101166210285606) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96217938911367) (lf 878296495001272336) (lf 96217938911367) (lf 96217938911367)) (node (lf 8707709974640019669132) (lf 94568200896536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564335813) (lf 1044920335097200652) (lf 14564335813) (lf 14564335813)) (node (lf 15906726059) (lf 17181868148) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 864777994370547742) (lf 1237015) (lf 1237015)) (node (lf 134702322573477) (lf 6715425576528734748700) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101206673) (lf 135249057988616) (lf 15101206673) (lf 15101206673)) (node (lf 16577650871) (lf 1108004267401068632) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 4630585349) (lf 4630585349)) (node (lf 846763051944411276) (lf 1008918479804039244) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516157) (lf 1008905279020367912) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 90169885884436) (lf 1826971) (lf 1826971))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 57728185999399) (lf 98965710602256) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115557171377) (lf 7084369478396991160372) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 15973351534) (lf 1876069) (lf 1876069))) (node (node (lf 79724190736521) (lf 734173610880778264) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403519221927) (lf 7084369463003828371480) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663051) (lf 1441819) (lf 1663051) (lf 1663051)) (node (lf 130307833233612) (lf 1098975077108449316) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 118207768879251) (lf 100066497314856) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 8265060165114212745244) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443449541) (lf 972874285662797832) (lf 16443449541) (lf 16443449541)) (node (lf 1693417238545760312) (lf 8560262128882793775160) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 7231862348606289805445) (lf 3244331) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8191210140077751713934) (lf 7526956208386795044880) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1466523) (lf 6641611587432091074604) (lf 1466523) (lf 1466523)) (node (lf 1810589) (lf 107762206408726) (lf 1810589) (lf 1810589))) (node (node (lf 112711552835723) (lf 3309923) (lf 112711552835723) (lf 112711552835723)) (node (lf 11745452171) (lf 6420169582758764707864) (lf 11745452171) (lf 11745452171)) (node (lf 1663171) (lf 105565330604086) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 129755526299716) (lf 16443547845) (lf 16443547845))) (node (node (lf 1543675923) (lf 918823944382414872) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783057) (lf 6420178592157042720796) (lf 106114751783057) (lf 106114751783057)) (node (lf 100344827885064449117683724) (lf 1044925283906158628) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1657385143260479568) (lf 1153051257985663012) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7896026205551489900690) (lf 918828892922937388) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015777091751) (lf 7084324430306089467934) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254343) (lf 8707908112678497615880) (lf 65426915254343) (lf 65426915254343)) (node (lf 135255903944894) (lf 1153052362329145452) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 10134610055) (lf 3522871) (lf 10134610055) (lf 10134610055)) (node (lf 88255274378863047984037892) (lf 6420178585559972954128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559197) (lf 8264961094718503436332) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457348696) (lf 9076626829067826954262) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7527046286980976582788) (lf 3539321) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 95119232770189) (lf 7895918115857467949080) (lf 95119232770189) (lf 95119232770189)) (node (lf 1468220762288046086) (lf 698134917183275016) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 15638257831) (lf 17181573200) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516071190675) (lf 878307490923020316) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308953267) (lf 1008892084880736284) (lf 16308953267) (lf 16308953267)) (node (lf 130306960629901) (lf 1108013062084804712) (lf 130306960629901) (lf 130306960629901)) (node (lf 958579) (lf 1153052357631524902) (lf 958579) (lf 958579))) (node (node (lf 10330573028832560988180) (lf 1008901984982138926) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653868811560468630) (lf 7084369466302363254814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 134149814779916) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 1335431) (lf 1335431)) (node (lf 253979) (lf 12885450816) (lf 253979) (lf 253979)) (node (lf 4362543129) (lf 1008900880973791272) (lf 4362543129) (lf 4362543129)) (node (lf 761939) (lf 114358739402766) (lf 761939) (lf 761939))) (node (node (lf 10268778629) (lf 3260743) (lf 10268778629) (lf 10268778629)) (node (lf 100617059360903) (lf 94567664025616) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564847) (lf 7896026214343152943150) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 127554489745446) (lf 1876163) (lf 1876163))) (node (node (lf 783713206245908618) (lf 864770297789153296) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 61027123585063) (lf 6715398552731947221016) (lf 61027123585063) (lf 61027123585063)) (node (lf 14564237449) (lf 936833944174329870) (lf 14564237449) (lf 14564237449)) (node (lf 1071986469458493610) (lf 7231871364596804927524) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 30238650327059) (lf 918841536971112478) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702859493557) (lf 7896017197248293535772) (lf 134702859493557) (lf 134702859493557)) (node (lf 1990867) (lf 6789140484234552836104) (lf 1990867) (lf 1990867)) (node (lf 7986913337) (lf 1099008063262589036) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 2483200005) (lf 2483200005)) (node (lf 8117414155484147122316) (lf 14362894422) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516139) (lf 963870381587218472) (lf 516139) (lf 516139)) (node (lf 999920077649821850) (lf 118757188632596) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 15944059559941) (lf 3490139) (lf 15944059559941) (lf 15944059559941)) (node (lf 57727112224777) (lf 100065222246416) (lf 57727112224777) (lf 57727112224777)) (node (lf 869299194305118384) (lf 8264961099116549947444) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693637) (lf 107764488110136) (lf 7315693637) (lf 7315693637))) (node (node (lf 114908697059465) (lf 774708756306296856) (lf 114908697059465) (lf 114908697059465)) (node (lf 96218744414351) (lf 7527136356769936703512) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980235) (lf 13288824902) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 8707691955289546227748) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615582834823) (lf 112163272884264) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424767508519) (lf 774706000279437342) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832672917) (lf 140749300629512) (lf 14832672917) (lf 14832672917)) (node (lf 208914457788476) (lf 8781713129760258621496) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 2617319431) (lf 3506477) (lf 2617319431) (lf 2617319431)) (node (lf 417827) (lf 5829873768000938803216) (lf 417827) (lf 417827)) (node (lf 4362575925) (lf 95669054717996) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 127553416003606) (lf 6510338079) (lf 6510338079))) (node (node (lf 95118293082253) (lf 3375473) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 7526974227183351070744) (lf 1417261) (lf 1417261)) (node (lf 1459208065340948484) (lf 117659958689846) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1892455) (lf 118760544075846) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 10939990040) (lf 14161207443) (lf 14161207443)) (node (lf 97318457409680) (lf 7526983236581629083676) (lf 97318457409680) (lf 97318457409680)) (node (lf 130306155323595) (lf 101166882185272) (lf 130306155323595) (lf 130306155323595)) (node (lf 202317388120144) (lf 972874287676063782) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 1253401) (lf 963864889196724268) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 8264916051025648255006) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 78074720927756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3187075))) (node (node (node (lf 13355901063) (lf 3350935) (lf 13355901063) (lf 13355901063)) (node (lf 125906229502117) (lf 7526983229984559317008) (lf 125906229502117) (lf 125906229502117)) (node (lf 864795044384964764) (lf 8265006130714777223212) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123710025179345) (lf 101166076067876) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 25839664226311) (lf 3391869) (lf 25839664226311) (lf 25839664226311)) (node (lf 97318390243469) (lf 810731499300388888) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430036103) (lf 747682759421771784) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 134154915053656) (lf 16577781959) (lf 16577781959))) (node (node (lf 12147925139) (lf 13087506460) (lf 12147925139) (lf 12147925139)) (node (lf 64324987412517) (lf 7084324429206577840156) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898132620) (lf 6789041405042750504968) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958517) (lf 1062950678941237304) (lf 958517) (lf 958517))) (node (node (lf 101715094462613) (lf 864790095440904244) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772813337) (lf 8264961087021922041886) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288983) (lf 7231862344203410636812) (lf 6510288983) (lf 6510288983)) (lf 3326217)))) (node (node (node (node (lf 1597579) (lf 3490073) (lf 1597579) (lf 1597579)) (node (lf 1269899) (lf 13690830883) (lf 1269899) (lf 1269899)) (node (lf 106115288719513) (lf 918829986595848232) (lf 106115288719513) (lf 106115288719513)) (node (lf 778315) (lf 135249460641806) (lf 778315) (lf 778315))) (node (node (lf 1006739467) (lf 3375437) (lf 1006739467) (lf 1006739467)) (node (lf 1035927981531652258) (lf 7084333429808762830864) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1441187619047702584) (lf 7896071250339426730030) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 17181229094) (lf 1892547) (lf 1892547))) (node (node (lf 9346855575561) (lf 918841536031588368) (lf 9346855575561) (lf 9346855575561)) (node (lf 11142328842320922066958) (lf 7895990173451506008088) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15638077577) (lf 828747553519894548) (lf 15638077577) (lf 15638077577)) (node (lf 893029) (lf 8707610890496253411364) (lf 893029) (lf 893029))) (node (node (lf 47830836371463) (lf 963857187447791646) (lf 47830836371463) (lf 47830836371463)) (node (lf 134702859460773) (lf 100066027552796) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564352197) (lf 1153011673687425032) (lf 14564352197) (lf 14564352197)) (node (lf 7852597337) (lf 140753998577782) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 10000343173) (lf 10000343173)) (node (lf 10551960982613777399830) (lf 5756068777307456864272) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564861) (lf 963875879145439272) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 7231862348601457147924) (lf 6510321693) (lf 6510321693))) (node (node (lf 24740957888517) (lf 3408225) (lf 24740957888517) (lf 24740957888517)) (node (lf 1400875) (lf 8265006115321614434320) (lf 1400875) (lf 1400875)) (node (lf 1153027620231119024) (lf 8265006135112823734324) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778560549) (lf 127555697705016) (lf 6778560549) (lf 6778560549))) (node (node (lf 114910844559501) (lf 783715955561054232) (lf 114910844559501) (lf 114910844559501)) (node (lf 7010555477762724118670) (lf 112160387203096) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388921925) (lf 15838961772) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927727) (lf 7969885242734605287460) (lf 7449927727) (lf 7449927727))) (node (node (lf 118208171532435) (lf 783720896249823267) (lf 118208171532435) (lf 118208171532435)) (node (lf 93694038668630720082395158) (lf 864777994169024542) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 990910679371776148) (lf 7969822176946659196936) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 17249001663) (lf 8707800060372300988486) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 4764852231) (lf 3457327) (lf 4764852231) (lf 4764852231)) (node (lf 1466531) (lf 6641530507245635469328) (lf 1466531) (lf 1466531)) (node (lf 4094074925) (lf 7084360466799689891884) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 17181098006) (lf 15101321375) (lf 15101321375))) (node (node (lf 112710479093893) (lf 3482023) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068316684945203691532) (lf 711652306692849688) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15369609413) (lf 7896125303430559924288) (lf 15369609413) (lf 15369609413)) (node (lf 7449927751) (lf 135253218738246) (lf 7449927751) (lf 7449927751))) (node (node (lf 29139004465171) (lf 963877532842246168) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 774704900767809564) (lf 1466419) (lf 1466419)) (node (lf 130305886871693) (lf 936849887965347896) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577896691) (lf 140749300875302) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301641) (lf 810743601377476654) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015642742935) (lf 95668115193886) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215052822) (lf 90169349013516) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3260675))) (node (node (node (lf 13745036271623) (lf 3473729) (lf 13745036271623) (lf 13745036271623)) (node (lf 1026915284114751620) (lf 783705503087001616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592287) (lf 117659287601196) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474257) (lf 118758262374436) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9961376916589078724614) (lf 3506557) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130304007577741) (lf 10200875032) (lf 130304007577741) (lf 130304007577741)) (node (lf 15637995717) (lf 972862740790706184) (lf 15637995717) (lf 15637995717)) (node (lf 860263) (lf 135255500439656) (lf 860263) (lf 860263))) (node (node (lf 99516071190661) (lf 774706001822973982) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864341) (lf 8264916049926136627228) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223437) (lf 91268592222216) (lf 6510223437) (lf 6510223437)) (node (lf 134706416615604) (lf 972886382975057990) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 119309428007063) (lf 963869287243235380) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362543159) (lf 8265006123018195828766) (lf 4362543159) (lf 4362543159)) (node (lf 1549291054346977304) (lf 8707601870102859120652) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3162383))))) (node (node (node (node (node (lf 1106053) (lf 3490065) (lf 1106053) (lf 1106053)) (node (lf 828746454143238280) (lf 12214362166) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953542169) (lf 123155906297886) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622509721) (lf 1153051256375050252) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 9740061028098951421958) (lf 3195205) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 30239321546759) (lf 9664004112) (lf 30239321546759) (lf 30239321546759)) (node (lf 12953575599) (lf 7527082325669036064814) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942032) (lf 135250937036836) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 96216999387271) (lf 89619861667856) (lf 96216999387271) (lf 96216999387271)) (node (lf 8707709976289488486564) (lf 6715389545532692463640) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638143175) (lf 10403020812) (lf 15638143175) (lf 15638143175)) (node (lf 13355938164705535279146) (lf 135255903092846) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 12147990677) (lf 819744752982736926) (lf 12147990677) (lf 12147990677)) (node (lf 101716973740181) (lf 95667980976156) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101206733) (lf 118756383326216) (lf 15101206733) (lf 15101206733)) (node (lf 16577880247) (lf 1098992670099800144) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 872488965) (lf 3522845) (lf 872488965) (lf 872488965)) (node (lf 10478164998020038606860) (lf 963882476215304259) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101717040857240) (lf 918833285130780712) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810587) (lf 140749300678670) (lf 1810587) (lf 1810587))) (node (node (lf 11476787339) (lf 3178833) (lf 11476787339) (lf 11476787339)) (node (lf 22542605918217) (lf 6715425569931664982032) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691389105) (lf 117659421818926) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990851) (lf 14496956504) (lf 1990851) (lf 1990851))) (node (node (lf 1225023080250851340) (lf 1008885487811190800) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 131403519221931) (lf 98966247473176) (lf 131403519221931) (lf 131403519221931)) (node (lf 1044953874094915720) (lf 1044920335768289302) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7315497005) (lf 972874287541846052) (lf 7315497005) (lf 7315497005))) (node (node (lf 84023517546408279848181766) (lf 95668450738216) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857885867424759956) (lf 7896071240443822080028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443400341) (lf 8707610875103090622472) (lf 16443400341) (lf 16443400341)) (node (lf 1693418338862825528) (lf 8707800052675719594040) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 13221601413) (lf 3424553) (lf 13221601413) (lf 13221601413)) (node (lf 999886538786652302) (lf 6641512492847125954576) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564843) (lf 14362001448) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 91269531746326) (lf 15101305037) (lf 15101305037))) (node (node (lf 112709673787531) (lf 3539297) (lf 112709673787531) (lf 112709673787531)) (node (lf 11745468587) (lf 5829873772398985314328) (lf 11745468587) (lf 11745468587)) (node (lf 680003) (lf 123157382692916) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 17181376568) (lf 16443613413) (lf 16443613413))) (node (node (lf 936845489248256136) (lf 864774695634100248) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8781505959233624260750) (lf 8265105198911463276568) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551661581) (lf 2097307) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976913) (lf 1153040262869221412) (lf 7449976913) (lf 7449976913))) (node (node (lf 118209782145159) (lf 864785697394393132) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107957927) (lf 6420241643651337650206) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 8560181037701221892104) (lf 1761367) (lf 1761367)) (node (lf 140753999085758) (lf 9076843033735778336848) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 10134560903) (lf 3408183) (lf 10134560903) (lf 10134560903)) (node (lf 29139809902597) (lf 8264843985735028801552) (lf 29139809902597) (lf 29139809902597)) (node (lf 499741) (lf 7084369473998944649260) (lf 499741) (lf 499741)) (node (lf 53332555800657) (lf 140749300744214) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 7084261376612771282968) (lf 97318390292645) (lf 97318390292645)) (node (lf 15369609413) (lf 123158993305676) (lf 15369609413) (lf 15369609413)) (node (lf 16040927463) (lf 130855843250256) (lf 16040927463) (lf 16040927463))) (node (node (lf 10182728842672787832836) (lf 783715955829489692) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12148170899) (lf 918820090991149084) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 1044949473161969744) (lf 130306960629957) (lf 130306960629957)) (node (lf 16309182643) (lf 8707908129171172032550) (lf 16309182643) (lf 16309182643))) (node (node (lf 48932092846101) (lf 11678277678) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653869361651925142) (lf 98966650126366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 114358605185036) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 1597573) (lf 1597573)) (node (lf 972878684850667656) (lf 918839882200670272) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 3825639449) (lf 864785690750451752) (lf 3825639449) (lf 3825639449)) (node (lf 1777817) (lf 11812323342) (lf 1777817) (lf 1777817))) (node (node (lf 10268778631) (lf 3162439) (lf 10268778631) (lf 10268778631)) (node (lf 88859811084653856798556166) (lf 6715389541134645952528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292319) (lf 7084369475098456277038) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 108862791794726) (lf 1892581) (lf 1892581))) (node (node (lf 6420178585566483398790) (lf 819734300642795536) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488437388) (lf 7895981166252251250712) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638077637) (lf 10403037198) (lf 15638077637) (lf 15638077637)) (node (lf 16040943819) (lf 17181884534) (lf 16040943819) (lf 16040943819))) (node (node (lf 30238650343447) (lf 918821190502735902) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322573461) (lf 7084360458003596869660) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734800) (lf 17180983304) (lf 123159329734800) (lf 123159329734800)) (node (lf 1112522164304265398) (lf 140751985311832) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 1409392645) (lf 1409392645)) (node (lf 990878240020267148) (lf 14362001443) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499763) (lf 864791188308672552) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 11812372500) (lf 1728715) (lf 1728715))) (node (node (lf 1155085) (lf 3277145) (lf 1155085) (lf 1155085)) (node (lf 57727112241161) (lf 8264952072126085890064) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197728441) (lf 7527091336166825705524) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258181) (lf 16376004724) (lf 7047258181) (lf 7047258181))) (node (node (lf 97316511015053) (lf 711652308504789016) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015240155279) (lf 7527091320773662916632) (lf 105015240155279) (lf 105015240155279)) (node (lf 7181279307) (lf 1441947) (lf 7181279307) (lf 7181279307)) (node (lf 130307833233580) (lf 140749300858916) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 87421443301511) (lf 105564055535656) (lf 87421443301511) (lf 87421443301511)) (node (lf 1499191) (lf 117658213859356) (lf 1499191) (lf 1499191)) (node (lf 14564237461) (lf 1044931879700856840) (lf 14564237461) (lf 14564237461)) (node (lf 208914994790492) (lf 9076770962947600744504) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 1105927) (lf 3309867) (lf 1105927) (lf 1105927)) (node (lf 303139) (lf 83572547584016) (lf 303139) (lf 303139)) (node (lf 1400987) (lf 6715398563727063498796) (lf 1400987) (lf 1400987)) (node (lf 14832738461) (lf 108861718052886) (lf 14832738461) (lf 14832738461))) (node (node (lf 86321394720901) (lf 3342691) (lf 86321394720901) (lf 86321394720901)) (node (lf 15772016811) (lf 6641530511643681980440) (lf 15772016811) (lf 15772016811)) (node (lf 1728707) (lf 8265006136212335362102) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 135253084520516) (lf 16443547813) (lf 16443547813))) (node (node (lf 10134659219) (lf 918817891968114712) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 6641539521041959993372) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344827939109294114947084) (lf 1071946881670430756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 202317522370664) (lf 1153052357497307172) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 7896026202252887867526) (lf 918841537910636588) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505339063) (lf 7527046288075924013086) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106488855) (lf 1153049057083326472) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248821441) (lf 1153055660864077932) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414891845003001860) (lf 6641539514444890226704) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 7527136367765052981292) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348688) (lf 8707800033984021921814) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 130303739125925) (lf 8264852997332330070040) (lf 130303739125925) (lf 130303739125925)) (node (lf 1468229558381068294) (lf 698136016694919176) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16577847527) (lf 127557845188696) (lf 16577847527) (lf 16577847527))) (node (node (lf 10268876947) (lf 918841536836894748) (lf 10268876947) (lf 10268876947)) (node (lf 8929043885775664726162) (lf 6420241642551826022428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132676) (lf 76974940848136) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852679221) (lf 936849889374634040) (lf 7852679221) (lf 7852679221))) (node (node (lf 10330573028832560988168) (lf 1008913530592428078) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1515577) (lf 7527091324072197799966) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 135249326424076) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178761)))) (node (node (node (node (lf 1597575) (lf 3375385) (lf 1597575) (lf 1597575)) (node (lf 1286299) (lf 963875879145463872) (lf 1286299) (lf 1286299)) (node (lf 3825541145) (lf 810743593928343592) (lf 3825541145) (lf 3825541145)) (node (lf 761931) (lf 118756785979406) (lf 761931) (lf 761931))) (node (node (lf 10268844169) (lf 3293511) (lf 10268844169) (lf 10268844169)) (node (lf 127005875364007) (lf 8264916043329066860560) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564831) (lf 8264961095818015064110) (lf 1564831) (lf 1564831)) (node (lf 1876131) (lf 129753513033766) (lf 1876131) (lf 1876131))) (node (node (lf 783713206245908614) (lf 878307490117713936) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 61026049777679) (lf 7084333434206809341976) (lf 61026049777679) (lf 61026049777679)) (node (lf 15637979273) (lf 1044920335231418382) (lf 15637979273) (lf 15637979273)) (node (lf 1941613) (lf 7305658340891777351716) (lf 1941613) (lf 1941613))) (node (node (lf 47830836371475) (lf 10940039198) (lf 47830836371475) (lf 47830836371475)) (node (lf 101716973625493) (lf 8264952078723155656732) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728659) (lf 7969732104954111623176) (lf 1728659) (lf 1728659)) (node (lf 7986815065) (lf 140753327489132) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 4630683653) (lf 3260709) (lf 4630683653) (lf 4630683653)) (node (lf 1302559) (lf 15033720928) (lf 1302559) (lf 1302559)) (node (lf 516123) (lf 1008906378532012072) (lf 516123) (lf 516123)) (node (lf 1810525) (lf 129752305074196) (lf 1810525) (lf 1810525))) (node (node (lf 24740957921293) (lf 3539291) (lf 24740957921293) (lf 24740957921293)) (node (lf 57728185999369) (lf 8264961079325340647440) (lf 57728185999369) (lf 57728185999369)) (node (lf 9445602264933595545776) (lf 7527136372163099492404) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315693605) (lf 108863999754296) (lf 7315693605) (lf 7315693605))) (node (node (lf 114910844559503) (lf 774702703288090648) (lf 114910844559503) (lf 114910844559503)) (node (lf 131403384971431) (lf 105563317338136) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772246155) (lf 13959913552) (lf 15772246155) (lf 15772246155)) (node (lf 130307430383788) (lf 7305793448880598712356) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 118207768879239) (lf 1335336) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424767508503) (lf 783713199668396062) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443482261) (lf 7231952413996934955016) (lf 16443482261) (lf 16443482261)) (node (lf 1711431637323710524) (lf 1153051259327840312) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 4764803079) (lf 3522861) (lf 4764803079) (lf 4764803079)) (node (lf 1351843) (lf 702640709391581200) (lf 1351843) (lf 1351843)) (node (lf 4362575917) (lf 7895990184446622285868) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 129752439291926) (lf 6376054815) (lf 6376054815))) (node (node (lf 112710479126669) (lf 3408241) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926403964965) (lf 85772107743256) (lf 59926403964965) (lf 59926403964965)) (node (lf 11953940561512599404548) (lf 123157516910646) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449944167) (lf 127556637229126) (lf 7449944167) (lf 7449944167))) (node (node (lf 7748434236364146507923) (lf 10201096216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864788446912544912) (lf 86871887822876) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724082829) (lf 127555161251944) (lf 114912724082829) (lf 114912724082829)) (node (lf 1990771) (lf 1044931881714122790) (lf 1990771) (lf 1990771))) (node (node (lf 13745439023113) (lf 963864884029186092) (lf 13745439023113) (lf 13745439023113)) (node (lf 100617327796375) (lf 6715398556030482104350) (lf 100617327796375) (lf 100617327796375)) (node (lf 103366625961301253300994070) (lf 6789041407241773760524) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3195139))) (node (node (node (lf 13356032135) (lf 3375425) (lf 13356032135) (lf 13356032135)) (node (lf 125906229436549) (lf 86871082516496) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564735) (lf 112161729380396) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 107763145932836) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 25840603766799) (lf 3416479) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304007577765) (lf 819738698689347608) (lf 130304007577765) (lf 130304007577765)) (node (lf 1035945575395639430) (lf 96767426232328) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 135254426697816) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321931657349) (lf 963877533110681628) (lf 86321931657349) (lf 86321931657349)) (node (lf 64324987412501) (lf 7527046286976412385308) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854107422429315212) (lf 81372987424776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852564533) (lf 1098979475960266808) (lf 7852564533) (lf 7852564533))) (node (node (lf 119307280507029) (lf 918833285130903604) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825655861) (lf 7527136360068471586846) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348761) (lf 7305649320498383061004) (lf 53332287348761) (lf 53332287348761)) (lf 3178765)))) (node (node (node (node (lf 1335443) (lf 3375389) (lf 1335443) (lf 1335443)) (node (lf 1286173) (lf 13691543628) (lf 1286173) (lf 1286173)) (node (lf 106115288703129) (lf 963865983540641832) (lf 106115288703129) (lf 106115288703129)) (node (lf 12765570287955020955674) (lf 17181032462) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 2885787659) (lf 3391821) (lf 2885787659) (lf 2885787659)) (node (lf 1035923583015338118) (lf 7527055287578597376016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1441187619047702584) (lf 8265006131814288850990) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 12349472824) (lf 1892515) (lf 1892515))) (node (node (lf 44531361898509) (lf 9663963152) (lf 44531361898509) (lf 44531361898509)) (node (lf 11142328850567594852366) (lf 8264925054926368129048) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15638143113) (lf 1044920335634071572) (lf 15638143113) (lf 15638143113)) (node (lf 7315693645) (lf 1153012775078117412) (lf 7315693645) (lf 7315693645))) (node (node (lf 47832447049751) (lf 963877533244899358) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702859460757) (lf 7896026204447548293148) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443449555) (lf 792724803009429512) (lf 16443449555) (lf 16443449555)) (node (lf 7852597305) (lf 7969885253729721565240) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 11074084997) (lf 3211559) (lf 11074084997) (lf 11074084997)) (node (lf 10551960982613777399822) (lf 5829855753602429288464) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548467) (lf 1008911876090232872) (lf 1548467) (lf 1548467)) (node (lf 761933) (lf 7969732111551181389844) (lf 761933) (lf 761933))) (node (node (lf 42334217805837) (lf 3440993) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154485291) (lf 112159850332176) (lf 3154485291) (lf 3154485291)) (node (lf 1153027620096901296) (lf 112162266251316) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906709733) (lf 129754720993336) (lf 15906709733) (lf 15906709733))) (node (node (lf 114910844559497) (lf 810731499300347928) (lf 114910844559497) (lf 114910844559497)) (node (lf 8781505959783715651750) (lf 7896125281440327368728) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132727140421) (lf 15973179502) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943791) (lf 8560181053094384680996) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782145171) (lf 783720904101576748) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 918821190502776862) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269854691476) (lf 8560117987306438590472) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17248936159) (lf 8560262136579375169606) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 2617434119) (lf 3277107) (lf 2617434119) (lf 2617434119)) (node (lf 1351717) (lf 6715317483540607893520) (lf 1351717) (lf 1351717)) (node (lf 4094074909) (lf 7527082324569524437036) (lf 4094074909) (lf 4094074909)) (node (lf 1827031) (lf 792723704437309462) (lf 1827031) (lf 1827031))) (node (node (lf 112711552835717) (lf 3252619) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532865973856059428) (lf 6346391613663047041048) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13758931077) (lf 117660629778496) (lf 13758931077) (lf 13758931077)) (node (lf 7449927719) (lf 17181491270) (lf 7449927719) (lf 7449927719))) (node (node (lf 15944596496389) (lf 1008895936929988632) (lf 15944596496389) (lf 15944596496389)) (node (lf 3691421747) (lf 783712100156768284) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 972878684984377400) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662547) (lf 7969822193439333613606) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945346057) (lf 819750800632234030) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505322663) (lf 7895990176750040891422) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 91268860657676) (lf 119311441649815) (lf 119311441649815)) (lf 3293443))) (node (node (node (lf 22541666230281) (lf 3506497) (lf 22541666230281) (lf 22541666230281)) (node (lf 1026919682161262724) (lf 810727101253877776) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4228309039) (lf 123156845821996) (lf 4228309039) (lf 4228309039)) (node (lf 141302345441489) (lf 127554355527716) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9961448974183116652550) (lf 3539325) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130304812884133) (lf 963853888912687128) (lf 130304812884133) (lf 130304812884133)) (node (lf 13356277897) (lf 1044920334828765192) (lf 13356277897) (lf 13356277897)) (node (lf 860261) (lf 17181769832) (lf 860261) (lf 860261))) (node (node (lf 10268876933) (lf 878296495940796446) (lf 10268876933) (lf 10268876933)) (node (lf 64324987297813) (lf 6641611578635998052380) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395921) (lf 11812274184) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 140750777352262) (lf 2023543) (lf 2023543))) (node (node (lf 101715094446217) (lf 864791194952532022) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772715033) (lf 112160789856286) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272279) (lf 1044931879969292300) (lf 15101272279) (lf 15101272279)) (lf 3244303))))))
set_option maxRecDepth 524288 in
private def p39032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x238c3f288f50f5e1ec431d845b16da1f3c5b250f387de17cc3d4860b0c021f445b584190f062d8a878c7e511ea1eba877c4c109ad43b6477888ea1d739cc75482a91d15439e31386330ae143962b687c106061b1c39790e721c943a6127826ca1cf1b1c17f84510ec20e343be50e5860a11ac871c60b0fa143865208415150515b63df83030d8e1cb439782fd0aba15b4697859f8b3e18d286fca511492067c51f50dd88c21ec286ac60d083e1f42181c6c70e5a1cbc3df87b90f820c0c31386330d0615c43e882fd21ba43543be50dd888612d4318862721b30e6c2de50d58d361c0c3afcd451a721e5c69d43038f821efc363872f0e5a435417e855d0ada0bc418186830c6a11443e8875f096a0e243be50d58f821efc363872d0e5e435434d87610c96436286dc4c10d5e135a86cc7c10f7e1a0c3e8846b21af1d0c1638450a1ab1b1c3be864b08de1a0c2b887d10c5e16f41cd838f096a0bac22845a38ab2159c3df85a30c69434e16380a7021d43460d98661049903b633184970f9503a6074800901d9433e2bf8126a00f123c80350cda17e19b2865c64b09b615c2864c65f0f1a1f22863c2150902063c11e50c588f64012861c4650e4e1ed2860c66f217f128485dc8c3118a21fa124c2190491185e32d90ba8aa70b1c1a483428a9b153430b8552a17b18fc3908ff2a1771f3c857c48b0f951f662ec88ad105912fe12b803f0d9e0e6413f44bd897e10f425e47d7800a1f643eb4e938e1e14e227bc07509ed3a3e1a4905a9037239c40d44f78996179437a84f69c8f12543e6411780a6015402b8051009e045c7098e4f1d463a3c1958259216e3b5c72386f71dba1e6475b83d10535391e85b8ed704b242e41518eb707c21e6476e4e178d6209b208bc11b00a60154028804f0996385c6908e091c8e392419586f9022e13dc8438661091e092270bc12300aa01440278e171d4a3854748832b0df242dc84390b91dc60f8475c87991dd5385e08d805500a2013c8578e930df2140485c90bd217642dc70b8e18a17b1be485c8501065642f470bce170f46384285cc259217142be2658e8b0df242ba85ec32b0a06386285dd0870df2132c08b81c509ed42e61e882a08b67168c2d98634a16f0964376829ea16b029c19a810e9f8f1b043814fc386da11427e0c64b0ae93eae1b283e49f473f047d18fa50f2e3eaa7e0cfc31f821e6c7e34fc38f461e647e150b385aa0d5a858c14f039d3a4e2808e93009e140c74a84cb216613dc37a90b0a167140c74a85e521631e5c74d50af8a0613dc75485010bca3a9c3cb8eb08abf157c2c750ad8b2618d2406c8f11019222e45c888aa15723c441a50a98eba1e3a41dc15108a11f8e3f1883a815b087405650a786520c8c22848af91a622ba84bc6f10df20cfa3f6c8310cde1fb44634829a12e20a2852c2a30de61bdc3e650a38dee0a82850c2590545427e0a981c8a13b053c0e4509b8b0e1a0a7eec6491fb942662398230a12f240445d5095830a05cc011509382de05fc01150918d421df2118c64d0461423e32585bca11b132c27b508ba0f619ba844c4cb0df213da83cc21720f1421e12c86f90545421623684baa107164c2e147fb91be1fea83bc21720ed20464698810a10323c4443507f8df20a82454c901115141f641088bc90a323dc428507b9fde22f2456c7e7115941e6327907788da08ca83ac88b117220e2839c46b20a13f7e3278fdea0e3086410e8110a0df1dd423087b2a0db1c24397506b90c6239c47c5069858e0cfa833d0670f3a1e7c75d50679d7a1e8477750659d863bd43d18efaa0c710341308e74a0c3209447e505f815e1c5c82848db80fe35fa3f4c7e911b540962319024a0bb3fbc821505b88d612d2821c45f2085416620f8fe2a0af112c1a3505581ba08ca829c25b04ba1142828c2c70615413e29a8634a09b1c043a9504b8f261e44777504980da0442823c479203d41162048459094621e43f288f52087190c3ba87b2a08311e4806503f8c8640a2425c879104323dc4104807a02e12723f5c7eb100d1f563ea884b058940f63bf87390f9940ee086824aa0730554124486191ee218281bc4cd099e18d281ac38520393fc67f88754a0671c8c75f50318f6605643b585bea05f116c23e8723203140b60c384a4a0571c8c1715029893e409e80b87b4a04b190c39187b4a0470d9480e502188fa1dd480fc49f202e1eca80ec2c708de114280dc2130c86089280cc4090eea12743d890179fde21e280ac47102f21292809c46f20230d64185500f850a3a2a806c35f0781402e32187b2a01306041085007843206c4124500588b61282801c833107b23bc41e500186b2383a7ffc45b1fd53ff607b8e0e822b0454008811691031fb444048c98faa2324346485d91ba21727fdc31f11aa216648088589ff3053c0114ff78432092a7fac5930b7d3fce3a887b51fe3235c7f7c8f711e93fb603281109fd7085423e84a1047e3fa643b8fe7920220a27f2c0af06153f8e23484b49fc311bc1834fdf842e03847eec47304653f6e22c8213094202dc43f8227104b1fac4124fd9842602dc1138fd7824e208447b88008463085c0bd82309fab1a8434c8219049206cc0d8878e894b085c11844a3894a10b42514fd3842618f422c82248ce7085432a847d047919c633986130ce13f461fd84790945) (ReplayFast.packedGroup 6 0x1bc8de50c989224322843c077210d489e011869d053d48962c985e6a44706a4011522182720262187c10100450c261848441061d487e0998098a43b01ac846521b806e136290cd18109dd485e1ac901d06b5408e2469022a42b01a48d2484390ea210a909c4b30855470615691c0a4230f1c228520f8132002408950a384b20f84851520d8fae2242905c25907a61bdc14e42a184b20a8414f83c7214d469612c91a489b3130435784d8a413212c24d51ff898647fa8a5c077211116d62da914aa40f130426c429184a20a428e0c2510db647028d9c70d236548161e88428a407047404142a380e609641f082a2a0ff096483f52018052079404251ff8b9e13c283fc3d120fd47f60528634a3f701c484651a58dee46928fcc70b0c6947de384872ca3eb221c04241a5829a076c0d251f38b4218d28f8c64b0b7d47be11b81ca8ffb23bc3fe51bf83fa46fa8f6c019023147ae32d868690df2404437843aa3d3460c0a151e788de0eaa8f2c251075e0f3c20c829306220d428f1c4b306b146a637491a8a3c347348ee51df8e861a843c740898d7e02228eec6dd09dd476e3508742834f03dc0d351d98766464a8ebc25920fd171601e80988b83170431185c4a3ab11ac18251d38d82135a8e8c317239f13bc8e6c0ff0ffe224a8e5c64d045d472638191c78d221d0a8d4d1a90f1d47161888354a3871ba47e34813806e053426c81a5110a23bc40951c187660a428dfc5e107aa07321e7c3cb079e460a8dec32b216d46ee34e869f004546e61e48450a36f0c44089517f89860eec8ba91930ad345fc44b455b8ad2156c31a51b58cbe1f2a8d9c32505d6029c16951b18372083a8d7c05723150f7e1ec83df08a1232e47888cb0d1946b64438080a35702840978112a3531a4c38151a78d7e1c0a044c7090e61021e24a84508003021c0008088a34b0f4c15051a3898200b426c51a18e121d0a858c1f52161467e3748702a33b1afc8ca519b904220aa472c2cf08a1221e4728886a33300b42f751978d8246563768702a32709443728290a3231bb485c518f84b20a828c6c4970cc61f228c5c4c30dc217342785189865a42da8c3c497230b198c124518385f20ba42285181a10222428bfc8b9108145f6315856e8ad70bf42b580e6a2f70be411491488bdf130435c84d88bdb17b431485eea2f3180c8bbc5930bd51b363ae86cd0d55068e26184f103460eb444a51758dc2174c27847f3810a0fae45c87f287d30fa422283eaa2e700ec0969130a2e3122c82c47ff91be1ffa8b7c00b000e07228b6c0070395205612882ab051e3e1c04243ad91a620521d4c3ad087e0ea28b5c64522d31964341507f80ee41fa8b3c1b30cc217aa8b2c17b0c9a16fa8b1c5870e6d458624887c89c6b00ec04c801101cd07460e88e3103ca3aea0e8c1e303d238d20e6c1d1002607328afc40522ad45768ae915f1cfe0ac475e515f856a0adc73a515d9b1236041598d7aa2b7095c0228278a2b311f432a90cca2af105c2098b22a2ab053c0c547378c8a182c34147338e6e1a4439951538d0a146c34351518c7e02ec861872705c6453e47d885391ba214a42bc8ff2056220c42b514d8da20a028a5c5a50c69452605080e2a28f1d743be51458eba1b343be424b888610f432e824aa287191489f5141879e0f2c228513f8cb61a0a89ec48d07c544ee0a781ca9f531b242b587369f4b3e947d487451f4d44e62c1858119cd09b6127803105b609b289bc187074d44d60508112a267028408751318142039a897d05308a21d941b750d5887643544795039843240e431a512d82e64492151c6f7054544ae3e786888aa7121c2a9512982260b24050830ca24f11ac345c48b09751a2634586210d1121a64738868a24b19342525123860e0c3c16480e48467085c11951218cba1a0a88fc0a101c944762ca8768a237028408847638ec63e0288cc3870315445e12d82c90045235e02b88d6a22b121c25a5113802a1aaa888c6e509dd443e379874289df130c277510d8986018c278510b86ca1142882c3ab0855439612c86f30d553e1e41e87ee91eb01948694835906a239647887f091b31efc31a48a7a1da229a46bc4c309de020c447c88f11de1fba3f3c013003204423f2c2c706791e962c18a868ec73e1c3c88f888b471aac3b186348adb19943e843038d8e1cb418187b90b4615b437d85ad0ebd15b63638d3b09af1b9c38143038d8e1cb43978fdf0ed61c5c39c83030f8215b487384d705f60bac22887610efa0d9487187cf0c1e18042f987e50f4a1c048728b688f4b1d3c46c87e711ca1eb43d2840308021e0c57f47e598661c043a788d70fca23d488290f5174143ce3808ebca1cb2bf4201910aa1ab240443744d78d8e1cb42b690e706061cbc7ef82d50a761dac38b873921ca110422582c705de1d0c34d86e70efa16c41b883a321e643547178ea11ce63aa40af84c10d5e135c127907504e1442e2f98643220a23d43f288bd11c61ea43d68701221630dc3c186011895442e2f9866d0ca6180462350d5a1aa0fbc2f98afd0e021eb447187e511ea4412884c8f50fca441e45e866ca20b190c3d7510388f6127a87dc459093d43ce87d90f2a2031e0c87fc8f90f5243f63f388e4a1f70fbc2f987010f5a23943f388d90e9d43e647a87e511c643de38087aca1eb18ec3d750f3a1e6)) (q (ReplayFast.packedGroup 6 0x52c09c8e771bba00cc82a414b829639ec07e91111122420400185170a16147c29e81a703f639dc722917f034638b429f8e870dd239ec38186ad0d7e134c2a08e808a7f1e4c7428e890736484a0d1c6e50986016c128814d03b6068a0fdce7b0a7a145c37d807b03f639da0d3d1111132210c44a83ad0dca016c73a8e4522fe069a29ec06724a623448a8414b8006147c73e809703aa03f488888910dca130c02d82510006145c285851f0df601ec0a581f903fe39dc0fd8e2d1c8a45fc0a681a3806e1f5c07881a283f70fbc92e8e7b0b0a2a1c29f853d0576211456185cf0b96172469188708297000c73a87a10f363a148e18e8681fb000c2858e788007497c00180fd029639c473e8e7f0a2a39ec888889910862244372805d098607ec08d811f1cee39143ff91c11be639d20fdc5151cf6444444890811cee41940fd81391bb907ee73d91111122420402e88991086145473b90650dca130c0fd8e75112637ce2d88d291bba3a143c88e871d1212cc8f248939cf61ffe84091d91c5a00dc86d853b0a82496a268c54121b507ee1569067080629020a5ce7100ba444444c88431cfa08149268e7e81fb03f42848e7881fb497c73e4003a4be39ec03381fb11a245446fb805d1bea000c78d92191be5000e268805d1cf6130c03388d122a2094437291111122224c44c90810ffe210c6fd814b0d5e03f400192069beb37d478c85151e2937d602e84eb0986019c46882510dca4444448889311321ffc4218dfb1bf214546fa814b24c537e69238e3f22f537de6fb8f170a123c626fbcf3703f6019c128805b1bf2142479f91ef1bed37e602d82511e8247bc6fc4f379e72142479b4f399e7a13fc79c41fb83f607e47a08f431e61498e04e80fca4c31c0457e525f9cf639fc3cb8e839d0e3a243dc87491d0549762fa8ac2914f39fc3d18e748b0b44444538584a4b73a0417e8e34a3cb10a48f2842a9c7b12442284dd9a04610a20a5d08100b6094411b81cb039a44ec0a583af052603e43eb8e3d1bea00dc6ec4e3da0ca00bc71e4e4189660d6a71fc06703f223446fc809d01fa08dc0e5913b0296496c71f4dfb80ce23446fd809d01fa08dc0e5913b0296390492dc02f0fc149664108fd294a3110411941a783c20ecc52881a70525495e1e481cea4ab0e6c2dd51ef89820274832803323de2212929c0990016072c0e7848f1fee2b0c527865d0bee2b12928c871103d493e378908ca3df1ff43e980fd029647ba926ce7523823912925c6450b793cde28a8f36a493125c7a3c6631fed3d16323856e9e871e647a28f470f721d247a152479e7a3c646fc805b013a047c888906711260ebc3ff81cd046e03f2922c3af039d490e0ba8156a0cb00cc8325241887a0fb2919d23301fd48fe1b283a4a47b11b4252523b8912091291cc36702ad48de55684091575385e70b8f20a46b193c11752338ffe1f6a918c64b245f16f4916c62f0ae148ae3318246a43300cc83286d9243148860348900a43f1974123517fa2fe39e28ecc05b04a238b46ee8e45029a00bc04e87d6a2ff39f42e78e44a2f73cc47a082ad1e3145d629a80aca2bf150c87751519c16047c6ee511990ee127a852c6d909dd419e88885698ad24532832c54321b50e7e1cf85baa0ab150c26a50418186008a81dcfef204940ae32e8ff69fb319241174e179e520ab47884901865a23de379829e91e32044002481383b6204a0d1c0610345205602a881491df118c7ec48e788ca4542181c7090605237e12c90a491bb119481548d3a0ce4192468c03b2441233e032921e919b04bc8bd46cd89921b32462c06322fd230e26191749173018c8ec48b78932457a45ac151223122ce1278e16844b084c1124239842a08e211fc215047d22c6327905484e3093c138426f849e09ba113c213044d088610982208447084c11144d38982134a26ac4c109a9228e1f89040847b085411e423b842a08ea149c25105250a2e128828a89e3130c278428f84a20a3a146c2510519220e249903a89db130c276486d910621b2418c8831061209e44188269013220c404485f918a217a450c8c5118521d646288a2903b231440e47e190ea1f823fac8750fe91f7e45c87de912f22e444b489f91ba2282424c8dd1091201646e880490c7239c431484791ce211a427c8f7109d213647b884c913723dc44f470792021c1a438c90110e12196480886486c7234c1b1453191be14c23eec8df0fb91fe647887f88fa723bc3e9470791a21c1a346c8cf0d1921ce466868c8c3f22dc30f48719162187a42fc8b50c3d213e459861e8a63226c298443b90e610ea426c87108750d8e42f8362858b213c16247dd909a0b12002c7dd00091f6e3ed80048fa71f4c00247df8fbe00123f0c7e1000948a6350872ea397085c8e551dd80ba47728c9c649224145ae2ff916aa29b018c8c946b784ae4532136c6b704d944460319110a1a308648684e93899a3a4a747c4871d1d42e603990b8a16b01bc85a4fdd842e3f720abc21b02ad0b4e12d82d2853f096414f429d84b20a7229cc4cd0a7108b610b822c845f085c1174235842e08d2140c257050109fe12b827e84f7095c13d427d84ae09f214dc25905350dbe12e836e84f3095c13c42478432091a126c2190499091610c8244a017119c80550a380e6428a8c8c073232146ce12d91b2a37b) (q (ReplayFast.packedGroup 6 0x197c3e44341868a111c1a0538782f6472a9afc47126bd430e31c92db21854d9e3c69366a70b05ec2de5383836e083a9c0c4950f954dfe22b849ca6fb192480a53498eea119439187b111f223ec431885326914dee05781591fb14de606b822ea6ef19643038682a6eb3ddc9588f20a6d7122c3e7936aa6e71bdc14e5371815e08b29b7c63b20dd4db615f88e6a62b192423684a509161f3c32d931509714dae234841f09714da6037829aa6cf06e41f352b78c1a4ada9b2c65b0d094d8e3808f92a6c31fa43aa535f82f208b29aec6cb04f94bb60ac92eca683121c9a0535b8c7e1ed29acc295084d4d5e3b2843aa6ab11a425c5353a1fe402a8f5c7cf23d54d46039829aa69f1b2c13d534d850a0c62835d06b070144962369124a697153c30e8668a693098416f934788720e029a2c35f07ee0e029a1c0d720f14d061a69058a67f0afc171533d8c7e430a99dc45711ba10d480c5339893a10cc1c153378cb61f3299ac29522794cce39087b485e3121417852af8b164aba998c8a111d54cbe23980d5045a05ac0bb92ab0c4a022c011911725fe04cc056532d91fa2284995c57d0cd14ca62c586470d054c8e0689322a64f0b1c1a5849506854c96202849ca6470314011532186ca0e9a451c78311454c7e3da931da566152298dc7010f554c663908548a62f0634104531584061a1297cc46125f14c4e434882ca6231bcc14e52b78cb64ada987c64909494c062399300a61b116c3909018a617165c0ab5309854e3d5a983c295020e0cf2982c88111d94c0e7f787b2a603192495552ff81aa08b4185830502ee4bea97ec30525f71b2c13f52f98706218c47c87b2a5ef1c043aa52f59fe21eba979c4670c861c5c3da52f18fd21d4a960c46b06924b02977c5930bd14bb63b583a6a5d70a141df52e981aa08b2973c6590c0e1a12972c181074d4b8e0378022a5c31c843d752a388a20dbc34992a2a5bf160485e52dd88d64b1a713c1151c4d4b6e47e92d9914219a296bc65d200d4b568a782dea577124c95d52d38bea19c2968c46b069e4b1a967c16104494b368358382a5973fbc83752c98756112c18352c789161f3c25d52c5891612e2961c34d2583121c25d52bf83260f0295ec35f10dd4aee084902aa573183495bc6450d094ad6376829ca56721d447e52b18d9e09ea957c5390c694ab647d889f0a9d4aae06a8232a5530c14953c2cb0e594a96363877d25471a843964fe3890a10647f152a1809209e294fc6c504f54a763249076a537192411950cf817603dc11f90cf25332014417529780aa1b94042888f09e14a560f9913aa5271b148f6c03f04f93fe60368ff890bb1b94147443b82a20dba18fc06d23da074a08bc6b100561fc43f790ab107a22cc1378d2308ba0afc18f4001810a045c000431f8db60154691829106be11fc18f885d08754a1e2c09286a523196c3e4528f805a07a48fad1f50bdd13660149201110e13623ffc06f0ffd476e34d91daa51b00a4903528b808a09f2944c6d1009609f2943d0ef23024442942c83504dd499e0249266a5071af46f952818cc23fda93fc00704fd49f63b0836ea4f71b1426b52798da2012c7415277853e408c8c75275814a3a4a939c71105a549c60168084a49b0cac9265203804e0144901526f80920e848bd526d873209fa41bc83704dd49ae19591aaa4d3012c74252678d8a49961cb827ea4bf0dec92f52638d7a43ba7c3c6df004e04747c3525f8d7609ba8afc6bd22bd49763628702a4b714cc38a525386ca0f9a926c13706a920de41b8168a48f1b7c14752458dbe01540908f87862e020c7c3828ea43304f41ad42a1a4260a84347827f04fa0e1417390a708a20f3414d521385e60e4413c520d8df20a7a8ffc2e708a147ce17982e7070a114419784a706b147be36e8057004e048c8e084eea3b301448ec51e58d8a46528ecd1dd2383223c04051b78fa61fdc06043b387662bda8bfc03706f209ba8bdc6cf04fd415631085ea9e8706b40ab4f418356445a79fc03f00d23a1279ec6c504f93ce631486829e6f22343f1826e9e2f019c04c4f158d7a43a483a92069d0b1bb43628e83a31e0a7c13f902304f939e6368827e9cef0bd413e4e4580ce07e404c4e3f898648342e44e2d807e09e2705c069013120de40888369bf7019404c4df982f211c46fbc64f094937d619991aa9be700e49034d238db60abc14748f78fe21fbc855883d04de43a4147829108ba0dcc15f847f109a219c1e048a780aa0abc90045798fa212a43e645738ae618942bc4845907a21148a680192489224e01b84d4908b1b94031883d236e0a3a187c14f061e44ea3ffc33b11ed172e2d591f28b9301848ff40038006382a178c41d0969028e178870d0145161624284b68a7f19b442788bc8a7b0d941d142cf8dee0a7a0d3c5b90749068e16786aa8007000c73d81a70a7a485474381a30a3e1bb473e87930a7d068e02e92151d0e1b842778891210201a473f81a31cfa14541028e7720ca37744688e728a7b39ec0018e750a7a147c3768e7d0f4214fe7e38e848a7b39d473f87991d0507ee34c872c8147028c16941a7834e39e20d1c1a31cfd069e00180692111068e4538797242a3a1a0a5c6e72341000e0018e7281fb1afc26b40038006382a019c64f2479000e73880030a3e39f473d80fd2222224484080030a2e) (ReplayFast.packedGroup 6 0x34f469a88cf19da33bc36582f7278233ec6828cff19fa1e746814d059a760abc6954cfb9a7a33bc6769407000e4f82677c8cf19de33c267cc06f278933be4678d5319de33ec003806f1a2233e408d811d21ce343267ccd3519da233c6a98cf91a4a33bc6b48cfb00ee35940378d111a9a00ac0ef91d91a4e341267dcd3519da233c6a98cf91a4a33bc6a6802b1ad2077c029862d0c6246946b685eb19f634243f780809a1343b48d790891ac933ee4678d5319de085c08d93c51a2204740908d0d1ace0bf42b280e899f3086c3168631043201cc85183d120fe179c0e94cef856a34a2676c8cf19da33bc9f4941099df33e49f68cfe99db233c67a8d35280e0bdc0248045004a012c676924d19e233bc0288cfb1ad235846868d631a3e07a408e80810fea2234449853b0e6533ee02882b71a3a34246ad8d5f03ca486c08e91ac99db33d40038901004a4fd46764cf59aa233fc67a82ad19f133b667d8ced1aba0adc6b34ced99da33be68b82b71a2533b6676805119de35846868d631a3e150c0f193e499df33b431986270ae2085c15b8d09028633ba679cd4919e633d41528cf89a6b3504467862d089234d4a0a8d4aa82f03f43e64d358c66189ca0382f7008a012c69a50e7842e087487354158d7e03f4680d19f0f9933ee67d8cff0e923402a06c11902854f8648093e09aa7354ca068cfea81f010c0a14d4ba82a33c26a0d417281e352c36582f70a3234ec15782b71a5634c48d293c11a8a1e446a04d4b9a96503aa0bd40f000e501c6a54d119a2e0ad46884d278de60cb48d04d259a4e0ad4692540f919e33c2a05cd31056e34ea6a8d40b281d352e28c94149a93352c15882ab1a91352e6a882a71a95505669482b51a7550466b082b51a954fa615b93e89aa750446a982a71a99504615782b51a91503e6b082af1aa1503667a82a919e5502e15b82ab1aa54fb615982b719e54fa667f82b11a994f4e0dc820aa78b087410c832b021d473e0f98098a1cf0bf40714d6b8d960c0413e48cfa1ce233c8ce8d2a919f233c69882a51ad5441688282b3055a3522882cd4b05523542873c8cf1a6234ec1598d6b9a52346c69748cf919e08148738d6b234a46743af4d6ba1ce233c6b580952376469a873c08f119d35ae697940d1a3634a2468c62d0f99233e6978d1b119e086c10c8d2100ce072c0e483d507a234a4468940c9a3700fca0348d18c5a18c4285851f0bcd233e4678025008200fc01d803d11a2439c16a87291a0e34a469986bd1ad634dc2a18d1b111709c441c888b24c5346e68d837106fe4a946a050e7a1ce233a468c8cf11a2439e31980410c4e00ec01e8d6b1a6b15c439948d1919e001c697803d007e010446890e71a6a12cc960829f1a524f1428f940c9a6b001c01d8d2f007a01041ac83111a0e4f14284851f0a3634d469d90711a6e018436c8d0f023e473a873c68f119e00ec01e80410e5a439c6b5c51b27892346467803b1a5e01043198627027e0d3c2b888cf007a00fc221844d0e5a1b1c88248cf831a18cc31393d3281634bc4678d6b11a202648dd941327d215c49f6873106961c0c8dd829f28214fb610d821d27d94fa631686310a2e14549f484ff0bd20964a0754138436087435186a5004535ae0468d2f119e4f4c034940b089e1124a0880fd068e0d5417e8d3700d601a46b58d07023e343aa08d40d1a51503e001940d9a560aa469d540ba80e34baa04c6ef0e854f4e28886270c62146c9e9540785ee4d72a02c887240149b6367926ca80322141889400a8071fc48409206906f1aec1bf8836a80320f41475003a00643a29ffc33302294ff631982170c4e087407480e3008e15ba9fac32b27e94fee1538082a7cf086c10e93e6a7f301cc1e8829aa7ef001c08c53f5843a08649f9c06f0231483632184670f6947467f4849e9ad7343c6838d351a7e34ac04e86dd00ba47426a7c0772419342e68582de9a2b190c3da4d0b90a621f2682cd4f056a35aa677ca65152a02fc55f4ced99de33b408e811f19f533b667681211a1533be6778d05024634529f8c4490c5a1f2a478c8f102d14fbe0ef85cf252d4fb634a869700454fae36c805d239d4fa610d821d0992010401153e784ae00fc01153e3a7c6020a9f2c08127c7221c26a53e18c5a11248d287cca7bf1ba43e65091a1221cba81dd03b11794f7638493db8d961cba9ecc00f0d55473e04e91cea7af015c27850e58e1243929eac4c90996149a9e9c5bd0436085c313863124aa062a9e8d1c111854f3e1398304a797015c15893caa79b0aac9e5c1e9010946ee10d821d23754f2636793c0a78f010401e85bca78b189c31885bca72319549c8522784b2489a9e1c47d093d08ee0c8823aa4f31be403b9278a7830e6413d53bf817e089a9dec6c90d8e16ea9ddc63b20514ee6434887aa76f1c3c31a53b584b6096419e53b38c9a02a431a53b18c7a4b3a9d7c1bd0386008a9d6c5930be14eae2c986010b794ea61668342a74f1324266856ea74b123c33081c504914e8e31e938ca743123c0d88244a73f19840d98246a73b19840d98248a737123c0e08244a73318f49c6907d0cd94e5e31e938d20fa19ba9cac671024e202640488c6a72718bc31585eaa72308fc172c8290cd90b86172843105c14e3e3019384a71b118c05b8226a717366c7a482af1e394e2603885f0868b)))) (q (q (ReplayFast.packedGroup 6 0x418480554df90a6208aa6ec11528c63842a6dd4d126bd53663b5948ea9af0b9c1d254d5a266001c89854d389b64eaaa68cff701425172a67c073053d53363319006a9973fdc053945ca8bf11bca2f8450a99305c40c18022a98f10541fe8b32a98b104c1fe8c36a987212c25054c19fd21282a5fc47d082a47446a654bd87524a242e0513788e244daa5dcfe9047d52e6209841516010e1e1c3941aa96f11ec23e8be0a96b1c24183541b8fa2506aa59c53528b952c6037922aa95f237c0378f46a38f1a3c8e354ad832607b2a55c0af1a4d52a622882cb0e85529e1fe8bf4a94b112c220844f0345528e5a3819f15dd52862258441074952760858022a89b05b40115039849240e40e75417966633640c88bf4870f331c1c394170fa25132a4cc3a5074e012413e481d903a21faa1ec72318f5505ea4c943d0fa20b1c24a845b270203b43e3862d0ca2408c51d9485282e1ca439594970dee0d1c25080ef10ee3f9c11f8c06a82f4e0451d84950c5a1f1c1639417293a525c3748f051e121d1477f549f8c7e190c5d6549d8d1e1a4c24a93810f8e18b432f90230f1d526e1b38022a9331f44a1e82c708de0b54a4c872b04ea0c1c19684dd0a763b1c74e8e891da20a9468154998e7e1d0424a8d472046525c5049499137550f63e8943ca9330fe4763549788de407482983690d550e1e1c38cc6a7c3192c26d93e10b750ee618c83b9047152562328643278241843da54938c9e08d2a48c76b0755523e0c09440a8571e2ca1547eb8fd621faa46c33f28fe0d0aa45c5330a6a0b4aa44c2cd068d4ff6313863327fa15d20d1d05303461142a43c35d08960efc1418346a90b11f423c8bf4a907011479e5481808a4522a39c47b28e551fe037918ea8fb08cc2528043226151ee9e094799096128aa3bce0f187e327c6679369201d51d66f08ea5023e383aa39c479192d51c60918de0a8df11441c28304a8db0da4228546b8d261a3c3c75469822a518c70f546788a2414c16586aaa87311bca1c5463a8c632a2a32cc450ace2db2a31c0f7180d51861648112a8bf0b24a2ec2491fee01b4089545b813214928ffc46f070a47faa2cc019039d515ea04918ca8ab163c776545380ca48aa1c3c38719c151463908f04a89f35fc6ac8e8aa43b14ac90e85209ab301a414d43879ab21f44a26871708b60fbc251887910fa3fbc3f487b10f6a1dac31f8d470e2e506c24a9023203a10a41c39441188a44e497b5035858e11bc697903506090c6e21c831a9ab31f446ac944d86b63acaa25c0a705a535666ac941aa8934634a0480eca88f3b446818e88a88b1804977544384e60c226accd471bb212541638d59287a351c90b8389070e510626d943f8c1e1702a1ec58f287744e47764d5988de3564a1cc307286f0e1422854358cc6125c3e654338e463aaaa18c187046950be3a086aaa85b0e14186542b8f0e1aaa6b3c64d1acd50a62098c2ca4b70b2c92d54279102127aa12c15928471dac2e053858c1e4e12a10c657047d507e7f3847d047d507623980e10615506e1ac8eb2a833063c11c54178e7e496a473c45b267a239c47f843511021282a08c48f08a1500e0c6820a9cef011473b502d88e240b29fac19f27d3195c11e53e58e4216047f8935aa7c318bc2b753cd88de061c0708234a6b71c849ad53c58e023bfa9e0c64327191b4e26e86d2a77f4094321906127194eee20884a2a7671c8c782538f87160c329b3c309061a0b1c1ac534986ba0e9a9a3c4710949433e24190cea65f357c997533b8e464cea691c0351a454bb610b93b2a5c7116c9dd52cf80aa4f328f0c05d23c13e1e02d8f86a55712246a54d138d76344a94ac49126cd49f62c9938e8477195c11d526b881a4d228afc45f259d00060138000806300c48af4f1580723c52931c037240d495e0a992568ad7011c2b5436384aa0d8a162c25305891f5612987d48fbb094c3ee4531898a14c2926c46320e9349e2338d26a43701bc93551af826e4ffa8d6c03924c52176031885ca34b019c94a517f88e64aaa816c64d2059233602188cc918701844615161891240aa80cc45b2031201e40390dc9163085c45848838432220a889c46d04610c06365830082a30e3c0a846b780961ada873c4892739422631c857d0cdd0b769a382dca0eb19049df4d6d8cba35ae30686849ad3190424f884b277d359e2528233014242526b2c1850469358e233864310423fbc11292ed2015358632d91608acf19042b34d5f81aa4d7a6aec6550bea067c2ec86730c2a0b926adc0d7270d355e3e880ec9aab194c31e866c9aa7105425147d98fb208f26a8c471046123c604e802f11e1353632b81910479352e1a784ba9a9306c424783e29a830cfc1a180a125c5349e32182269a4b193c11945678172089a180c04506020a022acc5590ace18d21e2d40301090f0e1e284330785348e1bf816882a3054493e4d1f80aa348a68ed0812505345e033814f03e6073a689c37f04dd344603681189a071af468145ef8d7a00e42f74d0d831e3482681c0391a0517be2f7837f1e6d342601c86bd21d1341600b91129a0743bc83a90e88fe7340c0f187f31071340e35e917e99ff001c8384cfda1161ed2224c4491a5d33ee6ab82b71aa9233e0228d6a889334f422488ce99df0124a034ced80ea179a224c6bf233e18b42249416919f) (q (ReplayFast.packedGroup 6 0x2f129f3c11b22de072404c8019021e4f368949101a16a546c70749ef93de198c7a350b5a01e236c5994f47849201b47fb49efa05a27ba7a0c46f0306036c1164a098132382401e822c93df0c64237811b1e8e27bc1228f4128c20c124f7cf471412086418c85b7083227bc237841f07de046c9e6905308a2440400590b4a2030b242379117275e053c1d5876b1d1635fc7178e73054e2c0461b8b6d18960794880900aa79b11bc08d80991c12002c18290b5839e1984a654f479412086418c85b7083227bc2378273072e114488b8f4702ae18a41244f47a16a3d1a89ace8b1c1e0c5c75651299842236c58f50b58486046c504821928bd282618c85b7083211bc20f811b08960d9c1c2830514123d0689a82449413046c0e7866129a127be4f78a09201e26ea704c03b013136a63c787bb2889367603381c89a03135c6804d3f850a10047a84a1b88960c122dbc387063216dc23784b5193e286c08d8c3f1d3e34bc69f836508a236741f386f7053e01bc9cd8e0f01ee2ff26cece9f1a7e0d94039829f0dda3aa415982b71ce635fc1398f412a9934fe141829d289e1bb415b8ea88b6f11bc25a8c9f08de12d450d811b187e403c74f8d2f1d16333c155836507c635fc033954d035653e218cc3190b6e55e4905841909664c443e34cf99b3a36a22dbc5b70632046c1ac84b31a8e12cc74e91ff1d120aa41538eff1b1e147428b850b1dda3b44aac8ede90b719349e645b786320e1c237811b187e12cc6a391ff28d20ede7a3918d076e198c0368248876f03b43779128863355e42db83b706320d9412c846f023612e442d83e70dee1ee414f801700d233e41d2919722b933e61b2846f04ea0b9c17b942b2a82114242dc36508de01cc1f090b712020a7c3e6862d08a20b9c42d957322b9216e34e836508de216c8ae827305ce46ec228485b88de07cc1d182e727ce114218cc3650236308469f951b178a120c141846f19f2114415e82eb216a0c6470d885b0e42358c6228fdf16d934fe33182491fee0f843ff9434876f16dc141937326d20a6c0398d3f076e0a743768d5929ba518c6b982b71c310edea8d8c3729ca38241db8e1c9a7f52bc2dbd57908de046ca8495852b1a12e41b283e307ca1eec3dc878b1a7e06d40d585b713da27bca7c8701043a34ec01187030d8253b269fc36507ca1e343c583e32a9a556cab58cf28b6f0d941f1846f036a06ac69f94f908a240dc17394a10b6e0e8a69fc21d1a5634fc08783171a1d5636ac2836507c60634a84846f1842546c5e28483047220ac6b18b6d042e460ca18558780ca561c04c558b8e06135c37487c6ab1305641d1558598925424ac28cd6ab0f0024087558588025372ac1c60304153c5e8b78f16ab03560415882ab1ce156066be82a51af555f6abe82ad05563622abece95056e35f2a84d57902360864a84836507c635240e2954d2ab711bc1b2950307ca12e43c587b920a6114417382eb07460e942d8955b1f8e4572aadcb011376312ca1585f90d823bce7788ef30e8a3bbaa84d5792ab6312466b90e72a1232ac20087010f063b148d48ebcaaf71e7c3a9555b8236556c58f8c21192e01fc1ff957b1b01556eabe8c492a122ccc03f84171b015426142955aa8cb119c10f946520c25422abfc52d0a9d44a68d09128aafb046cabdd57b2a9a019c1b38099039e0024330945caaf70914907c065241d55e608d8358aa9b11bc033954d013155de1598e70aaeb2094693557388de382caa6c2732a9955c6237827303060e8a67cccf91a1d55be03780731c1155b603381cea023119c808556b99ea09d438155699a5e408aab3c073120153e6237845129f205f488b5565a6224dcc3e355638016073aab0c069059d557e1a1833d0de65576034918eaab7100474655598d7a00e4943438789320e1aa9ec4952a79555e237949301c20e5c182555589264072aa9c18f078150c632694309b9f4dcc843829b00e617b26cecd9d0552373aaa8c47907f6127aaa7c18f1c91524680d900b02b2524221cc31908720ef2aa6c03d0745552e3e88eb2aa93112c1d5554788b61ecaaa2c78d0f9951a608d9468aa87114433194caaa8318cc38a53d388364f4aa9fc7411c8d54f63a0873f292d54ee2c08ce8aa731d1c0935537a986159aa9ac7ff245554ce32b8feaaa63124420d94b186ca06c46a483e70dee52c2a97c4950e820cfca96c6f7286954ae08d835aaa53163c89c8eb8aa4f02bc18655258e023aa2a91c497295f198ca57552181ee3faaa6ec11b29b9547e22c8566aa3b0a1415c551b984203dc5e25519892e198ca6d551780ca01b4104551583fa09221c3c11b06e20e1aa89c4f50bd95446311862f0aed543e0c0836729ed543620984a2aa170974a4d5509a6b63112a83d1391d4954163da90611a4d40467f7882108de190c6b18d270f6a112c0579010aa070b2c22843b9842a3f9c42c83b910dd1fae3f58128a44706bc91155018e460afc16f549381c2524a808c717202153fea61901aa9fb21e425054fb892e03bc7a354f988de11441d18273222d53de0d4930aa2cb180c2c99164a9eb120c11f54f39fde1ed2a78c21b06ce4072a77c64308ce5384112549d821a5272a76c27302fa0ea2a75c7d1231953a607b8483284152c66a481b129620a7aa73c86d11fd539670893691d19538e1428e8ca9c3) (ReplayFast.packedGroup 6 0x101ca3c915ea7730d7c23c95a727720efaaf1c45f2c0d406eaf1901aac67102425156318c96136c2bb562f860a1c24365872cac5b3aac75687451d5158ae066830cac53006c00a810eac4f1cf437e8752ac4b00640098112ac4701ec104562187ea0f02b0fc6910ef9587638b8308a57b11fc95e54ad8bf252b2b0dc7610ef945e63c69178abbf119caef56198ece166c1b754dfac32537c65e561988120fdc667561786da0f92b0ac35f0701380e6da8e0302463e2ab09c01901c954de22c9536ac2311849ad55e7880e48248af5427abce509ab07c03b01c958361b583e6abd7190caf5560b9d665516076833324911dde24895448edf1dbc3bb868ca9bf0ff465a5463891e518a83ad33f29be41d219bc44b066d53ce8628feb10f2184ca795609890221947f383bd04720a0c077833cac0f417443c96058812127aaf3c4672bcd580e2cb859506dd49ce19c9272ac033b0c8488ebeabff03b48c695fd9faa5022afdc15d02c61f82afcc7231d563abc848c6c7212157de1639051060e011602295f58d8a09faaf9d5f11ee50c8601f827e863b0c8421a831cabe31b04381869b0ef957be3628308abdb565431790caabd7573482155e9881a105c59555e790423fbc80d837d20155796376947eabc70dfc805505f88ce190c4108fef20bd578601e818aabbf0e1c830935aa7eb12049fa55dd8eea5182aedc68f0ef9417e693905f0f6957669b993110f99575e0d4836ea8bf02dca2f93c09cf3012c73c5313833e195c1e0931304795756360877caba7019408955d1857a21baae7d5cf196a101466755cf87e60fe465e44b7890e0d2425b55cd91fa20948af55cb8016004c04c55c986160c1cae3c04522f5571628285e8a7cf4f9c75e55c3899e13242dd55c1808a010c1d14e2986b63782702c1211afd36ee7028dbb023a38a2adfc6c90a4d50be39f942eaac756dcab180e6ab7b115c17155bb874e01241d255b986860cfc037911aab6f004400380e6ab6b007400780e2ab6713a40c4908eab63192c2bb862f0b8556beac0925d2af956b6a84803f07450a668168299277e2ec2ad5c69b0e0556a63998f04ab4f11e424d55a585ae1ec2ad1d58b2b431b1436083a8ab3f064c0c78c08ab3b056411a5299a53208e2acdc6a10d321e3aaccc81b1059565e30085932b2b136c84748ed8d8e1cba436c86d11d91bde37b878e866f1ee419b559384b6096419f559188ca1c8c46e914f0f61563e32f87cca51711c4a188187251554261d1950904f90cde19b83e4ab1b164c300864b09b616eaac4c6bf0e06561634c872eaaf307040dd8022aaeb556cab9c073067955ae02180450751556e1a1833d0de6463aaacc3572a9536260918eec9afb192c8564d7b9b1235f41548d7aaaaf125ca68554f800e044a939c0a724e55536410938ca57f1e0c95f55418b3618d2a9ac4570941546e416881b03d94a2ea84928b074554261d186cf074d541e3998eaaaa0b123c1f254f988ca0b8c8a787b6a8230d94a0854e58f220f02a4cc3a50d965262a45d48b08a15386a6f82e2a9bb01b40e454c7882e01fc0f84823857e02dc41154b98cc20932a57d0170941525e80b900aa92315048d6547789123fda14cc29918fd519620b81eea8c719840e2824c90474f04411885311b95186a7093c09b4b0acc7ab4d919b4236441598da4a8bf208c42982e09aeb048c6ba5453aafa360474682af1d794f7e3319036a6131b9c9ef51338bc21f323ecc6570fb1447e8998007223d364e6c98f29261236ba6c9cd93055e0ad47885445a98e41c461f53e785523a329e6c25f2b114e062c78ea4a66b06d499a5277a97230fc20b8b3aa25336d47ae82a71e5d364e6c982a91b3d41c62008417166540d607b8cfb850a1004a7249ef850a53921c3c4670acd0a661c38299091633824ddc46720351f763ee87da91eb197c3e8938085330e1c14c8ce086330e5c116429991ea0c6416383490532555c08d85b78b1e541a14cc9bb11ea16dc18c8349023627bc37982990aa6446c81a49ef86320d2408d88f5083216dc163918f291a005c4f78d2f2a7926ee18c85b7069226ea67bccfb19ed26ee10c82c72a5e408c93b947f00e648aa2dbc5b706320d2418c82c7067a41a4237811b0e7e1d044dd8017189241c413a90eb234e0c1a838cd2f292d27be003801108de09d418383050e5603924ddc2c708de0444838911b003a0c1413a953c8b6f23d418c82c706920cf4085810d043241a4237952f29e240748299439070a469c87589bb0b6e3d0401148f59d1e0c6246dc36507c516de163846f13762db4a9e946504ea1cac1834319870e0c642db89ef11ea236c2db89ef241652bc1e89535286923d6141841f0832356414d936900e652bca22944f1c1e546c07b807f15dd236e64f8c3f17fa03dc237811b28ee34bc70783650836114459d88f511b527be18c89ef1d654406033945293df27bc3e850d388ce52422a7c5810a9d42d623386432a09403e057957493df16dc18c89ef21a6106420f910128c242d40328e0f2a3603dc8078bf4a203019c03693cca1a711bc20c841f02364f9c8949101060a0c24869945f28c3325c58f954f17c1517e89a8e0f01fa43aca8d5101823644cc7049101288b308464b8b1f17c201fc0c78d78a253107c20c93e7023609cc04c9129216b42d45808c372a9e))) (q (ReplayFast.packedGroup 6 0x5bae03790b6a4ff0a7414d868f24fd564e13c827b000e1a3c8c753858c9a4e129e5c02b279553de0b794f6a93f18eca4f4d6d8c8a35b2689c0351a254aae23592aaa763117c9d848f7806a23da08bc2af022d211603688449a83564c6a042dd88ba0b7297fc47325fd38fe0308e3e861f01b418748138982204a6aec7831ab933f631d8cfcadbb1164b6e56878bf65a1ab74c5fb15bd5b9e23287b2adcb118c11356e384e6422ab70c1ab02ad5b7e9268c66adbb48241134f4382da3d0ab45c0f72d155b6e830933ca9eb11f46a64fe59ac6349c2258fe48ed30da43bc8768a1f711f487d4aa3954629b26eac0f729e91c566ea866e85a30b4438a56d988b24302b6bc62f0c4a16fab6ac6712da742ec25156d18032002c07356cf8a8e379ab5fc2572d7d5b363078528a22b11a488a56cb814e1142b64c44b06ca5232b63c00b06ce05d4a84543188e250c2921c59724855b166bf8ea9055e3a2a88ec3692239504610c94109ad3118c6b456c39ac622f2b60c459044d5afe12d8306ad7b4e645a94f438b363d0ab5dc1b911b53d5699e8a6a9e4f1b0436283a49b5b3c9c7aa82a71b595ae6238950b074e0e9412b94c8ad6f193c2b756b588b64f0ab59c18d05c95ac605c8b4aab83570407556af979a49345a956ad81a6008ab55c3652d5312441f1524386ce490ab53c6cb23d93d0e1b38f42ad4b17d45ac56a3817e2d22b50c47d09412a8e54d93f5154544763bc911ca7cf4f9c73a5689a51216f41d085ba821f0024003810e8b3f16a42cf546788de519aa26c0432899585e410924ca59311bc964554987de127a5ddd68908260ff45dd543789221e1cb0b508b82fa01327b0c65521153cce7088eb9023e378a6b9cd731e66379c08e8d849e67047c0908d6e9bab20a411e4d739c2a37540918d729c0b383c7028ea485cb1954172823c9e3702ec05b8b5487230e44a1b4f1386ca38f26dfcc6715624e645cc4d9995ee0ff457c4d919b323c4c6df82a9056a3642789cd99056e0ab46c84dbf9b2a0abc7894d999b3236fc15282b11b2136fe7b082a71b7d36667998f1b05563662a38c5e1049136ae75294711afd367e6d58f511eae0adc6cf4dabaa9236bc1568daaaa930abc1558f72a2471b14360912306120c1c0219548ad3f06cc30485e8ad3b0a94739569b87321702b4cc471042e526e829949b08a15a5e80b84a2ad2b1954438569388b652bcaa3569181ae3492b47c66f105208fab46c65521855a2e2419390ad132ef42008beca5d711fc97556878bea2c3ab42c41107f62a02b41c8a10ce15a062fd87aaacff0ff4524431988e20c623f5c7eb094559f632985d4acf7100c558545980225162b3cc6a70d3a1e3ab3bc64d22fd212e926884b2a6941d605f872520e9352e245846b1a9559d6185804925f559ce03985e8ace3107425e566f84c23cbab0ec725017e0b8268ac46710423fbc6938d15015e5872b36c5f90322546c6a655cd8c8657348125669836a0a541f4566588263de2b26d15b254208b2a51c451078e0cf2a0bd4a3282d1a2e236868aabd31afc83655cf8e821e3aae5c77d0d1e42a293ec64d24f91fce01687f2ab5f19341194761ac521d84355559f80da072aaa7cf0d08a14f669ec94dca947567ca5154698c9a16f2a1dc0db02ee08b2786c3db2cc9016e02d8eb28d9f37846bf811d1c1d0f66004954e879f07e412443cb8012001c08843b7ab9655b2149c03f0131016e08d83b707b231241ac829908460ebc24a964d058e0c441f78d4707961f1c78787390e820cb4199873f1d3a387c3718ce100b60a4c251883f10fa42043f483cf1d120bcc17a84511be21b3c08f8f0d0f221d4a1e7c2a70552363c77f87530e9e145ca488ed087970f4c1e583cf1d3a114417d82f31d120a9c1548d8f1dfe145c28e857328750edeb2683b705ce0d2423595af28d2122c14c8d4708a21d941b7800b04fe1a3c348878f281246d2ad7d64d076e0b9c1ec834908d6122c6a38451079651a68c69468a7b30064009810e8b4740dc2d143b7ac9a0edc1a49468876f0d24235848b02360eda1eccc492c9a4f6417982f505ce4b1408d8359092a095c14c8d4708a23b1cae795e906d60f643e487c70c561d0419683332b5e0fa4056803f036a008c34a827e87b31e2c1ec95af1d3a00fc156827f0d8a3bfa9eccc49023659a41ac8ec71d120ac415982a51b1e3bfc74e919d065a14747828f090e8e3bb2682c2a51cf51d86682801d021d1b3e12b876124da1b3c9ec566b86de1142b34d64d2ccf11ac962566582a6598e3b2836ea6271204989564d8532331c63f964d18910c6e142840106364baab30c29b1ab201cc103565f842608545ad56418c9e05dcb20565d8eea596e83c80af2b2159664799024a92711cca495609831e5822accc1eb2b3208e2b2bc70127c9538e2118ec69acb0abc7ae42698c9a11cc06d8d6484cf099c134928687e70fcca7156558cc245dab29d2b1269e456c35b9651a54256c2b27cfe71a99593613082991d124d3c9d9564b84c239cab24cd4906564e82b1cc7232c71591e22a8382ac8b1c8c80c56438db61b7c3a7564181ba08bab1fc2fd06ad58f622d87b4a96718aca59563b857e117442656398eea1ec2aa9c35f07ea554a3dbc4610f6d58de7f7935a86eb1ec4428884d06ea0b7aa1ec721287958d682e8878ac0f) (q (ReplayFast.packedGroup 6 0x179c2f4878d03915efe04b858eaf7b1d0cbddc1092491276622d935a92ff53d47f493c29053272c49c897f13b218ec41457b9ae3a2592b35c2d32cd55ede2c18924af6b18f422c971eaf6718ec22d971e905317dc41494f4a17742ec24f5617ac2e22f2bc1d0072f054f7e10c93deaf6324744b052cba59622f2bd7c63d11dd5eb61538e7aaf57125c331801d28b95ea648e896cacf3197cb3c4829905219aabd3c2170c9e40dabd2c4910cc609248c683d509795e8e20c84b8af4318f431c896eaf3f20a4b7e579d891611424aec5fb0bea2572bcdc6fb0f595e663ba8eaeaf2f035c2b857958c9a40dabc9c0d728615e462c78ee4af1f163c774578d8d2a1a9c816877caf171a54353877ca8d3132426794688b0b10642c257898c9a170abc3c469074d5e163a19434af071a74353878f2f03125c9ce53798c9e4de22a6d35b0e4223ec44f854ca6270d7c1fb8783262558de26584c92c6d407e22d901eaeff025c10856378e06149a7ddd63711790e9e1b28419074d381e4b786a30d2a003c264801d01d61cd44b2933d0e4e23f47dd8e071142150c338577d86ca106424283e2aef741f433857798e025a02bbbcd8f054e3a72bbac5830cdd5dceac0970eaee30634339576f82264922766c2171d9941ce1a49072aedb1f3c9b249cf8e421c8c4e74f8d9c9e394a7becf8d1ef95dae32c85e8aed3197c2f4528189124a02baec41f22291f9624387e4aeb318842525755825a0c22ba9c65f0c69222e01c888aae9b1c8c48647158caa120438a5721ae8e2592b84c34f09695b6e326969f923a25d2a12c5470c96163a98ec4931fed151e48e85470c9225d22a3c91d0a8e5d52830c64701c93b3632497548a8f1a8c34a800f0992007410b8d331d9a16342c380e512de1cb468385471a793b3631687369b0710249e14a2da0c226ea514d6db2499288e129825510992656241972092b3190c98e920c923b2474305970892a30d347f1491d947628b43218951123a288c26488bd10423fbc4dd8d27201648340ac80af0ed65d4248ec91d12b222f44108fef1a4e151c9064959945a190c4a8c6710cde194432a86530996133c4cd8a350bf6254248eca2d09923b245168ecd1476256448e85891452288a4acca2d1d9a28ec32184cb099e349c41088bd0cde194432a8653133628d4b7e8951ad3e256248eca2d1d9a28ec4ca80af12a226d448e8a2988ce190cb96935b0e42187498e49b5899a58c24a8c0b912a1265651686430d461a5438b920d0e5a23f42b188a10cde194432a90370432266a4a8ca2d1d9a28ecba6864b145a3b3451d974d0c42190c2648995117a509428d860f12a226d403f8d82932b132c26786710cde4b4c2fd865514522544b4f8994ae9b5d340ac89bb1042209c45e88ff0ce2402c2f9876b2b855d3626484cf2e9a23f445086710be616f2ba6c4c9099e5d4c8054ecd9d9a5d3426486770cfa34cc81b53a782b226ea766c4c91d9128b6bac93a72eba3b342bd8a2c9d9b14ecbb388fd104a349c2a286a30d2a13243968eccaecf119c9ad575daec6190cbb388bd2eb912ee23484baaecf20847f7857b09925d9abacd7630af6190c2649759274e28b4bae88bd10423fbcbb3cd27241a02bc38b85732eb55d762f986012eb94e9e3059762945b28b432593a6aebb5d7433657618992132cbb057658a8a3b32bb1c4cb0af61324bb0c5212ebf1a7434a8702aebb194c51a575b8afa288aa12c8211fde5092bacc5430a8242d2830d06124195c2626484cf0c8a5c242de97578ed60564a7757098992133cb8457558cb640daba9c76b0b855d4638b95b0a74f133426493a70ae21c5cba7c0af21695d362648ed0a84b402ca1289ba9f1b3e342e98e62a4230f34908470d8e121c341a1574b80a20484041574980a600ac0ee82b101094f4602993d0ae8f1194391863b0f695d1636391469c9f5d1472785d11db95d162e785cd1cb55d0e7538ea90f463a7aba0c6450d055cfe7c082b31edd5cf6450866ca07f119c81f51cf80ce473ab9dc3111a3d429602e90a49a2f0ebc2e38d16ae73015c01481e3010949960249264ae6f014c0ee927089a300b42685735911e13b2b99c3a10601468e35791a28ad315a48865731825e44c2b97c0270246020ab96c57d0e4233f2b95c46d04595ca61c5843aae4f1b1417b827aa45b192c91685c2ae4b12cc1a957239af60ad41578e70a81f00f4a0757218b0603dcb8d571f88fa1954860571d88ca1c8c67e571b8caa18ecb47571987fa569ab8bc65d09120922ae3c18f218e0fd4a8d5207805a1ad4903488b8d7a222aa54c3992b8d497e237901d295120d641a925eae2b035c2b953fb80564feab89c2f529055c462e3910ca6ab121c9aa510d8dca4432b87ce751d1a0a9c6c0570da5761d0ab85d4c31fa55c2632285baab5f11b4ad757078c5e18942dd5705ae0a366c6e082a51b4d5c16b8282b105563c72b82cf35054e3d8ab81c64b0b755c06034829eadff03641a78308adfb17ec338480788aa1c8c40356fb831e12041724ff58c8a17fc7fa542d88de112ca1653bd8c8619a483d900aa3f34ef48fc872ca33726ec8cd823cadf31c0420087aca5cb0d9420d92e4adef124c3319249049206a4a4e56f588b61c8c8139534ade71fa446056f1893e42ec338560588aa5812b77c6530bea19b2b76c45f0449) (ReplayFast.packedGroup 6 0x22f47f787d12e8e3bb4bde89ca9ecb1054498c5832da9005e332800f002e5edc33888c71102354cbd989309ea31054b6996fc9e8b22f4741c5830ce133de92c88bc924b0b1c1a583428dbb1154203849e8d47116c8ac469d8cc225922b7c5471475003e2a3801d0fa2003c2b7869d0d2a1c0c7848eff0e923bb409f8eb2802f15bc492400f8a8e3d143518ec70dba1a7434a8017001e1c0cabe915d053e09f4741834b19ed1fce15887f29e8b132c264869d0d2a1c0c292858d0d46005c00786dd1a8e363c77f82b5055e3a2475982a11d391b7608d856f099613247848ed11dbe363c36e802d11ad3b2632f92ee9cdf197c2f3492581da1a8e00e87d0804303bc89a401dad3e0084b3b969f124a00847ef846b0d461a5400b801d2492044c39683491e8a3a3a492c9252d3d266e03f8128924b15bc010801d002e04442a9899b14765edc7ef858f124a385239ac4850e69385e20c8faa92df17ec4b74da5890e0d2483449cf9d363c1c18b8e1c934b03541824939ae8e230e47e88a12df9008648e80208f8f22f4b7e4021804225d239ac41924a5133645e82819fde5d1a010c64d050200842669077027a273c34a86a30e6a3aaa140d343004311b432684a502b240b410b975f002e008400780990d2a0a0481b8651099a15ec4cd8a3b134a005c00780990ca215ec51d84cb09920fbc6d285270be624e433888bf103607c43e3807f2e9a230a6e4ccf9054e0ad47b44da58d2a1a9c3be85192b8526a6bbb8e8892735c7449c4961aa9a22f22d4ce171ea20a946d240218b5213344cd890d004228ec2bd89612f1a1a7434a8703001e09f42c797a70ca2234c28d89a5a2ba1f1eb8e89a4804316a448680210d3a15bc00b801d083a463c3e384b302220d024b0d7b10caa2474bdc490d8ade50d4331978280431a7434a8703001e09f42d4856f0d46008400b86a7003a0d5491397ab0ec243ac89a89a8905341bc2fa92da8f8f15bc24587cb2cf21a2e24587c68b53025cbaf860f27a9133634584c90996133404b975f0a4913362d486a30d2a133426496b72c6d1a2e2d4899b14761a2cb4f88292f6d1a2ea2d85a9121a14ec2b786950996003c2648ec91da63b9c34591ad110a43b48ee8e15025e3a92486c4c912c215ca461c90d08ca18ec88487b48e6317ec336467988da0bc22d4c695001e19e42d4868b84fa39ea2d4c4c909965d7c29086a30d2a1cc433c8021002e13344e7868b1a7a3ef47dc8fc50d7a37247e4860f0b5218042cf8df327be1eec44281cb1e0643b44618e6e9b931e7c7d384b31f051a2e35186950e621a2a4f4cdc9054e3d9233cc679133715bc30b4925933627a407b89249ea33d441548f729e8b122410c8695001e0b1c183943904fd3b3620e8e8e9c0f03bc9c8458588d216124dac4c9099e05ecbc4496faef64ec24b2c1092639231641096e48ebf150c2a08dea8adf24742a38a3b0ade5edc2b7857b0ebe25d4414c4cd099250923afc54714765d6c2b74679aeb628ea2b7c9652db61d7c00784cd099200742b78ecd0cf2038c075858b1e8915beb6d875f0be628ec2b7896e8cf711f4802456f94761d7c2f9856f0ce222f47f788c50cf62594b6d89b52f4e194432f860f14765d1c41448c58cf62594b6d875f0be6198c4628a3b12de5e9c4dac9cf1e0925be33888bd1fde2474b9048c5a7be5b6c3af86a30d3a003c00e8ecd2e1a418433c467b92ca15bcb6d875f0f7e231433d87d0918b40dc69e89cf042e23124b2d6db12c31a8c34a872e8cf31a8c34a872f0cb625843238679139e3b924b0c6a30d2a1cbc26684c9206e15dc4e78d3c8d17273c7e5456f8d165b6c3af86a30d2a133426497951c0e1f3c39789b52ec2258481b8d3d139e15bc2bb813d1a5d258651d85f30c9624744b289612d1a25ba4dad6db0d461a543978a3b0e7256d44da89cf1fe624744b24ff3af4211947f94e078d165b6c3af85f30d461a5439797972b6a26d4703860b14755e5eb6d868b0ebe17ccbcb86450c96381c51d5797af2a1a8c34e90370e86110c96157958cb628ec35187bf0c421a2cb6d875f0be61a54703872f118b003c26684c9003a15bc2bb858901c51a2eb6d86a30d2a1334264868b118a5ade39796b6918b11b410b86a30d3a231432690370f7e4b0c3a148c58d165b6c3af800f003a039c236869d0d2a132c264870328b61494100822c8d17085cbca86a30d3a1d0cb6d875f0d2a003c32f86630f7e1f0c345832d04fa146c34e86950e06008400b91130396132c77f8e5d1e1e3b7c74e972311891a2e3df868aadb75a7cb6d848b0d461a743a18349042e193481b87bf21095b6eb4f97971d9a1a8c34e8743092a5b6c8bf97bd9fbe163ab6dc473042e1a8c34a864f0b1e1cb41a596daaf2f5a7c76687d11dd95d86351869d2f795b6e163869d0d2a005c007830b060e04c4741833ca8b71a7434a84cb002e003c264945aa58f11ac1a492c6ad9f3b24b678ee49c0f2474703545b8e06516a83ac46320e91f961a487e4ac6f1a8c34a84c92b6a1cbc2b954258c9e5e5a51ac64d2b85257623684b48ebf2574bb0854714761d7ca12865f0f7e3be42fa8a348ebf1a7434a87030ebd50962c49425206d1d7e6a387b90ebd25764ae8d391df21efcb6d903692bb1a74bb086952c6e151c2c78a3b0996008400b84cf2f7e04d44ae92490cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x341c692805f2d3a0d6a692cd25134e123449483ef2d5210646b789aead5324a4a958ded93561a5c354877d0eea37b2a95c11b0d2e0034354801b01c638f4a9584712d5226ac3be877506b63abab54c11b001a006c0718e3d075e0d6c02f552b8236003400d80e31c7a085c34f86970d5209741d796a900be54ac1a856a9842e349434f86970d5209744d3952b891a068a71ec2171a913496494811b001a096c12e801b0622349407182171c7a121423684509c7b046c006801b12520c4469280e3042e0afc1f7825b04ba0ebc1a8805f1a5a26bc22b847b26fe21dc4378e3d04ae39cc11484711c5e0dcc4d54d259a0e3784b4e83509253046c12b89292d5202eca95947b1a4a269c236847106a226bc4d58f3308f64062bafc0f7132d5c3e08e8d8eaa571234b54869704b2096c12b952b2b0241b419f552b92525aa405d952b28f611b469256a99252268aac0ceab1e670b6c7394d25815e51ec69289b29ce3096412e96a8925339c44944d49890a11b4829492982360ebcac089d102363ccc6a494cd1251352612c800d002a097412b8d489e672744799811b125210741ad494daf5a3a42494c0bb0236003400a80992e1e10ac24284ad125201fc6789052925302bc494907912995c3e05b80af2ec21064baf976312d15a7624284ad20a53526b878d490131560674f805f84b23a2c12b8e7304b243ac0068015054e35fc722851f0132142c28b8e491d4e07fc7518ea100be173c71786bd102539c608d8259001a005412e825707de560404c8d490223046c00a825704b25604057801b1ce2046c00a825704b2560400d82a505663a5428e8e91023e0444706515184b2095cb4e8e8a9ce339c41568e7f0a3a39ec08891509e6702bc08d8259002a095c00d93e72e1e14740888f32aebf1264bb0811b001a005404c975eaec7046c00a847126be2824baf5761815e096412b807b00fe5604b87841b125224d423882330176193c4a6575f86b635faa3dc9a3016e258a6b7c01b002a003412d931d0236038c12c82571bc637746ef841b013235bc15389a328f6258a494c929016e24d2b10c35f2c410d0e24682c70686085c239845106d60db42a380c901b6008abadc6eb23f55d36391872115255cc62c18a4eae4315f459e50958686425419e570d81ca556ab7bc129101219bab6dcd2f08a15b562d489a281cb004400380e4a01b067c1fb8783090240328e8d1d10479570e00880072b855b4e0c08ff4ad73190405c96dcad6f3b1475d87971d795ab6249902aad3f18e42bf971ead3306442fb82e4ad1b124c0848244acf3053c2525637892651a2ae1c65d2446041412355b5901204a2ac7c5f70cd955f63818d90aaf30404007550b88da192494d950b094955367fb8f471acd54f63c487850d55546e2fb8d54aa175c5ca269160a04f116c81384a08a8f0b1c2a354c9858e24941a58547867a41442a38304a987196c3e7848b0f9120760ac8821137507c60f8881d093d529632e8882a93b3f9c33947c58cbe1f12a4dc4550c86579aa34c65d2056003c1245467aa3608f29b2c41508b625fa818c8211fde40c44dd50038c924d9217fc02b054e0154801829085df0bbc17f8450a8b702540478022a89b0284021800ea86f3fdca17c43d046550ae94496a70ae550961d492892b61503ea3c938c9f7b10ac74f4df383ae3ef2443c6bd1f7a221c6f954059dd638740908d8ca7f75c6c2168cfc91e326ec4788d26a7c7196491253df8de60cb4908829ca7ab04c489853d19e261e3a7fcc70b014a14e246cc55511b1003e0078ff8a75f003cb7b53a1801e5ae2997c00f28cd4c96007950aa647003ca4d531d801e5a6296dc00f2899496600794c8a44f003cabc5223801e488a8f0c00f285d45b6007949ca22f003ca9e41a3801e068a872c00f294942ce007942a9acf003c6b34d41801e350284ac00f21c9424e00793aea0ef003c8495069801e4252830c00f26454106007932e861f003c1875037801e445a355c00f0d55008e00780229fe70bf4b984fc9805a4f4208bc055022e30927e2c12111ad3a160248e8487cf501494642cf859e0f9c14d4fbd8056014c0424fb98e461c8462f4fa780ce053c8b581ce9f071afc3974f698dda5572018c031110e5cba612c05527f522ce15480550056347c9fd88b30622046c8594af9887a129257ac47d08b218f4a6182269477101c4bf4a358b2617fc2dd49cb8b0643024dac48b2b1d267e2258441074525de04e91e092eb003c06396ac92db003c0679040923b003ca0780230186062a34ac69515f2102457a4695881e10546124547801e1b2c87244cf805a4f8a265c00b22d913260079437285d007620284a2801f1a54007801d2f61005e22c90cc801f003c33d8016801f151c51d86550996003c26484cf10fe2284336863d270a25d2265c5471476003c34a84c9099617d44cf927d2f61132e2f9800f099624744b6817b28d125b62a38a3b0bea25da265c547147619542f980170996133c32f85e9031a19cc7f388bb0c765d8c337492b82b23f4a48bc5d31da9243622a93248d4f1164b8c4695921a003a2b7c1092741005e00b801da05a003c34a86a70efa26d2007c00f0add005e00e97a8801f247400780170bf624aa00bc00f0be628d400785f32f16061ca34400f803a005c00789170b0619c4332891d12da) (q (ReplayFast.packedGroup 6 0x591a4bfc45908fa1954bda84a1023e52ea4a2c6551baa160c3f64941890e0d2471e493d88b25c2a48cc4572a41241645e90889207117c2b3481d873610923eec3171dcd0f9635286971fbe1cb21cac4670c765c2c1bf96928727107cbc44287850a0a1c3ee435186a217fc481835112e20e4c1f2890504b2097448c9797072a095c40e97a71385207622c84792b4e2074a4b4919923210541fe89449233096412e9797072b10f41ca490592060d4434b800d003e1aa448c43e592060d4434b800d003e1aa448c8393120a25c21cac78d07c90e4e48183510d2e003400f86a912320d441c9877f0cb219142c993e32e8213e486c8a348727240c1a88697001a007c354891912e20d4449e8477072a0e4c6a29052927b0fbc22c849f292e21e43b588212d3a26ea496c76b2d390e56481835112e21a5c006801f0d520e5448cc77d03163fd21cac3ef08b2097412b878d072654ac4c3849f292e21e43b58821274e0eaa1c9c393072a3fd2481c35112e2240c1f78919083624b4b69876b126b1164a4b492d88ee4e744c349198d2e1aa43be86070cb2191451a8ff503ea4bbc27c974092070d4448186070d2e1aa43be869f0e06234a481c25906a25e2421e96bb273a261c4b882570c861164250881d2d250d461a8890312e124464f2899101ee2462481c903122224b423e8479126a5a5c90649358e46560496b897a925b190cb7a89d09223240c321845904b6095c48894972dba40fc3ba80af0e2e271c18649119206190c22c847d1222261c25188791fde5e543d9491188f611e423b869f0d2e1aa412e821925ae4924997878f13be1df47cd943506663aba481c3ef0c860ff42098409120624444d3847b2de9240e4818911934626ac482c46f2f2d240e32189030c865bd49df847d120a4b5c4884903a57625e41fac47d2de90d464b8864307ea54ac4bf83510812250423789352f424efc23d8903257624f21a8c97f12e20fd4a958643093227541a8846f126a24b4a07890293ab5a5c805497f92e20fd4a9595eb12fe271e23789fa92ff25c41fa8415093224b425188791042349c1ad869f0d2e0964006801504ae1c0c04c8d9328f6241a496c4970d3e1aa495d978b230a1e3c1ea83531d3d0fd600f8015039612644e3892d07de39c41fa492d8c86116449688ff0f663df41a8847d12fe579c4fe492d88b2220441393c3137624b40b08982938f271c4dd815913aa1dac80588ff1102128c00f80150396190c12c83ef2d565e5c4c3846f082a5e824e3c01f002a072c24c8259104e23fc906947907de5aacbcb846f138d275612b83a923ce0fbc4ea847d12f65e9eb4b902493ab190c22c97a1093e21e47f789d512fe5bd44bd49d5a04a27528f3c25d04ae479abd0d6f5126920763b58879103a0ea2bcbc25d04ae0e94bab83a2af13097412b9788af2b1dac12b92d71efa060420d83a8a55f1a9400d86450b264abc8b5578d8efe27c2bc5c6a50d3e4aecbc2578983020e8abc1c63b2043116c2049020aef718ecbb09777a0f65bbaac0c7231385271e39189c69e6756046f58de19e663782bb1c655218d5d8631d9546a92f525c24f575f8bf21e0c3d4552b843254aab91cfef26dd261e23e8479130d5b5632a85fb2d5318ec336569d82b23fd2b14c3171ea5541612c825b09265412adec63b2d2554ae24b9052a60b1dfc3d349f1893e4c143d543f587ea27c24e3c9c7126a0fec4e149f193e227fc2038944a27b1194b964dd58caa3752494c48b12513e6e3ba89f09efb1dd44c149cd8e461c844e64f5b8b1a1cda796c5110a361702494cf2d125134367278f7c92533d6c12d8015003e0974494841f1fc611a449a89c308a208644bd81c91a1924a67ad825b04ba5b6c25786970d521df44948f9a9eb71a7c34b8f2d0e06096412b96d49e5b1c8c89e4db39e5a3d6c1538db2aa0b042419e513d9a5e414c89e91518d3e1a5c12c82570e0643aa89ec9a308da11a422989631356190c89e882711fe1dd43db513d8c861a9434b8257044e1cbcac04ffd9d561a9434b872e9c7b096c12e846b2db538a612c8015003e09740e59505039d37de47d88ff10a62204ade8435093937b69ad89909af75c8c6bd8e95054e39fa6f1c25904ae3a2474e82a9054e3bfc4fac51d1b1d0de67448ec706f227d26efc6a50d2e3f7c239872d2d7d3776391897a9a935eec3a180ec93eb0deca77494988be579a1fac9f507ea0fc44a449f592820fec4fa4d25aebe279a683c00d0036038c6fb80e693830c5c4f349338c765bba494c77513810d463ba894080bf2744494825b04ba349402f8d0706a226bc242845108d237b21a8c92900be046c24c8e2880bf349402f811b0d3e1a5c12c800d04b60054354825d04ae006c0718217126639d474f8e3d06a212340d183e5263a08a44d58e3106fe451c76149338236003400d80e3042e349402f869f0d2e096c00a86a904ba095c71e89af1a9239cc6ee89331ade12340d1931d045226ac1bc8e2e9267003412d80150036123c0d8931d1266101c4d54d6f934e046c6b74ddd8236096412e83e3227a123c4d38d6fac523ff44bc4d49801a006c0718e3d135e0d4410b8d4908e210244d54d49891a414a692c05f1252046c006801b1a4a038c10b8d6f1a920d6a6b7d1511d3d349612c82571bba377c1528de280bf24a408d83af2a56) (ReplayFast.packedGroup 6 0x42ac35841a5834a3a1c36b8d8d02ca1f046f783ad00aa048c77e82a91c720594689883907d65cbc40647c1834a3a1c0918efd05521b5c6c6805502ca3ac471c87c11e16344c4198839107a0fac1478c250622046c78784b32c7e3c0c3a5880d8a1a3baa3e0c5ad02c91b5e28a81648d63344c1d6c5ad1e150696758804b0da209f46a2827f23fe501c7818123034a3bf2138c74b1dd5069678787450f823c1a0b2c1231dfa3bdc1d68ec504e2048c77e8eb1034a3b741d68ec5097e3bdc0b28d8d1c7200a46a186b1056a1b5c74d8055114e23dc3f887ef031a42ac41e820904de0a441b883af084a12cc78746d782463bf475881a51dba01dc4808f0709f217263a48eea897f1b6c36b8e9b1e0e01dc48043ad82465aec77e41a59dee048c77e964702463bf471c8ef702ca363475881a504e33a1c025926d238106961f780570db213ac0f280291a861ac415a80850fe21fbc78790ab21da12cc13793d70b920dc472788f71d360f4421141659dee3ac40918efd1c72010425f8e870d6213fc76e86d90f463b1478791d90966224444a8899101a42ac1d6884302ca396c0fc920508523a6c1d782a92299059601a824f029a01840ed85cf034a38fc1d7809b0852108c04b837104e2059416a80b3043e038c6f751d982463bf436c80411d62172472d8e450266429470e44bf824612fc77e424182260904b6544bf9dee591c25f91c18f3a3c2a091ceb10a26048a8c4d1d91e0d048e09188378a2e3632091cef7024638e401481e5106e223e2878e1d00f65014b64805101021fbc876911123b23a6c8c48f06906f38e477b81e50052048c70e805100f620dc72d807500e63b7474d850f280a470488848379c723bdc0f280290246063403d8ef70ff213f403c47f99c3a014403d80770a1e3b74727856ba80a5cd404041239c72048c003806d00ca01c40378e5b1b1a3b7474d81d7005215ac7438eb11e7a57d42898ef72af247cc447910c8247048c2898ef68247351441b8e8709fa3b749348e9b009638e428b8d8d0052079475894072e263cf4afa8f031bde0b5417982e723e61fc43f787f921da4434727850f1dd6048c8f785451e0e0304199809b0232090499151f380aa351496780811d8a046c8f94837906e3a6c466d1bd1d6120de08b850f1dd515ae28b8d8d054e00ac03680711cb63b749f78ef70b5e16b471c8f0b03ae053441b41179d62045c77e85171b1a0a9c02a84fd1dba15ac2e3910d1132210c3fa885d2e5e0c448d58dee8ad73ac408b8efd0a2e3634153802b09fa3b742898ef727de396c9008e39029e01546a2856b0fde5cbc0428def03aa55a4466913b039e123c829456b822e3bf427e856b1db9480608b8efd0a2e36341538ef700aa48043f7856ba1da444208bceb1022e37bc050812f0ad61d2c781411781de350cb9f8d8d02461d2408b573f9d6204cc3a48f070666145477b8eb10f463b148f18f0eae6f16b43cf8f0aad9313f476e4d178dca018c68e883f11220a4468b910cad771e8c77b56ab82665a763d1879d1e1e3b1478584b3097e0d6c74382d51e29591e3d18ec4ac7300c43f98def2bcf513471c557980da01c4727556983ca077c71c944d1cb5029605285571d25156e10b865f0b26156c93e50ff8c761dd487f906ea85f091c1228621285d0f1601683c4a3eb00b48fa55638016001c0e7551b88ca5a5c3da54c9a76241f4a8d4d83af76360a9dac653188d360eab18bc1091a0d2c9da82c7067a0a54a648d831a5e114422983432ad230a423e877508125e0c9e1949710f22db47f7935b0f622d9c38b858b061239e42b95563891a0d2c9da82c7067a0a54a648d2f08a211ac61d4d83891a0d2c9da82c7067a0a54a64906104361144235845301a2031406c80af068655a46c19563244e48aaab1cb492aaa2efa6c1cd830e4231026c1d563216a2d9c5b0935b11fe22046c1556398722d94aaac7212169554eb9f8e7aa993123421f836b06da4184a645501881227f28bcc65f22f1530622d94c0a977116443b88791fce208433981db04494e9e22a93a6866f124419b52ff9abe4bfa51dc455147552b610c9554a9470adcb9b5179837245e2867c655219d473e01e91cea7c717fc9f144b788d612da70bc4851c2d28d63228a34a90f1b048a350e5888e43927fcc55d1ff10c863628320a4b71ca492d43b988fe0ee281ccf47207151e624694a2863711fc18d53b9888a521a9d3c3f12771406e22f901aa57f5164ab15185888a5b2286cc45d2c7142ee20192be9f37100ca564ee788ca5402760c4812aa53a6632f953d0f9139c60bd94929c7b1f448644d49a30a55e49244a01a9a24e1a4ffc5970b7927f685d866c93cf096c12e979c93bf345443c49dd8c7e58f24d2c473134927564ea823704b23a7418886a50d3e005400d874302323c2418b8e1e93ab0c44352869f0e8603b44cb49c384b6351c12e845104ae11b423489c312ce27742568378938f12544f3401f938e3c244e3801f09563ab200fc9c704b23a6421e8015003e125424b84910f7a3c1c4ea89df076a0eec7608e59039207d425286490fa1277e4e38477087a27fc22d84a11d5a21e47f7935b14023f7cb48835693ab271c24884950fa2096474c835113c227fc14289ae938f1f0475986a50d3e0cc43a149c39c7a24a24c8c6a50d3e35224c3c3f106be))) (q (ReplayFast.packedGroup 6 0xa9c8cc91f51e2a22140ef82db107a396c6f7944d061d039e78380311e061c1408b8ecf0d6a018474d86df06f6048c7628055005a09442608d430112499c74382a701ce3c2c8cc91f51e2a221444681df107a23243f1828f05221d6413783152c76219cb1040e782463b1404495ab07365752044c1231d8a3c1c0188f030e0a045c76786b500c23a6c36f837b00aa09442608e3907ce4a3415388851d0e23243ab80891e160e64aea408986f6045c2f9942280630dec2f981231d8a018474d811700620a9c7438eb124ce5a6cb93403186f6048c76280611d36015408b8ecf00623a1c9338e3907ce1ae47858399066900c60308e9b1e0e1b7c1bd81231d8a015408b8ecf005a351435e8eb107ce38e40188eeb011237bc7c38e1d0a0646cc09b8edd27de396c0fa80e705aa43a441990ed0295039e036835506b60c4419784ad051e11444209257112e5c42044c2fd0086486409e856506aa4f54243948901cd00c61bd80611d36015408b8ecf0d7a0f9c71c8eb10dbe00b401892451bde387417e812f011250041aa437b9dee3ac40918ec51e1e12cc871412380c23a6c02a81171d9e00b41558123107e210484083eb259e021477b81e306f5048e0308e9b0556015408b8ecf005a048c442888d21da1fd4967808501063bdc0ea81dd02360e2c72d85071dba052e88685c71089048e0918e87022e3b3c016814b1dba140c8cc8eeb1e160e7c35a8f03066a0e8471c8eb111265c4c2a18dee873f045c76790ef24c615042a18e391e065ccc6f7414b80c23a6c15581171d9e00b40a588990fea4b3cb9c8ef706f738e42d8837a871701ec28c9404848301b412093d88297018474d82ab229a0ebc42e83111172396c88685c707163c0c0a589cf286a0c7a1c5c117240e3b3a19ad7271d61048e08b8ecf078a048a187ce9b1e0e273c9234089822e3b3c8d6853b00c23a6c7588055005a00c4a488def1e06010c0448ff31e0e491470e412380c23a6c02a81171d9e0aac1f7802d00f64b3cba4808501063bdc72d81d50a0e3b7428c8eeb280a58e47148d1d0b8e2244886409b8b623c2a030c1171d9e026c71c80611b1a0c3c7438eb1237a387402881230fe63b12091c30f1d0e048c0308d8d013638e48c8838b232e396c4448f0b029a2044691430f9d620c3c0308d8d237a5c4c70e811d1bdd0c3e09180611b1a045c767809b1c7200dc75891bd1c3a014404087f121020e2a091c0611b1a026c71c81e303ae3b148c88e5a80c301a485b831100c237bc4668e1d0a3a3bac08f8eb124423c1c28589771db9018608b8ecf1a8a3cfc74386bd00d242dc376955d091a0ebc04d8e390076048c8de87ff066a04b46a0850b01323b7428f81ab1dee396c030830e8247048c70e43298a3e3bda187ce4f1025048e08b8ecf1a8a3cfc74386bd013638e42858edd24c622148768eb123ba4884783409b8dda096408b8d450136171c1d681231b1a147c034955d007a142c77b90b7091a393c0a781f3239e46941eb8023061e3fdc16686290c4218ac22880ad073e2472091c3ad1dd6045c7678d4500f600b41948e5b00a6048c74392671d0a49bc762806f1e160774a0286b901021fc484090ef053b15042a18f03119e37ba091c3291cb60eb4775807b0dda35142758ec51d6246f4091829d079a0f1c787972523d2478a275c1171d9e077415888868653026c2e386ed00e60ca48468edc865335140398e851d0e464476286ed299e0ca408b8ecf075a3bac016807b04b2015cb1c940501060f1668e87f0875b026c37681171d9e14746c685190a063bdc76e8e4f00ae4644a678ec506524a3c7e38f0a82cb5d2415888348137026c0b283ad0a3a36321d6d1911cb60e2c44488af0a323bdc0ef85fd0cca3ac478784b30fa10e2e08b8ecf232e0dee8cc8f0a82cb045c767809b24ce3a1c775837b216e353c02781651db90dee7758eb102470cb478387470245026e04d8d8d1d8a35141bd8edd0a0e01dc6a78ef71d0a0ca474388cd022e3b3c35e8d8d03d2387402883c486f7045c767809b1b1a00b476286ed09d6015c1bd96eb299e396c0ee856b0a32083c2f68b4286f72334762809b1b1a0ca41d6837a865335141588e871d62012479e95f506520e2c80e43ad8136363402b8ec5022e3b3c28c8ef709da224444c90810fea46649e58f0b24de3a1a1bdcd8d00ae045c767802d280a5cd4041409b84b201a401e90b706220dec0a791cf0a16008c08d81031dba026c70e805d239a13b21bdcd451e7e3a1c72d851d0a163bac76e8061022e3b3c0b2c4ed11224204a488123a33a3c0a08bc1651dfa20dc09181651dfa16bc08b8e8724ce3bdc76285b9034b1e8478541178056048c0b28efd0b5e3bdc27e8edd0a1e3bac0d28e9b054e4fbc3728e5b1f8a38740368116834b048c0b28efd0b5e3bdc27e8edd0b723c2c0d28ec50056464472d81df1d6246f43fc888e834b1aec01593cb06f60ac49424165824616e478581650f3a3bda0b2c5af024705940d28ec502465cdc77e41a59d62048c77e81a50db212fc76e41a582ca3ac471c8d45034a3a6c28a8d8d075a00a4743804b0da2484c93c82a11cee09f476e806f00e637bc1738e1d1cb64f7c08e81d723110eb60b281a51d363ac428a8d8d02463bf41d689011e0e14342e443ad82463bf415a8e3902ca01cc72d8df30fe2) (q (ReplayFast.packedGroup 6 0x21e44108227015e265cbda86552e5a15ec31e970b02b2265c50f91590be657b21d6c00d06a219249c3860d027a44fa1cfc00d0fa226421cac7431aad0e4e09b812f23263f642d785cb2e2a14e2137c00d06a2048c22d897b0e46105413780af01ae37dc6f6426f9fb205640c38f7d04de260a1c5c30f26f637da091c3e502450dee3af8de486f33fbc41090251376406c80589a302b226ac3b591e68247096c12b80d502450cd6390903e86635b3c3af9764865f3bfc1548e9c8653096412b8f6b1e9a0a9c6e8429184b2095c7b68f4f054e374a146cdc919f23c7c1578f4a84db18fc4d9414b842e11cc82940e38c4e414a00fc5832e3900562378f12801b007c13680e312421a7c34b8259001a005412b814b12d226bcaef8a0d0fa21c0c2c3865b0c8e35ec34186110131052e00f826d01c604461a887d0803f044407189210d4a1a7c34b86a9042e11cc7ef872d003e283439090532a5612544c5876113c203dc70d401f82221a5c3528fdf0e5a052c0578473042e2484146845b2a56414c23b801f094221e443e8fef100a4d6c6f689e5122254e4a79428d822211cc10b829084db04440718921065209b41a88a1284db016c2c18eed1bc626bc7768de304ae3a246a382591d3a1a7c34b86a904ba25c44ea89c720a6460c99782fb1be227ec782826d06f20e5441983ef08f220f4251828d10fa1b6c36f92f08653044410b847313aa271c829431591f223fc431888126710c3e204845b04df406486e8433259904461ad80e3802a006c071976f01c609bc258954481c709bc235800d003611b407184b1095a24847638df1022251ea137c9e70d521a5c35283150d3e08643b0830f124209bc2598d251a3109be10c89790d3e1a5c12c86a904ae441413787031efa1df477d4315861e1a9434b83490e5e279c10c8ddd1a790c3e34b86a5061e0d24397848b1242017c8298d471a7a12cc39195811a6210044d1430f8916248418786a90d2e1a9411b869f0ec203dc68789e6861f1a9434b825904b6095c4e184b3061e27b431d85830caa19bcb8e88bd118226fc7f78805134e5dcc03d812b015e0c3438b872d241a3f7c4b3430f8f9e270a14ec7d11e090a4634f86970d52097424a81a285171c8c69e905284df0964006801504ae279c1c9809919e508a623881791a0e4d7a0d2c409203d052e12d8257024711cc18641178c76409a073c5930bfe17aa04dce1f2e1e37c2044d28900921702042d0772139015e302916880ab09cc992405387ba0f5c228403180b202749194001822e3b3c0188efd011236340168eb100023bac02987f12102436c26890650a763c0c6f782fd0e65014e01881170112000429585251dd63b3c6c6802d04525d2c70e807100ae015474d86f900a5015e018811701120004292852b1b1a015c7628ecf1dfa528c72d85df005a08a4775974b1c3a0214b9781d503c637bc71495e680af02246c68031022e00042928eb102463bac77e87490e963c1c7818f0f0966015c3f887ef215620f40a580e706a5015e0188117011200042928eeb1d623b3c6c6802d0452020cb9794051bde01c46fa40019d62045c76780891b1a00b41148d4500023b7402b826f010a020c0ea811b1e1e026c0d28ec4813702246c680011dba08a408b826f00623bf429397390f3e026c71c41a5896639042158dd906b1000675880311dfa12fc08b8ecf011236340188efd0002069441f40018a023bdc0188efd045202246c6879d1e163ac41458e1d026e01c4137829d1bde00040ea81e903be07947628e5b1c72048c1cd907f1d36347c1488311075e044c08a90b10012090c2f192ed22a90a7675880891b1a00c477e921b23565cec74d426f822e3b3c0448d8d006209bc77e428b8a023bdc0188efd022e3b3c0448d8d234602246c6822900623bf408b8ecf00a2136471c879d1e163ac444687f50fc6480c9388def03d2077c0218ec51cb63c3c936907f09663a1c4598e9a84e35d64124426f834a1fc2029c053211a177c72d408981123ac2128c72d0457158c46c408980623bf40448f0304e208a40188efd022e3b3c28d813f2d3a3bda044cd1b1d0e08ac78392211d3602240188efd022e3b3c11482511e161e742f78ef71c72142476e90a51a2e3874099918727fd094638481171d9e08a4363906d0e5a0b5429d8d02845700c477e81171d9e346c74382290e923bac28d85051dee3b74b558e1d00c24772114c0310e023bf20d2d0812345052e0188efd022e3b3c16a82f71d0e0ad4684412380aa014c74d907f1cb5039e0188efd06220cb468f8e9a8113045c76780619a3a2242018c0611d36022474380311b1a045c7679283110a43b428591111db902260188d8d0652039c71c92670111039e0188d8d01ce147477540e7806236342858edd00c23a6c08b8ecf22222244840829d11250226762926f034900c60308e9b022e3b3c1bd8031011238e4073927b1d0d039e02a86bd054e0f9a044c03106f6048c76280611d36499c74391d3011203f478140899d620a9c08b8ecf0d7a17cc02a802d1a8a3c2c8cc91f51e2a221444681d503be0b5416d883d0fea1f8c72d8def184a09bc0a7804302360dc40c58355045208ac1888331064e16ec14584510b2a0ebc21d403186f6048c76280611d36015408b8ecf00623c0c04480e724ce1a5c3608e871e16) (ReplayFast.packedGroup 6 0x211699e8727108723ec44f85508a9316342a4483f8ed61ed438b93e087d70fac3e0483d90420e1a2a4c65d0e6d0fae2c3857b0a9213042628a151442266439083eb12b225ca2a6c8810cf5152641e8587144220f42c6857b0a9a182c26084c50c7e248c3908549114a209c1c3900312e520f62a688318c161a22406c215098e131430f883104791d860c38ff48bab1054b5a454d8baa085426384c5101a087c32184670ec211f42a6858d107a21c4427881f10ee20ac4dd93c303b208f241ec47d0c16195c20a8467292e127c81f876b10f21c5c41093e1137605647fa8721144d1536305865b0ff21cdc2bd854c901b203430986570ec225cc23e8a33107a1d64b49483d88b61284813969310f21c843b58fef144e3fd4837818713ed20363e7865b0c161fe43e0857b101a11f451088398c7e20de3909026901b203450748358f1a45da409c47d08b608fc7f3841522311d5e38b90728bab17543058757102620ce2c687c09027255c5108923142a4c54aef8972901b085426084c7098a18fc438889d263115362608a21124625cc05c854c8bab11f422d860b0baa19443fc8a21295e4d6a2eac5d50c16196c3fc879f0fdd1fe6323909a8fe7025c10447ef88b6085426384c510e221dc47993c30f42551a3f1c78d0bd91c2e04b820c8bab1754305870b14651f06322860b227d1e7e31f8a208ec31f3c50a475f8e4225623acc76b2b191c2e26084c31daa3b2c27c916a8bab1c2c32b8215098e130c2628759109e22ac2eb85d5031a1dfc10a84c5098e217c47e861f104e213c43c875f08b611f4aa38795093d1d7e3058761298625ac32290990ebe4cf44e447618982130c76a8ecb137613fc0ac82088eb318dc3ac475f8cb6458c34287cf141d1d6630584c10986196c3418ed509f23b2a385c60b0e1618fc4a787578b0e450a385c2150cae131c26184c5109e217c45588fd0baa1dfc32d94c31296116c9ad9163129d1c1633092ee8df311a488546df8c161a1236bc76b2dcd09361bc824c8da317ec59b43a3a862061c238928b05da0e8a366c8b70d291af626284c7109d088690482208d77119c67e46b58c9653bc805815911fa403c91746b187fa100c1fb8b228d57116c823437b87ce2944056433186620dea354c16b07cd018603180612315095e32e83ad049100e601c82568d4b17442e68e688d3f1a7c6de82a71e611a7e15282ab1b2d1a5e78c82b11ebd18ce02495f48bfb11cc11945ef858e0d1a2f1c44520ad17262be8ff08b4739a473685cd1cd515ae0fe83d5084d158e0968e08810b1b1c3858258801b00340424541801a3a62280c00d1a9113b6006944c89d70034ae144d9801a516a268c00d2a7913260069636897f0034a344343801a0d0a219c00d2a990fae006950a87cf00344b643e5801a25d21eec00d0991003e006800e87af00349d743cd801a168a1e2c00d25b50ec60069258875b0034913439f801a488a1cac00d23c10de6006916c86eb00348594351801a359a194c00d21250a46006907685170034834426f801a4182136c00d2081096e00686cc84b300343554023801a008a12bd2830d7a3cda02fc6210491003602f800d22a108a63e88f96829716240a441118f06000202fc00d051626bc7598111051626bc12d890700be11dc23c814b0729017e14589af00be268c1bc8fdf04d9017e14589af08b6128443b800d04ae39cc69682d500be21bc16b8ffc80bf096c483805f135a003412c828b1d160d7c1d889ab1d3e08a4214425b851626bc137800d04b6095ca828291134e11ec1948963134a268c15f95351a5a21e47f7933d13665a4406b84711bc20dd44d54329851626bc137800d2a0a269c23d821f051626bc00682570c860d441bc89b9134654d4739811710f20b6c4624291801a096c12b845708b2268c4d2896284df25e4006825b04ae0a444dc863b065226bc494826f08d602bc1838717216a258c4a080d51ade241a194c47d06510e5602f89ac86f3116c0068257204e128438b88792d7e345423989628653116c00682572dea268c6ef8e730942258c1bc8878852300343528697051626bc1a88ddf13461cbca19428b801a096c12b892904de11ac6ef8307015e258c38b90b484df003412d825723aa24a2071c1332491006e00d8f67054e373200dc2b50552369a006c00d0d4a1a7c34b825904ae006c1a6834f0e86038c13789b705221cbc19489cd0e8e16244f48e7a84df038c352869f001a006c1a68743069e1a5c099872f04de09647e68e2b13823daa137c00d00360d3c34b86a50e5e04e409f80e30d3e0d343a189cd04de15d431590ae84df003400d834f0c962732071c6a5001a006c1a78697096612c425580e30e5e0a2c1ca813f027209bc829428b8516268a1cac6970d3e096412b957c84df18cc22485751399048e3808f671b9a0a9c7a4401b94260e7c4aa801b02460d4422d826f08fa128443b8fe729ea196c0068217255e28c212ed0c71fd23f4200dc4972a5608641cf839504ba006cbdd800c84bb1a7c34b86a904ba11cc997835112e227ec4af83938c86581a00dc6a50d3e1d0c07686970e5e1f443318219001a1a9400d8351072649221cac00d0d4a1a7c33297bb07290e7e1d6839f075a048e51b800d079a0f144b8812308b6128443c8fef2e8e27421e6c47d132d0f1631e84590942)))) (q (q (ReplayFast.packedGroup 6 0x42223cac45b21791d7e2ca95d48d7b13a4ad8461fa9da50b480e443990ca216423c84388a8b1bbc8ef4439850a10e2262c3e7270d0fae48883eb0bea28cc48883eb0bf6131424b939d12ad14fe37a895a898f1e5443f44c58a8a26621f5c91107d618f426384c5042614fc30f86bd0ce222f47f7900b0ed62444329889d14651af6488861f0ca60fac2bd8a21125228ca30fc91107d615f43af45d78f1a1cd22a2c3eb122218f42eb83eb0426131426389110c7a195442f88fd0c3e15143b5900a8c3f244432a8159117115161f5846707d6084c26284c7122218f432a885f11fa4bcc1f589110c7a195426284c70426187c4138227015e17ccb6b86bd117a19bc2bd885f11fa3f0490683eb122218f432a84c5098e084c30f8827044e1af445e866f10be23f42a287ef141e20342408a032f0e259a406c3eb122218f432a84c5098e084c30f8827044a217c47e85f3101a06340ed894f0416107c4b3d04313ed1fbe1f589110c7a19543f7470b8c1e1c2a4add08d09ee2566038922a91730fac10984c7098a22e24a1c4592b4d24de22c819f0cae4742497c4910f0e1f32496c47d2db924a6300885c922b1f4402d43eb87d62442315c4890cc218ac94048b788e6035411a489f8b1257b21f5c3eb12e521c62c984db2b2a148c0bf816f09ea008c1f285352195210e06580dd00451c1626d85892e0e15c22a8c231087a4e72260d22b0e0a01c4054837902250fae1f584c1098a18ec2a8864d205a17ec4a188430bea41bc8e584a512b623ec057847329a6227c49b8929129d210e816863b0be6131c26289430bea41bc4ad88f3125a24bc10a96948d571c8ca8d455b8eea1aaa280c4970a0115461f588430ed6156c31d84c1098a4264118938708a602bc3d988fb113e154439389d29087156c31d85f52132444c9c39165015e285c4eb87271085156e84c9113270e21c450789c90ab6356c50b89150ca6007a438c23108a605ec31d85f3098e131445b82150caa11f44068871031a21dcaa4820a916f4e1c0578231087a426431d8959273a22dc4b34959846210f49c389592c82032c2fa899d0cc60e7c12449598bea289a4aac231270e10fc21e80cf018625aa459d37901ae193cb20816b11650fc61f886aa925b19842c98173030a249c9768329004613d438249278cc2164c3268217048e50dc8fe8328923741e4276923c921711cc974454b8c9a164c2a54845a59619b221bc76b2f0d0fae4b9843707d518ae27682488a9718042df43eb946624442a5891107d62664315863b098213148c39249124e02bc050832901ba036c48d88451215249e8e5865f092e3d1c924859325da0a2a315d187038606f492483e70202241a1f5c91107d618ac2c18923205a2612491c63b20de23deb4188fc8f2b2284741462b892e197c3ca8a1487d7197c488862b07d60fbc1fe841511ee1e34248892324a626148038942924707140dc892e91ef40b44f943eb87d621e443f8fef11425d84338876b0afe2276ac68a2087d7116c24c865f2e32127c23b83eb0f1a281a1f5c3eb0fa21f223cfd4d120f11e56236843282e3166c0de81712471175e32a892c8a9719544ac44c388b65c6221bc9730bae10dc44e817b2226249c49186530f3e130426284c3141e15fc33490c3117a272444d847326e2152a261c653098e130cb5488f7117622f44548fef2cfa1e54bb04927a22605ec3cf83eb124e28ac1f58a190c9a255442187272132276a421c4c1098a210cb1e495587d602bc05d823508e6276a44ec4370bae42641189387087e10f406780c312d61e7c05783eb0982131c2628955145626844ed82150cae1c9c438889d0aa12556329892d12a925b60d581b507cd25aea7b8963073e09124b4c963285d255605780cf018603544aa8967898213144be8845132522ce119843d12c60914a1b81af11660e7a4b1c1050202008a21bc5d71222194c21b8959842a258a21bd1131222194c4ac898d08b610da4acd64112b24e1a21bc63b098e131429f84372199258e26284c70c7614fa4afc49306f209124acc0cb12ab0e7c8c345d78bae255a315c40912610dee4a5848f0c9a09147fb81bb0c560f9c1bd8906929704149cd492d898e131410a853e91ef116c49645d791ee175a4a0c63b2eee41ba496c4c7098a27f421b853e91ef064447b899892531c9c2a849218cc6144a2ebc9110986131c32985d7115a22fcb54491d8a2a4922488c3eb1471241e14591ca916718ac1bd4515820a22ca289c46d091210ca27dc51309f613fc27e8dca8a2714546e285131b8d145628a85171f7d017e244805f247923de0c6918691b30a141e146758f9e400c32491eb0cea192491e929d042e185c05285ca919b0d3c7f148c58a66096245cc9bb0c86494245bc55b270d22ce080828b26f122be7f78821137624b480540e78cb2039a455c291004613a42de44c988e63f7406484a501b61322449c4970865223e32484731fba032425280db0f83125c25f475f898213143af43eb8cb63d6c3e085870af60fac26084c51126246c22d863f111d224e3e0858707d6224c51048a78c9211cc7ee88a589da1292449c45b0c7e224a44cc1c50f1a595244bc42f2175225641094aa912713042628581111f1c8498f48898e0201fc12f82ba910f0d9420d929490bb136c35a876b27c25c1c38b974f2195) (q (ReplayFast.packedGroup 6 0x1054212814f246a3fe4819448f816a22741c1897f158627dc24789fb277e577c63c49f788b627dc9ad8c7921b233024f3c1cf257e053c7ec40b58706279c05a4a13892a0b1c5094a15850e409c3098c0504ba3352509d49301c211cc10b8a13061a1a4ca36804904fd284e10b847301c2524c22897290619283e7f789a2816b227405a897e940f055c011497f88b6222423e8a071801222622d84a110f23fbc9ad8ce4850f11f44bf40b587060fac44e84c9158608641638a0f0c86581c05a8479082a128c43c88212a3e330400a8cd2816b190cb03821304320b1c16a845b094254dc813888910ee21e45128cc10e3221944108015295a445c20a96c11376334c1ae9435016202d40ad886f0efe310c14383be941f116c5d58a07a6b627de20a96968993192426448898c86116c2509537204e21e46608717104211bc13a95272d810fae5038889113a2b0c1c18a0f13ee0fac62b8bdf0cf65bd443b86131fce276c11f43eb87d62b0a507c8890706283632e9162940f22241c189e793ce3f7c5d743eb8b0e431443c8fef08b63014a9086130c1620fa018c3eb00610a1e1f5828691e30fac478476f87d61dba501c3eb2bf51f6e1f587da800b0fac00247e187d61f823e9c3eb0fa521ce1f5887291970fac465468d87d61a32464c3eb11911f7e1f587de8faf0fac3eb49fb9756239c5bd489389c61702444c89d158612641c188890e660d5c449863f0e42239c813847b18ad224ea198c7891132b0c44489fb0cba224a4fdc9f708b6128443b88791fce3fbc9ad8bab1946300410b847301ee548411c8613031e5a4c0d28cd30ed6330400a8365030e50c417683aa93ef11f423d8bde9113190c561849913da577c862960708f621f46609027082a212423787172dba02bc621888926cd224e4fb845b094221e47f7935b175611cc44949f788f611e45c48c9513c311cc021489d93c2337c1c1889d0f9e2b0c30b94c30e822734243846b096e0d2416389f71a5e45024fbc78f0eca5b6a4f9c48708d60b1c8dc8e8e913b27cc1c189f70f9e2b0c60289db113927de32382190cba12248b0971729a2517405494590f9e1a14323861729861e2c31a85cb0b3e46842ce95b08a9f1c842a7433186625b3a4f9cac3175e577c67249edabbe328a4f4d5df180110c63908581217a1d44218842d1ff5279e2c3860b10b927967eb8d2693c30e0c33a8cde93b703dc65346f58a421bd490e49d78ed61eba4e9c64322bd0e0e4e98383122a2b0a4e9c9d316851016594840515fd275623c8c9493a72b0c2c18f510706337a4e8d4f12046073a4e4c37528690e0e1c18ac313922d1c33189d10a262eca4e8c2992bd633224e7cac3139b26dc5d749c987062d0c3318513175e2b0c2c196fd2bbe22f467289c790423fbc4e1cd271376402c90689c1815e05643b589bf8e2e26e626d95b0936f4efc63e49b38bf6103c87f49afa8da4f424d3c57b10b9268e8378cc4933b57ac660499988c25cb21c1cceb07062b0c31d89990caa267423e845b139526761c18cde93332fec3e38aec92ff11e45f9483f907e1eca3e3c5831ea110de4bf8af487072b0c21b8b470532332423087c7090e103c3ba898d2bd611ac1638bb3042e269c22888f906ba218c1c181592249263614c8cc9190249ac62547c795862d1c14c8cc908c21f1c64095eb17663f7c67493e50e02312a3e3ccab15860a6466482bf277e4db45d9965d19d110de56184370f8e26744d183491d1e3f7c5a1899d0c76085c32a89990b0626343378c3519a62304380872126c1268e4d18ac2933b19544d1846b069218ec2c1866f117a3fbc82f906f172a2b647f18999173d256e8378b948f8f2b0c21b8aed0b061f1c4d98b588f8f160c9df8bd308d60d2482f87c6886f2b0c31d895b0caa267421b821708da26bc2c189a10cde3f7c45d88bd19463f9c7f787212e5a431c87a8461192a1dac6458fe308320d94a6b8f12935f26545614437933a195431d89951712160c233866f117622f47f388211fde431c112915f201632540ac84371915256e576858312b62d644d78fdf18021c845e196fd2de64bda4d9caed0c765bf445e8fef205a41bc5f449af8b0624e45e9495b97be160c57693bf17a611ac5e1807f12b62fcc1ff82852dfa1c0446088490571256eaf596fd12b62fa24d6c3651ac526ae5cf915f1965269e3ba846126b643643d88ce919021c5c07090729347195400f8c7c931b195431d85830cde22f47f788bb1fce007c2368419131a0b1ca3c80ef27f608fc38b8721085a50743d987751981268632a8995003e315a4cec995163926660c789978b061c524c9cdd50b065e7a4c8c5fb2df52636631898b8c764b2cb6a4985a0de322a4c1c3652c9106963ba81a492fb4da414d8073247525ee812901726fd0e2e39190d90eea0e2a021c649253612940218256891f11c494d8649268e060c12b947d257e487a12bc48f04ae028481549799e824d7c050839e92ef11ac789841906ea09d4a5049758ed65e6a4b9c4150d5525c620a89fc92d711ec8604967a0ba22f24adc36508325b0a4abc8bd0e4243c24a7c05901f2217e4108fef10bd24a643b88bb11e6127cb5487a12ec10fd632183f49223196c3e78d6a91731dac8f8489d822a387a42fc3eb08ce190c4dd822726b6053401791b6901b593473947efac2e) (ReplayFast.packedGroup 6 0x311e1b7869b231d30d61fc8a4894a311cc0bc8f4314a1309631190548a974eac8a2854a9813112c9c743ed86ca0fb2394c72b0e5209625cacb9500452fceafa8bdf9cf2149a26ec72b09ba54425e1d5b50ce10936249824c901319c4404812a97674edc92d4b9f89ce5c0a5cad03722e92d1e31280ac95eb231c4409604944306dc5104a51846a1bfe06486fe947306dc2f4806b041128de2238f47206d28ce33084931fee09240de8378946315fc66d4a2b850a0ef2513d31126e626d2512c775081a1c0482687a70e721dfc4da4a21835a008a50fc0af2afd283e3048a0e9433103487c4a17a06e1142507c02309b24e0a4fbc4f50bd127be18283090d7e4a9a420c3952b711d9626d860b0a45101620a84048e3f1f7c42046ff81b6008a37bc8c7110258ca30fd1551c610f7e37f871f0ea90a1e1ef87650ded09c60d4816b04e104a6b11812a816b26b41eb40a7814e04a405a861f050d268e349922892ff019c0e942879346087c561828701d21ccc10f897f113a37aa143c0a7050e4b1c09449e986920b1c2359073060a1b2c9328e790b81273e072911a939b1c5ca884889a54a5722143c287014e222409449b78c221fe2143c9a3014e04a405a8ac3050e196c30b87cf0e72119c96f8ca3180203dc7598e1f235e2002143c0a702520a1c05a49a3975e04a40539315016924463e78d6c911302d430fc64712210a1e244865d0c2e57f4a6140a7825202d414380a6871713a42e042879586187c66f888907164efc63e9045134611f41438be908360d942378d6310f254345e149a3a08a190cb49876b291e3312444c38b13d211f4444438b93462ebc7ef937d08b626dc23e8be917a610241c549b798fa591466249a393462d641f58baa93474df422d89a308fa30049f287011785268e41c8cc12032426444e461fa5ae337c30f847919a9187e1eb89cd0c86116c10c849509425a4c81388790ed61c5c4108fef1a4e02bc32189b70c3e268a4e6c3d7139a59045d749cda5ae27345d58cd326fa132423c89f71981273696b8baf19aa1c849be847920323312400c60d2e81029e4f78129016a337c56180a7022a200480040a78cb62ebc321845b25ae125c92489cf0942409c43c87171fde5344a2e80a715862ebc32189a3202627324fbd645261a31e24f7c0b50252196c56189ef06ae08c49c3843d29a204544008e0e93df426405a412993de126409449ef99d627bc0948ac30c76116c2c1971f180927bea0d87d12c1527aebc18cc093b7160cbd949d589be15ca4e7c47b13a926b6239943a931b59041eb48dda29e23724afc84320f108ae4fd836e825304a466f80b5158608ac4c6829919921dd4243846b058e0d248898bb32bbe410ca778ce911fa05644128d27015e41cc1828d2f0e560bbcb0d9440845708ac4e78ac30b0608ac4af80b5135a37e44f6863b0cde283c45e49ad845626b24afc0b51586257c2c189ac845702d4561846b0692276c11587670b0618ec4f5905f117a19bc4f6c655180927ae31d8b591ec2256a3b3c3492eb908ae1a482c708d6121c05a8ac304320bc496090590b06114475283d72a5e163c00580df291a0dbc83987670455276e1a48ac31fbe160c9c048738fbe21ca4afc64f20f2590491e80cb02d60e7c4af49ad8b1e28624d0c63b0cde261683d933c891f183c42e43b990423f92094c48f016a337c0948ac3130a0a64655805b19921dd44d083b9190126869df82bf2cb62eca1dccac3053233243ba8461181232ac07b84831fbe2ecc82194ef11e623e447e81591fce218c87e88250472349c0c680af077210741058c4b0be61c0420687ac877311ac6558cd907720d7c1fb82bd0702097c18284b313de312a4c2cac3130a2684602498583aa2b0c2358fdf13ee30144ed841d0b0618ec32a89950cde22f47f789ad1309276e2c1863b0caa265433789eb192a22f4240871510423fbcb8d819b032a410c478480193b63012094cceb091202d4331924928ba534400480a720f2273c2358129060a0c2c82c92fa8253086424492490cc6517405394d1015241e44e7846b08a2461c0d480ef299a548c094841f0966598c8c641299586160c4f6812900f62004401d7731442514a400cac30b064ed435d87172c6104a60948801100620147f788471182402c3388cd5188e329c3d0879d2a3927b65c48b9f19f62daa179c2e705e611424bfc97f017602e45bd497f98f202dc5d547ed8caa1fb46ea448f816a2b0c247897f222627b467495df176525fe24480b5158625fca6686632a46163c7528eed1d2212cc2588eb91432285c50f82a5055a39ec7718a218d8a340250fcc432bbe2daa50cc733113a3b9250bd187035212243318f472492533410c888312f240dca6884512e5610ec50ad66313f71a6c350978493db27dc4f6899513d127de5c4899516b125fe2c1953a913b1c843918c78910705dc06d972a891f327466e936d2bbe31cc84c8ba6816b02d45a143eb88fa20e205ac0b507d62274561848f18fa354c43c882111064f045d7488398fa354c43c8fef10a21254441897f21b233124bfc21708e250c41b28451015e0af446e488398fa1c8c50a448f8706123c05a83eb113a2b0c4e68c7d0cba191c4419187031a25fc0dd88431fb2056420a84a310f6206c0f685f30ff125fe8c38883205a124c24c9039039e))) (q (ReplayFast.packedGroup 6 0x1d047f1848708d60b1c7e187292b925632420c29b046a009c1a48d2f08d60d242438e8f0f420b1c4919439072251b439588410609248e2138e8e8f430b1c10c8a3301be51bc213429b846a009c2c186650b1e0a6a2f2c4870f721e24a46429b86923a92013c2350536439c08a802708d6199432f848b0b1e179425a86cf8c12164cacb817f02de07d44fb8a508bcb12cc1e3d59702fe05bc507801114a10a6e11a846b05360f1c08a962507b20864330848929a2390451b946f09690f1e14d823508d61e8424284b51fc64a0401386650b1e15ec32f87770f1a476c49186cf1a9e0f1c1e886f30be217943a146cf895630940e38c3501be1b3c28e8c17852643aa491c63b1cda248c60b4901a0f64dba3d0c2352502009c332858f053615ec235865f0916289c25a84270f4212ac4808dd924b626d426887850f1209d487585031b5137663dc91db1849240632f858f1e2e5b1498487030d8256323d0c63b1cda376433888bb1fce3a122f2c6312a0512ae28d85192d890a6e01382350cca12cc2558e8709ba045490786611e8e4e9414d880289bb163c25584b32502137432f878d0eee179448092210de6001c0e387431c7e494c34885191cb517963c6865f10060fa40e387a089bb163c25584b30cbe289c40185e50a0a147478b84dd05ea37b2743c0270cca163c11a84ab0af63a1c08a82190cc251740548d7c9d0f4a0431d8e6d1bb219c432f88bb117a3f9c7f7936f182e3a143c687771cfe559c39a4e85876a1fb45e04e7f8f1a385a72dc27f22b91e8628e82931bd9179628d851928a515a656495df15f506e66a78dcf03721f8a26ec5ed0bd2137444c43b5976e5d8c60c4027846a1e8408a86610912439c90794d104924e946d593690966200c2e385831b0a3ae46f38e91004e179477085df0bc23b4c00083b50ad117962e381e9252e1e6c76985e5000135ce35f95ee8f4308d43d085831ae53786310917c9ae73a942598eb91ae6378432f8777136a35643c48d0524ba35da6f0d2211cb535ce6b98d8505ea37823d0c583046a3a94940863b09663ae473f86091dc21e8c3d0879b1dc63ba48e180009cff39b43008ee09cef112c0ab903699f3468467c4e6d8bf63762735c65f0eed39a629485230d86135a72dcd7724f634167488d051d71390624490e7274a109c25a4e3f9a9e373c61a85ec982f305c3f68bb89c730b240564cf999f21d0a718c06700d64bba715cd2715992dfe8378b7e9c530a8c2f44e1d89ea01e26fac30b1ba61cb26f7d16f01ca37ba6f9c7b90bd9237e32f88df210e59ca6f7d6130391368e7ae8f9305523cba34fc5831dd91a5e6d1869f0d2d37b69f38ded055a55da6f6ce7f054a3a526c4cd8f1b1237c26c3c349058e11ac97e90729aef3b8c75c82ad1d2107460e88d771b02079c6c344e589ca377a0fdc68f03f537963188dc89bc73ae46c282ab1d2137861588e7a8e1b121c163846b20e6374c386872c9077086c41d4ddfa5520c226eec0f715d5368e34f8da29bb32bcc3f68adc9bab0c149328dd386161b2c1824dd180ce28226e5cfc30e513726b0c84509b8b008c37f80ac8f6f180c97743a1a0d61eda11ac23507422aea126c661036609326b6cd6d17f130d60e381bf14a108d661a8dc5046a371e0c09596986b0e842b690c91869309661293930bda17ac5ca84f509e6294439480df09be544261ac4291d8e5a1461a90e09b8b0e8433287d11a5b19942c78d251dd933a60ba959491331ee444c4b9f8ef62e7a1d0cce90a76164c11a837105aa19943e8958d09b63b4444586012b2a0e84744496f88f211ec649492b8652461a44cd25b09a108d644c8abb046a226431d8aad14ca115491b892b1a1229dc9e1887910fe20844508fd30cde0564acb8d249257226411a8a65155a18042c9863b2bd61dd452783f122ce1e3455a4899846a2264495896f17f22e9432a863d1a5a208445e97749a5b240cb768d8d19b525be2c18899125608d45d2896f2f022cda495ccb91133160c11a88991a5a371421b840912de2bac8bc8bf108f21a9cb5c887912562ffa6e2c43717cd36360ac95969a5b2e4cbc18b56913319946e28d8d0c7a34b430488991b8d24ae410892b2b2d371e82187751ade23f41f88cd1104a240a696c7d11a5937166c6863d0c0235bc44c8cbf196202e423c83fd2db9365e3c683e89b1b08d45c9863b20de1dd447e83f111422e7433885f3113135beac697572b2d35b607b8c9a9acf446c6a4c0df14a1351627480df0ae5350e2158ec69a5b4e942128b211d8d315e2718526835b06b40db8a21206e58aa5cac21b2a8129465ca80cd004508d6239865f18ae164c32682690c0649f40bd9179046a032451085e909fe13d41068a51084534962be8abe9a47116c4944d098caa29da67cc2cb0615021e163808698af199410b865f0b26193431a8cf91fbe40b42fe858f24ea1ddc6848b21084a315c2be8eb89a3f1f4477c4d1dacfe292a68cc4152cf5345e3c28d1306de540c2684d138d1e1a4c348836f21ad343e32a968e9a132c8421286011d75341e3878cd5815214e2590cb210d631ac466a4d03a8121f2a590c6b1164133ee0e381bf004533e67ef8ce98cca160c6594cd98cca38f2590c41508122c821f6c7ff07d93356596840f195932ce3e89454992b100c6174c8b8bf628fa62bc5fb1499) (q (ReplayFast.packedGroup 6 0x2d2276ec461169d3b56bb38aca9d9f18e4bb38b7e9c5338a42f34ecd95ae49345864ec58e26114267bd4711df107660ec8cf69d6328c455d41ad88e606b26e2d0371b8910e61fc8438926f120449b47058c961c122a7c63f0a9d349631e94ba9813160c69246f988de3022366c4990d990e8e22583a282cb121437c402b8056059274dc027014d158e03285629d330d2488a4e959d1e0b1c24383491a5e11aca374df788ae37da743c47d23a13a160f98fa69cdb100cbaf4e5b8c7a19aa71fc47b08fa2f6a6ecc6a7158d37262fd84151aef11f411ac63b1bb106de6e481b717fe35dc59e8415046a128c3c688770cbe3f9c339818d0d9d376622d89fc836f37246bb81b70cca328459e85fb082a11ec971845b0fa246343a5978c9bab116c31d89718bf625c26e4c57d036d250e1fd89429b5305848cd4d85a49a31c26bbc1b71a9315f466d4d2d8e4258f268bc63d0c722e12357c8810ba9097606a9430846b195412e8cd0836f1abc0db86af1ea21abc11a86390caa19bc46388812a1a2bf2641c721022d08d635782351ea22baa60bc2c9059614e25c7d33d18cd294659a90c71995204640880048eef09d47f046af99b6197c11a8a510eee18e4507866f11821fa439c86af0ea5294666d8235166e333450786390cde22ec7f390c717f1283e32a8bf88c3b268499e87270c3a4ab236ecb3513422c222a3d6df173108d62a381b70469151e2a38235141e294458d8c5511ce4cf455088ff019a22049d2896f0db929462a3823508f6294423d8b0d0e4e045a5a3c8c7110243122a3c2350a8e283a36ec6dd1fa2320a17ec46f05f9283e5078b8716364e944b78c9307f60cd2507cf51141d294622d8a178bf61054b784a0f88f62b5c9d28b3107fa0cd24f9d7671599253623d953492572c0c9268acc8da3115cb8c42359256336c3688671117a3fbc99e936f18e208d465c4547843219942a3492b99b62e9436889238ce2119c7dd48b5a6de2e3a3d0c0d1018a24aa357c7011875179639287508b3307b42018417185d08d606682348a8f151c11a4561865209222a3d187037a198424b80cd274a11cc3e88d1682e319343308927019e50da066c66102e2033406780c312c60ca412340cd8cc205c40c189690652258c066436dacee2f320c1c471030608b2168c4e3009906de7a88b3c819b3fdc2238b47286d026629b82d080df56843814027846a026496082350132009c76682350132009c3b390e7090e0d24163846b0cbe151c0db83cb0fce361c06695b914421ee4037859906d9151e11a90e708d602647478767090e0d2416388890c06444c2f289e8804f1abc11a8099069244548168419090e009c23585470f4234bc2b047a1858e19942c78d251a6e0e4418285e5939e5c322a3c2350132121c3578349222a1064163802708d6199410c87a12a5e52b4a1c858f1a4a0e242f291a70a8e00043c88ee28d5f1abc11a80990692197c3c688b51a5e35f44f98601272522d6357878d0cbe08d401386650132163c6928d3713e61b3e30091768d5f08d449180988d3f1ee4a464561890e0d2488a8419058e50e42f2872b222e26d22afc7390e99151e243834908d61e84bc742fd9fde0bf2269d36f15310f1e9b78a6e8373305cb62409989a608d404c90e7022a009c32f860303722a1c2a386cf078d151e24586650b1e349427893090e061b1427086c1129a34140ff85c089e335dc2598ea489bb119cb9640998132134e01382350cbe122c3e5829b0e1e351c6be8d2c894f1214bd143b994a239ea04cc0991a9e08d432f8a270eee1e3437994cf27590d1630085ec813308d4235865f068a164c1dc8601094e38c404c82931c124f1c875864b13dd129e11a848b0cbe009c33296c526121c0c360958d0b1e349475243b98b260d1411a848b0cbe009c33284b3100618049078e3109ba026414993c71a0a192c6924345804e2a1a17ed2f307710906b318a1680bb283c3a14027846a009c960805c835b524c0708dd480bb151c1208115035a0d1401385c70a761a7c70f85050a22147476f8ed11dfe017435786d909e2224484084d2848306b411a90e7241e4a020d6c235004e0d14235824121ce182408a84a70136083c17a82fd01be06b2253c53b05aa107434f809b1b9e0bd42b08d48848308d4013834504820454b3384a71fbe351c04d80df230622d4acb4241846a009c1a2853b08d6199424492810b063bb425c84890cc2086423582d529a209249d293690482109ca1691ff0abe35264d494469a2f1f2468b87ca986b137c292494d929a3612612d037060929467a982a91f01283e16594b4908312147e14547804e449c11a4345804e19942c7869e853750241a2406f858e1ee41b7836d0c621142013c235004e210414d81b721ce0d24163846b0a8e3694037911b1ba622644da4547804e08d4420829b036e0cec3b390e7090e0b1c235865f0f720f2c6c380cd14420db43188dc9083a0fa21b6c6090bd506de3f28553090e0d2423581b7083a0a5494a836d06d635242a341b78692121c2a987e50de60b1c50787290b32556c8eb81b70be1283e1a485530fca1d9c24382c708d641cc18380df019a2884aad91d704fe004c2f886311a2517c632f87b90be10d0e1a487e5052a0d0a4fbc63b2df5210611a8027069234bc11a80270692210414d865f0eee) (ReplayFast.packedGroup 6 0x417c4cc8ace9137268476a48358afe26820f3cc6b0afe226c0f38027106a31ac2bf96fd11821fa439092f7176931ae41a81e7004e15f4b7e88bd1fde3d5241ac655106a15fc4d081e7004e20d432a86390afe19bc46087e9117a3fbc69286550c7215fc33788bb1fce431c6354d258afe18e43c68e6b0e721ccc390874d1e061e443d7483583ce30240f386551342009c399974d1a7a20d2656d74d1dc9322e246910a971f295405f8a6a868b11cc06a834b20a20d1439641e783ce0db62be8f50868b11cc16380d51ba5079e1a28c8b03ce2e3c1b688bc971f18e42fd857d141e19a21b6cfef267a0db24d2c103020e008a0f3c6390caa1cc40f388bd1fde18e469641e7868a3c3c64586550c72079a40fc473058e03541a58269134a4bec82841e7917622f40f38fe71fde50c486380d5171d079e45d88bd1fce3fbc863906f1959078622c81e71a4a4f0c40f81e12939079e7e984591a4a079c9e14c8b868a3c647878f4b191622f4463882111025abc77e84a29e9719547038655117622f44638fe710422204863867b0a8d3d06a868bb49e330d143328f1900413cfe2148bbb1d8d3c7e3328f198fa23c561a58eb29e1f0d1466c4f0796ae28a45e84efd882a5aba771c42b1d8e1a5634a840b22ad0d161a28021068340b41a6848712ba085c2c9864d2b5e39fcba980c326b2041c7498340819b0d341638e2101993b361a68fe3058e033273fc46d2b5e44b41f34e2181aa3a52703c6390e6136a60c784811b51248e2fd857d1245373e23386552e59362620c8e98868b00841a2834d191622ec45e8fe71fde4cf49b7976716962dc432a90c71fc62dca1a2c34d0bf63a3c89382c708d6121c64588bb117a3f9c7f7905f26de362474a94f101a209bc6a081070f721f9403980770689362631c8b4f0caa431c9ad8b8d085a34bc7039478991717ec629c57d0ce1304e2be90c2981709bc6e94875869e390242ac57d10ea215499f48758c72228443a934a836f493405f94e0819b11b406a89a52cea5caa010c021019a009c0db8c53153e2c6449cc583127106de31d81b691ef160c47b974692eb457c62f4961ab0e362246fcc09157e31dc5d489612df906de0db8021019a237c5ff86610a26009c55f8c77277e2ea246fc0cd0042206660487ed157d03360108ca10c76008459e81b70042237c5ff92810912198412481bd12c64e946688403031a17ec0668819117a238c0f681ef2dfa056403d857b09c6180429589750b81033694084890cc209240de89631fde5d1c9b78c77197e0d3c13980cd1a2a2ea246fcb3d090617ecb6a96fb05ca22f4668818d1fde1e3446f4a25990e457c5c248df8e6a4dbc65f40218afa0082218c0af2b5d00862188021113702ec30ec6390c3900862188021113606da218c4310042009c58187212dfa23043f492f7181510c60db802111be4db446f80270e6618e43f68a2508625ba433085128863304c244866128ee03bc124872108623bc439c9132982718e43f68bd0944b2894aef85fb1595289633888bd118220843f48387143f1c8497b8b5c91bf009c399974d1a7a20d444dca29267a268447e86510caa22843388c8b0a265bf451e4835804e18e452196fd117a226c7f7976726de296454685930c9a50c450f9752876b02ecb584021836e20d42368021076a2f742448661086520d60108835163618042fd8ea6804306dc010834f0e6620d4ad78721027a3b9241ac1b7069e1ccc1da8835091219849408f470202092409b91ab0652138c1984835906a3c3c3384835917a23047f787e91dc6029639092f6804306dc41a846d042e3c642f985932cee44b432695af0e661c8406783e71dca4f5427a865f2ea6386c71480a5004120d61da81b71e3217cc78785fb09121984124928102020ca404984e309121984124928102020ca441a88fd104a2b5c76689bb08d61e840ac84b50b8201341cc8e40906b1224330824925020404194936f0e425d9c87a8acf0ed606242e047ddaece2d5a255cedd26b50ed63ee86390caa19bc45e8fef076a17ec4f9902d11bd0ed63ee86390caa19bc45e8fef036e0ed41a784ab267a313cb7d8b02895706dc1da87dd0c72195433788bd1fde39ac3c68e7f1d9e1804770813d2b5d0ed63ee86390caa19bc45d8fe7046e06dc41a8a27076a3a9c2558ea4876b0ed457948df93322c4a41ac1b70fba19544cc8fe319111f7632a86390cde22ec7f38483047a063468788bd104206dc51285f3106a237c6e78c130cbe45dc7768e910f721f72609c34f027a56bc78348df8c72195433788bb1fce120c68780ef047a063441a85f31826197c245859322ee237c71087b91f15304e31c86550cde22ec7f38483047a063441a85f30cbe122c2c991770bd2237c28185051dfa304a783c5fb1d993bf6b62902d1df9304e31c84831a1e195433788bd1fde00843dc91271e0d20d62f9865f1069289632a86390cde22f47f781b71e320d3c5128639267a3c7a512c34f0caa18e433788bb1fce120c11e818d0bae22fc87e88c10fd239ac39c8f1518c228946094f37884e257278fcc6b2df62c3278cc6011d4d3c5646087e90bc93c3e2fd8aea9e1741bc5f34edd88ce3b72783d33d26de3182710cf852c523882762cec50a713bf645e8fef1def5d9c5b44e7f8916106473f92531dd71bcca674ee3aece)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46a4bc2465189a60d3c01081cd0ca2064c72446518c7217dc329866d117a3fbc3289699085a4cca328d76716a1134e01085fb18a622f47f79767175d0f1e12e863900420f1c328847309a617dcb3b8ab12df629cc24b86630865134e7b08650878f09741e384d30e1a033449086390ca617dc33688bd1fde22d4b088a6e8e1b134c7aa97bb0c72194c3868f5289a7008456197bb13da033431c9089117622f47f388211356431c69243c7804225dc1e3967709a525de01083c70c7217dc329866d117a3fbcbb384abac222e4a1e3cac32cee3314af58bae84bb19941e3825d05cf408c6a38d890fa109761e384910c72008417384ab12ee194c2fb866d04ba2a744258a730cc6256c541497784ba2b0a255c2e7078e00842558cde92b715f461544ab8c7217dc329866d117a3fbc1b2846f0922199425582192a06255e6ab87d128ad23367f7882121a512ae31c9767095509d62379411059212441b282192a0609d41398375075a50d41f6922a89572e0c4258b52874b30ac61e42e7878e12ac17382fd0ed618e42fb865312ae19b217ec49108de0d9410b84510592540c20c957112ee4e8439a80731f550b9e1e384ab119a11bc20c86390bee194c33688bd1fde0d9445a895b28220bf417383a50ed64b82615c4171e990bf620c85f705fa15f477e8a5685fb18e42fb86530cda0bf445e495b9ac6295245ac6530c721c36b4c842d2e5912ae1e38021119a2b0a1e3c639004230ac25583c70e1a194c40f899915511c36010881f15850f1e7668343158603bc32985f70cda22ec45e8fe71fde08ec49083c689570084255865199be18e42fb86530cda22f47f788b4895730ac010865109565eec7aa44ab8c7217dc329866d117a11ac1a48f190c7217dc329866d117a3fbc45d8fe7058e11ac1a48491095608ec077833d0e1a0a541378d2f06d6021a328cac312b619444b289ec92b7381c45e8fef12b530ae0108cf918563b3c7ae9677081e2aa27aec49107de3d74269c6390ca617dc33688bd1fde24842694f5d869e2572767cf5d081e32ea615ccf918563b3c34a4f4f875a461a767c3ef092211acb848f54985700846158f4e99f3008467c8ecf1ec259dc4a08aa89ec359dc5614ecf9d9e18e449080211eba17dc329866d117a3fbc269c3c71096134a7aecac31d9f0354ad74cf980423b3c6158cf91eab18e432985f70cda22f47f789412ece297267ccecf0bee18e4329866d117a3fbc45f881b19f222d6bb388b499f3198c248846b069e461c4a584b5031a06ec1e883d503de09bca1a807b19f24c24b62936f185130ae5618cdf0cc60864248846b069e49248c3894b096a04040dd83c907a20f541d6826f2a0650d43a1868f2612377c01f96c5276a26646154ecf9e9e3b3c7a9c6390ca617dc33688bd1fde12aa767c6390ca617dc336884b117a3fbc7674f4f9e9e27b47034f4f917a208431c8baf22be33124adc63909ba256a7a6c8bf21fa23043f48701209a40f4b404f4b8dde26ba645c2cd19153cae548924d14c128ae1ff8a2a91bf064c46f4f1f8e6a385c03981ca852f0a5c6d24f199fde417c9b78a5c9e1f064c3c185d89dfb105c3808f6f1ee214647b94ed5aae62742692cb5922be2fa266cc1092aea5a32518d33d18e127f699e936f18c5212e24196988043079c0108b3c838718ecb7a40218386008434ecc091ea107862c997528043008434e81e70386078431b8bff0e6319546ea463788f211f45f741c3838618dc0f38337157217ec5188671099a31ba31bc0210d3a0cdc0f38bf7066e079c0e18c0b18dd070e19b81e70042171c74d81c30d3a2fda0e1c1c30b8e3a6c06a8473066e079c2fd865503c2332c0c784812df6100c31b959d28cd078619b8cd88387079c5d481e70386009c0f0873103b22ffc9d2863d082a2afca078c690b06212a0f0c33703ce336a0ecc4590c7a195423e81e10cda27f40ec82e48e63115c22c8b7683871cc401081e7066e070c66d841518ee5e9c5d44a5188f237520e1c493021252e40e19463058e0d2caad4731866e079c332863b0fa243245288bff0caa1cc2528c33703ce231c4408d25118e220445d8fe7066e079c32a85d514a134965fb8b550d4e2fba635c583272d0cde0f383371679237e03f83ff03dd0cde19b86610a2600840f383370d3a009c31d88de866f0cdc01381e718d62f3c49c8a7498d7079c19b8abf004e195400f8c76866f00840f38337019a2ffc63b8c0b899a5b5219bc021069a17ec0f38bff0c765bec66885fb03ce18ec5ff86550cda22f47f780211752410c65f8585083211a473583371a5e3c4a50bccaf27622e6a4bacb5522be2f9236ec97516ed1b463688a48836f1c940db41e78dba079c604489b88f220e236ec6dd03cf079c33089650041212e23c8a168683116cb9641b788ae212c21a81b683cf0d040f38aea8fcb302c1ca474d84c23caa1a0c3410afa1b7601386650e6617c639097908683079c1a097210be218e432a866f117a3fbc69686dc8be300840f38f1f06835c8432a85f1004218e433788bd1fde0d0444d45f18c72195401097210cde23043f480cd069a349463591271d321254a7882c7069a3a54068826f1a82041c39c87410fca42e48eb85f10c6250e438b92610e9931ae31c86550cde22f42358c6a9a4b18e4b90866f117a11ac0108d8918d7) (ReplayFast.packedGroup 6 0x73403787350ca617dc36e81910b5e013c65945af8ca63722027c64d023639fc8bf923d009e394c39981590b5e395c726808d1f7235e4ae384cf24d631a21a8c33100de008431d83510bee261445e882112ea5bec50b435199a62eac600835119811a764ce8baa86630cc4816869c8307461c4a5924903760f9c0c18962903f18ecb1e469d985601bc010881f014e1a74659c941196d207e40f828b066130ae40f86630a260cc240fc331205a207a1d1c21708e20e8c78949718c76261244bc7331de1207e31d802100de0cc46728897130a22f44638fef11025d1c4b88be517ee2f3c8628c2b103e2f6a4b8c98511763f9c03794f519b5225e39a863b130a22f47f788bb1fce1b74b4c884b047610b407787b512823ee41a18c868e6b30044c58cc08dbb25045f2433180de008431d83310dba261445d88bd118e3f9c7f788810e6a2e8ca7a8b55043228acba390c516ee408c5c247358c76008403783310dba26143298735112e22f47f7895706ea5d1c637495786ca09d423788cc912f18ec010806f06621b744c288bd1042457c4638881196e4eec61347358c76008403783310dba261445e882122be3fbc45d8fe70e6a119c9068723130a22ec7f386650fa2351c44b902319b653d45e74897930a22ec7f38653112e2fdc71f8970912f53d44258c988e6b32dca7a89748dbb18ec3328cdd1756076460095eb1982086466e84150d5631e481180150596255a1bac5fb112d0cc631d849100de00846728985117a3fbc36e82190eae11a41b2941119665d1c5bb85990662540c16481890ef60eb41ba8734996711a4512c3650832358a3abc63b004201bc6728985117a2084515915f197d1b7631d802100de33944c288bd1fde1b743ab8b552e8e212c5bb8d8917091d5e1b2841908d25b0c4c246dd8c7600840378ce5130a22f47f7882112ea5a64425842d144a32cc11380af2e8e1ed43ab86dc996701bc5154c2b8bee28ec203893114e91f6624087830fb12d6623497a294632acc05b8c68945725045c849fd935e112c92f49d188da4b0a1bdcd85174906e61af81b886a319546d4428b92960dec0808351120e0a2c21f80cf07ce0eb498549858ca6563a4bbc4570afa5c7a4adc9850cd9248e32988b588f6375244bc66d118e22046a9483d8ca625c21dcc479112e5c621b6c58f1a6d01be1b6806e84bb194c1a0406f84ba0ee403746f3a8121d0c3798e168fbb198c24b94ca8e1b19aca2e425d84ba01bc332857f023632ca335c2c9002a5162328c9d1230d0cc6235865084bb0cc4331851300de0974198465184ea106429e459988d609d420c923e84bb18e408d8e9b0bee15fc329866b0cc6125c12e811b1d36194c31c85f70afe19ac41e88bc86630cc403743c78042029a198c33107731ccc08d857f0cca17c21d2c07f28c90cc6198902d02363a6c31c85f70afe194c33588bd1fde5844b96842d2d322f9a198c11b1d3618e42fb857f0ca619ac45e8fef0ca618e4b9683a50fb901be0378021066216621d2c42d2d310cc61d2806f078e40b41dc85f70ca6008419886390cda22f47f7857d21865d9c52c43318cc60864234848b2f7649248c38f4702020cc4ab1932328960ffe93989aa866349240808733230e5eec331821908d20d9420c94111fc60eb4ae0944b026e56ec38985b306610ee6010902d07710f1e1d2806f07fe40b431c85f70ca619b445e8fef116a248c1e343ff874a01bc010902d13da422445e88211fde0ffc99e8dcf16f50ffe5ac924d17a50e960378021074a0ffc2ccccdf0c72194c2fb866d117a3fbc51844ab8e4a0a721ffc92107fe18e432985f70cda22f47f788b51e150ffe01089ed211222f47f789fc874b01bc31c80210772194c2fb866d117a20847f783a522be3ee490643c7a67a2d2a1dccc7d14522eba1d2c8bd1fde12aa12ecc2b16d106e623f8a2a80df09741e381b90c72008403780a7156217dcb7d8a730432125c33191871e8e51644e8945c80df0ee4331849708de18e401085fb00de0d2ca918429074a194c33688bb117e1c34432881b21fa064c1ff8c1b08fe39b44ad859887ff0ffc0f7807b100501be1dc84970432008403782c702123b54915406f804217ec1dc8663092e11bca9186510c72194c33688bf21fa206c45d886508521c340c9806f183611fc7cd8e6d12b742ec0ac876b269101be1ff81ef03da01ec0ac806e8e1b256c61746518cc6125c1d2c57d074a5bf2269d0a928690ee631c8021039a337c2fb842907722fb46178191082e392a1dcd6fb03262ef41ff84291c9506e6816848b08de18e4010866509a62b0c32985f70cda22f47f78651043206e416383491d3254bca56839128720c142c78c09230a03f40728cf9231e0ee20dcc02109a6194431c8ac30bee194c33688bf21fa206c45e8fef117621944bb81930372463467c877f07fe0f0c38681ee8373548c331848b037212cc67c9187076e200a0dcd523037126aeacd9434837306e467c406f9b3e4c2403741b98cc6122c4d58f47037133e6bb38a56935711bc98491a722461c0a4bbd76714bd1c3615796808ca318e456185f70ca619b445e8fef116a5d9c52a44d3891611bc31c8021069e134c32985f70cda22f445f8fef1036194410c86632f76548c8c384b51e8e06341f7925703de540c03d870d2d8a3bda386c6632612)) (q (ReplayFast.packedGroup 6 0x39ec79d854318f649ac66140039c5a48846ac8e6b0d22000a13dc27b055a0acc1528f66855b3d241568f1c84f73ec479a82a91ec500ae1a8834f04f64a7c00d8733287a0d34b8286ed299e4654360802a84f7006c1a8834f287a1ccc1a684ad024609ec13c868f000e0a7c615cc2b0e231c4415682b71b4d1c467b382ab1b9912b6a1e8c15185a3114610863f057e1dd4a7c80af017e56bc5b64123824612b415882b31b9912b66e082b51f61048e79a8f49056e366a00dc351069e50f4399869100364a7c740401b86a20d3c1a684b30d223124256943d0e66006c7168133027e000c86481228d233124663826118fd048e04b8426803734f4245801b0e22048c13d82790d1e1a44004874305a645043454711a41648443458711221d006e69e956500364e2c13d82790d261a44004800b2cd50d461a881d50fa23b8a615cfb11b820abc7b1498f931e2f52015cebf1b16395c780802b1d01305e03a81ca96832f544c78bea967b00249fb4b3b812602340114afb81a2510a56ec12f24912946ab191548317001c0c54a4d982e18d2521c1b5035609ba269c34f05e10f163a184d282af0e7c31186210492091c222810512c60f140ab4a3fab5a081a515c1032751285e1b5816f261525a61f28968933b1c04206899c941730b41af8c369407025c307821093ef1c047d849b188320d947938703232a1ba470b49ab8b12183c9f0499d9ee64a7c790498f84c22f124bac4230e1524be8ed892e92d315cc2ba84e90a6a008a4b0d4c1047d239e32b8cea91af03e465448cb881250a21b4c44b06d2425244dc29104111dbe0b6820686a30d44673468d8ee61d5a1c0c34b058e4bfa1b0ca030d1a1dbc1b083808fe3180c104477386960b1c3b947e181aa258c4b481af1b891e5e4b6820686a33384021872106a11dce2b7849319b11d5e3e8870886a31d5cbdd8351180d1d5e3e8870906a22f845e2845b0c7e11ec20990288e770fe4814471b8116008a384c663092e57fa383c4911f56494c77587cc82db05b40be80228a5f180c91242c38a5e1cec38d82c30e0d17461fe893684ab1eb42e887a684a7094c12a886e8dd7109c25e46e59bba2c6a36dcac7033e2b4236cc46108ce2b3a368c27300451b3668394348d674dec6fb45618cc21582355c6450b7d1a7623390308b5f154cadc83cb1b0d15a61b283aa897300048258ef50f2e3bea1ffc34b1a5d0cbe29586eb0a45010e0218b4483db1dd42068f768087010c0f68733065e1f3c9d98b0a865f010c0f687330f9e51420f6c7cf03da4b441978ae908d612249608b1909725c5c8b08afb0c2e530c3ff83d51d3a0a14597432f8f9e19d411b8a4d0c2e4b0458c80f71c4e387c88f91af12c107b633a87210f9e3c146a392d108d6185c24592dd0e1212e417b82eb0e5a4f7c74486bf065e15a45204043966e010c5a081ed11fe22048628b1f122a294c33d97bb15dd010e0218b3c878705344784043966e010c1f583c308b64d6c47f8881218a543457943c388b64aec9ad88ff1102543456e40e7831a1e34073404380862cf21dcc47308650dd610b8473010d010e22d935b11fa23fc4128881218a0fac1ba804307722b84522951f13c22b32021c45b26b623f4412863f078628fc521924d0d5628f4204804308e2291a1e1c45b26b623fc44088fd104a547c4738acb15be128c021840908e22c121dcc3eb08b64d6c47f88810772543452043b9858e116c9ad88ff110223f4412951f09461b3400a846f2822085c563437588b64d6c47f8881218a0dd41e183ff0772226c58a43ff91362c1a1e1c8e70da10ee622d935b11fa2094390863f0992409c23c8a492a3e2b421bac89b15c90d4631f847d204d0cc637f8fdc83db276459d4083809e40b4332802100520e0c037833119a218ec4c288bf103617dc0418a6311be2d9a041c06f066200a433280210706334420185f70c76261445f881b032607bc45e8fef2016483435988211376056c693802f21fa22ec432808311be02c403e89b10fc21c643c1876d2d021a3436d83c281072a143c1977880c70ffc1694029805240b40274029823601bc010808319ca0d4420181930c7626144638881117e43f440d88bd1fde22ec45488650bee194c0f681ef005239b41dc87831746282c2ee9681078648343b6877300c50d4603783310c76020c0108ce50ca60dd4665408382360cc4037802119ca020c8c3818d19a2100c03783310bee334431d8985117e43f440d88bb1152219432981ef03da00a43c186d8810718ec010806f066233944c288bf21fa206c45e8fef104222ec45488650bee194c08d85af06a25bec4c78b5508ce26ec3d9920d0f06100c0af876d0ee60f0c2ee968103de018e3728063055e020c3f8871911950d4631d8985117a3fbc4108bef173648344258d270e2e32440579073181631a2027c06f009e0d4401080a70662194c659894114a232ba1a8c7571242008402780a7066201bc2fb894106a114e63ec86152df5013e1988021009e1a748c394590a711cd63c190fe8a73492433184970662008432690391a0e26ac29c469d866201bc010863b02361a7432985f7130a22ec45e88bf10ca22a4410881b21fa28ac8af8caf03263e6c3c1840303de057c36cc3c30bba5a0415786d911ad16be0c9819117dd0d4665789f717c9013e1a883310042) (q (ReplayFast.packedGroup 6 0x1c1c169871301c609ec29f8cb30a510fb61f68b36871b0fb49248101092e198c7a39187043200840de856107ca0e3459b43eda492125c10c83ed01061514234806306ca05947f1948b04f646cc56e8fc080c7492408084970cc63d1c8c3956300c6140499295088a8b020c8c392490cca1f44076854505d606ec46443eda492040424b86631e8e461c10c8021037a15841f283ed071b11a43258d7d0b260624274948b0b860e341c4804d01c612d21f6c3ed004219943e88544931f19944c780208a8b198c24b821901da463414d8544994f18bc6534cd3865248ac921896291b31e0c20088d910da1eaa44ac63b0b061aec3378717117a2254a884cb38b3e172cbc349cd9a4e483405789cc995f23dc565466b91ee2dca19bc3370cd5329e32584db0b850cde3318497043249248c387dd28ba059405494591afa0cda63dd309239131a62348663092e086492489d5230e3d1c3ee962502ca073a335c663092e0864332918728ba19acaac4af3892e0864076918d28121bbc16589ae8cd7009c33549fd9576007c638476f8912416420f923b02020414099876e93ab18ac19b49d3ae8e2962315c64f247a18ac11947f79fde20842338d2713761ed405781590e2e509208bc117191212643328757022e1fdc41ec04f164d1fde3fb8117107a24745c9483d88f6045c41e8021009e2ca44b4c6530bea005a41ec11708b218f423d8969164e20f4662496988f624ae6c6893c921759dc58244c5a30e06a424b86631e8e13145c947e1921645fc4d6816b0c4a1f822bbc7430de2179a08bc7f7022e24ac2bb8157170d15de4958577010640b4566492b8aee18f449595312f0225a446388810d4e543460c4969adde329a495c21f0042020c2ce8b1d1632355445e88bf118e208487e888112563f4c353846f02b22c541b282750a7a0eac1f7876b21ee2bca387c6650ead15debc98577170d16762fd85f5163915de4e98459093219943e882ad81da463437786630c7a0864325894f23b650248d089570e1e4edc45e8821044e02bc156857704f616747c749579aaa329a4a7c58912ad045e3fb84990cca1d5c08b47958afa2ea208bc11700421e5423d8968822f5e4c3ca89d315ae5e4c20a894f093219943e8918d0efe11ec22d8f51022e1d2c4f8494f8bf617d456c4795929e020c24c86650fa203b439c89fd0f2a194c4ea479580421e5459f49fd8106008423d85f519062cfa4eac47b002d253e24b8499043219943e880ed231a1bbc4a7846f12de27f24a7c4990cca1f4431e847b13aa43244a780172db2281e2bd895693ab126433287d1231a03b437791df13a71264332898f8fa225be0768663092e086414d4969a05a2b5c5d786531ba9259613a853c92af17cc42e47958afa1e5214dcd7d0a660a6a4a7c6532dea31f2497c58910b923262c4810512c60f944ea48ab8ca62d0a1f6c49728c639ac3c681c507d9055e80a935f019e030c0ab47f78fee22ac64447f78fee22ac55047f791561fdc74d86530bea125c33188c929b65aa446388812a1a3d9457948c98fee3a6c2fa865308de009c22d96a9117a231c7f788812ec25434b8c876b0e1a23249728b809193255c60c47f7a05a2e1c464863b18aa4e8c7ed882112de22f444387f691932e1c31d8c55281e105458d48c59d362a32455cb4708f618ec45596ef2f02029a455c63b2dde029c01087592b791fdeb7780a68fab18ec00b90cd08ae29623cbc5f5014d1c3610c870c8ee30f6489847058ca618ec22d87048e7b375456b470d892e198c38691868e0b17d486646918c765bd463045438c7a11644e544e782f24d7c9a380db019218841cf82472ba6081a256c1592925005e31e801680c7086492b806308a110e6244821907920f54257845124e650d2015c219092e03b48c692490056461a17bc35f08ba21e417b88612c290d469c3817b0f2d0c7632588aa85f711b4b2642f790ee21e44378fef2b49006e04881ff140d000e6638c4900360d3c001934305ee2ec463f845f057e4094130872325a90bde00d834d069e31649358c2085d74684347906c8037006c67042558356583204fc4db013e432a0e0c47d218a21dc43c8fe7047e253c11e41b98c865bd200dc01b198d027e299857311da1c1200dc00300363f7c4658003013e006c1a584a310ee21e4432882103720c7423d82548373274c8c3818d04f6038c3318497069608645c58b6d0c9606e45d081c1037624bc4b4872905f60bac17b930908a2014c1e48d90863b027c00d84a310ee000c1a5918704f6063418e94cd035249244b180ef06a240fc38b8d4486a32e2c5b6843917410c76af18ada8037006c04f4255a8e6533458f409f84aa0d2ca5b809f04a90a26327917e813f000c7ef8455094221e47f7882110ee216416a853b0236597c5118bb1241a402c69389bb0e321c743b8802f02ba0ddc437809f01821fdc3e988c90faa0a2439e831d01f6301a12ac351095a1f4446590c904aa59145ea425588aa128443d90fd10ee3f9c473823d2c8a305464087750e020952256c455086a11f45ea8bc5131e00743918d0a86a3537c3e894e282e314540b842ad8ae63f0427388c4854b10fc920427b826e4922015d2732a9d006e331896506a5000e1a8834f069a1ccca1e801b189200ac7168139026604fc001827b0a2e1a44a1e87331bfa) (ReplayFast.packedGroup 6 0xb5406c829b10b637c41158ae112762b3432a847d298219cc11f8059013a217c45e894f2d5108ae1158bdc8537088c06c846f17b22c5c2fd863b2daa5bec45e8c8f1fde0d9442d8b832016358c466920d0ed60e5c4df4223af260cdc111847d053607641c4cc0b16dd0cde5ec8b171816314214dc1c3160508ae23e873084472b845e3863b12e5049e31d86a2822f0d64332954a80c71994aac404f80c6045c0278c890e1e122482c834f0ede06bc0d4841f21ce54c49248add01c609ec28081cf0202258c0b682110ab24a242924117822e013c0318c89066e088c24490e7014e107c1c684e7296225f468b829b0ca61224331924901de049c54f85f5265a5d9a093c5830cde5bdc460807b100a200c09380b91839088e54e951917060cdc64c80b90afe18e41158e9b0ca617d472d88bb117a21944108227044610b4217815907da323c3c1939501de48ac0c683c10802306a115c22b18a10cde64d848920b2439c053841f08d253341aa8df90536194c19b8a9b14fa17d43c1840129b24d4a19bc4670c7a4924077858313ca19bc67e80af117a1c5c7f78d6320161be4156c76b28810a6e3298a5b16be2e042c185f50f0618ec3808401055908ae54e8583170618f42a24063809e045c1158c8900c6008431d8083163222acb90859d0cd222f481682739fde27ca031c29b091211a4bc982190cc6461c0c68063069e09cc7f184b5039e548c1f78b1b0b3a2e1c4ab88bb117e22a440d90fd03de01ecb6293b518321c3460f42ad8cd24cc43d5406398aa0ab4bc98b8708c618f4924848908d20864b728225015e0564325833700c60d947898fe3291646cc13d8574866f192c92481010cc611a424482191afa334c299948b09d2420c47683890ae609ec25a42ad904e23fcba3429baf262e0c33287d108ce086424b866301da0a6c156422b809e08ac589833700de321a19bc04f04562a6431d8583162617ecb7e88f7117a31344108fef1fbe2dfc906900b08ce08944e08d26845708ac02784c5148a160c19b802116322c742ce86390ca619a445e8fef18d227ca19bc4c5148a160c6348acd277e2c0c0138e9b0b3a194c96986bb277a22f438b876b104238ac19b89ba898b020c2348665098a0e0c32985f718d2139431d8985117622f445f88a910423fbc40d90fd1386198c234848904321c345c083650b32540c3bd86f313911c363258f0f1f3639b42c881590ed6329c31a44e58cca0e0c2728a8b0c761334b7744e58cca0e0c2fb863b078a26144e388bc898b009c31585fb154235bc1e2c8f716dd08ae0278117153a321458b85fb0456029c329902d17064e643868c5084572c5c54e85fb004e23dc6284155962e01bc64c404f822e055402784970cc608acbc094cd2492461c7a38501020206a41cf8091078a32e4262834f08d609bc25a81cf03fa149c025c04b09c91316bc08fb9098a31846628cbf08ce02fc2fa8854878b08ac0279187249204041cf80910352198c24b8f472f0214041d5c663092e49242c488c909be5054292422b82aa20f40aa822b009e461c33183ab069e11ac24b84b5078a0f54a1a8c7b2a4a30a21e2c1550456013c9a183ab078a16b62358874875708ac027934302aa2e4c1d58b270c7a3184662974720f626121e2c64b230e198c24b8a512072091429983c50a2b1a6caed43ab82aa013c11593430f3d091633184970c96329c81c422b82aa045c65c4173851614540b982452ada050a027c3ab009e055408b8cb908d653348c381a9092e198c7a3924904321f741ec8451048208aa138c663092e08644d6847304e2401c7a39557146e09041168451286a476c21d43ab82aa0eac55643038c7a0c0a1d5c15507564924077858317265ebc6304545a9f623ba1d5c663092e013c0aa81170432401c8c381a9197211b41d58451142a0dba027c155164e15140aa8117009e3a6c4b888bd1fde208404189c31725013e02786630e55013e7ef804e8a8b05545568155164e16b404181550cca1e7c1c186530bee15149cc8c608f3f35bc5c945ad8cc6055408b85ad0a262aa22d6c11702aa198c2d6872b8a262c8a2d6c663092e0554027879f02aa045c49c8c5c8a8b007c5b8433782b202bc4dc4155892e198c0aa8337273a49248c38f4702020e7c0b680910e1e107c82c821115ba09ec28085450ab30ea42d6908a8a8b09dc0258d010a49140629f924f28690eae9248663092e512c9398fd528690cde0aa9781066e0eaca669187014e063428085f5150e1c0446c8ab48a03533420f80a70ca6461c0c6924901de139c280863d0b065bdc03d860f201114062fa850087570cdc1d5815487db11bc20d896487575e041d5433782aa0cdc1c6c49706aa416219bc155022e5e04053865313f90c0e2c188ee82ab125c08b8337071a11bc13983ed069e3f8c25a952302aa073c57e87011eae0a1459841cf8cc6125c8d48c7b286905568c384970cc63d1c0e7815521620fbcab192ab0432020c06c864b0c6a329c93696ff0ab2155491885f30e2e1dac18194350efe1ea44718fef21e914065ce8baf16d21c0446c43ed871a09cc1d5c46f0cca1f44579427388de49240808663092e0864010896f0f42263c2b0834f04e62bec182872b08962264a1a8d7d0312155418183aa871b4924080866304320e341f6846900c610640b28fe31362)))) (q (q (ReplayFast.packedGroup 6 0x409447988fb11fa21bc429882506ba3b9c9e68224898f253c05341e78c7a066a0cac0a726862eba0bcc223032a18e427284c70caa018c29d81e70916197c44381790aee4164aec834f062f120c32a86390afa422468788bd11823fbc3f497670a761ccc50f87250bca0c5c74b4577804e241429d974d1fde48344e944e580c60654111804f02f2139429d81e7083e122c32f888720b257641a787330e4215f4772813d027e37ac40196a31769139601385772bbe13922bbca5526da2d2a272d07514d505e603181950a76079c20f84e502f214ec39986650afa17c20cac0630aee167420f8181032905e67a1817926be030c06783e71442022c103459d8b3a088c2eb863b10311c360aa823c8baf371c2bbc0630b3a1c3411180212686046c32f871b069e34bc2bb863b09060b940c685d70e625bec56b895307191cc6502838d173915de2f985930c962ecc2c9865f173e13442bb89b48e37008438d8d6f16f11c6e010871b0bf61cae6b78ad68e3718ec0cdc65503351c3611180270e190e3eacb838f2b191c3631d8945149e302c54a459d809e1c342ce470f81221c6a386cdc717fd1bce47b8a548b3b018c02786f30b391c2e6b780208de700849a180211ade2d5a2cec021004e40b42ce8d6f16951676010859d1ade29522ced3bf16ad166615f88dd2e8d15d60418b3e8ab3421c7144545974a28a46384539804e29845148a9089cf119c32a939105ca19b483e815489cb357c74d44c78afe1fb2262c2bf269910b631d84830caa4e4433682e5117a2e94508882108ce05521f6c08315d90f16a0186728787116449e84a102b221dc04b8fe72ee208321d2d74d2a0d0e26ba38b4a849f2b1c8128ade8183036418440638446018c8168389074a337c24186550236116c250887710f221fc7f3882110a2228411f8673211203e407d8baf0c7a076449e96c1029a00bc0b4880b101e1f4c3fd824f1dce03021c6c63d0906195417293910cda016407c88bd1fde0e321d3c08316710e961118389205a0e942418655024e0e9c31e81d908b25ed449e84a10afa21dc43c8fe7104208fc33996c101f203ec0a6802f10f218f42f9816910161f4c50e85930c961a721d3c4830be6195439e863b2f665a4c2c9818111721e521d2c655174a119cb968d6f19b50e36812885e8713013c602804f044640b45fc847b07120e346418bfe871b17cc23d859316ae24f40ac9594871319943e883890042182477c438988f624ac5ab438391425aa2140c28110f1018e053802700c50cde2c18a76844700a4644414b812e052a08bc36508e205e49af896d147d00a6014811704460bf620f829b8302280a139c76b0fed088e0278029022e2f7411191131d3618ecb7788bb1fce4fd445e8fef083e11a45c38d6320160d943b58a9b2bbe523c6484223809e00a408b8bdd0caa107c234863b03aa444c1118b6f137a2a2c23385830cde22ec45e8fe71042358c1b28c4f09021c540aa823e8447007c550419b899a19b20cac6092efd055602c83c30449045e02780291aa2045c5ee865502aa17cc2fa819b08fa116ca60823d047e5cb40c68181032a106c385419583aa06546e3892f1711065602c845b170a32444f19719032a21e441088f08337088c5c184671ade5cb464c41558caa18ec33688bd1fde1a8c5c19767241a402c64c87170ed626aa08bcbdd0cca045c0aa85f51d3655620aac6550c7619b445d8fe7117a05542378e9b0336106c97290110ed65dec5c1419b9d364fd40138b81154610dc64741558caa066c0aa411797ba045c2fa80a71d360d5c33287d12862459493e876b1f523e5c3918c5108fa56f208bc6550c7619b445e8fef02f211c408b841b26421dacbb090f502aa1c847ef8c98822f195431d866d117a3fbcba388bb1fce045c7ef8e9b27ea323c6968c90822f19540aa8117151509760b682108457107c234823d047e06340778207147e022c048844b22ea4c92111c5f51939045e4988e8307fa231c4408116833711f432a87d5098e19ea014c0291911055631d91092e8e314208bc67b191d00a60278029022e2b8432a902d02aa2c6484482731179055656681551ade16720aacacd0c7a013c5708655005211a433688bd02aa289458a41558c7a013c57086550cda22f4410893b09020b949c88195033623c208bc11701062f742fd93430c765bec0aa834f1fc6324a0c3c4190cbe1e3438341558bf6195431d866d117a5bec234815506ca10646b18388822f045c04183c715c22c6432990890c7222ec45e8fe71fde4fd458a822313e61c844eb82fc822f061c2348117004e3a6c2ce865304ba08ac5228acd0b0635549de88bb117a1dac7f3882127ea26ec58a8159074d08ae12e8187022e009c2ce8e9b08d20644115836508325b5445e88bf1036358c52d83a516bd08ae1158c9284bb061c08b8e9b0ca6009c2ce8ae114da2d342c18e83277a22f445f876b1042206c4dd8bb702b2237cbc38bd6822f11a408b8655044617ec31d96d52df622f40aa83650832358c1e28a5a830f216c08b8655030e088e522801f1605061e08b86650bf6061c111838304560554bc3876b0c7619543369699117a10b4981422b832217ec29c4223830e565a0aacc0b189d045e5708a6d12722f1a014c04f022e088c010815500522c7412e8b18844719943e8811b0446) (q (ReplayFast.packedGroup 6 0x14ac2918023099e5c4c03b89a8805b167419c803902360dc403783111df200b409c81330a3e14246f88e1f1dfe4fac76f402d86723be42ce80390b1214ec02f837100de363c26d86011da200b426a888521da0204083812f06561b9474e91111dbd02066c7802d0a76135444687f5110a43b41a685890236387c0a1805101a6133c04082af05423bfcb89850713523b7c19691dd1e110abe21481cd1d8e077472e42a19a8e0adc15782b51d8e3a74744829505411c162cb8ce88b3b0ce4759450d865e14ac38186c10d7e4f8219cc03906e201bc33283390cca1f441b8806f0072031c02f834d0a1a07349218540818f0b340818535018e02b22a0c5891676051c0a4810707c90da608383688a1b00e41b8806f0cca1f441a68730871f194c4f6433992a21f42159c495072a0c9ca36424f8e821e244da403986e201bc24a8039049e17cc2fa80a7236a164c39f8b9f0a81093e01c902d1df21804759835b06e201bc24a805f16b2029c0e6859d1cb900e61b8806f092a199412785f30f2e164c32f8667173e1f4413e8d01056612cc2348593173e199c32f849506e20e3cac684db0ef20e544da878909a2068ca098d311a7634cc6948e3127da00e2159c6650fa2093c1b8806f222a17d41cd80a6849f19943e882b3014e194c816805f06e201bc234873d09665b1c1278365136214343828339281633c469c8d350a364ff2382c1cb052a019ca29450d8c761434883424f839a1c14127859d082e15da2cec705049e06442ce4769a8d61cba39ec05f05663f8c0e680a7205a1c14127859d03223922127c4a7117622f47f38fef049e4fd4598459d8ca618ec33688bf103622f47f7859d2e8e237c53542b386e201bc24a864b0cca164c32f87d10e7a12cc3008b9f2d123aec6808e7d1dde0acc26d80391d951cf61b8806f0e6344541cdd58d0736565a38dc7e72b3d1c16329863b0f4a19b445d88bd1fce3fbc38293f50e36064457b471b8e2a30ca1d9c1dd07651c16ba38bb48ca318f431c8ad4831313a40c4956b2b6115e6585902515a9159684b91fa856f0acc15b8e891b1e04e4a1544f19b6a35947c943c7878e358c51e43c79ac632ba1d8c4630c7a089219cc36508d2429cbbe42458926086412280ec80bf017c1b8960b00dd09168c683390e8226ba121c3950b2a1c1202fc665078e171c1b8806f09264924085810d0aca0c94121847107624c74a08956300be1f42121d24906e201bc2b2832b04860424332858f01065c8408680ef078e171c2498219048a19441ad424589660d2412284f11a0a4a4c6f145658cca090c1b8806f249204242c780832e423a92181d563230d090e33282430fa109161818ac88487461c1e385c706e201bc249821904864924085810d064a0912121c37100de49240848242876f051c2b28140848b11a499181652ac5090e1b8806f249204348168243021611a41e385c70926086433284b51fc60fbc85892572ac60edc472833b048a021c991876b0ef60e6447691490672340479985792d8a5a1c5ae877f26a51c163dc8769072914366b18b68878f0dc403797bb078e029c1b8806f0a1a042c08686012b2e199c382433b867654b4a3f470582ea008a286d2810a190c0e520830315e11b9626d90cb0ae64234299868f0e5d1b861a582c708de4f3a30ac0750a01177e16691748a1b14341b897bb00dd143630a837100de029c332802114660094249853b2e621f44776850d0be6199a286c661049233dc77c80010bbe3b7c370850c8c2b0dc403780a70cca1f4430a46678b2656ca286c5190a1a146c77f8ed11b1e436c8c093d68c2b1984249918d0bf633da18dc63b0e0217d4329878308021eac47088e311d621644328fef11420c6c97586690e8e10bc3da45f18bea0e322ebc6e5149d01be111806300de013c8168aeb09062b5c4a985d6832b194c574972d08ce06522f2d3f5033e3f9c45d92d32dde185433387d88baf17d431d84e6894f5cc4969419388d2129a037c06300de088c02781928b3b5d1c5e54193827a18ec4c2819306ca11a445e84191ac63fbc2ce808310b60d9423488bd0832358c5ab459d87120d9431d91370ed65b9c5e841938b8e07345f881930b33100c2bbce5d1c9612cc7244195a05a2b1a037c0630446013c0378195098e2cda272c5f5024d131e23d8704832b248c04181950c76212c4c28b53117a119c4108fef044a089c3da89c10f65079e57393f5165906567ef808280df018c3298223009e40b4037819508f6116c250887710f23f9c7f7824f042a508411e847b08b6128443c88210c765bd45118155159506563298ad315ce251c584863b145225141c6971d140e2cd2037c63b109601ba0bccb092e3a160c2be8a4b2f262cd209ec63b109501be4c288bd118e3fbc44090c52e8e2f32031c223009e018c0bc813d1d360d3c8b88c050caa065429d806f0afa1c8435d902d15b1065660285751d36046c0ca84c7145e0e3209ec04f00c605e4602865503ce14ec2728733014e15f484488bd1fde44f4390976709163b945bd9059027a4d7a272c53b0caa01bc89e8b0e83cf013c111806302f230140f3841f08d215dc63c863b0b321394057935f175515de63e85770c76107c23484e5175d079e027806302f2079c6024577a686029a0f3c575032a31f426381e689cb118c15f8483042a) (ReplayFast.packedGroup 6 0x22f47f38fef00be4e64b73876b297a180c05393f50cd5017e32a863b0cda22f445d8fe7005a0604234841f2b5a0d9402f848127ea0b94053818d2b05017e7f7882116e6349c805827300bd0936012802d0302049c122841f049a097432980a70c0652f43b594610de509769cc86f2849b009431d802d024e091420f8b4b1e8a20847f78d2703ce09cc0c44245805a060431d82450caa19b445e8fef049a20d49cc96e7055a2e8a126c6550cda22f47f7882106e200b40ea89c516ea139c1c3900b090231bc3b58dbf08361fda122cbcd16a6283c9cc41e7a0165b9c5a54127a05a041c0168127048a079c3cb8f431b8e11f432a85f308b6128443b88791fce3fbc11f80ef049a296499e8a62849b03a42c9863b09b20b3405686250d390916093802d03ce17d4053818108b65a7c21b95971751079e09385f30932009401687970302164c9e98bbb048905b63b594bc824f116c093863b22b200945348413094621fc684973c824f049c0b680a7093200b46e380250cca03a40c487d11be105b632981270932041c012863b0cda22f44638fef1102128c1f78bbb103e5d8438b876b0b0600b41b2933500f6009440496f7015e03bc0c485df02da0ea401f928900465444b704189876a3c6c5e74107a05a079c2f98189005a041c20d841f07de093432a81810412063412e82770a72371c55c4277805a0604104818d0c76265c666425d88b63a1a126c189005a041c20f8025049a2f345a98a291b8e2fda126c1e70be600b4012810707de06040c48593048b128c43c8fef2ec21dac8f88f0717fd079e0c4802d020e107c33281e6848715fc30e41e78c06347a0cad3f5105a22b46ae4189805a041c20f841b07de00943cb80a70ca60624816819503ce18ec33688bb1fce4fd46df41e78ca635da0cac63b0cda231c440950d179a5af453941898c76029c1c7866d1176231c7f38881094630bc9fa8bbc82f31a7445e412f86ca4cd4044816c820f00b4804860f0059022610e8c8a804b5eec924802d011244043318493079e042c0b680250366041c0bc4025804a0224880802d021605b433294eb0cc6124c1e7812f28d647b41d4899f0eba0652097d4cd00590226012802d0cca0224238978124921f441224089a49200b41218665004a53ac0c481e70926042c086816d2a1e0de4044824d025e03a4168424d8cc614fc62b93092152224a044c3990111090e01681892492042c086825c83cf0d940d8841b266a48ac108810b02d906260168d51005a5334332802529d600b4924810d021605b433184932a2a06241d4899f0eba180c0cac78f06b654ba0c4c665004a53ac0f3946b04fa566c01692492902198c24995150fa21cbc1228195073a06220f3c02d0cca0094a7581790f0a09dc1ca8d56835b2d8c1fe8b64832b1ccc3328c090b1e0d6c7e58e032e9905e67a1824c825f543c30186670499041e30480950419037e7958ab881a7303c60686a716b90096249802d083e41644c1802d2682439c24980a708d2416410c83110cc60f5c924918701de0ccc192832b0c2a50d44d7946b2b361ba436a872f04620094329802d083e075433280d31812163c31d8eb91dca3a44ba688152ded034e0058009005a107c06f80d316d2136440140df8af6025461a40d38c7a194c33788bd08ce3fbc13987b280bf02e4518402d805a0dc4037866505ce00b41b8806f00720d2c04082c7092a027c01097211156017c1a286990e7e523202fc0df01a6020402f86510cde22ec4638fe71102079c08393f52a1a2bda06fc02101a6020459f83a72112231c440950d15fd034e016803906e201bc71080810c760d2c237805f013e0084b9088ab0cde22ec45e8fe71fde034c0ca93f515a25d9c59740d3a0be2b6201cc08106e201bc016866501a600e4811972106d900e6040802d1d36017c06f80d3205a194c32896ef1176231c7f3888103ce041c9fa803915a2150c52441079bb22b9206fc02d06e201bc1a480d301025c84332938081a700b41b8806f01a6037c811856d1a8d037e040802d1d36017c0698027039a3f7c06f8e5d094e1b6c86f88bb1fce079c21b8f3e81bf15b4069c02d1d360204237837100de0b1c02f84871d320d246c492c1035a3a54adc84a70f7222ec45e80011fce034c9fa905f15a1034e3c18ae4810300b41b8806f0cca0b9c040409f892a53c4237834b013e34bc043408186e201bc33280810fa200b424a94f1010611bc02f8d47010e027c74d8027039a39740c88f3e813f11bc163834b01b2031c370830b1ba60da40114081805a0dc4037849529e2020c163834925823a5406f8d410f721d0488e82430e521dda016c05f005a020c31d80810ca65bbc45e88c71fde220404f810701a619ec0bc40d3805a020c31d805f01025bbc45e8fef11763f9c04f93f501a610641d18107805a020c31d805f01025bbc45e8fef0e6619942bc8721053a00b4041863b00be0204b7788bd1fde027c45d85f51fce4fd4069836506e201bc234841912a20f1a069cb2f267a2c1a04fcae9267a2b7a040c08300420fb459f8b0f0caa44f2028c87f11425bba01cc47d09022cb2016c37100de00e4063802d0be601443828b3a80a300e42c4802d0be61674028812f013d014619c8d8f005a17cc01c837100de16742c480c7023614ec70f814300a2034c26d87051da2))) (q (ReplayFast.packedGroup 6 0x2d5a026c4e30b824ac4026402b805609cc08590e7014e19942c78c0902fe086413986630216492424b810d28ba02a4332858f1812461c027951503ee167c7748e3306fa3ae2086c02b230e06a4139810b222603a4a6680250cca0f5c2c78c09021a06cc04a8daa83671ccc656410da492125c10c954509620ccc192912f286900ae24b866304e600ac500810d0057183c33180250cca00ac2a8864d02f6401c1eb9387008e17042de85952b9653aa0d8c37b19b505fe2fa8ee08217042c8c381a90cc6125c7a39249299a439c13981af0432009430a860f04ee18bc0bf83d7229258c417594351faa1da20bfc59502fe13a42e095d521220adca88410b84e6198c24b81af004a042c0d99248835f4e1c4c694d08217009408582af0af6199426d860f0dea355ca4395e927c1042e085810d855e009423a8273230e125c10c8f0d2a85042e157802508ea125c0859187043206c40d78f0d28d611448a382cd05220e2c1cf410b804a09cc05382af0c76194c2f992490cd2042c08688bb052222a48c3877f0c9606340d8839f0bb251ac2748591228e170a15bc03b0a4d00ae01284750cca1f4401542b58362575a157c56d231909de32586350a6a0c720d9c2770c06164c33081b30bd201c4089958d0a6a0284848963084ef180c2c98661036617a424990d100e2042c13b42ad8c76194c4148a5c8543160c556429dac060544847427785225652139d187249204041cf809104e61854bdd94cd0c1e073c62b4273a73e041408082910366180c3f9425da5b221aa115c409281d079e4a080a68387128cb918878832b11e4658417d8bea0fdc39a416daf76013a0b4c7832635041e0be8095042103fe83f91910a4d017e063854080535d9c39085c8804b017c1b8802500c6013c014863b2dde22f47f7838906e20094031816900520dc4012804f17a100a61b8802500c617d4014405f9aa200b2014c63b005a35441b8802500c6194c33688c7110222f4410802909060b9445d805f005a075407f848306e200b40ea8b7908ce055207fc94d0859017e1b8802500c617d431d8371005a107c2349113004a00a4241818100c6194c33682e5117606340cf8fe700be03fc51f844506ca598425a8139062e08ac668405f86e2009403186530cda22f47f7802909065a2c01684692226075402f92e50ed65b9c52c890909cd017e24182e5033e5a2c02f890f09cd017e24182e52d16067c52f40518bea5a2a012c051005a00946a88b57005a05b4443841b020e18f46a8805f00a2009451481c303ce22f40ca41c3977e104cbd34195adde30120b6c10700be1264028802517765e9a083c051020d017e028802d004a017c9a08bf882d318f481d96ee829b2d2c8898bcc822f23cc47e8fe7104a0972069c82102a9014631d802d01a6106c0c081691aa211f408b8051200a21e47f786a30be61b5ca5e40518c7605345bd8b5d00a254320a6c63b08b611f432a8371005a06040ea814d0cda17cca5e876b0f6605b413988f2829b18ec22d88bb117a3f9c41082770ce5034e0b4847d038605a41b8802d00be354422d847d022e4d0432a81d50c76053406981950ce617cc0b682772dde2dea13bc47d0caa055449441958caa034c336863d16e606545bd40d3918e2204a8680d282d3045c016805f1aa24d0432a863b02d219bc33685f304ee5bbc5d342778af621746a44169805a017c9a081690836123426686650fa200b40c08c0f0e02568c77f4169822e00b402f8d51268219540b4824d0c7a1334337866d0af617cc514885d2dde3372126cb990bca2e9a08bc371005a35440c081d50c06221c126811684e70554a4e416d805a0604410882710f223fcb5a976107de05b2126c45b08fa195431d814d0ce6195423e85932e5a19ec43b88791fde2084bb081550ed647c45d44117805a017c6a893410302045c232974711e623f44128371005a4d0431d86551fce07545d2824d04bb055411e424d890233320aacfe7042a08fc1298154822f19545ba84672e5a045a0b4cc670bca31ca0a6cfe71a45045eacb8c6e81ff084410385f32d6502f620d81168167231c4408f4080b310dc31e847d0caa401449e887710f23f9c4108673047e5b9402c814d017a02cc0b480ff0ffa202a122c54d118d049e32a866d117a08542338a2309cd017e816802d0302049c02f824504ba029c13b841f0be652f43b58025049a09cc32a863b2dce23f4450866f0be6299413ec57b10ba302213bc5392b2e2ae2139c02d14aa28a46e38a7484bb17d402f424d952a0916816802d0302017c2f98127048a093432a825d083e52f43b585f5014e00b441a94611b8e2ea212ec6550be62e942a29397134e336a126c245005a060402f85f3024e00945fc841f297a1daca308b56848b00b402f812718e2107c2f9802d030252f43b585f5014e2de48058d6f11fa31dc4128386820f00945e8401f8caa007a02fd02d00be049c0838025048a09341b8802d030211a420f95ad06ca18ec32a866d117a3fbc0ea97470c76296454789090902139a126c63b0caa19b445e8fef10420dc401681d514c2244c06f900b09ce1dac24087f708362ac2122c02d0c7629545358a731452107c53a81e7117a342433641e79fde1fdc3b581e680bf40b40938107004a09141268655005a0604234841f2b5a0d9431d866d1176) (q (ReplayFast.packedGroup 6 0xade19d9368855f00842ba428788fe1312141c46d13a90a0632e83b884fb5c8402140bd9abe02f213cc0d10dc109de0418650848711b431542358ade54c20d5c46b09a505fe32a88e682f318ec021416384463232040c1d5010101be1b8806e80c70dc4031408383aa020a06fc64d0a9502ce225828680b3115418a402b8ee6013a00ec17f0caa02cc00e9113004a00ac26e899916e100ae0bf865501660074889802b01be009462f906f11fa228402c40df8c7a18e45bb402b805619540d5863d0c96123c26d860f0af619bc45e88211fde037a015c163035618f4325802b016629ac6b784db091e183c053857b0ca619bc44a817882ff02cc0bf41ab816600748898b78816708d405981ab0c1e195413e971c846b02cc0d586550fde00940b18cbf24d63102115c5232eb614aa0d5c1ab0166007c00e9113004a29749358a5683575d1c47d87e90e4600740b191130f2a4bdc8898b6882c7025c307810b8b12136c28640df939a1a72059c02b0166042c0b18653014e4efc6b780de82c731ac06f81ab2e39042e00e9113021502ce00e802b004a183c88980b324d62d24514892f177d013613c915b25420132059cb4f125e02ca018c6b727924d3c8ad9650803b00ac0128163003a08ac6378bcd18ba18e432a8031152215fc0864031803a08ac01882350bea09dc6394235803a00941158c5d26de23f4450802b179a19540b18c6f0c724caa115c163003a08ac121802b0469090e121822b003a058c00f8ab8848708ac00e816300562fdc53980bb048508ae00e81630062199411582810e6612aa140c5f504ee3372115c03104ee00940158163003a0a0431d822b12b50a0631d8bf7196e195442242359d62268430e8655017629ca115c6530caa2fea00ec28304560a0432a801d0c720abc11a847d15e90abe00e82ae850700740b18c76846b19bc2bf8a9484570a0400e80312f06009422d847d0caa24a47f3817b239619cc0c6822b18c617942fa8c5b046a05741f783e701160d42140c01d02fd09de0bd927d0456472c27180c31441070e23c9644803b070c14081c3005600945f3933d11fe220400e8bc0845705ec30185930462472c1058209087e030c045801a8387070c0b1803100560094115847d22ca1dacade422b8c762f948b2876b22f20fc45f741c3806200ac0bd822b04ee301432a81c284ef08ac13b82818c7225da0fbc65303ed070e23e933d038623f42f9838284ef0094015822b17ce091632986390afa20a2115c1630056009411589eb180108ae0b1802b004a1b7422b863b0bea45620fbc5f52a01070e99e872711e64b8c7f383ef0789058e01581630386283c4fe41c3806205ecacb81c30caa058c05382450bea5aa20b3c81102cd070e015802517ce06ce20481c283633424b8e41639ab600c60b1863d006200ac50781b31a9219bc45e8821036106ce018802b141e058c31e8025197206ac4b3866e835715ec247419b8c1e083a0b1c0311749037e5148a74806300c406f847d0caa03bc4b0415d8356285a06fc0df005600945f39635004a00acb198be681bf042c32a803101de3ffa018c02b006205740cd8eb1141e2e9431e866f117a208406f938d02c6240c637419b82ba00ac018802503ee06cc23e8437033507de012810b14ca2ea45c984552d3d066e55f8a95246e35a20b1c025197105760188163033631c40158a0f02b9066e5d281638062058c0cd847d0caa116431e90cd127a17d40ac9597014d066e015802502fe18f453b822b17cd058e08589db14c905766358aba821b240433740b3969e2f245148be480630574086863d01661954018802502c6066c6378c5d0afa422422f88bd104208940ac85f518e645e42a38715031a25d20cdc6550fde17d466e91791996009431e86551a9219bc38a88bd031a20841d8815912e9058e0ae85f3125e04320aec10d0c7a02cc32a866d117a3fbc018802502ba410c62e415d821a18f40cd80b2821b00c45d240b3806200ac5fc403180620434059816303ee05742f985f518fa025c2c4887083ef02cc086803107ea058e32a867b10fe22848448ba90cf621dc7f38673031a17cc2fa8baf0b26197c04b82830032087413b91790ab23872018c10d01660a040fb803102bb116423e8655217e01668448c76806318f4188847d0caa046c0ea8059036e19ec49e887710f2058c0ae8fe7104219cc11f96c1143a00c20fbc655004a07dc5bb8245211107de32a867b10fe22848448b910caa19ec43f88a1211221e443e87e910c2214443b847d042a1e542fa8bab22f2197c0fb8b9a850302cc4a78280855f00946304281821a2de4140867a8507025c26d85892b2e148c27a8290821b0434085802b03650436059894f021905fe0158bd0821b00ac086847916a245e4b52410d805600945a78455094221e47f7838881670a0c059810d0c7a09143ca8670821b1a8c059c02b021a2f3c2be80b30ce1043608681b700562ffa086c025005604340bf428385061a8c31e82af08fa4014122887b0ce243f42bd809709b6183c197852b0df610243d6876b234e26aa157c02517250a0e085860f125d09ce307889e83ef102422a835f10de0af40fb87390ea21d4c16c82d70f3a0b720fbc4951c8e0d1c3bf8283274d06ce5ff81b717a105fe5e48be5036e2d3a086c02b16aa1bdc629410b8056) (ReplayFast.packedGroup 6 0x5cc58d817300de00840fb811b1d3626544a08ae283ef05cc03780210c7607dc74d80f9069e0364593936f0eea23cc47e8fe711422bac07c8655090608f4337866d047e06342bd85f301de0514113865f25de2b5c27f86b4844f217456c41f792822b3c571893f0be105ce889802102e607dc111420da6de1dd450c41738c7600840b9820d0b061fb45ab420d804205cc00b863b004e029c32984670b0619bc45e88211fde089480581590ed6250431d894517ce5e1c31d894517820c6c5f84173802e299431d8017004e029c329846702e60cdc33788bd10423fbc112900b02b21dac0fb8a6f2f0e29c418d8a6883ef005c0f3c02703cd05ce00b891f0be1008601086630a2607dc00e80250db20084027817315ae084c586810b2e8e0afc47992bd16864e945984173841a007456b93bf149d008600e817903ee120c31d824502e6089c0108ad726865cc42eb8d0e848b0074117c025164d089e00e870b02e5083600e8b0c83ef007458d417da68603e20bcc01d15d505ce00e8941168504f609e8a6e816702cc2f1416d8b1e1ca4369415580ce072a0a5d15b254208ba093c39f048d042e0b68017021605f4598410b8b8e461c30a9249020203e40dd83ad16760eaa081d691087a4de406b817281f3005c041802101f2195408182af005a266459441038106005c016810b002e00b407c865501062504b9681030db1042e4a08b24820717d4609890a81f3005c07c808300422bb43298ae9005a266457140f9af76040c49080170106012c01088ab01f226641574103802e00b40108083024e5eec04180170096042c00b80830096008422a8179115609f44b58102824f2ba4576824515c5042e59a824505ad040e4cc8b1881f7250458e40f9802e020c13e8021115609dc414404b80de013c5714029917a208445d8fe70ce611f422c86550c7a00a40aa402b93b22f6a00bc14b0096007400b82c7069600ac23581ab25863a3c3b38487062e222407c80fb0cbe18241278de5291a0b643dc81030bd6288406889e881f7195431e846720be5cb445e96ef198103e60a5845f003a005c0158767062e11ac163834b11123a3c31e860f13d202bc113882711fe410a025c01d002e00ac3b3877317ce007400b802b0ece0c5c23582c7069622243b98e8f258606ac30789e901a203145f8804b02fa3012025c4870cbe093c510869f0d9d00ae33287d1002e3c5400e402988be22f4a1388c6802f00a401586550296007400b834f09160c5c82c84672e5a32fa00bc029044600ac241814b012e18f40ea80170096018a00bc223002e17cc2fa8cb909061164250893d10ee05647f38673031a331410691790845005e2418655002d012e2fa8126802f005c65c402b80520074015804b069e122c82c8be6809700a400e802b17f2088c00e802b0096018c5f3404b88f625a40a54029829600a400e804b01f20d3c0d5831701f633446208775050a1c047578ea9232e3a2a07dc65508be5cb207cc0290096120c32a814b08be025c31e82130c1e042c0fb8d490cde343c45d88bd118203ec07c882110c21fa45088cdb18765bb4b1382c307be1034826836106260dcc43741f78c1e025c08584830296117c1b8863d03ee5ed41e1842322f215f4672404b8052052c32a845f003a012c18b972d1941012e014814b06e2012c64d860f012e042c0a5847d2f6a0f0c21191790afa328a025c45f0c7a17d48ac8c9a8053007416e804b012e183c0858bff02962f04380802880970d3c235848b096a06ac04b9249230e5e0408081cf073e18540fe852701a2137c02542dd85ba2fe40a582e705ba2f741b8863d08f6581443c88212dda0564501842322f23012173c14b0c7a0b74b7788c7110258cc5fc42dd86e24924a668101020a0b720fbc47b03ed0b76148842314050ae6211821084db0e7c688425d8f7217aa069c0d310f1080e307889a82970b7400e846b069e052c136934301aa357c1168883028205ac245895d04064bfc81b807117e6377c4f795bf0611052e00e82dd03560b9c0a5857d04ba4dbc39088fb0fd24bdc5b1425d829618e4173835f07ee09743ba936f25f223cc47c815910ca211c87e82b916d1097617383f706be052c31c853b06e2097400e82dd035611ac1a78b7f08c21dd40be872111e62e241d090e704be2d3410a8481012e2d7c513886f1b660af4444414b803a0b740d58b9d02960b9c00e82dd08d60d3c1af847f07ee18ec230877526de05f497c88f311f20564432884710c643f49a2825f05722d9c18a80d9042a574418242b988fe1c0414296f905720ef42f9831d80f64c5a18acb4921ce2daa0a5c25d003a0b741a7814b17090b9e16e801d069e122c82c8b9284bb007416e81ab07022e7418e857d0c720c54173801d05ba06ac1c082c7069e09742be848716d22ebc9b787210e02093c47d948d0fd2157a18ec01d05ba0e045d48317869e052e06c814a85cf00741c082e6862b007416e83810ece2e4a16ec01d21320b72187c341197d0b765d282dd2f060c3c332875716ad0c3e00e82e78ee62d5a172cfef13b10b765c982dd05ca139403142e5803a027c3ca97b285bb00740158b5684bb19542fa825d20190b661a5865f264e0b643dc80d1018a28842f542d9812e05020d7c8b3035d04be20d812e85af00841d342d188d226c2166c775061d))))) (q (q (q (ReplayFast.packedGroup 6 0xe6463888111763f9c02893f500710146a868a808043012c00e8025092a53c4016804f003e005c01382c708de19940108029843251b43e894eb2b9e03b2010c01f003a00b400b80251d36012c24a94f1009e00a431d80212dde22fc87e805117da2eec5de85f502d10146012802d002e009c12688bd1fde536480540218ca6352433788bb1fce00845fb8b532bbe29ca027c46f0836022409783650a7a4cd43684029803a009400f802d002e3a6c329804b042e3f7c811863b1a9219bc45d8fe717f200869fa8ccc803b013c0108051003a0654348401d8096013c010801d0c7600a4028801701f208bc03181092456031c4a5946303760eb408683e5130a22f44108fef103e5d84ba387170ed62dc47e981590d79018e31d8be708fa5bd40314051805203e402580c7009e125406c834b058e0144084922b00de15ec0a28b3b037655d2037c021092a0424915806f058e0d2c19e80732ab604241a580f907a2360c20885891edd01be163834b02120cf4039801702162ca40e2955a80a300a400b8021003a013c5938be703b22e4a014c04f00a2013c010863b1d36194c150866f117a3fbcbb08029118e220446087e909460084150801f0cca01ba014c021003a18ec74d8653009e00a4150866f118e220404080b515c64eec5dc40b5809e008431d8653054219bc45e8fef2ec21dac4108b4f1fa6020e0ac944080533a6c3298021003a18ec027847d2d32116c4e58a5d00520a8433740819d36194c010830f009d01be6ab87392af500760258021003a01bcbdd8be680df008400e80f90512013c23e8690803b01bc00e8021009e08bc1508f5080df013c02580211d36194c0378fdf0106020405a8341164902061a08be480df3a6c7ef804f08fa194c010863b08b65cb44e58aaa80c72c140ec8b7080a3007401080510b063d44593405180422ab2027c021003e32e2025c0210096005c037804f17ce008411180510096005c03780630caa22d2031c017164d012e0288021009e012c04080630f8e29ba031c65500960144010822300c603dc4094063809600840408aac80970084111805100c6012c00e84c71d35018e01080510446018c74d8933168e088a031c655004a00745828919148d0146010801f00a2005c0378cb880a30084111804f003e01440408be313262aa2028c021009e007c5fc806301ea18f4010822300a2007c55d40638042007c0318e9b003a2c8a07ac0f5003e2e94010804f1fbe04f207ac021009e088c07a801f1d36352496988bb1fce2aeca748bf88073543453440218042007c33289b30efe53ac010936f081e23fc440898b003e128c5fc4021807206cc0104039802e079c9b788ff110258cc00e8021966e007e010801f002e03e41a697bb268603ec23580d9013e05e401c863b164e05f482f8b4f13222e320bec82b17ce5d8c6584179891607dc3a08296821b009466240fb804a007c01c80212f76005c1178be71816318201cc01f01f200849a197bb002e00e4af5820c807325043958b42803f0084245801f004e00e433180fb1b121d9ca78947706060de207dc01f0072198c235848b0866008407d801f004e029c32982a108d60d2431d866f117a417c5c94039803e008408687670071043607d82a1003e009c053810d0bee19c446087e9117a020c0108fdf02f1043607d82a1003e009c0538021021a05f459380fb0542008400f8349004e122c3328fdf12ba42142c785f503523b843a087b903fa08140008e511c0a174c8fd8ed282fb008407d801f0542009c05386530c7619bc45e88c10fd205e61a4846b0916417c0d48b610e724132086c027014e0d242358a6f148e17949698aa7117a19e482f82ac803f007c01280fb02f20914041810d18c24efc5c94179804a03ec556401f81f605e40128c61003e2f9a0bcc025054206c4546413d803a00945828a47003e2b8a086d2490c9e246c8c340fb821a03ec09e410d83ce04f4086801d1282029c1418ad7003a1dd4a308b0c827b043409e81e7044d04360be81e7044e160c086865502f1043631d810c844f00745274225883a59a412a8d6703ef0b1c1a4846b20e634bc6e541a9858e0d242d740f5804a00745828b2515c6433c523402180420754041806f01ea4d0c0d4804f04462e4c08d85fb17ce27e41c641a983ee06a4010808301ea4d0c0ea806f044a461c9248baf0b5a06f44d9877f286a0bac464422583ee008404180f5268608364c58b5683ef57ac01041a981ea00840419343299217dc1068b6881eb008407a804f01f603d4010804f027b020c4a080a7048657ac53240f58352088c01081d500de020c31d813d03ee17ec2c188f70ce22f2446088bf1d361fa440d86532c4e03d4112949302b2531c5dc42258bf6160c33888bd1042260431d8b4f1dba1aec9de82251a4e1c7438c876d02be056c058887281eb01f407a8bc283ef17ecb45413d94de04f460588c4835300840bec17d01f7160c07d417da6de23f445096d514ed03ee461936e8043008407d804f06e205f40d4810b0b5a2d0a0d4c0fb009e079c010417d81f6013c1b8802108d6122c00b94cd02e7461c0d486631e8e492410c87dd07b2114412089fb056903ee010817303ee05f4013822701f6088a113c02103ee05f401380a70ca605cc037863b044e26542c1882915c5089e0be8a4e83ef) (q (ReplayFast.packedGroup 6 0x2b0219bc017192d0cb600b8ba0863b005c65a431b802e333a18ac01719010c4e00b8cea861f005c6714303802e2d6a17fc01718050b9e00b8bf485bb005c5f542d9802e2ff216bc01718c90b0e00b8cc28583005c55742b9802e2caa15ac01719910abe00b8cbc855b005c59942a9802e2b6a152c017152d0a8600b8c6c8533005c5ea4297802e31fa147c01718e90a0e00b8b0084fb005c6254277802e30b2138c017184109ae00b8c1484bb005c5e24255802e30da127c017187d093600b8b7c848f005c5d64245802e2e5a121c01714cd090600b8b6c847f005c6224231802e2a22117c0171761089e00b8cd68447005c562420d802e294a0fbc0171949079e00b8b8a83b3005c65541c5802e32a20e1c017193d070600b8b44836b005c60341b3802e331a059c0b31c8d06c630585c0835f19342fe41a19f5a0aa47af41998a4a19fc29341958dc60bfa0bec0a1025a583a0bcc2c72c5e41420b4c7291425059e324901500b500763c6801c829b1e24a9f41458c0a19643fc413d815a2cea095c65d20564bb425f41299eb236c41558f74822f005c624410b8c924d1a081c01701f2338207dc01702fe116c87d887704a6070465580170cae116c74390fb033a21dc43c885f1fce235ca1040f981f603e4081810b208a005c8178b5a821b005ca5b95e28217005c5f583f5172d04267278917000103ee07d80f90206005c2048109208623fc44090fb180d042600b800316fa2d6c085847d0b120422085c09708fa052406c8109a93e069207cc58d01f1040ebdd875681f7331400b80fb18ca2e5c081868d17d5040e0ea865701e2034a07dcb9301f6040c96b84eb0c1a4924080813505220ae2081c65d100103ee07c858b17ce190c22d81d508fa195c069811708265d9c61340f98cb62002069c47d0c86116487d8e8701a621da06fc58d227d020601680a7273e02049ce40c78f720264268405b804e00b405386070cb219249bb817b0b2649f406f84f90bcd009e84c802d014e1f44bc0801700b6031c00b802700b62abc54b8a7908fa1dd440340f3802e2d02078c017119632f42068c3e818f005c55784091579022632f825c80c710ec1ba4059802e058c6528c970c7e156a023c01700b500d600b8701186d00b681680f90cea00b407c865b136d00b601a8cb9005a2f9c23e8839197d00b607c8611005a4b5c1eb8177012a0ae201ac0350cea03e201ac03501f2192432d817b0c1a42641189387227e114c057857b008e018c204877501e201640448479018e407c31f87f9179d0226204808917950166204865700b103c60788a71038629aa078c77508fa03c480688671fde1fe4ba690dc81e31dd42048807151d018e07c80470cb600d49c380af0462114c84c860d005a0c4410f877500c605345f689890e4649acac8835f07ee1e0c86c8435058223cc47c88fb10ca218c3f483c1077e4d140d081992c860a3c135871e80c7333480688671fde1fe4837863f19b5011e07c9387213218340bd802d0b8e2634b5694a507ae45cc280804718ae17043af938480b34f0c743887d031a2014094403581f24b5c324802d043e075402c80f102f6183484c9387200602bc1ad814b00c61024230803501122f3cb2b8bb481e303e4078860d200503c602c80f908c200b4306909906b6018c078926b187503c6607965718dd018e1188441270e0574246964100c61ee46a04035842a195c23e8feb27863a1c7398e2f01e603c443b819704a600d40b3405981f24b5c84c80fb020629ac204877521b21c8c6fb937b00b1040e07c909901f640bc23e84090eea29ec4868701203221ecba690fd0c1a4c1403140fb952249ac54140f9a22601ba063c461093a407c30c82f680df005c3e8805b158900b601680c700de4df4644406f818e19d4063806f018e4df401680f901f6116c0148be681f7031c9be802d197103e6063937d005a2ab2063c017005a031c0b180f51549031e0639249230e03e46fc935f12f21dc207cc017018e125c331802d155e09c4632936d035e330a07ac0170531031e889802d205a005c65e801708b62abc0148bea816b487c1248081887a51f2016c371005a4924331849704e24e1c0d7877080df125c32e8a0080d3005c48a402d80d218349c380af005a4264037865b081202045e380898e4637dc86c4081815e1fe4204846108f6440c0d288790c7e214499d8bce80df01bc016847d0cae01a4324846102f618349c3913f015e15ec250887710fa3f9c402823d063a04aa037c06f005a29b423d9645213229aa037c0690cb600b4306909908fa40643fc974c80d3005c01694b7002e12643e8805b2c8a069454b863f1ce22b02031d387046205ec0ae8843036a082403482a48097005c07b8ca8805b00b433a804b213231449358c1a809700b433a8bf9005a19d402580f7005a196c84c938722c60d5c39994d51c4a0146391872118dd012e016804b0cea2a72025c02d0cea118484c9387152202bc15f885721b100b600b802d00b6444c3e8402d802e444c55e40298cae5482013c01700b62af2012c01719c1008621e8248803f05c4081401d99f617aa00bc04b003a009424a94f1005a013c00f8017004e0b1c23786650052008201cc9d915650086010804b003a009424a94f1005a013c00f80171d3624cc01c8583118e220425197b31775) (ReplayFast.packedGroup 6 0x2b4322800306e2192c3268009012e07541a5834f018a0844104839f1442106c06940ad8012025c0ea834b069e22dc05680d9018a08241cf8a21148620cc001837101a502b606f80ff04e622dc004809706960d3c001829b0412106c09380ad2dae16fc2cb817f002238e408081d282ff000c1b881d5073e034a056c34f00061f441a5829b08364d4423780970ef249b4056826d073e050c1de850f051902b600880190592074c186896303f602b2093c0030536025c104846f04e600242c98a210b7e0874164926d061a197c8fc40ad810a02b2069c3c502fe009400b838301a60f1a07fc8b7275616f4314862f1eb60d3c00187d10b82002404b829b041203fc936841b045604dc71c812713520ef2115c22b0285002604b834b0012001c06884e30786000c322858d22425032170c3d509710b7e2278a4c85970b2406280ad0a6e37d2160c40f2cd90ace32d8447058e0b2c681929085531dd4152c45b2d6a3a1c1f38878821711c494d810b249213b48c3426788fa578a132c6570e1904d609a924883c74924080849703c61582131d7bb0e110936391846508f20fec814417789d6197432486a902ee258ca1b42318e4218fc39d422d89761baa0f1c34f08d62bec72041a3892e07ec8d094351faa51ac396412f8c8a1b7a029cec32be23af201dc1c5025e078c1a48297007603d402982b9277e444c12240538346014c831403b8346014c1a68349045a08c402384b100fe075420b87011cea360475e826304ca282401d8e0b00d6147428b8e8d1d6e34149438eb4846301fc0ea80470962105c3808e751b023af407a8a090076382c035851d0a2e0b5c7468eb71a0a099c75a422d81ea083416b95eb0499083607a93bf040f49ac12241e3838a04bc0d1834903c60a0c07a827704d61c8c20787752c01078e0e2834904d604bc88993bf048104be0e281e3069a0d2415282310346014c10384b1045a49ac20b82c1025e0832116c23108020db2103c34d03c608c40d1834d26aa103416041e3869a0d24152823103c649ac16041e3869a0d24152846500a6068c10383a90ed608c40f184690a7a0db43d888f911f643f43f487010f4e1d3c3bf87830e7208b2103c34d040e06041064207840e11a41a6823103c611241a482a50346014c29e83a906da1dac38084650f6223e43bd90fd05661e9c736877f045b26d45614207869a078c0ac902d07a1078e1a6834906b904be097853c83470d341a484b3008e0a94391834d0966011c11884870e023bfcac586bf1e09014e1a68349090e014c259804704620d7422481a3269e1b2c9ae8391000e0c94193844483470a94118928904be0fb411682de80a70d240d180532ca60e62029c2e1008e0d240d1934f09624a8471681e305524d3c69e8e2d25424a7c13583731856081cac9832300a50aa6b268e2d253e4d3c12f82a91856517c12042a9a69e34f4b268e2d2542564c1918053277e081c15442e186920d34170835d8e460a92170c1a3069a0b041188349256238b4950929f269e30acac9832305c23edc721837d1f9d0b8669e84b103c6014c103820c83470d3407a81a305bf40b412141a3869a03d41a482a50462068c944825f045b1c8c90688fb10a61fa4170961d015e0ce42b9857b25ed068e07a83490d960d3438b93dd03464d74003823108920f2c22241a3890e11a467788cf045a0d24b5386cb0e2e097c1a68219134610cc9ee93db21ca068c0b2835d089a08c4152824306da118c90688f311f6219442982df086a461ca1a818d0efe10041e0444d889a0a5a22ac70108751136a2f91870cc650d43c78fd50bc207441544445890e268c21990e5068e05948c7444382b228b221dcff1241910deaf580f502c510ce3479584885b1c8c5bb43b38e421c8c5e7432b9a5e0ccc2168433069a0cac1a483b3090e0ccc46884370c2e045a21bc443089a10dc00395bb0876470c67a44379bf610da21dc5c52b590ece199832b069a113410e8219090e0ecc216904907c510b625993f0876710cc2138433069a0cac1a4842d0432086ca6e821d1fda34c46788d2b07663482216c21d04323fb4213842c886734bc10d821d069a0d2467f802300da10cc259843b008e08c41528723089110ee31686271ad510de6798f3d19e910ce10d821d09b2066a216ccf3253e33d21f6c2a5058249ac11843e78c264c0a0f1c1e309663aaa1cbc3990e66046c2c791391dc900ee01e803b2e55052e1cb814a83c73afc6c581e31c6d0f962a792b32c210d0607a834087bf0a0c0c8825c85131254163828901aa11cc0bc948c877311bc228932300aa03441dc43d181ea28b412143c7848e527c41b43c585b20bfca4f8721002e409a1e1c0d12dc50efe3878206850b070c142831a801b183c2e0800d04050ef613e824104ba09542e8824e877310fc50d401b83f2006a1dac45b20510ec677785cf1dad0eae7458d7f2d8a0a9c68086c51ce50d5e0b181c306a228ec1ab4017802e52da1d3c0171415000e00b80028747005ca534043802e010a1d0c017282d0e7600b965e8733005ca1e438f802e537a1c6c01728890e2e00b90708713005c93b4387802e52121c1c01729890dee00b947286f3005c5774373802e2c421b6c017156d0da600b8aa486c3005c62c4357802e2f821a8c017163d0d0600b8abc8677005c6734339802e))) (q (ReplayFast.packedGroup 6 0x580c35082511b4905be1638009060a0c1c06c92a503f634bca4691f71a261b240b7943e81230b1c0d58009012108c60238d4b044504d624584b30755033608b81b304c20a5a04fc09f092a09e4a7889a5124a1cfc1a282c7001211bc165824d026a097c066826317522e945b48b9d08b611e4118426384be033413c849529e226941638009067a027c23782cb049a01cc915813504f6098c66d427b84f21254a7889a50012027c237892502f202bcaaa426388ce0024237863720be53f212fc279092a53c44d28009013e11bc4928179015e097caaa833a84bf09e424a94f1134a027c492873f068a08ba126cd2f0771091e23389df0939090e22d8465051d08b68c3806d2491081e02581b483c70cdc1fb8162815702ac22841c5853224845bc40bf85ba248412240bb817e02ec49082fe82cb075410f81610c3d0576240821510de0af4b04412d8eea3aec2d88ec28123557c048812d1b0d022e8ca8da48037022c00d40cd8f9e0332082cf031f321d1c7c440cda56e121c1a6822d00630d3401887cf1d6500c61a680cd097a033401892c1090e0d34842895107a659c4103810502ca38b40e28da2819b00c44a8834d0f7205741e9841d1b4a078c0668207820a081c5bc415d869a3a7c121834d090e0fbc25a8441026a12f401887b914560cfc1f0815d05220efa121c951046b08d4207840d050508d613b8417057107f616e825d08160de2018d4c30061073eaf88eae838b57c428b851f125e17041cc844282cb13c494f91288063073c0b2841d12a20d342468031095e07140f1c21f020a078c15c926b06e5078eaf582d70e021c8c75495891d5500c60e7821f02ca10744a8834d0d164b0408280312bd60b5c39193632bd23e5a018c04305720dcc018966e839f530c0e789d112a2090410392c116f1073e0b28951069a123425780cd0482081c5bc81c5858e04d469780871f8648441b587e5067d03361a680cd26860bec1cc8733052e06cc3a6811682cb0d3425e8e8f02ca1f3c14b926b022d068e38081838eea1034029417184c226720b2c34d097a1f3c4a881b282af57ac1bc41438e461c846084135891a4c1a094c26b048228a411f410584d60a0c12095cd04ed02fe0828339017e090a082c0bb016e091a05cc0b901762de207dc03d004a03ec23d8105037204a2082c22f205a041207dc10501f65eec1b0813503ce055cbc9835103ee18fc1268183066d04d6bdd80fb06c206e4bdd80fb06c2041401e837b046a0e24bd3412981f60a5a082c03d2f7603ec09a814302520dcc1b0828f05ae11eca4d8b7902e20e64399810482875e0409ac13502531c8c01e97bb01f6355c1758128826b04d401e80fb123a0b5c14780f916f20e4c1b9413581f600f41cc87330253000c114410580063aaa081c7e12f02040a07dc009007a552a071c589073101563ba8f94807b00f408b40418012416a01ed249230e5eec331848900aa000c01e804d008211ac0f184b50c2a03eca1a856b07aa109c0e7809717be038a07dc48900aa000c331918724920134020803d2f76471c26b80e304fe00fcb62404da1461ffc3e64041808200f402a8003249204048c3804d0376232459d83990251013602080550006041407d8d3f0541010602080550006461c92497bb095e10e49fc8e41084e073c04b81fd009a364a020c05500065e9413186ea807b5eec01e92ab05d603b201ec0550006461cbdd8663091200f44d1843305d64d3ca679435008250542d44041a492461c25784391c821e3a01ec0550006492408084890cc63d1c8c397bb043211ac72084b527f250540a181bb075a0f541e4826f0f9a0bbc02e8d9303f6145409a8041007a48b20a1d7bb0cc6109c18b81a280ab122433180fb052e002402a8701282a3aa202ad7bb00aa03ec14b800903c6073ca9240e380125d546c9405588d2492408091872f76198c7f1941108320b44004827b15ba038c169927323661c1c389805505463f041cc8710824749ac13840fb924208bc09180fb044d048ebdd81c5249203bcb2c8859050e045a07dc0fb020b5eec0e240fba04a23ec429872305aa0864773825f249203ec00180e3022e10640b282d12366048a07dd4cd038249248c38fe32f4a06cc21c840f1d3d01567d280551f6a1d2c7d940559f4a01543a48fb080ab1d1c7d2400980120864419800306960d3c92484970202041402a8143022d0026419800906960d3c16a811b051a3f7c0128017022e0e740da867b10f23fbc0e0822f0822402c3ac80fa851b010c012828d0822045a146c01708b6126c43c8fef13b20cea0a1c0e315ba09ec3e880ed238e050c26b828c85cb471c26b42738c463ce20d0c1a11e6109b620a8c94845711bc2b441e98b2647e20bfc429002a10aa0bdc6a51f41050e3ff9221028504de1728878824f07a4729405580aa0bca07fc45b29fd034e390843a815b0e1c0e1848305b1002630780090302000c0bd834f015a03e42c6916a815b00240c0817b069e000c322913f0b1644fc2bd8cdb0e422e9422a8c3a8013025c1088097041202b4322834f00061f4420d80d30c96189431080970696002471c8101026e0c7c06f84e101fe14a427b812723ee1f12093ceed1dfe1d2c78240ffa33e13f429740df8b820cbc7e3852a801302b432280030836192c326800906960d3c510817e81a7) (q (ReplayFast.packedGroup 6 0x79c1f78123157507d601b82050cb61fe400d81f503ee577c66d41f787de081401b801b012e07b405381f50247116423e849b10ee3f9c9fa812283eb196c3fc8ba508fa07c641c8ba883db00dc0fc820503fe070a0f3ca6303b30fac53040a58b0202920e1c6452756196428884ff04e617a200dc03702ce07fc32484a5087e3f64102813b018609cc00d4037806e106c04b820503f2045c04781ff22f2029c0e1878b0f0e42340ec85172baa17020ecc701039f0ec472a41c38212142c8468515097104c60048130806f00dc023c097044500de01b811b0386011c01b8422808f046c1a040378236444c20f800b1c5a0764111811703f207fc02384b303ce0b5c38080371c5e3aa41bf81ce83cf088c0f1c20d022d00de38083ef00f638ec72f8f2905763da428e88491e22145c2858e7b11d20eec7918f250f4e1ae401b928683b3070c08b831b0016107c150926b0639070e24c822301ea108a090d097024106e620482a883572484034412b830a04aa00ec65f003905de0ea869482d705ac0bb40f9893203e200fcd5b003d06a608d8166834b046c02d40c1801203020d1c54901f5053632f814c833b101c1fd8c22832f182c13995948317004c0c54189899645520aec387093e06240ae82ad29360cb20aec35f02b906261bc949b0605057643b815d0381058e7ef8042802f005c0b1418386a600241ac4173808e088a036c06d271104260848f8c82e30b1c235848708a105be762863480b31ccc02c83b31bd503fe6dd80ff1aea375a0b6c4151571055e10881d10085054e08190230d2904c61378c24823317e420a81ee803300640098118824706e40024121a29647ec19e410f81ea06ca086c47d03e104162018b988207040c20b841308022cb2081c26d1b3103fe090811f1ae103f668c8d1c81a3177430d85da818b02bc83c80ba809f53c402740a3a38a00ea04ec4a110ee084c1298643208a21e44108fe726ca0994a99409186b213241ad405983122e3c53a4045808a104420582ae808b093c2038276805f1f3c95b40298f9e064a002c6430cae11f410a845b2a6620e425080ff204e5a4c43b88790e323f9c1298821047a349c0ce8197013a00bc002885f0fbe1f6c01482c50a622134427875b06ee0d8a013c495266d005e1b880a3002e009c1ab81d91c7a0112013c027008b028c0e1837b066e005c1a895eb03ce10243ba846106e255441f8805910f2186443082f7130e12b41b04027a74a028c0e1801706a257ac0f3877503b201141458026808b0cdc1bd835f1cda21b485d402780d20da200bc0a303860dc400b8027208a079a00bc04506c2028c0e184090eea0dc40818017203e190c04881e6808b09c405181c308121dd41b882d504c201141b480c5000653342119374818b0dc405181c3008a0da4086801703ce02440d240458236009c02240a381460d44005812306c1028e0ea83710146078c01d842701a1028e06280a306a1031606295eb03ce048cb3b8360818b0da423080a306a210dc0f38123018a0d82068c37104e21c04af981ec818b09c47ef870127ca07da051c3710076002c20e836102e209c2048c63f1ab607da03cc2dd02ae0c0a022c0f502c657740f3400b808a024408b8079001608c405181b30e023aa4af897988147088c01d84b30692068c16e90350639020e3808052808b024408b80792132002c20e80a3018a39ac05380450076088c06886fb2be2060c04140538eea014a041c24505ba577ca7482c31056208404189ba81a3088c879840d05ba03dc38081151c310116111804501a21c042068f7281a3088c12282dd02c6577c07b870129d20b0c711882b021e208468a92fb1376349c73c917b02b202bcad84045abe207b412282dd02c6577ca7482c310563fbc68a920d1cf201143199750818b08c400581170122121405187bf0446045410391c71a021c0470c40a3822e002c1118231083a1214048807908d60d24163808b01461d043dc80c5044a57242c791390ec503163a082c7069211ac6978841072a1ca436586c702da44e4aa940a3890a06a2045c34908d657dc07e86bf01150246a668091069201e4005848908d605ca048c489022e08c423582f1096a198c92483cf056e04d203cc00b00e303d4111400b801245c4005848b008100360048149028e03149f9400b812e002c01e8231095206ac004846b012203440628071028e028caf88519256a143c28185c1001a07d403c40a3822e364c51381b50366089c989831280e3036406280090232004c03883071a5e4a8a038c0c5023201c409893690012028c08281530d86183c2914153a6d200246c98116820b0414af896cc820b5b348cf84d7020a045c6d987930c1e36b2068c009060a05240a082c9023201c406885891bbd03461848d730d92183c2934091801600f40d58009213211ac0488141167a09fc6e98b3d073a0af4068824104aa0e9c13b825d08ce410c24090d481a357d493f96c48123002c0d58e79046212a4004846b01a20314a5482ed04fe1a4c34791c7012218a4310862d08a25ca42e140918f9a1e3c510809106de5b6a048c83b0fe1002e11884a90356002423582c7012205bc005830b01a20314126821b0026021c0a98202849b0024163827f0d1e52341ff8d1280170024235830125f61b2c69781490016001c043836f188e) (ReplayFast.packedGroup 6 0x397205cc0b918ee02dc5d440c38902506205ec09f012100f605e803d124208bca6680df044657ac08740bd80060a2c10040b580b239ca055c0bd0005024600184228117027c04540818f9e4b12014c0290445019e055816e804319d4111401f803e03ec01040598506011615c826106e50086100801f8042248400f80451bf2016a022c0210c9e011425288b12536032c3e040458042007c033865d087a11041258f470492011442180dd2c4a06f404881210ec901160108587004248d421e812b0496110400f80671fbe193c49081450345007e2c5801e8043011402c90990cba1924040816b1fb2129406780c3073e008202cc045124205f44aa8222808b011402c80fb00e10166085804580862484022811b00b202d4210809102ee3a7a048c921012102d6021804500b2046c033892113c2050a02cc1ab008b04040218921016a04e402280d522b6033cbdd8139124204ec12b807b0842016474f40b58202248405a80db042902d6111810104ae0674adb80b52262249c4f3419d911e088a09dc0d522b6033cbdd89210c92095c09d84211b02016602c819d0d61040610982111fba040402189210e665d3421581771d7d08561ad83a4842708447ee810100ce010c490814386b61ccc6bf8eab00fe050a108c101040306ac111413b8ac604ec125921f1d0a1292080d249020208b448340b58c92197405a40dd8c92197406e88430aae095c0a781bd15f240e2095c5a50255068e2b985710a663e0ca59852506b61592033c1a300ce473c7048fd88347197490f824900ca10f4504416182c208ba086c1a30cea196c324917f0272084c2c5969101ae4de4bc9932908a605240ac85f3040201ec1088405042a2f4c0868b0e842b10143918215021a0b345944215859a2fa2109c64922fe227439981391d5508466398cbb24d630f2106c4092786408443b8613283d081663b8ba917fe0fd466d41ff8e4631c20fcc47d2c8a2c9a0fac7230e4231da055c0ab0c690416082841107f62d8a062cb790e4a10b2037c1f50f91000e03780c5000600943e88e3d01f2106cb328116818b0e2406287d11a8505860b0810e818b01c4001954a81770a643918299017600ec0628299057e40b416e845d05c6214c47d902d05ba436414c40c590460c0a05dc11b016e0314181405585321c8c02a82990e4611743b587b111f6214c05d80af267e07fa05dc2990e4602ec70080b703f102ee14c811b05fe02ec3928e0126da07fe01d829906e209748ad964a83f341e41814079844603d403c41f7836a063c11341eda68603544f741c5838205c611795eb036501260249249230e13b4acb40498cc6125c10c8d7d2966198c10c806f1afa14cc0388311007628cc26f93a5046e0864ac695970c020a74024817111da3ccc6b781c483cf18544ac85008397010c50681c0838703ec11140df83821f3c06f41a78b9e3b820d2c349090e0b1c23585532b720cac1e59051060a0e4497d40df8086191c32d80de83273a9c2e68ea2808b01147de418780fe35fc67882f505f20ba49088d7a82fb03d40d2417b8a3657120aac0012d6e1e6c3cc8eee805b00b405341138142446c5198112827f1f44797413d8dfa1e043d5409d88fa027209cc833000504a62d181291f3e174c7d741298b9e05ea092c4590441048e6c08ebb03be392a084c4310249037e2c38686809f1234027408f85420fe41354009851e0a8418a8299126e2de2001c003205a002407d808f007604a4084818100361f44091860f09b6162406f410982121f44091839b02663c1421991a7278904ce1218723051e0c541b994bf053104a6047803b0fa204a41c48ec682530a6c001410984d6093c12e83f50481023e001831103060bf4188818301f6000c004808f02120fbc2598129074207342bb41298736048e1cc95a882130c44047818301f60024084811702524ad409184db2512145c1cc87332e0904a607d83110306023c0848117144e0e2c6f69453001204fc09c8d1b28560e644fb41238b260024001818308d25b1c047902d256a1804245865f1a021dec79386c5173e1afcb83844b02520e64b828133027204f2084c3a1039a04241c58576821307341d082550b320a0a047c003030611a407d800906ca0b4420c84852d8e023c0848f1f02fa236c2658c1702aa072ca8485250022048a0bec00301f6060c004846908325b1c04781091e3e121416883651a9e558485182cf0a4a004400395090247064c3dd85270b4216c42d5858929320e6469e816e8213060c0c38002811f0d9494481a70a790166bb992b522b900de92586ab0dde096a00dc03700361f3c0fb401b806e07e410281ff0386025c01b81f9040a029c00d81090a0a450a00dc1f9230e08140f392150406023c04b80950246006c01b81f9040a07b4a35959b0846196c3fc872d00b207dc3dc87bd02fa490c81b4203843a086c26c417d88de1144a1c942d030605f42f141f78cb604ba0facf4b0f950166074805883db00dc0fb81f503da04ba0fbc037040a14448a141f5883608140fc81f5012e029c0e781ff0a421ee4796974503ee080c2e78ef2840739643a28e5683ef3b643a28eda83eb00dc0fc820503fe025c28585170a3a09ccbb580a70212470c0d841ed8cb600da0f3c50509fe142c37a4123812e07b4053801b006e081432d87f903ea)))) (q (q (ReplayFast.packedGroup 6 0xad2022c021044601143e88031007600b416885170a3e57c402491a50b8101261728e6a808b00ec02380491c7a0112023c021008d01260108223027212142c29671210a0712022c02104461f4401681392b1204cc7cb403b8076045a01ec02104461c84391823f018209aa01dc021044604e401787d11d1635fc01d82a7026a39cc3df92670d8a3ab47178703007a07ec755874707323a94005851901be0794753403d827216240a480d9290500ee7458e9f055635fa01ac65f0f6d00ce01681f6805f008411181391d6500b60e1802180420704034800b052e078c8898068804301a4016802102c203d401781d5023600cc7178079007a29448c34033805a03d4010810f045e00bc0ea811b017e01e401e91870106558c0b2402d83aa008408d8237005e029c0c880f5021e0584016803b09060b02016ce49031238ba010c0f5005e008449081d50742073404184271c950086019802d08da008407a811b005e029c0ea8191046a0114326923d02b207ac40b8fe7047603bc7028dd11c9100ce49081b4805f046c038802f0066075408d806900f2085c10f810f0c9a078429695af015e0f9417f8fdf0aba014a017c03d00d22484087837101060584330811b006a012c05f8049005d012e0ea8921091249241248e2f07b2455201ac06902360c4401d85b702360122019c069006608dc08d8e6b006a00ec05f93ff021e03dc2078e10806b08dc08d8035022a012c707403580661e34735865f023603d411b803500da033402a406d88da3f7c2c9834302f20f2c0368112806b03d40b8403383aa03d40e281d501ea01a42458f37004319d4010402983e605ea010c11b02e600a4010800b023601c401d80bf005a11b4490818d1ba236040fe80f709064a64084402d8236248403d8675006600b40e0807f006a0284051803b017e074405d95af04ba07341d780f700e9028e32689210066046c01680a3039a11b406788a52b5d028e33a811b006600b40e080a7014200d42fc8e52814319d408d8033005a070403f80a712420f7a03ad13b09da55bc03a8e0d20ce384a041c40f08060c7201ac675023600cc016902d0c9a17cc0e0807f08da08d413b8035025a129201ac11b0cea00cc01681c100fe40b413b87750c9a11b405f84a50b623aba019c601006601fc33a811b00e2020c33a8921023601c401a80cb0b260f2c08a8d8701420072019c0cb0cea01ec08d8032806b032c33a807b023600d4019c0a300863f7c01080431fbe00cc3278485023601c44ae814b016900d606586750236248406780bf017606fc0e3895f01ba0e6439980351c35033e33a807b1fc6011470240cb8cea248406780cb00160e5a065c07b0236163c06580dd0fce0454a6e92c106923a3c0d28dab223613d46f940dd8236163c03d8e050236163c1a49139040e3852065c11b0b1e0084021807b023636acb6895b70392032a067d11301ba109c7ef86750042033a06ec67501e9033e245895c81973a9c0ef8e48817f12cc0b940bb80f6048c0ee8126814700b420e91b0808b0114041811b2f79020e13b8775004257e41354045823611b402280211fbe05cc0058043096600a411a807f1ba23602022c4850cf2020c022811b08da085c4ae8fdf04d256bc02195f505da061c8a08e450a3614142f68d0d014d020e022811b1fbe09a4021807f1afe147470590ea808b0154022870100fe3aa428e8d7e80ab11b44064053817e02ec02a4035807603dc05d402faa52088a014c21f230e12cc01d83110272088c1aa80711fbe002c11a80430aee00a4017825d010602fa017c0f7032238440538d970ffe39aa014c235043e0c441d08a270052063c18e803500a500a612e82e707e602fa010c139014500160678a7500422aac0028ab904464dac021846900522acc0c786450195001607383af005e298c0678a7507ea2a1420980dd000a2b0a073c02f14c6033c53a8ab307fa24dc56180dd805e298c22c80cf14ea4f0c43c88af044500be0108aab04464df402184710c92085c0678a750cb603f4559836509224d94561859300cd00860108ab9019e29d4111802f14c6059c02180fd15664d940dc80e7158502260448e6a805f033c53a802104ce2ae2010c02f00860084af58a62805f00bc11140cf8446033c55c865d0f9e04ba067c22301ba2acc96b8043019e2aac085810114c5033e11180dd15664b5c0218497019e57ac549828114c5037624b84790242190c8c3818d01ba2aac4a48043273a029c82194e71145037607d80dd008503ee1118121128621e445780fb014d04861118a63024229d48c3810b2492229c55580cf1525048653180fd81fa029c0169365008503f624c83af0446059c07e8043031e0a940dc876b0ec22aaa07dc12115660fec07d4121a6ca29d4080d5eb15560d9410c849902da1244bd38a93204609d454f921708f6091a07dc5f908ce11e43c189f10e022a1206ec223205a298c32184970cba08649ce902b25ae037407d860d0302461c40080a715662a4c55c846f08f21e0c1fe903f126a5b7400087170ed602bca3585c1233e2a1402693670a22234c8ff96c481f7244411140dd844603744888ab881bb088c24b939d005a298c96b8ab308f20ff44bd40cfac8a1264111847915664b5c021816d04461c8c82290d9059a1acc53140cba9861f3cbb68081237e) (q (ReplayFast.packedGroup 6 0x69c76940a18b2a1d7405040e7808205d44ff402d808e004c01640e386b617bc0c140df8d9a4922037c01900dd023e61c8c4326ca2efa01dc03b011d0376010805481b7116474340d98076015206bc047008242b2022c0190b6900ae0158bd88053035c023804500a6164c01480ae81af144402940d5808e18949c987b90059033e07b8ca081334edc04c40cd80e221e2065c021043a413a064ccdb0b022aea05fc047017d03062c980ae817f01040f440bd8272485a05dc13906b502d600c87cc810300f4036c01900d9000e0408002816704340014037806e000a057d24b000502b60cb80028157059c00140a3828a000a050c6ab0005027e3b0800281270acc001409184e6000a047d14300050236097800281174b9c00140878332000a041c1b1000501e6418800280ef44ac00140758352000a039c9b7000501c6457800280db4ae4001406bada6000a034d4c3000501969f1800280c728d40014061a5ba000a02fcff5000501766b0800280b34ddc0014057a6d6000a02ad13f0005014e8b580028097448400140498e6e000a023c65900050116303800280831914001403f8c22000a01ec7cf000500ee2c68002806b161c00140338d12000a018c685000500be3418002805b1a0400140278cfa000a012c6490005008632380028033196c0014011804e000a005cb0d166e07e457540098006192423984a50006002c23982c70012123441d83308013002c004918f0d36018a006c6ff035d002e0019301213200340038009052a2c84210807300ee002c23982170c16029c00c81288017000c2398649094a000c004801100ee01cc2c985ff2ed5002684c8163000642640048007084a2c84007800b08e6132410b865b010e048cb0181cd1e1a33b484f4019a6ae021a009c5ff000500460018473058e192424a823310761bfa005c0030c16000c0049301213211cc0058011141201940359099000e00242108012802f3aec72585cf1d6d004e00180072602029c84c8473042e400c32d808701662c843dc81288023000c004800b0c9219642c985e90a0a015a006c00308e64c3a005c003213211cc26486492cf23672004c00308e6192425280030012036c7ee40099fbe000c98090990086001c21584730992192411980c900120bd40058dd1029e33ec2768c17001e00341ed8374801f182c001400d80060b1c246834708e6192411980c9000e4264021817708560ebc16a8217227e3a4c006867707ba16d4356800f00023a340ca8e74801f36546d08db91b8636f40308db6801b4a44001400b8006001c0bb90990856123432483e907c600342f1800b0f721f0c8a9400b8016000a006c00308e61924119800702ee426421585630017182c0914009800611cc32482330192085c163848d067e0cf40078d0707d21ee43e185cb0d09001e33a8003822e000c010822302725492001c02f000600841118009256a022c010822300061bb400492b5231e01cc00991a7000e04e402f8043073200cc73240098042000c376870323ca00bc003802d044604e401882d12dd65c04a67800b1ce603cc02c91c71cd60124004804a801700bc1688021044604e400191e508d607b400386ed0e0600c414f818b2e025bac3618fc70b82002628c8146800f000c37680210446001c00480311f8e469c005841b001a0e04048400d8042088c3e881391f2e26ac1cc400b800e00240108223006202ac0108223000e002401887d1027203c47bc4009808e001c00186ed00121074a67819a8013008411187d100064794023800703aa1bb409c8d4f299e1c0c8d38e670d863e5c09f8db51efe3dec01e82b11f923de41e98f9c800f002401082230272000c0058f690dda57948c78147028200440038589222603aa004c00d00063da43768021044604e495a95e523ae463c0398017001223d4ac487d10c1239a40718f96802f008411181390282035c1cc8733045100260168021044604e400482d9051e0c6c1878723033e39941db8732801308bc0168009011e0fd41d14009805a0e1c117897b0011003600186ed0042088c09c800d256a0a2405e400d8042088c0018139001a0b1c1c08495013e57948eb9575006a0e3c0168021044604e407c82d906360c3c0cf8e60801b008411180031ed21bb401690a100e6003428c820e8007011401d802d0042088c09c8003064200fc362846f002e002c7f1848b0082467c26b87031a020e1493389b5011a46ec31481cd1cee114200bc0030d8a005c02987d10922562a00bc0470075000e0228055004a000c01d802104460114012809308d60234098803102723f8c00b802d003244d4373805c804b0114012800b08d600ec0168021044604e424580410a3e109c2858093011a04c4034865f0b3650542f485e7213a470c9644069805a07349214025808a015401d807b008e08bc0168021044604e41c684671a2a21e40348495013e00940ae81b280d300b40108223027202b424f944f050a093a02ac021044604e423980d51fbe27ba022c03b0a3e145c28e9589008a011c0108223027201541cc8eaa80ab014c2458de11a021b049f040538042088c09c87d1071210a47bc40458076011c94980450a16147c029802f8fa200ba029c02d0042088c09c977d1ce603cc02c804b0fc60122025c1910bf2398a024c021044604e413e83152c96) (ReplayFast.packedGroup 6 0x87c02880b90022379a028c0690006028c02880bb01b10146053865700d2000c10f823701de043c04c8051010a2cda034c003043e01b4055400380da01ac0218003082a116423e8335297e127c0668ce4800701b402e821f046e00f4034800280bb037466d4003846e01d4036806b0086087c02e8003013a063c72e80f70135027606e8cd08137040404d40038086432405381910006397202ec07501f2387a001c05d07aa000a034c093017e01a4245846b096e0d240bc8d2f01ea03948a0955a80d701b4048847d08b2190c0789021197e0274b49806b014d024603680dd0121026622c8fea80a32e9405b8c70807731bc5d1805101b5008e0328593008213cc27a82590076008a044c45b01c500160448004806700cc00240298052001200cc019019500ee00c8098802300ec00840b981720012089c0190b6502960528004821f00ec38d40678032019a086c7eb0009042e00c82de809b0064026410993360012083c03b0fb9026e04d8004820300ec78b40ff81fe001207ec019172903ee01d920e81f335b400240f7807637ba07ac03b139d029e01d80a681e700ec26040f1aa6e0012072c03b01c903aea8f800481d300ec14940e780320f32071d2df00090376aef800481b7525400240d9a8ea001206ac0192071034e2b38004819f4efc00240c980324eda060c03b0bad02fe00c90ae816302c400240b7816e0012056c0f7000902ae01d80e8812f0474002407d80fa001203fc07f000900e610b8038812b0f5c0c14021807600642bd8020811b025404b40618032492424b80df1faa3352002c005009f006401e808c800b00ec0028aba8073408c0044005807601b401c8043082a02b400240398076013ca66803908f22ad201cc03b00da013ca668061007223fc4408031154e2434540406180760ff40368005066a00ec02794cd093202ac036800514be11e439080c0809f00ec24c80ab009e00ec24c806d00c20012035c76b00d5013e01d806d000a06dc54a864113b223fc440950d0986431402780bf204229fa05fc03b14d1013e01d80bf009e29f2060c03b00da001431f83fd076902fe01d8a80817b004c0e395128167003c059408b806a022a059c03510b9028600980be812f003c62b404b80962eba048c08119b5016e01d8d510102016a045c00f107d022629d845b13b24f9447f87011102354c02194cd035a569c5b1405f80be018c00984e309f2455476440858322376a03cc5bb0106165c00bc0172bc101de05e842a80eb00ec08a402d805a036a024c019009101ce2aa873280db00d400780dc807f0064680403b801e00ea019c0cf17fd00a60ea8429005201fc019803f1afe124400c8d010d8a31dc399811b03aa38d4799403f98ee1ccc08d81d5085600a403f803f1c6a1c046ff8f91016e0b6c06283191ce500fe3808dae80670754214842b2a4a0b54248801906e2340436286c31ce6222c750402980fe075408d80290852060c1ad842b091a0b1c01f80330a2e147c00c93091a0200547e386c50c62189c92a822a807f0b1c678801480670d6c0c181d508560b1c21480150e0234ea014c4b3278a12cc03f89f5096600cc28f8d8e804f064c000401783e6005c00dc01900e5005e0148097007e01d403b801b11a6055400b946b0062451a00bc06d012e00fc00d807500ee234c105820302aa16e401480190eba169c3dc80a70f1601e401385050c6a005c0e780850f463bca03cc03f243901de28e850b01223944bb480eb014d01d604b801080c3076452a402f86920182010c011004200ba02bc0190119011e350961e8063015c01f804101b2011c018405983f64cbc3994047830201d401f8041008e022c03580590b2603047a18a390ef6138c27c80231cde087405f80c68063060401f8041003200bc03b80312012082c0838e9f0a22039c03c403180ee060403a8031000a00446a8841b01120284056c13709450286530870101a502265408a57150611e419a4077807e010400c802f03020fbc804820b020e144428e80e700ee01e60c1835b07ae013c4bf4031807e010400c802f006212441b2841b2012080c28e80bd2e8501de03b8ea6806300fc0208019005e060401890090416041c288851d01ce25fc1eb81832e8501de3d18ea88063010401f80190062029c0c080751aa20fbc00d820900ee000427b87b90142428c8d4878f0f7a315c0fd962d03060d6c07183d729e2545c0e9407780ee1e0c61895df16c501de3bf818d003200443808783199a128c43b887d1fce1fa43a98739286a1f347238477030604549a893e9226a2f5a03ac0350159012e05980a6800711ac001402d8c2624b2008c57b002201d402580110af6160453b8077005a032203bc9d90d5e23fa03ac043007e01dc0784011802203242bd802d807a01e2008c0050af6126422d80f3004a01d4021804b17fe11f4b5088771fce35340538013005a011c22d849900ea010cb50887710ca3f9c23e8025042e10542c981e1011203bc07b8ca1092a03540088e6b0efe33449dc8ec100ce11c465f40d581aa49d40c69431037232fa044c239018606340448cd081e7001422d8ba900962ffcb5088791042349c08f953300e2029a025c57b001e010402540f18192160439089dd11fe220407880f3156903c606494cd01e103ce26180c881e300141f58a7681d7))) (q (ReplayFast.packedGroup 5 0x75c0088eef0a1e0122008c8a90f2203442778891143a1f5a006c007082a128c43c882101d6003c3218fef2a8e1dac0418071014e17e400684590f6a21ec87e881b02320634008874b021a03bc915808e80231eac2e984fa801b01fc38080291b7a145c7d64007800603740598bf7092e001caf58cb708de0864005800d012601ba006c003000e02cc06e8bf72bd632dc00580a70bf2125c007846f043200343dc8011089626bc0fd86e91de500460018bf7092e11bc10c8010801b000c00380b301ba2fdcaf58cb7092e11bc10c800d002352b40838450801b000c00380b301ba2fdcaf58cb70016029c1b281111999002e24b800f08de08640208593274a028406b810b00ce51b41b3800b0022138c270800d004500462c980af02a2018a006c21901ae003c27184e101e6031c194400b8432125c237804100ce03b48c6927501921be401b4007843e001c06e80b30075001e2338415094621e441080d31fde190c067808b18ed000e027800b000e31c4006805b166e07fc001902d197205dc3ba90dd11e623e447d8fe710361fa4009804b0bf20644008823b012e07ba009d02d02ee004a005c00d00b6001c11b801d205a002a00ec45b2d4221f43f4800d000e52fc20a80a70027004c010801c802311943d8959111e610d4b27400d80062e9423e806d03e1001e0018007001a2b5c0408ba508fa006c0f8400d8006001c0068ba508fa4d940f880a3014d00360018007046e00bc03a8b87015a00f470f400780b608dc0068007166e010c22d885b00122c9c060820c801b11cc02d8217000e0034163803900121254081946d002211f49b28839014e05340b48cd1013e063c3b582a480230024036801119b618fc3908ccd18761c0405292f511aa1dac7f393f5013e029a006c00700b608dc03a8025001a040c01980f9199a063c061882b105e20b47f787e9103621a402880e1292600d40ac8f9b2b32029c03d801901fd01460088cdb0e424d6c31f87550f5e10bca72403380b6040c01282372d6a20e443b8fe71fbe00cc0618cd0801b001c012800d1fce21dc2ea8007004a00344178805046e03e47ef8011021230ea012c47d0906326a006c237000e35340538e6b0e723f7c0288239002606343c68025017a4e4c07e800c80a303e40448032803b016c051902d03ea1ccc3a88ebf0e7239ac21240198b26004c02d958d2b2e00640c2801d103900b600980208007013c016801b00a211f410f8003046e03c41024051812200b6001821f00d2014401a80b9008601ac05380131bd2017423e8415024a076c016406b80a200d4021821f000602e403485f9001e37a2028c0690006) (q (ReplayFast.packedGroup 4 0x3c24b8219000e0754008800d010e1b148c38005009a1a5c6d683c900ed003603680130e660032009c00f0012002c9d29101009214748c3806d014e17e424b8219000e075407d82c7000a054c026817f01d20682008c01100da002c00484970432461c0dd801306ca005c02c800d295a041c00a40178f0e4472009c00f008201e400b877d0b2a02ba008c00900164e940f38057092e00fc043400d80da002400593a5014e17e40078007018a3bc2005c06d001201040ea800b092e492406a8cd52b36037a005c00903aa002c024821901ae017c924804719a9002e004821901420034003800b018a3afc0ea8428801b001c082400980062fe40018007082a128c43c8fef001201b44ec8b54801340b400680a70bf21054251800f10f23fbc020800900aa000c01a802b08f6000c41c8bfe8013000c0078009009200d41d98896801b000c20a800f042e128c43e87e90082164c006878d1cd6019439c86f101921d0c004802d0ea21d4c1d986fb006a00647d1400d8006085c06b841503aa1094006800900a600d403983b31d7d00360ea8425082a060c74f400596ca00145b34007800e10542518879104226ec036815b02be05640078007082a128c43c882101d621ec87e8fef10ee190c693954700e202c43b580a7010617e409e800d00fa) (ReplayFast.packedGroup 3 0x4001978100090006001800f009e029c24b9249045a00043bf80b5249e009c199818280030004004946b233e000c0278005000e079c0468094800f0024002806d0006001cacd946b0e5a002c3dc804100c2039c374962c80170024001918d2b36582ca244009800a53340014005800600140e540078432000e027800317f20014001800700b62baa003c00316ae000c004800701ba41140188be48013006c003c00315d600160278009003e00249248005000e14440244007800a138c036800b001e002410c8049230e3d3c28780a9008a044c1708156800b002400593a503ce01b405385f900ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39032 : (runProg 6 (evenMask 217) (s39032,get4 s39032 0) p39032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h39 h56 h60 h62 h64 h80 h84 h100 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s39032 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3393,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z606,Z4478,Z606,Z606⟩,⟨(R u60 Z1422 60),Z5279,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 (R u100 Z2270 100) 106),(R Z6977 u24 24),(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩⟩,⟨⟨(R Z163 u36 36),Z3619,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z934,(R Z4787 u84 84),Z934,Z934⟩,⟨(R u29 Z1565 29),Z5494,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2482,(R (R Z7406 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z328,Z3881,Z328,Z328⟩,⟨Z1140,(R Z4947 u84 84),Z1140,Z1140⟩,⟨(R u100 Z1849 100),Z6014,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7480 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u106 Z501 106),Z4201,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1329,Z5103,Z1329,Z1329⟩,⟨(R u56 Z2046 56),(R (R Z6782 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u60 Z3007 60),(R Z7661 u24 24),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z692 u16 16),(R (R Z4591 u39 39) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1460 u84 84),(R Z5335 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2313 109),(R Z7110 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3675,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z986 u84 84),(R (R Z4818 u39 39) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5551 u39 39) u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z360,(R (R Z4018 u39 39) u103 103),Z360,Z360⟩,⟨(R Z1173 u24 24),Z4979,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u100 Z1865 100),(R (R Z6234 u16 16) u80 80),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z7501 u24 24),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z532,Z4235,Z532,Z532⟩,⟨Z1353,Z5133,Z1353,Z1353⟩,⟨(R u106 Z2166 106),Z6807,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u60 Z3068 60),Z7703,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z767,(R Z4735 u84 84),Z767,Z767⟩,⟨(R u93 Z1486 93),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),Z7209,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z270,Z3761,Z270,Z270⟩,⟨(R u29 Z1050 29),Z4871,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5619,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4070,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1197,Z5024,Z1197,Z1197⟩,⟨Z1936,(R (R Z6338 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u127 Z2831 127),Z7546,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z555,Z4318,Z555,Z555⟩,⟨Z1383,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1383,Z1383⟩,⟨(R u106 Z2186 106),Z6834,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u127 Z3246 127),Z7797,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z894,Z4757,Z894,Z894⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5435 u39 39) u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2421 109),(R Z7332 u24 24),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z293,Z3858,Z293,Z293⟩,⟨(R Z1118 u24 24),Z4923,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R (R Z5727 u39 39) u103 103),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u49 Z2589 49),(R (R Z7461 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z471,Z4124,Z471,Z471⟩,⟨(R u29 Z1261 29),(R Z5075 u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1963,Z6510,Z1963,Z1963⟩,⟨(R u113 Z2928 113),Z7582,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z575,Z4378,Z575,Z575⟩,⟨Z1406,Z5230,Z1406,Z1406⟩,⟨Z2225,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2225,Z2225⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z613 u80 80),Z4496,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1426 60),Z5298,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u100 Z2277 100),(R (R Z7053 u16 16) u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨(R Z167 u36 36),Z3637,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z955,(R Z4794 u84 84),Z955,Z955⟩,⟨(R u93 Z1582 93),(R (R Z5513 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2486 u80 80),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z334,Z3989,Z334,Z334⟩,⟨Z1144,Z4955,Z1144,Z1144⟩,⟨(R u100 Z1853 100),Z6058,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2708 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u106 Z505 106),Z4209,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1337,Z5109,Z1337,Z1337⟩,⟨(R u100 Z2069 100),(R (R Z6787 u16 16) u80 80),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u127 Z3042 127),(R Z7665 u24 24),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z714,Z4600,Z714,Z714⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R (R Z5344 u39 39) u84 84) u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2318 109),Z7120,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z993,Z4827,Z993,Z993⟩,⟨Z1639,(R (R Z5561 u39 39) u103 103),Z1639,Z1639⟩,⟨(R u113 Z2519 113),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4050,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1179,Z4985,Z1179,Z1179⟩,⟨(R u100 Z1869 100),(R (R Z6294 u16 16) u80 80),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2770,(R Z7506 u24 24),Z2770,Z2770⟩⟩,⟨⟨Z539,(R Z4260 u84 84),Z539,Z539⟩,⟨Z1357,(R (R Z5157 u39 39) u103 103),Z1357,Z1357⟩,⟨(R u106 Z2174 106),(R Z6817 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7708,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3512,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z773 u80 80),Z4739,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1491 93),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z281,Z3765,Z281,Z281⟩,⟨(R u93 Z1076 93),(R Z4905 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5638,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4078,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1229,(R Z5057 u84 84),Z1229,Z1229⟩,⟨Z1945,Z6350,Z1945,Z1945⟩,⟨(R u56 Z2846 56),Z7552,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z559,Z4327,Z559,Z559⟩,⟨Z1389,Z5209,Z1389,Z1389⟩,⟨Z2191,(R Z6862 u64 64),Z2191,Z2191⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7809,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z898,(R Z4768 u84 84),Z898,Z898⟩,⟨(R u93 Z1527 93),Z5445,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2456 u64 64),Z7344,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z297,Z3862,Z297,Z297⟩,⟨Z1124,Z4928,Z1124,Z1124⟩,⟨(R u106 Z1756 106),Z5802,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2603 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4146,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u93 Z1287 93),(R (R (R Z5080 u39 39) u84 84) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,Z6630,Z1968,Z1968⟩,⟨(R Z2942 u125 125),(R Z7622 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z585,(R (R Z4392 u39 39) u103 103),Z585,Z585⟩,⟨Z1410,Z5241,Z1410,Z1410⟩,⟨Z2237,(R (R Z6939 u16 16) u80 80),Z2237,Z2237⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z617 u80 80),(R (R Z4521 u39 39) u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1430,(R Z5318 u84 84),Z1430,Z1430⟩,⟨(R u100 Z2286 100),(R (R Z7071 u16 16) u80 80),(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨Z178,Z3644,Z178,Z178⟩,⟨Z960,Z4802,Z960,Z960⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5523,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2507 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4002,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1148,Z4961,Z1148,Z1148⟩,⟨(R u100 Z1857 100),Z6114,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2720 113),(R Z7489 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z519,Z4218,Z519,Z519⟩,⟨Z1344,Z5118,Z1344,Z1344⟩,⟨Z2083,Z6793,Z2083,Z2083⟩,⟨(R u60 Z3054 60),(R Z7673 u24 24),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3467,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z720 u80 80),(R (R Z4626 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1470 29),(R Z5354 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z249,Z3733,Z249,Z249⟩,⟨Z1003,Z4838,Z1003,Z1003⟩,⟨Z1647,(R (R Z5590 u39 39) u103 103),Z1647,Z1647⟩,⟨(R u49 Z2526 49),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z383,Z4056,Z383,Z383⟩,⟨Z1183,(R (R Z4994 u39 39) u103 103),Z1183,Z1183⟩,⟨(R Z1894 u39 39),(R (R Z6306 u16 16) u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2783 u120 120),Z7515,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z544,(R Z4277 u84 84),Z544,Z544⟩,⟨Z1362,(R (R Z5167 u39 39) u103 103),Z1362,Z1362⟩,⟨(R u106 Z2178 106),(R Z6824 u24 24),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7718,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3528,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4745,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5420,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2382,(R (R Z7299 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z285,Z3801,Z285,Z285⟩,⟨(R u93 Z1088 93),Z4909,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1712,(R (R Z5672 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2558 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4088,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1248 u84 84),Z5061,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1949,Z6406,Z1949,Z1949⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7567 u24 24),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z563,(R (R Z4338 u39 39) u103 103),Z563,Z563⟩,⟨Z1394,(R (R Z5214 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2199,(R Z6877 u64 64),Z2199,Z2199⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z908,Z4772,Z908,Z908⟩,⟨(R u93 Z1532 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7398 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z302,Z3868,Z302,Z302⟩,⟨Z1131,(R Z4937 u84 84),Z1131,Z1131⟩,⟨(R Z1789 u36 36),(R (R Z5970 u16 16) u80 80),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2613 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z491,(R (R Z4158 u39 39) u103 103),Z491,Z491⟩,⟨Z1307,Z5089,Z1307,Z1307⟩,⟨Z1972,Z6720,Z1972,Z1972⟩,⟨(R u62 Z2953 62),(R Z7636 u24 24),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z591 u16 16),Z4422,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1414,(R (R Z5250 u39 39) u103 103),Z1414,Z1414⟩,⟨Z2241,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2241,Z2241⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3433,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4535,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1440,(R Z5328 u84 84),Z1440,Z1440⟩,⟨(R u45 Z2301 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3651,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z981,Z4813,Z981,Z981⟩,⟨Z1606,Z5533,Z1606,Z1606⟩,⟨(R u113 Z2511 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4014,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1169 u24 24),Z4970,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u100 Z1861 100),(R Z6166 u64 64),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z7494,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z528,(R (R Z4223 u39 39) u103 103),Z528,Z528⟩,⟨Z1348,Z5127,Z1348,Z1348⟩,⟨(R u109 Z2121 109),Z6800,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3061 60),(R Z7683 u24 24),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z745 u16 16),(R (R Z4631 u39 39) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1477 29),(R Z5364 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),(R (R Z7200 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z262,Z3756,Z262,Z262⟩,⟨(R Z1014 u24 24),Z4850,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1655 u80 80),(R (R Z5600 u39 39) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),(R (R Z7436 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z391,Z4064,Z391,Z391⟩,⟨Z1190,Z5006,Z1190,Z1190⟩,⟨(R Z1920 u103 103),(R (R Z6322 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2787,Z7524,Z2787,Z2787⟩⟩,⟨⟨Z548,(R Z4294 u84 84),Z548,Z548⟩,⟨Z1374,(R Z5195 u84 84),Z1374,Z1374⟩,⟨(R u106 Z2182 106),Z6830,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3242 127),Z7743,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3536,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4753,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1503 29),Z5426,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z289,Z3828,Z289,Z289⟩,⟨Z1105,Z4915,Z1105,Z1105⟩,⟨(R (R Z1736 u36 36) u42 42),Z5693,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2578 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z459,(R (R Z4092 u39 39) u103 103),Z459,Z459⟩,⟨(R (R Z1252 u84 84) u120 120),Z5067,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1956,(R (R Z6490 u24 24) u64 64),Z1956,Z1956⟩,⟨(R u49 Z2902 49),(R Z7573 u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z568,Z4348,Z568,Z568⟩,⟨Z1401,Z5224,Z1401,Z1401⟩,⟨Z2212,Z6903,Z2212,Z2212⟩,Z3320⟩⟩,⟨⟨⟨Z139,Z3615,Z139,Z139⟩,⟨(R Z930 u84 84),Z4779,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1554 29),Z5475,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2472,(R (R Z7402 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z314,Z3876,Z314,Z314⟩,⟨Z1135,(R Z4941 u84 84),Z1135,Z1135⟩,⟨(R u100 Z1845 100),Z5986,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2617 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z497,(R Z4190 u84 84),Z497,Z497⟩,⟨Z1321,(R (R Z5094 u39 39) u103 103),Z1321,Z1321⟩,⟨Z1976,(R (R Z6764 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u106 Z2982 106),(R (R Z7642 u24 24) u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z599,(R (R Z4437 u39 39) u103 103),Z599,Z599⟩,⟨Z1418,(R (R Z5260 u39 39) u103 103),Z1418,Z1418⟩,⟨(R u60 Z2252 60),Z6952,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3394,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z607,Z4479,Z607,Z607⟩,⟨(R u60 Z1423 60),Z5280,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2272 106),(R (R Z6981 u24 24) u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨(R Z164 u36 36),Z3620,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z936,(R Z4788 u84 84),Z936,Z936⟩,⟨(R u29 Z1567 29),Z5509,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2483 u80 80),(R (R Z7407 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z329,Z3974,Z329,Z329⟩,⟨Z1141,Z4952,Z1141,Z1141⟩,⟨(R u100 Z1850 100),Z6018,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7481 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z502,Z4202,Z502,Z502⟩,⟨Z1330,Z5104,Z1330,Z1330⟩,⟨(R u56 Z2050 56),(R (R Z6783 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u60 Z3009 60),(R Z7662 u24 24),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z693 u16 16),(R (R Z4592 u39 39) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5340 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),(R Z7112 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3677,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z988,Z4820,Z988,Z988⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5553,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z366,(R (R Z4019 u39 39) u103 103),Z366,Z366⟩,⟨Z1175,Z4980,Z1175,Z1175⟩,⟨(R u100 Z1866 100),Z6237,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7502 u24 24),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z534,(R Z4254 u84 84),Z534,Z534⟩,⟨Z1354,Z5139,Z1354,Z1354⟩,⟨(R u106 Z2170 106),Z6811,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z3072 60),Z7705,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z768,Z4736,Z768,Z768⟩,⟨(R u93 Z1487 93),(R Z5384 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7286 u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z275,Z3762,Z275,Z275⟩,⟨(R u29 Z1057 29),(R (R Z4877 u39 39) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5620,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4071,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1198,(R (R Z5030 u39 39) u103 103),Z1198,Z1198⟩,⟨Z1937,(R (R Z6341 u16 16) u80 80),Z1937,Z1937⟩,⟨(R (R Z2836 u103 103) u120 120),Z7548,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z556,Z4322,Z556,Z556⟩,⟨Z1384,(R Z5202 u84 84),Z1384,Z1384⟩,⟨(R u106 Z2187 106),Z6837,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3254 127),Z7801,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z895,Z4759,Z895,Z895⟩,⟨(R u29 Z1508 29),Z5437,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z7336 u24 24),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z294,Z3859,Z294,Z294⟩,⟨(R Z1119 u24 24),Z4924,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z5738,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u49 Z2590 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z476,(R Z4126 u84 84),Z476,Z476⟩,⟨Z1278,(R Z5076 u84 84),Z1278,Z1278⟩,⟨Z1964,Z6546,Z1964,Z1964⟩,⟨(R u113 Z2933 113),Z7583,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z579,Z4385,Z579,Z579⟩,⟨Z1407,Z5236,Z1407,Z1407⟩,⟨Z2230,(R (R Z6935 u16 16) u80 80),Z2230,Z2230⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z614 u80 80),Z4517,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1427,(R Z5313 u84 84),Z1427,Z1427⟩,⟨(R u106 (R u100 Z2279 100) 106),(R (R Z7068 u16 16) u80 80),(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩⟩,⟨⟨Z172,Z3639,Z172,Z172⟩,⟨Z957,Z4799,Z957,Z957⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5515,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2487 u80 80),(R (R (R Z7411 u16 16) u24 24) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z340,Z3991,Z340,Z340⟩,⟨Z1145,Z4957,Z1145,Z1145⟩,⟨(R u100 Z1854 100),Z6070,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2713 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z506,Z4210,Z506,Z506⟩,⟨Z1341,Z5110,Z1341,Z1341⟩,⟨Z2071,(R (R Z6788 u16 16) u80 80),Z2071,Z2071⟩,⟨(R u127 Z3043 127),(R (R Z7666 u24 24) u64 64),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z715,Z4603,Z715,Z715⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5346 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),(R Z7166 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3718,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z997,Z4829,Z997,Z997⟩,⟨Z1641,Z5572,Z1641,Z1641⟩,⟨(R u113 Z2521 113),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4052,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1180,Z4986,Z1180,Z1180⟩,⟨(R u100 Z1870 100),(R (R Z6298 u16 16) u80 80),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2779,(R Z7507 u24 24),Z2779,Z2779⟩⟩,⟨⟨Z541,(R Z4262 u84 84),Z541,Z541⟩,⟨Z1358,Z5159,Z1358,Z1358⟩,⟨(R u106 Z2175 106),(R Z6818 u24 24),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7710,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3517,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z774 u80 80),Z4740,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5403 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z7296 u16 16) u80 80),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z282,Z3767,Z282,Z282⟩,⟨(R u93 Z1077 93),Z4906,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5654,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z406,Z4079,Z406,Z406⟩,⟨Z1230,Z5058,Z1230,Z1230⟩,⟨Z1946,Z6358,Z1946,Z1946⟩,⟨(R u56 Z2852 56),(R Z7556 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z560,Z4328,Z560,Z560⟩,⟨Z1390,Z5210,Z1390,Z1390⟩,⟨Z2194,Z6863,Z2194,Z2194⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7811 u64 64),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z900,Z4769,Z900,Z900⟩,⟨(R u93 Z1528 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2457 u16 16),Z7346,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z298,Z3863,Z298,Z298⟩,⟨Z1125,(R (R Z4929 u39 39) u103 103),Z1125,Z1125⟩,⟨Z1765,(R (R Z5823 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z486,Z4147,Z486,Z486⟩,⟨(R u93 Z1292 93),(R Z5082 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,Z6658,Z1969,Z1969⟩,⟨Z2946,(R Z7626 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z586 u16 16),Z4397,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1411,Z5242,Z1411,Z1411⟩,⟨Z2238,(R (R Z6941 u16 16) u80 80),Z2238,Z2238⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3422,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4522 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1431 60),(R (R (R Z5319 u39 39) u84 84) u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2297 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u100 Z180 100),Z3645,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z962,Z4804,Z962,Z962⟩,⟨(R u93 Z1593 93),(R (R Z5524 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4005,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1164,Z4966,Z1164,Z1164⟩,⟨(R u100 Z1858 100),Z6126,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2726 113),Z7490,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z522,Z4219,Z522,Z522⟩,⟨Z1345,(R (R Z5119 u39 39) u103 103),Z1345,Z1345⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6794 u24 24),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z3055 60),(R (R Z7677 u24 24) u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z721 u80 80),(R (R Z4627 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1473 29),(R (R (R Z5355 u39 39) u84 84) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),(R (R Z7194 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z255,Z3735,Z255,Z255⟩,⟨Z1004,Z4840,Z1004,Z1004⟩,⟨Z1650,Z5592,Z1650,Z1650⟩,⟨(R u49 Z2527 49),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z385,(R Z4058 u84 84),Z385,Z385⟩,⟨Z1184,Z4997,Z1184,Z1184⟩,⟨(R u109 Z1905 109),(R (R Z6310 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2784 u120 120) u126 126),Z7516,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z545,(R Z4278 u84 84),Z545,Z545⟩,⟨Z1368,Z5178,Z1368,Z1368⟩,⟨(R u106 Z2179 106),(R Z6826 u24 24),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7719,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4746,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1500,Z5422,Z1500,Z1500⟩,⟨(R u45 Z2383 45),(R (R Z7300 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z286,Z3823,Z286,Z286⟩,⟨Z1091,Z4910,Z1091,Z1091⟩,⟨(R (R Z1733 u36 36) u42 42),Z5674,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2574,(R (R Z7453 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4089 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5062,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1950,Z6426,Z1950,Z1950⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z7570 u24 24),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z564,(R (R Z4339 u39 39) u103 103),Z564,Z564⟩,⟨Z1395,Z5216,Z1395,Z1395⟩,⟨Z2209,(R Z6880 u64 64),Z2209,Z2209⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3594,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z926,Z4773,Z926,Z926⟩,⟨(R u93 Z1534 93),Z5458,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R Z7399 u16 16) u24 24) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z305,Z3873,Z305,Z305⟩,⟨Z1132,(R Z4938 u84 84),Z1132,Z1132⟩,⟨(R u100 Z1799 100),Z5974,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2614 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4159 u39 39) u103 103),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1315,Z5090,Z1315,Z1315⟩,⟨Z1973,(R (R Z6733 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u62 (R u60 Z2957 60) 62),(R Z7637 u24 24),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z593,Z4423,Z593,Z593⟩,⟨Z1415,Z5252,Z1415,Z1415⟩,⟨Z2242,Z6946,Z2242,Z2242⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3434,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4536,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1442,(R Z5329 u84 84),Z1442,Z1442⟩,⟨(R u45 Z2302 45),(R (R Z7077 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z194,Z3665,Z194,Z194⟩,⟨(R Z983 u84 84),Z4814,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5534 u39 39) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2512 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z353,Z4015,Z353,Z353⟩,⟨(R Z1170 u24 24),(R (R Z4971 u39 39) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u100 Z1862 100),(R (R Z6174 u16 16) u80 80),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u56 Z2737 56),Z7495,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z529,(R (R Z4224 u39 39) u103 103),Z529,Z529⟩,⟨Z1349,Z5129,Z1349,Z1349⟩,⟨(R u109 Z2122 109),Z6801,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3062 60),(R (R Z7686 u24 24) u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3496,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z746 u16 16),(R (R Z4632 u39 39) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5365 u39 39) u84 84) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7203 u24 24),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z263,Z3758,Z263,Z263⟩,⟨(R Z1015 u24 24),(R (R Z4851 u39 39) u103 103),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1656 u80 80),Z5602,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2531 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z392,Z4065,Z392,Z392⟩,⟨Z1193,Z5007,Z1193,Z1193⟩,⟨Z1924,(R (R Z6326 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u56 Z2791 56),Z7526,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z550,(R Z4296 u84 84),Z550,Z550⟩,⟨Z1380,(R Z5196 u84 84),Z1380,Z1380⟩,⟨(R u106 Z2183 106),Z6831,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u127 Z3243 127),(R Z7762 u64 64),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3538,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4754,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5431,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7305 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z290,Z3829,Z290,Z290⟩,⟨Z1114,Z4916,Z1114,Z1114⟩,⟨(R u106 (R u100 Z1749 100) 106),(R (R Z5717 u39 39) u103 103),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R u49 Z2579 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z460,Z4099,Z460,Z460⟩,⟨(R (R Z1253 u84 84) u120 120),Z5068,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1957,Z6494,Z1957,Z1957⟩,⟨(R u49 Z2913 49),(R Z7575 u24 24),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z569,Z4351,Z569,Z569⟩,⟨Z1402,Z5226,Z1402,Z1402⟩,⟨Z2213,(R (R Z6917 u16 16) u80 80),Z2213,Z2213⟩,Z3321⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,⟨(R Z931 u84 84),(R Z4784 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1555 29),Z5476,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2473,(R (R Z7403 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z317,Z3877,Z317,Z317⟩,⟨Z1136,(R Z4943 u84 84),Z1136,Z1136⟩,⟨(R u100 Z1846 100),Z5998,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2628,(R (R Z7476 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u106 Z498 106),Z4194,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1322,Z5096,Z1322,Z1322⟩,⟨Z2030,(R (R Z6779 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u106 Z2992 106),(R (R Z7651 u24 24) u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z600,(R (R Z4438 u39 39) u103 103),Z600,Z600⟩,⟨Z1419,Z5262,Z1419,Z1419⟩,⟨(R u60 Z2261 60),Z6953,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3395,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z611,(R (R Z4481 u39 39) u103 103),Z611,Z611⟩,⟨Z1424,(R (R Z5286 u39 39) u103 103),Z1424,Z1424⟩,⟨(R u100 Z2273 100),Z6984,(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨(R Z165 u36 36),Z3632,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z941,(R Z4790 u84 84),Z941,Z941⟩,⟨(R u93 Z1580 93),Z5510,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2484 u80 80),(R (R Z7408 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z331,Z3982,Z331,Z331⟩,⟨Z1142,Z4953,Z1142,Z1142⟩,⟨(R u100 Z1851 100),Z6030,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2682 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u106 Z503 106),Z4203,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1335,Z5106,Z1335,Z1335⟩,⟨(R (R Z2052 u36 36) u39 39),(R (R Z6785 u16 16) u80 80),(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R u127 Z3037 127),(R Z7663 u24 24),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨Z35,Z3456,Z35,Z35⟩,⟨(R Z694 u16 16),Z4597,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1462 u124 124),(R Z5341 u84 84),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2315 109),(R Z7113 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3679,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z991,Z4821,Z991,Z991⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5554,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4020 u39 39) u103 103),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1177,Z4982,Z1177,Z1177⟩,⟨(R u100 Z1867 100),Z6238,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u56 Z2750 56),(R Z7503 u24 24),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z536,(R Z4256 u84 84),Z536,Z536⟩,⟨Z1355,(R (R Z5140 u39 39) u103 103),Z1355,Z1355⟩,⟨(R u106 Z2171 106),Z6812,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7706,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3508,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z771 u80 80),Z4737,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5385 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z7293 u16 16) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z276,Z3763,Z276,Z276⟩,⟨Z1065,(R (R Z4878 u39 39) u103 103),Z1065,Z1065⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5626 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z402,Z4074,Z402,Z402⟩,⟨Z1199,(R (R Z5031 u39 39) u103 103),Z1199,Z1199⟩,⟨Z1940,(R (R Z6342 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u56 Z2841 56),Z7550,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z557,Z4325,Z557,Z557⟩,⟨Z1385,(R Z5203 u84 84),Z1385,Z1385⟩,⟨(R u106 Z2188 106),Z6849,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7803,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z896,(R (R Z4760 u39 39) u103 103),Z896,Z896⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5438,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2435,(R Z7338 u24 24),Z2435,Z2435⟩⟩,⟨⟨Z295,Z3860,Z295,Z295⟩,⟨(R Z1121 u24 24),Z4925,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u100 Z1754 100),(R (R Z5790 u39 39) u103 103),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2591 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z480,Z4132,Z480,Z480⟩,⟨(R u93 Z1281 93),(R Z5077 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1966,Z6578,Z1966,Z1966⟩,⟨(R u113 Z2934 113),(R Z7611 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z580,Z4386,Z580,Z580⟩,⟨Z1408,Z5238,Z1408,Z1408⟩,⟨Z2235,(R (R Z6936 u16 16) u80 80),Z2235,Z2235⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z615,Z4518,Z615,Z615⟩,⟨(R u60 Z1428 60),(R Z5315 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u106 Z2281 106),(R (R Z7069 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨(R u100 Z174 100),Z3641,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z958,Z4800,Z958,Z958⟩,⟨(R u93 Z1590 93),Z5516,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z343,Z3992,Z343,Z343⟩,⟨Z1146,(R (R Z4958 u39 39) u103 103),Z1146,Z1146⟩,⟨(R u100 Z1855 100),Z6078,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2714 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z512,Z4211,Z512,Z512⟩,⟨Z1342,Z5115,Z1342,Z1342⟩,⟨(R u100 Z2074 100),(R (R Z6791 u16 16) u80 80),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u127 Z3044 127),(R Z7671 u24 24),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z718 u80 80),Z4604,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1468 29),(R Z5347 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z244,Z3719,Z244,Z244⟩,⟨Z998,(R (R Z4830 u39 39) u103 103),Z998,Z998⟩,⟨Z1643,Z5587,Z1643,Z1643⟩,⟨Z2522,(R (R (R Z7430 u16 16) u24 24) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z380,Z4054,Z380,Z380⟩,⟨Z1181,Z4991,Z1181,Z1181⟩,⟨Z1871,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1871,Z1871⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7509 u24 24),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z542,(R Z4266 u84 84),Z542,Z542⟩,⟨Z1359,Z5160,Z1359,Z1359⟩,⟨(R u106 Z2176 106),(R Z6822 u24 24),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7712,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3521,Z87,Z87⟩,⟨Z776,Z4742,Z776,Z776⟩,⟨(R u93 Z1494 93),Z5418,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z7297 u16 16) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z283,Z3773,Z283,Z283⟩,⟨(R u93 Z1082 93),Z4907,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5655 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4086,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1235,Z5059,Z1235,Z1235⟩,⟨Z1947,Z6378,Z1947,Z1947⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7560 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z561,Z4334,Z561,Z561⟩,⟨Z1391,Z5211,Z1391,Z1391⟩,⟨Z2197,Z6869,Z2197,Z2197⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7845 u64 64),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3579,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z906,Z4770,Z906,Z906⟩,⟨(R u93 Z1529 93),Z5449,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7351,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z299,Z3864,Z299,Z299⟩,⟨Z1127,Z4931,Z1127,Z1127⟩,⟨(R (R Z1787 u36 36) u39 39),Z5954,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u113 Z2605 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z488,Z4148,Z488,Z488⟩,⟨(R u93 Z1293 93),(R Z5083 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1970,Z6666,Z1970,Z1970⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z7629 u64 64),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R Z588 u16 16),Z4402,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1412,Z5247,Z1412,Z1412⟩,⟨Z2239,(R (R Z6943 u16 16) u80 80),Z2239,Z2239⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4523 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1432 60),(R Z5322 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2298 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u100 Z182 100),Z3647,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z979,(R (R Z4805 u39 39) u103 103),Z979,Z979⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5526,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2509 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4007,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1166,Z4967,Z1166,Z1166⟩,⟨(R u100 Z1859 100),Z6138,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2731 u125 125),Z7491,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z524,Z4220,Z524,Z524⟩,⟨Z1346,Z5121,Z1346,Z1346⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6795,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u60 Z3056 60),(R Z7679 u24 24),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z722,(R (R Z4628 u39 39) u103 103),Z722,Z722⟩,⟨(R u29 Z1474 29),(R Z5357 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7195 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z258,Z3739,Z258,Z258⟩,⟨Z1005,(R (R Z4841 u39 39) u103 103),Z1005,Z1005⟩,⟨(R Z1653 u80 80),Z5593,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2528 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z386,Z4062,Z386,Z386⟩,⟨Z1186,Z5003,Z1186,Z1186⟩,⟨(R u109 Z1906 109),(R (R Z6314 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2785 u126 126),Z7517,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z546,(R Z4280 u84 84),Z546,Z546⟩,⟨Z1369,(R Z5193 u84 84),Z1369,Z1369⟩,⟨(R u106 Z2180 106),(R (R Z6828 u24 24) u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7723,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3533,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4751,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1501 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z287,Z3826,Z287,Z287⟩,⟨Z1095,Z4912,Z1095,Z1095⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R Z5681 u39 39) u103 103),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2575,(R (R Z7454 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4090 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1250 u84 84) u120 120),Z5064,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1953,(R Z6450 u24 24),Z1953,Z1953⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z7571 u24 24),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z565,Z4346,Z565,Z565⟩,⟨Z1396,Z5217,Z1396,Z1396⟩,⟨Z2210,(R (R Z6886 u16 16) u80 80),Z2210,Z2210⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z927,Z4775,Z927,Z927⟩,⟨(R Z1552 u126 126),Z5459,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2466,(R (R Z7400 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z306,Z3874,Z306,Z306⟩,⟨Z1133,(R Z4939 u84 84),Z1133,Z1133⟩,⟨(R u100 Z1800 100),Z5978,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2615 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4160 u39 39) u103 103),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1316,Z5091,Z1316,Z1316⟩,⟨Z1974,Z6737,Z1974,Z1974⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z7638 u24 24),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z594,Z4426,Z594,Z594⟩,⟨Z1416,Z5253,Z1416,Z1416⟩,⟨(R u60 Z2248 60),Z6949,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3437,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4589 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1445,(R Z5331 u84 84),Z1445,Z1445⟩,⟨(R u45 Z2303 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3671,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z984 u84 84),Z4815,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5536,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2513 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z354,Z4016,Z354,Z354⟩,⟨(R Z1171 u24 24),Z4973,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u100 Z1863 100),Z6190,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u62 (R u56 Z2745 56) 62),Z7496,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z530,Z4231,Z530,Z530⟩,⟨Z1351,(R (R Z5130 u39 39) u103 103),Z1351,Z1351⟩,⟨(R u106 Z2164 106),(R Z6805 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z3066 60),(R (R Z7687 u24 24) u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z747 u16 16),Z4733,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1484 93),(R Z5367 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),Z7205,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z264,Z3759,Z264,Z264⟩,⟨Z1042,Z4854,Z1042,Z1042⟩,⟨(R Z1657 u80 80),Z5603,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2532 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z395,Z4066,Z395,Z395⟩,⟨Z1195,(R (R Z5021 u39 39) u103 103),Z1195,Z1195⟩,⟨Z1925,(R (R Z6330 u16 16) u80 80),Z1925,Z1925⟩,⟨(R u56 Z2794 56),Z7532,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z551,Z4313,Z551,Z551⟩,⟨Z1381,(R Z5197 u84 84),Z1381,Z1381⟩,⟨(R u106 Z2184 106),Z6832,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u127 Z3244 127),Z7771,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3540,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4755,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),Z5432,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z291,Z3830,Z291,Z291⟩,⟨(R Z1116 u24 24),(R Z4921 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u100 Z1750 100),Z5719,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2587 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z465,Z4100,Z465,Z465⟩,⟨Z1254,(R Z5073 u84 84),Z1254,Z1254⟩,⟨Z1960,Z6502,Z1960,Z1960⟩,⟨(R u113 Z2921 113),(R (R Z7577 u24 24) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z573,Z4370,Z573,Z573⟩,⟨Z1403,(R (R Z5227 u39 39) u103 103),Z1403,Z1403⟩,⟨Z2214,(R (R Z6932 u16 16) u80 80),Z2214,Z2214⟩,Z3323⟩⟩,⟨⟨⟨Z146,Z3617,Z146,Z146⟩,⟨(R Z932 u84 84),(R Z4785 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1556 29),(R (R Z5482 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2475,(R (R Z7404 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R Z322 u39 39),Z3878,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1137,(R (R (R Z4944 u39 39) u84 84) u103 103),Z1137,Z1137⟩,⟨(R u100 Z1847 100),Z6002,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7477 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z499,Z4195,Z499,Z499⟩,⟨Z1323,Z5097,Z1323,Z1323⟩,⟨(R u56 Z2044 56),(R (R Z6780 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7653 u24 24),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z601,Z4446,Z601,Z601⟩,⟨(R u60 Z1420 60),Z5263,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6954,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3397,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z612 u80 80),(R (R Z4483 u39 39) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1425,(R (R Z5287 u39 39) u103 103),Z1425,Z1425⟩,⟨Z2275,(R Z7030 u64 64),Z2275,Z2275⟩⟩,⟨⟨(R Z166 u36 36),Z3633,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z944,(R (R (R Z4791 u39 39) u84 84) u103 103),Z944,Z944⟩,⟨(R u93 Z1581 93),Z5512,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2485 u80 80),(R (R Z7409 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z332,(R Z3986 u84 84),Z332,Z332⟩,⟨Z1143,Z4954,Z1143,Z1143⟩,⟨(R u100 Z1852 100),(R (R Z6042 u16 16) u80 80),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2705 u61 61),(R (R Z7484 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u106 Z504 106),Z4206,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1336,(R (R Z5107 u39 39) u103 103),Z1336,Z1336⟩,⟨(R u100 Z2067 100),(R (R Z6786 u16 16) u80 80),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u127 Z3038 127),(R Z7664 u24 24),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z695 u16 16),Z4599,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5343 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),(R (R Z7117 u24 24) u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3689,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z992,Z4826,Z992,Z992⟩,⟨Z1637,(R (R Z5560 u39 39) u103 103),Z1637,Z1637⟩,⟨(R u113 Z2518 113),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4031,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1178,(R (R Z4983 u39 39) u103 103),Z1178,Z1178⟩,⟨(R u100 Z1868 100),Z6270,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u62 Z2754 62),(R Z7505 u24 24),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z537,(R Z4258 u84 84),Z537,Z537⟩,⟨Z1356,Z5142,Z1356,Z1356⟩,⟨(R u106 Z2172 106),Z6813,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7707,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3510,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z772 u80 80),Z4738,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1490 93),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z277,Z3764,Z277,Z277⟩,⟨(R u93 Z1070 93),Z4904,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5627 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4077,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1200,Z5042,Z1200,Z1200⟩,⟨Z1943,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1943,Z1943⟩,⟨(R u56 Z2843 56),(R Z7551 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z558,Z4326,Z558,Z558⟩,⟨Z1388,Z5208,Z1388,Z1388⟩,⟨Z2189,Z6850,Z2189,Z2189⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7806,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z897,Z4763,Z897,Z897⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5443,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2446,(R (R Z7342 u24 24) u64 64),Z2446,Z2446⟩⟩,⟨⟨Z296,Z3861,Z296,Z296⟩,⟨Z1122,Z4926,Z1122,Z1122⟩,⟨(R u106 Z1755 106),(R (R Z5791 u39 39) u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2602 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z481 u42 42),Z4134,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u93 Z1286 93),(R Z5079 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,Z6606,Z1967,Z1967⟩,⟨(R u113 Z2939 113),Z7618,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z581,(R (R Z4390 u39 39) u103 103),Z581,Z581⟩,⟨Z1409,(R (R Z5239 u39 39) u103 103),Z1409,Z1409⟩,⟨Z2236,(R (R Z6938 u16 16) u80 80),Z2236,Z2236⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z616 u80 80),Z4519,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1429 60),(R Z5316 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u106 (R u100 Z2283 100) 106),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u106 (R u100 Z2283 100) 106),(R u106 (R u100 Z2283 100) 106)⟩⟩,⟨⟨(R u100 Z176 100),Z3642,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z959,Z4801,Z959,Z959⟩,⟨(R u93 Z1591 93),Z5521,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z347,Z4001,Z347,Z347⟩,⟨Z1147,Z4960,Z1147,Z1147⟩,⟨(R u100 Z1856 100),(R (R Z6110 u16 16) u80 80),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2719 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z518,Z4217,Z518,Z518⟩,⟨Z1343,Z5116,Z1343,Z1343⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z3049 u124 124),(R (R Z7672 u24 24) u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z719 u80 80),(R (R Z4625 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5352 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z247,Z3729,Z247,Z247⟩,⟨Z999,Z4833,Z999,Z999⟩,⟨Z1645,Z5589,Z1645,Z1645⟩,⟨(R u49 Z2525 49),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z382,Z4055,Z382,Z382⟩,⟨Z1182,Z4993,Z1182,Z1182⟩,⟨(R u45 Z1879 45),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7511 u24 24) u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z543,(R Z4270 u84 84),Z543,Z543⟩,⟨Z1360,(R (R Z5166 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u106 Z2177 106),(R Z6823 u24 24),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7716,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3524,Z88,Z88⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4743 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1496 93),Z5419,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2364 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z284,Z3774,Z284,Z284⟩,⟨(R u93 Z1083 93),Z4908,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5658,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4087,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1241,Z5060,Z1241,Z1241⟩,⟨Z1948,Z6386,Z1948,Z1948⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7563 u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z562,Z4336,Z562,Z562⟩,⟨Z1393,Z5213,Z1393,Z1393⟩,⟨Z2198,(R Z6873 u64 64),Z2198,Z2198⟩,⟨(R u127 Z3300 127),(R Z7847 u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z907,Z4771,Z907,Z907⟩,⟨(R u93 Z1531 93),Z5455,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7372,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨Z1128,Z4932,Z1128,Z1128⟩,⟨(R (R Z1788 u36 36) u39 39),Z5958,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u113 Z2612 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u106 Z489 106),Z4156,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1304,Z5088,Z1304,Z1304⟩,⟨Z1971,(R (R Z6716 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u60 Z2950 60),(R Z7635 u24 24),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z590 u16 16),Z4404,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1413,Z5249,Z1413,Z1413⟩,⟨Z2240,(R (R Z6944 u16 16) u80 80),Z2240,Z2240⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3432,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4531,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1433 60),(R Z5327 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2299 45),(R (R Z7075 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u100 Z185 100),Z3649,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z980,Z4808,Z980,Z980⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5527,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2510 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4008,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1167,Z4968,Z1167,Z1167⟩,⟨(R u100 Z1860 100),Z6146,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2734,Z7492,Z2734,Z2734⟩⟩,⟨⟨Z525,(R (R Z4222 u39 39) u103 103),Z525,Z525⟩,⟨Z1347,Z5122,Z1347,Z1347⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6799,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z3060 60),(R (R Z7681 u24 24) u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3493,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z724,(R (R Z4630 u39 39) u103 103),Z724,Z724⟩,⟨(R u29 Z1475 29),(R Z5358 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2329,(R (R Z7197 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z261,Z3741,Z261,Z261⟩,⟨Z1009,Z4844,Z1009,Z1009⟩,⟨Z1654,Z5599,Z1654,Z1654⟩,⟨(R u49 Z2529 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z389,Z4063,Z389,Z389⟩,⟨Z1187,(R (R Z5004 u39 39) u103 103),Z1187,Z1187⟩,⟨(R u109 Z1917 109),(R (R Z6318 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2786 u120 120) u126 126),Z7522,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z547,(R (R (R Z4282 u39 39) u84 84) u103 103),Z547,Z547⟩,⟨Z1370,(R Z5194 u84 84),Z1370,Z1370⟩,⟨(R u106 Z2181 106),Z6829,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7726 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3534,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4752 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1502 29),Z5425,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),(R (R Z7302 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z288,Z3827,Z288,Z288⟩,⟨Z1102,(R (R Z4913 u39 39) u103 103),Z1102,Z1102⟩,⟨(R Z1735 u36 36),(R (R Z5682 u39 39) u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2576 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z455,(R (R Z4091 u39 39) u103 103),Z455,Z455⟩,⟨(R Z1251 u120 120),(R (R Z5065 u39 39) u103 103),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1954,(R Z6470 u24 24),Z1954,Z1954⟩,⟨Z2893,(R Z7572 u24 24),Z2893,Z2893⟩⟩,⟨⟨Z567,Z4347,Z567,Z567⟩,⟨Z1400,Z5223,Z1400,Z1400⟩,⟨Z2211,Z6890,Z2211,Z2211⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z929,(R (R Z4776 u39 39) u103 103),Z929,Z929⟩,⟨Z1553,(R (R Z5473 u39 39) u103 103),Z1553,Z1553⟩,⟨Z2469,(R (R Z7401 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z308,Z3875,Z308,Z308⟩,⟨Z1134,(R Z4940 u84 84),Z1134,Z1134⟩,⟨(R Z1817 u103 103),(R Z5982 u24 24),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2616 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z496,Z4168,Z496,Z496⟩,⟨Z1317,Z5093,Z1317,Z1317⟩,⟨Z1975,(R (R Z6749 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u60 Z2961 60),(R Z7640 u24 24),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z595,Z4435,Z595,Z595⟩,⟨(R u60 Z1417 60),Z5259,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2249,Z6950,Z2249,Z2249⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3451,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z671,(R (R Z4590 u39 39) u103 103),Z671,Z671⟩,⟨Z1451,(R Z5334 u84 84),Z1451,Z1451⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u1 Z200 1),Z3672,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z985 u84 84),Z4817,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5537,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z357,(R (R Z4017 u39 39) u103 103),Z357,Z357⟩,⟨(R Z1172 u24 24),Z4974,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u100 Z1864 100),Z6210,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u56 Z2746 56),(R Z7500 u64 64),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z531,Z4232,Z531,Z531⟩,⟨Z1352,Z5132,Z1352,Z1352⟩,⟨(R u106 Z2165 106),(R Z6806 u24 24),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u60 Z3067 60),Z7698,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z748 u16 16),Z4734,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5368 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7208,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z267,Z3760,Z267,Z267⟩,⟨(R u29 Z1044 29),(R (R Z4868 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1658 u80 80),(R (R Z5617 u39 39) u103 103),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2549 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z398,Z4069,Z398,Z398⟩,⟨Z1196,Z5023,Z1196,Z1196⟩,⟨Z1935,(R (R Z6334 u16 16) u80 80),Z1935,Z1935⟩,⟨(R u127 Z2828 127),Z7533,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z554,Z4314,Z554,Z554⟩,⟨Z1382,(R Z5199 u84 84),Z1382,Z1382⟩,⟨(R u106 Z2185 106),Z6833,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u127 Z3245 127),Z7776,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3559,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z883,Z4756,Z883,Z883⟩,⟨(R u29 Z1506 29),Z5434,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z7308 u24 24),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z292,Z3854,Z292,Z292⟩,⟨(R Z1117 u24 24),Z4922,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u100 Z1751 100),(R (R Z5726 u39 39) u103 103),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2588 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z470,Z4102,Z470,Z470⟩,⟨(R u29 Z1255 29),(R Z5074 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,Z6506,Z1962,Z1962⟩,⟨(R u113 Z2927 113),Z7581,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z574,Z4374,Z574,Z574⟩,⟨Z1404,Z5229,Z1404,Z1404⟩,⟨Z2224,(R (R Z6933 u16 16) u80 80),Z2224,Z2224⟩,Z3325⟩⟩,⟨⟨⟨Z158,Z3618,Z158,Z158⟩,⟨(R Z933 u84 84),(R Z4786 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1564 29),(R (R Z5483 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2478,(R (R Z7405 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R Z323 u39 39),Z3879,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1139,(R Z4946 u84 84),Z1139,Z1139⟩,⟨(R u100 Z1848 100),Z6006,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u106 Z500 106),Z4196,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1327,Z5102,Z1327,Z1327⟩,⟨Z2045,(R (R (R Z6781 u16 16) u24 24) u80 80),Z2045,Z2045⟩,⟨Z2999,(R (R Z7659 u24 24) u64 64),Z2999,Z2999⟩⟩,⟨⟨Z605,Z4470,Z605,Z605⟩,⟨Z1421,(R (R Z5277 u39 39) u103 103),Z1421,Z1421⟩,⟨(R u106 Z2269 106),(R Z6976 u24 24),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39032 ok39032)
