import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s28424 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 26941055131685) (lf 7896071238244798824472) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874309) (lf 1130537659237564472) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114734831) (lf 1071946878650286116) (lf 17114734831) (lf 17114734831))) (node (node (lf 84122371432583) (lf 1134990677303123992) (lf 84122371432583) (lf 84122371432583)) (node (lf 132503030849681) (lf 123159664394326) (lf 132503030849681) (lf 132503030849681)) (node (lf 14564352197) (lf 972852292208869384) (lf 14564352197) (lf 14564352197)) (node (lf 1112522164304265398) (lf 1107986671322398776) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10134659219) (lf 900825483422752832) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 8265060179407863906358) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389402717) (lf 972855590743752718) (lf 8389402717) (lf 8389402717)) (lf 3260675)) (node (node (lf 84122774184073) (lf 900815592649981998) (lf 84122774184073) (lf 84122774184073)) (node (lf 532543) (lf 1130504671069667342) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 1107967979624644630) (lf 7449944167) (lf 7449944167)) (lf 3375425))) (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 9371954879332323426328) (lf 130304007577741) (lf 130304007577741)) (node (lf 127556839309448) (lf 138004682096710) (lf 127556839309448) (lf 127556839309448)) (node (lf 62129722695729) (lf 9076897052742051069988) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624254603) (lf 14362001475) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 8855247897879028072492) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254295) (lf 7231790286609372577804) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338057388088) (lf 1062957271447371844) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10268876933) (lf 1135017070347386952) (lf 10268876933) (lf 10268876933)) (node (lf 3825639449) (lf 9298077857433082495048) (lf 3825639449) (lf 3825639449)) (node (lf 6510288977) (lf 738671708118220820) (lf 6510288977) (lf 6510288977)) (lf 3244301)) (node (node (lf 1540244) (lf 1135039057157390448) (lf 1540244) (lf 1540244)) (node (lf 11806208975238779568176) (lf 140754333892628) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1908841) (lf 747687702794911780) (lf 1908841) (lf 1908841)) (lf 3342663))) (node (node (node (lf 10000343173) (lf 109962102702152) (lf 10000343173) (lf 10000343173)) (node (lf 97318524510351) (lf 138550143057966) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947084) (lf 1130533264412213352) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1153054011731837160) (lf 1062946276331012144) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 95117487743109) (lf 864785690951942188) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973740181) (lf 8265060173910305767468) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401673) (lf 7231916387398939181068) (lf 5973401673) (lf 5973401673)) (node (lf 1153060609606910140) (lf 1098997064119550022) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 118207768879251) (lf 1135030259721961539) (lf 118207768879251) (lf 118207768879251)) (node (lf 417835) (lf 9298240000213807661152) (lf 417835) (lf 417835)) (node (lf 1990887) (lf 1153055654958497812) (lf 1990887) (lf 1990887)) (lf 3178789)) (node (node (lf 1351717) (lf 7084324427007554584600) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 1130537657895387172) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 8781442902787499622436) (lf 16040943787) (lf 16040943787)) (lf 3359067))) (node (node (node (lf 2617434119) (lf 878296495538143256) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959783715618958) (lf 117660629778496) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15973728398) (lf 6493992579054663139336) (lf 15973728398) (lf 15973728398)) (node (lf 1135041812513980596) (lf 1153052358302613552) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745239183) (lf 819754099167117364) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 8855446057362144362542) (lf 1499191) (lf 1499191)) (node (lf 123709622395033) (lf 738668409583337486) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304358904001) (lf 1108015258624950352) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1677910025) (lf 1134990678645768216) (lf 1677910025) (lf 1677910025)) (node (lf 8389140541) (lf 140754333794312) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 8560081966206000955414) (lf 7315693605) (lf 7315693605)) (lf 3178801)) (node (node (lf 100617059360903) (lf 6715425574329711493144) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027664485213765386246) (lf 1130511270421233712) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 139104127590573) (lf 8707745998485074772004) (lf 139104127590573) (lf 139104127590573)) (lf 3342697)))) (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 59926672416781) (lf 9371810764144247308312) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259970569) (lf 138001863278660) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718439) (lf 8560262117887677497380) (lf 17114718439) (lf 17114718439))) (node (node (lf 110511187370117) (lf 11544059948) (lf 110511187370117) (lf 110511187370117)) (node (lf 132504104607889) (lf 138553498501216) (lf 132504104607889) (lf 132504104607889)) (node (lf 16443449541) (lf 140746615734280) (lf 16443449541) (lf 16443449541)) (node (lf 7986913369) (lf 9076861034940148318264) (lf 7986913369) (lf 7986913369))) (node (node (lf 1220629) (lf 963875879145463872) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 9298059838636526469184) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523620447) (lf 1044913185855504398) (lf 8523620447) (lf 8523620447)) (lf 3350935)) (node (node (lf 119309428007063) (lf 900825488254632000) (lf 119309428007063) (lf 119309428007063)) (node (lf 8523341879) (lf 1130493676355878932) (lf 8523341879) (lf 8523341879)) (node (lf 7449927751) (lf 1098960780235767830) (lf 7449927751) (lf 7449927751)) (lf 3547567))) (node (node (node (lf 1089541) (lf 89620399390744) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 95669054717996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679563) (lf 138003205521488) (lf 1679563) (lf 1679563)) (node (lf 13577312605488510992432) (lf 828753596270444582) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1155085) (lf 15033983072) (lf 1155085) (lf 1155085)) (node (lf 64325255864371) (lf 7527136367765052981292) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151126) (lf 675616915288408076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072827) (lf 8560262135479863541828) (lf 2072827) (lf 2072827))) (node (node (lf 12147957909) (lf 1008918473160097859) (lf 12147957909) (lf 12147957909)) (node (lf 101717107974297) (lf 8855446071655795523656) (lf 101717107974297) (lf 101717107974297)) (node (lf 140752589668568) (lf 8560117993903508357140) (lf 140752589668568) (lf 140752589668568)) (lf 3244303)) (node (node (lf 1288081174635397134) (lf 100065759117336) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 141300197728441) (lf 1130538756467507222) (lf 141300197728441) (lf 141300197728441)) (node (lf 132506789404873) (lf 8707610890496253411364) (lf 132506789404873) (lf 132506789404873)) (lf 3457357))) (node (node (node (lf 11074117765) (lf 117657408553027) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221927) (lf 109963242962996) (lf 131403519221927) (lf 131403519221927)) (node (lf 112713566560397) (lf 140754334580840) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986913395) (lf 1071953475720052784) (lf 7986913395) (lf 7986913395))) (node (node (lf 112711552868493) (lf 918828887084392492) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702859493557) (lf 9298167914032467279916) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510288921) (lf 1044912086343876620) (lf 6510288921) (lf 6510288921)) (node (lf 14093884496544902398014) (lf 1108013059601662022) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 118209782145171) (lf 1144052852273938499) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548459) (lf 1130494775062216712) (lf 1548459) (lf 1548459)) (node (lf 1925315) (lf 7231862349700968775702) (lf 1925315) (lf 1925315)) (lf 3309861)) (node (node (lf 10773348923200854310916) (lf 8855211858086892765208) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 1130504672680280102) (lf 1613893) (lf 1613893)) (node (lf 68727060930637) (lf 7231952429390097743908) (lf 68727060930637) (lf 68727060930637)) (lf 3318163))) (node (node (node (lf 10134560903) (lf 819738699561877528) (lf 10134560903) (lf 10134560903)) (node (lf 62125695688749) (lf 139650862661696) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 828737102924939272) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800631) (lf 882806687403638840) (lf 8523800631) (lf 8523800631))) (node (node (lf 79724190736521) (lf 1008905283517022260) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633159703) (lf 7379562419573154644020) (lf 65424633159703) (lf 65424633159703)) (node (lf 761931) (lf 8781388847497343172622) (lf 761931) (lf 761931)) (node (lf 141304224555201) (lf 8707908156658962727000) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 48929945346057) (lf 13422952520) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559221) (lf 1130500272888872972) (lf 12953559221) (lf 12953559221)) (node (lf 15906709733) (lf 828744799506333718) (lf 15906709733) (lf 15906709733)) (lf 3326257)) (node (node (lf 1035923583015338118) (lf 7896017195049270280216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 1130531061630828592) (lf 1646665) (lf 1646665)) (node (lf 8855504637150434525356) (lf 1153029267752779812) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3162479)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 9298077831044803428376) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333745161) (lf 1130534361507938372) (lf 57730333745161) (lf 57730333745161)) (node (lf 1974385) (lf 9076770951952484466724) (lf 1974385) (lf 1974385))) (node (node (lf 900799099506311300) (lf 12215148598) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1080969475564880016) (lf 139654889193596) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 134154915823812) (lf 1107960283043332104) (lf 134154915823812) (lf 134154915823812)) (node (lf 7986683961) (lf 107757508804676) (lf 7986683961) (lf 7986683961))) (node (node (lf 10182836929063844724740) (lf 1135012667535679552) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653868811560468630) (lf 9298122889031309770816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1040479) (lf 1153051256509267982) (lf 1040479) (lf 1040479)) (lf 3178761)) (node (node (lf 119309428007049) (lf 918844284810657864) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575607) (lf 1130511268542185492) (lf 12953575607) (lf 12953575607)) (node (lf 6912794663) (lf 8707836062781040951318) (lf 6912794663) (lf 6912794663)) (lf 3260741))) (node (node (node (lf 4630585349) (lf 94568939913260) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 123156845821996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 138005084799056) (lf 1679437) (lf 1679437)) (node (lf 141303419363565) (lf 9076861025044543668262) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9887797121270128132100) (lf 16913031292) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638464533) (lf 9298023798844391161900) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 7231862344203410636812) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 9076861041537218084932) (lf 2072701) (lf 2072701))) (node (node (lf 47830433718291) (lf 1135019269370642508) (lf 47830433718291) (lf 47830433718291)) (node (lf 864792845495992472) (lf 8855401037858544992332) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 876645) (lf 1062930883168305172) (lf 876645) (lf 876645)) (lf 3277077)) (node (node (lf 6510092313) (lf 117657945423896) (lf 6510092313) (lf 6510092313)) (node (lf 9445602264933595545776) (lf 1130504672546062372) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108541542600) (lf 1153012775078117412) (lf 128108541542600) (lf 128108541542600)) (lf 3244369))) (node (node (node (lf 1105927) (lf 131954482741360) (lf 1105927) (lf 1105927)) (node (lf 96218744414351) (lf 139650057355316) (lf 96218744414351) (lf 96218744414351)) (node (lf 129756131049612) (lf 140754334613612) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007157) (lf 8707908134668730171440) (lf 2007157) (lf 2007157))) (node (node (lf 7527046280383705464964) (lf 1080971124496269356) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915996881045) (lf 7379562416274619760686) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384969) (lf 666610815545278478) (lf 14564384969) (lf 14564384969)) (node (lf 141304358953183) (lf 1044953867785797712) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 963870386017198226) (lf 783709907710230552) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 2056383) (lf 137997836664840) (lf 2056383) (lf 2056383)) (node (lf 8929278100447367282850) (lf 8560027923010472411158) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227943)) (node (node (lf 810742502000967812) (lf 6715398552731947221016) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11953940559313576148996) (lf 1130522264866586662) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 110016382146554406048989228) (lf 8560118002699601379364) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3514795))) (node (node (node (lf 11208417415) (lf 918841536568459288) (lf 11208417415) (lf 11208417415)) (node (lf 1369155862660497452) (lf 131954818023496) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1513271053890756684) (lf 1153022668803866632) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 65428660084791) (lf 972878680487936056) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 79724123619464) (lf 1135006070465912884) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107957911) (lf 8265060178308352278580) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827027) (lf 9076590795872761413646) (lf 1827027) (lf 1827027)) (node (lf 1157564759124213952) (lf 1153055659521900632) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 5972893717) (lf 16107307120) (lf 5972893717) (lf 5972893717)) (node (lf 12685058221) (lf 137998105182220) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 882787995705966614) (lf 16443613413) (lf 16443613413)) (lf 3408183)) (node (node (lf 3020251147) (lf 9371756720948718764056) (lf 3020251147) (lf 3020251147)) (node (lf 40136939708425) (lf 140754334122032) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 1062939679261245476) (lf 1957999) (lf 1957999)) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 9298122867041077215256) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 16844980294) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856913489) (lf 9003056033251550101540) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1138699) (lf 13690830883) (lf 1138699) (lf 1138699)) (node (lf 3557187603) (lf 8855220876281263800364) (lf 3557187603) (lf 3557187603)) (node (lf 134154915709076) (lf 9076861008551869251592) (lf 134154915709076) (lf 134154915709076)) (node (lf 7047159865) (lf 1107993268392083524) (lf 7047159865) (lf 7047159865))) (node (node (lf 10268876947) (lf 918844286085726280) (lf 10268876947) (lf 10268876947)) (node (lf 4362543159) (lf 9298239982621621616704) (lf 4362543159) (lf 4362543159)) (node (lf 1827031) (lf 6125057704176870785044) (lf 1827031) (lf 1827031)) (lf 3293449)) (node (node (lf 972878684850651272) (lf 1144024266179592264) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17114325175) (lf 1130531059751780372) (lf 17114325175) (lf 17114325175)) (node (lf 16577847527) (lf 1153051257046138902) (lf 16577847527) (lf 16577847527)) (lf 3211591))) (node (node (node (lf 2483200005) (lf 100066498052150) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060943) (lf 100067235512366) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 1130533263338471512) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419347177) (lf 8707691961886615994416) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 112709673787531) (lf 878297596391964716) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987297813) (lf 8855337969871575646252) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568621101206) (lf 8560027917512914272268) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 14020088513050138345532) (lf 134148203872326) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3691175943) (lf 1135024762163740739) (lf 3691175943) (lf 3691175943)) (node (lf 499763) (lf 9372026965513663807564) (lf 499763) (lf 499763)) (node (lf 1990885) (lf 8707908119275567382548) (lf 1990885) (lf 1990885)) (lf 3359007)) (node (node (lf 1351843) (lf 139648178307096) (lf 1351843) (lf 1351843)) (node (lf 1153027620096901296) (lf 1130522264732368932) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449976939) (lf 792723699739787300) (lf 7449976939) (lf 7449976939)) (lf 3424599))) (node (node (node (lf 4764803079) (lf 139651064135806) (lf 4764803079) (lf 4764803079)) (node (lf 7010555477762724118670) (lf 123157516910646) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15973728458) (lf 140754334679156) (lf 15973728458) (lf 15973728458)) (node (lf 139104664576181) (lf 9003074054247129382960) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 96216999387275) (lf 1144008871808360492) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424759956) (lf 7896107279136445759534) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441666201) (lf 6493992582353198022670) (lf 119311441666201) (lf 119311441666201)) (node (lf 9408965512754617893054) (lf 1108013059601662032) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1677910037) (lf 900803498022076440) (lf 1677910037) (lf 1677910037)) (node (lf 1126004373065187498) (lf 1130533257969762312) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 7047258181) (lf 9076536757075279380502) (lf 7047258181) (lf 7047258181)) (lf 3375405)) (node (node (lf 1368103) (lf 7895990173451506008088) (lf 1368103) (lf 1368103)) (node (lf 13490495621) (lf 1130537658029604902) (lf 13490495621) (lf 13490495621)) (node (lf 132507057823949) (lf 882795691616272420) (lf 132507057823949) (lf 132507057823949)) (lf 3178857))) (node (node (node (lf 1188989884648439812) (lf 1008889885857701912) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 106114751783085) (lf 123158993305676) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761491) (lf 8560172030501967134728) (lf 1761491) (lf 1761491)) (node (lf 140204310192311) (lf 972878680488017976) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 96766755176584) (lf 1008906383028650038) (lf 96766755176584) (lf 96766755176584)) (node (lf 135802505339063) (lf 9298239976024551850036) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056403) (lf 882783596988366862) (lf 2056403) (lf 2056403)) (node (lf 3162371) (lf 9076870070726705397868) (lf 3162371) (lf 3162371))) (node (node (lf 5972893705) (lf 900814493138354220) (lf 5972893705) (lf 5972893705)) (node (lf 16980091053) (lf 1130537656284774412) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 972859988790263830) (lf 16443547813) (lf 16443547813)) (lf 3359035)) (node (node (lf 11745452171) (lf 8855256894083166552088) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745223) (lf 1130522266074546232) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503584177088541540398) (lf 140748494782500) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3252619))))) (node (node (node (node (node (lf 90117) (lf 3473785) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 8265006119719660945432) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 1130538758749208632) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735727) (lf 1098968476817162276) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 110510650499207) (lf 1135014318682636312) (lf 110510650499207) (lf 110510650499207)) (node (lf 106114751766673) (lf 131955757547606) (lf 106114751766673) (lf 106114751766673)) (node (lf 16443449555) (lf 1044909887320539144) (lf 16443449555) (lf 16443449555)) (node (lf 1144050110474928310) (lf 140749837041720) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12013723795) (lf 900827140743299136) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 8265105215404137693238) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369933) (lf 1044913185855422478) (lf 8389369933) (lf 8389369933)) (lf 3293443)) (node (node (lf 101715094462613) (lf 864790094165835828) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523358271) (lf 1130511268139532302) (lf 8523358271) (lf 8523358271)) (node (lf 7986815079) (lf 972859988790345750) (lf 7986815079) (lf 7986815079)) (lf 3408193))) (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 9298239960631389061144) (lf 103915460010125) (lf 103915460010125)) (node (lf 127557845983368) (lf 138005084799046) (lf 127557845983368) (lf 127557845983368)) (node (lf 62129722499121) (lf 1153056755543883812) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11476787339) (lf 14362894422) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 9297969755648862617644) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426780905495) (lf 6051207673089068548108) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693417238545760312) (lf 1098986069003206724) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12147957909) (lf 1144024264971190339) (lf 12147957909) (lf 12147957909)) (node (lf 4362543129) (lf 9371864833728054919240) (lf 4362543129) (lf 4362543129)) (node (lf 12986944728738600517712) (lf 7969732111551181389844) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326221)) (node (node (lf 1540236) (lf 94568200896536) (lf 1540236) (lf 1540236)) (node (lf 141300197744825) (lf 137998776188950) (lf 141300197744825) (lf 141300197744825)) (node (lf 7584161895) (lf 747687703466000420) (lf 7584161895) (lf 7584161895)) (lf 3457353))) (node (node (node (lf 11074084997) (lf 109964250185800) (lf 11074084997) (lf 11074084997)) (node (lf 131403519221931) (lf 139649654702126) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939107644646129676) (lf 1130534363923857512) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1085498367919587504) (lf 140749300088880) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 112709673787525) (lf 878307491996762156) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702591025331) (lf 8855355984270085161004) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106505241) (lf 792710504929165324) (lf 48934106505241) (lf 48934106505241)) (node (lf 1139548161054703804) (lf 1108004263508508742) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 100615582834823) (lf 1144037459110920259) (lf 100615582834823) (lf 100615582834823)) (node (lf 11585104751533025017898) (lf 9372081028500401651824) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1892547) (lf 6125057705276382412822) (lf 1892547) (lf 1892547)) (lf 3195173)) (node (node (lf 29140078338053) (lf 7527046284777389129752) (lf 29140078338053) (lf 29140078338053)) (node (lf 1614019) (lf 1130538757407031332) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 9002803831672416895012) (lf 1941613) (lf 1941613)) (lf 3391835))) (node (node (node (lf 4764917767) (lf 810737553325326360) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 123158187999296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395977) (lf 738665111048454152) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 1153055656837546032) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 864790088998453300) (lf 11745222795) (lf 11745222795)) (node (lf 31339772698647) (lf 9371954891426951331886) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008925627905540248) (lf 7969732108252646506510) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304358772929) (lf 140753326932048) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3825410071) (lf 1143997877900525592) (lf 3825410071) (lf 3825410071)) (node (lf 4094074925) (lf 1130484879725854732) (lf 4094074925) (lf 4094074925)) (node (lf 7852564549) (lf 8707655918795945803798) (lf 7852564549) (lf 7852564549)) (lf 3211569)) (node (node (lf 127005875364007) (lf 7084360455804573614104) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736542807803314182) (lf 138000521019440) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130307497500845) (lf 8781532974780047196196) (lf 130307497500845) (lf 130307497500845)) (lf 3195245)))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 59926403915789) (lf 8855337958876459368472) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333810761) (lf 1130522266879852612) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911023) (lf 8707836070477622345764) (lf 16040911023) (lf 16040911023))) (node (node (lf 110511187435657) (lf 13087637548) (lf 110511187435657) (lf 110511187435657)) (node (lf 864788446912544912) (lf 139653010145376) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564237461) (lf 972852292208951304) (lf 14564237461) (lf 14564237461)) (node (lf 7986913337) (lf 1153051259327840312) (lf 7986913337) (lf 7986913337))) (node (node (lf 29138736029715) (lf 1008911876090257472) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076653869361651925142) (lf 8265060184905422045248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 8560262105793049591822) (lf 794719) (lf 794719)) (lf 3449251)) (node (node (lf 101715094446217) (lf 918839886764146752) (lf 101715094446217) (lf 101715094446217)) (node (lf 516143) (lf 1130494775867523092) (lf 516143) (lf 516143)) (node (lf 7449927719) (lf 1107967979624726550) (lf 7449927719) (lf 7449927719)) (lf 3178821))) (node (node (node (lf 872488965) (lf 83572547936280) (lf 872488965) (lf 872488965)) (node (lf 8707655931444491223180) (lf 98967589650476) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 138004279394384) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510795824) (lf 1153022670817132582) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 42334217674763) (lf 16107462768) (lf 42334217674763) (lf 42334217674763)) (node (lf 29140480991253) (lf 7896071249239915102252) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215052822) (lf 6125057699778824273932) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2089211) (lf 8707908145663846449220) (lf 2089211) (lf 2089211))) (node (node (lf 1220741) (lf 1080976068271767619) (lf 1220741) (lf 1220741)) (node (lf 106115288719513) (lf 9298239987019668127816) (lf 106115288719513) (lf 106115288719513)) (node (lf 17181712606) (lf 8707745989688981749780) (lf 17181712606) (lf 17181712606)) (lf 3391763)) (node (node (lf 532505) (lf 105563317338136) (lf 532505) (lf 532505)) (node (lf 141300197728433) (lf 140754333909014) (lf 141300197728433) (lf 141300197728433)) (node (lf 1080992019110461640) (lf 8781397866791225835556) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490125))) (node (node (node (lf 13221601413) (lf 123156242235488) (lf 13221601413) (lf 13221601413)) (node (lf 105015240155279) (lf 112162266251316) (lf 105015240155279) (lf 105015240155279)) (node (lf 130305886822541) (lf 1130534364192292972) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 140749300170800) (lf 16577896691) (lf 16577896691))) (node (node (lf 11610988677) (lf 918841537910636588) (lf 11610988677) (lf 11610988677)) (node (lf 101716973625493) (lf 9372026947921477763116) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973286937) (lf 1071933684510752780) (lf 5973286937) (lf 5973286937)) (node (lf 14093884496544365527102) (lf 140753058463814) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 118209782145159) (lf 1144052856904466556) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056381) (lf 1130500272620437512) (lf 2056381) (lf 2056381)) (node (lf 1925283) (lf 738672806958759958) (lf 1925283) (lf 1925283)) (lf 3326245)) (node (node (lf 10773348927598900822020) (lf 9297933715856727310360) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940561512800755778) (lf 1130511269750145062) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 68727060930605) (lf 828752496087728164) (lf 68727060930605) (lf 68727060930605)) (lf 3375457))) (node (node (node (lf 11208302727) (lf 864774695835664408) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446959) (lf 112163608428616) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716473473078755400) (lf 828737103596027912) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7986798679) (lf 8560172056890246201400) (lf 7986798679) (lf 7986798679))) (node (node (lf 97316511015053) (lf 1008905279020490804) (lf 97316511015053) (lf 97316511015053)) (node (lf 93696104730989123407855654) (lf 8265006135112823734324) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778315) (lf 9002749776382260445198) (lf 778315) (lf 778315)) (node (lf 141303419248833) (lf 9076843038133824847960) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 48932092846103) (lf 13691387980) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559213) (lf 1130504670935449612) (lf 12953559213) (lf 12953559213)) (node (lf 16443580645) (lf 828744800177422358) (lf 16443580645) (lf 16443580645)) (lf 3375413)) (node (node (lf 1035927981061849222) (lf 8264952076524132401176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 1130533260654116912) (lf 44535120453701) (lf 44535120453701)) (node (lf 9298240007368015970476) (lf 90165322760228) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3244399)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 9371864807339775852568) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 99135754527527676485877828) (lf 1130537660042870852) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129856946281) (lf 1153040262869221412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 900803497552822404) (lf 12886237248) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1080969475564863632) (lf 7379481350381815316524) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 118761350267028) (lf 8560262102494514708488) (lf 118761350267028) (lf 118761350267028)) (node (lf 7852597337) (lf 972885277557702724) (lf 7852597337) (lf 7852597337))) (node (node (lf 1243022086067363844) (lf 1135014321366990912) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1515577) (lf 8855446067257749012544) (lf 1515577) (lf 1515577)) (node (lf 15101321431) (lf 6051207677487115059220) (lf 15101321431) (lf 15101321431)) (lf 3211529)) (node (node (lf 972861642219094152) (lf 1008916277358231624) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575599) (lf 137998641971220) (lf 12953575599) (lf 12953575599)) (node (lf 16040927463) (lf 8707908120375079010326) (lf 16040927463) (lf 16040927463)) (lf 3293509))) (node (node (node (lf 1409392645) (lf 95668451541038) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 131952938975276) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 138005219033168) (lf 59928820162629) (lf 59928820162629)) (node (lf 141303419363561) (lf 1153051258119880742) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1207006484530044932) (lf 17046986878) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 64325255864357) (lf 9371810775139363586092) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568621101266) (lf 738667309400621068) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 14020088513050675347548) (lf 118753162035270) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3691192343) (lf 1144026468625399884) (lf 3691192343) (lf 3691192343)) (node (lf 101717040857240) (lf 8855446073854818779212) (lf 101717040857240) (lf 101717040857240)) (node (lf 106994141370981130044981282) (lf 1107966880113098772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293461)) (node (node (lf 158336117375000) (lf 123155503644696) (lf 158336117375000) (lf 158336117375000)) (node (lf 1153027620231151800) (lf 1130511269615927332) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131957033582792) (lf 6789194542823244169252) (lf 131957033582792) (lf 131957033582792)) (lf 3342673))) (node (node (node (lf 1006706695) (lf 138551552508028) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971431) (lf 105565330604086) (lf 131403384971431) (lf 131403384971431)) (node (lf 129756131000460) (lf 1130538762373087342) (lf 129756131000460) (lf 129756131000460)) (node (lf 7852679221) (lf 8781695110963702595632) (lf 7852679221) (lf 7852679221))) (node (node (lf 1171471) (lf 1135001675037114412) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 8265006131814288850990) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384921) (lf 8559955861018387841038) (lf 14564384921) (lf 14564384921)) (node (lf 141304358887615) (lf 1108004263508508752) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 7896026202252887867526) (lf 810731505474502680) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466539) (lf 137997836746760) (lf 1466539) (lf 1466539)) (node (lf 1876069) (lf 8707601875600417259542) (lf 1876069) (lf 1876069)) (lf 3260711)) (node (node (lf 1026919682631049378) (lf 7084333434206809341976) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11953940561512599404548) (lf 1130531060959739942) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132507057873101) (lf 8707691955289546227748) (lf 132507057873101) (lf 132507057873101)) (lf 3162467))) (node (node (node (lf 1122313) (lf 963853888912908312) (lf 1122313) (lf 1122313)) (node (lf 11216124835161333678124) (lf 138551887888456) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1513271053890756680) (lf 882780298453483528) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 69826975031351) (lf 1044936275599605816) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 792713258540826760) (lf 1144013269854871604) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 135802102669491) (lf 8855355988668131672116) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827019) (lf 828740401459822606) (lf 1827019) (lf 1827019)) (node (lf 9482770506746634698944) (lf 8781713156148537688168) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 31337759285257) (lf 16912613500) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548469) (lf 1130531059214909452) (lf 1548469) (lf 1548469)) (node (lf 15906676933) (lf 8560172038198548529174) (lf 15906676933) (lf 15906676933)) (lf 3424567)) (node (node (lf 7181017131) (lf 7084369463003828371480) (lf 7181017131) (lf 7181017131)) (node (lf 48933703852103) (lf 1130511270958104632) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826572574767) (lf 1071946878650204196) (lf 69826572574767) (lf 69826572574767)) (lf 3408241)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 9371909843336049639448) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906121) (lf 138003205521478) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129856913457) (lf 9076843009546522525732) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1006739467) (lf 13691543628) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 7084360466799689891884) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 1153056753664835592) (lf 1761367) (lf 1761367)) (node (lf 1693418338862825560) (lf 140750642266180) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 12147925139) (lf 918844288233209928) (lf 12147925139) (lf 12147925139)) (node (lf 3825655833) (lf 9372081002112122585152) (lf 3825655833) (lf 3825655833)) (node (lf 17114587351) (lf 6493992585651732906004) (lf 17114587351) (lf 17114587351)) (lf 3326217)) (node (node (lf 12684796045) (lf 1080976070419546188) (lf 12684796045) (lf 12684796045)) (node (lf 17114325167) (lf 1130533258775068692) (lf 17114325167) (lf 17114325167)) (node (lf 16040911015) (lf 6494001601647080685604) (lf 16040911015) (lf 16040911015)) (lf 3227975))) (node (node (node (lf 4630683653) (lf 105564056191040) (lf 4630683653) (lf 4630683653)) (node (lf 61026049777679) (lf 105564793733166) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 1130537661385048152) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057856689) (lf 1153022671488221232) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11610988683) (lf 810742501865848876) (lf 11610988683) (lf 11610988683)) (node (lf 93091568025198314593337380) (lf 9298059827641410191404) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951382) (lf 8707601870102859120652) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852565098911132447113276) (lf 135247849717830) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5838921751) (lf 1144031961552699459) (lf 5838921751) (lf 5838921751)) (node (lf 499755) (lf 9372081008709192351820) (lf 499755) (lf 499755)) (node (lf 1876163) (lf 9076843000750429503508) (lf 1876163) (lf 1876163)) (lf 3490079)) (node (node (lf 1368227) (lf 6420241640352802766872) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 1130531060825522212) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 7969786163542802956324) (lf 16040960235) (lf 16040960235)) (lf 3490135))) (node (node (node (lf 1543626759) (lf 10939990040) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959783715651750) (lf 139650191573046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14899822734) (lf 140754334695542) (lf 14899822734) (lf 14899822734)) (node (lf 16980549861) (lf 9076861030542101807152) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956875) (lf 1144021519279570988) (lf 9731956875) (lf 9731956875)) (node (lf 9002839869819446395028) (lf 9298059828740921819182) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272265) (lf 6789140487533087719438) (lf 15101272265) (lf 15101272265)) (node (lf 141304359002337) (lf 140753058463824) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 13745439023113) (lf 918817896531591192) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 1130534357481406472) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 1153011674626949142) (lf 7047258149) (lf 7047258149)) (lf 3391789)) (node (node (lf 10847144907794593103878) (lf 8855220865286147522584) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758931077) (lf 1130538757541249062) (lf 13758931077) (lf 13758931077)) (node (lf 139104396091597) (lf 882795692287361060) (lf 139104396091597) (lf 139104396091597)) (lf 3211625))) (node (node (node (lf 9740205143286557491204) (lf 1080953530968047640) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318524526737) (lf 131955086458956) (lf 97318524526737) (lf 97318524526737)) (node (lf 1990867) (lf 8707745983091911983112) (lf 1990867) (lf 1990867)) (node (lf 1144050111280365782) (lf 1044936275599687736) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1204243) (lf 1008906378532118582) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 9372026952319524274228) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056395) (lf 882783597659455502) (lf 2056395) (lf 2056395)) (node (lf 3187075) (lf 9076897092324469669996) (lf 3187075) (lf 3187075))) (node (node (lf 5973155865) (lf 918828891647868972) (lf 5973155865) (lf 5973155865)) (node (lf 2072765) (lf 1130538755796418572) (lf 2072765) (lf 2072765)) (node (lf 15369543845) (lf 1044917583901933590) (lf 15369543845) (lf 15369543845)) (lf 3391803)) (node (node (lf 15772016811) (lf 9297978751853001097240) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964745) (lf 1130531062167699512) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194347) (lf 972867685371740196) (lf 16175194347) (lf 16175194347)) (lf 3375481))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 8855301930079440338968) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745221) (lf 140754334187576) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175194287) (lf 1107975676206120996) (lf 16175194287) (lf 16175194287))) (node (node (lf 84122371432581) (lf 1143997876692082712) (lf 84122371432581) (lf 84122371432581)) (node (lf 132504104607917) (lf 139652339056726) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564352149) (lf 1062924286098456584) (lf 14564352149) (lf 14564352149)) (node (lf 9372058511608756486326) (lf 8560262128882793775160) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14161207443) (lf 918839882200670272) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 9371954895824997842998) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 1098956382189174798) (lf 1826911) (lf 1826911)) (lf 3318163)) (node (node (lf 101715094462601) (lf 900818891184865332) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309039) (lf 137998239318030) (lf 4228309039) (lf 4228309039)) (node (lf 7047274567) (lf 1044917583902015510) (lf 7047274567) (lf 7047274567)) (lf 3473729))) (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 9372026936926361485336) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296242312) (lf 138005219033158) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 62129454063665) (lf 9076590809066900946982) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624270987) (lf 15033720928) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 8264961094718503436332) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 7231799293808627335180) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1024123) (lf 1107993268392165444) (lf 1024123) (lf 1024123))) (node (node (lf 1253525) (lf 1144024269602144328) (lf 1253525) (lf 1253525)) (node (lf 11511056563710617616408) (lf 8265105225299742343240) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 141302345490649) (lf 8560027921910960783380) (lf 141302345490649) (lf 141302345490649)) (lf 3162383)) (node (node (lf 12617678988) (lf 95667712540696) (lf 12617678988) (lf 12617678988)) (node (lf 141300197744817) (lf 137998776270870) (lf 141300197744817) (lf 141300197744817)) (node (lf 7584161865) (lf 7969741127546529169444) (lf 7584161865) (lf 7584161865)) (lf 3375437))) (node (node (node (lf 13221568645) (lf 112159850332227) (lf 13221568645) (lf 13221568645)) (node (lf 105015240155303) (lf 100067638165556) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114897932) (lf 1130537662458789992) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1153054011731804336) (lf 1044931877553176624) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 11611021453) (lf 900827139401121836) (lf 11611021453) (lf 11611021453)) (node (lf 103916265447589) (lf 9371864818334892130348) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401625) (lf 8707745985290935238668) (lf 5973401625) (lf 5973401625)) (node (lf 2089087) (lf 140751984590918) (lf 2089087) (lf 2089087))) (node (node (lf 118207768879239) (lf 1135039060579942512) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564861) (lf 1130480481410842632) (lf 1564861) (lf 1564861)) (node (lf 1892515) (lf 6493992586751244533782) (lf 1892515) (lf 1892515)) (lf 3227941)) (node (node (lf 55528894341157) (lf 7895981166252251250712) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663171) (lf 140754334023716) (lf 1663171) (lf 1663171)) (node (lf 68727060930667) (lf 9076590807967389319204) (lf 68727060930667) (lf 68727060930667)) (lf 3440987))) (node (node (node (lf 4765048839) (lf 810731500307120152) (lf 4765048839) (lf 4765048839)) (node (lf 1450033) (lf 131954281152576) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 1153018270757289992) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800691) (lf 1153056756349190192) (lf 8523800691) (lf 8523800691))) (node (node (lf 11745222791) (lf 900827139937992756) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508519) (lf 7084369478396991160372) (lf 65424767508519) (lf 65424767508519)) (node (lf 778333) (lf 8560027918612425900046) (lf 778333) (lf 778333)) (node (lf 141304224686305) (lf 140753863868496) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 5972893719) (lf 12080775220) (lf 5972893719) (lf 5972893719)) (node (lf 8389107765) (lf 1130493675819008012) (lf 8389107765) (lf 8389107765)) (node (lf 7852564517) (lf 9076590800270807924758) (lf 7852564517) (lf 7852564517)) (lf 3244337)) (node (node (lf 819750800901554310) (lf 7379508360984463310872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 138000521101360) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9298240007368016167116) (lf 9002893903664964468772) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3244397)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 7896125281440327368728) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933703852041) (lf 1130531062973005892) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718383) (lf 8781623046772594769956) (lf 17114718383) (lf 17114718383))) (node (node (lf 684626317392527492) (lf 11678277678) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1080969475564880044) (lf 138554572243056) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16443449493) (lf 1044909887320621064) (lf 16443449493) (lf 16443449493)) (node (lf 7986815065) (lf 1153052358839484472) (lf 7986815065) (lf 7986815065))) (node (node (lf 10182836929063844724740) (lf 1008913531800387648) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076626847213796245654) (lf 8855355995265201438784) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523604055) (lf 8707908115977032499214) (lf 8523604055) (lf 8523604055)) (lf 3482023)) (node (node (lf 119307280490633) (lf 1080969473349779520) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523341871) (lf 1130500273425743892) (lf 8523341871) (lf 8523341871)) (node (lf 7986798663) (lf 140747555340310) (lf 7986798663) (lf 7986798663)) (lf 3195205))) (node (node (node (lf 1409359877) (lf 107212585435160) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 109962706092076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1925323) (lf 138004547862608) (lf 1925323) (lf 1925323)) (node (lf 13577312604388730732592) (lf 1062940778772955174) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1206988890263601156) (lf 16107724912) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 64324987412517) (lf 8265006130714777223212) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748119) (lf 6493992581253686394892) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056435) (lf 9076843027138708570180) (lf 2056435) (lf 2056435))) (node (node (lf 1482901) (lf 1080976073842098252) (lf 1482901) (lf 1482901)) (node (lf 106115288703129) (lf 9372026963314640552008) (lf 106115288703129) (lf 106115288703129)) (node (lf 17181712600) (lf 1062930883168223252) (lf 17181712600) (lf 17181712600)) (lf 3178773)) (node (node (lf 794649) (lf 109961363914776) (lf 794649) (lf 794649)) (node (lf 141300197695665) (lf 1130494776941264932) (lf 141300197695665) (lf 141300197695665)) (node (lf 131957033582820) (lf 9002758795676143108132) (lf 131957033582820) (lf 131957033582820)) (lf 3178833))) (node (node (node (lf 11074183301) (lf 123154966773827) (lf 11074183301) (lf 11074183301)) (node (lf 131404458762415) (lf 123157382692916) (lf 131404458762415) (lf 131404458762415)) (node (lf 129756131049668) (lf 1130537662727225452) (lf 129756131049668) (lf 129756131049668)) (node (lf 16577880275) (lf 8560262124484747264048) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758472325) (lf 963864884029186092) (lf 13758472325) (lf 13758472325)) (node (lf 134702591025317) (lf 9372080991117006307372) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691792317210438467608) (lf 9076861010750892507148) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 115457101795695841518534718) (lf 1108015258624950342) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 819738705199775878) (lf 10201727000) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1564851) (lf 1130504670667014152) (lf 1564851) (lf 1564851)) (node (lf 1990851) (lf 738672807629848598) (lf 1990851) (lf 1990851)) (lf 3162407)) (node (node (lf 88255274414894044026257412) (lf 9371720692151699734552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953832472922519257092) (lf 137999849930790) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129722466349) (lf 828752496758816804) (lf 62129722466349) (lf 62129722466349)) (lf 3408225))) (node (node (node (lf 10134610055) (lf 878307490654584856) (lf 10134610055) (lf 10134610055)) (node (lf 62126769446957) (lf 117661166649416) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513262256791060552) (lf 8560117987306438590472) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7986667575) (lf 8707746009480191049784) (lf 7986667575) (lf 7986667575))) (node (node (lf 97316511015049) (lf 1080962877555081268) (lf 97316511015049) (lf 97316511015049)) (node (lf 93696104730989123407855638) (lf 8855301945472603127860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007699) (lf 9076536752677232869390) (lf 1007699) (lf 1007699)) (node (lf 1157564759124345056) (lf 9076861052532334362712) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1677893641) (lf 14362476630) (lf 1677893641) (lf 1677893641)) (node (lf 1581245) (lf 1130511268005314572) (lf 1581245) (lf 1581245)) (node (lf 15638241477) (lf 8560117995003019984918) (lf 15638241477) (lf 15638241477)) (lf 3391797)) (node (node (lf 1400875) (lf 8855247886883911794712) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 1130534360165761072) (lf 48933166964805) (lf 48933166964805)) (node (lf 9298226494919463764140) (lf 972867685371658276) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307602444) (lf 8265105198911463276568) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107668906181) (lf 1130538759554515012) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129856946257) (lf 8707908128071660404772) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 900803498022609030) (lf 13423108168) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1466419) (lf 7527055302971760164908) (lf 1466419) (lf 1466419)) (node (lf 134154915823764) (lf 9076842994153359736840) (lf 134154915823764) (lf 134154915823764)) (node (lf 7852597305) (lf 1044942872669372484) (lf 7852597305) (lf 7852597305))) (node (node (lf 10268876947) (lf 1144019866924638272) (lf 10268876947) (lf 10268876947)) (node (lf 31339772813337) (lf 9298167925027583557696) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843423) (lf 8559964871516177481748) (lf 1843423) (lf 1843423)) (lf 3227913)) (node (node (lf 972878684850667668) (lf 1080973871396290632) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 17114341567) (lf 137998642053140) (lf 17114341567) (lf 17114341567)) (node (lf 16577798375) (lf 9076843001849941131286) (lf 16577798375) (lf 16577798375)) (lf 3342661))) (node (node (node (lf 2483134469) (lf 98966986424372) (lf 2483134469) (lf 2483134469)) (node (lf 26941189316623) (lf 138550008840236) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 17181925456) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192074417) (lf 828759093828583472) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9731940491) (lf 17047249022) (lf 9731940491) (lf 9731940491)) (node (lf 64325255864341) (lf 7527172396562072010796) (lf 64325255864341) (lf 64325255864341)) (node (lf 999917878962176150) (lf 738667310071709708) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 14020088513050675347516) (lf 127550328799302) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5838675991) (lf 1008923970718318659) (lf 5838675991) (lf 5838675991)) (node (lf 105565532897432) (lf 9298167931624653324364) (lf 105565532897432) (lf 105565532897432)) (node (lf 1892581) (lf 8560262109091584475156) (lf 1892581) (lf 1892581)) (lf 3277079)) (node (node (lf 303139) (lf 131951596797976) (lf 303139) (lf 303139)) (node (lf 1153027620231151792) (lf 137999715713060) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131957033566408) (lf 7231916400593078714404) (lf 131957033566408) (lf 131957033566408)) (lf 3359063))) (node (node (node (lf 1543577607) (lf 139648916652158) (lf 1543577607) (lf 1543577607)) (node (lf 131404458746023) (lf 109963377180726) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040681615) (lf 140754334629998) (lf 16040681615) (lf 16040681615)) (node (lf 8389566517) (lf 1153049059767681072) (lf 8389566517) (lf 8389566517))) (node (node (lf 3154239499) (lf 1135001672419401772) (lf 3154239499) (lf 3154239499)) (node (lf 6936804533563976614036) (lf 9298023799943902789678) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509769) (lf 6051207674188580175886) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445881521099733975230) (lf 1062977062656868432) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 963870386017198214) (lf 819738704729260056) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 2056371) (lf 1130522262853320712) (lf 2056371) (lf 2056371)) (node (lf 7315726437) (lf 8781388851895389683734) (lf 7315726437) (lf 7315726437)) (lf 3309863)) (node (node (lf 1026915284114751620) (lf 7379481339386699038744) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758963909) (lf 1130533259983028262) (lf 13758963909) (lf 13758963909)) (node (lf 139104127639725) (lf 9076626836764408348708) (lf 139104127639725) (lf 139104127639725)) (lf 3195235))) (node (node (node (lf 1188963496369373188) (lf 963877532842246168) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1369155863667154990) (lf 139651399532616) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 12396716473473078755400) (lf 882780299124572168) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140204310421687) (lf 1062950674377523256) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 96766755192972) (lf 900827140072210486) (lf 96766755192972) (lf 96766755192972)) (node (lf 105015777091751) (lf 8855401024664405458996) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056415) (lf 828740402130911246) (lf 2056415) (lf 2056415)) (node (lf 1157564758318907584) (lf 9076861061328427384936) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 48929945329673) (lf 17046831230) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980091061) (lf 1130533258238197772) (lf 16980091061) (lf 16980091061)) (node (lf 15906676901) (lf 8707745990788493377558) (lf 15906676901) (lf 15906676901)) (lf 3506487)) (node (node (lf 11745468587) (lf 7896026202248525037592) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 138001057890360) (lf 57729796874311) (lf 57729796874311)) (node (lf 110621361578709332567834670) (lf 1098968476817080356) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3457393)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 130304007577765) (lf 8855446045267516456984) (lf 130304007577765) (lf 130304007577765)) (node (lf 127557845983428) (lf 138004279394374) (lf 127557845983428) (lf 127557845983428)) (node (lf 62129856716849) (lf 1153049058962374692) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9597722763) (lf 13691805772) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 7527082324569524437036) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 6051171644292049518604) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862825528) (lf 972885277557784644) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1220755) (lf 1080973874818842696) (lf 1220755) (lf 1220755)) (node (lf 35737953542169) (lf 8265060189303468556360) (lf 35737953542169) (lf 35737953542169)) (node (lf 2089183) (lf 7231862348601457147924) (lf 2089183) (lf 2089183)) (lf 3178765)) (node (node (lf 12617678988) (lf 1135019265948090444) (lf 12617678988) (lf 12617678988)) (node (lf 1581121) (lf 1130537656821645332) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 6789149506826970382372) (lf 16577781927) (lf 16577781927)) (lf 3260743))) (node (node (node (lf 4630814725) (lf 105562780491840) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943850287122169870) (lf 112161863598126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344237589254090412032012) (lf 1130538760896692312) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 141303419347121) (lf 8707746005082144538672) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 13758472331) (lf 810742495423397932) (lf 13758472331) (lf 13758472331)) (node (lf 93091568025198314593337364) (lf 9371846803936382615596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 8781388846397831544844) (lf 1777753) (lf 1777753)) (node (lf 141304224719085) (lf 17180524614) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84023517546404981246148614) (lf 1144031966183538774) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516147) (lf 9371954913417183887446) (lf 516147) (lf 516147)) (node (lf 1876131) (lf 9076861015148939018260) (lf 1876131) (lf 1876131)) (lf 3211553)) (node (node (lf 1400995) (lf 6641602569237720039448) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 1130533259848810532) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 8560081973902582349860) (lf 15906726091) (lf 15906726091)) (lf 3178841))) (node (node (node (lf 2617368583) (lf 13087473688) (lf 2617368583) (lf 2617368583)) (node (lf 8781442908838841073806) (lf 109964048269376) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15973564558) (lf 8707529810309797806088) (lf 15973564558) (lf 15973564558)) (node (lf 139104664461493) (lf 1153051258790969392) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 96216999387271) (lf 900827139535339566) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857884217955877012) (lf 9371846805035894243374) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272217) (lf 7231862345302922264590) (lf 15101272217) (lf 15101272217)) (node (lf 141304359002305) (lf 1071986461069115472) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 31337759301653) (lf 963853892805378072) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575925) (lf 1130537656016338952) (lf 4362575925) (lf 4362575925)) (node (lf 7852630117) (lf 9076545764274534137878) (lf 7852630117) (lf 7852630117)) (lf 3457325)) (node (node (lf 10847144912192639614982) (lf 9297942723055982067736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412634141899923931268) (lf 140754334040102) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104396091565) (lf 7969876235535350530084) (lf 139104396091565) (lf 139104396091565)) (lf 3228009))) (node (node (node (lf 1188989885655097350) (lf 1080947480969371672) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 106114751783057) (lf 138552156323916) (lf 106114751783057) (lf 106114751783057)) (node (lf 1728659) (lf 1153029265873731592) (lf 1728659) (lf 1728659)) (node (lf 1144050111280365750) (lf 1062950674377605176) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1543675923) (lf 1135007172595253302) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 8265006136212335362102) (lf 135802102669479) (lf 135802102669479)) (node (lf 137453853360330) (lf 8560172033800502018062) (lf 137453853360330) (lf 137453853360330)) (node (lf 3195139) (lf 1153056760375722092) (lf 3195139) (lf 3195139))) (node (node (lf 48932092846089) (lf 1080958478233501740) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564735) (lf 140754333827084) (lf 1564735) (lf 1564735)) (node (lf 9003074085041038983332) (lf 1062931982679851030) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522875)) (node (node (lf 8633859947400709554314) (lf 9371765728147973521432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 1130533261190987832) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192090799) (lf 1044925280483409956) (lf 132507192090799) (lf 132507192090799)) (lf 3408249))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 548869) (lf 548869)) (node (lf 59926672416805) (lf 9298023787849274884120) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933166948361) (lf 138001863196740) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114718443) (lf 140748494864420) (lf 17114718443) (lf 17114718443))) (node (node (lf 110510650499205) (lf 1144021517937393688) (lf 110510650499205) (lf 110510650499205)) (node (lf 132503030833297) (lf 131956428636256) (lf 132503030833297) (lf 132503030833297)) (node (lf 14161584277) (lf 1107960283043250184) (lf 14161584277) (lf 14161584277)) (node (lf 7986913385) (lf 9003074058645175894072) (lf 7986913385) (lf 7986913385))) (node (node (lf 945853788350218387) (lf 918841539252813888) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 7010591510958326464662) (lf 7896107289032050409536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338135) (lf 972855590743834638) (lf 6510338135) (lf 6510338135)) (lf 3326211)) (node (node (lf 119307280507017) (lf 1080962876280012852) (lf 119307280507017) (lf 119307280507017)) (node (lf 516151) (lf 140754333843470) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 1062931982679932950) (lf 7047274535) (lf 7047274535)) (lf 3522881))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6936768500368374268044) (lf 9372080980121890029592) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 17181925446) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510992464) (lf 1153018272770555942) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 909820592747806859) (lf 15033172035) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 31339638579237) (lf 7379562415175108132908) (lf 31339638579237) (lf 31339638579237)) (node (lf 103366625961301253300994070) (lf 675616914617319436) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1040507) (lf 140750642348100) (lf 1040507) (lf 1040507))) (node (node (lf 10268876933) (lf 963882476215304259) (lf 10268876933) (lf 10268876933)) (node (lf 106115288719541) (lf 8855401035659521736776) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101313240) (lf 828743700665794580) (lf 15101313240) (lf 15101313240)) (lf 3211535)) (node (node (lf 188431) (lf 98966247473176) (lf 188431) (lf 188431)) (node (lf 106115557171377) (lf 1130522263792844822) (lf 106115557171377) (lf 106115557171377)) (node (lf 13282160193960349040712) (lf 8560036937906308562980) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391821))) (node (node (node (lf 10000375941) (lf 112163273441356) (lf 10000375941) (lf 10000375941)) (node (lf 97318524477583) (lf 105565196386356) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886871749) (lf 1130538761970434152) (lf 130305886871749) (lf 130305886871749)) (node (lf 1153054011597586608) (lf 1062946276331094064) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 13758505101) (lf 918828892922937388) (lf 13758505101) (lf 13758505101)) (node (lf 103916265447573) (lf 8855446056262632734764) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288969) (lf 1062926485121712140) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544902529086) (lf 1062977062656868422) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118209782161559) (lf 1144046255204073539) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548467) (lf 1130493675550572552) (lf 1548467) (lf 1548467)) (node (lf 1990891) (lf 6789140491931134230550) (lf 1990891) (lf 1990891)) (lf 3260709)) (node (node (lf 10773132750418740527108) (lf 8264916047727113371672) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1728707) (lf 1130500274633703462) (lf 1728707) (lf 1728707)) (node (lf 68726792478797) (lf 1153018272636338212) (lf 68726792478797) (lf 68726792478797)) (lf 3490139))) (node (node (node (lf 9597689991) (lf 819744752580083736) (lf 9597689991) (lf 9597689991)) (node (lf 35737416622125) (lf 138551351017536) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192781) (lf 7231952413996934955016) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800663) (lf 882806686732550200) (lf 8523800663) (lf 8523800663))) (node (node (lf 783705509597364358) (lf 918833285130903604) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424767508503) (lf 8264961099116549947444) (lf 65424767508503) (lf 65424767508503)) (node (lf 761939) (lf 8707601871202370748430) (lf 761939) (lf 761939)) (node (lf 141304224686273) (lf 140753998102608) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 31337759301641) (lf 12886081600) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107757) (lf 1130494775330652172) (lf 8389107757) (lf 8389107757)) (node (lf 6778560549) (lf 1153018271696814102) (lf 6778560549) (lf 6778560549)) (lf 3309873)) (node (node (lf 1035927981531652258) (lf 7527082313574408159256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736550504384708614) (lf 1130522265537675312) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9298240007368016167084) (lf 9076680879959936892964) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3309933)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 90673421184014633310388236) (lf 8855355973274968883224) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729796874249) (lf 1130533261996294212) (lf 57729796874249) (lf 57729796874249)) (node (lf 9372026984762366017710) (lf 9002983975657512042532) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7379382255801213173892) (lf 12080930868) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1080961229026328720) (lf 139654083887216) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16443285653) (lf 1062924286098538504) (lf 16443285653) (lf 16443285653)) (node (lf 7986815033) (lf 1153055657374416952) (lf 7986815033) (lf 7986815033))) (node (node (lf 1243006692703223812) (lf 1080969471201927232) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076653869361651826838) (lf 9298077853035035983936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 9076861011850404134926) (lf 778327) (lf 778327)) (lf 3547567)) (node (node (lf 119309428007061) (lf 1135012668878323776) (lf 119309428007061) (lf 119309428007061)) (node (lf 1040447) (lf 1130504671472320532) (lf 1040447) (lf 1040447)) (node (lf 7986798631) (lf 8560262110191096102934) (lf 7986798631) (lf 7986798631)) (lf 3227973))) (node (node (node (lf 2483101701) (lf 1335440) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 112161729380396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 138004682096720) (lf 1663115) (lf 1663115)) (node (lf 132507192107241) (lf 140748629082150) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1207006482449645572) (lf 16912769148) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 64324987412501) (lf 8855301941074556616748) (lf 64324987412501) (lf 64324987412501)) (node (lf 122610110881943) (lf 6789140486433576091660) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056427) (lf 1153049061109858372) (lf 2056427) (lf 2056427))) (node (node (lf 1237015) (lf 1135019264605519939) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 9372081006510169096264) (lf 105565532897460) (lf 105565532897460)) (node (lf 843877) (lf 1107966880113016852) (lf 843877) (lf 843877)) (lf 3195157)) (node (node (lf 794689) (lf 112160387203096) (lf 794689) (lf 794689)) (node (lf 869299194305118384) (lf 1130500274499485732) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1080992019110461640) (lf 9076545771971115532324) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211601))) (node (node (node (lf 13221798021) (lf 131952335257712) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221903) (lf 138550545711156) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713499443340) (lf 1130538762238869612) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577880243) (lf 8707836077074692112432) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758734477) (lf 1008900880973979692) (lf 13758734477) (lf 13758734477)) (node (lf 134702591025301) (lf 8264961095818015064110) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272279) (lf 6051198666989325418510) (lf 15101272279) (lf 15101272279)) (node (lf 141304358953199) (lf 140753326932038) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 963853893275631750) (lf 774702708455473176) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564843) (lf 1130511267736879112) (lf 1564843) (lf 1564843)) (node (lf 1990819) (lf 7969732112650693017622) (lf 1990819) (lf 1990819)) (lf 3211559)) (node (node (lf 125906229502117) (lf 6641611576436974796824) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 137999850012710) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792233005) (lf 7969822192339821985828) (lf 68726792233005) (lf 68726792233005)) (lf 3490145))) (node (node (node (lf 11208351879) (lf 918817891968114712) (lf 11208351879) (lf 11208351879)) (node (lf 1369129474381430828) (lf 123158724870216) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1513271052884082760) (lf 9076626821371245559816) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 69826975260727) (lf 101160439038008) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 97316510998665) (lf 1135006073083625524) (lf 97316510998665) (lf 97316510998665)) (node (lf 101717107957927) (lf 9298023803242437673012) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696389844770111562) (lf 1153011674090078222) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1157564759124345024) (lf 1153051261475323992) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 3825410069) (lf 15033565280) (lf 3825410069) (lf 3825410069)) (node (lf 16980123837) (lf 137998105100300) (lf 16980123837) (lf 16980123837)) (node (lf 15638241445) (lf 882787995034877974) (lf 15638241445) (lf 15638241445)) (lf 3424565)) (node (node (lf 3154485291) (lf 9297969744653746339864) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 1130537658700693552) (lf 57729259987013) (lf 57729259987013)) (node (lf 9298240007367613317292) (lf 1044925280483328036) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3342703)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 97318390292621) (lf 8855401009271242670104) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502109321) (lf 140754334285892) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856946225) (lf 8781695104366632828964) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 900803498022609028) (lf 13423370312) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3691421747) (lf 8264925065921484406828) (lf 3691421747) (lf 3691421747)) (node (lf 134154513055892) (lf 1153049057083326472) (lf 134154513055892) (lf 134154513055892)) (node (lf 7852466233) (lf 1062957271447289924) (lf 7852466233) (lf 7852466233))) (node (node (lf 99516071190675) (lf 1144021520621748288) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655861) (lf 9371954901322555981888) (lf 3825655861) (lf 3825655861)) (node (lf 17114603743) (lf 8707538824106122330132) (lf 17114603743) (lf 17114603743)) (lf 3260681)) (node (node (lf 972878684850667656) (lf 1135017066924834888) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819292335) (lf 1130522263658627092) (lf 12819292335) (lf 12819292335)) (node (lf 15638257831) (lf 9076861016248450646038) (lf 15638257831) (lf 15638257831)) (lf 3162439))) (node (node (node (lf 4630618117) (lf 98965710725172) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060967) (lf 139649520484396) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162573) (lf 1130531064315183192) (lf 59928820162573) (lf 59928820162573)) (node (lf 141303419363505) (lf 8560118009296671146032) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 95117487743115) (lf 783720897659125804) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325524299813) (lf 8265042159511796252716) (lf 64325524299813) (lf 64325524299813)) (node (lf 1108004270019068054) (lf 7969732107153134878732) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14020088513050675216444) (lf 129749620490310) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 47832447000599) (lf 1080981565829988419) (lf 47832447000599) (lf 47832447000599)) (node (lf 105565532881048) (lf 9298239989218691383372) (lf 105565532881048) (lf 105565532881048)) (node (lf 1925349) (lf 8707836061681529323540) (lf 1925349) (lf 1925349)) (lf 3424537)) (node (node (lf 319523) (lf 138548666662936) (lf 319523) (lf 319523)) (node (lf 1153027620231119024) (lf 137999715794980) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925227) (lf 792723699068698660) (lf 1925227) (lf 1925227)) (lf 3408215))) (node (node (node (lf 2617319431) (lf 139647641436227) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 117659958689846) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845455) (lf 1130538762775740532) (lf 16040845455) (lf 16040845455)) (node (lf 16980549875) (lf 8781713125362212110384) (lf 16980549875) (lf 16980549875))) (node (node (lf 1215997189164187654) (lf 1135014320024813612) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9002857885867424759972) (lf 7527172397661583638574) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509721) (lf 6125057700878335901710) (lf 123709622509721) (lf 123709622509721)) (node (lf 9445881521099197104318) (lf 1071984262045827152) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1253401) (lf 864774701003046936) (lf 1253401) (lf 1253401)) (node (lf 2056363) (lf 1130531058946473992) (lf 2056363) (lf 2056363)) (node (lf 7852597349) (lf 9002749780780306956310) (lf 7852597349) (lf 7852597349)) (lf 3326247)) (node (node (lf 1026919682161262724) (lf 7527055291976643887128) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907840344261) (lf 1130534359494672422) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307900154029) (lf 1153022670682914852) (lf 130307900154029) (lf 130307900154029)) (lf 3309923))) (node (node (node (lf 9740205143286557491204) (lf 1008895936929988632) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1369155863667154988) (lf 117661435084876) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 5839151123) (lf 7969876220142187741192) (lf 5839151123) (lf 5839151123)) (node (lf 140204310323383) (lf 1098979471933358136) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 96766755192968) (lf 963877534855512118) (lf 96766755192968) (lf 96766755192968)) (node (lf 105015777091735) (lf 8855446060660679245876) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728715) (lf 8560117990604973473806) (lf 1728715) (lf 1728715)) (node (lf 1157563658807279808) (lf 1153051262549065832) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 3825410057) (lf 864785696119324716) (lf 3825410057) (lf 3825410057)) (node (lf 1548461) (lf 1130534357749841932) (lf 1548461) (lf 1548461)) (node (lf 16443547845) (lf 82468741365782) (lf 16443547845) (lf 16443547845)) (lf 3178809)) (node (node (lf 11611234443) (lf 8264961083723387158552) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 138001057972280) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503521126143666995246) (lf 1107975676206039076) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 103915728511117) (lf 9298167903037351002136) (lf 103915728511117) (lf 103915728511117)) (node (lf 118760746287240) (lf 138004547862598) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129722695761) (lf 9076861023945032040484) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476770955) (lf 14362632278) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 8264952087519248678956) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 6051198665889813790732) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338862694456) (lf 1044942872669454404) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 12147925139) (lf 1135017065582231619) (lf 12147925139) (lf 12147925139)) (node (lf 4362543157) (lf 8855355999663247949896) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 738671707447132180) (lf 1843297) (lf 1843297)) (lf 3195149)) (node (node (lf 1212556) (lf 1008923973939626070) (lf 1212556) (lf 1212556)) (node (lf 4362543153) (lf 1130538756333289492) (lf 4362543153) (lf 4362543153)) (node (lf 1108016365787996326) (lf 7231871364596804927524) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3293511))) (node (node (node (lf 9463472261) (lf 107215269789760) (lf 9463472261) (lf 9463472261)) (node (lf 97318524510375) (lf 123156980039726) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827885064449117683724) (lf 140754334449752) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 141303419314353) (lf 1153029268558086192) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 9731940485) (lf 878300894926897196) (lf 9731940485) (lf 9731940485)) (node (lf 101716973740197) (lf 7896125292435443646508) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288983) (lf 9076536751577721241612) (lf 6510288983) (lf 6510288983)) (node (lf 1153060609606975676) (lf 1044953867785797702) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 100615582834835) (lf 1080987063388209219) (lf 100615582834835) (lf 100615582834835)) (node (lf 516139) (lf 9372026971011221946454) (lf 516139) (lf 516139)) (node (lf 1925351) (lf 1153051256911921172) (lf 1925351) (lf 1925351)) (lf 3244321)) (node (node (lf 1466531) (lf 6715389545532692463640) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 1130534359360454692) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 8707655926492527198244) (lf 16040943819) (lf 16040943819)) (lf 3277145))) (node (node (node (lf 4764852231) (lf 774702703288090648) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715651726) (lf 112163071557696) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130856783528078) (lf 8707538817509052563464) (lf 130856783528078) (lf 130856783528078)) (node (lf 16980549813) (lf 9076870037741356564528) (lf 16980549813) (lf 16980549813))) (node (node (lf 9731956871) (lf 1008901980485607470) (lf 9731956871) (lf 9731956871)) (node (lf 9002857885867424645268) (lf 8855355985369596788782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564270233) (lf 738668408912248846) (lf 14564270233) (lf 14564270233)) (node (lf 141304358904033) (lf 1099008059235991632) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 48929945346069) (lf 1080947483117223960) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575917) (lf 1130538755527983112) (lf 4362575917) (lf 4362575917)) (node (lf 7315693637) (lf 7969786155846221561878) (lf 7315693637) (lf 7315693637)) (lf 3457327)) (node (node (lf 88859811120685952352403462) (lf 9371729699350954491928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504451858498) (lf 1130504673351368752) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 132507057627309) (lf 8560172045895129923620) (lf 132507057627309) (lf 132507057627309)) (lf 3309929))) (node (node (node (lf 1188989885655097348) (lf 1080971123154092056) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 132504104607919) (lf 139651667968076) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134419) (lf 74772159971336) (lf 14430134419) (lf 14430134419)) (node (lf 1144050111280234678) (lf 1098979471933440056) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10109185075051545919507) (lf 1144021519950659638) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 135802102669463) (lf 8855337975369133785142) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321741) (lf 78070694854670) (lf 6510321741) (lf 6510321741)) (node (lf 3219847) (lf 1153056760509939822) (lf 3219847) (lf 3219847))) (node (node (lf 84628054252196339615170568) (lf 1135001673762045996) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362592303) (lf 1130493675953225742) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 1098960780235685910) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 1417261) (lf 7527136356769936703512) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 1130534360702631992) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175194343) (lf 1062939679261327396) (lf 16175194343) (lf 16175194343)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p28424 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x419611a81daa0ab01641de817d0d221a5c03e8e071c0a380c38d87190b2a192c3bf87c90f421d548328da320ce0c1482a8d4ca0cf0ef43408fe1093638042c483e4a0cb0ef40db859103ba0f94170849b0d01418e02c817920b541863678591036e0ef47f0867f0a8e126c30783e50466417e3cf903b03b541762dc8e00a0b701f482cc71b20af1dfc3d08fd0a0ab127c1f05053877a163424e83e4a0a309247bd504f83220252826d02f204d412e23c84baa0930b8419a421f843e085c1ac50478e96380a822cf470f31410e11d8e00a083077c817d02f0ead40fe3bf87a0a07b0eb4703503b8f921d5281cc4f3089940de37d878aa04f06dc0ee902703b60b8470282330b321b3c7f085470c1d12be0388da31bd616440348c6307f601440bc8fdc895b12bc25684fc800f3e6c3ec400580e2368c6f5859100da33840008005000e08d40ed87570efe1e841f2849b093a054481ac2ff1c0940ce11b81daa0630eec2b183d0a05f1dfc3d08fce89730ad408844b7896e13c425c502d8c9615dc2a8502b8776018c1f784a320534084811813ca04f0ba480650258d321a4c6e682cf1c05408e805879ca043163425183e4a03f1f2438c501d830e0c3e0348092861b0c341a6830ea03700fc0748fe8a03315ac2d84f87836a3e1a806c1b72019405e3a890158ff21ca2809c013001e0532808c00f029d403e7e2807aa01b161c03081dca0171fb439a42df8836025216dc2df068e0b6a804c5190965401e2898526a00b049424a50038a2a14aa7abc39b1ead2a8e1b0835d06be2a8a0aac03f011a005c068415182aa00640a85001837201240e84fff8852116a2f7c4db0a4d17ae2f785370bd53ff640a875d8fee1d72243c48709f93fee32586609ff3192c7fbc5770cc13fd6080814e9fe7184c73e4f19847a1a9c78c47e18efe1f827f8c57310353fbe3258fe09fdb02740734feb8a3213f27f4c09d01a13f9e35586a90de119fe33f85410d053f967238e490c2639127f1c11d034111161c984448f13209c3bec3430f121df23b9c8010ee53f862cc86cf0cf93f7e33e867b060a12d20fbc1bd03ee009a7eecfcf1f6201f27dac0591f693f6e17281dc9fb3037c07b4fd780b200bc7da4fd58e221bee37d8fd38f2e3f3a7e8c5911f9f0ef41f1424d849a1b4c3074fcd877a01941f24fcb85360d627e4c1bb0b361542382c7550e0a1e7c1f34fc783ba3f1678d87109f5f0fdc7d74fc38b3601ac0f44fc18126025403380f49f7f01e43a1c74310161c4a3b2c7f90ec93ef62d381db1f773c6c3ec4fb990121d827d7cfa91f5e01e27dbcf9b0f593ed61de83e31f6701e47d8c7971f5f20243884fad98621a1c6194fab881e0fd45a84b9d98020ac45ce4fa9877a06dc3a6879703ba19b41f24fa78b2616b27d2c00d0e82202437c41cd836a3d040e64fa386fe0e823ffc8130d3e1c2e38587fe9f430d8435a4f9f8a021aca7cec3bb079d0f7e1de83de9f3720243cb47098e121e527ccc2e514a907260da81c88d6b1a9435a4f97890613f27cac06708b51ace35286b292ab257409d89549f271a941b286b49f2315c431886bd0bca3e3e06785e69f1b18944b84f8b8776156420083ce9f1314542934f878562156c01c81ca9f0b197c35f465b87aa113a32bc65b0cae1542274c3670b9e1ae2222c1f504f2097a21fc43f09d21112789c5030b923c4a360c3950dad0ee635486bf0d82192c2b88550876f06e40218579059a075a04bc3b9068a0eda04ac097001e025237fc06901291bf600686ff0df93e0e78687ca9e6f09e479b473790021cda7c0c39b0db13dfe2ad81c89efb06ec17d81ea821b1d2408687338e0a1cca7bdc1bb0b2e07a27bcc0a304a2039a7bbc63f1eeb15ac2d64f738c960bfc34042a185420d62769c29b061139e67698e791cf61a347404ed39da63b443488ed89da71a643478ed29ee31e341e84f6f8202054a36cc6ab0db13db61e181b9009e009a7b5c7d90fd320243f44f698af6013c1ee4f678f921e4a7b2c80b0e851d2e3258680848b1c243a5423f848a08fc1ac4f4f9e9e0f423dfc7ed0f7d3d8e214844e9ec316740f54f5f820205327aec3771e053d6e095811d004d049e08c8127004d3d660fa825e9eaf1aac28e860d0dad3d561b683b49ea71e3c390c7f90e413d461b783b49e9f04447a6c7911e971fb439847e58ff21f927a4c6a90d813d1e405878c8f6b20743da475b90221d6a3ddc7d10f753d1638587b88eeb1eec3e887749e870db40d14f418f261f243a44f3f8f1a202c3ed4f3d86f6068a79dc65506ca1ada40dc5bb0bcd1fc63f8862a8feb1dbc40088128b6b07d412d45b38b6614d42da47f1903620743f8470d8e1a1fd279ccf0d10193cde1b583ae9e6b0cb47854f33837a06fc1ac4f3183ea08b2797c42b09f93cb679083a08edb20443b64f2b878a0f1c27e4841908621040134f119e2218b2794c5cb04213c9e14d8f2583ea0dc41ac4f238d4a0c7c32a83a10d6a3c8640787829e3f0dcc09181a09e3b1d0478dc8090e991e1e41383a10e1f1c3c3c347d38df61f4c2994f198d96208c3afc7f70ebd3c5e08080269e2b11e424a4f138c561ae4788c7f3101f20444074739903a1ce2787c8250e771f4439d4f0d903a206a785c369075d3c261b88228819f033c783c37703453c161bd8f03824a0682780c42d08b1) (q (ReplayFast.packedGroup 6 0x37ec6a6849f00c637f438c8c63077a368c86f81bb0b2e07ac0c582e105fa348470280fd20511cc66fe871918c637ac139800b0832376c20d8dfb0116436465a803721f641f46d185910e6236e407690e51c02164c31a85ad0ad6380c84d90308e6341f46d1859100ca32d401b83bd21fe0ccc1528731059e423470183e5208a40c2398c59100ca32d401b83bd1a42044c39887ed0f3a0f9424d8150a1ff019417f903f1c0a08dc8298e010f32202c3c690311c06381c87ec56b0c663e9a87dcdfd0e32318c6f58273001610646ed90d9196a00dc045841b1bf60ef46a68063093e437c2c883e50f32202c3c6872f2062380c87b8d2121f30b3c7a18336a1ef00dc879c0fd021d437e6f58dfb1a9a127c6fe8da30376165c0f582fd096e26c286ccdeb04e6002c04584191bb6106c6fd80ef01d236e4670805f21b2368c2c88235034e353484d903f06660a9486f8f5f1a41437e02f83bd007640c470190df07ca1e64405872f0225437e24d849d1c0a16543a5503f8b2206dc17082ff03be38143ab903f20a5426e670805f2135436667085971efa41760d38d4c8017002c3ea80908017002c6a6818501261f56020803f033d002e0058da30b22019486c8cb50faa024c020819e8fab0ef40c8818b1bf6348424f80fd00660f943cc880b0e5e043a005c5b3077a06ec2cb8f7d03d616c480c8d4d05c20bf42a985691c06018c7028dff0c92163425190210f321e7440587ed0faa1cd409e800b20ba381a139cdcd04e6437c87950f58c5e37fa879c15701260104878c16f1a41437e20d817b1bf542c681d83e48ed341ec7ed82e121623812139cdcd04e6154c3b4841b083237ec6ed855f21be37fa872c06501de03b465a8ce1013608ec7e780d7202a1e6a86fc6911c0e381431c90e88ed337342d885970b2a368c70282e521be4272139cdcd1bd60ef43b482731a9a437c20d84191bf6376c87990f1196a43940c0839f216e259a879cdeb21be10646ed841b1bf632d41de808b21ca43c66dc90ef8d2e1a447038e031c0a43b631f90eb8ad643a62ca85aca1cb217442d86970d22381c7018e050ad6192c2ca90e50b5a15443c986110c7216dc3e48dff0fce082421c85d0a1bf437c4b480851359439e3458e02a1cb00dc1e850b786da0672139cdcd1bd60ef4097806304e6368c2c882e3213a106c6fd849f216e0f9203fc59500fd42762d9909d1b9a36e41cf90ad94aa437452e507f86a60962139cdeb00c61da465a8dcd0376165c0f4907f04e517f62d6855103f617f412f507f883637ec86a8ddb0b2e32d434b8e031c0e15ac2d6907f0c7236e46ff8453041210e451781f5045509ce86a8ddb006e165c0dd81e904660ef42d985b10c2215a46ff8439079e1e4c3c587c910121d9c3cb90ad1b7208241cf82728ed31da46f550958f1a202c0329094a1b71a2c7024769807e37343b48da3036e01942c890db1a9a437c20d8dfb0d221a5c7028e071c0616542b585ad0c2218fc3198db91c020e7c11b90e383b609d47dccfb90e99437e80e90df1bf6381434b85952032380a870c34904b1436e6d1859100ca37341de82e320f61d5c3bf87a107ca127c6fd841b21b543761c88307068e0eba3b4c03f0376165c0f587691a9a0c1470290df0836437286fd01d21bb1a446fd47698b2e06ec0f4823300c6436c20d8dfb093e1a5c7038e030ad616b483f8db9073e0ef430882750ed21dfc3d083e50b1241a68348e00a1b725a486cc0e921af069c67050d58b2e421620c9084a1a70b8c0ee50d189ee12ca85ac3c3009642d2854c48b091a42a46ed42c7858e0cda867c4b105fe0542120c24106b1433616382c106b1432e829903b1fb54326214845e9fb706dc7ed50c78b721742862cf2705253d367a683d0a18716b42d9856d083d430624d867ea17f0a941638d2101fa044285ed09d0b6542ee1238f7aa1730ef41749021216f41ec81dd03b0f3d42d622583dc8893112427e50b380f600b469050b18962054a857c591077a0b8417f907b1a9a1d5c24f877f0f420f9282ac07b0e26202c3c69054a15b414470090ab8b123f3a843d0871bfd42a62b18e02a14f016482950a586020c0c1ac50a382f201f2850c1791bf5427e2448e02a13b18fc703503da07a0cd284dc78d1016425284cc2cf212f05b469050958f323f4282cd05900ed424e2b485aca12306dc02b8fdb8b1e3f6a03fc6911c0901f603e800100fd423e17e81eaa11b126c24f8d4d1edf060c7b7508b8c7216b2844c5911f69421e31c8e06a10b15b42d850818c6a16ca838c0e101ed415601883d08e3337f46f590551bfa016483580790e321f243aa907105c241ec6d185970e361dfc3d083bd210235348108e05210a16247008e070d9e18cc2d6853907c2126c33d5085a0d63ed2841c39f064941ce2449072a103016483580790e321f243aa907105c241ec6d1906d1c0a16347da505d8a6618cc82e507f8b2e18fc2d6507b836e16440ee507180b241ac03c871b0efe1e84838907aa0fb165c7be507b9fa2368a83cce0120ef1b3c7035075891641ce1e88ddaa0e3165c837c1bb03d541b62cb81bb060a07aa835c031005a3484831c48b1bb53f1e0db816705c63f1c03e50559bd601646fd90551b9a418c6d181bb0b2e3df40f58d4d05fa05a4702807d1f62414a831cdfb20c637aa834c6331c0d) (ReplayFast.packedGroup 6 0x380c2b6800b074e318c6e690db030e12c424b847d029d040e18083a718c6002c0c38da31b9a36e42c88065036e0ef400283e91bfa043c670823503b61d5c3a6877f10121e843b090430b5616541f3849b02a2053c081830907220e5c1cf89d31fea43c2087c301074e318c00581871b4637346dc800507d237f45db810f0202010484e83250e9a20243b0903f0b56150c2a28027014a12b47fa432580ca1da2087c301074e318c00581871b4637346dc8065000a0fa46fe8d21021e417470282e51fb61d5c3a6877f10121e843b0877720da40fc2d5839f02de15042c983251c021a2c15282371c0e380c33082750d7a185c6ff506d811e004c2c88065077a053c24d83e6a0bb061c2ca84b10b56138c82e864b0c9a125a82ec67b0e5f1b7c0aec5170a55043e022808f01d2067a005c301074e318c6d18dcd00ca0ef400283e91bfa3534865874f10161e34397810f0aa615b42b48ddb1bfe002c690909d21ae03a465a803708720f4a005c56b1c0615b46ed815d0076002a087c3011b4601946e68d4d21961d5c3bf87a10b220ef4087905b9c0a128c1f3410f8602368c0328dcd1b723534865874d10121d8400283e91bfa16542d5810f19c208d4821c61120830e7c13a410f800a0fa46fe85950b560c046d180651b9a36e46a690cb0e9a20243bb876105c60e9c631903f213a34840ae810f1bb6122470182b52105043e6a68dcd06020e9c631800507d237f46d18db900ca432c3a688090ec216542d5903f213a34840ae80fd0e9e202c397810ea07f18440748cb5073e09d413b8237041243d4700503d8a3a3caa1d3c00507d237f41f88ddb0ada16c42ca83a71c090c0600283e91bfa06ec2cb85b71bf60c0402c806300be318c6a68ce1030e07a4807c0e1012916de0028dfd07f60fb463190d51bb50c066fe800507d242f46e68dfd0b6e415c6fe8dcd060216de2db8e05201e15ac873500f9bfa165c0028a9d87d216c23bcc81d0ef20d0a1d3c3a71b9916de8368dfc860337f42cb8dcd000a0fa41808e052032439a1d3c48921cd0c066dc8dfd0b2e06ec6e6800507d20e9c86a85b103d207ac80c8ddb0ad209441808e031bfe16dc020803f1a420b6c65a822b056a10e41048453153916de29d800507d2024404980d9031a009c25cc47d020d0e9e6a68dcd000a318c1f8906b02ce376c03a871310161cbc24584891a42380c005c0fd09710016005800500ce3384034905c84e70e5437083b4800b37f40058c63201e42846fe800b04e6318c87c8da31bd6164483b90df000a36e4807806d00a2006c00b816d1a421234701903d18c641ac2c881b7077a2edc17082f705fe0bc47028649207e0e9c1ac90a920ea068c3c9821f0f921f5c3aa853303be16dc11981fca07f16440db904119c22edc119823b1c0218d4148828d043e03c2002c06d19c20144832874d10121c4403c906b000a37ea807d0df00da338483b8deb21f2368c2c88c6304e6014482d8dfb201e36e4861879710121c446fd8c631bd601dc0188ddb0ada381c1d6863f066a3e9c821903ea18737ec6f590532156381470085950c6a430a807c06d19c20144002900f20c9416e82d8deaa0cb06dc83250df98c635340b090f91a9a37ac6d18591077a014486f8dfb093e0f943cb88090e2243ee03e8c62a1bf318c83590f91bd6368c0289058a163192c33d507782ae37ac631827300a242c40c481450286060c6fd8d21005a01dc38d877f0f42414c8558e051c0241dc33f50b19bd643e46d18c6300a235348588c631bd616441de8dfb093e0f943cb88090e22055c03e50b182ae416e8359058a0af435c6a642739bd609cc0358da30b2237340348d4d077a014482d806b00d2106c6d18dcd20ae353282dcdfb093e42c2139cdcd1bd60144631905b04e637ec87c8da321be35342578dfaa1bf127c86f50f980e243ec6a642739b9a014413980711b4641ac0bb905884e741ac6e680511a9a43e41398da2a1f3059c87c42739b9a35340b3906b077a014403b871304e6202c3c69075a15241d2139c3bd00a21c4c38d880b0efe1e343d08273082a376c1e890f38a5e3f3a1f0c3bd07c109ce2cb901904e5416e6f5805121e601c46d18c6302ae416a86fc3bd21bd40a625182e7205143ce6f580511b9a318c6a690f31b4643ee03790d6a1f301ec7e290caa1e716447e350df8b2242c685890cb85c641ea84ec18d0082023a4f2c06513ca41ea84dc1810125415e171909ca08b0104046503580ca432a4f2d0570ead1c661b5822684e734846e68e0305b60ad44f2400b9bd61c646318dfd04e6002c0ab90451a9a41f46d1909b083610646fd8ddb206a023402081711a4140d62c8806502ae0ef40b88d21020240d41f2879910161e3486f8cb5006e40c487c8e02a1bf019407780e91b72338411a903f0299426e8228d4d02ae41f46d180930026164403283bd21360f943cf87c90eaa43641709012a1b3019483d509b8936053a822d045083605946fd504582ae024c020873182b23482005cdfd0e32318c1398deb0016106c20c8dfb1bb61cc48228185011a004c020903512ba11e424950358936127481a8152a08b37ec38c8c631bd60ef46a68063093e41142c883e50f32202c397909b011a00a402090f31a41426e24f83bd00c60f943cc880b0e5e062c69080fd021f00ec08750459bd6))) (q (q (ReplayFast.packedGroup 6 0x12246ed504787760f423cbc1b703b909d60db858721a506266318deb00b2411c0028585077a062424d83e50f2e2024388905f0f3e1f243aa82751b72415425890fb1c0a1a1c7018e07075a41a46d181b703ba0b8484c8330a0bf055c0c790b2831337ac82390671a9a062482f8e0518c60164002858504ea36e43438e071c060eb48348da31f52202438890fb02da1234690506985f60cd2833d05f1c0a37ac8238c6300b20ef481084a30f2e2024388816100f626c4016818f1a41417e6f5905500fe411a82ec1b7215608ec82f50559bd63534631816120a93f562c28fd4a0ab318c02c90330efe1c6c82a505b8d9e19ea82ad06b00f5411e6e68c6300b240cc3bf871b02ee01f2821c6c50cfd40fe0028695208d40ce3d08005095f16147e7427598c609d4257849b206637aa7c0cf81000940ce00284110e0b0ef42c2805907ca05e43824175805a05d403d4fb981c6009a257c00518c609d420884bd0b4237ac21183bd0b0a01647dc83e3000a1044536849d1c0a127c6a682ff095e42321f1cd2102ea0f8a7edc49f07c93ee600282751f031a646e64dfd836e40ca54ec3bb0ab20f423e2c4a50f7313bc3dc88010f890e9e1d38e048fd7161c83245bd8d1e38122dbc5590b02186c2d342759bf616dc6e682751b4637ac63185bd1a9a2a7484b85bd1a9a16dc6e682751b4637ac6318059000a0ff424587eb1bb600c403c4a9d800a0ff403e87eb80b200141fe85850e2220247d487e380fe38122decdeb18c605843f545b798c637ac2de80050b4216dc21080050ecf1a5484f45b7800a0ff40bb89ac84eb37ac2de8c6300b200141fe8585077a06ec54e8dcd0b6e126c1f2879f0f921d9c3f18d4d00e20bec0f5833503ca166c1ce82331c02186c13a47e3800a37ac2c283bd18c60ff402c85b709360f940b087048c9f167484745b7953a37346f58c630b6e1f8c6a645b798c6058454e8dcd1bd616f46318059000a0ff41de8705204238142ce82fd06660cd43a5868106d2193c2db82dc953b37ac6318a9d1a9a05dc02c800507fa1c1434a868f1c063814703864b0b3a0c148334a9d80b200141fe8585077a059c1f145bd98c6016400283fd0b0a0ef40ab83e2890706ec13280050b422edc44b86950d1e380c7028e070c96167433d86d10d9e380430d8a710c8615c42a884830b7a13f23f1c7eb05f6062403887e28fd7016400283fd0b0a0ef41f1c70507c51f8e0a98101212d1f862b885bb0d7a17923c9c71b0fc2169a3b4c7e10e351d363068f808e0b00141fe879710121c4403e45d18c42169a2dbc00507fa0ef424590a91bb600c482a43a78d0e09be2468e0282bf03f40af813c821f062c1d3400b890a13f2002c00b00a237ac1de8dfd021e318c034806b00ce35346d18ce1036e164400285930b2a3804702823b09460ba42db4005800a0fa46fe810f18c61c142d98deb210a376c1f68dfb03220b7c2e88db904de0a2482445d1821e318c6fe80051bd60fa42d885691bfe16cc005806719c201ac6d180691a9a014483482350b2206dc1de85d10fd61fe43cd875107ce04ec0ef47059bd6002c0878c6300d6368c2c880691a9a01441de8dfd1b9a432c3ab877f0f421c142ca905a8e0b002c0288deb021e318c0348d4d00d6368c6e682e304de36e486587570efe1fbc0338ce1046a1644382426f9bd6002c0878c6300d6368c2c881b700ce3384028800507d237f42d986110c6a18ec7008dff047616e413781de8e0b00141f48dfd0b6616c42b48dff20d217462dc86170bed043e00580511bd600146fe83fb07e237ec6ed906b09163484087857f0b2e164c6d18e01036e17443a68db88b6f1c140ef4461885213f222ed051020711742798460801737ac1de800507d237f400581031bf60fec1f685b718c6376c6d18045210a01942c880930b2a055c0c2818b1c0a3534690849d01fa0ba409e87350fda1e741f341038ba2040a392c0d710121c922e8cdfd000a0fa485e43258ff21faa081c3bd000a0fa46fe8db9020606442d98729012618446908013008a00fc6ed8cb5064a15fc2cb85930b2a368c7008e05036e08dc2e880651a9a1da40ef874f10161f8c84387778412157c21c90c68ed30b840a645d1836e018c07e82e90946077c3a987ed0e6a056409e4325800a0fa46fe85b30c2216c42a985691bfe082421c83250f261f243f385d10b7241a2081cdb9000a37f4631805907e241ac6ed848b1a42040c2bf85970b26368c70081b70e9b08dc0ed874d10121c440b680748207040c63143019f7209c203fc189219d002e6f58dfd1b9a002c6fd90ef1b9a37ec6fe807f000a0fa46fe8dfb07da376c2b685ab0602368c2c880651b9a36e41cf86110ec208dc8344761836e438a005cdeb000a0fa46fe90bd00151ca60c683a78082024a137c5f70eae1dfc3f7410f9bd6040e6fe800507e2376c2b68a9c80170c046d1859100ca06dc6e683bd1bfa36e41d38c630016040c29d853d0ad237fc0878ce1046a076c3a7874d0ea2202c40487f90f1a1d84394826f064a34840808041004e026406b43258ada376c2a9803b07a509be1cf826f0b9a09d2087cdfd020615a46ff856d1bb614f429d8301074e318c00581871b4637346dc800507d2043c0808041213a0c9401380e90e9e026465a880b006e082421c871f0161043e6fe81030ad6) (ReplayFast.packedGroup 6 0xcdc19a82f105ee09446908f611bb6092c6f583bd176e1fb431b8e0121563dc43cc426f826e09046e682511a42092c0028deb0b0a0ef41378e050d0e381c70184891bb600ec0f58da30c9e3ea470088090f161f641e785d10b4e10c46ff86110fc107ae09b82411b9a05a400286871c06381c03480a302ae2edc0dd82fb066a0ccc0f281eb07460ea4161859b0ecd09be12582411b9a04dc0028deb0b0a05a40ba84b105fe368c33f864f20f1090609b80a3000a37ac2c2831b03ba368c817907a83bb001434c81dd1bf504de0518d4d0e62028c0ab8deb000a04dc6dc826f1bf616f4120426f800a1a648128dcd04de381a120c1371b7205a40208d4d0146055c0028deb0b0a2edc1e88da30482373485c8e051c0e0eb41638335066e0a6c17c83590eae439470085990c6e1b3c2e082430c1d1d5e0b48bb7011a1fb403387358c6e040a1e8c1371b7205a40208d4d0146055c0358735011904de6f58005026e0fe41f790631bf504de6a6800510f6368c09b85570ab2419c70141379bd600140518585077a40cc3bf875720f604dc1f2879f0f921f7c1e88e0690f705a4002887b1b9a05d470286870d1a380c2468dfa90f7001434c82411bf51fbe2b990b48fdb0a4479282928ea70e5c793413d80d606ec7e1859b04a6095409e42c787520b1a125c0050aae156482a8e02814737ac0b480050146092c6fd83f90d321a343498dcd1c0a380c703818b02ea192c6d190af0d05092e0518deb000a092c2dec3ef20c505d603581748497028c8548169031a00146f585850496368c1208dcd04a2353485c8e051c0e16f440487d907a236e41d68335066e0be40028bb70b4e18443a990c505211d4e6a681690e6b03b486b43d1800a161432785a71c02184482643a78efe1d5a137c3ad066d09460b4800500d2123470186871c0a0bfc2588f6e849705a4051800500d6092c6e68175074d092e0518241800a1a5413741dd8d1e38142ce84b1060a40fa09ec1eb05de0d62051c0051bd605a45db8d2107a209446d1813d07f21a343498e051c06381c32587351fc21a0c700818503ba35346dc81a7075a3384197806701da0b2416180a304960902051c0e705163fb414880a30c7a08ba39ac00507f216141de82e105fe353424f815f20460f92341c0051fc238040ee8db90beb0eb419a41dd836e16141de861b046e193c0ed85310eae1dfc3d087ef07ca3ef42fa413d84a2368c1e88deb02d200146fd81dd07d20fbc6ed85a5027a36e482780ed1ec2415a09ec00502d212247018e070d0e381402283c3032234845db807f1a9a03f434182e105e640343a987ed0e6a04f424d84e30902149427e8107034e338403380a5004e153c2a2887b0dbe19ea341cd2101fa05a40c880050b0a1a0c7a687570efe1e840028585077a04ec1f34fbd8936410a7a6c169008a0f0c0db800503b608dc11a8e0119c2409c7f0863100ce14e404783dd01d21e3621484508d0740344fc87530fda1cd409e849b0cfe1b7c27141dd82d20f446fd819104a2368c69080051bd616141de81dd1a9a1e3470185570d0e38147038f4d1b72193c4d68fbd1c020b842cc86cf09a21a0a7a6ce0302d2064469083ad066a0cdc17982dd1e9a376c20b809501de067a7a6c0050aae00ec7a690be9f7b00142ab8169135a403420b874f1bb63dc6405803b1ee11e3600284891bb600ec2ac8585077a3f3c3cc880b0f1a41ca10fc169176e10c421c821f19693d3e2cc905a8c9f06dc7de41dd9a4205a46fd8f611bb600ec0028585077a07741f28799101605a47b08ddb000a15641de8f7083bb05a46fd8f611bb600ec002855900d206441de849b03ba0b841998153054a03ec7a741dd836e00142c2864f03b93ef611b861b1f793e067dd85a69ec3011420b901c8c9f00142c2902e84a30f44002816900d605d4702864f02d20f440c8806b02ea38140dd8d21000a37ac5db86871c0612246ed8f611a9a03f481582e103ca0ccc19a836905860e4c1ac825121ad3d86002816900d605d470286871c0606440dd8bb705f607940f58333066a166c1b482c307261d9e1ac825102050f461e88f808b7b00142c28fd287a337340028deb07a20fbc3b38dda87a337340028deb0b0a0f446a685bd1b4606dc3478e05205e077417084b102d2061c0a845bd82d20f446a6800500d2373424185bc843f03bc10f8154890706ec1828f6087a337346908deb02d203f48148e0507a2368c03584830b3a3f6a814c3bd20513f6e0dd81e9048e435a241cd2101fa37340b480051b720f446d181bb090626b420b8ddb1fb638142ce81eb06060e7c4d5905f86da0eba241cd211b9a0f446d184df1b9a36e42698482800f001c2d343d1800a0ef413a86950e9e380c40584890f1a376c2ac803b07a13f6e173902a98c70bec0a8470583760bf42ce81e68c9f1a346fd43e3885211620c4c1bb03d607a4177823e82eb06ec327416998c600140b483fd1bd505a60b4849b031237ec63180050e0a37aa0b4d05f031237ec63180050d1a1a4c7028e031c0e192c3a58da30b0e015c0b48d4d05fe3f847008deb20ba0ef4670806d1ede0f8a0b4c0050d1a38143498e030e96368c02b81691fb605d403d8d210062419e2478dda9fb700143a58da30b0e1c6c3bf87a11bd60ef47ed474b8b3a0bf43a5505f83123e067c08dfaa0ab)) (q (ReplayFast.packedGroup 6 0xdc81b8f269a8f41740c580051e9a204440e81031f1240bc6a3808101ea2edc79b902ca0bb3d347e9502b8e621e3a7a6d04d20563d3482dcce3103a335466f849f164b00142908f891649415e66f8063093e161482ac3e50f3a1efc29084cca05740ac826c18d033d410e1788577092940ae815818b033d40ce0d38d4ea05f40bc4c9502b9e9a40ac0359033207f32d407a5033903a1f8e3f18005205f069c2908d4ea0573e247a6881d000a40b479b8d479a8e372c8158dce9e6f3cdc1718d4d1a9d40b66a18da11b4a40ae290849f16493cde53789e50a4237b2702ce051e6d40a631f85b2a04f040c2c990849e9b3d34022856d05e2040c2c985ab0c5e1e327becd4f07e6352a7a6c0051efa33947a681910912336c34a8cea9efb20747be8004a04b2ed427e50239aa20fd46a54f7d8fda06447be83f52043069c6a850178d1e336a7bec7ed1bde3df424486951be9404e0d38d42a01b069c6a3500785c60b946ac4fe1a1e63e727efc069029d3f6e66f83eb19b920767ed8069048620727edc81d008a01040c38fd39c02124a7e8ccab086a367a7e1cf3f1efd3ef67dd8f7e995f372421a8cae9e273c4c6f784011bb134867bf855900761f6c670cf47208d20766708069000a2074049901d030a3e246e78dcb0a420fcc592849d1baa0b1c6908d9c9f5f10bc22f481da03a20727d4cf6f0d7d1fae02e87ea9f23161c0ed4f858ff227927bfc5590b4d3df66e883f51b953de667283f519bd20766708069000a1fb440e8093030a336c6e78dd11b9636cc02f85211ee316143128fcf1edf3edc2394f69830a024a7a6cce30816339279dc6250c3a385a79bcdd50d1a3742794d03b21b13c9e21a8f8a9e270fd41f58dde9b47368c35f4e078ae60bc2702c6910d32386a701c6250c463852700c4f109ee116a6fdcdfb0b6537fe05a80269bf71bac04b4deb86e6068a6edc0d7202e076a3f6c7ed1bda0fd47044ce180d200140488093203a060440e80f519c206ec16381031f12166c0f4906f046604fc6ed88111a9a338c6f68e1100be16347e7879b202a035c04c8897004d376e1e18027017210bc178845b0aee13c424a4ce1800a040c7c48ce11a9a338c6d28ded1b76373602f8db98d7e164411a8da38f420e9c0ed4d4d8a4229ba690c6bf0f361cc423986110b65338640887ef19c2338c6d28ded1b76382c02f8591073e08d4311876099c314843f683f30b2615b46db8da119be16bc11a8605147d32d60818bb7849221ee2cd81e8903b01a404880ef012606040cf4811902237b41f58ddc90230ffc1f98dd890171a3c6e248098076411a400cdb70c4a37ba3fcc2e102a100367a5800c8fef15a42d547ed88160fcc6f747e39f12264a3f0c59920c1163e2c78fae8faf16747ef47d18d4a3c4a327c5870c9d17462aa85d08f9f162482e47c982e243da3e3c5bb1f211f0e1b38f2884a300fc12841eb80ce07aa3bbc6170eed1f0602b90648f630f0c81647ab877a4082126c63704991ea60da8f7e89d31a9427447a78d523e1235dc6a50d75071e0da81c6839706d40e543cb87760f2a1e6c3bb07990f4e1dd83d283bf06dc0ef43e5877a0f920edc1b703b51b1e35386c68d9b1a9c36646c98d4e1b223d1c6a51e751ade35286b687cf0ef41f346b98d4a1ae2365c6a70d951e7e20280a28e131f44384477f8fa21f3a3bdc7d10f551c1e3bf87068e471dfc391471b8efe1c6a381c7c90e051dbe3e4879e8ecf1fdc3d447578fee1e8a3a6c8010edd1c064088700868720441a140ff902203fa39fc8110f4d13be40e84ee8e631fe43d8472b8ff21cfa38fc80b0e3d1be640486f88a671f5c29944ef8f8213ba384c7c709dd1c063e184ee86871dec1a140ff8e5603fa006c70100191be637c800c8e071c0c00647078e0e003237fc5470bcd1b5e02f90aa8dab133c80342df83220b7a361c3fb214d1b060dd8fc28d7f01947e8468387263cda2dec6ab0d81120e0388f7c87bb01bc7bc41fd837a07f21e8c6ab0da90f3e35586d683d306ec0f441e78376079a0ebc1b903ad074e0dc81d283ab06e40ea41e5837607921d1c6a90d7d0a8e0df82a283a306e40e842f98d521b0a178c3c307b90b1e038848284df14743a6421f80e241f20eec06f217505a61e18f6880ff017c0328cd6800b0b1c6f5807f00ca368c0dd805f19c205a410f806904de001404680db01c207a40f285430292009a002c00503ba09bc0b485a1008a134420e426f858e37ac03f80651b46087c0a882fb04dd07761638deb00fe01946d18169043e01a40ee8dcd05f6404c04942c79bd601fc0328da3043e05a40c2826f83ba3732128c0ef0119092e04982438026053a120c1850dfd08c603581bb048e07a2115c22b069208c210fc07f1a9a018c6f541eb81da023209bc0ed209d028e01d8a9c80ff00146f5813700fe0fe41f78dfb1bb6122470186950d0e1f8c6e6407f826e028c0ab8deb02d200141208dcd00fe37ec34686931c0a380c703817505fe192c3418da280ff09046e681370146055c0028deb0b0a0ef40b48bb704960944690826f1b723d846ed803b00fe381434381eb1c0e380c6d183ad066a0cdc17b82f105920d6416380ef01da439465a8ce11c02026c31b82430b820a347c881ff1bfe02b410f87230e120f3a163c2411b9a028c0ab813704de36e40b48e07075a) (ReplayFast.packedGroup 6 0x32ec348856921d232fa64fc30301aa10641f480051bb2355c68e8c9e9aaf0c0c20d8ded1aae372c0c290369aaf1a5c3488df51bee43b46fc4ca38f323d1c1e547b39aae356207dcdef0d32372a06ac303000a41cc06a87b31a26404c81990210606105c1f480050d7e1e647a38e13103a03ec07781a7194503ee18183e9000a1afc3cc8f4700be1e6c80a84171c263de480681a71e6e03ec00180d7046608ec6aa8cb91ab503ee07d8f8b88663e2a7bcc9e506362532689d01301160fa42c886bf0f323e6c7a387d92066105c0c6819109c2384c810905b1a2600ec7c5896f08ce3dfa709c1a71a911ece06a90368e0f38246e782e31ef10f9e815846e81ab41cc18183e9000a01a470682510f66017c1f380d51b4e40bc65540d586060f2402f8005077a01a412883e9036e164435f87990f420e9c06a870687cf0f9c6d284171b3d0f9e02f83bd00d209441f481b70b221afc3cc87a1074e1c1c1f3841701a91ece6d08e0f1c1a01a40db805d0f6637ba707d0671bd938361f48187030a38246d28dcf0d2a01743478e0f1c2638443f48e0d0f9e37b2836c4bd20d941ce83184bd20e613242628f89150141ce00284bd0a4241ca83bc4bd20da14840025063800a12f4181808b0a4241b27becdef0d1a1a4c8318df68beb0bfc2fa4d258d7e3edc2364d239a4601a48194d2384a2023465b80411a4a348a31fc1811a4600ec6928cb71c2618fc1e684331efa382c04c822101ae3f6e119828e9a4b00ec04d80af886a02ba121c0690485347668e8250993f32cc21a809b193d34760349036993f32cc01b80af1ea60f3237ecfdb193903ee0778d491aa63e2c110843102a903567a3805d036e053c0a88ff501f60b840ef80d50dfa3474658803b193d347640e80331a3932e61d6863705211ece3d98cb28e0f01a41288cb90136053c7fa80fb1a4a00cc38344758e6211d26abcd551ab61fa46ab507580d23fd2839cf89136541b67c4896ea0d7018413a47b38776026c40e803720d61e2a121c24301191c8e23680af0e461eca835c6f901f6053a82bc5150bdd40fe81f8db0a04701748118ded1b7236ea811d02d1b9a372c34b86911bea415c811502d9b6e36cc81a8697205a408a833c4171bb1418e6fa90579bf240fe3f48102a05b01746db8dc31b8e1f3c3f48dc0a04701746fb8db91b893ef63f586251f79001e7e78619000d3f6e84a881c9f0b1f6468fcf9b0d7d1936326868081471d3c3aa8f470ede1afc6ec80a31a3d3df6218843301a208847054f798d1e38442c387970d2a3c6c7078e130fb2192c7bf8f4f0c3238321f3cded1f0a3692181c3e700d60c0c04a8093007e40fa793cfb708dd047e08f8106903b00dc79347e98c963d3a3f0c05f1b72409c6d9445d9e7e0f2a1f3c7e1103a33541f3830308b91f8640e83e720da0c0c04a80ef07ce26b40d58f4314b9128623785a7086241aa238cdbb0942371222ec9ad026a29b21f3c303000a11741f38cd700d63df47ed43e7903a117466a87e1060600140308f7919be3f6c2c8856d200e10c43f184e30b6633b428f861109460f9c7db847088bb0c0c3f4902300d6024c01f809508ba03d27bec04501251fa618190230fc2207400284e30a3e3df40d387e8a00f01147a6c56d05e11fa602f85b30c223d346a180450ada42142c882f10fc6164c2188d591aaa11c411d87ad1e363e6c3f481df07ce19cc2fc4f7d903a40da6edc6050205351e2c385911bdd2ba611a8dda8fc300143f08ce307e6337a408c06b01251f8e2ca85b08fc3001440e81a71ef90c0e40e8d4710221f8c0c681910fc2333c66d9007010203bc66c839f205a0c0c6728597203207a483782db19d60e5c15a905f15d10c0e8168cdb19b20e7c66a8a6d14ba1a3c09d8ced14aa0c0c82f502d99b633641cf8cd519ae0b8c85650078fc61f8440e88111a8e00fc8308cd519ae337c0c88f13a04e336a3f0c7e31022351c01f881d0fc2401c04080ef206e3c4c8315007a0c2069c81b90572102040a3f0c03f0fc201ac83080ef034e00146a88d45020618942cd8a71165318140f447e1831a064481b87e101de419a3f0d05b00be00146a186bf02061e6c4f2873105c2401c594899308e6145429586110fc12ca60d78989164b0db40d047e38fc6337c40e8cd519c6127c4088b248fc72ca4408881d0fc602048168f138b2e07a47898102a0db40dc831c1a720af017c8318d42965320440ab881d000a2ca466a8ce520ae338a835c55305e141566a7849d1ab12ca682a881d102201ac3f18d4701de00140818f890b3607a430281a71a9e35446a285210c4a2ca282ac81102ae2074002902d19aa339466b8ce319be161c032849f20a941a61f2879d0f7e1332816c8111a8e20743f180ef2059352e6a58d42a05b00147c4902d034e352a833d01320b6352e02e8d4b20c736e46a2505ba01a404c17190212026161c02e87970eaa1dbc35f9037834e352a813c2e313c9401e806900720253c4e30285b2902300148138811031a40dc7895027800a416c8138f78a0c301ac048505d8b2a42c282dd0272047207400281a7204541360dd859b20de009c14f81069a8f41346a35037820638042c99019092d3d366a583eb1a91351e7a68d47000a204482d44f389e6149a817c0371e4e161481b4bb780d62eda79bcca31aa2352c6a4858500be)))) (q (q (ReplayFast.packedGroup 6 0x3ec8318ce3083606446728cdb01aa040a31fc32b075d17de1c883b08beb00dc21a853188de1ebc3d68f471f363f8223ac6250c3237021d4c59d03d10c9624782d68443041c01340fb80fe0c940ba80fb00be0014035830307d2088420d821f0206414437e83a90f363f3c1f0866b20aa127c70843a9843e1cc438383a8844301fc192817501f6017c035830307d2088420b81030b361b04837823305f611d47e783e10b0a19ac70d447580be1e643cd8f47202a069c06b8d511a92000c54e4221864a01fc11083a9834e353c164c18518c50886110800500fe0c940ba80fb00be0c0c1f485210bea2eec70d84750d12127409e8e19133e387416483a901160cda23ac63f1b790c9603f8303064a106c23a8663058e040c2f89033201a1a5c0d387b288eb0c0c1f4807f01f60c9420d8419015e165c002805f0206028c23a8ddd1c2236ec705858d0866188c7938fce88eb028c29085311baa36cc6e48dd320a610cc31184750f3514c634b86911c42388c2b586330b590c9603f853104420c946e88dbd0bee386c16390208bef0c0c20b8ddf000a03ec02f83e90b1a1a2c7e78e191c3a1e6c39881030f8e380c70a843308dd0c96110830300fe03ec2988417000a0fa439183250bed1c8e16381a7064a35122fbc80b1b6514c62988dcf1c121a3c70882c7206514c670282c720421a64806432580be16143128fcf0f363e6c19287d91efe169c6f48dc90a62155c34785f71bca379c3f48de28beb3dc42fa46df9f6e3f3a2fbc2390bed18fe70b8f3b1ede1b5a2fcc53f0bc903ee03f830307d2001431f80fb1c1e1c8c1e485590b422ed420e85f9032205d46fb86871bea37e42fec103027a0b241d483368bf318946e5868f0d2a37dc6fa8df90b3a192c3f4867b0bf237ca2e0c5c1013f027c0fe45f98d8a160411c85f91ed6169a07dc07f01f618fc00285211bde165c035906f03d20e5c13281bb0fc21c9c34b86911bea37e46fb856b20ba192c2d686e10bfa1b7c48647e1873e1c9e6e5821f206d03ee03f85a101f61a340ba8df68e4737bc20d8dec8c7f08846db45f58d321a346d981751b89088603f80af80d632d2044c6991b6501fe0448cd7000a0c0c03f80af19c6337c1f48cd908363394312841719ba16447c28f7e815f001418183e90112335c03f8cd919be02bc2908fa8815f1894311861d19ca339c0518ce88113088402f8005011201fc18183e9015e366c2fa8da7083610646d28d9f0a4218fc23987af0f5a3d1c7cd8fcf0dae14bc6d580a3079610cc6d4463f800a188c30e8da9014636aa2fac05f07d216143128fcf0f321e6c7a3873108e614846d284171b3e1564823803b1a3241d480940af800a01fc110805f01120c0c1f485910d7e1e841d385f50836106431f8235015e40cc02f86bf0f420e9c2c882350f3602bc39887078e0e148423947078c46187438381a70146354a383c1a71aa918fe35f87a1074e36ec6da85211a4a10cc6df863f0dfb069c6a2463f8b22017c057823b014637022fac30307d208846e6830307d2088403f80891b7a17d46dd84171b6a069c6a580690ab21afc3cc8f4710123fd468d45f580fe36f418183e90442001435f879b0e6212f4290841d1a4a11cc21886110c3e18646df8dc11b8e15cc2dd85e50d7a1a4c6e142518abe026c01b820901623d4c7ce4243846a017404d8037086a035c3938f471f3a14bc57442219b4240dc18180890442106c20c80691fea3f4a110c07f06060fa40028f7d1c1e37bc6db88011a8e3dfc7dd87ea815f1fe40ef40898606022c0028089015e106c6d28da10a42267c24f849d1a8636bc0c28d9d0d2e40fc6d640af800a0c0c04580af20ee383468940af81123682051c5930ad218bc2d64089811206140c890632065022603f830307d2022420d9022811301741f480890fc236e46a5902d1c19022602e800501160fa40448e0f1c1a02bc1e4818d1b6e351c6f780a320c902be3838d4e811325b425f906c80ff022466b830307d2001403f8ce30836105c6728cdf19ba02bc37e82210ab2328c35f422181de10c421981550442339a06ac68f0d2a33b467587e919dd02be0c381911e26335203fc08919ae0c0c00284bd0a42337c03f80af19b603541218cd5093e059450a852d075a0cdc4ae80ef1bd5090e29083e900d2094464e824319ca106466e84351a49090e0578cdb0d1a33b42fa8cee81ab16441f48157030a335424f9068815f1a6434b869119ca33ac67690ed19dd0226002830301aa022420c8d9f083636941f48521015e03bc7e88cab013600dc39140af815e001418180d5083602246d285211b42090c4cf849f1a8502be002830301aa106c0448da50a423684045899f093e12746a18daf030a16546ce86971b5a3ddc6d840898606035420c841b07d2001464f86bf0f321c7c044863f1bba348c0778cb7013600dc057463f81120c0c1f48005193e035420c907701de148435f87a1074e1e6c39890150b22017469284730862184431f8caf086a10cc65d85691f4e16b465e853f047617a40ef8283209132be02e8cb1013610dc06b8de1047615a47d38de28c7f34746578435086632fa044c30307d2001464f86bf0f3640543cc871f1e8e017406a84190836022c04490631bba18fc819499f9f12267a68ecdc90a421a5c34884731bca379c30890ea997f) (q (ReplayFast.packedGroup 6 0x1e4601e856719c11cae0c28eb11dda3b841ff80690e5638c410f841d01251cae0198e5b1b9a3b320d9c39f02f606ca391c0331cb600f42b3820503921d247b3904701563bb2120c1c104623bb40198e5b008200fc0428d3d199a08ac1028171134508c677680331cb63b343958e1f046200a4022803f1d6233341f68205048108c67768ecd04620a4e1f98ee084633bb4118872b05263bd470f87230ace1e7a391c2931dea387c03487911d6200f43358795048a072c0468181030a1c8a3cfceb10f2301a43cf47239d120ac469e42939c3e0a4c0198e5b0052011401f8eb1199a081439147539f0a169a395c2311dda010c3958ef505271a641498e888e57010c1188ecd00d23bb40198e5b189e07ac2b78091052638c41f48e891dc20e7c0af85211df225bc4b385930a5a1bac2d64723880a0902360c0690121088e11181d087af127c1f983e4851f010c11542418ace07247a0904684633b3477683d71b2d07ae2cb856f015f41bc0f481d70ea60752056c57b03ad01861b583af069e08b2019c061006602bc718403380c2343c12081eb1dc203bc66687231dda08c469e81710a4200cc766809b00ba1afc3cc879b1f521c7c80a872b0c2202b406b81b303fe08cc1ce828c83d709041188d3d051e3bd40f580690f3e3ac401d8ee11d9a1afc3cc8f47208e0f342a98567086a387c66680430607086c0ea41eb83d6365a149c069030a0232147c7231dda1b040308d0f046234f41208723051e387c1818eec851f161c776805d0072156c3c88f870f523a240ff82930fb23c6c0ed823304760a3c77c86371df90a4e2d386110e660a4a3c8c5870e823d9478d87db03b6169c11986110d320a447448733875a3bf2391c241046234f4391841708363ac47668ef5007615640864723848208c469e873301de3b8466687231d1206444d681591b2e3d8475884530e8f10d45354723846234f40b7824100c2343c39189ac8e670184396cd0f012a1c8e0c385fc84eb411c75842419dc20fa41208ef520523bf2120c3f51d9908c676682311dda01040308d0f048203bc7708ccd0e461cb47188bb704ea1b5c77c472d84623bb41208ee10e46018468780ef199a010413a86be8e470fac38342758f323d1c0d38d97203a3d8420d8eb1103a3bd2120c2311dda063402082751c62090404a470789163ac213ac06b011909061188eed08363bd40308d0f00be16141f48fcf0f420e9c12080691b2e09d4744805f0b0a3f3c3d083a703b61f3c1198ef919723bf2120c2311dda06348224231808207ac6cb8069030202340308d0f03d6365c766805f00d203bc7708ccd0a420fcc04d82311c622edc77c86d70f36405439880d708e608cc30c8f7b1de908c61f9805f0202060403485910d7e1e841d3814d05c21e5a0f5c0610227069c687410da12a411a008c01101cd02ae1ff8ee080c303b4033806101563ac40228417012102ae03080ed03d600a402180411c3e34f42b380ab07d2106c7668ef51dc2161438340ab812a413c0ab81871d12365c15880fd021a072a030c0ed00ce3bb43918d3d04623bd40ee8e310f3e3ac401d81eb008600fc70f8ccd0ace1ecc04a815700c23a2415881cb0e8e3d2c08940618ace00ec1dd81b70482365c07e80610f921cb43998f4b0df21d243c881c901560f4a3d9c3e9208e425476641eb81da019c04883e903d51e7e0228419012108c677680ed0f663a241188d971d9a0f5e25b849f12d908c63918d3d07ae3334019823101da019c120818507d2023402280431d62387c2ac879f1a421e5430882451dfa07241d681ff05251c8e07680670082024404683e9031607ac7448eb108321bf634c8ef483d703b403381eb0e463bd40ee8e310122106c7668eed0dfa347c3c588011a7a06046cb84b7093e1f84189830d05c6295a400c03b079a411c21885672036086c70f46fd9dc20f2437e47238e4608c62bf8587046238c2391c3d70e463b823d9c6991dd91c9e34a8efa87af3b84393809d007e03b4033809107d20f5c70f855b1d9a16142d387d91a3e38c412380e687af019c01f80ed01220fa4770809d043603440ea853507ae08c475887b31c611fe61b981a08fc3062c74447278c4a396c03387268f8f03a47f647b38b0e1c8c3d98f7f0c4a1c9c72d47b38fb2347c766472781d2186477c824f1fd91c8e1e48ccd08a610d406a86251cb603b44b547078086010401f8e1f1a7a333440e80d50f2a186431282451df23bf472d8f87049e03b465c8e888dfb3334229843512d51b0634c8e888cd700f482345fd834e365a250c5871f790c0e1db86931df5066e3b882ec82bf164403282371b4504f62c283f51f9e1e6c7cd87310fb2128207dc25710f503567e1881c80ff03ec03f830307d2337c33586c119aa018c06a8ce3093e17f40ba8ced0f561e74805810316fe01ac2cd8bb7027a41bc170815f199e0104046819b01e917f607d8cdf0d82335406a8ce3093e19ac66d816b13610356181807f01f619ac5bf841b19ca035466d817519da1a1c67585fd19dd035607d83030206106c06a8ce48d8319ac07d8cdf00fe01ac1818005058e33b43608ce308363394081859b20de0bec80b46c1858e33b41f486c119ca087c3488cda8d830b1c676849d0a42163403586c10b3641bc17d8cdb02f626c2360cce90c323dbc1ef466b8606) (ReplayFast.packedGroup 6 0xe3e08eb11df23b342c480331932000c627806f03d63f5c70f41eb809e07aa3e0cef91d9a16240198c9900623ed2383c0331932103420187071dd917f62c58dfc800702ac72d8ef90066326468780031d121f2478d87c11c62087c2fe47c980063a243e480331932014c38886f900f11f260198c99005200bc0168e1f1a7a1c962b782df8596075a001c033193202ac72d8ef90f92000c018802d1d6234f42458eed02fa1c9438882df00f91c960198c990472014c39247c18b161f023a8c2b30ea11f260558e5b1df208e40198c9900a61e7c38a876520821874770479f8066326403c807502fa05cc7768d3d0916090a3cbc5671f391d462b281ca81571be40558ccd1df200cc64c8ecd0daf1624145c02b1f69077614d830a838f0fa42d940d7806605dc64c40ab9dc23be40198c9901563a2406b8e3103ba343c0e386d71dda05f4145807c8daf00cc64c81dd1a1e014c2cb8ef904463ac4018807905171c447cd86d71d99088e2b684150b61071e01982231931035e7448ef90066326402b858b038e343c11d81db0ea21d5480a901f01ae000c3e48075080610340b98eb11dda122c69e41c79df2162c0758e89006632640bb81c704470fdc76641c7813a00cc64c80571d123f1c03e8d970e2201b478d81db0466039a055c7330df23be40198c990446086c70f802f038e38c40ee821f1a1e365c76681b30155071e0198c990df2088c10d8e1f005e07fc77c80570b1601e40198c9900ae00bc38987111eca3c6c0e38797054a0b8419742238f3e1fac111828b1c611fae0198c99005200bc0ea8e1e85173be42c580331932015c3e48d0f01d60a2c11987b28f3f1be40198c990ade1e7a3f0c56d1d611e7e70f802f0f3d1f262c5805704761ece03c8fc503b51e7e3968ecc8f231c7403d472d9df200cc64c87238b123ed238ecce10e251be60198c990a6308fc76642df881a3b82121ceb108063b82120c033193208fe1fb8ee08157014c0554223843e365c0ee8ef91d9a06cc68780331932014c77083f7015506ce01981611931062602d821b03aa400429a8537057e062411f801703ce07f417a835881571b5c7d8807680b70b1411140339d9a016c01f80ab03663a240c880330b0a164477a8e3108362042019c05b007e02ac0d98e8900663bd420d82df01d24074118c5fd1a1d00ce0198e5b0462090403580671c62343c3f58f1b0fb208ac770424180b600fc05581b31d1206440498231015600cc72d83e9082e3b84758822b0e461cac3ec422b8c4a0fd42d3405b9dc200cc05581b31d12064402d8045082e3f0202dc0331cb633341158d971d620eec01b84350a620904687809b00b61be40358ecd1c620fac12146f98456365c66680ab03663a240c880331cb6043c0498d3d008603f470f81b5040a1be438e80b0848302ac0d98e89032208ac6cb803300ce043c0498d3d008605641208e1e8a6302ac0198e5b07d2106c7668ef500c61894298422b999a02ac0198e5b1ec23ac411583e908363b8477a8435103a18941f3422b999a02ac7b08eb10066396c80e80431c3e08ac1028ee1086a114c51741b38e5a06cc055841b0f22343c01980f5007e40742fe472d836602ac20d872d0f2302ac0d9841b00ce1e4401f80e901211e466668067015606cc20d80331cb61ca469e87911c3e08ac10282b114560dcc0ce47918366010c2b781d703aa0dc40ce41b39dea06cc770473d9f3a3cfc2d3472b9a3e38c2391c4010066396c31280d5199a00fc7bf87d91f3602ac0358fcf00c6017c6cb8d0f030e03a404641b38066396c05586951df6122475881b30802189406a8ccd007e3dfc3ee87650e46387c2bc81d503fe0e7c13b4723836600cc72d80ab0d2a3bec2448eb1080218947bf87db1eca3e1c2468d3c836706cc77a85851d9906ce77081b30e4638c20d9c0ab083615fc1898c4f00d643540d98eb10e52406470f8d3d05b60ac452483eb1d991c8e2c88ecc8dfb00d410281c88527106c021901c846302ac2ac85571d62122477d41138282041a055c1131d9a3bb414980ab1dc104360348f688157313c0558e1f036638c42b7810d1d9a3bb40198e5b0a423ea4308861d0b5e164c77c41b3808601ac0f5417b8ade0752086cee11d9a06cc75882310116020c1f480ab1c3e010c77680331cb6313c20e81eb0ade38c40eb810d1d12373468780e9199a114c0bd8435135d04360d98eb107d202ac70f83b705963bec69e8563007604320d9c41902273bd40558e1f1dda1a4c77d8699076e3a22055c2311dda00cc72d80ab022603a47708ccd006a081476683f30366106477a855b0c4a1ea42c284f19eca1f6c2d341b39dda08c40898ee101d200cc0e0822b1cb633341028ecd07e628b2089cee11a1e02ac77685210226017c766411382263bb47c48ecd07e629ba0b5c4791fd5044e0198e5b07d210647668f711de902ae7588eed01563bb40b582310226022c77081b31a9905ae089818b02d506ce24984f10a4d044e0d98d971dda3b840b2811282d73b840d98d971dda3a240b58eb1046200cc72d83ff0226022c1cf852114ba29bc6fd86fc822706cc6cb823100660904074811284833ac40e08e5b199a08ac2298205086a270a0d9ceb104623bb40198e5b04821c8c66680e91a1e3b841ff85210e563a243c8873d036509163ca82450395))) (q (q (ReplayFast.packedGroup 6 0x1b2a651c0b7004d327e06d80a6993b14b429385170ddd3266384881698c73cb435b4c4f8a221c1a54ec3a11e421ae221dc52f087526261b28a9c8feb15dc17846fd8a221bf205dc0bb048626241218f5d0fe9090e1bb824285831b941604b7f8cce1b22594c0c5033a08b4113812115d315d40eb4a9d857a1d3440986b68d673c44359472586d609e4392484188f212d205dc8410175267e0628f3c932303140ce49858d3e260625e8f8889e713cc22844d789ae3e22486c4dd1f1121061b58f02900317cc3f840bb817626b2160c5dd1e91085e40b877f0a4502ee0ab80bb042e2002142c5df019208b210bc0c51e8502ee0ab8377035a06ac4c98989019e3c1c28a8991034202ec10b828504f226544c0884113321aac1ca86e307a20d641d982f305820cca420c38b0a2217cc48647f18fe21b2a05dc1ad13263c1c05d83770342011c0d589890a2a1e444cc8809132a26142f885f3130211140728fe3108126163c889990a220e3c0678991121b2434295495d891a0e8a486c6e90d96265c40f8503101e1e8c3ba898490f71cfc22048098dd6400a400c377048626243fac1ab12b11fae7fe820c8fc31fd415e47c1903e203c3d1479f86a608a23c8c3950dc60ed23bac12d03411dae3348efe8e673ce435b472d8d3e1cae38588208e4f09f4392c39307691c761c9825e8e0f0e2437ec6690d911be61fe817e83cf165c0f345318f762092297c77b102d0b46409870b0d450a2e68581a71b1d09d640a87670881090e06281a284830e441938f0a83a701340e841b38ade074a06bc39106560eca036c1811fe9016e2b7804303a900ce0368f16803316440ed40039d9a016c70f8003003203ec71885910df200cc7eb8c9880b700cc64c85311d9a00cc64c805b1a7a00b4001801901f64224718405b83663bd4001805b0066326400c80fb1c62015c02687251d12090408082430e22035c13a807a8487000c00c80fb0e5506ce0198c990006006407d8e3100ae06cc168828b1a7a013416982cb1df6075c2ab8242851706cc001801901f638c40198c9900ae0a2a168c1b30006006407d8e310066326402b8e890a5e0b4c3934275806200ac7588ccd013a3db20d9c033193206cc0bb8e88836700cc64c81b3059605b469e41b382ae06cc6cb82750e5a34f213ac05b03720064026810105a2075c0e8853b004e07dc04e822d0e660cda02dc033193200640368d9702c200640368ecd0066326402d8ef507fa090400180fb1c6209d40198c9907fa015c165852f9a7a0a2e016905884eb00cc64c80191d9a016c77a83fd001e000c07d8e3100ae075c2a982438af63ac401887908483000c00c80fb1c62365c8138e8880b715bc001805b1f4d03ee03780fa838f1de43b582bc803300cc64c82411a1e014c00c8eb1006201e43898f4720623bec82380191d62071c2b382d31c3d09060198c99048600660e3801909163bb20f5c7790eb2084200cc1c71dc21c1c00c80332146326200cc7111f36071c00c8e311dc21c1c0f5423f8af6013c0ea41eb8d7e3b320e3cd3d038e3bd40198c99003238c40f5858705163b32118c7750951071e0198c99005a00647188d0f00a63b342c881c71cb641943aa901f047e01e20e3c03319323b340168d0f00a6090403c80030c6a071c00186350e263d1c0198c99005a1f042a9856d04e9062602687248033062477a80191d12087c1184019806632640bb81891dea00cc64c86fd1c3e00bc68780530f3e1c4c7b287511df615ac7a380190006166c29782b11a7a16ac1f4848f1d62159c33546fd83123bd400c871d000514be0198c99005e014c03a87131eca1d4477d856b0e223e6c0e5852f0b5600cc64c80530df91c762b78fa68dfb0fa43f54189831200640198e5b1dc203dc7c642f58af6013c05742d1809a0b441bb81d085a701342bc82d303ad0a2e0168fb484a7156c37e41fd8e3a01e200ccd0f0006006477a805b8c663bf200cc0030b36006459480331932014c0388ecd1b2e0ff42c281671fb900660198c990c22000c2cd8053189e3a240fe81e720de09541298ecd0032003c10c8e1f00b60d6415f82a30a72075a0fece890c22000c30281fc80b700cc64c80530432387c02d828b199908662c283fd043107f617782f50006166c0198c9900a607a400b800f1d9a0ff42c281fd1c3e0866017855b0f2507f662781fd0516333402d8218851716140198c9907fa0a2a0fec1d103aa0b1429b81fd06b11f067d380028313000c124859b1a1e1f0477a863503ce3b343f081890e263d947d380030c6a00cc64c85530a6e15bc2b5860f1c3e3bec28e8399005e07240e582b307a207fc74483ad05191f860198c9907d20fc43f085ae8f83343c0198c9910121f040c4c0331932014c4008ccd0312387c01780788313000c124859b00663264627821b009207a40ea818900e215ec7448d971d62059c405c03100f520260198c991a1e014c0198c990e223e6c76683fd095d2006015805300f11fae7e78ecc8f9300ac2c086190f271e4c03c41eb80661f0464c400380063bd40198c9903d61f062078ee08e5b00cc0b68c98843308641ac41eb9d9a3b840198c9900b23be40018ef5000e1cb42ac8557005a3ac477d848f1a79001e2c080068157159c7ce81c9086207fc7f440039d9a090477c8ecd0156396c001815f1c61) (ReplayFast.packedGroup 6 0xbb270ec3610d6d386e33c86d89c33180436c4ccd8cd2333270bc60b01ca040a709c3751c2538363008e0c9c2b147486445db8bb63d22709c65f05f138465438abd14f1383e03380909c1b14741e746c18d820652705c4d308f24012072c0e51f71382626c819680e301c40f44e058a3a0f8a6fec31914b137ee0548cdc9bf30b5c16c804d03a937de38687849bbb172c560467787aa377424842dd844a0b7233ac6770ce937d612d806f04bd37ce1ea84209bdf012c2124de9834237a40d14ded809205ea037c06f20dd37a602380d09bcf068c0d080471fd137961cd8f589bc70f1422c4ddf87aa113215fc2bf06b119d633a8550999f137c667430380920c0a3bac3730ee9377627b844c957b172455e4dd983ea3c222fdc5fb0bfe15426d3c51908bd20061c688008f93103c3e4400787ea001a36bc5870dad05f61fd817c9a930fec6a4422b8b0a08aa250c401094132ae1c68caa8acb15946d34d5180b23542685c4791a15056e016815a850b0a1c14243d780c60f5a6eac05d20c937262888dc88f2f00f43cb4d598b32356200cc06500312ade1b78ab680db01a403647ab80c61eaa6e9c3611e452a4e1b78a929ba310648034dcf834634340684dcd8342068c04e8f5a9b9704ac0d24dc9871e1b226dcc0c50f2136c637b8f569b5f09ac7d147f18dce3d423cfc3830be609ac3f8470789ce13941c186670e0e1b221b8c3710f3e0b5a6d6cfe71869111e22384fc9b57015c7c84da9885205aa6d3c2b90395001e03280069ab73d1c6ad4ce1807a33820edcf8103b5193e2ac84050c9d367e2b38d9e9b4b100405d4d9d80ca36726cfc03d1b3d1f3e03287ce9b4713447a74da1807a159c0e44d9f9f3a3d040e44d9d8b22368a0fec03103f9365e31282189b1f108c05d4d5b8ab23e726acc5bb0d9e18c43074225809208926abc56921151fde027852c8c7718ec2cb87f6844b15d411281d49aab03b422d452d843a14b26a9c409017535461f88fce9a9f0fc405d4a399f7e072206ac40101a91b5e2aa85a68bfb0fdc36b4301846e0c042fe411185c628e2006c00d02211c7e20280ba88df10d423745f587de02ea237c3eb006e11bc2fa87af001202c638f80b09a9b089c2f54d4b8b2e16b26a4c0591f661b0a6a3c5470bd9086602c82189a8701943274d3d80ae01e20bec05902fa01ea692c2e121b1348e1f580ba8e87103405d40758e8601d268ec579092d056e02a815b00e9026e04d80b09a330f9c7ce479380b218842aa83fd0b0a1e4a128c43904a11f9e3f38f671f391e9e7b28762847308e413846fb87d21bea278c4f10f5117661ba87a68ba7174c2ec85509a2715cc2b884908b7f1abc2df84fc9a1f06f40dd82589a1b3cf40238b2c8cbb07e412f465987860f14226433b8cb219742a842158b521072107c2150676083a685c4d3199d33a674f8c8d07e23ad205dcce9017606ac4d64cef81be040a676c3730152068a05dc0bb14b932d61bd83a284eb140c13a8cb499d712347c44ce98176243452e81af14dd339e28e83d099bb0d7c1338cdc84c3031c671425d84c20d3c12e4ce58152338e092819e8f230dcc3c84cdf81c21814140825e89d313fc10b84e899bb07bc1084cdb815203c266bc5db0899333e09284928d37168434d4b2f818e3cf2295c5170db614aa596c37b03412cae26e8c9c964702a4084819e9643031c0cf42018caa173c65a8f23101a204c3bc874d04012c7628087a288ff045423f810681772aec05d4add80de079256dcd93034e343256cc5f315af0e3c28886ca95770db47814ab7872a1b741d94997885e029a4bcc39304fa0eba3c8c123033914b62ba81d4817702ec29689ad035a0db45378f430f22170c4bc8cbd132e2ad42e48abb15271ba47a4499786da172c2e68ccf0dd22c824bcc36d12f2172c66786e9132d1e464b480bb0a5a26b40d68a6f0f2214441c78611197a400c37485eb152609f456e8611101a3c343658ab71c8e186c2d98ed4956f184430e86190b663942549cab7017614b44d681ad14de1e4465e90030dd214441c78b1d0be62a4c56d8ad706ce140c35c880d1e1a1b2433384cf15b12c7605d852d135a06b45378791197a400c3748511071e1b2c40f880f15bb29cc5358a2d06ce2af628186b8956f26b40d68f8914dd26660f781ea8f131a9c33482970f121b224c9c1e106651e463c8899902ba2adc4c985cd197a2c724ccc999157a32f42e68b228f2329bc3c8815d13311e461b68f43197a05745938b2f15ba1e4453a4add8152099413e815d15ba2af459181ef06ce140c3e18ffd0d7120061348800964f1ba48014ab98d3e1cac36449958d9a3c3c0d4452d8176335c2968809132914b61b681a115721ba429683a2957332f44048ab9163e2cac2e78503164e2cb40aec6e302b92c9e5958367071e144435c880d1e1a1b2433386d5164d335e53781ad135933563bc87590419333e2e185cb0b9a3d244cb80c7164113ae22084eb0a4533362f986c6997f20543ae8cb6997b031c7a14cbb815232da65cc39304fe0ed265bc1ef04d2084265ac5cf0a061aea657c37b1e911db628184e885771d6c3b68cae84030d0410082ba995f08441a082bc8a5b12342964ca38dca400a64fc42f193d2dfe2868b7e8c7f0e4431f47078a6212a21bcc5090e0d0b061bc82c0818303046514cab8be6)) (q (ReplayFast.packedGroup 6 0x1a5460950018916400283dc6ad0d56167433d4b8b979e3df45ec855707fa016411587df203e01e4016848b171541e65a9840b16a941de60c840f0b4e18945f14f7d8d5a1aa47be47698b4e1da469e50758e223e6c86087769efb0b347be507382be310a836c6ad0d5619ec33e849b05c23ca2834c66718b53ca67948776a0cf12c433d506581d63fa2831c6990d2a30ea82dc02b005a2d8a82cc4391f39202e204880a91ff305c1f88b6091ef23fc33388f6a0ab0d2c1a886a90d56414e1d786ee9cb71ab43558e5aa05f414c60584011851315e5fc83f917e9300e8178c030d2a315a817c68f205d414e202840b18114146602868f18b5413e8188c3ca09341241fa8401180d412660c83ef181130f661e8bf8a08b1a3c61250418a4e3f9a81fc6af0d5a06e41e1857b0aa115762ae8433079540de2e88695189940ce2c28587179940c634c868d180540be3438c00987b1a3c61e4f1d8ab2155c6094dd58b22375478e8da087470dbc1d1502d80ca076a809c2070391268602e823503b51e9e3d38276933b15dc809499b933a26842e7899a933b17342e5899c83b7161c0ed41cd8ace0732815cf2312dd40a603480412135409e30e8300a047081c5154d4185620acc6a05021818e114a80cc2e11e3643627e6c067011d1f9e10d823e8eef16447e643d3887200dc3f3877685af0da416b83b0839b07341e9501780d607a280ac5cd14690e8e37483a2a027133c78a500d86de1ba41da4e1d8ffe3872805c26d074120161b786e70bb51eee3dd8804a00f182428e8458a00b0c7c3c34f37871e2dfa0d4c38f035112ae33384aa82fb00bc0be499781de3cda2b2c0390ac91e262b58d4a81c7038c4cb420186ce0802055c03d01550aee1b182ba87130e243c44b2986ee2ca22c7c0650b1d31de29d85b0839f15ac0e742c58a320b1208bcc770802324a089c11702250c9619282d4a003122416c4ff589ea13ec22f4feb8c66040a7f0c51909693f7602582f09b4f10bc6d34b07960e125a16bc34d068a0b5a7ebc4f509f6116208fc47d023d3f4e2048e9c9fa3211c23188428b1708dc2c54fc78aea17b27e2c56b0ade0b5a3b0c50909d1162e2c587609f8306b44b14fbf835a25326a3c5391a8d3466219855f1a31044e23e8112960f05a416d429d898e2c1a061c0c3004d047e14e811e94770e2c51d4f8d8a7a152c2f64113853a044a7c2c3450db13dee7598ed107fa322a162d0d108b108860c5818504410afe16282be9ee3118c2744f41818e068a791c1af12cd3bfe0d681af12ad384628384a484eb173c1b3827495c7119477f478787061e1c5bf43b395c632da179c37f0a221a9c136835d03de32ac40f88270eb63dac3878f41054e0e8206bc0d7072a0bcc1b68f8d07650bce06b8f570a3a16f44b7839507a21aac1b68f5507660a0c1798f7a895312a43d140d781ae2932567cf231045035e545836d01ae3efc4b740d781ae2a1c1b6896f0e4e2b3a06bc39101ae25bc1418f5481af0e44543836d12de32f406b8f550e4e09947c286a7146229e451f838f0a220d8c2e681ef1956207c4078ddd1c223dc45444fbf818a0a0c0ce8f55069e089c574c22d009a2ba27dec333012d2b3e56786a7146228fc52c82971ed6207c6664fbb8cae0e8a0f1c1e30c160972571cae30eb13ee66558f3915793ece79c86b89f530a5c7b5430d828607841864f91a002074c0ce42ef86b20bbc12c4f8d95760cca7c2ca4d064226ca7c0c5a501753df62bc866087bb0f748524f7b86b217040d1401180ce00440474f79825e06a2627cc4f0ed9033609080cc9e433c847d1472b8e561a827a5c3371c75372e1bb80cb1b95080e1b1820305660a9c7a54f7781523cf270fc5cb1c3d3dc679e8b2d0152042415d4f6f8b96374a066c0cd033d3a261b086b8802f005c7444f6d8cd20c527b5c1ef06c60d0a7b4c5030f45387e32a86b4862b0a5c18a8e1e9bbb1d6c1a182ad04192b2640d85bb1ea51a063408b35159217345a046818d0217246ee46818d022b1a7b3c2270b7619d62ba85e48c0f0e6428e86750c0e1b6233ac51d0aa219d430486d8989f3ce46274efd9ece3bf45754f67863e0c5c57e4f5986ca2af27a9c5350c1d386e1cc8e1a9dfb0c645734ae39e1a32aa567cefd159e0e245714f4b8efa206435a404980922cf62b781d68a8315ac2d685410cc101be2cb806e815b013c0564b058ad61982581cb3d16062c1259ec6690cda2cf27a0c35f04193cfe1af82109bf30dd46fc82f8802f005c00780d09e6f00fc830452f887e14bc3b64e058c1a3812340c5cf166512a627384a88a8f151c29f86809e5b15c42f3499783f2265a793c1bd0376096a32ec0e50cb93c8e3868628885b10b40b54f179ffa1ad2789c5690b5a14fc2f3465d84ba19740f08026859f0b3c65a4f1188f2125c24a84d10fdd14c629884a49e1f10bc06846bb86ce08447fe86ba9bf30b5c2ba8df89e171aa46d44e0d872a3832784c4330f2d08f61c685f304793bfe2d2862c9dfb0e141c68b049df713e42494e0d8dc23832167c2cf165933361c28ccc9df31bb404b4ef58c1a098a581c667160537d6306826f0b3a37d2776c3ef18fd3b8601f808c9d9b3e9c2d685950db13ac628c84589d1300fc0474e5b8b2a19f21b8c38d16fd073e0e783709c63097c12c859b1c4701ac8374e1f8266) (ReplayFast.packedGroup 6 0x6e42b7845d03fa05cc60a85950aa222c444e85c91159117635786ad112e1544149c5931fad05ce0dc8285007615bc0fe8c09213e1aac0b9843716da0c0c5f08623151e352c33486671e522f2a0fecc17031318cc7eb41738cc61abc35684f50d521aac27c889d08ba154425984d51b5a305a01dd09f077a0a1435786ad0d521aac0dc8189007607f42af82930ade05cc2198a6b14fa227444c8a7f1f3a15443c5857f0b2616542d48a7b0c2a171462986650fa505ce149856f03fa157c0c4803b02120a142b18efb208e3df43c5879517ee3e6c38d817316a6010c20d901d0fc62e943d58c3282e701640b9456382124282149c189021213e468e81fd0abe062401d909f077a0a1435786ad0d521aac0dc82930ac630ac2198a7d113a226453f8f9d14f617142a8878b0c2a15fc78d8c430fa63f242cc8bd3188e19bc86c4563852607f484f85630866187c53d45638b0a07f42af81890076427c1de82850d5e1ab435486ab03721744181856316e2184c21c9059185e29f444e889914fe1e2c2e285510fa616643328c328ba316140fe8189050a2f943108d20852706241428611052618440fe855f031200ec84f82850d5a06e4615843314d622747ce84210f1e010c3f281d503fe431c2fd8c428ac7157c2c285a70fb63d1c7c5905916e107f60c4909f050a1abc35481fd185a15d42f28611172a30ac149c5851a4107f60c481091df60624084909f050a13e424b85791efa07f40dc84f50d5a13ec35782850af20a4c26884cf112e29ac537855108ce29c42ff845885273df42bc86af09f61ab427a83510d560d5414986630ac6228c542866914ae0c247e484588ac7198c35786ad06a21aac1aa86670cda22d452d830908df3f247eb445d94fe199c53b42938af20a1435786a9045608942f285ed0c2207fc10e829308de2dea149c6ad0d56417483d867b17d22f4c2cc907284571aac620905d000507f635786a90d56161469086110c3217946288bfd18961bb434786d50fd2000a0c4d09f050a13ec27a86a90d5613e422e82d309222e7c0c48037086a29ac44e8a7f079a134426d878b1e8e29dc78d87db0cce158c2e881fd08420a4c2c280d504561844376896b1aaa2fc22e8c6af0d5a1aa40dc856f0aa216542d485e50005158e1428563206e0a4e3558c4720f619fc6928bd283132e7c22e82d309f2124484f82850d5a1aa4355818903fa0a4c2e1843314d629fc1e5842109a2136c26f8f4714ee1f6c333856316e6312462381550dda3d3c32145638b0a187c7bf429385a606240fe828505260b7c165857503a62dd4620821b17d64294115429385a60a4c0c48563044a17445b5456397fa1a546204293989a08945bc41fd8ab2158c622418985a6013459e8129206e06245b181fd044a158c6264189831215bc14284f506a21aac1aa84f908360a4c53a89ad0fc612ec1858a6d14aa04d43398ba883fb0a145b1822503fa2d6281bc56f050a1abc35686a90d5606e42198a6b113a29fc26884db0aa229dc2ca85a90cce1bb462d4b9f88ba0b4c27c8491213e0a140dc8c310ac62e7c615856f031242bc61690b108722dc41818be5206e2d4c0fec05903f942c635786ad0d521aac535889d09b6154461a8dad8b521bb25cfc45d05a630c427c8491213e0a145cf8c2d21622f946d68b71215a06340aa4dad887229ac26d8dad186a1a541d68bf682ab086c0778154a1632e7c616858505a630c42b182850c42169c852c7db0fb23d1c7cd90a4a15f15bc35786a9172a1792856d09f050a1aa4181821b0ade10845398a6b0b9e28b2091c0ef03a2048c0aa5037973e0b4c14290371856106c05d503797ee0994616834b06a21aa42c290370c421f743b290ab875e0e7c5338a5f0b9e09da82cc03720b12e7e1698c310d5e1aa42ba85e505be2fdc5ca869518552e5631c8c34971b057c6254b638ade0a1435786a9168a2dd401885e50c5e1c8c5bb45d18d2a2dca22ecb9516c6427c14284f9092e3bec2bc85d108ba2e625b1c433086a2e6c1128b628ba31aac5358a7f09a229dc82e8667173d117635786a90b0a11745b180d50c22187c2f28b9a88bb1564142822506062e6c5c6843308ba1742854c59520d930063498699180105ce0b9807aa14f3e6c35786ad112e15442ce86bf179542968238001095d428e35686ab0b3a0bf433e50a189f2125a7ccc3091f310b7e02682dea13331243438c5887c7214c2e48846850b0fa414283e302d2426485083f707e23022850cb5307d62d3a84cc28507d20f8c0b48b51180e100c60c43e3a13213d484f903f0b260f8a84fc4fb089e08942265099a1320a1484dcb57183a0fdc6155099850a3eae7d58b5307fa3062142c285212f019c846c4f509f6116a841d08702d1306e60e8c0d07d630aa142c3e90086024c1a5835518360a1484180ac98370fa4846872906960682142c3e9008602441ab834b211a08fc0b482850b66306c8478c1907f230aa847c40b07e6307260dcc1b186e0fd4614508da11a423c60d83eb1851423e1ff83ed183142366038c0907e6302a845c357069607440eb85750459422680e8729020d420e2449082a10f13ec3fb87e708a14216347868717e63df46094b5d8d0e2d72841c72903220b62831d06318021a4c5fc50458b3a2fd48228c1ca1032fec5f98b8f0c3e348283ecbf3181a))))) (q (q (q (ReplayFast.packedGroup 6 0x40fc2bf823f03fe0f0c14286af0d5a307c6118b930fee155c0168be30c4a013483b8bcd0fba1f7c7e48765203e3084138823902b608cc5c28ba305f62b720bdc07916a100ae03c8b5100f200dc81f802b0b2e4112015c17b00f200dc11f81ff207e00ac60e8be3179a164c02b9027184100ae0bd8079022a00dc81f857f050a307c1128b6f17c62fd45e6802b04361a3c11b8c250b3230820bdc079022a00dc3fb8c1e80f3045401b80790fee2d6408a80370fce1fdc5ba802b207e15fc1428fb480f31abc01b83c30d5a15ec2378115006e40fc03c81d102f62fac5f482250b262da42fe8bec82f70a1401b903f00f2074408a857f03a6164c2cc8c41044a05ec7da41d383a6045401b903f050a057c6258c43044a16540fe8c530056163a0e8c29316ad01e614281d100f22d2c5a4815f16b501e62d08037207e167c08a82850d5601640e9825100f200ac0fe8225171a2faa128c711203241d20fecb6902be2dda0e9c11517aa2f5c11285fd16cd07462d08115006e40fc2cc81d103a62f545e38bdb044a05ec6a48bd117161a3c5e441d3806e40fc2cc811503fa016414281d31a7907f62d080370af600b40bd822500062e6c34782df17f9074e1428fd482f700dc2bd802b20b60b7c0bd41d1806e40fc2cc80ad16be1a3c5a682cd16b9045601b903f0afe0a1427d84f5022a07440e98b570c3e15545a884590b361d4c5a441d3806e08fc2e18357069606dc1168fd7006e40fc27d84f508b6182c03387c683a300dc149903e836f00dc05687e71bd505ce2cc8fd682ab13d482041158b8600dc81f8073022a05540b990830b52108a0bdcb7316f61a3c5b54173806e40fc14980370af60f0c35681b90bf6190a0aac11500e600dc81f817302aa06dc149842302f506de311861517d2164c5f64155822a00dc841903f052605520b9c61f02e605ee1428a7082e7168408a815580e6108a091c2df0929045601b86a90d56048c20a8155022a1f9c84384db0dda05cc30f8c4882e729ec21b8b7c822b045430f803702aa08fc2e18357069608b40628970822b00dc0aa903f1fae16642cd8123082a045414286ab183a2fa45e98c470c462a3c541867313c9055601b8fd70af60f0c35681b90bf5048e01b84fb0b8605a411f845101920a144b44115850a02ec01b83d509a205a2026c5870c4a1da201dc237043500de01b807303fa427c01d8285180e01342108115183e08943a38b6e822b00ec603804d03fa00dc0398421213e0a1404dc43314d5013601b803b180e00c40fe909f050a06e42b7809b183e157c2198f9d0f1e1f9402681ff0246308408a86111f4d048e30a90c6809b00ec60381fd0136307c219803700620a142af8f9d0f163c6c2b783bb0d5e1ab40dc81b302f600542a885950b2e06dc6128bcd184642441668bf4806f07f484f803b037200dc2b78c07009a026c60f84331fae045635786ad0b2615444968633184d026e01d909f02e618e4613404d807601345f181fd213e18443118173183d013601b803b16a2016c0ff8c070ade07f484f82850d5e13ec27a86ab037201341818c1f16de157c21990590f1e1f9404d86110c2a048c610409b8d5e1ab48638c210b2618d44968550806f07f401d8285180e2d4460e8037183e10cc30f809b16de0f9c40e409b8136010c84f8154813707f401d8c07183a00dc60f84330086427c142834b03722f8c04d8b6f03a22f34250889d170a019c08a41d183a23f5a04dc61f0ab20f4c12882d3184203ec5c240378076301c0fe909f050a0894026817303a62dbc5f1861103fe00dc21a881d0f1e3d1c39087db01362e1416980fb0b6e3082169d03301a90b2e3948496849f0644049411581d202740468027022a06820dbc57f0b2616542cb8c21184a2f342dc8649036e1f4a10ec05703b5086e02b87b283fb00ec60c41d38d5e1aa47e341d189f613d42e341558436055478f81d082e71abc35486748247164c307824f08b5013635786a90aea08742f6403ba13e0a1401d8c0908ba2e441698173181a161478e81fd16da0894607861f0b4e1f643ee8f9b0eca01345f0812305be0b2c29a81d303fe09c411986bf095e2f2c02881e882472f841a583510d5242ac5f9405f80be12ba026c03b03fa2db41128c0f08ba2e44026909f0436048c85641fd807605cc606845d17220134604909f03fa2f842968c0f086e187c53d8c170c6e3f5a0fec0a902e600ec22e8b9105a60134132908b059641f20b9c03b213e1abc354856f02e6303c0fe85e488bb00ec84f86af0d52117460785750bca3f5c3188c1688bb042401d8c09213e0a1435786ad0d521aac0dc85c302e630342c285550c3e169c3ec845d112e29cc5358a710b9e10dc5168b6d0436190c2e890a71f9230542b18bca8ba313e468e445d807605cc6068585050a3024210845d0a6a15e42e88c150cca41b45e546659826303408481750d2a42022e8c03b02e630342aa8585050a302430f85a70fb2427c27d84f50d521aac2b18fd71796171e07d845a88bb05cc01d8c0d08ba421460a45639f363c6c1de81b721b21ddc33886730fa62a442e38a7e88bb00ec0b98c0d0aaa302435786ad037211742a8859d0b322f2c0038c1088bb05cc20e803b181a302430f85c3213e1ab444e88ad086e2db418186471b46190a0b9c03b213e0a1435786ad0d52) (q (ReplayFast.packedGroup 6 0xf142a6867b0cfa126c28c84b105c20f7c22d8d8d0f42095c03183a703be38ba161cc350b5212f429d83c50a9a1a1c3478ee51d0619847cb82c30a0a3c941728522844b0a8c4548469044a1bb41e18ea71d7a0fbc76d446988d2118c49642a383a20a8c22bc5490a760dec4cf8b2d0bd2123417c42a38a86152430783d30a2a22a422b86a9004a1534010837b165a37a40fa86710dea0e4c13c868305de0d6486682a28ce31c9433242e58f961f34786880f15ae0b944a5466f878e0f0c6674665835e20fa163c5430a7616b20e8c1d1058d18d64288467108d182e0d681af10d917de0d6882c8bbb06bc48345db90a211a442145c78786171c67483ef0ba30ff463a45c787863a440fe8eb48b731db443045a98a0213fc49842cf8caa3a3a0dbc3c50a3a06da139c4c9097e21d20e3c6e7196a194465785dd100a0dec0108b2d0132373c08482890fe2025c139837d07220c4c167848d050a16a446288dd124a23d4472836303de1a9c14b81c68b53074c199452d9e82267c29645a786f632bc2ed85dd1b9d167e1e283c30b1f031c227457b818e37aa2bcc51d0de9158e36e80d68aaf0dec330452d8bd232ba250c37b034911be19385f688bb022c21043e786c2318a1e9c6a91e550ede14d832707220c1a1a6c91b08ce2472122c2450cd50c0e7c1852283a70f0c0e942f5878a0f0c66b42e592661db446d42d98a9214ec7c7865885a70b4c49685cf11a10b4e2e485cb11950b1e14280ba84a3094416383ed080a0ffc75a4285850a0b4c12882c685a70a141ff840507da0fa42a1853b0b623ad2166c56120250b1e1e182c71d2a102c74842c787f20fcc74f4293840e3752142c3e90a8614ec14282930b623afa149c28507863a4c2008eb2850b0fa42a1853b0b620a12145c0e902050a161e182851d3a0fbc768428587ea0fac754425187d208fe2a18c768473146c27e41cd807a07320e8c53b0a860f0c0e8422b8a2a378a112c3e90437150c29d85aa83fb102477641d784fa09020e9c08b083d07462d6841c8383150c2a686d10cf506de300845882e71aac28b8f2a82cf00fc6f7415b80d6043a03dc05500f502be02c802f147102b62ad85a680f700bc0b3807a81330db465c403986ce172c28086b8801b003404580ba801b056c04580e901de00fc057800d015a061c0c881730132047c01c81699b0a03f60d38d0880730fbc01c8d6b1ae2122434a8d8880730ef40da8063034e334467a80391f0e03f47d2411f99fe069c6bb40ad823e0614056411f82d20652006c0af02b6022c077803f001a40740c282c7023e06dc2058e710d1e3b0a0dbcebf1ce61a44764411f87e60fd41f58ea91c9a34d474287ef00720e7c77486230ac2081c3d39012801b02bc0ad808b02ae03a4077803f023e06040c88173013202dc0af83bd07d606dc03181a7036a33dc66982b1007203f400641b78382358468a8d6d1ae60ac424487ef05b6408c6c9418181d2048a08fc0e907ea100408f8123091205ee67c81a71add047e0ad80e9023d05ce03581bb004e11f4844904d069a0d4c14f825f03c9047e20583f5023e06540ba8ec10d0e3b0a08fc19107ea047c6b481a719e5047e34a8d7f034e3412057c15b00d603a401f811f015e05ca08fc17b02b6022c01f8005023e40740c28169858e39e208fc08b02d201ac0dd803f023e15e424c819103020fbc73486951d45060673786951d7105ee04580e902f6001468481690302061c0d38d8483033a7c76883ed1d6905ee074817b02e505a60b480c9047d047e0ea81d7023e03020bdc03f01d201ac0ad80af8056040c700859b015e0bd468e417380fe134c3f6415b811602ec0c680e90302048e056812302b6102c0afcd7b034e340a0adcd79034e3402091c3f307ea0a2a056c0ad034e342468383f919fd02b66c28d7707f2360a01dc3eb212a3c2201bc5bb1ea61792015c03b005630a401b903f015a056c5fb82cd18621a4c344812282b71a4434c8123986616546154115980a1a64624404f8d2a300461d403b807600dc056834b06aa400201dc02b006e40fc05682cd007616747d68037207e00ec2cb804e807700ac01b903f00760a4c615403b807600ac01b8c33015a0b343438c30809f00ac615403b806e02b416681b7006e40fc2cc859500560a145f28c1918622f3c6158c2f0aae350a015c037015a08fc027834b06aa00ac01d84170912122c0b4908305b20644049809500ce032407a403b806e40fc0b9803a80f330e434c8bfc807700ec03c9031007630f403cc02b006e15ec27c8114807700ac01b857b09f200ec20b8079022b0edc0914079805600dc01d8419022a31043fb8be9082e30dc60e903f0af60f0c14286af0d5a2fec0ad846f17a500ee0158115006e40fc056823f009e0a141a8835502d2420c03c803b183e30745f18bf50bbe164c2ca8597184230941848bcd0c3a0b9457f403b89f613d40af81290075057e1a584f506aa13e416c848902be16542d984b30bbe08ac5fe86911871057e5fd8be9186e056c5e9859d0d22311a0add03502be311c2cc8c4280f300dc015857b009e13ec27a84f9076e0b7c24a819100773e54049402b822a00dc2bd807900560b7c0bd815b006e40fc2bf8285183e30745c987f70b26165c0168be3184200ec5e6415b82f600dc2bd802b05be02b41668079022a) (ReplayFast.packedGroup 6 0xa141cf8ad0854730fc602869118b50a2e2cc906d050b0fcc61a42518a6a19ea06ac285051631248288015186a1abc35682a317ba06ec4cb8bb70b3a15445be825118aa15cc2c0861901aa305a151c02b178a156c613800718aa1664836428b850a0a2c5ee8c05184e0a8c8548c5a85470d441aa86631f310a2e4cb863b04a10a1661a8285182e0fac6134285986a0a141458c3f07e6309a145c56d180a00ac5e2834b06a20d5424584891ec21f8c16a8d4117560c2c62d82e714890a1662483f5184d09fe20180ba84a3314461a802b178a0d5c27d834b08a22df4117843704162ad211fc6ab018e2c84214851d090e3d8a112c6a90d561bba061c0150172030a05fc015017e37fa10dc21713560c7c4d3421786420c8c52341738026404200ac775002a14ec2a68f030aae117200ac1731152182c55d8014811b0e4404641d5864e3b4a0e9c509195507461c982790b69071e6788e250476397a031c0c5044d005600a806283830c0c1bc4015848600520c7c6dd0b79023619381dc80c705cc04640218f4612fc10b401d81c2097200ac01d0cde05cc45485f7197a005200ec0bb002a008400e821b031e171a00ec285003a018c84e8b2480c7005403183c305163d8a0c7c173115232f42ed4021802a02ec2cf836d050a05cc4548063003a00840d081030bee039c0c7839304fe0eba012c36d0c7d00560b988a9004a00540e3823f0381071e234834c838305cc4548025002a3f441448496802b00942a1853b0b6200520a7cd4f191d005601285490a76007400a814f0bd2125c14480910b8e225a0a7c14f004a3b5475b83c31d420fbc44b414f8382009403185c3038e07440a7801d002a171c55d809283a31b9c32041c78382009400e801503a2094424b82890122171a0e0c025047d053e462891b0b9a2472012c53b002a074c01281d5000900962a4853b038e17a40128caf004a0f0c1128421038e074c031801500421b740a782a31d3e3b5c0e088d111b6232c2f984391172332408180e101a1070600a80210416081c66481c11c890a8e0a783c3044a10840e381d300c6005401082a305863924445820b0382332a161c2070c422342151c14f0c26071c45641c181de03420a7c3c30a9214ec0e385e903a63a842b382251daa018c76e8eb708420fa41618edf004a08941b783c3083a12340d040258786089420e84210a9214ec0e385e903a60fa417a8063004a00741e281d105463adc76e8ea11daa159c1618edf09be13447cb866b03821e2c0a780031f361eac6c342c38d2a1a1c73e8003075a05d47238d431c590a8e2a4853b0bd20b0a139c5cd1001089616381c78042071c1b68de8838f074c0b988a9038e018c1e284591d62141413982a283a7018c0818f43002a41942d5836d078a116428e8eb1078e05cc45485490a8614ec2a68457038e19ec2f681ad10ba18fc11281d30005115e59281731152115c0d685b910e2119c43f45b9831e3be22d5c015004203447a1449780c6152429d86450c861b9c2f643c78786107c031810320363d0a17ac0631fad094648d88c50b9e2482115c02b000a081c5f241df86ae077a0dbc3f5081e31ca0b9c22b00c7018c0db88a9101206dc454817305ea245c24b8f2b00560d5c1a583c700c617c412886370c6208a432c88c3120e2b5c2d4cf390ed9094617a81b71152125c7958f890786305c6138c3507d6094217ac1ab05ea06dc45481730be2221c56b881f101e20b41e382f50486167c430876d10e1125e0db851511510f1e0db88a91f12018c1e3837b0dca25740d043c785ea244c0d5888285eb06dc48688a884a3136c48141d3913a22c42e7888a836f17c417a81b70b56074c128850907860f1c423883f09fe0e0c36581b1104a20b43bf8523097a0a14667884284a32aec2fb81d384a2074c305425185ea16e42d481d30b5606dc28480630be2009400e83c3078e0a2456b88250efe148c12884bd04e63f8420e814d0c66125a2dcc1d300c6071c30541d385ea074c78285a883a716ac0db85090be22b5c412877f0a46094425e81d284a3148c12880ba8b57177423180bb0b5606dc03185f115ae06b440f880f0b72137c0e945b98c16071c12185b91105177617a85dd035a2aec4384273897a074c13945ab85ea3f441e183c7199e17da2c7c48d05a906de03181b7116911be1b4846e892f0e447aa445d87860f1c092849685a731f41698c8887c7156401e873c87a73f0c1e542f5878a0f0c22680630bbe170c17a81b70b3e216442983d3103e203c28086b906ca0d9c45f8f1f0bed0f4e2f88ad6874f0d9c172cfb315ad0b6636e8f5085a70fbc64b42c39dc60746169894511ae1734498406383a2018a151c88b113a13a44584255891a2cb20e8c6ab2079018e03181d104aa167c15184dd11510a8e55d866484ab0f141e1858f05b20f4c28a808d8bee22a2031c5430a92183c0e8801d002a0f141e182a300c6145422d80e104aa0b0c270808d08410b0e05d88510a9214ec2f2884707c611942d28ed484ab14ec2a184db0b55089647b86690cda24f20efc02b0451018e16382251152150c2a4860f00c618d40ef825504af0e4c13e8f5484ab22a41e180bb08ba182a0efc2a30dd9018e11282a3115215242a1860f046607442f886ed1d7a3b6c2c280631dce0b0c12a8d9d1c5d018e75e82330a86))) (q (q (ReplayFast.packedGroup 6 0x44047800d177a31046cb8c1e801b023c006804b0056081c3118bbb176a016409e408f80562d1c1038b58802308ac616400d805600340888bbc801b081c1028b74800f00ac1ab834b044e1fbc0ef400381aa00ac0038bbb185630342b3800303fe00345ab8403015e3072006c35704ca0d2c015822703fe2eec2b3803d020e2f4c0e48741183a0fac68f400381aa001c6068c2b0006099403d834b0d521aac05d840307fe2d5c61b8191001a00dc7fa801101d2068a01bc631159100361ab8351201e097c6878631011e0622003c00304ca01ec0158007000a30242b38037185e41240064037981200ac00286af0d521aac31881b116a6102401b81ff0bd62b247968431046630c43cb878b1e3636ac0ec4037881218c40158005007a1abc35486ab1b3e1ea42188741006e179478d82330ae236ac61881d98d0e0a120d8c1890d5e1aa4047853d103617940ff84312092367a0c4c02b06ae13ec1a586a9089e3532047d097211a005401f835509f203a404e8221011d001e03d80d500063694003400d831216da003c62500562ecc2ad8007040a2db40068bcb03622d3c207802f009906c65e5802b1766156c1a5803f209226845c1806701d2023c0c581a0801b00540158bb3000e08145b680b7169e00fc035800d20c102de20780ba800f00ac5d98625000e2d3c207802f0f521d143a487650e62407c13b807d036211ca003c35704ca0d2c01581d9044e2ecc2ad8625016e30440838bcb000e301a083c015007e0d5427c81bb02b601ac830810d020e030205bc01506ae09941a5802b044e00fc27c8631051609642cd848302b601ac83080b720990a2e27a86a90d5600dc7ff80c900ce3fb212ccbcb00562ecc2ad8233180e412481641d9a09228b2001c0d500063034824802b1766303c103835704ca0d2c1148a2c800713ec22680d50056000c0ec857d04b20a2c15180052092072a151c01505161884132802b0d5e1ab42198401163e072c48c8643178215442cc868717850a2e015835704ca0d2c1148bbb1856081c2198ab507d6307212cc01509f61134015835704ca0d2c11486af0d5a15fc2a88259177630ac1038433118d09660dd858720922f3c219891883b3035400184fb089a00ac1ab8265069608a412c81d90b06161c824828508662ad41038bc321462eb2142cc3321462f3a12cc65100560d5c132834b0452035418986ab177630ac10384330c462ad45618ac507fe190c35185f10ff609167868ad683b341240ec4223807e024a0ecc6210abe00ac0e5800508660f4a006c00d0125072e310855f007a081c2784003805630b45de8c410c4a159c20081cb0b06161c00190a317a9072e7bf818999c21f6a088c20916c9035603d81890b6501ee0888c2700f60a1406a8c49184e044412c856d09ea1aac27c87e318b609145d584bb09462a1203dc11101aa3124613807b09ea13e40e585951cb6076417f82230969072e0888c2709ea13e40e584b309760964122cf6116c20fdc61a41cb984e035462481110396316c122828b187e0d441aa866914ae0c442cb822384460962145cbab18b60d441aa828b17ba0c441748a56848b044406a8c49184e01ec10f8bdd0cd243643a78f65048a0a161428c3e848b0444613824504b3305c1f58c34848b00ac1228bc483970354624849b03b2072c62d42458912122c62c85651741076635686ab0b2a19ea0e5c0d51892309c088849d187e30d47eb83eb0b26088c60b41118d56044424d81cb17ba41ec8348a748397005406a8c49039631542c981110936309c0158bc50d5e1ab4355889514ea15442a9856d182e33843a790d905c219cc3428c5a839717c47eb41119fae005453680d51892309c03d802b178a1abc35684f509f2164c44a85510aa615b460b8ce10f321ddc5ee821f214612ea06ac0d5184e04441fa8c348223072c5b0807b0222428c5ee802b178a156c613906d0b3231546a187cf17e204dc5c341cb984e05f61fe80ba8223316c05d8c270b420fbc0888c16822b0fd405d41118912426206acc3f0176102c61a407b80f6301406a8e5b18b61a2c3488c5905ce30fa06acc0500561ab41a586a90d560d5462481150d2a414461f8c590cfa14d4161407b984e00540be81bb0d5e1ab403d8c490b2e04442a8407b82fa30140158bc501aa2d8401786ad09ea0d44355835509f20ff42ad81d917560c2c03d87131eca1f5c15181ca83b305f4182905082fb0b84602802b178a03545b0802f06a21aac1aa8bdd06120c1c61390d90e9e1d547b2901f0ea205f462c8c3f054612c40e5905d0ab63122088cc0500562f1406a834b06aa15ac2b68fc518b223fc1598a4881ab30141ab835106aa03545f881d900ce01ac0348b8704b22f745d58307046a04420ecc1d9048a0b1c27c82e705ea435416542f58d5a0d44355835506120c1c2ca906685cf00ac356834b0d520d5417342c7848a0764015834b0d5a1aa41aa82c705cf163c58242c79cb6316c602868b18b1091660281d905460912161c58f1ff50a8e0158bc505660ac462c848d1741091662481d9184e00ac5e2855b0546122460b803d07de0912151cc49180a1a5462c41d983b22f7461f8c2701760a2e00a81bb0d5e1ab41fc83ed1892305c2cb856d0aa1076660280d517e230fc0ec834b06a20ec41ab8c2705460a2c62a825b046e) (ReplayFast.packedGroup 6 0x55200fc00d072a22cc0e5800d072220e42a7800d072a0e442a2867d0a22072c0ec83930036007c07386a706fa0e740dd8835106219a418b82971ed6207c3b88ccd0d9a0bb417585f10272162c0e341d9801a0e4c44641cb801a0e4c44681cb0d4e00341c8837d03b6077c59381d883bf2c9c47741db83b623a40d68abb10c5076e006839106fa224435382971ed622220ecc8d31f5223f20e5c00d0722207c0e588e106f23334474880911d9072e006839106fa152c29e81cb03b223f45498ca3197a17a20ecc81f0df9072e55d8771103e072c7b6837910ed072e47c81ad10cd05560f78388801b05543ba853d0a9e1aa4330888906960ed435581cb0dda184400686a90311003600183e90d52152c0dd81b917822f645f78205040e2de46268f8d001a10c42258c451826161c1f141cb82aa000c27a85ee8393205440c875d0e1e3cfc19f83a083631aa41bd8f328313223c32a88ae83030dfc6e9415b872205561b68f32827b180c36c4137933625ec4be85c912fd049e28c8ffe8223099c7d1410f8c1a1112014c02907a1041e28b86e3072a0f42076c51707a200a41e740e58caa0c7c70e40d59c02402204ec3f508d63edc2574015813a011c00a40338cbe3c4470940298b323d242dd8028802b005401940c1802a3eea059c0150c0d02c600a865c815f00542fd40ad802a0392055c0151c2d026e00a8dcc81230054093408f802a174a03dc015067501e600a8f5a80bf0054060404d802a07da01ac0150cad00a600a83b8804f00542a84009802a009a003c28104b9000e03d8003000e002401480bb06aa0d2c7d585a1006a12241a886ab00be0ebc7b08fe7060e0134601405f86aa3eac2d08035091201141a8901d060e300c35486ab0cfe01347f386ed0512134c04a404d8daa19fa014c0bb0052000c0038009009a168401a804500d60d441aa809300d6061c008404d9f56001a014c007009a3eac014804d000e000c015807b00124154308834b06a20ebc7f38a5d09ba26b41918bb117ea08645a6404d80f6000c00480070176168401a804500d600a41a58351075e3f9c26e8092805309241238ff480230ea418581e48013002400380030d5a13d435584f90fae413a004c007002202440048007000600ac00886ab0d5201ec1a5835106aa413c831804d0052414a027cf391b91013624782d51ff100a6308802b00521a645aa8be717722f442ad802f009a30a2014d04f00562fe45d88bdf169a2f245f9855b043a161c02b864f039608cc5ff8d5900f1002600380030056004403d802900be184431e863700f215540278bf917622d345e48bf717fe300400480570dae1f242478b810fb62dac5f98f471eca03ac02380aa809f01e427d804f0d32123c6148c0b089a026a02fc07b0d521aac37684f50a4d00a6001802b01d900262c380ad0fb23e6c2ad800900be3082008c0b100f6004431e8003000e02ec8178029091e02ba014c04509f600a422880ef0d820252008c003000e02ec008902906a20d2c1d780b3011e315c1cf869917cd023e015835506960b541a886a909f2294c523830901aa023a059c34b00560d5400182d506a20ebc00381070166291a083c31918ad00461a8834b075e0d54183810718ae00441718ba708162e92083c4f514a606bc2938a5881db0d2c1aa82d5149202ce076808e8163001c001802b06961aa41aa84f9016202cc81482d501aa413a076c6ad0d5203b206acff9092502ce05986af0d5203545fc8bd1174e41ac3a78f471eca3e1c5cb848f181600f46d081ff1e5a30e47c58c2881ab0d5401586ad06961aa434c80d505aa03b67fb8efa81ab123c38f8bf2816700ac5d88699177102c60019063000d02be0278c56800f0354003408f8056023c5d88bc1056a2e22047cb9d05660ae45c7400d8ad2003202ec5971c45003631c85e6800f000c0068007181a023c05d400780562fec1a5835500ba0c94003405d80562eec15982b1188a123c5cc400797d200ac5dd80071456081c102805c801b02bc00680ba815f13d405d808f181a011427d845b01da383a047c3c9006901765b987ef1881002611d805d03b5000e05d807b01aa000c047800917d202c4057800c816330ac8478c368013000c06a807b001202c45f2840b17cd02c61d681548013023c0048fab015f13ec27a813708bd023e04783ad0c6e0892048d079081e1044614408f801202ea01ad049183500367d5909a80132fa45f283f517c5000e06a807b0d5e1ab427a83510d5213e41328003000e0034022808f0ae61fbc70385e70862184431880bb001201ac0ad80930322149c24a86611e6a3f9a004c091005613ec27a84f9015e00240028bbb07ea4092004c035040a02cc5e98237060209c400480b10ec502ce102803504a61d1439080b2815f310c61783f5184102465b98b7107ea2dba047c0bb001a13ec27a8f9501aa000c006804509f60434087809301220644014818108a100a627c904280232f3c2058bd0801b0994001800701aa01ec015800d0022023c0028e0317762ef45a38bb500b21e4c014813c811f023c7d58a2c811f30ac6208b57183a15841fb80ae8023099400386af0d5215cc2f386311fad0036132800700561abc354800d0ae61fbc2f386110c6200440028b47176a2d942fe8bbe802308145b98b4504322dba006c2650056)) (q (ReplayFast.packedGroup 6 0x33c4078abd12090b9e01181b90562245428b813283730ac4173905715761dd480186e90dc606e44a48885124623cc26083210b4a1954287824d0f761a8a173c2b10daa057449d42b18daa228482b80bb071e0ac216ec3210d3d0b564108dc885a3140c0d842c7898202ea161c6a707820ef41df850d0cce1f1215ccabb10dd0a2e1dd83bf0a0610ec3b641b98dd61b8c4a341b187820ef41454023921a0afc01181ab110a0e0c36a82b110e5008e01181b9036214ac49741b18372008c16181b900460b44464877511ce19541b082b9058e172c0d842d18372008c1218844858f06e4011826d108a090c46442c38e5e24aa15cc1b900460c8c18f886f1e3e239a0dcc98103720ae47c441b99f1206e4191831f0eea137443242b989ba14ac16342b38db617620dcc3610702033c15f82b30b4a145c15c865505861a8433181b90f0a1c34165826d0b9618a42f886d9068a3d040d0812d106d0b2e3ba88bc83730e0406781b9035622f478f885e8587033c15988070e1e36bc0dc8e05116d0ae61b085a507760ef435187fd1006201c40787570e1e3e84209862307410ace39785170a4e137415c42b189820ac2011cf8900460acc26e81ab1109008e39784dd00460ae60d5887c8567133c25e84dd03560aca011c02303563e2425e84dd099e0ace159887285471bbc801402380460a8c15c82c3058f06ac44042c3857e0ae401182a30b4a0e0478f88f1063e3d7446a85cd04da06e46fb862c857314ac15c85cd05850ae601183bb058e1fcc39f82b8858f0afc571826d0587215c12188d8857f415c05d42b99eee10fa151c3bb077e0a8a011d05700450a8e1b0850305450ace1c182b187820ef43338b7f0a1a14c2151c5c908762af2145c1c90f6e129a138cf0510d5097e00f8dc884a7022c0c941bf837e3d144108f36849b0f041de8135094d092628e8e18847b384c32f82dc8397072c75783f11d95072e20483fd1d3507261df83c10e0106fe27384e50cce12920dec31906360c5c4f141bb9b5237420dcc35f2015063e28087c106f1003e007810c805303a4770400d801a00a20c4c00d031d0056006801481db003407640bf801a02fa061c00d0185030600680c08167003405940af801a02ba056c00d0159026e006809a81230034048408f801a023a03dc00d00f501e6006807880bf003402f415b801a1ec201ac00d0069009e0068026801300340044139871a3c6200dc0c701f1003609c85450a7a06f42a781b902b6003444981ab0702216c4178f1f00c6223c00d8889063e3c1445786610312077c455872f09ae22cc44f867b1e6e1e1c333881f1c42203c1038f92801b20bc09c800d037a06e4031415b8272056c00681bb018a20ba0ddc139037a06e438c800c836307941248b23039105560f7823c8273055409c828a82b7224c0d788a482ab072c417827d0506056c4558889115e22341b38cbd11362af44068f0d15b2094c4594139839605540ad81bb105e031c2a2854b036209340aa81bb0f1a1aa421481cb027215e422c41b1836205560e5882f037e097c0aa82710ddd097e0dd81cb105e152c29e85e704ab031c3c641bf837632f441741bb839620bc0dd827d05060eac0ad88ab11362224457888d06ce2af440681bf1e1a2b6445941bb839620bc12a86ef0d56097c41781cb04aa1bbc0dd81cb0519095612a882f03960ac414681bb81c206ea12ac1cb0546054c37a82551f110ac6354825f105d0a8e417854b0a7a17942f486a904bf055412f41cb83961cd4417828905170a8c44941cb8516072c151c1af200622920e5c28b105e03ac14482870502099431e888903963cf4457878d0356226c42d85cf1e3e374c447428b905e0a24449428586ce1db42e787ea837706ec0de839b1de909de32a8e8684e31aac12fc3771e6509763008e1484b31ccc79b425386da06fa124c31f06c2374c7c9833d0fc1091e18f83e68477199c5bf84c50e5508de28a8460846b11ec23042338b9e14ba117c51b08f21124685422b8a0219543ff87a2844b0c8432a82d103c9054e1bd82f8801f004c00781528443143425540b1872e02c210ecdb9165107f620081fc84330ffc2ae413d873604f20eac39103a906a628881a8805700ac5d7420586c63772101c20b04050806352820083ff0e5c17740b19e4e02c20fbc39b1be907961b18e1e83bf09b47b740ab8a8a02aa0e7c569039d076e01582be83b30e1c18a418f8a3600a61b783950dba00a40c741cb870228ea076c6db01d906fe0de81bf0d560e541ac406386ee018a0adc1cb02b606c41d2899f0019072e1b7815b0a9614f4296415b909e1aa42a585450a9e06c40e5815b072a0e4c41c88551066183c2f981d910961ba433e876a83b33c140d68828839720ec1bd81ab1e0620a20e3c4d51f1105560aa854b0a8a09340814155868a03ac0de81b9045e152c29e899f019e17920a6cacf15ad04e67b185151f121204223413389ba149a011c4650175007e331900880370d741af88ba801b00341ca88b30a9e00341ca83910a8a19f409c801f07260df40dd801b00460554196814d038e1444446885b0cd204cc6ae8235046e26520e3c85b0cd204cc6b24155837200341a2801f037e04b416a4139801a0e4444840e78c5e370200fc00d0722224400683951166007c0068393111a2224447851106ce) (ReplayFast.packedGroup 6 0x188c184415584d205521dcc39d043508d635682348053019c01441db8d0607d41c9827906d6076a101c6a50405080618f820085eb0fdc39140d582060bd42cc80d481830dec18d80c101370dec677809b02050ed64ff846714090ec62e48e88875b3cf46f4833b81420cea060c5ff018200d431881528753099c4e443558dea32bc65a857106a90d462e68350869b06bc1a6411186be04421d2c9cd137e063c4de424d86c209321cfc70f1b5d0e6e07a80f901be024a1c4c36704d21f421abc6cb0be20b521aac31b0bd10d46134862a869b06b44d541c18a1207021a5cacb0b922b3219fc31913a10cf64b08963129e1d844ad431b8d5e10b217ac5190206380417a42eb82820baa114c39104e1089e1b5831b0451076e0ed822686771aa40b5432d8cf2075211cc6ab04710c9628d8e1a86370d3c1da42c38586377a18ac5350bf10c2e7f283091daa186c76e43098c2e188476b43018a0213fc50842f58b7e183a116c22d0aea089a177c4fb1d610bae26c8fe085d310442028c7485b3165421142d386ee06820dec2d3037a0b620a4c14b0292002216cc323063e2782169c1bd13e60c8457242d19a161fd470542cb85360c42161c5e30bae009a0e5cce903fa1744748414583960b4a0a0c1450282002215ec1ad12bd097e0d6895a838b3efc55d83771e063bfa0e1c1c3038a097a15dc5e10baa009a15cc5390dfd0a867fe87c284bf097c00f428b8b92172c55f42718d5a0a8200fc01f0a65097e00f8702848f2c9482b80030a2a10a40058f8882cf059c0688fe91f5d08be15e81091649072632a8246809f013c3b641bf872a0b6209ec6e31ead0266375809880470e6433c812e803f007c011412f8a3a0b42046c479097a097a00fc2cb011a007c264888115760aea00fcf05011a0b2c09e812f011a132423c85090d4e12f41c78f0b10de13fc0e4881f003d04f60df84c9097e3c14439412f825e04f478281bf897e24e209ec12f097a08bc68583d9027a05140a08009037e11e4355851b09fa0284671422f825e131c6858e0b0aee049448f8923094208bc7ee413d827a06fe7828948827b146c420412f8992220444284bf10e60624097401f803e1b22046c08d027a008c138828b035a0ae40df882a85730ae416182e910be0ddc4c842e985722c84161886f0a02142435383c1077e32643b642c39642140428486a707820efc0d784ef101a3c0c1ad837706da1ae446085cf12090ae615c8125025d0ae628085090d4e0f041df8cbd09de203415c876d05d2342c16142e9891e382c161c24310bd0a2e0d781ad12122aec439427184e204f4011828b05d2142435383bb07820efc79e80a9035a20ac65e886f09fe0b0c27786e70f4a21f4233843c85873cf405483bb07820efc65785c305850ba61388023035a2202145c023035e0a2a16ac16b19de10bc03c428b84e2008c0d6886a84e309c40928b2d164a2442138c1af004508560548f428047008c45341d983b21dcc16a408f9b5210a435680031bbe023c26883d5042904f60468023027a09c44a089351286008c0c4890b03563c1443c4033825a00cc250422f8d5208bc09284a084e3023409e8271057606b455d888084e30a2c1388189157606b44424271835e06b4138428b811a04f449d8939036206bc484413d827a24ec17489091092008c49a82dd197a24dc49385c908ce0a2c12188cc85d3008c0d78934827b04f4165c5010d4a0f041df850b035e1c2440b82e9035a1e8c165877511c50b2e65e82b90eda090c16542e9835e20f41b681ad1e0620aa16ec3950dc206e2168c3d10db2180437b413d8046250c35582d10046213401182dd12160e0428d80230eea090c47588cf0caa039418f81df07ce198c49f8267027a237a16ec6ab05ba0b466d482d085bb008c28d836d0d5611e43ba8f03164a3d0c27e88eb10f204240508655064201e44c4829711f619e40a5904a849b1db41338f2083631474006408d836202340118abb1e0a3d74671824d05a224bc27f894085a3008c280850312510936054802307760f041df824d128224a446786a50a1e173c161c4ef0f4a110a126c0a907820efc28382bb0d4a06bc27787a504990aee0d78910828704fc0a180be849b0eec1df88c1057624120d8c08d04c202340d881bf957606bc41e41b180462132046c24d004621e40468501110206c41de81bf05a222120d8c02310f20234280888107760ef465a8ec509123a6a046c02310f2141c1e083bd011a198c70882c311020efc1e081b10f6d0b0e1618885004621e428e800d025d06c63528700811b008c43c808d11020b0c44281b105a31b7409741b1804621e46738395025f06bc435408d811a21a4352802310f2141c1e083bd05a204ec253408d8d4a008c43c850707820efc0d8812f035e1c244358817011a1e8c43242d187820efc3dc41b1804621e428381b0849b06b412642bb8b9e110a158c66705b9093601182b1128606ac2878135049a242c3db884d164a04247a180a906da0e54011877511d6090c7a088cf12520b444a086dd156e32d47a483b5062619442e1826505750b4635282d085cf01e40cf42b18a1a1a9c1de8135037e06c20dcc2891ea9008e01190570372240436a890905ce21ac26182b1122a1dd429588e312220ba4397890e85d30c8432a83650b4a089435188c10ffa)))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c50289ed0f060c7c08841d38b9a28144f68a1706be40120e3c70d038e074a0dec38d0d4e07bc0f5835f06c6278a076c2bf01da06f42958a23140e17ac4e589fb065a09ac1bf835f063238e41d08351066106f613280ed037a0acc5118a07139627ec196837f06be0c641d083518f060dcc3ad8cbb034506f607681bd066214ac51185eb06a20cb474542bf944a28244e68a2704d617341af8f3d015232dc3ad87f315c60afa076c0ed0a56288c50385eb065a09ac72e877506a3281c511826b06a227ba076c77507320d544f7837b01d90d56132900306a3145c36d8a23140e0cb4551831f1f461e1419fc70d15c60cf62f780ba86770e7c41343258cce271218dc4cf12d90b761b987f9023602fc0d142c38daa286214ac0dd04eb1834081427184da253a11ec3b9063208f212fc39704e108f612f89a884733a7c7688407191908be232895883c307844e9422b867e274a109c95104d6255a0ffc7751379078e3ba895283c30c7c4e741a58eea07944f341898cda08aa096c6e7077903ce3ae8212811b0a6c096823d1bd501360628377050e372c0d2811d011a01e40268c9e811b037c04180f2806b037c14a400d835a00344d740338b9a2c62006c1af035a00cc0068189135500360068033045e147c6d88033006a07141b684791e8637a40508238806b00340f08033845e02340198eff133e147c1aa4033811a0dbc01981c5075900ce04681ad1372003413e822f035a0384019846308ce03dc505808303b900ce117800d0066003413e899f01c23cf40548d0d06de25e435481ff03c607ec01a81530b8617a413a84bd08f2344a13ac273104a2b5c2f880b19fc602c2046c22f035a147c0468eff0de606bc5038a050b920ed412185eb1dc5023611781ad04ea07144a782c312be3f044b0833d00722034786808c84eb00341c9822f0a3e09f413a422f845e3efa14ac08301ed01ee03d8df884eb1bb47aa425f872e3f2a116c37703ea0314116406383ea018a095c12b023a036406e800883c318340f0403384fa0e4c82f8033066508be04f800c83b709f40fa81db07810786070810283bb0db47a18fe3017d076e06281da82d71dd4199400786da3d0c7f180bf03c203743028006815f17c400e409f81c2376a01bc46709d10036006825f069a00dc0c482dd001a06b44eb8a0f1422090c0a589c2801b0d3401b800d0312071404f81ad129e25840f783670b9e383415e82690072026e40a875d042a0842006c037069a00340d6809b0312277204dc2dd13b6119c23c877504863d0c11c89cf137602a4213809a801b00dc28d834d001a1dd41a68037035a02bc1c582dd072a05ac4db41d395c602ea0b5c4ff02d6172412185eb03a626f47a18367007202a465f41d38486172423384ff06ca1e8c32a8813102a1d343ae81d304ca1f44359833313520c5c7f941d3a0be0c4c06a89bf052e08ba0b5c6a513f227b41b28297062e1e8c32a8989101a04243bc90b703de03144e440af85ba0e543558679064a07742f880af144627bc2338243139617341a883630fe61d6c06ac215196d02be2f884ff015e119c1c480c18486268a057c6a507160db44f683650f46203412189c903de1de414a83590b823d0a04dc65504e900de0d689af015e00dc0d689de806f02bc04f8037015e035423381ad02d61aa45968f3d133e26ec2e681d306ea030404d41d381520e3c2848273104a0d5a0b5c0af035a00dc06a846713ba172412185eb06f103560d689da815f00dc0d680af144a119c7e084ff01aa1aa479e899f015227342e6833b0fe61cfc220842702d5035601b81ad015e28941a68a2701aa27340a5c1ef04d2052c01c40d5815e090c7e040af8a1206b401b80d5038a253c05782bc81ab142401b84ff06362cb479e80b506fa119c0e988250efe0354291437d835a00dc4da40d5897a01e406f80d4863714240d684ff0636119c0e985f3103e208c412880f0e1a1dfc1a885230486272c2e48f9f0d26189a18dc38d0a1206b401b824307760c6c40643798a3e1bb4771433b86a217c404d427389fe1dfc3bd84ea829720543ae82150f850306268816b08aa0352057c46704e5027e0d68950806f00dc0d689a4806f0d3401b86e7013e169c19d8f3c813f030401bc3c7035a027c0d680af006e0f1c1a681b906fa052c4e68a2713fa07bc1b386a5077e1db20a5c34d006e0f1c05781ad03720df41e2880d06f21db40a543c58a120c6e39c8f0d05df2b5c6e485f10cc60c6a057c037078e0d341c881ad0372027a01bc1ad078e0d34057803705de273451389fd03de1db41b386a507160efe40c877d052e1dd44f842ef85de0de64e589fb06f2207c1df83a58eea27ba177c14b0eda203478682ef15ad0c6e28c8eb1078a040a0a5c775074902be0d683c7013f25847e0834d06da253c3b6880d1e1a2b5c2f88de71b4e37a201bc28904820db47c884791e863f8c592831b013e02fc114814b19de3f8401b8633015e1234245857c85df17c416ac2ef05aa2c921e3c24303890f1627b80d31ef212ea1e1c5cf16850f061b680c500c62ba485b43bf871a1a9c7d443bd83720a241c88fbc803f1dbc00f41dd872a07721ddc9c90eda288a196c5c90b9a272a0eec32d064e0774304807086eb132426389d48587119c4af418588520b0a007c185001d08f61ba823c8613) (ReplayFast.packedGroup 6 0x102c2068c7881c70604071815703f602340cc86f7066e3a2c10981ff0b9206ac585421383562c4a108cc8d1ef60fe463f4117822e322a0ccc19914c507fe0d58b1483030a041438265011a28c453c8a890b9e06020fdc265011a07ec13d85c3030107ee04685eb0502170c13281819512298c5268181147d0046008830681cb298c0728a86811b267c3ba808c82330a04302801c811b3c1404640ad853e046425c408d811a04b405641d58356298a056ca6306f63d040d580ac837f099c51f4199863a2932046c08d150d05562ca8d568273022c0aa408d9e0a1dd404640b1864e0a6c7e285ad1a9616540ea408d833232f4518819902720dbc4bc8333027202342f8819906de09f468680b0811b066413e81bf151629e42e68ad710461c3404680bb03c300d40ee4139946204e40f08a8b0be628fa0f0cf3d01522a2c56b881f147e29343ad8363196e173453c41d381be077209cc5630331034e0f782690272034c66d83b2839309a44cc41998332298a076c4c501d9071e26f8676837b036c06f800901860f6c22741218a3a0384090407787d201da0d2c31f149906660d5837b073a3d0407141218c1a432208dd07f062104460458e0881db199c396837081c701ec07180ed1eba2c2c1c08ac116162ccc59a81df1e3e2bc2071ca63022203b403d811b150e038c0fa827b0439038e36286f30bd61a040cc838315120d8428183b1153a20347868dc90cc63c7c1898efd061a038468881a71b32050c09f80e3001204840cf411b822203b403d81a515c2090c5a0868102362b1a0d2c51115120d847dc8a3e833309b451841118222298a0aac4df033104461218a8b01da36c40888ac715c203b45a0868100f6046e0f7826706fe140c352835f049a3a24142880d102a1de43ae82a719ba046c57b411181da36c4088415381020022088c0ed0d0217ac088411b81521e42088c6f7051a039472e40ed9e0a01ea072c26b147d01ee03d894c815719541b2825880f701ec0558809136502ae05586d5136502ae12180ab00f626cc59380e5141e28344e18a111e6e207c40781a481cb26cc03d80ab164e14547a18b251f1202a44db90570176000c3ba848509fa109c0728a1701da2722072c503065a11942208767102a0392055c9b300f605744dc407b936601ec05580ad0daa27fc3978a09022225b41608a070a060e3c5bf881f101e1e8c3ba89e2822325b43978a0913fe27046518a0701db0e3c06540ad815626cc056807a819716a45bf40ad8daa1cbc504838f13fe328c5038a01048627041b38b7f103e203c05640ab80f626cc05580cb12b50396281876d0f4626f2065cca31f121cbc4b084bd0a06258c36a877512da199c0728952815701ec4d980ab07021cbc5098ca30eea1b5450889e7141a2dfc32a831f0cce208438589848157090c055405f80be0a3c07c40ab80f602ac4d940ad8a061db435b865503fd02ae39780ab015a027c4dd89df0eda20347868f370daa2762056cca3013e2772055c0ab1f1212f43ba85030e5e26e405689bd01ca1b5419240ad87720932055c72f1372328c4e583a504ce0d7c18f8787058501ee4d9807b1356090c4ad8243070202ac4af896106c22af428a880d1e1a02b44b186ef16fe0c6c29440ad92be17247838361157a205438683770196415c05d808d15c617c413282131fc602b46f240ab86ee02ac2e182f906ee33ac0d040ab848614544af852b12c61444354837703423c1c06580a91f1212f42f7822f0f3e25440fa86d512da03b47f1848d0e0e02ac0a9895504be0aea076c96d1e6e002c40f842710f5023623285a50c4d01ee03d808d12be256c4ab82710d620cb41c08dd303c5023603d808d141e27fc4e185cb04da0e046e9877513cd02364da89b300f603b404689d30d62038480182750ddd023603d86b11366023436282a2811b140c358832d01da02344e689bb1f1209bc25e866301ca07fa046c5150a060ec4136808c81db1ac4352815501da0e340888a0513920eec1b085cf03de0a14126880d102a1de4153875d13da33b466e41118a061ac419685f302220e9c4e041118be61ac4196850306c20b92076c1550a0603b450289c90702173c0e48e8913da20541b9875d1bf6068a076c6b1065a03b44e08a090a2e02343b640ed8d620cb428a85030762023619f881480f726bc4d981110d8a0a8c4da89b31356268c08880ed011a3e245968d0d06f61aa40de83130772046c055823d06a607ec03d41bd8b9a09b41af838307421e143868ae309b602ea046c1bd045602340f041bd8b9a09b41af83830f0e0e844ec81c70f0904464db852b137103b60768a0f13fe270c508835f1e7a2cb4054852b142614441d985c319d6054a076c0ed12c23cf408880a912ae14444af894f0b9a0d7c1d941118a56258a076c0ed0222288c50389cb065a0d7c28882f3076633b44f7415582aa0ea4502415584d609a44e04111822226d42e68775037904460e98155140a272413382110221055656c881f10461d6c3af870d02aa270413581bd15c602ec01a82dc82ab055406980f5015233744d541d38eea074a108c1eb140a3cf416e80a919ba1d647868ad70be233ba0f5c5150a222004232833c83a70994088cf890a223cf405481bd0222133c0e941bd939227044de8ad906ba0c7c19d411183de06f419c82110766)) (q (ReplayFast.packedGroup 6 0x6060068a8682cf00342354143801a2b4a0a0c00d166504ee0068b168197032c09d89ec8197003457b9003001a2bdc0d58aed02ba2bec1c78987197a2bcc0a08aa10dd22be406586d515e905061218986827700344868af6825b2c94377412383ea3d9c79840d7801a2c5409d80d7099e2c4206bc1410936003409d8b150a4a04b406b8122828300348018b14827700347c48b1481af003458a877502661cbc5848243047e281c577832116322c3c06b85eb08ca0cdc73e412396122c44260824315622c6c37786a7071e3cdc40f88210e6e3d14385813b0246027c5038ad5026a1dd4577832105623dac11d82af0df104ee0068b15044204d426e8a06825b003482b8b14824700344868b14822f15bc2d640c9819203e2045c08b0b65033608b80ba817b04947058ce309a6342c0fc80cd0326067c05e8140822f045c0c081230472100c7544123881e3f4a087c00d034a298a078c00d0391035e58c8ab10b9a2c3a05ac00d12dd02ae0068a62811f003452c4039801a2c0a01bc5cb0b922aa2010c0d7001b06bc116800d02463efa006c1ad045a3bfc0108f4106920d140068cdf045a3bfc01080cf006e3d041a4835b068a031c01c800d016a140450285cb05ca17c407084291ec603c4131865b07b62042006c197016a08b40d68123021e00340f1812d0156023a006c12303c6043c006896d01571404055412d835a048c3588951038a04b201cc039035a282205cc0e1028502d605c80b502462aec0d68960816b02e411680b4817304ec05c8abb1f7d04ee05c8f22811f023c4b6410f835a00e44b140b5835a281a006c00d038a02d201cc10f069a3d7401c80b51dfe043e09d810f02420082087c1ad0276043c05a894c821f07d413c836b0d56043c137860d03a20f740fb413b836204ea0a5c429046a401c0c2413b835a04ec09181c4827702d4706812312a204b605a812312c2253c0a582bc824732f401040d9828211fc00440b9965e008201cc1ad0071013606381fb00ce03e201cc021197a08b40d789aa806f06bc4e04021825a08b400681ad0172286410e804d142e065c010850b03ba090c7a189c5015200dc01c8295040502e6096850b045a06b43ba804d0172279c4f789ed097e00dc10640b9817208b40d689ae8173013411681ad025a07fc28580b9033608ca05cc22d035a04b44db404d804238340cb4021825a065c285822d001a06b428f804d0dda008410e8a1b1432285c12b85c908ce2764400824313890086096804d045a06b40ff877504e600844f8816713d9008611681ad025a1dd413981ad03fe142c4db80ab01b20082026c22d035a00340268a1b01721dd44f440b9832e08b400681ad025a28640c7812313e901361168197009a1dd41b6897903720cca026c12d035a08b43ba8273037202e409d89f113de278406581c1137a013405d413b845a06b409681ff048608f409d8189015627f209dc9fb0276272a139c1ff13ce284c0558a108373065c116800d0247147c1c881b90512077459280df006a03dc05d84e320523fac091423d93be02ac4ee412d832e06c40964233845a06b44da414380fe04ba096c22d001a06b44d8822d035a26bc09681ad045a26e427f81ad045a050c23389b4825b08b40cb87750259065e116834c832b01a407b4091832a065c04080908383118c27f84c7038108b67ae80b481630da4058421d801a08f20c0c4bd0301049e06f8126842709ec116406384f6018a0ffc30100f5066e233802082cf119c0a140b5957602d209cc13912f1050e28584bf043904e61a480e10e3904be13e907081a717cc06940b5835e02d44bb81af016a04bc25f84c7155608ac553412f835e1dd405a8a9b1e0a2ac458e88170efe142c0cd8aa909fe148c2318139017502d60d7819b016a262c782898f025e1484092819f015208cc1e48d0b03fd04be0cd81af016a262c782898f0eda204c38588170b9e1dd428f821301760494781819f09be0d14054827308ce260c4c68655025e1bc47778ef11a8e15c4330412f8a3a180409781670cc61a6a05ac19b016a050a109c76d102e173c23182748287050c14181af0eea04e428580bb04263dc20a1c1af0336297a09cc08b024a067c26f81390326050c1974283835e3c1453340338b9e00ca13acce504e5094e05f8ce2816b04942698d0b033e012c05a82d10282094a118c5cb1675066e1308f22827f137c0cb413b8276066a056c13f015908ae269822a83370e1414b8507062e12fc336819b05da13b41184189897e0c5c0c44129825204e212cc47d04b109c61a58ac483f3012c3fa40d988ce289205cc38f070e27f2053c1f901b210ac05c80a684cf0fdc75f425f883616ca0dec42903790966355851d08c1054e0428152807307bc13482a1007108f60d68a0c845f17cc0a6422b88f21464045841f07b20bac21780db08b508761818f36842b10a46ef4213897e0a72106c2431379080e26484bf13b107fe25f896c83330d8c1c5819883370a5c1c28f6b033507ee06380f483ab195434f87fb0ffa1ed440784a883931bb406b40e383aa32f4071419983de172c3528199054e080c0e441d581c609840ea89b283331a9466a82a91e2e083208bc181022d038e04680e3050609f414482650d022a245188a4d14f228fc28181ef0caa085435d418183020ba411c418187fe) (ReplayFast.packedGroup 6 0x352117c7590eba3c3440a876d15b229fa0f7c1cb04860a2465e826b0136068c0718265146e08bc82b8f8083d732f415381cb0136068c14480e3048607bc51a8a7d04d607aa0f7c1cb01c61b8c548409b81360a240e58a8c81370a2465e81410346099411881ef0b9e0d9c04d876c8463090c1448a328347038c15386e904fa290407182a70dc609f4521827d048628a415383ab034603ac13e8289048632f41188a3d06ce140c17285f102050a9e80180e285470a2440480b4853b019c7f5429b8302172c0d881ab04e509d613a80aa85331cc40b3428b853a2a0a0c8c28b03223e22145c28b0656062c815429181721f8a0c5c28b0102062c056828d817e067a145cabb1e3e0cba11fc3e9047d08e61f48238846b0fa411a428787d20f2a137c3e9079909b61f48f9c84cf0fa41f2407d87d201f212dc3e91f9d09461f483de84970fa41f0416787d2059a05dc4cb0175091e1fd80ba847b0fdc05d422987e602ea000c3f50001052e28e814a81333cec04c4223814a1bda0e2c3f70389039601880e4822f165c08b408d9946023210ec0d7131d070e0da81c2833309a40cc421182b205bc6b5420d837e064a0e0c20d038107fe71a8e390c3e38da0fec28d04860a420fcc24700f50466143830b02320c2c30c861f1cad07b6034824a83b701140ed41e581023f620edce07047a0bc2000c167013a1ebc0008d5a832b06540d641b7884206dc05d41d78a1a199c2628ab883ab137403d41cb964e02320cac0ab063a066a098c50f026a131419081d4801f003c241412f933a0bc2007c00f0b3a166c162410b825e363a007c21f0592108c05d821f05f60fa4007812e81ff04c414c810b08ee03fa0b5c243016904f60c780a5811a02d2005c0a500150376486827d072603741a483af000e05aa097c1cb042207f41338c808237114c24584f281bb001c1c9827d01c238c4097404f82c23172003c007027a013a05cc53904a1026623a8dbc809f013c1c9827d000e403406e8663013232f4012905f03b601ec189811b0172065428981d71b920d9440f880f157a079451741d78caa08747c988130e161a742d285ef14e9065632a8365032a08747c988130e161a7c2628a84832b14441c78dc91572207c262880f05161ad205cc007072609f4806819501722a420cac6d5000d02e606e86631b922084385881f071e1a9c13e80dd000e0db41c98f5520be0bf40ca81ed0626076c0eb8f91009e198c7c480b903f212f41a182b70d3d07e61c9827d20be0c4c0ed800706da075c7c8804f01ba198c7c480b9097a0ab434f41958726096c1148f4e8237001c1c9827d20be0c4c0128cbd00f60264027900d01ba198c0a08a8d06ca195428186b7101a204c786870b0d3e12f42628dc90a4e144c59f404f83ae0e4c13e8007201a293c003815d03ae03743318cbd03b62944525804f1455001e003811a827307fc3b681f88237046c0eb808d01e1046e12b80dd04fa1b3c08d82fd0039046e06e827d0d9e04e2083c19b064206b206ec0dd011a041c0c741199ca2185472940dda0ae09b4195827d01c203d407b822304fa03740ca811a820f046412b86eb020e1ac4096827d03ba1b54095811b00da03da08cc2570d620464308826f0dd904660c0826d0232077408dc26d0656075c13e899301ba046a08cc2fb023109b613e839720bd09ae135826d202a29f2136c5cb0b9228ba135c1411466173c546411b872e046a106c1ab0419099e10883f51925071602986df038908460e581fd08160fcc64141fd881e103413341cb84223dec20883fb1d6907161fb823e836f07140e581fd036d038e3ba80e284bb06ac055423d8aee0be20e2c1cb038a100c1f58c82838b31e41fb8e9482831dd40e2807b047a050409a826c847b097459c823d161a032c13581410dd22cdc0e2807b06420a6c136c6d5166109ae801814084bb050411e815d161908f60e28201835601ea0e2c90d028103ce0d580f300f62cbc0e240f38356243407941c581e60e74595839d00f6031c5908c9d09163d8a0d7cf1f04b903ce0e28f1f011a0e7437b80cb011a08f41b0838104c2090c0928ce3028209ec2f581af1a7e02a43b68201102a0d0415580f284c70c8414d4143828606c41358262828709a41368142854309a40c9429d8b4a29b214dc50d0cce13140ea4271832e09f405a423184622a642e78ade8463172c2e48a94843b09c410e85cd046108761e18b38819b109406641f583ea087418f81f7205609762bd807a83eb0c8c190877503e9096612c81bd04b90a5e04686f6851f02ac0c9826d03010a1e184830b0c3a189477942859f4e040a0a2c145017502462698090850719540fb40e588063462006c00d01c906fe00681be81c70034071408d801a023203dc00d00f50276006809c84f700343404279801a3bf213ac00d1bf909ce00689c684c7003454b423f801a11b211ec00d168108e600684cc846b00342394233801a2b9a116c00d160108860068afc843b0034501420d801a2c52101c00d161507fe0068a9e83f3003457841f7801a27aa0fac00d15d5078e0068a1483a300344fb41c9801a28820e2c00d143907060068a1e8373003455241b1801a2ab20d7c00d158d06b600689b2834b0034540419b801a29320cbc00d147d064e0068a30831f00345444189801a2a2a0c2c00d14f1))) (q (q (ReplayFast.packedGroup 6 0x2343ba821d04c6291a029c053005206ac04d8a6480a701dc132802900e606ac071809b00fa2cbc79e852b165a02a40848a69064206ac09a84c50d4e0e3c5bf81d7047601e440f8821104a194c2d1875b01fe081439b873b041e07c40f9817f0352014c0e1407d80e601dc01481ab01c6131404d821d044a3e0426d8c9c80ef026c3ba80290356291a039c7750052026c121807303562a6a039c0290136090c0d58aaf00520c840d580e30136090c0398ab11e7a14ac0778ab3071e08ec2d08f8109b6042a039c029064204d407184c50136090c0d5865504c60d9455985170bde3e0435187fd101e3d6435a8aa90b860222014c0e300e6137404d89ab00fa0a0401480c100ee06bc597807f136d01f604d807700fa07f2044cb21018e046a03fc38103be269a03ec42901c61454801863d0c6e1e34075845e80f329942e68a5e80ef038c03d84dd00e73e2407140378daa038a019c0d7006e00cc557404f809e05b40ac8c5e809f013c68b40338b9600cc0a0405580aa060202cc20d0155015613d85eb02863972026c5eb04f63972018c65501d900b671f8e431a9e3192015c2a301c63f6c138402992e206040fc80f31409009e590804d00f100561a290e0801f00046dd800f18c201f4013800f18c200046dd81790029009e0078c6100b236da00ac0011b7600546e28027001e318411c87bd1f361b0c6db4015801e31846db802900f610c400a8dbd004e00ac2b690e9000a184412582990f3500ae0078001083d00560008dbb0d26370c2d08027001e3184066848f1a3600b403b807f0e2d003e00780011b7600c40158055083236f40008dbb0d26123c6e1400f8056015420c8dbd000236ec04480731a8a00ac02a8db7083236f400280011b760644007807b1b3610c403280150d26371c6e1868d1b8a0bfc7f74073805601546db84191b7a16140138005000236ec04e83d680ab36d40138005005600046dd8db7083a01cc12887991e8e01546e18689043237146e381551b7d01566db8001005610740398027000a01546e082510f361cc42b580990c2218547ba8dc71b7e14fc35e85e5086208fa04cc005046a00aa02acdb7000200ac20e80731b6a009c0028dbb014636fc02a8dc30d2e1a2410c8db31b8a1e2c0ba8f9b1b3601941334055800200ac02a841c80e700046dd858d0b1216446e28dc11b3605d46d986971b86015687e8dc6806305c468d402b800236ec6db82290009009e24d8001004e371c6dd8dbd0d1a37143498dc30fd2131416380e500f60f542188db50ab20a1c3c78731000a02640b34027800236ec163849b006200ac20c8db7093a127c6e28d450b2a039c6d986971b86371c325905d0ad61fa401386d11e0100c60008f88805700ac0008dbb098a0b1c24d807300f60f540598595006235140738db303ea1a5c6e18dc720ba1b84875403180e600046dd84c500f610c416383d51b6a3184018826f0f2a1c6c02a807681cf3dcc17f864d092102ce0008dbb098a01ec1638dc508e219b433386910d1235140e881c91b66371c6e182f70ad608540a580b304921af415c407380e63182015cc61000236ec26282c7093636f434686930d3237146e18db30e96366c02b80e500f600ac1ea8db481cb36f40008dbb1b6e00a46308191011101f63a1800480e736dc014c0011b76091c0ab80011b7600a46a2849f00b2092c7d8807c8053055c0008dbb0052060c6d9807d00e61a5c6e14029800a039402c8157000236ec68d802d00ee1c4438b8f1b0f7e039c0148239093619fc6e386cf05ea3702073c05902ae346c01680770e223e6c0008dbb1a8a127c125407381ca000403982d901ce36d40ad87111f363c6c02c80290a8e126c125402985c20c1401440e582ae00040728dba81cf000403983c9083d03966e2849d0d8602763ce807f8f7e08e2015c0310ab2202c03d871308620392014d0d91b35000601584db0001005623a809c800336dc0738db5000a00540db817700fe0004656802901d20634592902a800300546de8435034603ec23a8000834700546de881d0f163e6c2c2802b1b36019412d417789a200aa073c0e70056105c63080151be6122c03d816d1a35039e26f802b802a36f400281151b6d00566db801518c2106c01580051a4636d402284dd099e01fc033809280570054630841b1b6e00ac0028d231b6a37440bb819101cd05de00a8c61083636dc0028d231b6a43546cd84891b86122c68d8dd102ee36cc16d82b503ee061c2698d4500fe0b8c11990dd015a06f48154177802a318420d8db702ee36d4691800482ef055c00a8c610836138c01581ba81cf36a42714015802a0012072cf4704d9005600a8cad1b6e08f420a8db5086a039407385ad0afe35447db823e81cf36dc11e8015195a10546da84350062154c13680d581ce1e3a00acdb7047a035427080e5082a36d40d1816102ee05b46a28db31a36087c00a8d9b19b216440e284331b7e15a414241a3806208f402c807700f61c5421880e78e6208fa06acdb7047a10546da803100b201cc05a80f701aa039c03b86fb0e2103966db823d082a03946da40e78b1216446e080fb1b35039630880e5034636fc2c480e68347184411e82351f6e354206acc6101ee03e40b681611a3600546a2409b81c605740e58243051232f413581eb0136068c0f7822f06ce) (ReplayFast.packedGroup 6 0x6c012805b002202d401480a50b6600ac20c8083083600ec0a88f5f0032003c01080570061006600e801b004a00ec0a8849b016a00442d980831ebe106c0158181014a0a3c150801900af1bb41ca851b1d9a15ac78a4019807238cc767859100ca006481d82668077004401d801b0b6602d40418011051e077405a403b803600442d9841b083200ac00e802500b602d401480a5001e00c4376803b04f601ec72781651ac500ee0108395002216cc81c8ecd0ad619da018c0b5005238fc7138e5d1c9600ec7214021802202d4014829703ea0cd471d401d8036009400880b50052029400e85b30056106420d8021052e0a3c72e902104f500860088181016a00a40528007076e065c15081ad0042069425b867901e1008609a84c51abd007605a8011003a0a5c05286ed003616cc05880870832106c2a0802100da1262010c0b50a3619e40a484b301b6380200ec01b004a008400e40258022022c05a4021802202d4014846f0041007600880b5052e00a405281c100560a3c14d8e5c8037007400d8197016a32f40088181014a063c0c280250b921dd4052818f0022060405a80290336150432a8e5902d60a8200dc01d002202d401480a5005e05ac02a80b50052006a017c0110445007605a8029003a183401783130b4200440c080b5031200c402b8039029a095c0314057802202943764031816a00a4057402f82d600ac00880b5005202940c78039005e00c40c9805903120e5402b83af06d2066c2a0827680b31444052818f0022060405a802906ce034c0cb807f12f1015e05a8029012e02940c78011030205ac3768193072a0ebc1b4819b062e0664047804d800e065a01cc0a5031e00440c080b50b96090c0c9402f816a00e400885b3052e0134017812903e900be05a80291d1638ec6388dd71c56097402b802e809b004405a8297014a063c0cd810f0a820b3a01cc0b5005200e406480b5005237b407c4039802202d401480a502d600e404b86ed072a0ebc1b481b2807305ac00880a504f602d40148297051e3972018c0b500520314030402b8022029478940258022029418a9092802300447068025027a01340c48031007200ac05a8cbd0cd21dd412181d9027100e605a8cbd04860242018c025101a3c340c4804d15ae37242f8803905aa02d2015c025009a02d465e807b004a2aec0264025816a00a400882410056004405a8007032e0e440b58029197a417c012807b062601644068f0d0e720e2c0528189006214441774059827a04e47b4818480230044055402b802238340554011816a090c008809f0169004605a8011027a01641308f1f032e0e7413c802a80b302d401480ad024a079414640118022028405a8259040100461ce80b50052029436286f10022191432385f10b86020402c8245101902061ce80a50d8a1bc405a8011010a0e7404040858052191c07c81b70216137c3f74011873a1b140088085010302d40268081015a094a042c04d016a00a407c80f7015a037c05f4011802206ac1ce81f5027a0d8405a802900f6078c06781fb16421e1c139812b037d016609e80b51f4206ac03d857b050500461ce86c5027a0d8405286f1009a0e0c05a8611005201647258085002207d41d087811e1a028c7218bf11a4608f471f81bb18c9028e24d80b5005208d472187ad1f3609442c4858d0d8d004605a8011028e0ca40884085873a013405a8085073a028a02cc39d016a027c1218058814702d401480a5015102860d581c880c702d401480a50de60a3c1bb80c5019e018c0918e8c809b013412e81ac812306e43b6822c809b024405280b5048600a4130804c8123024405286f1016a090c014809f04ea028471d832f0316044c05181270165028e13a80a5014604f4110813b0406313c0d84091814a1bc405a8243005200e433f8e650122028605a809f00b1024601c80b500520294378867f1cca090c147408584560042015c193049a0612011c029008a0332008c0bd014a00ac060902b0486008c008809f0122029c0264011817a03040718191205602040a38011069e02440428c9e812306440a38090810b02f4060902b01c6021404080e901ca028406c40e58a32116a071d02b01020d4c14f8153017e327a026c6f3051e0132060c02b017a06440a38391018202d2015c029205605ac01540c18102001c060863e819b012c07c40c38cce25d2031c0c506ee018c10982df033903061a380108063066c0c7818900620692059c029018603e203ec4db091612042448b0680a7014c03e4073866e01ca054c6f1021e3d2a051c1850326063c1268196813b1dd44b2409b805203e204cc64302320602046c08d01323b1c6918ed4813336942fa8eb6811b3aac74b81151d4102261058a2e80eb39a47378d4f18d500be0178075059901f603e8ea080ff038400a407d829e3ada029c0531a4608f463d40539d2e09fc6424037804e074c12180370c22014c01381cb0bd62c9401480f700da01f404185b3051609ac56d407d83ba009e0138a6080a7009c65e8a60806f009c541880914c1009e013851502660802013c02903f6036c01340298052014c01b809b14c101ce03e807304fe3694636407d9cd231ac6a98e7a80f33cf42f5407783562992039cc67016e39aa029c053005306ac014405381c6014c397809b14d200a409a80530136)) (q (ReplayFast.packedGroup 6 0x3c000800d0912120424580231e9a13f43ba8017002a00260748455004e002200bc02b00f60cdc10b805e802b00bc03d801b0032002c006802901ee3d8400f8023012601ac1788539001e14dc0818f4f0a6a004c00a86d3006e016c0238076802b1bbc307801503b5004e29b853500420144307400d80360064006802b0b66002c046803d048609aa006c00100360064017800d01d2004c7f585b2802701ec3ba8337042e0162006c775005e01ec00d8337042e014a000c01b0032002c04d802901ea019c01780610026008c021800f001a000400b80411962348c6594041886e082451740179bc2348c6f8400d8052008c04d80190016010407a8067002601ec00b806d02e6003200bc029009e01ec0348207145e10cc0b9801680d333146918cc6809f01a4027806d886e0222034ccc11a46330a032c337042e01d2031c01b00210186014839a80bf01ec01c80231e9a0bc405c801d00ba04543438e7680bb34a40b6815918da0c3c6b6405980b2348c6d28e7280b339ac08a8e6680a7014c691827f18d1014e633823d1ccd013e7208d231c79011e30880290b660cdc10d81ff0c42188c73d404580520cdc10d8e34803f0034245801b011a006c006848b00a60034245801b0082011c0228d7502c6007c73640478036361c0b1801f1cf9011600680410036348c6be81631cea007e12f824f053a0062006c04f003e345c0b28d37003600340228d391ba234b46918d2a808b0454696401f808a006c0278159001a011c6c98dd1003d011e08a8d7c808b05c40ac8d90801b00346c3401d808e007402e8da5022a3a6200ec035008e122c02c801d02b205bc02281151ec23602022c0451d0204346c540599a5e0454699405585a6067c22480d0803b011c00e8c87016e3aea023c0bb1dd63b240238c951a9e3ab40b6805480af00c400c40479d923b646918ead01763bac0238055891634ea023c04702b23652023c0bb1dd63b646918f611d5900de19b82cb066900ce23e8054805b086c0394027965a122c0db40098206002c1218009005e01ec2d9802d011a2c94013402d801600a408c807b0046015c59287f9006e00b40d580cb0cc604c406b402d806204b47c281a08013037c3948008803f35f46918d748013036c06f809b008e047400440138052004c02f400b800600d4018800b003e00cc703802d036e01a4030842f0012040402c4061830e13f425681051fbd00ce01a802f0065016659682d30bd500ce0058035001e05ca00fc035001e007c31c800b006607b40db4033803e002c0b98e06801700d40058058802f018c0ac8ca0801701840198639036e000c01a80330c62005c018810301d2019c0054063994a32a46918ca68017067c00582e6802f00cc31c80610c62055c00b81b700823f34081401782ae067c1698017036d01860308034806700d4019806189161fbc0cf403380c2090c030802d0066018c0b480651a46057a032cd73034e33f2031c063022a36940bd406380c633ec0d38d7080c717d408f4033836e406c0194061806a16cc0db802f0129017675d8ed90bea3a92019c24300f100b631c85b2804f04dc0d58032803f00b400f4007804e001a01bc037000d016e03e800680b307540034057825e001a02ac237000d014606e8006809b0e8c003403d9526001a01dc15d000d00e63978006806b3e2400340318a4a001a017c4dd000d00b628a800680571bac00340258dd2001a010c6e3000d007e0998006803b04540be8c908037136c0034019a006001a008cd711aee17d46c2400f899e001e0b58006801b056469840078022029405a80070b86095413d4007800e00440c080b50052029400786ed001a17ac72e8ef70c4a3b8a006c00d016a038401480f5018e02d2007c00d016a001c0088029014a183409085eb013100360068193000e00440c080b50052029465e827b0bd6003c72881e11f01003e008818104d2065a006c011030202d401480a502860a5c02a80b5018e00a400380111caa060405282551ec6392c7f886191cc1001e00880a5001e1bb405a80190b2e001c0f3829520dd001e00c8597001a02d400381e9002216cc0148034801f00642cb80112126045c00680b50052089c00880190b2e16b42b68553212616cc08b80b50052029400d800f1cba38fc13d803d086209b406a8e4a803700642cb801b001a004408b8f75212600740c080b50542007c05883690e4e079a00fc0b5009a0cca00ec011030202d401482d7020e38ec74586231d05003600d80190b2e004405a8029001a00740ca80210b5a0a5c71d8213051d0076006801b0032165c00880b5005207d42d682971c76073c147400d801a00941528011003200bc052801b0382165c05a8029022e16b4849856d003a3764147401d8022060405a8029001e397471f85c90b960732006c0190b2e120c0088789005e029400d81c1030202d4014901703d200343828051003a390c7318d671cca045c2d690930b1a1924251800f0aa6397413381b50b8a007a012c337003700642cb8011016a006c2d98025000e3dd48498243002202d414b8029014a0a3c72e81c704f50096012801b0032165c010832b00e204fa010c011016a0a5c00c85970052424c00680391cb9007600c8597002202d4014800d0b5e15b4016401b8032017403780b5005203da00cc16b003a) (ReplayFast.packedGroup 4 0x1a80050076006c0008009000600bc04a80068013001400d80390b65001e3ba802c800b0004017894d000a000c017801b0002025400780070012002c3ba8337043631bc148802c8017001c0048005000200344b98025000600bc00d8001012a002c0a2400d801e00044b6800502620272005c02f0036000404a800f0b660a440158c9a8013003c000896d02c206ac4b38b250eea12344b2804d04c625ca003c00112e90016000800f018625b2001c01b0032000c2408007000200c42458004800f0004240848b003200c400d8003033e0b4c27e804b1e1d001679783db00a9000600080571ffe000400d8003006606f2000c01b000a16cc017807b001200040db87d5061e0044007800700c203a407e4007826a0a2a002c01b005e001404d87d500c1001600c802b0012000400d800b005e01ec003877500ca012419b8217008a03a401f8811000a39a473e8e2919ea0a4c7374007803200ac0048001003600bc03d800f036e00fc1878063026a001a004c00100360064017807b001e122424580231e9a0bc43ba8009005600e419b8217017239fc02e868700390026014801b003200bc01180610916000c02b848105e213f43ba8f4d000201ec00480f702063d840098337042e084469340098032006c0044001803600640018057005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28424 : (runProg 6 (evenMask 217) (s28424,get4 s28424 0) p28424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h20 h60 h64 h78 h79 h80 h84 h99 h103 h104 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s28424 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1096,Z5006,Z1096,Z1096⟩,⟨Z1830,Z6524,Z1830,Z1830⟩,⟨(R u103 Z2821 103),(R Z7542 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z172,Z4115,Z172,Z172⟩,⟨Z1237,(R (R Z5403 u20 20) u84 84),Z1237,Z1237⟩,⟨(R u106 Z2164 106),(R Z6849 u99 99),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3049 u124 124),(R Z7710 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4515,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,Z5675,Z1401,Z1401⟩,⟨(R u45 Z2332 45),(R Z7138 u99 99),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3323⟩,⟨⟨Z593,(R Z4816 u8 8),Z593,Z593⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6128,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2576 49),(R Z7368 u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1137,Z5050,Z1137,Z1137⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6588 u99 99),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2853,Z7564,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4291 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),Z5439,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2199,Z6907,Z2199,Z2199⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7743 u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u78 Z496 78),Z4584,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u60 Z1429 60),Z5759,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u16 Z2453 16),(R Z7207 u104 104),(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3375⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R Z4899 u8 8),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R Z1628 u64 64),(R Z6232 u64 64),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2628,(R Z7492 u99 99),Z2628,Z2628⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4010 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1177,(R (R Z5338 u20 20) u84 84),Z1177,Z1177⟩,⟨Z1948,Z6656,Z1948,Z1948⟩,⟨(R Z2887 u104 104),(R Z7655 u99 99),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z285,Z4327,Z285,Z285⟩,⟨Z1336,Z5476,Z1336,Z1336⟩,⟨(R u60 Z2250 60),Z6972,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3208 u110 110),(R Z7779 u99 99),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z542,Z4703,Z542,Z542⟩,⟨(R u29 Z1477 29),Z5864,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2512 113),(R Z7291 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3488⟩,⟨⟨Z883,Z4955,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6392,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2720 113),Z7508,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4064,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1199,(R (R Z5367 u20 20) u84 84),Z1199,Z1199⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z6794,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R Z2994 u124 124),(R Z7684 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u103 Z336 103),Z4422,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1360,Z5577,Z1360,Z1360⟩,⟨Z2286,(R Z7087 u104 104),Z2286,Z2286⟩,⟨Z3299,(R Z7810 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u16 Z570 16),(R Z4749 u8 8),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1504 29),(R Z6028 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2529 49),Z7337,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3545⟩,⟨⟨Z979,Z4979,Z979,Z979⟩,⟨(R Z1787 u39 39),Z6456,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2778,Z7526,Z2778,Z2778⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1111,Z5011,Z1111,Z1111⟩,⟨Z1834,(R Z6540 u104 104),Z1834,Z1834⟩,⟨(R u103 Z2830 103),Z7546,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z182,(R (R Z4254 u20 20) u84 84),Z182,Z182⟩,⟨Z1247,(R (R Z5410 u20 20) u84 84),Z1247,Z1247⟩,⟨(R u106 Z2176 106),(R (R Z6855 u64 64) u99 99),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z3055 60),Z7725,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z459,Z4531,Z459,Z459⟩,⟨Z1408,Z5715,Z1408,Z1408⟩,⟨(R u45 Z2385 45),(R Z7146 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3328⟩,⟨⟨Z601,(R Z4849 u8 8),Z601,Z601⟩,⟨(R u29 Z1566 29),Z6180,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2587 49),(R Z7374 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3620⟩⟩,⟨⟨⟨Z35,(R Z3974 u8 8),Z35,Z35⟩,⟨Z1143,(R (R Z5313 u20 20) u84 84),Z1143,Z1143⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6604 u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2862 u64 64),(R Z7580 u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z247,(R (R Z4296 u20 20) u84 84),Z247,Z247⟩,⟨Z1311,Z5455,Z1311,Z1311⟩,⟨Z2212,(R Z6924 u104 104),Z2212,Z2212⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7748,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u106 Z501 106),Z4603,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1442,Z5779,Z1442,Z1442⟩,⟨(R (R Z2484 u80 80) u110 110),Z7242,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3385⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R Z4940 u20 20) u84 84),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1645,Z6288,Z1645,Z1645⟩,⟨Z2660,Z7496,Z2660,Z2660⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4027 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1181,(R (R Z5342 u20 20) u84 84),Z1181,Z1181⟩,⟨Z1957,(R Z6672 u64 64),Z1957,Z1957⟩,⟨(R u49 Z2895 49),(R Z7663 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z289,Z4335,Z289,Z289⟩,⟨Z1346,Z5501,Z1346,Z1346⟩,⟨(R u60 Z2261 60),(R Z7010 u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3234 u64 64),(R Z7785 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z554,Z4731,Z554,Z554⟩,⟨(R u93 Z1486 93),Z5980,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2516 113),Z7310,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3495⟩,⟨⟨(R Z906 u20 20),Z4962,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1712,Z6408,Z1712,Z1712⟩,⟨Z2748,Z7512,Z2748,Z2748⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4075,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1205,(R (R Z5372 u20 20) u84 84),Z1205,Z1205⟩,⟨Z2047,(R Z6830 u99 99),Z2047,Z2047⟩,⟨(R u60 Z3006 60),(R Z7689 u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z380,Z4450,Z380,Z380⟩,⟨Z1380,Z5598,Z1380,Z1380⟩,⟨(R u45 Z2299 45),Z7091,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3306,Z7818,Z3306,Z3306⟩⟩,⟨⟨Z574,(R (R (R Z4789 u8 8) u20 20) u84 84),Z574,Z574⟩,⟨(R u93 Z1527 93),Z6056,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2549 113),(R Z7344 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3551⟩,⟨⟨(R Z985 u84 84),Z4985,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1818,Z6472,Z1818,Z1818⟩,⟨Z2783,(R Z7530 u64 64),Z2783,Z2783⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1119,Z5027,Z1119,Z1119⟩,⟨Z1838,Z6556,Z1838,Z1838⟩,⟨Z2840,Z7550,Z2840,Z2840⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4266 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1252 u84 84),(R (R Z5417 u20 20) u84 84),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6861 u104 104),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u60 Z3062 60),(R (R Z7733 u99 99) u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z483 u42 42),Z4547,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1412,Z5741,Z1412,Z1412⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z7166 u64 64),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3351⟩,⟨⟨Z611,(R Z4859 u8 8),Z611,Z611⟩,⟨(R u93 Z1580 93),Z6196,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2591 49),Z7378,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3990 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1147,(R (R Z5322 u20 20) u84 84),Z1147,Z1147⟩,⟨Z1924,(R Z6620 u104 104),Z1924,Z1924⟩,⟨Z2868,Z7625,Z2868,Z2868⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4308 u20 20) u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1321,Z5462,Z1321,Z1321⟩,⟨Z2225,Z6949,Z2225,Z2225⟩,⟨Z3158,Z7761,Z3158,Z3158⟩⟩,⟨⟨Z516,Z4616,Z516,Z516⟩,⟨(R Z1462 u124 124),Z5803,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2491 49),(R Z7267 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3417⟩,⟨⟨(R u16 Z796 16),(R (R Z4946 u20 20) u84 84),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1654,Z6360,Z1654,Z1654⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7500 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3691⟩⟩,⟨⟨⟨Z88,(R Z4036 u8 8),Z88,Z88⟩,⟨Z1186,(R (R Z5351 u20 20) u84 84),Z1186,Z1186⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6688 u64 64),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2946,Z7673,Z2946,Z2946⟩⟩,⟨⟨Z296,Z4356,Z296,Z296⟩,⟨Z1350,Z5532,Z1350,Z1350⟩,⟨(R u106 Z2270 106),(R Z7045 u104 104),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3243,(R Z7797 u104 104),Z3243,Z3243⟩⟩,⟨⟨(R Z561 u79 79),(R Z4737 u8 8),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1492 93),(R Z5996 u99 99),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2521 113),Z7314,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3501⟩,⟨⟨(R Z930 u84 84),Z4967,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1736 u42 42),Z6424,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2757,Z7516,Z2757,Z2757⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5378 u20 20) u84 84),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z6838 u64 64),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z3015,(R Z7698 u99 99),Z3015,Z3015⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4463,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1389,Z5620,Z1389,Z1389⟩,⟨(R u109 Z2318 109),Z7116,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3313 u124 124),(R Z7831 u64 64),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u16 Z578 16),(R (R (R Z4795 u8 8) u20 20) u84 84),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1531 93),(R Z6072 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),(R Z7354 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3574⟩,⟨⟨(R u29 Z1050 29),Z4990,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1822,(R Z6492 u64 64),Z1822,Z1822⟩,⟨Z2787,(R Z7534 u99 99),Z2787,Z2787⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1127,Z5045,Z1127,Z1127⟩,⟨Z1860,(R (R Z6572 u99 99) u104 104),Z1860,Z1860⟩,⟨Z2846,Z7554,Z2846,Z2846⟩⟩,⟨⟨Z194,(R (R Z4277 u20 20) u84 84),Z194,Z194⟩,⟨(R u29 Z1260 29),Z5427,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u106 Z2188 106) u110 110),Z6876,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u60 Z3072 60),(R Z7739 u99 99),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u106 Z489 106),Z4554,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u60 Z1420 60),Z5748,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7202,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3357⟩,⟨⟨(R Z617 u80 80),(R Z4867 u8 8),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1592 93),Z6212,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2612 113),(R Z7391 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4002 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1158,(R (R Z5328 u20 20) u84 84),Z1158,Z1158⟩,⟨Z1943,Z6636,Z1943,Z1943⟩,⟨Z2877,Z7638,Z2877,Z2877⟩⟩,⟨⟨Z277,Z4316,Z277,Z277⟩,⟨Z1327,Z5469,Z1327,Z1327⟩,⟨(R Z2240 u99 99),Z6953,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z3182 u64 64),(R (R Z7773 u99 99) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z529 15),Z4687,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u29 Z1469 29),Z5813,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2508 113),Z7278,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4951 u20 20) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1658 u80 80),Z6376,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2682 49),(R Z7504 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4048 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1195,(R (R Z5358 u20 20) u84 84),Z1195,Z1195⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R Z6708 u64 64),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2979,Z7679,Z2979,Z2979⟩⟩,⟨⟨Z329,Z4367,Z329,Z329⟩,⟨Z1356,Z5545,Z1356,Z1356⟩,⟨Z2277,Z7083,Z2277,Z2277⟩,⟨Z3263,(R Z7806 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z566 16),(R Z4741 u8 8),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6012,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2525 49),Z7318,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3527⟩,⟨⟨Z936,Z4973,Z936,Z936⟩,⟨(R u106 Z1753 106),Z6440,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2772,(R Z7522 u99 99),Z2772,Z2772⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4103,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1229,(R (R Z5385 u20 20) u84 84),Z1229,Z1229⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6842,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3044,(R Z7705 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4494,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1393,Z5648,Z1393,Z1393⟩,⟨(R u109 Z2323 109),(R Z7128 u99 99),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3317,Z7844,Z3317,Z3317⟩⟩,⟨⟨(R u16 Z583 16),(R Z4803 u8 8),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1535 93),Z6092,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2557 113),(R Z7363 u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3589⟩,⟨⟨(R u93 Z1082 93),Z4998,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1826,Z6508,Z1826,Z1826⟩,⟨(R Z2812 u39 39),(R (R Z7538 u64 64) u99 99),(R Z2812 u39 39),(R Z2812 u39 39)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1101,Z5007,Z1101,Z1101⟩,⟨Z1831,Z6528,Z1831,Z1831⟩,⟨Z2822,(R Z7543 u104 104),Z2822,Z2822⟩⟩,⟨⟨Z174,Z4116,Z174,Z174⟩,⟨Z1241,(R (R Z5404 u20 20) u84 84),Z1241,Z1241⟩,⟨(R u106 Z2165 106),(R Z6850 u99 99),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z3050 u124 124),(R (R Z7711 u64 64) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4516,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,Z5693,Z1404,Z1404⟩,⟨(R u45 Z2337 45),(R Z7139 u99 99),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3325⟩,⟨⟨Z594,(R Z4827 u8 8),Z594,Z594⟩,⟨(R u29 Z1557 29),Z6132,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2577 49),(R Z7370 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1138,Z5052,Z1138,Z1138⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z6592 u99 99),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2856,(R Z7566 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4292 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,Z5441,Z1304,Z1304⟩,⟨Z2209,Z6918,Z2209,Z2209⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7745 u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u78 Z497 78),Z4587,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u60 Z1432 60),Z5760,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2456 u64 64),Z7208,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3380⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R Z4937 u20 20) u84 84),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨Z1639,(R Z6260 u99 99),Z1639,Z1639⟩,⟨(R u60 Z2633 60),(R Z7493 u104 104),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4012 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1178,(R (R Z5339 u20 20) u84 84),Z1178,Z1178⟩,⟨Z1949,Z6660,Z1949,Z1949⟩,⟨(R Z2889 u104 104),(R (R Z7659 u64 64) u99 99),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z286,Z4328,Z286,Z286⟩,⟨Z1337,Z5477,Z1337,Z1337⟩,⟨Z2251,(R Z6973 u99 99),Z2251,Z2251⟩,⟨(R Z3209 u110 110),(R Z7780 u99 99),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z546,Z4707,Z546,Z546⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5871,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2513 113),Z7307,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3489⟩,⟨⟨Z900,Z4957,Z900,Z900⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6396,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2734,Z7509,Z2734,Z2734⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4070,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1200,(R (R Z5368 u20 20) u84 84),Z1200,Z1200⟩,⟨Z2041,(R Z6798 u104 104),Z2041,Z2041⟩,⟨Z2999,(R Z7686 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u103 Z342 103),Z4427,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1368,Z5580,Z1368,Z1368⟩,⟨(R Z2293 u124 124),Z7088,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3300,(R (R Z7811 u64 64) u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u16 Z571 16),(R Z4750 u8 8),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1505 29),Z6036,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2530 49),Z7338,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3546⟩,⟨⟨Z980,Z4980,Z980,Z980⟩,⟨(R Z1788 u39 39),(R Z6460 u99 99),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2779,Z7527,Z2779,Z2779⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,Z5017,Z1114,Z1114⟩,⟨Z1835,Z6544,Z1835,Z1835⟩,⟨(R u103 Z2832 103),Z7547,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z185,(R (R Z4256 u20 20) u84 84),Z185,Z185⟩,⟨(R Z1248 u84 84),(R (R Z5411 u20 20) u84 84),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u106 Z2177 106),(R Z6856 u104 104),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 Z3056 60),(R Z7726 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z462,Z4535,Z462,Z462⟩,⟨Z1409,Z5720,Z1409,Z1409⟩,⟨(R u45 (R u15 Z2386 15) 45),Z7152,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3333⟩,⟨⟨Z605,(R Z4850 u8 8),Z605,Z605⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6184,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2588 49),(R Z7375 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3975 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1144,(R (R Z5314 u20 20) u84 84),Z1144,Z1144⟩,⟨(R u109 Z1906 109),(R Z6608 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2864 u64 64),(R Z7587 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z257,(R (R Z4298 u20 20) u84 84),Z257,Z257⟩,⟨Z1315,Z5458,Z1315,Z1315⟩,⟨Z2214,Z6946,Z2214,Z2214⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7754,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4607,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1445,Z5784,Z1445,Z1445⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),Z7252,(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,Z3403⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R (R Z4941 u20 20) u84 84),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨Z1647,(R Z6292 u64 64),Z1647,Z1647⟩,⟨(R Z2675 u124 124),Z7497,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4030 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,(R (R Z5343 u20 20) u84 84),Z1182,Z1182⟩,⟨Z1969,Z6676,Z1969,Z1969⟩,⟨(R u113 Z2921 113),(R (R Z7666 u64 64) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z290 78),Z4336,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1347,Z5505,Z1347,Z1347⟩,⟨(R u60 Z2262 60),(R Z7012 u104 104),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z3235 u64 64),(R (R Z7786 u64 64) u99 99),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z558,Z4732,Z558,Z558⟩,⟨(R u93 Z1488 93),Z5984,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2517 113),(R Z7311 u99 99),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3496⟩,⟨⟨(R Z907 u20 20),Z4964,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1733 u42 42),Z6412,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2749,(R Z7513 u99 99),Z2749,Z2749⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4079,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1210,(R (R Z5373 u20 20) u84 84),Z1210,Z1210⟩,⟨(R Z2051 u39 39),(R Z6831 u104 104),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u60 Z3007 60),Z7691,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z382,Z4451,Z382,Z382⟩,⟨Z1382,Z5603,Z1382,Z1382⟩,⟨(R u45 Z2303 45),Z7092,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3310,Z7821,Z3310,Z3310⟩⟩,⟨⟨Z575,(R (R (R Z4790 u8 8) u20 20) u84 84),Z575,Z575⟩,⟨(R u93 Z1528 93),Z6060,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2550 113),(R Z7345 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3563⟩,⟨⟨(R Z986 u84 84),Z4986,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1819,Z6476,Z1819,Z1819⟩,⟨Z2784,(R (R Z7531 u99 99) u104 104),Z2784,Z2784⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1120,Z5028,Z1120,Z1120⟩,⟨Z1839,Z6560,Z1839,Z1839⟩,⟨Z2841,(R Z7551 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4270 u20 20) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1253 u84 84),Z5421,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R (R u106 Z2184 106) u110 110),Z6863,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u60 Z3066 60),(R Z7734 u99 99),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),Z4548,(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨Z1413,Z5743,Z1413,Z1413⟩,⟨(R u109 Z2409 109),Z7174,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3352⟩,⟨⟨(R Z613 u80 80),(R Z4863 u8 8),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1581 93),(R Z6200 u99 99),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2602 113),Z7383,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3994 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1148,(R (R Z5323 u20 20) u84 84),Z1148,Z1148⟩,⟨Z1936,(R Z6624 u104 104),Z1936,Z1936⟩,⟨Z2871,(R Z7626 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4310 u20 20) u84 84),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1322,Z5463,Z1322,Z1322⟩,⟨(R Z2236 u99 99),(R Z6950 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3179 u64 64),(R (R Z7769 u99 99) u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z518 15),Z4620,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5807,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u49 Z2505 49),(R Z7270 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3418⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R (R Z4947 u20 20) u84 84),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R Z1655 u80 80),Z6364,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7501,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4044 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1187,(R (R Z5352 u20 20) u84 84),Z1187,Z1187⟩,⟨(R (R Z1976 u104 104) u110 110),Z6696,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u60 Z2950 60),Z7674,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z300,Z4362,Z300,Z300⟩,⟨Z1353,Z5537,Z1353,Z1353⟩,⟨(R u106 Z2272 106),Z7047,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3246,(R Z7801 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z562,(R Z4738 u8 8),Z562,Z562⟩,⟨(R u93 Z1493 93),(R Z6000 u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2522,Z7315,Z2522,Z2522⟩,Z3503⟩,⟨⟨(R Z931 u84 84),Z4968,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1737 u42 42),Z6428,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2763,Z7517,Z2763,Z2763⟩,Z3765⟩⟩,⟨⟨⟨Z141,Z4099,Z141,Z141⟩,⟨(R Z1225 u8 8),(R (R Z5380 u20 20) u84 84),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6839 u99 99),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z3018,(R Z7699 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R Z402 u104 104),Z4467,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1390,Z5621,Z1390,Z1390⟩,⟨(R u109 Z2319 109),(R Z7119 u99 99),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3314,Z7833,Z3314,Z3314⟩⟩,⟨⟨Z579,(R (R (R Z4797 u8 8) u20 20) u84 84),Z579,Z579⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6080,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2554 113),Z7356,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3575⟩,⟨⟨(R u29 Z1051 29),Z4991,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1823,Z6496,Z1823,Z1823⟩,⟨Z2796,(R Z7535 u99 99),Z2796,Z2796⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1133,Z5046,Z1133,Z1133⟩,⟨Z1864,(R Z6576 u99 99),Z1864,Z1864⟩,⟨Z2847,Z7555,Z2847,Z2847⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4278 u20 20) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),Z5432,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,(R Z6883 u64 64),Z2189,Z2189⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7740 u64 64) u99 99),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u78 Z491 78),Z4556,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u60 Z1423 60),Z5752,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2420 109),Z7203,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3359⟩,⟨⟨(R u78 Z714 78),(R Z4872 u8 8),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1594 93),Z6216,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2614 113),Z7489,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4006 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1167,(R (R Z5329 u20 20) u84 84),Z1167,Z1167⟩,⟨Z1945,Z6644,Z1945,Z1945⟩,⟨Z2879,(R Z7642 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z281 78),Z4318,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1329,Z5471,Z1329,Z1329⟩,⟨(R Z2241 u99 99),Z6954,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3183,(R (R Z7774 u99 99) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z531 15),Z4691,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1470 29),Z5816,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2509 113),Z7281,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4952,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6380,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2708 113),Z7505,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4058 u20 20) u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1196,(R (R Z5362 u20 20) u84 84),Z1196,Z1196⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R Z6712 u64 64),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨(R u106 Z2989 106),Z7680,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u103 Z330 103),Z4368,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1357,Z5549,Z1357,Z1357⟩,⟨(R u106 Z2279 106),Z7084,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3293,(R (R Z7807 u64 64) u104 104),Z3293,Z3293⟩⟩,⟨⟨Z567,(R Z4742 u8 8),Z567,Z567⟩,⟨Z1500,Z6016,Z1500,Z1500⟩,⟨(R u49 Z2526 49),(R Z7319 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3528⟩,⟨⟨(R Z959 u20 20),Z4975,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u106 Z1756 106),Z6444,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2774,(R Z7523 u104 104),Z2774,Z2774⟩,Z3794⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4106,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1230,(R (R Z5386 u20 20) u84 84),Z1230,Z1230⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6843,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R Z3046 u124 124),(R Z7706 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z406,Z4495,Z406,Z406⟩,⟨Z1394,Z5649,Z1394,Z1394⟩,⟨(R u109 Z2325 109),(R Z7129 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3318,Z7846,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z584 16),(R Z4804 u8 8),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6096,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2558 113),(R Z7364 u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3591⟩,⟨⟨(R u93 Z1083 93),Z5000,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1827,Z6512,Z1827,Z1827⟩,⟨(R u103 Z2816 103),(R Z7539 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1107,Z5008,Z1107,Z1107⟩,⟨Z1832,(R Z6532 u64 64),Z1832,Z1832⟩,⟨(R u103 Z2823 103),(R Z7544 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z178,Z4119,Z178,Z178⟩,⟨Z1242,(R (R Z5407 u20 20) u84 84),Z1242,Z1242⟩,⟨(R u106 Z2166 106),(R Z6851 u99 99),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3051,Z7712,Z3051,Z3051⟩⟩,⟨⟨(R u65 Z447 65),Z4519,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z5701,Z1406,Z1406⟩,⟨Z2382,(R Z7142 u99 99),Z2382,Z2382⟩,Z3326⟩,⟨⟨Z599,(R Z4828 u8 8),Z599,Z599⟩,⟨(R u29 Z1564 29),(R Z6136 u99 99),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2578 49),(R Z7371 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1140,Z5053,Z1140,Z1140⟩,⟨(R Z1870 u104 104),(R Z6596 u99 99),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2859,Z7576,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4294 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,Z5449,Z1307,Z1307⟩,⟨Z2210,Z6922,Z2210,Z2210⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7746 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4588,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨(R Z1434 u20 20),Z5774,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2467,Z7209,Z2467,Z2467⟩,Z3382⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R Z4938 u20 20) u84 84),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨Z1641,(R Z6264 u104 104),Z1641,Z1641⟩,⟨(R u60 Z2645 60),Z7494,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4015 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1179,(R (R Z5340 u20 20) u84 84),Z1179,Z1179⟩,⟨Z1950,Z6664,Z1950,Z1950⟩,⟨(R Z2891 u104 104),(R Z7661 u104 104),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u78 Z287 78),Z4332,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1344,Z5480,Z1344,Z1344⟩,⟨(R u60 Z2252 60),Z6996,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3211,(R (R Z7781 u64 64) u99 99),Z3211,Z3211⟩⟩,⟨⟨Z547,Z4716,Z547,Z547⟩,⟨(R u93 Z1484 93),Z5956,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2514 113),Z7308,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3491⟩,⟨⟨Z901,Z4960,Z901,Z901⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6400 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2736,Z7510,Z2736,Z2736⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4071,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1201,(R (R Z5369 u20 20) u84 84),Z1201,Z1201⟩,⟨Z2042,(R Z6828 u64 64),Z2042,Z2042⟩,⟨(R u60 Z3000 60),(R Z7687 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u103 Z345 103),Z4432,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1369,Z5587,Z1369,Z1369⟩,⟨(R u45 Z2297 45),Z7089,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3304,(R (R Z7816 u64 64) u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u16 Z572 16),(R (R (R Z4786 u8 8) u20 20) u84 84),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1507 29),Z6048,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2531 49),Z7341,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3547⟩,⟨⟨(R Z983 u84 84),Z4981,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1789,(R Z6464 u104 104),Z1789,Z1789⟩,⟨Z2781,Z7528,Z2781,Z2781⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1117,Z5023,Z1117,Z1117⟩,⟨Z1836,Z6548,Z1836,Z1836⟩,⟨(R u103 Z2833 103),Z7548,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4258 u20 20) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1249 u84 84),(R (R Z5413 u20 20) u84 84),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u106 Z2178 106),(R Z6857 u104 104),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z3060 60),(R Z7729 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z480 u14 14),Z4536,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1410,Z5721,Z1410,Z1410⟩,⟨(R u45 Z2394 45),Z7158,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3335⟩,⟨⟨Z606,(R Z4855 u8 8),Z606,Z606⟩,⟨(R u29 Z1568 29),Z6188,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2589 49),(R (R Z7376 u64 64) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3976 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1145,(R (R Z5317 u20 20) u84 84),Z1145,Z1145⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6612 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2866 u64 64),(R Z7607 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z4300 u20 20) u84 84),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1316,Z5459,Z1316,Z1316⟩,⟨Z2219,Z6947,Z2219,Z2219⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7757,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4608,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1451,Z5785,Z1451,Z1451⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),(R Z7260 u99 99),(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩,Z3412⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R (R Z4942 u20 20) u84 84),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨Z1650,Z6352,Z1650,Z1650⟩,⟨(R (R Z2676 u84 84) u124 124),Z7498,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4031 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1183,(R (R Z5347 u20 20) u84 84),Z1183,Z1183⟩,⟨(R (R Z1971 u104 104) u110 110),Z6680,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u113 Z2933 113),Z7667,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u78 Z291 78),Z4347,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1348,Z5508,Z1348,Z1348⟩,⟨(R Z2264 u42 42),Z7029,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3237,(R Z7789 u99 99),Z3237,Z3237⟩⟩,⟨⟨(R Z559 u79 79),(R (R (R Z4735 u8 8) u20 20) u84 84),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1489 93),Z5988,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2518 113),(R Z7312 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3498⟩,⟨⟨Z908,Z4965,Z908,Z908⟩,⟨(R Z1734 u42 42),(R Z6416 u99 99),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2750,(R Z7514 u104 104),Z2750,Z2750⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4080,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1216,(R (R Z5376 u20 20) u84 84),Z1216,Z1216⟩,⟨(R (R Z2052 u8 8) u39 39),Z6833,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u60 Z3009 60),Z7692,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z385,Z4454,Z385,Z385⟩,⟨Z1383,Z5604,Z1383,Z1383⟩,⟨(R u45 Z2307 45),Z7093,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3311 u124 124),Z7825,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R Z4793 u8 8) u20 20) u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6064,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2551 113),Z7347,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3564⟩,⟨⟨Z1042,Z4987,Z1042,Z1042⟩,⟨Z1820,Z6480,Z1820,Z1820⟩,⟨Z2785,(R Z7532 u99 99),Z2785,Z2785⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1121,Z5042,Z1121,Z1121⟩,⟨Z1858,Z6564,Z1858,Z1858⟩,⟨Z2843,Z7552,Z2843,Z2843⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4274 u20 20) u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1254,Z5422,Z1254,Z1254⟩,⟨(R (R u106 Z2185 106) u110 110),Z6872,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u60 Z3067 60),(R Z7735 u99 99),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u78 Z486 78),Z4551,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1416,Z5745,Z1416,Z1416⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7182,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3353⟩,⟨⟨(R Z614 u80 80),(R Z4864 u8 8),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1583 93),(R Z6204 u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2603 113),Z7386,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3998 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1154,(R (R Z5325 u20 20) u84 84),Z1154,Z1154⟩,⟨Z1937,(R (R Z6628 u64 64) u104 104),Z1937,Z1937⟩,⟨Z2873,(R Z7635 u104 104),Z2873,Z2873⟩⟩,⟨⟨(R u78 Z275 78),(R (R Z4312 u20 20) u84 84),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1323,Z5464,Z1323,Z1323⟩,⟨(R Z2237 u99 99),(R Z6951 u104 104),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z3180 u64 64),(R (R Z7770 u99 99) u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z519 15),Z4675,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5809,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u113 Z2506 113),Z7272,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3427⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4948 u20 20) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1656 u80 80),(R Z6368 u99 99),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7502,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4046 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1192,(R (R Z5353 u20 20) u84 84),Z1192,Z1192⟩,⟨(R u103 Z2019 103),(R Z6700 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u60 Z2959 60),(R Z7677 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u15 Z314 15),Z4363,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1354,Z5540,Z1354,Z1354⟩,⟨Z2273,Z7054,Z2273,Z2273⟩,⟨Z3260,(R Z7803 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R Z563 u79 79),(R Z4739 u8 8),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1495 93),Z6004,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2523 49),Z7316,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3505⟩,⟨⟨(R Z932 u84 84),Z4969,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u106 Z1749 106),Z6432,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2769,Z7520,Z2769,Z2769⟩,Z3767⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4100,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z5381 u20 20) u84 84),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z2056 u8 8),(R Z6840 u104 104),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z3038,(R Z7700 u99 99),Z3038,Z3038⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4476,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1391,Z5639,Z1391,Z1391⟩,⟨(R u109 Z2320 109),(R Z7120 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3315 u124 124),Z7835,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z580,(R (R (R Z4798 u8 8) u20 20) u84 84),Z580,Z580⟩,⟨(R u93 Z1533 93),Z6084,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2555 113),Z7357,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3578⟩,⟨⟨(R u93 Z1070 93),Z4996,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,(R Z6500 u99 99),Z1824,Z1824⟩,⟨Z2809,(R Z7536 u99 99),Z2809,Z2809⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1134,Z5047,Z1134,Z1134⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z6580 u99 99),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2850,(R Z7556 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4280 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z5434,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,Z6887,Z2197,Z2197⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7741 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4576,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1425,Z5756,Z1425,Z1425⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7205,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3372⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z4874 u8 8),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1606,Z6224,Z1606,Z1606⟩,⟨(R u113 Z2616 113),Z7490,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4007 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1172,(R (R Z5331 u20 20) u84 84),Z1172,Z1172⟩,⟨Z1946,Z6648,Z1946,Z1946⟩,⟨Z2881,Z7647,Z2881,Z2881⟩⟩,⟨⟨(R u78 Z282 78),Z4319,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1330,Z5472,Z1330,Z1330⟩,⟨Z2242,Z6955,Z2242,Z2242⟩,⟨Z3195,(R (R (R Z7775 u64 64) u99 99) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z536,Z4692,Z536,Z536⟩,⟨(R u29 Z1473 29),Z5856,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2510 113),Z7285,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3470⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4953,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6384,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2713 113),Z7506,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4060 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1197,(R (R Z5363 u20 20) u84 84),Z1197,Z1197⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z6759,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2990,(R Z7681 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z332,Z4384,Z332,Z332⟩,⟨Z1358,Z5550,Z1358,Z1358⟩,⟨(R u106 Z2281 106),Z7085,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3294,(R Z7808 u104 104),Z3294,Z3294⟩⟩,⟨⟨Z568,(R Z4745 u8 8),Z568,Z568⟩,⟨(R u29 Z1501 29),Z6020,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2527 49),Z7330,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3531⟩,⟨⟨(R Z960 u20 20),Z4977,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1761,(R Z6448 u64 64),Z1761,Z1761⟩,⟨Z2775,Z7524,Z2775,Z2775⟩,Z3795⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4107,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1235,(R (R Z5388 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6847 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z3047 u124 124),(R Z7707 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4506,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1395,Z5658,Z1395,Z1395⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z7131,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3319,(R Z7848 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z585,(R Z4809 u8 8),Z585,Z585⟩,⟨Z1553,(R Z6100 u64 64),Z1553,Z1553⟩,⟨Z2574,(R Z7365 u99 99),Z2574,Z2574⟩,Z3596⟩,⟨⟨Z1091,Z5001,Z1091,Z1091⟩,⟨Z1828,Z6516,Z1828,Z1828⟩,⟨Z2817,(R Z7540 u104 104),Z2817,Z2817⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1108,Z5010,Z1108,Z1108⟩,⟨Z1833,(R Z6536 u99 99),Z1833,Z1833⟩,⟨(R u103 Z2827 103),(R (R Z7545 u64 64) u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z180,Z4120,Z180,Z180⟩,⟨Z1243,(R (R Z5408 u20 20) u84 84),Z1243,Z1243⟩,⟨(R u106 Z2171 106),(R Z6854 u99 99),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z3054 60),Z7724,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z455 u77 77),Z4520,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1407,Z5711,Z1407,Z1407⟩,⟨(R u45 Z2383 45),(R Z7145 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3327⟩,⟨⟨Z600,(R Z4834 u8 8),Z600,Z600⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z6168 u64 64),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2579 49),(R Z7372 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1142,Z5056,Z1142,Z1142⟩,⟨Z1871,(R (R Z6600 u64 64) u99 99),Z1871,Z1871⟩,⟨(R Z2861 u64 64),(R Z7577 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4295 u20 20) u84 84),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1309,Z5454,Z1309,Z1309⟩,⟨Z2211,(R Z6923 u99 99),Z2211,Z2211⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7747 u64 64) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u106 Z500 106),Z4599,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1440,Z5775,Z1440,Z1440⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),(R Z7240 u104 104),(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,Z3384⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R (R Z4939 u20 20) u84 84),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1643,Z6268,Z1643,Z1643⟩,⟨(R Z2651 u20 20),Z7495,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4016 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1180,(R (R Z5341 u20 20) u84 84),Z1180,Z1180⟩,⟨Z1956,Z6668,Z1956,Z1956⟩,⟨(R Z2892 u104 104),(R Z7662 u104 104),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u78 Z288 78),Z4334,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1345,Z5499,Z1345,Z1345⟩,⟨(R u60 Z2259 60),(R Z7004 u99 99),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3233 u64 64),(R Z7782 u99 99),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z548,Z4719,Z548,Z548⟩,⟨(R u93 Z1485 93),Z5976,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2515 113),Z7309,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3493⟩,⟨⟨(R Z904 u20 20),Z4961,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6404,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2742,(R Z7511 u64 64),Z2742,Z2742⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4074,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1203,(R (R Z5371 u20 20) u84 84),Z1203,Z1203⟩,⟨Z2044,Z6829,Z2044,Z2044⟩,⟨(R u60 Z3005 60),(R Z7688 u99 99),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z347 u79 79),Z4435,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1370,Z5593,Z1370,Z1370⟩,⟨(R u45 Z2298 45),Z7090,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3305,(R (R Z7817 u64 64) u104 104),Z3305,Z3305⟩⟩,⟨⟨Z573,(R (R (R Z4788 u8 8) u20 20) u84 84),Z573,Z573⟩,⟨(R u29 Z1509 29),Z6052,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2532 49),(R Z7342 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3550⟩,⟨⟨(R Z984 u84 84),Z4982,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1791 u39 39),Z6468,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2782,Z7529,Z2782,Z2782⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1118,Z5025,Z1118,Z1118⟩,⟨Z1837,Z6552,Z1837,Z1837⟩,⟨Z2835,Z7549,Z2835,Z2835⟩⟩,⟨⟨Z189,(R (R Z4262 u20 20) u84 84),Z189,Z189⟩,⟨(R Z1250 u84 84),(R (R Z5414 u20 20) u84 84),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u106 Z2182 106),(R Z6858 u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z3061 60),(R Z7731 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4539,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1411,Z5723,Z1411,Z1411⟩,⟨(R u45 (R u15 Z2395 15) 45),Z7165,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3339⟩,⟨⟨Z607,(R Z4857 u8 8),Z607,Z607⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6192,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2590 49),Z7377,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3986 u8 8) u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1146,(R (R Z5318 u20 20) u84 84),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6616 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2867,(R (R Z7611 u64 64) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4306 u20 20) u84 84),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1317,Z5460,Z1317,Z1317⟩,⟨Z2222,Z6948,Z2222,Z2222⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7758 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z512,Z4615,Z512,Z512⟩,⟨(R (R Z1461 u84 84) u124 124),Z5788,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u49 Z2490 49),(R Z7263 u99 99),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3413⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R (R Z4943 u20 20) u84 84),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R Z1653 u80 80),Z6356,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2677 u84 84),Z7499,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4034 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1184,(R (R Z5350 u20 20) u84 84),Z1184,Z1184⟩,⟨(R (R Z1972 u104 104) u110 110),Z6684,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u113 Z2934 113),Z7668,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z293 78),Z4351,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1349,Z5527,Z1349,Z1349⟩,⟨(R u106 Z2269 106),Z7039,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3242,(R (R Z7790 u64 64) u99 99),Z3242,Z3242⟩⟩,⟨⟨(R Z560 u79 79),(R Z4736 u8 8),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1490 93),Z5992,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2519 113),Z7313,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3500⟩,⟨⟨Z927,Z4966,Z927,Z927⟩,⟨Z1735,(R Z6420 u104 104),Z1735,Z1735⟩,⟨Z2754,Z7515,Z2754,Z2754⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4087,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5377 u20 20) u84 84),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6837,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z3012,(R (R Z7697 u99 99) u104 104),Z3012,Z3012⟩⟩,⟨⟨Z391,Z4462,Z391,Z391⟩,⟨Z1388,Z5606,Z1388,Z1388⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7094 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3312 u124 124),(R Z7826 u64 64),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R Z4794 u8 8) u20 20) u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1530 93),(R Z6068 u99 99),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2552 113),(R Z7353 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3566⟩,⟨⟨(R u29 Z1044 29),Z4989,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,Z6484,Z1821,Z1821⟩,⟨Z2786,(R Z7533 u99 99),Z2786,Z2786⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1124,Z5043,Z1124,Z1124⟩,⟨Z1859,(R Z6568 u64 64),Z1859,Z1859⟩,⟨Z2844,Z7553,Z2844,Z2844⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4276 u20 20) u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u29 Z1255 29),Z5426,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6873 u64 64),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u60 Z3068 60),(R Z7736 u99 99),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z488,Z4552,Z488,Z488⟩,⟨(R u60 Z1417 60),Z5746,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2411 109),Z7183,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3355⟩,⟨⟨(R Z616 u80 80),(R Z4866 u8 8),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1590 93),Z6208,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2605 113),Z7390,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3999 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1155,(R (R Z5326 u20 20) u84 84),Z1155,Z1155⟩,⟨Z1940,Z6632,Z1940,Z1940⟩,⟨Z2875,Z7637,Z2875,Z2875⟩⟩,⟨⟨Z276,Z4315,Z276,Z276⟩,⟨Z1325,Z5468,Z1325,Z1325⟩,⟨(R Z2239 u99 99),Z6952,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z3181 u64 64),(R (R Z7771 u99 99) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z522,Z4679,Z522,Z522⟩,⟨(R (R Z1465 u84 84) u124 124),Z5812,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u113 Z2507 113),Z7273,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3434⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4950 u20 20) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1657 u80 80),(R Z6372 u104 104),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2681,(R Z7503 u99 99),Z2681,Z2681⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4047 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,(R (R Z5357 u20 20) u84 84),Z1193,Z1193⟩,⟨(R u103 Z2023 103),Z6704,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u106 Z2978 106),Z7678,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4364,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1355,Z5542,Z1355,Z1355⟩,⟨Z2275,Z7082,Z2275,Z2275⟩,⟨Z3261,(R Z7804 u104 104),Z3261,Z3261⟩⟩,⟨⟨Z565,(R Z4740 u8 8),Z565,Z565⟩,⟨(R u93 Z1497 93),Z6008,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2524 49),Z7317,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3506⟩,⟨⟨(R Z933 u84 84),Z4970,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1750,Z6436,Z1750,Z1750⟩,⟨Z2770,(R Z7521 u64 64),Z2770,Z2770⟩,Z3773⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4102,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z5384 u20 20) u84 84),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u45 Z2096 45),Z6841,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3043,(R Z7702 u99 99),Z3043,Z3043⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4492,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1392,Z5643,Z1392,Z1392⟩,⟨(R u109 Z2322 109),Z7122,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3316 u124 124),(R Z7836 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4802 u8 8),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6088,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2556 113),(R (R Z7362 u99 99) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3581⟩,⟨⟨(R u93 Z1076 93),Z4997,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,(R Z6504 u104 104),Z1825,Z1825⟩,⟨(R Z2810 u39 39),(R Z7537 u99 99),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1135,Z5049,Z1135,Z1135⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z6584 u99 99),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2852,Z7559,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4290 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),Z5438,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2198,Z6903,Z2198,Z2198⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7742 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u106 Z495 106),Z4583,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u60 Z1426 60),Z5757,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2435,(R Z7206 u99 99),Z2435,Z2435⟩,Z3373⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R Z4889 u8 8),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u16 Z1623 16),Z6228,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2626 u99 99),Z7491,(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4008 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1175,(R (R Z5335 u20 20) u84 84),Z1175,Z1175⟩,⟨Z1947,(R Z6652 u64 64),Z1947,Z1947⟩,⟨Z2884,(R Z7651 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u78 Z284 78),Z4320,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1335,Z5475,Z1335,Z1335⟩,⟨(R u60 Z2248 60),Z6957,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3207 u110 110),(R Z7776 u99 99),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z541,Z4695,Z541,Z541⟩,⟨(R u29 Z1474 29),Z5859,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2511 113),(R Z7286 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3471⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4954,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6388,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2719 113),Z7507,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4063,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1198,(R (R Z5364 u20 20) u84 84),Z1198,Z1198⟩,⟨(R (R u103 Z2027 103) u104 104),Z6774,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u106 Z2991 106),Z7683,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u103 Z333 103),Z4403,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1359,Z5555,Z1359,Z1359⟩,⟨(R u106 Z2283 106),(R Z7086 u99 99),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3298,(R Z7809 u104 104),Z3298,Z3298⟩⟩,⟨⟨Z569,(R Z4747 u8 8),Z569,Z569⟩,⟨(R u29 Z1502 29),Z6024,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2528 49),Z7336,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3540⟩,⟨⟨Z962,Z4978,Z962,Z962⟩,⟨(R Z1786 u39 39),Z6452,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2776,Z7525,Z2776,Z2776⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z4108,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1236,(R (R Z5389 u20 20) u84 84),Z1236,Z1236⟩,⟨(R u109 Z2122 109),(R (R Z6848 u99 99) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3048 u124 124),(R Z7709 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z429 u13 13),Z4512,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1396,Z5668,Z1396,Z1396⟩,⟨(R u45 Z2331 45),(R (R Z7137 u99 99) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3320,(R Z7851 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z589,(R Z4811 u8 8),Z589,Z589⟩,⟨(R u29 Z1555 29),Z6116,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,(R Z7367 u99 99),Z2575,Z2575⟩,Z3613⟩,⟨⟨Z1095,Z5003,Z1095,Z1095⟩,⟨Z1829,Z6520,Z1829,Z1829⟩,⟨(R u103 Z2819 103),(R Z7541 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28424 ok28424)
