import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s34114 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506477) (lf 1153055654421626892) (lf 57349)) (node (lf 1368227) (lf 954862087988478004) (lf 9002947964452679057476) (lf 1368227)) (node (lf 141300197728441) (lf 864776895194464284) (lf 141300197728441) (lf 141300197728441)) (node (lf 14832803997) (lf 14362001486) (lf 14832803997) (lf 14832803997))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 7674584207470803320854) (lf 7453250302387237781643)) (node (lf 90671650296583557193433100) (lf 14228676692) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388921925) (lf 105563719991326) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443613413) (lf 1130537656821645332) (lf 16443613413) (lf 16443613413))) (node (node (lf 46731190509587) (lf 13087408206) (lf 8560262117887677497380) (lf 46731190509587)) (node (lf 101716973625493) (lf 1135006071808557108) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 100067235512366) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248936169) (lf 118757658394672) (lf 17248936169) (lf 17248936169))) (node (node (lf 7896026205551422750854) (lf 10469269532) (lf 1107993268392067120) (lf 7896026205551422750854)) (node (lf 101717040857240) (lf 783709903281045528) (lf 101717040857240) (lf 101717040857240)) (node (lf 5973401625) (lf 8265060179407863906358) (lf 5973401625) (lf 5973401625)) (node (lf 2072827) (lf 1062963871671484496) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335435) (lf 3424567) (lf 8781397854696597929998) (lf 1335435)) (node (lf 8412526040113556504708) (lf 107215269199936) (lf 8707800060372300988486) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 963856087936253980) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 698139315498287116) (lf 1843297) (lf 1843297))) (node (node (lf 95117487743109) (lf 3342691) (lf 9076689879462610255894) (lf 95117487743109)) (node (lf 26941189349415) (lf 819738704729260056) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871693) (lf 9298113863140357341214) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577798375) (lf 137999715532836) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108525703317) (lf 774708756306296856) (lf 1044926379994775590) (lf 117108525703317)) (node (lf 65424633159703) (lf 9664315464) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771141) (lf 8265096203806836424750) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 1130511270958104632) (lf 16443662515) (lf 16443662515))) (node (node (lf 119307280507029) (lf 918821190502998046) (lf 1071975465952673840) (lf 119307280507029)) (node (lf 1564827) (lf 100065759117336) (lf 1564827) (lf 1564827)) (node (lf 1008925627905638552) (lf 963875879145504832) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 17249050849) (lf 1130537662458789992) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 9003056021156922195982) (lf 11074183301)) (node (lf 3825606695) (lf 13086867528) (lf 1153055658313941062) (lf 3825606695)) (node (lf 98530627489893313900199942) (lf 7822194193255813709854) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843877) (lf 1098955282677194764) (lf 843877) (lf 843877))) (node (node (lf 43432789794827) (lf 3187075) (lf 7674593222366639472676) (lf 43432789794827)) (node (lf 1071961176664227982) (lf 954848892573876252) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523106831) (lf 8264961094718503436332) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726059) (lf 1107975678689460260) (lf 15906726059) (lf 15906726059))) (node (node (lf 30238247673875) (lf 1008913529116033048) (lf 8707800042780114944038) (lf 30238247673875)) (node (lf 9076653869361651925158) (lf 14362476630) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 9298023803242437673012) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 936856485035114564) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1286173) (lf 13087522846) (lf 9076680890955053170744) (lf 1286173)) (node (lf 8389107765) (lf 8265096191712208519192) (lf 8389107765) (lf 8389107765)) (node (lf 1827037) (lf 9298113881832055013440) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 1153002877862707212) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 1153029266679037972) (lf 13355901063)) (node (lf 11745468587) (lf 13691805772) (lf 9076843038133824847960) (lf 11745468587)) (node (lf 5973286983) (lf 7822230222052832739358) (lf 5973286983) (lf 5973286983)) (node (lf 1925315) (lf 1130534357884059662) (lf 1925315) (lf 1925315))) (node (node (lf 114908697059469) (lf 89620802043934) (lf 8560118002699601379364) (lf 114908697059469)) (node (lf 16308953267) (lf 783720902826508332) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556881) (lf 1008900880974069804) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980484301) (lf 1130533259983028262) (lf 16980484301) (lf 16980484301))) (node (node (lf 118208171548823) (lf 864780749122306076) (lf 1153055656166457382) (lf 118208171548823)) (node (lf 35737953542169) (lf 7084261376612771282968) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061571270) (lf 9298122882434240004148) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805122822326) (lf 140754334285892) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 999903581552459918) (lf 1008900880973979692) (lf 1153049060304551992) (lf 999903581552459918)) (node (lf 4362592311) (lf 86871887822876) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 14227767368) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 1098955282677366796) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3506479) (lf 7969669057857863204878) (lf 155659)) (node (lf 3557138469) (lf 1135006070465912884) (lf 8707836088069808390212) (lf 3557138469)) (node (lf 140750441922748) (lf 9298023790048298139676) (lf 140750441922748) (lf 140750441922748)) (node (lf 9298167940976408625308) (lf 117661971955796) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 42334217674757) (lf 3490139) (lf 1153011674626949142) (lf 42334217674757)) (node (lf 90673421238059478307602444) (lf 1135030259721961539) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162573) (lf 7822338308443889827870) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443547813) (lf 828747553654112278) (lf 16443547813) (lf 16443547813))) (node (node (lf 46732801155093) (lf 123156242235488) (lf 1153040262869221412) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 918834389206007862) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762089264516544363790356) (lf 8265006131814288850990) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 15906709713) (lf 129752774836272) (lf 15906709713) (lf 15906709713))) (node (node (lf 48929945346069) (lf 774708756708950046) (lf 1044943972181000240) (lf 48929945346069)) (node (lf 1007677) (lf 6715425574329711493144) (lf 1007677) (lf 1007677)) (node (lf 5973385289) (lf 12214452278) (lf 5973385289) (lf 5973385289)) (node (lf 14020088513050675347548) (lf 1130537660848177232) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 140747018207246) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 954868679756505152) (lf 1153035867104346182) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 9298113862040845713436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025179345) (lf 747682759690207244) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112711552868493) (lf 3309933) (lf 9076734915458884042774) (lf 112711552868493)) (node (lf 61026049777679) (lf 83572548026392) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323533) (lf 117658348077086) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911047) (lf 1130511269615927332) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339626117) (lf 819744752580083736) (lf 7231952430489609371686) (lf 99516339626117)) (node (lf 93696104703966975552176150) (lf 138548129792072) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 121510330671253) (lf 117659421818926) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 1130517868027969592) (lf 2007157) (lf 2007157))) (node (node (lf 118757524684948) (lf 954852741804097566) (lf 1062977062656868400) (lf 118757524684948)) (node (lf 2056371) (lf 105563317338136) (lf 2056371) (lf 2056371)) (node (lf 123159866671256) (lf 918839882334961728) (lf 123159866671256) (lf 123159866671256)) (node (lf 141304157438144) (lf 1071986464089030764) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1105927) (lf 3342661) (lf 8707538824106122330132) (lf 1105927)) (node (lf 860199) (lf 138551552344136) (lf 9076770976141740277840) (lf 860199)) (node (lf 126458200121538) (lf 94568603549726) (lf 126458200121538) (lf 126458200121538)) (node (lf 843811) (lf 747682759824424974) (lf 843811) (lf 843811))) (node (node (lf 87420906365067) (lf 3416479) (lf 9076545771971115532324) (lf 87420906365067)) (node (lf 4362477615) (lf 774706006990356510) (lf 4362477615) (lf 4362477615)) (node (lf 100948774286038799349235726) (lf 7822284272944942678060) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 137999849750566) (lf 1941613) (lf 1941613))) (node (node (lf 30238650327047) (lf 10939990040) (lf 8707836071577133973542) (lf 30238650327047)) (node (lf 9076653868811560468630) (lf 5829873772398985314328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215052822) (lf 963869282075738164) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135041812513980596) (lf 972885279906660420) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 103914386137229) (lf 810742495423397932) (lf 9076689898154307928120) (lf 103914386137229)) (node (lf 12953559221) (lf 123155503644696) (lf 12953559221) (lf 12953559221)) (node (lf 1810587) (lf 117660629778496) (lf 1810587) (lf 1810587)) (node (lf 3391755) (lf 738667307924226060) (lf 3391755) (lf 3391755)))) (node (node (node (lf 4899151877) (lf 3211601) (lf 1153035863748902932) (lf 4899151877)) (node (lf 15772016811) (lf 138546787237955) (lf 9076870059731589120088) (lf 15772016811)) (node (lf 57730333745221) (lf 98966650126366) (lf 57730333745221) (lf 57730333745221)) (node (lf 8929278100447367282850) (lf 738675560972320788) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114358941237388) (lf 107213927612460) (lf 8707745998485074772004) (lf 114358941237388)) (node (lf 64325255864341) (lf 1008900884195442732) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 9298113870836938735660) (lf 1728595) (lf 1728595)) (node (lf 139104127393965) (lf 1130537658029604902) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615985488019) (lf 107212853280796) (lf 936849882931986480) (lf 100615985488019)) (node (lf 3825639449) (lf 7822131139562495524888) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061472918) (lf 138550545711156) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986913337) (lf 1130531063107223622) (lf 7986913337) (lf 7986913337))) (node (node (lf 6509813789) (lf 11544059948) (lf 1153056756886061112) (lf 6509813789)) (node (lf 4228309023) (lf 8264916049926136627228) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 15033172040) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 1153022669072302092) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 7305649321597894688782) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 13087703092) (lf 8707908145663846449220) (lf 88255274414894044026257412)) (node (lf 581699) (lf 963856087936204828) (lf 581699) (lf 581699)) (node (lf 6510338079) (lf 9298167937122211463254) (lf 6510338079) (lf 6510338079))) (node (node (lf 9887797121271134789636) (lf 3440993) (lf 1071939182068629526) (lf 9887797121271134789636)) (node (lf 130303739076749) (lf 15033983072) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 112160789856286) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7047274567) (lf 936833944711200790) (lf 7047274567) (lf 7047274567))) (node (node (lf 83418980840616371656237060) (lf 1335440) (lf 9076861023945032040484) (lf 83418980840616371656237060)) (node (lf 9002857884217955877012) (lf 105562780532800) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400518164) (lf 1008901980485648430) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 130857723298000) (lf 134150821412912) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 204821) (lf 810734798842003486) (lf 972891874627551280) (lf 204821)) (node (lf 94905178124558540946620442) (lf 810731501045317656) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287234073) (lf 8265105215404137693238) (lf 53332287234073) (lf 53332287234073)) (node (lf 114852565098911132447113276) (lf 140754334384208) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 303109) (lf 3522875) (lf 7969885230639977381902) (lf 303109)) (node (lf 819750800901554310) (lf 1008913531800387648) (lf 9076770970644182138950) (lf 819750800901554310)) (node (lf 1026937276964839618) (lf 117658213859356) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 141302345474257) (lf 882790748511567884) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 112711552966797) (lf 3309935) (lf 9076770944255903072278) (lf 112711552966797)) (node (lf 96218744414351) (lf 10201727000) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629901) (lf 7084333445201925619756) (lf 130306960629901) (lf 130306960629901)) (node (lf 15503777959) (lf 1130517866685792292) (lf 15503777959) (lf 15503777959))) (node (node (lf 6641530511650192507012) (lf 83567716098072) (lf 1153022670817132582) (lf 6641530511650192507012)) (node (lf 135802102669491) (lf 13691387980) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 7084369478396991160372) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389566517) (lf 1062950677531951160) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269787) (lf 1008893184392585246) (lf 1108015258624950320) (lf 1269787)) (node (lf 9224227824150015983770) (lf 10201137176) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1007709) (lf 9298077853035035983936) (lf 1007709) (lf 1007709)) (node (lf 3293443) (lf 1130538762373087342) (lf 3293443) (lf 3293443)))) (node (node (node (lf 581639) (lf 3260743) (lf 9002749779680795328532) (lf 581639)) (node (lf 466981) (lf 954875276826345539) (lf 9076843033735778336848) (lf 466981)) (node (lf 1035945575395639430) (lf 7822203200455068467230) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990885) (lf 882790748645785614) (lf 1990885) (lf 1990885))) (node (node (lf 96217938927759) (lf 3539325) (lf 891802890870849572) (lf 96217938927759)) (node (lf 3691421747) (lf 864777999537930270) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412365) (lf 918828887084433452) (lf 53331750412365) (lf 53331750412365)) (node (lf 59930162339885) (lf 891803996086911014) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 84023517438318590189256710) (lf 878288799225069596) (lf 1153040263003439142) (lf 84023517438318590189256710)) (node (lf 31339772813337) (lf 7084252369413516525592) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415303) (lf 7822338320538517733428) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 1062957274601717828) (lf 2023543) (lf 2023543))) (node (node (lf 990895282651873420) (lf 107213927022636) (lf 9076734934150581715000) (lf 990895282651873420)) (node (lf 12685058221) (lf 6641539521041959993372) (lf 12685058221) (lf 12685058221)) (node (lf 1826971) (lf 112155421147208) (lf 1826971) (lf 1826971)) (node (lf 3162383) (lf 8560027917512914272268) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2885787659) (lf 3424597) (lf 9003056024455457079316) (lf 2885787659)) (node (lf 26941055131661) (lf 963886881576763476) (lf 9076861061328427384936) (lf 26941055131661)) (node (lf 7047094345) (lf 100066161770526) (lf 7047094345) (lf 7047094345)) (node (lf 7315693637) (lf 882790749048438804) (lf 7315693637) (lf 7315693637))) (node (node (lf 10134659219) (lf 107215269789760) (lf 8781541981979301953572) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 95667175931950) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309199059) (lf 123156845821996) (lf 16309199059) (lf 16309199059)) (node (lf 61029808201775) (lf 101165472088112) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 118208171532423) (lf 107212853329948) (lf 1098979471933243440) (lf 118208171532423)) (node (lf 466969) (lf 86871619387416) (lf 466969) (lf 466969)) (node (lf 48934106603593) (lf 105565330604086) (lf 48934106603593) (lf 48934106603593)) (node (lf 7852597337) (lf 1098987171132375110) (lf 7852597337) (lf 7852597337))) (node (node (lf 4362313753) (lf 1008901984982138926) (lf 8707755023276515573828) (lf 4362313753)) (node (lf 12953575583) (lf 810733699665920028) (lf 12953575583) (lf 12953575583)) (node (lf 6241755165) (lf 9298113888429124780108) (lf 6241755165) (lf 6241755165)) (node (lf 3162407) (lf 1153030365653811212) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 747675606690611214) (lf 1204359)) (node (lf 810742502000967812) (lf 1135007169977540662) (lf 1153055658179723332) (lf 810742502000967812)) (node (lf 1630403) (lf 7822338307344378200092) (lf 1630403) (lf 1630403)) (node (lf 15101321431) (lf 108862054031430) (lf 15101321431) (lf 15101321431))) (node (node (lf 95118293049483) (lf 3162467) (lf 7674728322658879438870) (lf 95118293049483)) (node (lf 1062952877763674252) (lf 702645114417414168) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912724082885) (lf 1134993975838097438) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798663) (lf 747687708499165220) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516339626131) (lf 878287699444989976) (lf 882796790993518630) (lf 99516339626131)) (node (lf 31339772698647) (lf 1008911879311720512) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 963865983540903982) (lf 134704470319301) (lf 134704470319301)) (node (lf 1990771) (lf 138005219033136) (lf 1990771) (lf 1990771))) (node (node (lf 466969) (lf 878307491057238046) (lf 1107999865461932080) (lf 466969)) (node (lf 1548443) (lf 98966247473176) (lf 1548443) (lf 1548443)) (node (lf 119311441764505) (lf 138550679928886) (lf 119311441764505) (lf 119311441764505)) (node (lf 9445872513900345131196) (lf 1062977065811017832) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 8707836058382994440206) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 12885450816) (lf 9076843028238220197958) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 6641602572536254922782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153045214564942040) (lf 1130531059214909452) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7527046286980976582794) (lf 3408249) (lf 9076897045045469675542) (lf 7527046286980976582794)) (node (lf 855780147877691534) (lf 864776900026302492) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898132620) (lf 7822230229749414133804) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638249700) (lf 1130533259848810532) (lf 15638249700) (lf 15638249700))) (node (node (lf 7822230220957683957892) (lf 107212584894488) (lf 7674737338654227218470) (lf 7822230220957683957892)) (node (lf 135802102669479) (lf 1179726) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 864790089333997620) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 1130537659237564472) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286299) (lf 1134993975838007326) (lf 140753998102576) (lf 1286299)) (node (lf 4362575901) (lf 963853888912998424) (lf 4362575901) (lf 4362575901)) (node (lf 680011) (lf 1135012667535769664) (lf 680011) (lf 680011)) (node (lf 3482023) (lf 140754334679156) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134610055) (lf 3391821) (lf 1098959680723877908) (lf 10134610055)) (node (lf 860209) (lf 1008918479804039244) (lf 1153055658985029712) (lf 860209)) (node (lf 4899528773) (lf 7084360459103108497438) (lf 4899528773) (lf 4899528773)) (node (lf 1990887) (lf 1130517865209397262) (lf 1990887) (lf 1990887))) (node (node (lf 783705509597364358) (lf 107212585435160) (lf 1098968476816900132) (lf 783705509597364358)) (node (lf 12282405043) (lf 954849992085504030) (lf 12282405043) (lf 12282405043)) (node (lf 1513254010252525640) (lf 7822338316140471222316) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 15906726061) (lf 972868789379727398) (lf 15906726061) (lf 15906726061))) (node (node (lf 100615582834835) (lf 878297595318222876) (lf 1153049059096592422) (lf 100615582834835)) (node (lf 4362543159) (lf 8264843990133075312664) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 12080234548) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805928259798) (lf 1130537660042870852) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 86441664369572064459407374) (lf 107213927071788) (lf 9076770962947600744504) (lf 86441664369572064459407374)) (node (lf 16980091053) (lf 711654508266242076) (lf 16980091053) (lf 16980091053)) (node (lf 2056395) (lf 639048) (lf 2056395) (lf 2056395)) (node (lf 3162391) (lf 891789696731316236) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11476770955) (lf 3359063) (lf 1153055654958497812) (lf 11476770955)) (node (lf 26941055082509) (lf 1135023662652096579) (lf 1153056760107286632) (lf 26941055082509)) (node (lf 15772262603) (lf 7822284265248361283614) (lf 15772262603) (lf 15772262603)) (node (lf 15906709733) (lf 1044920335634071572) (lf 15906709733) (lf 15906709733))) (node (node (lf 14161207443) (lf 13087408200) (lf 8781587017975575740452) (lf 14161207443)) (node (lf 134702591025331) (lf 98965710766132) (lf 134702591025331) (lf 134702591025331)) (node (lf 8929188018558074372242) (lf 98967723868206) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 131407344877742) (lf 108862053597232) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7895918115861830975622) (lf 1008895937198424092) (lf 936856480001851440) (lf 7895918115861830975622)) (node (lf 106115288703129) (lf 7895981166252251250712) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510288983) (lf 1008906378532159542) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862825560) (lf 140754334302278) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1297071879068287000) (lf 819754099167117364) (lf 7969930296323065118788) (lf 1297071879068287000)) (node (lf 1581121) (lf 819740898920677404) (lf 1581121) (lf 1581121)) (node (lf 16980386013) (lf 123158993305676) (lf 16980386013) (lf 16980386013)) (node (lf 3375405) (lf 9076770938758344933388) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 90117) (lf 3359023) (lf 666610813397794830) (lf 90117)) (node (lf 1400995) (lf 954870335466537012) (lf 9076734940747651481668) (lf 1400995)) (node (lf 106115624304824) (lf 7527136358968959959068) (lf 106115624304824) (lf 106115624304824)) (node (lf 16980353229) (lf 15033172046) (lf 16980353229) (lf 16980353229))) (node (node (lf 1155085) (lf 3359067) (lf 8560027923010472411158) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 14362632278) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551710789) (lf 963857187447832606) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676933) (lf 738675561106538518) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801122323) (lf 116557896908867) (lf 8707836070477622345764) (lf 46732801122323)) (node (lf 134702591025317) (lf 12080775220) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995510293) (lf 7527136368864564609070) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040927441) (lf 138003205521456) (lf 16040927441) (lf 16040927441))) (node (node (lf 1253401) (lf 10940022812) (lf 140750642249776) (lf 1253401)) (node (lf 105565532897432) (lf 7895990173451506008088) (lf 105565532897432) (lf 105565532897432)) (node (lf 53332287332425) (lf 112162400469046) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056435) (lf 1130533262801600592) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597579) (lf 3506487) (lf 1153012773601722382) (lf 1597579)) (node (lf 1368103) (lf 918839882200670272) (lf 8781587036667273412678) (lf 1368103)) (node (lf 55531042086981) (lf 10469621788) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338137) (lf 1130484879725854732) (lf 6510338137) (lf 6510338137))) (node (node (lf 112709673787525) (lf 3178861) (lf 1153030366324899862) (lf 112709673787525)) (node (lf 26941189316623) (lf 864774701003046936) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301381) (lf 116558836432926) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257863) (lf 828752501791981604) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516071190661) (lf 878296495538143256) (lf 1098969576328527910) (lf 99516071190661)) (node (lf 93694038668630720082395158) (lf 116557896908872) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311307415701) (lf 116559910174766) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880275) (lf 891813891691561016) (lf 16577880275) (lf 16577880275))) (node (node (lf 119309428007063) (lf 918841536971112478) (lf 1098997064119550000) (lf 119309428007063)) (node (lf 2056383) (lf 864774696171208728) (lf 2056383) (lf 2056383)) (node (lf 1008925627905638552) (lf 1008911876090298432) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 17249050817) (lf 1108013062084804712) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 1153052356020912142) (lf 13221666949)) (node (lf 401447) (lf 116561319460936) (lf 1153056757825585222) (lf 401447)) (node (lf 98531217785703672605851654) (lf 7895981169550786134046) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942181) (lf 140754333827084) (lf 942181) (lf 942181))) (node (node (lf 43433863667727) (lf 3219847) (lf 7969741127546529169444) (lf 43433863667727)) (node (lf 8781505959233624260750) (lf 1008892088102420508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028331806735) (lf 100067101294636) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 140748495478820) (lf 16040943819) (lf 16040943819))) (node (node (lf 30238650343447) (lf 1134996726496591896) (lf 8781587019075087368230) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 1135030261064368224) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 105565196386356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664330421) (lf 1130517868833275972) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1946329101) (lf 783720904101576748) (lf 1153029269094957112) (lf 1946329101)) (node (lf 4094009373) (lf 9298113859841822457880) (lf 4094009373) (lf 4094009373)) (node (lf 1810643) (lf 116561118134336) (lf 1810643) (lf 1810643)) (node (lf 3227913) (lf 6051207673089068548108) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13356032135) (lf 3408207) (lf 8707754996888236507156) (lf 13356032135)) (node (lf 11611234443) (lf 116553870327875) (lf 1153049062452035672) (lf 11611234443)) (node (lf 7047028807) (lf 7896017198347805163550) (lf 7047028807) (lf 7047028807)) (node (lf 1925283) (lf 140747018821646) (lf 1925283) (lf 1925283))) (node (node (lf 9731948684) (lf 86871082819614) (lf 8707691955289546227748) (lf 9731948684)) (node (lf 8929043885775664726162) (lf 864785696119324716) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027432081) (lf 11543363628) (lf 14027432081) (lf 14027432081)) (node (lf 16980484269) (lf 1071947981182058534) (lf 16980484269) (lf 16980484269))) (node (node (lf 100615582834823) (lf 864776894858919964) (lf 1153056755678101542) (lf 100615582834823)) (node (lf 4362543157) (lf 711652308840333336) (lf 4362543157) (lf 4362543157)) (node (lf 8191327264458147414166) (lf 117659824472116) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1112522164304265398) (lf 936857584546742342) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8191210140077751713934) (lf 1008913530458210348) (lf 9003083065844430651448) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 7084324429206577840156) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 1008923970718318664) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 1107962482066325516) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 8781325797102559870990) (lf 77978150488493595035746308)) (node (lf 3557072901) (lf 1135014320561684532) (lf 9002983993249698086980) (lf 3557072901)) (node (lf 140750441922744) (lf 105563585773596) (lf 140750441922744) (lf 140750441922744)) (node (lf 1826911) (lf 9298167936022699835476) (lf 1826911) (lf 1826911))) (node (node (lf 42334217805837) (lf 3318163) (lf 747680004737122326) (lf 42334217805837)) (node (lf 95119232770189) (lf 1135030264486920288) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 7896125284738862252062) (lf 59928551661581) (lf 59928551661581)) (node (lf 15369543845) (lf 882790749182656534) (lf 15369543845) (lf 15369543845))) (node (node (lf 29139004465157) (lf 123154966773827) (lf 9003056033251550101540) (lf 29139004465157)) (node (lf 9002857885867424759972) (lf 100065222443062) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632852) (lf 105564793733166) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248919761) (lf 138004547862576) (lf 17248919761) (lf 17248919761))) (node (node (lf 204823) (lf 774706001822973982) (lf 1062958370958917680) (lf 204823)) (node (lf 516147) (lf 7084360455804573614104) (lf 516147) (lf 516147)) (node (lf 48933972287513) (lf 7896161326730020814902) (lf 48933972287513) (lf 48933972287513)) (node (lf 14020088513050675347516) (lf 1107999867945271376) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1089541) (lf 3440955) (lf 7305739393590442262542) (lf 1089541)) (node (lf 100617059360903) (lf 954870336271843392) (lf 8560262136579375169606) (lf 100617059360903)) (node (lf 125908377247941) (lf 116558702215196) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345490649) (lf 85221546786828) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 95118293049477) (lf 3342701) (lf 1153035863883120662) (lf 95118293049477)) (node (lf 91276186993368266130636814) (lf 954846693550620696) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306960629957) (lf 9298167906335885885470) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911015) (lf 891802896575283236) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670533) (lf 864780748853870616) (lf 7969822193439333613606) (lf 117108525670533)) (node (lf 93696104730989123407757334) (lf 1179720) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 9298167915131978907694) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566579) (lf 1130522266074546232) (lf 8389566579) (lf 8389566579))) (node (node (lf 972878684850667668) (lf 954849988058832926) (lf 1099005860212703280) (lf 972878684850667668)) (node (lf 1400987) (lf 954846689523990552) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 7822338327135587500096) (lf 778333) (lf 778333)) (node (lf 3187075) (lf 1130534364192292972) (lf 3187075) (lf 3187075)))) (node (node (node (lf 122887) (lf 3162439) (lf 738671705970737172) (lf 122887)) (node (lf 3825606693) (lf 589891) (lf 1153040265822011472) (lf 3825606693)) (node (lf 117661100425350) (lf 7084333437505344225310) (lf 117661100425350) (lf 117661100425350)) (node (lf 106994141370981130044981282) (lf 85221681004558) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96216999387275) (lf 3441021) (lf 1153012775078117412) (lf 96216999387275)) (node (lf 4362477613) (lf 783713206245113886) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929465358) (lf 7896071249239915102252) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792478797) (lf 828753601303609382) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 47830836371463) (lf 10201096216) (lf 8781623047872106397734) (lf 47830836371463)) (node (lf 1515577) (lf 6346382606463792283672) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 1008905279020531764) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513849524) (lf 1130522266879852612) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 846763051944411276) (lf 819749694678155308) (lf 1153030368606601272) (lf 846763051944411276)) (node (lf 12953559213) (lf 138548666662936) (lf 12953559213) (lf 12953559213)) (node (lf 1827027) (lf 9298167925027583557696) (lf 1827027) (lf 1827027)) (node (lf 3195149) (lf 6789140486433576091660) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598041) (lf 3244369) (lf 8707836061681529323540) (lf 598041)) (node (lf 8633859947400709554314) (lf 138551552344142) (lf 9076897081329353392216) (lf 8633859947400709554314)) (node (lf 5973286981) (lf 7084369466302363254814) (lf 5973286981) (lf 5973286981)) (node (lf 1876069) (lf 747682760227078164) (lf 1876069) (lf 1876069))) (node (node (lf 13959831694) (lf 98965710725172) (lf 7674737337554715590692) (lf 13959831694)) (node (lf 93089501971846011145191444) (lf 11543904300) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 116559775957036) (lf 5839167571) (lf 5839167571)) (node (lf 9298226494919463764140) (lf 1107976778201088038) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118208171532435) (lf 918820090991370268) (lf 972878680487821360) (lf 118208171532435)) (node (lf 4362543129) (lf 7895918115857467949080) (lf 4362543129) (lf 4362543129)) (node (lf 9076798001593970114710) (lf 864791188845625398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986815065) (lf 1062958374113345606) (lf 7986815065) (lf 7986815065))) (node (node (lf 4362330137) (lf 11543273516) (lf 7674737355146901635140) (lf 4362330137)) (node (lf 4228243487) (lf 94568469331996) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 16912449608) (lf 8389369941) (lf 8389369941)) (node (lf 3473695) (lf 8560172032700990390284) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 7674584203072756809742) (lf 1335429)) (node (lf 99517413499013) (lf 864791194952532022) (lf 9076843027138708570180) (lf 99517413499013)) (node (lf 614467) (lf 1008892084880998428) (lf 614467) (lf 614467)) (node (lf 6376054863) (lf 123159664394326) (lf 6376054863) (lf 6376054863))) (node (node (lf 86321394720907) (lf 3490145) (lf 1098960780235505686) (lf 86321394720907)) (node (lf 846771849111306380) (lf 16912769148) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114947084) (lf 954849988058923038) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7047274535) (lf 1044920335768289302) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321931657363) (lf 1179715) (lf 9076897052742051069988) (lf 86321931657363)) (node (lf 9002857885867424645268) (lf 918839886764146752) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530437) (lf 11677532206) (lf 119311307530437) (lf 119311307530437)) (node (lf 140753462198480) (lf 138005084799024) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 3825410069) (lf 878300893987373086) (lf 1044949469739221040) (lf 3825410069)) (node (lf 1564861) (lf 7822230218754297856024) (lf 1564861) (lf 1564861)) (node (lf 6510288921) (lf 9298122883533751631926) (lf 6510288921) (lf 6510288921)) (node (lf 141304224719085) (lf 1044953871208480856) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 565253) (lf 3350935) (lf 7969930266636251168782) (lf 565253)) (node (lf 1035927981531652258) (lf 1135012667535679552) (lf 1153040265150922822) (lf 1035927981531652258)) (node (lf 954875284410613892) (lf 123155772080156) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 141302345441489) (lf 891797947766325260) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 6346382602072256233604) (lf 3482023) (lf 1153040261929697302) (lf 6346382602072256233604)) (node (lf 131403384971431) (lf 711654512695427100) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132676) (lf 7527055302971760164908) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9076870068535266164902) (lf 1044925283906158628) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822122132367603810436) (lf 107212584845336) (lf 7674728331454972461094) (lf 7822122132367603810436)) (node (lf 105015777091751) (lf 116557896908878) (lf 105015777091751) (lf 105015777091751)) (node (lf 9002984002601856041108) (lf 819754093060210740) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852564533) (lf 1071957876786708536) (lf 7852564533) (lf 7852564533))) (node (node (lf 237595) (lf 1008913529518686238) (lf 140753461166128) (lf 237595)) (node (lf 1548349) (lf 7822338305145354944536) (lf 1548349) (lf 1548349)) (node (lf 761883) (lf 112163071557696) (lf 761883) (lf 761883)) (node (lf 3326211) (lf 1108019659154571380) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 1153011674492731412) (lf 4764852231)) (node (lf 7046897701) (lf 954875284275494988) (lf 1153049061915164752) (lf 7046897701)) (node (lf 44535120453701) (lf 8264925058224903012382) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876163) (lf 882783600545136654) (lf 1876163) (lf 1876163))) (node (node (lf 96217938911371) (lf 3383707) (lf 936838887815643172) (lf 96217938911371)) (node (lf 3557187603) (lf 86871082860574) (lf 3557187603) (lf 3557187603)) (node (lf 53331750412361) (lf 94563235069996) (lf 53331750412361) (lf 53331750412361)) (node (lf 68726792233005) (lf 1130512369261789222) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84023517546404981246148614) (lf 774708756574732316) (lf 8707908129171172032550) (lf 84023517546404981246148614)) (node (lf 3825655861) (lf 702645109585575960) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 8265060178308352278580) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 1130533261996294212) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117414155484147122316) (lf 918828887084204067) (lf 1153035866164822072) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 7084261378811794538524) (lf 12685058205) (lf 12685058205)) (node (lf 1728715) (lf 954875276826345544) (lf 1728715) (lf 1728715)) (node (lf 3211535) (lf 9002749775282748817420) (lf 3211535) (lf 3211535)))) (node (node (node (lf 5033271307) (lf 3473749) (lf 1153049057888632852) (lf 5033271307)) (node (lf 59926672416811) (lf 1008922871206674499) (lf 1153051262549065832) (lf 59926672416811)) (node (lf 7047159881) (lf 864777994706092062) (lf 7047159881) (lf 7047159881)) (node (lf 7315693605) (lf 891797948303196180) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013707411) (lf 9664266275) (lf 9002902910864219226148) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 954858788178526254) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14295916691) (lf 138550008840236) (lf 14295916691) (lf 14295916691)) (node (lf 13503516619794991923246) (lf 138001057775664) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 118209782210711) (lf 954852741669879836) (lf 1107986671322202160) (lf 118209782210711)) (node (lf 106115288719541) (lf 6641602569237720039448) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401685) (lf 918834384642572342) (lf 5973401685) (lf 5973401685)) (node (lf 7852597305) (lf 1130537660177088582) (lf 7852597305) (lf 7852597305))) (node (node (lf 6509797401) (lf 1008901980485607470) (lf 9002902928456405270596) (lf 6509797401)) (node (lf 12819292335) (lf 810733700068573212) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 116561923440716) (lf 8389369885) (lf 8389369885)) (node (lf 3227943) (lf 8707800028486463782924) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 7674593210272011567118) (lf 1335431)) (node (lf 1026919682631049378) (lf 12215148598) (lf 1153056757691367492) (lf 1026919682631049378)) (node (lf 1663171) (lf 7896125283639350624284) (lf 1663171) (lf 1663171)) (node (lf 15101321375) (lf 130852286586990) (lf 15101321375) (lf 15101321375))) (node (node (lf 112710479093899) (lf 3195235) (lf 8707745990788493377558) (lf 112710479093899)) (node (lf 8707709974640019669132) (lf 711652313672171544) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 10603839518) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798631) (lf 1130494776941264932) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108525670547) (lf 734173610880778264) (lf 891803990382477350) (lf 117108525670547)) (node (lf 65424767508519) (lf 1135012668878323776) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 1008901980485697582) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 17181138992) (lf 7986913395) (lf 7986913395))) (node (node (lf 729113) (lf 86866250981406) (lf 140751447654448) (lf 729113)) (node (lf 2056381) (lf 7084369463003828371480) (lf 2056381) (lf 2056381)) (node (lf 123709622509721) (lf 918839882200711232) (lf 123709622509721) (lf 123709622509721)) (node (lf 9445872513900345000124) (lf 1130533264412213352) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 8781623034677966864398) (lf 10000375941)) (node (lf 3288653861) (lf 13087801408) (lf 1153049061244076102) (lf 3288653861)) (node (lf 1630279) (lf 7084324430306089467934) (lf 1630279) (lf 1630279)) (node (lf 1153045214564942032) (lf 1062934733606715404) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7527046286980775231620) (lf 3424633) (lf 1153056754604359702) (lf 7527046286980775231620)) (node (lf 1071961176664260774) (lf 85771571232796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854107422429315212) (lf 9297969755648862617644) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 1071946881670430756) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230220957885309060) (lf 954852741401444376) (lf 7969885243834116915238) (lf 7822230220957885309060)) (node (lf 135802102669463) (lf 1008922874427998292) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254343) (lf 7527136372163099492404) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576181) (lf 891820488761327684) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302683) (lf 1135014319085289502) (lf 7305793459875714990136) (lf 1302683)) (node (lf 8389140541) (lf 1134990677303214104) (lf 8389140541) (lf 8389140541)) (node (lf 1007699) (lf 12885540928) (lf 1007699) (lf 1007699)) (node (lf 3514795) (lf 140753998143606) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3440973) (lf 1107966880112836628) (lf 11208351879)) (node (lf 860217) (lf 1135019264605519939) (lf 1153056758496673872) (lf 860217)) (node (lf 48933703852103) (lf 810734799177547806) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892547) (lf 1044920335231418382) (lf 1892547) (lf 1892547))) (node (node (lf 783713206245908618) (lf 89620667826204) (lf 1107975676205858852) (lf 783713206245908618)) (node (lf 12148170899) (lf 1008893187614048286) (lf 12148170899) (lf 12148170899)) (node (lf 1513262256791076936) (lf 7896125292435443646508) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 139104127639757) (lf 1044926383417786406) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118207768879251) (lf 810737553593761820) (lf 9076861025044543668262) (lf 118207768879251)) (node (lf 466999) (lf 85772107743256) (lf 466999) (lf 466999)) (node (lf 135804116164759) (lf 8265096207105371308084) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805928259766) (lf 1107993270875504708) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 855771350710796430) (lf 954857684640227372) (lf 1153040264211398712) (lf 855771350710796430)) (node (lf 16980091037) (lf 7822131141761518780444) (lf 16980091037) (lf 16980091037)) (node (lf 1663131) (lf 963886874261880904) (lf 1663131) (lf 1663131)) (node (lf 3277079) (lf 936825693676109836) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13624254603) (lf 3408215) (lf 1153056754470141972) (lf 13624254603)) (node (lf 59926672416805) (lf 1135023667417153620) (lf 1153055660998295662) (lf 59926672416805)) (node (lf 13758980235) (lf 7896071241543333707806) (lf 13758980235) (lf 13758980235)) (node (lf 16443580645) (lf 1130531059751780372) (lf 16443580645) (lf 16443580645))) (node (node (lf 7748434236364146507923) (lf 112159850332227) (lf 9002947946860493013028) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 918833289694380084) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 819750794525327406) (lf 1744981) (lf 1744981)) (node (lf 16040960233) (lf 138001997414448) (lf 16040960233) (lf 16040960233))) (node (node (lf 7896026205551489900690) (lf 1008913529384468508) (lf 972885277557686320) (lf 7896026205551489900690)) (node (lf 864792845495992472) (lf 8264916047727113371672) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332287348761) (lf 1135007169977581622) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693418338862694456) (lf 1130522267685158992) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 303139) (lf 864790095440904244) (lf 8560226106682844512324) (lf 303139)) (node (lf 4362543153) (lf 7527091322972686172188) (lf 4362543153) (lf 4362543153)) (node (lf 15101304989) (lf 138552156323916) (lf 15101304989) (lf 15101304989)) (node (lf 3391789) (lf 1153049057351761932) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155653) (lf 3408175) (lf 6124994650483552600078) (lf 155653)) (node (lf 1466531) (lf 1008905279020490804) (lf 1153035866970128452) (lf 1466531)) (node (lf 1153027620231151800) (lf 7896071240443822080028) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14832738461) (lf 16912449614) (lf 14832738461) (lf 14832738461))) (node (node (lf 24740957888523) (lf 3391835) (lf 8707601875600417259542) (lf 24740957888523)) (node (lf 90673421238059478307651596) (lf 14362001475) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162629) (lf 10603790366) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676901) (lf 747682760361295894) (lf 15906676901) (lf 15906676901))) (node (node (lf 29139004497941) (lf 116561319952468) (lf 9002983975657512042532) (lf 29139004497941)) (node (lf 134702591025301) (lf 864791193677463606) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 864786791201767470) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248936145) (lf 127553751547952) (lf 17248936145) (lf 17248936145))) (node (node (lf 1677910037) (lf 10469531676) (lf 936857579513495600) (lf 1677910037)) (node (lf 105565532881048) (lf 8264925054926368129048) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510288981) (lf 963870381587415094) (lf 6510288981) (lf 6510288981)) (node (lf 2056427) (lf 1071971070926241872) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335443) (lf 3522871) (lf 972855590743572494) (lf 1335443)) (node (lf 3691372583) (lf 918841539252813888) (lf 9002947965552190685254) (lf 3691372583)) (node (lf 97926090784102505085681668) (lf 7896161312436369653788) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510288977) (lf 698140415009931276) (lf 6510288977) (lf 6510288977))) (node (node (lf 95118293082253) (lf 3195245) (lf 7969930271034297679894) (lf 95118293082253)) (node (lf 61026184060967) (lf 83572547977240) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 8265105202209998159902) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257831) (lf 1130504672546062372) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108257235077) (lf 783715955561054232) (lf 1107976775717486630) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 117657408553032) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771093) (lf 8265105211006091182126) (lf 134704738771093) (lf 134704738771093)) (node (lf 16309182643) (lf 1130512370469748792) (lf 16309182643) (lf 16309182643))) (node (node (lf 119309428007061) (lf 86866653634590) (lf 1108004263508508720) (lf 119309428007061)) (node (lf 1466539) (lf 7896071238244798824472) (lf 1466539) (lf 1466539)) (node (lf 119311374647448) (lf 1135012667535720512) (lf 119311374647448) (lf 119311374647448)) (node (lf 141304224555201) (lf 1130538761970434152) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 9076897040647423164430) (lf 13221798021)) (node (lf 7046832167) (lf 117660831105096) (lf 8560262142076933308496) (lf 7046832167)) (node (lf 98531217821732469624815622) (lf 8264916051025648255006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827427) (lf 698139315632504846) (lf 827427) (lf 827427))) (node (node (lf 9961448981879698046982) (lf 3375485) (lf 8560036937906308562980) (lf 9961448981879698046982)) (node (lf 3288719405) (lf 1134992877669023772) (lf 3288719405) (lf 3288719405)) (node (lf 61028197523471) (lf 7527136367765052981292) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943787) (lf 140754334023716) (lf 16040943787) (lf 16040943787))) (node (node (lf 47830836387863) (lf 1134990677303123992) (lf 9076734924254977064998) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 15033565280) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103366625961301253300994070) (lf 918833285130944564) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134705544077493) (lf 972885277557686299) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 33537050976269) (lf 878297596391964716) (lf 7674737348549831868472) (lf 33537050976269)) (node (lf 8389107757) (lf 116558433779736) (lf 8389107757) (lf 8389107757)) (node (lf 1810635) (lf 8265105220901695832128) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 675616913140924428) (lf 3326217) (lf 3326217)))) (node (node (node (lf 891803995751956615) (lf 3457359) (lf 1153030366190682132) (lf 891803995751956615)) (node (lf 15772000427) (lf 117653516173379) (lf 8781713147352444665944) (lf 15772000427)) (node (lf 57729796874309) (lf 8264952079822667284510) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990851) (lf 140754333843470) (lf 1990851) (lf 1990851))) (node (node (lf 114358941237388) (lf 107212988088350) (lf 7305793448880598712356) (lf 114358941237388)) (node (lf 1482805) (lf 918828891647868972) (lf 1482805) (lf 1482805)) (node (lf 15101206673) (lf 7896161321232462676012) (lf 15101206673) (lf 15101206673)) (node (lf 15906480301) (lf 1130534359494672422) (lf 15906480301) (lf 15906480301))) (node (node (lf 118207768879239) (lf 878307490923020316) (lf 882806686598234160) (lf 118207768879239)) (node (lf 3825639449) (lf 7526983234382605828120) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571222) (lf 9298167918430513791028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913385) (lf 1130517868967493702) (lf 7986913385) (lf 7986913385))) (node (node (lf 2080612377) (lf 1135001675037114412) (lf 9076897063737167347768) (lf 2080612377)) (node (lf 4362592287) (lf 7527046286976412385308) (lf 4362592287) (lf 4362592287)) (node (lf 8389402717) (lf 14362001480) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 140746883989516) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3326257) (lf 9002686725987477143566) (lf 1106053)) (node (lf 29140078338053) (lf 12080930868) (lf 9076770969544670511172) (lf 29140078338053)) (node (lf 140750441906360) (lf 918820090991411228) (lf 140750441906360) (lf 140750441906360)) (node (lf 6510338135) (lf 123159530176596) (lf 6510338135) (lf 6510338135))) (node (node (lf 9887797112474035109892) (lf 3375457) (lf 8781397859094644441110) (lf 9887797112474035109892)) (node (lf 130303739125901) (lf 15033172003) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947140) (lf 8265060166213724373022) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9003074085041038983332) (lf 882787998591647766) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 46732801187861) (lf 138548129792067) (lf 9076843009546522525732) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 1008906381753581622) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974708232082422267924) (lf 95662746697774) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17248886993) (lf 130852286480432) (lf 17248886993) (lf 17248886993))) (node (node (lf 3825410071) (lf 878296495940796446) (lf 1107994367903711280) (lf 3825410071)) (node (lf 417835) (lf 810731500642664472) (lf 417835) (lf 417835)) (node (lf 5973385241) (lf 8265096208204882935862) (lf 5973385241) (lf 5973385241)) (node (lf 14020088513050675216444) (lf 1107999865797787728) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 106501) (lf 3473723) (lf 8560117990604973473806) (lf 106501)) (node (lf 127005875364007) (lf 1008911880586788928) (lf 8707836089169320017990) (lf 127005875364007)) (node (lf 117111747289221) (lf 8265105201110486532124) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890961617) (lf 137998104920076) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 112710479093893) (lf 3244399) (lf 8707836062781040951318) (lf 112710479093893)) (node (lf 91277957943850287122169894) (lf 1008889889079164952) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 123155906297886) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781959) (lf 1130512369127571492) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136348821) (lf 864774695835664408) (lf 8560118003799113007142) (lf 117110136348821)) (node (lf 101717107957927) (lf 954875280852942924) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 123156980039726) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852679221) (lf 1044936279022436408) (lf 7852679221) (lf 7852679221))) (node (node (lf 118759605084310) (lf 954870333990141982) (lf 1108013059601662000) (lf 118759605084310)) (node (lf 2056363) (lf 963853888912949272) (lf 2056363) (lf 2056363)) (node (lf 761939) (lf 7896125303430559924288) (lf 761939) (lf 761939)) (node (lf 3195139) (lf 140754334613612) (lf 3195139) (lf 3195139)))) (node (node (node (lf 188423) (lf 3211591) (lf 6789140490831622602772) (lf 188423)) (node (lf 401445) (lf 1597512) (lf 8707908152260916215888) (lf 401445)) (node (lf 126457193447558) (lf 7527055295275178770462) (lf 126457193447558) (lf 126457193447558)) (node (lf 1892581) (lf 137998239137806) (lf 1892581) (lf 1892581))) (node (node (lf 87420906365063) (lf 3473789) (lf 828752495148138532) (lf 87420906365063)) (node (lf 1369129474381430828) (lf 810734804009386014) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1712209) (lf 8265006130714777223212) (lf 1712209) (lf 1712209)) (node (lf 68726792478765) (lf 882796796832153638) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 47832447049751) (lf 13087473688) (lf 9002983976757023670310) (lf 47832447049751)) (node (lf 35737953558581) (lf 6641530511643681980440) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748119) (lf 1135006070465953844) (lf 119311441748119) (lf 119311441748119)) (node (lf 1103514964915290292) (lf 1044942876092203076) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 990878240020267148) (lf 864785690951942188) (lf 8560226100085774745656) (lf 990878240020267148)) (node (lf 12953559197) (lf 6346391615862070296604) (lf 12953559197) (lf 12953559197)) (node (lf 1827019) (lf 123158187999296) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 7305649320498383061004) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188989885655072772) (lf 3375445) (lf 9002983966861419020308) (lf 1188989885655072772)) (node (lf 1417261) (lf 639043) (lf 1153055659521900632) (lf 1417261)) (node (lf 7047028805) (lf 819741998432305182) (lf 7047028805) (lf 7047028805)) (node (lf 7047258181) (lf 85222083657748) (lf 7047258181) (lf 7047258181))) (node (node (lf 13959831692) (lf 105564056191040) (lf 8560181053094384680996) (lf 13959831692)) (node (lf 93091568025198314593337380) (lf 864786795630952494) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7718215763) (lf 117659287601196) (lf 7718215763) (lf 7718215763)) (node (lf 1957999) (lf 140748629696550) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 918841536836894748) (lf 1044936275599491120) (lf 118209782145171)) (node (lf 532537) (lf 8264852997332330070040) (lf 532537) (lf 532537)) (node (lf 1777753) (lf 864791189248278582) (lf 1777753) (lf 1777753)) (node (lf 7986815033) (lf 1130533262130511942) (lf 7986815033) (lf 7986815033))) (node (node (lf 6509813785) (lf 13087637548) (lf 7969885260326791331908) (lf 6509813785)) (node (lf 12953575607) (lf 7084333436405832597532) (lf 12953575607) (lf 12953575607)) (node (lf 6241820701) (lf 1008918473160114252) (lf 6241820701) (lf 6241820701)) (node (lf 3244321) (lf 1153029266142167052) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 8781388847497343172622) (lf 1597573)) (node (lf 125906229502117) (lf 918834384642531382) (lf 1153049061109858372) (lf 125906229502117)) (node (lf 680003) (lf 1134992876326420508) (lf 680003) (lf 680003)) (node (lf 6376054815) (lf 138552827412566) (lf 6376054815) (lf 6376054815))) (node (node (lf 95117487743115) (lf 3514795) (lf 1107967979624464406) (lf 95117487743115)) (node (lf 1062952877763674276) (lf 16912449603) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939107644646129676) (lf 963857187447881758) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986864231) (lf 1071941933532561430) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516071190675) (lf 1597584) (lf 1153055656032239652) (lf 99516071190675)) (node (lf 1499191) (lf 105562780581952) (lf 1499191) (lf 1499191)) (node (lf 134704738771155) (lf 7896125293534955274286) (lf 134704738771155) (lf 134704738771155)) (node (lf 140753462165712) (lf 135250333057072) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 3825410069) (lf 864780749256523806) (lf 1062963868517138480) (lf 3825410069)) (node (lf 1548467) (lf 8264952076524132401176) (lf 1548467) (lf 1548467)) (node (lf 5973286937) (lf 117659958689846) (lf 5973286937) (lf 5973286937)) (node (lf 139104127525053) (lf 1130531064315183192) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 8707800029585975410702) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1135014321366990912) (lf 8707908146763358076998) (lf 1035923583015338118)) (node (lf 1026932878448541828) (lf 138548935098396) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9445746397716005191888) (lf 936833944040112140) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7526974222789667537028) (lf 3252619) (lf 9003056025554968707094) (lf 7526974222789667537028)) (node (lf 131403384971407) (lf 774704907478728732) (lf 131403384971407) (lf 131403384971407)) (node (lf 8117504253868195217548) (lf 8264925065921484406828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908841) (lf 1130531060825522212) (lf 1908841) (lf 1908841))) (node (node (lf 7822230220957885309074) (lf 918817891968114712) (lf 8707745999584586399782) (lf 7822230220957885309074)) (node (lf 135802505339063) (lf 123154966773838) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 8264961099116549947444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852433461) (lf 1130534360702631992) (lf 7852433461) (lf 7852433461))) (node (node (lf 253979) (lf 1134993975837745182) (lf 1108019656671526960) (lf 253979)) (node (lf 4362575925) (lf 9298077831044803428376) (lf 4362575925) (lf 4362575925)) (node (lf 778323) (lf 963875879145553984) (lf 778323) (lf 778323)) (node (lf 3350935) (lf 1130538762775740532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3342663) (lf 9002758786880050085908) (lf 2617434119)) (node (lf 860197) (lf 963882483530252364) (lf 9003074071839315427408) (lf 860197)) (node (lf 48933166964805) (lf 95668115193886) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876131) (lf 1130511268139532302) (lf 1876131) (lf 1876131))) (node (node (lf 96217938911367) (lf 116561319460899) (lf 972867685371478052) (lf 96217938911367)) (node (lf 7717953587) (lf 918821195066474526) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395977) (lf 963864884029227052) (lf 53331750395977) (lf 53331750395977)) (node (lf 13429720636300764741676) (lf 936839992360697894) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 84023517546408279848181766) (lf 878296495806578716) (lf 9003056034351061729318) (lf 84023517546408279848181766)) (node (lf 4362543159) (lf 7526974227183351070744) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415255) (lf 112162266251316) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805995245751) (lf 1071964473856475204) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1302559) (lf 918828892922937388) (lf 8560262128882793775160) (lf 1302559)) (node (lf 16980091061) (lf 711654507863588892) (lf 16980091061) (lf 16980091061)) (node (lf 2056403) (lf 1008918473160097864) (lf 2056403) (lf 2056403)) (node (lf 3244303) (lf 747674507178983436) (lf 3244303) (lf 3244303)))) (node (node (node (lf 80396297311661228071944203) (lf 3490133) (lf 1153051256911921172) (lf 80396297311661228071944203)) (node (lf 24741897609229) (lf 1008922877850550356) (lf 9076897090125446414440) (lf 24741897609229)) (node (lf 5302231115) (lf 7527136360068471586846) (lf 5302231115) (lf 5302231115)) (node (lf 7852564549) (lf 936833944576983060) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161191059) (lf 10939924552) (lf 7969930278730879074340) (lf 14161191059)) (node (lf 101716973740197) (lf 1008901983707070510) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 810743595270570030) (lf 16309215443) (lf 16309215443)) (node (lf 16040943791) (lf 107762541953072) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782145159) (lf 954848888547205148) (lf 140749836845104) (lf 118209782145159)) (node (lf 101717107974297) (lf 7527046284777389129752) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106603545) (lf 954863182198407222) (lf 48934106603545) (lf 48934106603545)) (node (lf 7852466233) (lf 1130538759688732742) (lf 7852466233) (lf 7852466233))) (node (node (lf 6510092317) (lf 11678277678) (lf 9076689904751377694788) (lf 6510092317)) (node (lf 12819292319) (lf 8264952078723155656732) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 8265105227498765598796) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 8707836057283482812428) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 7969741115451901263886) (lf 1597575)) (node (lf 1026915284114751620) (lf 12214362166) (lf 7969930297422576746566) (lf 1026915284114751620)) (node (lf 1728707) (lf 8265060165114212745244) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 698136016963354636) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552835723) (lf 3228003) (lf 9002893895968383074326) (lf 112711552835723)) (node (lf 1062952877763625100) (lf 774702708455473176) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871749) (lf 7896161313535881281566) (lf 130305886871749) (lf 130305886871749)) (node (lf 6912794663) (lf 90170355744804) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321931657349) (lf 711652308504789016) (lf 936839987327270950) (lf 86321931657349)) (node (lf 65424767508503) (lf 12886081600) (lf 65424767508503) (lf 65424767508503)) (node (lf 134705007239381) (lf 11677581358) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577896691) (lf 17181925424) (lf 16577896691) (lf 16577896691))) (node (node (lf 5973155865) (lf 107212987498526) (lf 1044953867785797680) (lf 5973155865)) (node (lf 1564851) (lf 819738700300075032) (lf 1564851) (lf 1564851)) (node (lf 123709622493337) (lf 105558351347776) (lf 123709622493337) (lf 123709622493337)) (node (lf 9445872513899808129212) (lf 1071984265065775208) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 9076770939857856561166) (lf 11074117765)) (node (lf 319525) (lf 112155286896675) (lf 1153051260267364422) (lf 319525)) (node (lf 47834058006599) (lf 7527046288075924013086) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153045214564909264) (lf 1071941932861472780) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 7527046286980976582788) (lf 3449251) (lf 747687701318516772) (lf 7527046286980976582788)) (node (lf 1071952929991475342) (lf 918820095554846748) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854109071898083468) (lf 98967589650476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960235) (lf 1130534359360454692) (lf 16040960235) (lf 16040960235))) (node (node (lf 1237015) (lf 954870333587488792) (lf 7969930279830390702118) (lf 1237015)) (node (lf 135801968320663) (lf 1135023663994601556) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 7822284277342989189172) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706483601589) (lf 891820486613844036) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269907) (lf 10940039198) (lf 7674728341350577111096) (lf 1269907)) (node (lf 4094074925) (lf 10201186328) (lf 4094074925) (lf 4094074925)) (node (lf 679963) (lf 7896161332227578953792) (lf 679963) (lf 679963)) (node (lf 3547567) (lf 6051171644292049518604) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3457357) (lf 7969822183543728963604) (lf 13355835527)) (node (lf 1400875) (lf 1135019269370642508) (lf 8707908156658962727000) (lf 1400875)) (node (lf 5436416071) (lf 7527082316872943042590) (lf 5436416071) (lf 5436416071)) (node (lf 1892515) (lf 1130531059349127182) (lf 1892515) (lf 1892515))) (node (node (lf 783713206245908614) (lf 85771571191836) (lf 140748494602276) (lf 783713206245908614)) (node (lf 16308936883) (lf 1134993977180651550) (lf 16308936883) (lf 16308936883)) (node (lf 1513262256791060552) (lf 8265060173910305767468) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16980484325) (lf 1130531060959739942) (lf 16980484325) (lf 16980484325))) (node (node (lf 87421443301511) (lf 878300893853155356) (lf 1153052357631524902) (lf 87421443301511)) (node (lf 3825655833) (lf 6346391613663047041048) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068487) (lf 116560312827956) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805928128694) (lf 1130538759554515012) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 999886538786652302) (lf 954870334929666092) (lf 9003056044246666379320) (lf 999886538786652302)) (node (lf 9298023808193998979228) (lf 7895918118056491204636) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9224371956932425629850) (lf 1008922871206674504) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 972854491231944716) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11476787339) (lf 3424599) (lf 6125057705276382412822) (lf 11476787339)) (node (lf 59926672416781) (lf 14228414548) (lf 1153056760509939822) (lf 59926672416781)) (node (lf 1053954476615417994) (lf 8265006123018195828766) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638241477) (lf 1071941933398343700) (lf 15638241477) (lf 15638241477))) (node (node (lf 1220629) (lf 112163273441356) (lf 9076734923155465437220) (lf 1220629)) (node (lf 103916265447573) (lf 98965710815284) (lf 103916265447573) (lf 103916265447573)) (node (lf 46734814781461) (lf 7896026214343152943150) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248936173) (lf 114359611818032) (lf 17248936173) (lf 17248936173))) (node (node (lf 7896026202252887867526) (lf 1134992876326379548) (lf 1044942872669356080) (lf 7896026202252887867526)) (node (lf 105565532897460) (lf 9297933715856727310360) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973401673) (lf 12214403126) (lf 5973401673) (lf 5973401673)) (node (lf 1693417238545760312) (lf 1044949473161969744) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 319523) (lf 864790088998453300) (lf 8707800059272789360708) (lf 319523)) (node (lf 11806208975238779568176) (lf 819740899323330588) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14832804045) (lf 14227767374) (lf 14832804045) (lf 14832804045)) (node (lf 3440941) (lf 9003074034455920082956) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 675618012652552206) (lf 90119)) (node (lf 1351717) (lf 1135006073083625524) (lf 8560262135479863541828) (lf 1351717)) (node (lf 1153027620231151800) (lf 8265006121918684200988) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16980353181) (lf 9298122900026426048596) (lf 16980353181) (lf 16980353181))) (node (node (lf 42334217674763) (lf 3440987) (lf 9002749780780306956310) (lf 42334217674763)) (node (lf 90673421238057828838834188) (lf 14362894422) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 918821190637289502) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443547845) (lf 85222217875478) (lf 16443547845) (lf 16443547845))) (node (node (lf 46731190542357) (lf 123154966773795) (lf 9076770951952484466724) (lf 46731190542357)) (node (lf 134702322458773) (lf 100065222393910) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 7822284274044454305838) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248919785) (lf 138004279394352) (lf 17248919785) (lf 17248919785))) (node (node (lf 1677910037) (lf 13087506460) (lf 972886377069330480) (lf 1677910037)) (node (lf 499739) (lf 95667712540696) (lf 499739) (lf 499739)) (node (lf 53332287332377) (lf 1008906378532208694) (lf 53332287332377) (lf 53332287332377)) (node (lf 2072701) (lf 1130534362313244752) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3359035) (lf 1044913185855242254) (lf 1597587)) (node (lf 3154436103) (lf 107215269249088) (lf 9076734941847163109446) (lf 3154436103)) (node (lf 97926681079912863791333380) (lf 8265096193911231774748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 738675560435449868) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112710479126669) (lf 3244397) (lf 8707800033984021921814) (lf 112710479126669)) (node (lf 61026184060943) (lf 918817896531591192) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724033677) (lf 9298122870339612098590) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577847527) (lf 882795697320525860) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136316053) (lf 810737553325326360) (lf 140748628820006) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 123154966773832) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206597) (lf 9298122879135705120814) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056519836713138) (lf 936849887965347896) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101165338640532) (lf 107212987547678) (lf 140751984590896) (lf 101165338640532)) (node (lf 1466523) (lf 8265006119719660945432) (lf 1466523) (lf 1466523)) (node (lf 123159866687640) (lf 12885491776) (lf 123159866687640) (lf 123159866687640)) (node (lf 17248821441) (lf 140754334580840) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 882795696851353733) (lf 3293509) (lf 6789077440436839301140) (lf 882795696851353733)) (node (lf 466983) (lf 123158389325896) (lf 8707836094666878156880) (lf 466983)) (node (lf 127008023044231) (lf 9297933719155262193694) (lf 127008023044231) (lf 127008023044231)) (node (lf 876647) (lf 738675560569667598) (lf 876647) (lf 876647))) (node (node (lf 9961593105863866925062) (lf 3391869) (lf 9002758795676143108132) (lf 9961593105863866925062)) (node (lf 35737416622125) (lf 10470162460) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644900102929465414) (lf 864785691690139692) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 91269867372582) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47832447000599) (lf 1135014318682636312) (lf 8560262118987189125158) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 16912613500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 954862082686779444) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980628) (lf 972885282054144068) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85837127663780156267462668) (lf 810742501865848876) (lf 8560181064089500958776) (lf 85837127663780156267462668)) (node (lf 8389107741) (lf 117657945423896) (lf 8389107741) (lf 8389107741)) (node (lf 2056413) (lf 9298122889031309770816) (lf 2056413) (lf 2056413)) (node (lf 3358987) (lf 6125057699778824273932) (lf 3358987) (lf 3358987)))) (node (node (node (lf 4899151879) (lf 3178833) (lf 8707800032884510294036) (lf 4899151879)) (node (lf 11745452171) (lf 123151745400899) (lf 1153051261475323992) (lf 11745452171)) (node (lf 5436416069) (lf 9297969747952281223198) (lf 5436416069) (lf 5436416069)) (node (lf 1990819) (lf 698140415546802196) (lf 1990819) (lf 1990819))) (node (node (lf 114358941237388) (lf 94567664214060) (lf 7674728330355460833316) (lf 114358941237388)) (node (lf 29140480991253) (lf 954857688666898476) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159329734800) (lf 8265096202707324796972) (lf 123159329734800) (lf 123159329734800)) (node (lf 139104127590573) (lf 1098969578946330662) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782161559) (lf 85766739353628) (lf 891813885987192880) (lf 118209782161559)) (node (lf 466997) (lf 711652309242986520) (lf 466997) (lf 466997)) (node (lf 9076770979996205891734) (lf 123157382692916) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913369) (lf 1044943975603830854) (lf 7986913369) (lf 7986913369))) (node (node (lf 4362330141) (lf 1135001672419401772) (lf 1153055657374416952) (lf 4362330141)) (node (lf 4228309039) (lf 7895981168451274506268) (lf 4228309039) (lf 4228309039)) (node (lf 6510321693) (lf 1135030259721961544) (lf 6510321693) (lf 6510321693)) (node (lf 3408159) (lf 8707691942095406694412) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 1153003977508569102) (lf 1138821)) (node (lf 55528894341157) (lf 12080144436) (lf 1153040265016705092) (lf 55528894341157)) (node (lf 565315) (lf 954848888547246108) (lf 565315) (lf 565315)) (node (lf 6510338127) (lf 138552693194836) (lf 6510338127) (lf 6510338127))) (node (node (lf 9887797121270128132100) (lf 3408225) (lf 828744798566744086) (lf 9887797121270128132100)) (node (lf 103915460010125) (lf 15033172035) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 9298077834343338311710) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1892455) (lf 891797948437413910) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840616371656237074) (lf 138551552508028) (lf 1153049058962374692) (lf 83418980840616371656237074)) (node (lf 9002839869819446395028) (lf 12214992950) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726246480931749908) (lf 963865983540854830) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140753462198504) (lf 138004682096688) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 5972893719) (lf 810737553727979550) (lf 140750776483888) (lf 5972893719)) (node (lf 1007667) (lf 7527082313574408159256) (lf 1007667) (lf 1007667)) (node (lf 6510288969) (lf 116560447045686) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050138345532) (lf 1130538760359821392) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 172037) (lf 3506491) (lf 7674737325460087685134) (lf 172037)) (node (lf 127005338427527) (lf 1008911876090257472) (lf 8781623065464292442182) (lf 127005338427527)) (node (lf 125908377182341) (lf 9298122869240100470812) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345474265) (lf 828747552983023628) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 112711552835717) (lf 3285391) (lf 9002983967960930648086) (lf 112711552835717)) (node (lf 91277957943850287122169870) (lf 1134990678645768216) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 138549069316126) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781927) (lf 936838892849070116) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136283269) (lf 878307490654584856) (lf 9002839861568947552294) (lf 117110136283269)) (node (lf 101717107957911) (lf 1135019265948090444) (lf 101717107957911) (lf 101717107957911)) (node (lf 8117540287063797563540) (lf 138550143057966) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566549) (lf 1130531062167699512) (lf 8389566549) (lf 8389566549))) (node (node (lf 118759605084308) (lf 1008895937332641822) (lf 140753058463792) (lf 118759605084308)) (node (lf 2056347) (lf 1008889885857742872) (lf 2056347) (lf 2056347)) (node (lf 761931) (lf 8265060184905422045248) (lf 761931) (lf 761931)) (node (lf 3219847) (lf 1099009161364930670) (lf 3219847) (lf 3219847)))) (node (node (node (lf 319495) (lf 3227975) (lf 7674584206371291693076) (lf 319495)) (node (lf 7046832165) (lf 112163272900684) (lf 9003056057440805912656) (lf 7046832165)) (node (lf 1035945575395639430) (lf 783713201815928862) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925349) (lf 828747553117241358) (lf 1925349) (lf 1925349))) (node (node (lf 96216999387271) (lf 3506557) (lf 882795691481890852) (lf 96216999387271)) (node (lf 1466419) (lf 819742003264143390) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 105564659515436) (lf 44535523156041) (lf 44535523156041)) (node (lf 59930564993069) (lf 1130511269750145062) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 84022336846697872777953286) (lf 734173611149213724) (lf 9076770953051996094502) (lf 84022336846697872777953286)) (node (lf 3825655861) (lf 6715317487938654404632) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881991) (lf 12080185396) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041811574325428) (lf 1130531062973005892) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 990895282651873428) (lf 878307491996762156) (lf 9002947957855609290808) (lf 990895282651873428)) (node (lf 16980123837) (lf 6420178592157042720796) (lf 16980123837) (lf 16980123837)) (node (lf 2056415) (lf 138551351017536) (lf 2056415) (lf 2056415)) (node (lf 3260685) (lf 7969732107153134878732) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1006739467) (lf 3391829) (lf 8707908119275567382548) (lf 1006739467)) (node (lf 26941055131685) (lf 1597518) (lf 1153056759033544792) (lf 26941055131685)) (node (lf 5973352521) (lf 7822239229252087496734) (lf 5973352521) (lf 5973352521)) (node (lf 7852630117) (lf 828747553519894548) (lf 7852630117) (lf 7852630117))) (node (node (lf 1543675923) (lf 105562780491840) (lf 8707755005684329529380) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 95667175882798) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 9298167914032467279916) (lf 14430150867) (lf 14430150867)) (node (lf 61030076637231) (lf 140754334040102) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 100615985488007) (lf 85767142006812) (lf 1062950674377408560) (lf 100615985488007)) (node (lf 4362543129) (lf 9297870665461944008728) (lf 4362543129) (lf 4362543129)) (node (lf 53332287348821) (lf 8265006136212335362102) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986683961) (lf 1130534361642156102) (lf 7986683961) (lf 7986683961))) (node (node (lf 6510092319) (lf 864786796906020910) (lf 8560181070686570725444) (lf 6510092319)) (node (lf 12953575599) (lf 95667980976156) (lf 12953575599) (lf 12953575599)) (node (lf 8389369933) (lf 13690847308) (lf 8389369933) (lf 8389369933)) (node (lf 3326245) (lf 8707754992490189996044) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3473717) (lf 1153011674090078222) (lf 1138823)) (node (lf 125906229436549) (lf 954863182198366262) (lf 1153051260133146692) (lf 125906229436549)) (node (lf 1614019) (lf 10469572636) (lf 1614019) (lf 1614019)) (node (lf 6375989279) (lf 138553498501216) (lf 6375989279) (lf 6375989279))) (node (node (lf 112709673787531) (lf 3539297) (lf 7305793441184017317910) (lf 112709673787531)) (node (lf 1062944631225090188) (lf 16913031292) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114897932) (lf 1008893184392675358) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927751) (lf 1130534358420930582) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108257235091) (lf 734172511369134104) (lf 828753594659766310) (lf 117108257235091)) (node (lf 31339772796951) (lf 954868683783176256) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311307530389) (lf 112161863598126) (lf 119311307530389) (lf 119311307530389)) (node (lf 140753327947984) (lf 135248185573424) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 5972893717) (lf 864777994370547742) (lf 1098992666072973360) (lf 5972893717)) (node (lf 1548459) (lf 9297969744653746339864) (lf 1548459) (lf 1548459)) (node (lf 123709622509781) (lf 123157516910646) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445872513900345131228) (lf 1130533263338471512) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 9076734911060837531662) (lf 4630683653)) (node (lf 1035927981061849222) (lf 12886237248) (lf 9003056051943247773766) (lf 1035927981061849222)) (node (lf 1026937276495052932) (lf 6420241643651337650206) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1013431976714764496) (lf 1044920335097200652) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7527046280383705464964) (lf 3375481) (lf 1153049058022850582) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 810733704497758236) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 810742495758942252) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 860233) (lf 1062939682415673380) (lf 860233) (lf 860233))) (node (node (lf 7822230218758660702340) (lf 918841536568459288) (lf 1153029267886997542) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 138548129792078) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834291348) (lf 100067638165556) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727329169461) (lf 1098979471933243419) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 221195) (lf 1134996726899245086) (lf 140753863868464) (lf 221195)) (node (lf 4362575917) (lf 112160387203096) (lf 4362575917) (lf 4362575917)) (node (lf 778315) (lf 1008911876090347584) (lf 778315) (lf 778315)) (node (lf 3449251) (lf 140753863868443) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4765048839) (lf 3375437) (lf 1062930883168043028) (lf 4765048839)) (node (lf 466993) (lf 1008918473160097859) (lf 1153051260938453072) (lf 466993)) (node (lf 57729259987013) (lf 6715425577628246376478) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925351) (lf 936833944174329870) (lf 1925351) (lf 1925351))) (node (node (lf 711647915559436422) (lf 89620399390744) (lf 1044925280483147812) (lf 711647915559436422)) (node (lf 92487031301390908245950482) (lf 86871082909726) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396644407632502292552) (lf 11543314476) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16980484331) (lf 1130517866820010022) (lf 16980484331) (lf 16980484331))) (node (node (lf 87421443301523) (lf 783715955829489692) (lf 9076843010646034153510) (lf 87421443301523)) (node (lf 35737953558553) (lf 7895909108658213191704) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164807) (lf 1008905279020580916) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805189939383) (lf 1130534361507938372) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 2080563215) (lf 918841537910636588) (lf 9002983986652628320312) (lf 2080563215)) (node (lf 12684992669) (lf 7526983236581629083676) (lf 12684992669) (lf 12684992669)) (node (lf 1728667) (lf 13690830920) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 8560036924712169029644) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597722763) (lf 3539285) (lf 1153052356423565332) (lf 9597722763)) (node (lf 59926403964965) (lf 1135023665269669972) (lf 1153055660595642472) (lf 59926403964965)) (node (lf 5167996939) (lf 864777995108745246) (lf 5167996939) (lf 5167996939)) (node (lf 6778560549) (lf 1130517865612050452) (lf 6778560549) (lf 6778560549))) (node (node (lf 12013723795) (lf 9664266307) (lf 8560226089090658467876) (lf 12013723795)) (node (lf 101716973740181) (lf 11678122030) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 8264952088618760306734) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 138001863180336) (lf 16040911023) (lf 16040911023))) (node (node (lf 6715326495144419672198) (lf 954870333855924252) (lf 891820483057057840) (lf 6715326495144419672198)) (node (lf 106115288719513) (lf 774702704026288152) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287348809) (lf 963870381587365942) (lf 53332287348809) (lf 53332287348809)) (node (lf 7047159865) (lf 140750777180230) (lf 7047159865) (lf 7047159865))) (node (node (lf 6510092313) (lf 11677491246) (lf 1153030369411907652) (lf 6510092313)) (node (lf 12819226783) (lf 98966515908636) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 117661435084876) (lf 15101305037) (lf 15101305037)) (node (lf 3326247) (lf 9002983962463372509196) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 8560036925811680657422) (lf 1204363)) (node (lf 1026919682161262724) (lf 13087719478) (lf 8560226107782356140102) (lf 1026919682161262724)) (node (lf 1613893) (lf 112160655638556) (lf 1613893) (lf 1613893)) (node (lf 123160269340830) (lf 1130481581190922252) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 86321394720901) (lf 3309923) (lf 7674737329858134196246) (lf 86321394720901)) (node (lf 1433647) (lf 783709907710230552) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 8265096195010743402526) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040927463) (lf 90168208261156) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339658901) (lf 878288798956634136) (lf 972868784883105830) (lf 99516339658901)) (node (lf 65424633258007) (lf 112159850332232) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510599237781) (lf 7896161322331974303790) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443662547) (lf 882806692436803640) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715094462613) (lf 918823944785068062) (lf 1062968266563715120) (lf 101715094462613)) (node (lf 1564843) (lf 8264961083723387158552) (lf 1564843) (lf 1564843)) (node (lf 123159866687700) (lf 954868679756546112) (lf 123159866687700) (lf 123159866687700)) (node (lf 9335178535360133824700) (lf 1130534363923857512) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 1153040261392826382) (lf 13221601413)) (node (lf 7046750245) (lf 112163272884296) (lf 9076897071433748742214) (lf 7046750245)) (node (lf 43435608825863) (lf 774706002561171486) (lf 43435608825863) (lf 43435608825863)) (node (lf 1153045214430691536) (lf 1130534357749841932) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1171471) (lf 3539321) (lf 6789149506826970382372) (lf 1171471)) (node (lf 1071961176664260750) (lf 85771571281948) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028331806791) (lf 819749695013699628) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726091) (lf 1098968477287219236) (lf 15906726091) (lf 15906726091))) (node (node (lf 17044108140563) (lf 963877532842246168) (lf 8560226090190170095654) (lf 17044108140563)) (node (lf 7010591510958326464662) (lf 14228258900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254295) (lf 8265006135112823734324) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461525) (lf 1130512371275055172) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269899) (lf 10603749406) (lf 8560172056890246201400) (lf 1269899)) (node (lf 4094074909) (lf 7896161310237346398232) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608356753915930) (lf 8265096213702441074752) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178761) (lf 639588116121894924) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3490125) (lf 9002839851673342902292) (lf 11208417415)) (node (lf 3154485291) (lf 13690830915) (lf 9003056061838852423768) (lf 3154485291)) (node (lf 57730333745223) (lf 810734799580200990) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990891) (lf 1071941932995690510) (lf 1990891) (lf 1990891))) (node (node (lf 783713206178758790) (lf 107212853870620) (lf 7674674287159932289060) (lf 783713206178758790)) (node (lf 12282388627) (lf 10604380190) (lf 12282388627) (lf 12282388627)) (node (lf 15101206733) (lf 112161729380396) (lf 15101206733) (lf 15101206733)) (node (lf 15906676909) (lf 1062940781927301158) (lf 15906676909) (lf 15906676909))) (node (node (lf 100615985504407) (lf 878301993364799516) (lf 9076897053841562697766) (lf 100615985504407)) (node (lf 4362543157) (lf 6641539518842936737816) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 8265105214304626065460) (lf 135804116066455) (lf 135804116066455)) (node (lf 1112522164304265398) (lf 140750642962500) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999903581552459926) (lf 963877534184423468) (lf 9076843020541638803512) (lf 999903581552459926)) (node (lf 1564735) (lf 8264852999531353325596) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1135023662652096584) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 1044912086343614476) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13624270987) (lf 3473751) (lf 738672805482364950) (lf 13624270987)) (node (lf 59926403915789) (lf 14227767363) (lf 1153056760912593012) (lf 59926403915789)) (node (lf 1679437) (lf 9298023791147809767454) (lf 1679437) (lf 1679437)) (node (lf 15638241445) (lf 1098963531162615828) (lf 15638241445) (lf 15638241445))) (node (node (lf 29139004465171) (lf 9664315459) (lf 1153035864822644772) (lf 29139004465171)) (node (lf 134702859493557) (lf 954862086713409588) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327403610181) (lf 8264961095818015064110) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040960209) (lf 138002668585008) (lf 16040960209) (lf 16040960209))) (node (node (lf 7896026205551489900678) (lf 1135014318951071772) (lf 1098986069003108400) (lf 7896026205551489900678)) (node (lf 864792845495992472) (lf 94568200896536) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48934106505241) (lf 7822338321638029361206) (lf 48934106505241) (lf 48934106505241)) (node (lf 1024123) (lf 1130531063778312272) (lf 1024123) (lf 1024123))) (node (node (lf 1351843) (lf 918833285130903604) (lf 8781587035567761784900) (lf 1351843)) (node (lf 141300197744825) (lf 100066027552796) (lf 141300197744825) (lf 141300197744825)) (node (lf 16980353237) (lf 1008923970718318670) (lf 16980353237) (lf 16980353237)) (node (lf 3457325) (lf 1153051256375050252) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p34114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15a23edc18f0d321f6a44dc8c31136192a11bc201046d4ede35193b58cfa1ae22b4c0330ad24ece99d806c915f4b7487593b321be4ed4428d0c11097090c86947db80a2104429e84451096214446088af0f7e1f6c9db53b580a2104410086a5263608dc8408315067243f41a385411096214446088af0f7e1f6c9da90f5031e4ede036800502a54ed6028939d031601b29d9c25721a54ec615286f2a75f0ce411b53ad881e00cc2145311833e4c429d5c08301d94e8e20b93a2a75309a41d8533ba676210a227c4190a72113a9d3c69721fd4e9638e8758a747010c21b53a18d4a4c6a3e4c7c900e94e7e27d85230852439a9cec02b006600bc82790e70a464e6e20b867d086d43fe87c870121fd0cd61fa8334a73314941828136a72f17342594569881e19d427f84288acf159c2e58568a72b010c0d3539380c64bf29c8c4ef0ac91fc620b87f0a71310442228151271221421a3c6990a8211121a2c345073a0d1a9c7c67b0d711fce06287f3271b22d43ea538b802200340bb4449883211229c4c8af0fb50c4e02e844c861f0c4c1ca830ea70f17d430c8636a5cb018c972538582c218742b253838242180429853818aa211220bfc3bb076a0edc65d417b82fe00640bd537f83fe00f410c537d86ca0d3c1af8b9aa6f70dc41b68b8a8e9f03c4098474b8e9e19443a55379803e026c94f53778f4218ea9bac8cd0fff22cc3ff53738e621cd46e0537184be0aba9b7c68b04414db628d85dca6d701dc05953698e3a1d220f0c3990726186c0f0433586220dfa198c33506620ec29b3c3f3067d4d960788178a6c721644648862a6c303c409b535f80ee02da3b0c7810f511d763ae86590ec14cb61c8932d11894ace0dd92b30bb94d6608d93588c7f0fbc97a463d8c7e170431e4831872220fc4184821917a20829aec75317414d6e20b8687087218042959282a6b3180494153578eb61d6419e8562a6ab0cec2b141d1837207429a9c61b0c6d4d460df81b9016913c62788726a69f01dc06b5197a32e464a9a6c20304c600a29a5c3ef08054d2600d8668a68f1a74221c41108854d169a287730ee247629a2d1e50eee49aa9a1c41100ae11129a0c2d9076147563b4876723a94cfe10086ab0cd14cf60c88a9895ff4cf4580872f15fd4cf6398873516794cee46187c0901722d44055339a64e219a99bc84b11821efa99acf890eca3e3a999c26105714cc6283932f919621c645e8870a32f465c3b291988e4719a43c187230bb94cb64698826a6570f8c1fe48bb91961dec3dbc7b711754ca62f28788884f103c21353279182212a992c5c90bb612d25eacc0117aa07ac5a9478b8efe1e2a823c1910316066482353239536079c55147898efe1e22733c1910316399a44cc783113119b6207866d08ca109a44cc71f0bb902f623a85e3091d02e605c800f01791cfe1fa88988e731cfc39c86688f3b0f14369878e892f224c44a883a83bf06ec0ef4491892216bc24b440d8bc2160c313413b8c061e7209ac135002204ea205c40d0726102a990c04308651ebe00587af0f591b0e361847ca63f01ec24d80b6a63b19f4218531b84020cdc11b45278a4a168a28cc5190a4e177298cc2e107614c5e0218136a62b007c0bc531387aa0f64110531181e205f2225c41908954c3e20b81ff008a00a2986c4ef0bb94c2e34184ab0861397e7308e5f0bb94c2634580450869211e44588468897154c22552dd8d464c123f7c0f307611ed63da87ee810306fc04047e5a5ba1f92983c41908954c1620c844ca6071aa4980c6b105754bf620c92fca5ff13243dc87eaa5fb1ac422652fb8d5e08da11cc20104711f862fd87e0a5f30f5c0e752f78256046c0144125822e049401452f584c20afa0e7c601039d114620c8450a5e710643588450a5b706e496d52f184021ac411c52ef879a1022976c8450f9b22d43e652eb879e102296cc1b925b1218646988608faf22bc3eb48a7916a229a40dc71d0e8d1ef63de881aa5d31e043ce52e79186210a972c6b1046d21e645388b51089219646988788f731ee443252e3911e1fee46487faa5c3231c44752df90f24b7646988c490fb1edc43e48819102225441152d583724b5296dc60525b30f340e852878c0a4a1a96bc815117a1f7a96ac60707b60742969c73107821e32968c815117a232a967c26105754b36326875aa5971eec46752c98796100a95cc3bf25714b1e1bc928aa58b0d241d282c2a58702b40e852c1840608141d852bf84c20a6295ec16703514aee1b18d4ea5371dfc94d52b98efe17cc398878ca56f0f8494e47dd91921f7295ad2a307f94ace07c81dea56320dc409c8c910254abe20d841d0bb94ab62b984eb0a154aae2758546a5530b64953c26107a20ec2952c77f06c61cc41fe878b2547231c41b52a187a6047c9414b219642030c569529f83a207341e98136a53b0b44193529b8be61e3294cc127035d22660dd815f03bd1fc6343843681bb23043f840db81b6005c06e483d8f7a20f23d5c7ab1132192a94bc1630359201e45988069007234c401529581e200a2949c1bb03c14a462778530918f2324463528f91a61f92946c08305314a2e1e48402a5130f4414a5287837202c43f0c3d703a11eee3dd87e0a50b197c32783db0c0e4a0c0e7879f023e1d320e7c1b90242073a941c1b9039d4a0636383ab0bb9) (ReplayFast.packedGroup 6 0xb6c07d530b8d424f52984c2010d5608dc01492fb85be03ea979d0bf048a4332969c60503994b163208426a587173431b52b790d6211294fc61b03b94a1629587f0a50311ec0404ead9d563ab42ee51d587e64b12878c4270c82110a5d6c5790b262eb226dc4db21fd43163488442a1831aa422844dba672136a336c4870cd9404634184349183230480884c321e14056049802891a71e9c20548c98c364a4a461c5fb0399230626084bf202922f686b8241218922d6355823491672e9c5b681e716b122863579356913f06e494f489d8f0a4a0244ac7852509224e20b90c0911706949cc434788220d1a444c76523a91e763bf879c817b134405e48878c0a4b0a3c8c77f0f2108460fd8210838f06cc0e34425881e1092442c34d256d07660da81d8845307f411444458822111241fc77f25a51e363bf878c88831044220478f8efe1e3a412c83f10491f8e41f87e2905322544144875912a224a42fc89510e920ce44a885e8f6720cc3d9480d906620323e2c8330f89002e445800a90a7222c429485d9166217240ac8bd1029203e464880e8f6323243d847c991921f2242cc8c910b120ae469882a80eb234c03a481d91a62072435c8b510d51f2e46187ca85af230416b464b9142192a441c89f0c9520b644e864a8b7f221c2df482b910616fa414c8890b7d203e44285be872320ac1c847c7905a0e423d8c82907210b5e40782d680eb1f1c03a400b8f62002a3d9c7b300154bc60dc93daa5cb1aa4224415180a60542954c597270d0c4e20c8312a53707fc9b744f18f0613c287fc057268d1b0e20d86c282771e0409d50fd882e4c8287dc3ef2591112e030844aa1f307fc98950f7882e4c2a87ac41726391f860dc87e081f706f407d47278f061c9a135c20304d508d6100823484670804119447d883611f20e5c1b9039507360dc81cc83a706e40e9422183fe088210fc1ff043d086e0ff821a843b07fc10e4231840208c2219c417086510e620b84388d8f1e14363479b8f021e6a3ccc7810f311e5e3c0879685c7081417144f9883a13e210cc1ff043107760dd81dc83c706ec0f141db8376076a3cfc7810f3d43ae1e3929a886b105c21a4431882e10c2452c05f1149439e02f93a0a1bf018c97850d3882e4c22860c4a7086942061d2839f0681413e0ab8028a0270324014429d8c0204da14bc297072e0a72417c5bf072220bc4444eb18d524c1219ac39d07260cd2257c683095d3abe1f992a8905f225441747f790661fda457c32d076102360e1808c915b01fc06c48a584020cf497d486f84020ce4357823290a318149bc455d84021572425c6ad2701210e4478827919221ba3f6c06325e51f6e07a85dc8a5314a49b64429881e10a2004c00921a51f4610087d08fb34e4c1a247d1866e4b923d6c07b0bb915a602e84508abb1abc9d7400984b2212c00445178aba4f02226c5170bb9002687b80090d461064860806308990bde46188a48013002487542e991821f42159c8b5115907e613e867109164f22004d0d321ee002435282432181002687b800908b24ed4873419d83464f3a0c7c01f01bd063633e852327450556469882707210026457800900c62142004d0f7001222ba060c3d10621002642881550092006c02f805b0012017c840819d21ea016c80981550d4a43ac024801b0a7a063c7588eaf031a0304001904f03f20e041c1823305ee0bf41f7829f07620acc87c84c527ba05420fcc31506721f6c87e419d80be42040c58155273a016c809805f21021a948758049003606362088eb11d5e01b43e2883310aa0d1c0a890fd21f20ce41c0838304660f241f782b307620bdc16e904f0ebe14e40604009a1d64204809818d21ea060c35280eb033a0c54119829f274e00220ced0812026075c75787db21fa0ce41198acf07ee076a060c02f01de0304036418d83064e740d2904f01de01b406085390a8243f419c875c82ab437c0fc90eb02aa063487a805f210214f402d901321be067402482e9000a075c9d3938885d343ac0aa818d21ea016c80990df033a012403687c5106621540a890fe831b437c0c6805f03f3091c860418da1be091c86090df210206349ce84110092003400c805b2026075c03687c10f860ba446188b510861fb42b48133038207e41fd90d28ad34eec9cf41518d2e131422140c18f7e23043ec87c5106621543e088c30f5a1044222815108821924060800a85d31a949c782e882ab055402f90c1048e437a0aad0df21d6420412390c10d4a055487a86b90cfa19ec873856921f505560249081048e4304352818308224e7403687c50f7e20cc46088550fb20d1c87e86b90ca24204024805b2026075c3ac853906b605523eac71d0eb514de10092e48a6714cc2e1853685d3413c86f90fb061e0ba45c6400980a6104429e81d7088a4e244278009116a1f540624437882e10da9eec0c7271a213a9edc60103994f661d282b8a7af19a413486f5057d4f5635c86510eb14f4e1f6833f072a100a9e8c8c10fb112be20b84aea777148c29293bb21cd4f3e2aa833b02f54f3618285250e994f2e17e82f707614f2635d86d4a78f13cc2ee53c58cb6197401453c3865e0ec2257c03f095d12b6256849f0bb94f062ab85dca77f1a9435c53bd82ce06b29ddc67521f54ee639083b0895f12bc21a48af915e43da2b4c18f009a)) (q (ReplayFast.packedGroup 6 0xf5c97c81d125aa072c6ee85df1bce03f408f8d4b29a30b44a67c737295d51262f5877b28921e3257cc3d71a2217ec941811f15f153361fe92a30f1d3046a3e8b2b1a223752440c3e90ada166c2ce8c11181e18540a6875309d62202a65d4470919532605480eca98f11d424654c58bf65302a61c13d035153063f09283007602640898028a97f0b44a57c3c1295d52f61f48615029a1d4c0ec832710421fa28a6c59b0c7935e62fc8d7897471a1c21a4b298d5608ca593c05b057d2aee5ea8da717460d2c0f38ad307ca07bc55d92f9164e2c1c1eb85fb16460dd49418af901fa0ed439a8d7916522d8c46588d1102a20f4179824d07f934461eb8d1097472f545d18da707ae37525d1cbd516222e8c8a6947ca97713cc07d54b7847a4482a58c22b019e0ae2a42c8770f7a0bcaa3ecbd51b4d45fe3f18876a29b34446eac1e7182d35e63d094849a731e84a4c4d118bf650e25d1cc1307ae34445d181ef175d304ea3e8c0103de304a688d47d1a2235e40f78d6b1a7230026bccd79182634e61ba94869a2351f41308d391af2368c609949b1a220dd41f281cf250e4b540e58d4b1bba37543a58de721fa0b241da872f1fc245fc24592a49a7352c4a3e81ef1ad630041ba81cf2872029469c8d9f0c0e072c9b985850e96047408981a523464d34071824300b64532a58ca2103de291aa43c0a5290d0c8e19181d70555521e0e5829905260474a594bd59656521c1e594b11bd652dc6f48bd50be6234c1a5837706f235f46a782d10f4e10241cf94731bc21674a4c54b98c2e030c0ec54b7a96237ac1e581e90bca305c0e780a51bc2072c07e811f1a9e0f0439b878d11962054a5b8403073e0fb41498d7d040e0b4417854b786960ddc17782d11af952d614994b38d0a087aa58d4b11bd207a4a538c16a9630f2c2fc87a5290952be177881511961e32a56c11f061952ae1e59460a95313bc2b154a7814a4b52a52c7350ef5528e6bc81e917f15286394830ca93f0894192549d814a072aa4dcc13014a2c9aa4cc4e50c7951d62f99474a92f18642cd8638a92b02a4a49c4e101d9524623a84caa91f4b0c25c548d824e0c32a45c05b0051522639787311a8d0a861508324a90f2c445d854858dc64ba2a41c8cf18e721d43134b11830607ac0f281ed165631cc58854818dca02a414c4b638bd620fa588cb63162217ec6d14c739bd22f5660b80a528592c465ea8b6328722c44569cad303d62a925eac3cb07ae2d8e5ea8c7303e2079c5b14c7397460794639547f8c361cfaa3ec1e903ce368aa3dd375050551461fb9450a8f31ab4224547791321d32a3ac2d128e70f0439b810d05de206440a87bb1196071c3c880830d920a6297fc617029a10f497f81d8a8e3043483c546f918e20faa36c083038d51ae2f5872f0f1951a639790eaa8cf04b4941546590e2141aa31c4210ae24832a30c3ef0811517e2be9230a8bb0fbc15f545b8a2a17722a4c43d0a9151662fd9320a8af0b440aa544f8c32513aa2ac3bd0bd2022ca29c10d038d514606888c8a89f165c31c544d81a20afaa25c6a5046551263db88caa88f20cc46754458d12086aa21c8cb28831edc3be543f88fa1772a1ec6d30f3a022ca1dc8cd10ba124aa1cc0a503a150de1f68373251550d6292874aa867010410c54318da63ffaa17c67f043550b62fd92d8a857086c10c864d001a08d2a14c5fb03a1509e0309306a84b0fb41bb840685870fcc45782c2a8472aa454f80c315354a5602c9294a027016c809418f80b2063c0c054218c3a077aa0fc05d1d6110a628284288a3f016c28f541d879a100aa0dc03d0439500e345940291030c9c4408546a7f301049fc54198c3a4a4aa0bc00d043d4c6e02f931aa82b01043448307043d504e43d8542a82300fc219540f8d16011421c540d87da4b1aa05c07b0d85502613583b08d8b1b1413554078cbe193c3a6540581e20c0409b5403808a10da2a7c54f0a961772a00c86b09b24ffe23f90d2a7fb148c87e48938d16224a9fdc67d11254f6e02293daa50b010c9424893807e224a227c44f02a54fe633f93f78602087a9fac06125b94fc633b842688f311e4363527185b20d0a8d8c6a3062508469f8821124e1456e33f86b8a2231a8c35c42118422444433f91b104864efc8ad53f38d6208d29f8c25923614fbe34b8051005a12fc99b8442842309348d8415185ca0842025c04b02a24cde99b806ca7db21c42df53eb8d12087a9f4c6a5271d4f9e2e08564a7cb193498253e387a24afa9f0c15b01f54f7e33f821ca7bb172c31b53db8d4a19fc11b8235043e3abc10e53cf8d16087a9e0c2c715394eee1e58403275f0e7c14c53a78d16087225ec11f07a6181494144b7896e171425e53658dca1c42809c2b70d5608e245ac0f120264d9228fc2b71169113628f844ca70f0ddc20146c1851a1b049c3440587da10129d1c035090e43c626c886910ce4b9c99390f0a7430b64184539f8d5e08d29cec2e109e14e6613486688a5714ac21c53898d8a4e1e03c826aa7031204415533987e21022976c67100de00d413e808f25da109a26bd0ff2672135a9bcc39703a135de2fa852e990717dc259466d806a19b2214c675085131b66368c83028635da636c147028a31b29b7c39306914db633e8434a6af173431d53478d421ae2990c3cd25054c761f881daa627) (q (ReplayFast.packedGroup 6 0x22661db82c7113135ce96882f29a671a241104cfb8c0e33ea160c4d11b390af6160839f057933d609092f08f3b0f4ca8a42898bc6520c3ce4049825a3214144804891eb0b1444cc25f05091f1e37084b2809304b40248da6890313ac415417f913213e2024cb2b0092321460b85fb19ea0f7c6a481b51baa335c6a78de5076e18540bf83db19aa34cc0e780fd1bae37842f4873509d615cc285886d10ee1ef4177838f105611d46ec417f8bf633d41ef8de51a92353c0bf8dd51bd61cc42408d73024223d46f04481809205fc6428cf51a92353c6f587310f8e17ec1ef8de50c2a335c1db8dd5036a15b42ce8de10e9617ac275946b239e2314465882b10e203b428380a70902375a6eacd49257535ee090852e9aeb19fc1104d7382fe06ba141c363294905fe0968c8502fe0a0c6a4c5fb254133ee08f8cd482ff04b4642817f1b4e079c67a8cfa9a672cac60b8d0f814e4b5267dc5f90f4218f40d28cd5182d33d62728b2a99ab0f6c9414cbf87b64b54254813a82ff04b40bf8da6996f04b46d3417f869601240bf8cb71bd6012466b8c8507ca32fc16583fc997f20dc463946b165617ec2728cbf0c6e172c6f081210a6214bc0e6803f0d0e029c21a4cbf8b3a378265bcdd51909300605381cc87bf18642cd863687871cc436994eb254a23144658155102a09ba141c2830513079c6d342839baa3002096cc85009204b41418289079a0f3c1e487a707860ddc595834b09ca18f42ce859b034a068c3a580eb01da02fc9bf8cb707be351c6a68d491a661cbc0a68881a10e093484943df8b3616741048b0707be2202583c7310e6a377a1efd08720a204346ba814d1bb50f0e6428049025a234c1414289825a0124642828305120de4469428985120124642812d05062cac3d3946109ca379c46984090c7a0d2c0d283df0b3a166c07580ed017e020c9bf8cb7197e0f0c5834cbf99ea33ec60a8d0e996f32fc65b8cd5182b0b44a5e43c384be06d41628d4f0786082474f904b050204343fc94571ae92fe62fc950c960f2fc4440c88117f10a260248c85025a0a0c2fd928311a60ddc3d39461034a18f4272811d285a137c05b8017046218e430c819f1afa37940a695068507548c1448cd71bce0a0c205834b06f2542a141cde72a520fbc1ff8de9073a30541ad8b07294635ec67d8811078a17941b3825f058a35cc6a7879d0da6047c46683090ffe081c1414c159bce54a41f783ff1bd20e7460a8d4f2a5e2c1ca51811f295a072c184809f0d120872a97cde70f8e37ac68983c504be0b14112952f0646445c18f823100be423aa97c2c5044a45cc88b952d8d5e08caa94cde708064b1c1a5950b9a9e37a460ac1e9077a3054a948b07294635ec40885e5041235cc3c686d31196233440a87ff2a1554ae04181caaa5307a460a83bd05a253b440a88cb1bd654462f2883e982b1cc439a8c15039e377a144ccd72a221e8c2058379079e51846f3860725aa4a0ca8f808301fa1b246898d4f1afa0b141445527a02603aaa92c4f701f5548e1e69510aa430f3c3d29424aa3f0f3c974551d87920de4203551b80b608c2a6ad4d51195546640a82ecaa2f0ef4104836705e5545608f81caaa271a1410e5511982e07a46f4550f87de4b1a3f1c3c328aa1cdc3f188d129d554363d292e8a9b308ac1c0412d990a04b460b81e5176131b645d90ea825b2ec4642950d16560f342fd9283025a1e943cd84e529b104b61e685fb25061e9c27284090c7a18ec1f686190b4a05ec636812d0a4a1d746be8deb1a9e37943988753217154366f481ed1761542e17982ed01fa0e340e58083050d0a261de82d1069e082417594e305115426342821a8f8f1dfc6f5432387d206d41c887c71042201c191550799ae541c1128d12aa0f422c1628d12aa0b0894155550385ce071aa80d2d105d953fea7592cb038d513e2fa944ea9fb124c2db8626a9f70e3417654f981fa072aa7bc2d106a60bb2a7ac5e10b0a189aa79c21b29e31a24342879e9023029c96d45bd85de204440c815510be16f428554ef8b0a142aa76c20905d953ae36985ef0f2153a61ed92e8a9cf17bc3ce54e587b6073aa71c8150ff909be1c6826f05d9538607e8508a9bf11d424954dd89d615cc2a354db8b4a186431d54d98c7618f430c85250b49535e3de88bea9ab21c428554d384564d9aa60c74b24d952fe36f86d98db219a2a4dc72921d54e1e1af932a809301246424de787da4e1a6bcc731297d2f5639793291196233c43888750a1616d4313404997aa01246d34b2587b235e2588c0a116212c7e28f8344962302540144af98b9a12e2440c2d111012b4e41588711577120428348f7a51e076247ac5730e96475a479c683086d11de41488ce8093375455d83d7250e304468885fb15a623d447c8b1f25064be457c94c101fa2c8c1da85e90e6a012458382d1069a379c177813d02ca2044592881d04171d4c442404996222aec6088d1115a62be41eb85fb25064be45918735250e2c7c2f488f511f2530402483b501fa23dc47981b502c6379c1c782d3293615b42cd8b250c2a13ac1b1850b10da21dc41587bd08ee0bcc10587af0f8201b2a4dd29715a551f695a878c9bcf06b41da856d0b362c94275873506c6142c1778c138f7a21da608c1ef1bd12aee5ea8b1106962aeca3e81e703de3044609949b175e) (ReplayFast.packedGroup 6 0x17242eb8dd31a8a14d43a1938f0cae1baa4e2c7090119270e04684898e0e3c6a046c9c30912023477a80451d3a095411e8f051d8e227633e93be811b12247158f0913860e641d582990bb6172420f8671091612ec44e827f1d3a0104736841f005606e42e485d713a62714213884510921f343e2821b0d123c4429a85051aa23064082808c938b11b422c89c51e09274e10b89d308da116478291111df1274e0208e6d0056109c42288490f9a1f144e9808d80da001c04649d380820644736489d8b92176c20f84bb091238ac784848b13860e641d58299113a01044e98b751de2096c1238f0527d23b1a5bac9d315cb1a24a9949d39cda107c2e485d71e2214d466c489d8b92176c20f84bb091238ac78489c300560e641d58299008e227474e82511de1271696e8ef8913b122c338889d030606940cf8f011d0e11ac02693b3084d22762458b7500d63342363c1bb00911226244839907560a644e18013002a1b1c12c8f988d8f093475b867f0bb60eac1d0824304ae3b7c79886a5046a227433486c70a3e4f5a406c06f011d1226244880d1146096471b869f1c6e270c009801507320eac14c83a10486093412b8e291c4e274c11a867f15c9228eaa082b7048638a2244c80d1386122445189c504b2396caa082b71dcf090c76d49c584b227147a680451c6b093475949c588b22712451ceb104b23d9a244c24d09122034451827d13860e641d582990bb606f42e485d7037e4c3c020867f0976095c71a95330a6a090c7668e6b1dce122c66cc50519b138d61218eca91471c047614489901a09f4451848895cb197c9eb49c589164bb2244c51f0e060e641d582990bb6172425c80e70012122457248a38d3e456a44ec3a70bae1574a9f480d9386004c00a839907560a642ed85d1074217241d385d7113a271415d824d04b2095c4e9880d1d763e744518f3293a70e9c2eb8e271c6e38bc451c67f0d4a1574aa2480d8b92176c4e185d10bae22741d583a1138a0aec126825904ae54e425d82bf0056004c00a8399053209f445189d3101a122c8d88f3a901b20347538f3b17cb19fc888480d84fa06ec61e81b917ca07e440688aa93a706e47598f4d0082122c71a8e789147228c7a6867103f2122c22c88a99152211c21348a38d2e104413e86bb0d4a54f47518f1f0cfe19c40fc848b0cd2228c4e987190f5554f635283a70bae439c2ae953d0cfe5516334953faa661c9aa9ec5d10876175c2b58ea71d063b04245854119b554e60098015074e175c0228eb31d461a9433e855d0cd24e3c393480d901a0a7c0f382cca7170cdc9c54195837a06ec0c18195030e3a8c741833702ed27164e2824d2a6d39a60218e68aa6f54d412c82350d4a3aca72fc24d1d7538ee06f8e5e9c6b070c5f249d58d4a08d24e2c5c90bb606fc0de930f09760e641d58299138a090c71482350d4a096471b49c584fa27142458cde938b090c76682350d4a09647a649c387320eac14c953b138a0e641d58299037a0e840df953f2a7a38ec4ea89c30576080401484171f5238d40dc89550376263447484e503d2278a7d4c24d1d6d270e71d81bd037e270ca9b8fa9054a3b7c10080290cb608d2a9bc9c3037e06ec06f81bd037e550c1008029082e54e271dd5452a6e38eaa9ed53f138a0e641d582990bb606f41d085c9037e12ec20b802904020aecaa0954313865514a9e8e3aaa8b09e413e8eb6aa87550c15382a31dc5550e2ed85d10b92175c72482a51cbd55060df81bb01bd54fe4e2839907560a642ed81bd074217240df81bb1e1238ac7868e9d2a8209fc25d84170052080415d8ec713860aa406f8e4a938b0e641d582990bb606f42e481bf138a3c24715953f1d3a550425c84bb082e00a41008ec7047e1c0c78255419d3a09fc0de81bf13aa122c77a84170052195421a553f9c563c242ed81bd0b9206fc0ff930f005212ec77a841909163be422c8a3eaa7b38a470e8e27054609ec4e1553b837a06fca9d49c587320eac14c89c5037a06fca9a953b843a07fc329802893ab06f40df89d513ae00a271ace35091212147184e359c6a122c7a05539837627644eb898d018639442458e1caa6b09341218e98938b176c0de85c9037e080401484170ca612ec4e28e3b2a6a087475b5535882e3d4413c89d7090e3e04a9a87031f3154d620c8f6b082e54d47a849c58b92176c20b84bb138a09ec4eb95392a76093c71b553b8b92176c20b84bb04f6275ca9c8e31090a1c0c71a5539882e122c2448f41082e1c147af49c58ca6105c4e2827d13ae122c10e8ea6938b087471349c3837a06fc4e289c3005154de13d8e26aa6b115c4e855338606086aa98c60100fe01dc2ee839b03a154be96a803b19a954a60b581710051548e13382beaa2b105c20d84b2a9bf178ca6f550d8e761d04334550b87ea18740b981deaa0f18346e454e98cb219343a654ada5aa181c1ed9283007610e49ad86dd0f3d52961fa815f03b5528e30e816103b950ee26487b910fd4b4630e816103bd4aee1fa816f03b5473e37084ba9af716646bd4ab9957207a45685093a3f6116490f505183de247a825d20508e2485265bc64d0cae1bac3884049990a32dc0f580491761377e29184b49bb71afc23e4c1187b61e6a096c5ef287653aa024c12d190a01246088da69bab181ca744cd58c0e33526cec11f061d)))) (q (q (ReplayFast.packedGroup 6 0x6fc126825700123c9c98793f921ce15747a08e751d223e2c22c8f30809b023c02689c3276627140158073011a013c0808195090e38cc0388084832b3cec25f86fb1ea90406047804f138627149d9802b00e602342ed81bd0ba217242eb81bf261e1bec08084bf1cbd02160428e32811f06f40df93d7261e54e2027c02b011e38cc22e89c3138a02349d98073032a1a5c027419580a2110c121824d04ae21547148e271c5e1f149fc90e700da38840c38e24811f01344e193b3138a00ac039808d090e023c79d845d0df6090c12682571d9a3a9c78f93f921ce065a047c9c3138a4ecc0158073011a0eac0de8399037e4c3c14981bf037a4c3c2ed85d10b92175c0808707037e06f4987845d19a609e4761400788a600d426c93a310d2001c3e5808e829f270c04693b3138a00ac37d8072809b270c01585db037a17442e485d7037e013422e84671e764c3c080c24d1d5901364e189c5011a4ecc0158073037a06fc0268e3300a20934713930f2a7238c437d90f1010b12fc71e40718982228c70e404f8df638f2026c9c3049a013401689c3138a4ecc01580730bb60eac0de83990ba217242eb81bf009e0a4c756805104ae54d49f480850402439c2ae88551d0615ac76087c50a8201b44ef8cdb032a00a47349324809f01344e189c5276600ac039804f037e06f49878f3b1c3200b40d8824304ae3b4479186a5046a08dc87393f9053e0c5474780711ce5013e2ed89c50b9206fc0de930f096a013401689c3276600ac0398051009e213442a92e70f961f14406809100da090c12b81831ba212fc0a7842509f6041c7888100829f3d540a78e5082030404735851f1c89013e4e2804d13864ecc0158073011a095c027414f8a3e3b32027c051037e06f4987802d009e053c0ce81c521fe110c9628ecc838b12fc26086fb0bb60eac2e883a10b92175c0df81bb057638ea0ced3f900a206fc0de930f005a06c43528235046e439c14f83150df6065c9d184bf02023a5470d8070832f3d547388e8b030e4fba0a7d3f900a206fc0de930f10921f140368243032e439c2ae814f1d160d1c7ad4197830606f40dd8e6b030e065c7428ed9033a05e477585390d323c520a7c05110921f1403690e721e212fc37d93010201013e02881bf037a4c3c0168f1f04863b2c02787c110d201b40a788450f9a2034727851f1e66054e25f84d8829f060c0df81bd261e3c7c0dd8427084a190427d8f151e2214e47378179030e3a22027d2e70f96109c40686411c9e110c28f84bf1e65013601689c3138a02349d9802b00e619e41368279009a1f043df87c325ce4c9c435804f010a1bec0df81bd261e54ec020814f09b212fc7918f3b1ce654cc2148f70829f3d540808f33085254cc7d740858bb617442e485d71d5a3a8c028953521ce157474183471d81013e12b89c2809b270c4e293b3005601cc0428051009e01347688e8f21ce095c7914085938609e401689c5276600ac039806d0486095c0428ed11d563c8c87393f91d1e061c73940859386095c13c89c5276600ac039808d037a06fc0a784d910ce4c9c2218697010a4c3c37d8eba829f270c12b824304f206f40df84bf098202149878e991d7654dc15b8e46810b270c13c93b3138a00ac039808d0bb6172425a86fb010a040675d8f3327f239f2042c26d01fa06e46068107020a274a039c5db037a06e42e481bf037638dc7be8f67005a1174208805100e6053c13c8eb303fe4c3c25a8f4d181a28f451f80850052010473c81010f8201b412182570306061c76d938b1e59040697387af020210920a7ce371efa3d9c039805108ba00b42ed81bd037217240df824d1d6607fc98784b51e9a30346688a3f005201041098e791a8a0414086806d26761092039c1bd037e121ca9e8f4c80574ecc4e181bd037e4b74a9e89c32766271496e8f7d037e06f420c8ee7040200a401586b11e9a119c1268eb3008239e40398e93029e0c5429b414f809a03bc0c3806d0f7e4f4422740738fa254fa038c04d01de061c03687c10f7e1f0c97387cb27a2202c2138425011e02440a9814f059a190c322850309fa04340398071038a18541f282d7105d06ae0b381aaa603061c74a4ee7a5ba4ecc77349c593864ecc4e2954507564f141d09301057e090c9f98edaaa8b4ecc4e289c3037a06fca9e8f671e9a550622c86c6aa7f095c796538ba7163a4aa9ed30f1c693b9e77389c2aa7300b40198e30a7d3093412b8ea2a7af00c40168e26a78b1bfc04653b384b2270a980c3ab074206fc0dd80df26020c4a99bc0df01c54bf62908430a5db197c3754f1580a21112788c1bd037201040994a2d8d7a4cfa4e1ca2d13863c140dd847300913c0619c875a945b270c7828f01145a3c4477c802b04aa096c231824900a23a747788ec7008215747368f1525da060c0d18e87266e0d1a976c051005606ec9c58e871e630d1c0c393369e23270c782824925fa3b1a77ac051009e013477c8ec70fa23a1a6e9c2551d39354612d82551de24fdc74e4a2d945a270c782808d094a3bd40df81bd1aa200a420c8ef908ae1b1a6a8c9c31aa23c12252c683094a10d2516c9c31e0a06f40df8a2d005235460ff82011d3a08fc7634a2d9dfa270c7828e2b0bb6172420b8ef5096a11942438a3e935f26bc0f38a2c99b306f40df93c496eb0aa476349d38cf2) (ReplayFast.packedGroup 6 0x3d461828cd49e833d04a5b90d69e83092412a90bc9e77058ca694f33a24e08f486e4f318872503c01f82929e5b0fc42034f2786b60dc45cf4f23802e08c278fc5cd0132020278dc25704b2090c8964f11a63639440ed4f0d85b20cfa784c1df00b24a4a782c3d1025202ac0e54efd9de6096c7834ef98e8e0c2a77ac6af00b608d2778c145201d3bb627c85dc842b1b7c10a4eeb801a08c2773d52d21be08c402f85669dc70eec3c64edf8d920a1276dc6e5052d04ee370813a9db300fc2974ed580b206a2088c1a303bd043e9c98566800b0444002810e9da3049c16d8ec29d9b08b49674af98b822be2765c15d209d3b1e1ce94a09d87055ca5d4ec188c6473275dc59909de4e0a75bc1bd05b64a9a741c0d51d053ace397858d28913aae10383089d4f4a4c03b8e3c9d471d1c186487990f21b5274cc119025200a274ac747061d3a4e1b78359173d3a461f183e518a53a3ea9481de9d1711ec71e4e89844a0d5488b4e87874a0e5c1d58e689d0b0e941cb830a9d07034c0144e7d822a00a273cc1df256605f273ac5ef0be63072739c2db005139c62e483109cdf1ca41884e6d823200a2735c2bb1ca20afa727d2831c9e0742734d2c127320ec272fc03d27bd391e1f18e469caf016c2ae4e5180b608da727c03b016d39260e8928300764d7a723c3e119fd391616e83b08ebf1944326875e85370a6c1884e3387a238ca71ec1df2526016406c4e3b803e05f271bc07d04d538d610982969c670a5417ac2f5076138c6180829693a718044e94e2f8ffe2262669c3d319a538ae2e984b285370e9414d4e2990662002713c11f07a6074a712c3d3250508561e8821504c20a52710c6f50dee19a270ec3e925fd386e22993a29c3306e4a984dd38bc253ba137c3bd04dd21460078850901718344054d7b89de35ea6a8c0cf01d52eb626894de8f93180c8e741b78b1e2eb203ac1b700e910a60db87c8807300e49f84037806e10a26a2c3c529d5336e1eb943899a71804a33484b8832212a668c3f1119132ce1dd92a49823131434b82a70d761bca606d3450eca1db43b591d6910f06e44434bf9879a073a24ec685093914ae343852a96eb01149d34b51879e2fe2593c60718212c86022929a95e30fc49684aefa9f60a0251ec61b0b3a18e24efc1d12a5e02da4e9d28303a201dc97b49c587ae53124e1c0a50f3926ce0538cf491470e4c14a489d87a6073a42ac0a501d921263d192ea905f186c406c7a70c75202e2b792aa8fa3057c1fa833e8f9b0aec15f807729151f2e1dd946a8f8b18140e844ab8dd204ea24ec03d05220882195c49d09561772194c32b07160ca23e1c61309d650ec2a2452b808614aa3dfc7bf04b2092480c47bfa04e090c80f47278b2a164c2c08de281df06f40df80ee8db307940f68ac28d8f118c2368f3a8d23016406f464983ce36ba2e8cb2115dd140e00e9348891307d40f78b48868f07a45a84101820211642338f6282033cec22e8f4081df07fc01e8028811f0234042c08f00e212242e4802b00c6023c24485c900560404038805b00be0eac2e883a10bae021412c8f671d26396c28180ef0d8e0afc7ce856b1f460a9c1a345039ece13142608f9d0dfe3df2042c08f00e212242e4802b00b6017c77c8e4b010a13142608f0d0dfe3bf2244c4891ba63c12244c2591c6903be35e808f074e175c03886ab02024c6c0428259049a3d9c72d8e931d66104402886850b9200ac71b801d001a00b4037933f043e0874180830304da39e439380ef10de0a7c06387d3271a1f2c3d7884f101a1924281847f21a63d32042c08f020202147438ef91e0a3bd412a86911d3a110c34285c910aa00ac71587c5001a00b40368d51030e39b2080c10104b609647784101aa7e3c12047c08f0cf24d1a047c10109121724015805f00c2016437d808f0f7e1b6477c82431da11efe72582431c911b6601580590742017c1d582b9098a1b64aa18b748db3038c57841018e0e1b6435281008db312242e4802b001a4f7c33c821f003a0e841d386d906861efc38381008f7f0eac1d0805b04661bec15f46d983fe19e41d385d706061c9c36c45c9807a1722244c4890e0e3b0a244c24d09111b1e1d583a110de2c9c2ae4645aa6a3b1c11e8e9c8c871adc02446418c823b6c11e8eb28c83092412a8e988bb73d9c22c8f4c8b931a14148821c89b7269c0f38970889f4c8c54c43478a823462046c08d1dbe090c784408d8d8e0d1c7a8808d00c63dac231889d1f310d1e0dd804908da11647cc8f6b17ca023400e800d089e3b7c11e8eb6811b0d1c04644258d0e4bf21a3c4db1f320d1c7c083ab037a0e640dc81bf037601242368f51261e00fc25384248a07116422144db868e3e0496e8f6b037600ac9fd8f5108b20122227c1bd037e08040318028884b0a5405d43479e123ea4363845d08e23dac5f28f9885af166c22442cd801a037a0e2d2b7084d06c60f48c74833b016c06f419795b6079456141958be60f1c3c7414f897e136a080cf1b04863bb2047cf0d04863b8a042cf0508c63be2039c06327e501c60388ec704b23b6a038c24304923c12027c48b1965001e2438006809b25044bd81e5136500ae4e183ab074206fc0dd89c5005601347b1814f1f0a013c15d8ed501be0a940738e57098a2bc2027c9c5009a00ac7b1808f13864ecc0398051037a)) (q (ReplayFast.packedGroup 6 0x11b48f655c18bc617846d555bfa80612da2c8c5910b062aaaadecb3109aa2caa73ec4f71cf956ee13d82791fe50c3e869843121fa1a1c18755b98c0e4b5403b89deab6f19ec33f830aab6b1d4c85855b390be20ea559c5e70bc6178460c429b808a0a6a36cc6d9153607cc55946d98db207a454c4c9d8af2161464e55b195be56be0f68ab0ab5b178c2f08a52ab5715e42c28e08ab53435411e911e9ddb180c25942db85b63bb2976c65125d93bb61d482dd1dd9567612682432185563e30284b2a8b706e43d487610c0e17729f0d0d3061d36862c78da0a5e7028c0144e7d85b64f82614c3012b3913c639e84f0980717942f18b2e932b1474a2d4961932a07a44b0494f83de07d44a74bd38bca179c2f08c2896c300ec73e4489a43a118c92241b1891206c4601448983de07d45eb434789120d1c2448b6103e62f4a244c1f709110d1e0f68346a25b1a0c2184c37986e563a023c123008d438601585dc85f7164c17d4bbf962e1cbc58d42fb8af216145df42f585f60bd245ec8bd21c2095497950e184b622f645e8251047a44b245ec8bd21c15636ac682550492430aac6d101047a451a14dc3d1007e010c14d4ad1ab1a2b42890d5a9222e096c89055a98492091c8b64dbd8af216146de55a78cb213e2ad1c2db2b4556963978c6cab47045407d55a18cfe4d1a786c05900b63c3255ccab903ea07bc559559f8bca178c647558389aa0a22570cae12b05567686983030a65566e2f285e31b6139ce9608e73076156662c2858f1645560eac18aeca2970a9c151914aa3430aa48d055978cb219343a34ef983fe081477c4b698b2616145b455958b0a3282ac9c6b70ef9564656582c915a11f1605387c49df3199c32a8ef89f53097c39786d31f51563e62582c51875563656482c71595562e7ee827f21a90c961f08324931b268c4c694e71375367e2c785851b3d527e1f3949eab0f17942f185e11be13a8eac38ea2ab13170c07d558783da07dc5684ea3953607bc5514c3785920b2c61b471d861a1c7480f8ea295c30b241658ae0ab0b0d6455045878b0e2c8a2a1c60d0a852c161ae8b049c77005c71d412d8da60f140965583858a2b8aac0c3c51d6555fe3008cdaaafb00640068138aaf718540a681d8aaf31994329874caaef0f94656557581163ea2ab9c299008252caab8cb752a124dfc25b433f83b204f419f556f86ee102aab6cc4503ca2deaab5cbc92ad332b40f28c32aacf1d2c6b291b6aaa74dfca1981caaa331a243a44d65aaa654646b255538e62554a6bdc6011af5559630081d0aac702acab0c11d0395557e007800d01ad4ba62ff92e8a8a70efc2f69452aabb08c402f81a6aab706cc0da8bdeaa93181408e9548aab30eec1a68b6325474a8c995555782ca06b2747c61d1d1d55561249126a9a70414a6955538e5e356aa22d4452a121e62aa8c08325a9553e154912685df0ed4177554d827a2212aa5c0410525552605681cc8e471ab4391554790ca1512745c5cd1d15533e32694ceaa8b0fa46cb554384be0ef43d8553f8bde20faa9ec3cd26711e461e08790aa77003c00f8136aa733354a97813689570f6425542a185420552a9bc7530ae61dea19fc38d059e0cfc1555535803e006406c5533885a011a193c351064d54c62fe85dd093e14d2a8cc7351c1553ee1f394568e431c843a447258e4a13dc17154ef85a20bb2a75d2d10eb9537e39b85eb021252baa69c109184d4b2e9658b62a99f193c37c54c5821a4e2aa5bc2df068552861f8948b87961022a33c6e10f2d51261f08d96872354641c847c9882e106c97e87c8a6030e5c98047338eba4cec8b9472d8e5a1ccc325543b821a1cd417754398d4619a2a0dc39506854fce2758508850715cc141417387ea05ca9f8c3f110910b9e173828080fb0ad403e53ef872e100a9e9c15f27a51ece07f810b0f653bd6a52815f1dea1f429f4c22b05714f5e13092bf27a30a549e7c03d278b19fc10f53b382b252ea9d4c6a51ca14e9e2f9810d299d4e8e3268748a73301149e742eb8fbe2054175538d8cf61d221afd38d1a6a0d7c6b7538d869e0d5469f538ba5ae0bba9c1c299052a4dd601e93eaa6d7107420b852ca6bf00f401d8308a6930f543628406a68b365c99dc7531c254c961f78848a6471d4c8d2530d861a01041855301857e0aec02d934ea5ff005c00680b6a5fb008c00a80b2a5d70f543a185ff0f3d409e1e9811f204e1e72962d2c50b2a16346ee52c5978216245d744918922511ca734e93a58a3a4c6b752c59b9a0d5c5e4528187924d2a3c5c26701364a0213bc2770f15209641288be842f085c18752ab80be0af2953c20304020aea952d375050d4a6e3c293a8a51705bc0b480288d571aac02f82b89c8b1e0c72246ab857e0ae43558236a39f17f49864f519b2e089469646c59ea22c9a03ec07d0d891cae39587aaa09f1c749668746863f0c7c3bd4e6d89ee177219fc223067d214666983d30372181425e888710a239b47125027a03e506c184501f86121a24186501980c205f27d7c5b90a0d3ea61e2828526ea1e427d1c3c528d53e7630186e10f3d3e6602c81769f17097c1404f85807e4daa7c0c48500713df61f892929ee317f425941738c3a05cc0f14f6b87e24a2a7b3c6ad0eb5151e3a984eb0ae605342a34f6387e24b1a77acef506853d562ea85c70a5d) (q (ReplayFast.packedGroup 6 0x1bcc14f82a513aa3b3a159c6ad1e9e015c7a180051caa1304220884f05663bda220c0530f06110c220868f0d3214e43ac8f5c85670acc6088f570e023d82356c2591ded1a7602984c1218913fe3838f9081bb1c1c72140578fae1a747a780dd0ada00142e387810baa1ab42968fa1160e1dd427f87671a8e3cbc7d2830100ae39ea34ec0dd0ada10ec3c185cf0baa1dc43b586ad1f6a09244508ee883f3096478540dd9f722c8c3eb80dd1f4a096478c40dd8fae3c04790962480af3d3c33a8f011dba015c34e81fd0822171c3c085d501fa141401b8535108203749938f0303f243fc35385391f3e1d7418a82290dde1cac7074f1584923c52790c2491e023c5612c8ec89e031e0c3578f009e071e0c3ac875b0a720ce40fc8edc9ddf3bbcb124b239f721f5c7818f2128722c8c12c8f9496471f5c8ad81a328721a6420880050b8e17547d086750e364eb442093271e2a14e49fb8b230a6a3e9c326868526363e6c76e81fd0f561aec7cf87051eb12c8e2d084e516454fde27d8505280a39ea9d6c675000a00dc9d68e7b09f650128adc0052c253e563b28f129e071f5c7ca82591e051ab634486ac9f731f5c36c4f219e423d3a777c2491ddd3e9e02093f69eb33e9c3b28fb89eab1cac42046ad8f061e04a0a86ac8faf1c348ad86a50f9f3bbc1218f1c8d5b3d543a34005800a1f5c86986ad0f9e3ce622e84591e851ab63eb90d30d5a001479c8f3e8faf001435687d72c1a1a9401693fb1eb213c62788ed29eb31174556ced704863bfa3ebc0050d5a02443eb8e2291271c3420447d7800a02443e7c70d2c3513c61218efa812317642e384b50b9212ca016c5d90b8e00b45ba84b50e1212ea016c3ad07361b9414c40059eb21ab4afe8f6916ea4e64869940308c2117413682e508fe13ecb0e8f7f1126148c71c8e7b005a070c0c88091000a1f5c3e7419789e2065c55655918e1610227acc4630d5a11c47b2846d2c523cfa7a5c1d72b211ab6b1196270d5a3d3c795d62703fe1a2c35896248d5b588c23884730d5a2dd4b068f4b0eda1d947959439008a3e227a5c5cf083207fc2e387850bb20ebc345872316ea01147c746ad8f063d2c79086ad1eb93c863b687651e4250e47ac5629808a2dd2b11c46d2c451fde0fe871b0642192c3fb8228ac47588cb13c1ff0cfe00bab11c46b1f2a112cb1185372c4b3b741218f06ac4758841d183a927260d22358c7850f06106435855dfa806148caef540580825012b10c7830d593d9e3c18f668d5b1ab42a88758894b1d941084045808a0eb41cd84a4a8731e0c3c083032a31129644984a505313ce62338f651c471c347bc402f8f0a1e0c20c9438805b00b40178e229e571e043b28f2b1e721484acb561f88c611b479f561d88c63e52b0dc4591ec158662b1875cac2f3e3c3b68f2895872ae456d8b1903ce2b0a459c3471166585c0f581e5180d585e63e81f117bd58563568312ac27173c1d19374ac232ec40f88c169e571db43b58f2aac1f19343ac560d8f0a1e0c0ff84170d1619a2afecf6908b23d3a0e2c4850ce2071426e4ff1879e57f222bcff108ae3fb27e7c27b1f9d3f9627284df01721c147f2825909be1394382870301723feab05c687252158261e681ca8003114c242867108860004213537583be01229a1c61b07e2077a8dbc30326e909068db824122c122a645491f708d648ca454c46108b2483a0fcc69d268500d62458035115207e2b03c5fd0975581610483652199580e1e69564ac031864a5455ff879e1e62747c3f11d1d57f63d2879aa52317d42cb9290abf717cc31392e121d552361e787a508111e2616c83752919120e45d8ee2870f161439785ef0efe13ac30694f5111a223c41388c70a0e1e343c48387090620aaafcc3cb1bcd57de2f38ac6abeb0f3c3d1813aabe70d341fe46db8d46112223cc6db08f153565b1873729a95766aec846d08c645daa0bc23304621934a0b53d386ee4f4a2a3c6150a8d55ee1f4957aabe30f347964ec3822e3b0a73ac5e51ce928f62fa8a3cab530eac04786c907320a62018c03100110f0e1e283c2a8e717aca3947cda54e1f32577c3bd15dd521e1eb9486a1e3114c87848b580b222d289fc24f047644faaced59d2b5157beaf7895103e6247aaf7c1e903da2462af6cbe103e62dc28d0c3e307c234028a5c1ed133140961859285061140768a5901d20760a94812514ba296468488f55eb878a1e324b0c3930685253e4a7896094e329c4522856f1485011e1098046abd3005c00680ba94e315dc2c18a709cfb045473e55e7847a4472af2c9770e5e25fa894c257048644a2af1d119048e4592af0c6110c1a32a2aefc521061957763088ade9d0b539c571452b8a563a12aedc017001a02ca358c6b10cd11646298852f0e8a00fc21a45878b22161a12dd5db04b2096c2369164abb746fc12b95d9a2fa11648c451bfa37e11648e3429b853610ca9f0d3e10a69575e2e985c50a6157561658aeaaba7047c0d755d1803e004405b55cf81ea04caae2c1ff2b895736303879eab933d0417a8f071dfb092476446d9ab923bf2278c6210db10b7616e84f0ab9711b48fc4aa58dc64baa2c3c5871549572612b82591e5d448620e86650cb61d6c2b04e999d324a0a78dcf1b2241571e20e86650cb61d6c2b555c3ab86481c22c922aab8b080c14a55c388c6) (ReplayFast.packedGroup 6 0x1bac4b686d3242d256632d801d082e0f24a30837312b208dc4af8225226d228645088b1923222c4026897b294223560fb8964916317e4af248a19142041c46a892f03ea22c44a048d5a9420134458c5f9115f1cbc4a348a192ee24f40f881e5145652844d648798116248a435ca75020e25023cac6030ca6005401190f907b21e541ea895501762574084905320ea09fc7e04853882e214c9578f5f083255047bb48698e62280a433c311034a0c2a429c8451499213e499896903e6291a422c4191ef2105cb0d40b18c0a02c425d47c78836105c3e34841908224bc0f28964908307ac0f389188d3317e43c0841b083a1a623ebc01d002a4d4401547cf8f9e131425f901a8f9f450c26090208f572984a7389ec8eef289c0f889388e57000475c8f9b049e3c2a34cc1bb0d311c8e16893a68de7093c11d91468db318642b146d5848e2932365c58f0b2a2502358c3f128311ab68c590d104fe3f6234fc39f052511a61f7933288bf105c234845508be4852234c419082e47dc234923a8d3b17ec31c46998c361772347c3f725a11a2e2e09282809b57bc026464784f23fd227fc65b0ca61ae2278d17b08b2461a123c4170832091c220870d11511106ae1846108e611ac8f74247848e110226cca7b0e6a282a221c43d1b91110620c84170882117423391ec8883106420b91f908b2487221dc60f12e1109e1fb9292875f17dca8a43338d7621e2123c46b048d0c0e1b48c6c85ef1cbcafd42e9a40218cc90c42b38c5e18ac957425387921022125d1292bc5091e20c841708de11848f541f98a0603620a9c333115d03761e69460818f0f344e94091a8fe53aa02bc52f174614c2016c24f0059014e86980a916e9014681981d7214901162fa8636805b00141299168800b47341259192800717e47f84001800a000c0228f7b000258349cc80511e520c0c7c487710ece00b2028c76f0eee00b67c786a11efd0016000939907360ea4aef8003000258349cc8303000a1abc0169335008b58a4000402d8002583400286a500062dd40228f7e800b000c000960d16ea00141d6839b0b9e0e8c02280511efe1a7c15d90d3005a520404e805280a30144001800116ea01147c7939906061d947c4405180025834350800316ea011477f8ed7048a3dfa01bcf6d097e3eaa001c001000600dc79580012c1a3da435284f0806f000c01b8001273207fc34586b10d6a015a001c0012c1a1a2c20b87850f06000c352933f00022dd4266936521a5000e000960d000a02440018f071d921a7c78784bf21fe500442740038002583404880510d3e000a028c05100025834347800504863b9425f8443109e21ac9ff815281231ad4000939900af0eb41d783a30db20964ae440539c7a0122003c059269d0006048800100a6000479f8033000e001402b8f6d0ce212142138845114e037413693c9018e3dba06ec0011e7e001c02b8f6d090a00cc0028671084e210433f840f0f0a1e0c0ff942f27be005433486a501ba3b4c7b9824706063c92063c7011ef1015e00096270e0e3de2003c057000e000404880c71ed10376347869f0d421a947b78f751da61aec38d81fd0f55031e0008e228123015cb138f0704864e4c76e405784b2015c9c98efc80af000477d40539ed200de12c8efa800f00047b296271efe001c0008f652c4e3dfc20c87850bb20ebc2e785c703fe1a2439194392c2d001e7c487650ee23e3cb108f7a8003000402b80071efe096477f400780ae000427f867f0002015c3c2878303fe001c33486a51559001e00a93df0002015c7c180071f0e1aec34b82b30ce2104400283ad0736171c3c085d50532014c79493f9236e39dc29a8f890a0a00dc53d88d51ea9014e12b8efe800f000402b87011f2100061598005000e014c37d87010122121478e80011cca147c3e740918e023eb2029c2b300a6121424380911f36172471c4091800e0acc02984870122172437e8e4281230acc029848503f1014e00380050122014c2e48e3901ba10ec70f4053800e0acc00284411f363c1c0008e5d0a3e000e1218edc800319c402984c109b243c4434886700060bdc973932705d200040638647058a1b52220c007000a10ec06e82591c9910ee28f8f1481bb130434e884f10d61362048c0070566024421d8f071c9a147c77e409181ba015c048825901060eb41cd82991f3609f466f40dd800e1bf402b80910d0a001c06e8eee8877014c2608e1a81bb1e0c28f8a2d149e130473240078566015c04887850f0207fc06e84411f56172434286eb1c7e09b47878487000e1304730843b0f06173c2ea825904ae090c7cf8f351dca439c3528e570ad63a5ca5f8fb10a822952220c0570566024400284851bad037602b80910566037422082b3097e172402b80910f0a1e0434286eb04da1a64356848704b238b2356c4bf00ae02440028dd08d33001c71c444180ae0244159871101bb12fc3c2878303fe19fc06e8a6f0cd1037625f86a5000a0eb41d18dd1090a121c06e8ee11e160aec1528d0c81bb172406e42b38d5a3d3c1598f530e0e3d82159c0571e860acc7ab84bf05663d5c34b8005088222c4429805108850ace159851f1d9e090c77b44418d5a3d3c33f8057012200140ff8dd11dee1104347869f0d4a3d5c76786bb276111063c287830f0219a42818a6b0d963d843808f570d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x136c0028a910f4e1b54272862d0c521f5c95783a30736102226dc0051522117c3d386610cb6005401186f9295602ec076891488bf28ec48a84db12da01240028a9109ca117a4c9c4e501d5136e48a84db12db001454886610cb6514437c496594c229342678a6e89b7012426d84cf12da079c4d14951a17e090c866494181be03aa49ec42105d123c6068817291b3291c5168a2b14b11f1e31380490ada091a3d5c37721f5009e1ce92c6800b00145308027149a135422fc419082e29d43808457a40a1164914443b94c213445374027804e01363078a6e804f00140268a3b004e1c1437f843b0e06115c44788c703ea07dc48a8987129a37544e187aa88af1334313845f1499013601383c9009910161e484048877291c6ea8a2c804f115c013894d03ee28ea013c4570e0a001420580270701013638286610cb6518437c40278c42009c00a83ed109210241e68131009a10eca85893e88af1bfc381870508ae1f1caff951f0bfe55e23e4d0dd221e091486547c78ca619943a480150816087c1bb87c7152e1cc450847c78cb6007411b927722c208fc88a44578dfe1c0c382800508ae28ec32986650e9213340f7855d0f2a1f1c4ce8a0b149228fc521838714891f1e32986650e92188420b82470b3e282c51a8a7b132626b4398842124311e5620b841d0242250222bcdd50f92115c2aec1f5130d115e00a80230176106420b8a2512ca273c0458a2108ae3fea255ca9714222d8c540428f81ba1be2002c00513322452002c0050f8e1c1425540058c42261c0f98951000a138c46f88f111b223e4578893c800b0a3c3808e1f130e38b44a88417096e07cc70f8653002a0014004821d043e02a446f88f11ec62362002c005049a464a002c0050ca60074332824f047e44742ae8747232d0a3e4c38e1f233638b420b84b70c42194c00a824d0012087410f80a90f2a0a3c46f88f106f23cb2716c653002a38b24a8ce1f0ca600544a88e2d8dca1bf437f86fb233638b492949518836105c7b8895109c61c1446f88f129424bf2716c21d049e0022711c0d1084d26ee1f7950f1c4626ec4d689932596514a711c0d12525387e70f84cd122a23944c34e1f922a263426686610cb61be406880ea931b07a44e048e58836105c4724773946a1794313888f118e29ec4c6828903de273a3b6c76d0ee649e43b491e08ee71d943b991e88edb479c93f876d24ed13663bb84d892a3106c20b960690d7069429a4841964e149466a46c7908221ac4a845db8d8e176a478c1f511e1386e50f8753150d374600082949a1b29d4233904a9823587cafe4c01911e231c3d5c7ab152d2c8e00083ad07360a52482c585120925fe0a2900891cb18144bf48df91be07a4472492f964641444974b2383ee452a556ca712b192a2e47281ed11b129ee51281ef134528d64dd81ef146929d620c841714ea118c8494a758832105c8f5846d243d131e21e84c694bb16a4123493d8b3e091a3e4c3d90f321b8c97495788957277c25587c8805b164c2c2893c800b00b40024a598bca178c51a89df14492956313946f111d294e3708dd4948f17942f18a5c9463105c20e85fd0a69101e1b98406945b179c2f1896c927f164c2bc893e94571e8c59386530cca335420593cd0da9289e32986650e92334c3a34a0b883218740b0950b2b8d280e05280e893db17b44eec735255904ee30383db1baa04ec4ee479987b21b8c3cc49e384120b2c86649df89c61f1e30187c693bb1b8c4ef4919923246fa150c2d1054102c620d84170dca02c24bdc027002a0f5c4bd49998836105c30284e312ff029c25a497b814a55fc09b81ca92ef38c49dd495f8ca619943a4874d12bb17fc4acc7a30dc6547a4a3c3db0e91074e1ed81d2880b0dcc20249418c0214d249bc65b0ca6106420b86b70d72248e90984592471247e3028c009233118c23691ba91fb1cbc45748d5a1b2090c86348b186f2102a457c3bb28f921e61e092b516c521a62998749082e10742ff852e8eef1cbc434443b8cc2194c00a80230eee21e421d81c30f2a02ec3758fff115e07cc49186d3128d22be54586d313c510ee4bd897f0a0a255421d89711143134414448798eee1984329887912fe141437589550da641d243cc777002a008c3ca88af017607cc43c8fc08eef29644b681f3126d141602687952942246446a897a8327214c20c8027002a105c099819320ca418428288b10f2a18b42fb906908a61ddc024486b908226640f8891e8eef41a4435879508324194330865b294251443bb84bf0df241da435c41720c2005401180b51f82121c47e4795809a1e544a081f1294228c23cac1f503e6528449745058326009c00a81330a0a25dc48c886b009a25ec0fb896507e257943ca84088a0b009c00a813300461414435895912461cbc4a38603114224da4acc1f3115e180c3978a8a915f278c00a802314b2228605d808b1f8121ae20b90610cc2194c31685f90bee41a43759075090a1cbc52e4505882e41843308653127a07cc53a862d0bf217dc83486eb14a6121483a41938cc2194c00a80231142064c0e1886b0a0a24f44ee81f314ea17e42fb86eb14f6294c05d943090d7064c0e18015082e008c7f680bb0bee180c43581f3115e24f20c9c6610ca6105c4bb891912aa14140c98109238625744ac896503ee25ec2fc85f712fe) (ReplayFast.packedGroup 6 0x1e64458895e806b0294149402d922a0a3c548802d004e001432d84190cca105c25480b1014a4b64513897b286e55fc2e0875b14ba012c25591211c3649a490691a524d649bc7fc8675006a0844385843b249112ae1478027095255fc2d4404b883215b402544a9851e115e0ca8a90805b009c1478a2b0f461412013c02d130e0a3c54881f3004e2532059c37324e100b6515802c80730fbca0e402d88ae00e4013828f14ba2a4405984cd102227440268a3f149200b414444578072009c1478a5d11f1012e890893e807302cc3008cd30096194c515828f1522291c0dc8039255e182c26686650e924dac2b68c010c4d087611e825522b1012e3008cd30ca6199420b841d009614b451587488097204430081b900724abc013828f1522169c30e8a8a804f196c332845715e2009c3ac84a8804f115c578865b0cca009c3ac84aa804f196c00a8653043a009c35c88bc804f115c5788e1b0cb619943b180150ca6087401380b3003a008c1bc804b01b212c426d957909fe49ac99284d889ff02cc01380150ca6087432d866508ae2bc43b18e1b0096008c00e80d90962136c147859e89b7008c00e80d906f20a3c329866509fe0694273932509b513fe883823d229d12c61bc8af107e20a3c54886530cca15b453884b1033e077c2e0936b264a1d22258c6530cca105c434404b95e20fc40c1828f1522105c20e931d2526068c0cf85c10a5e29c412380050832105c934903d24624834019804a89570ddc0af834489530fc432d801d046e0ddc0af872a88af0054329821d004e02cc266828f1522115c5fc84a9144e12ac26c890f0bca23a4af588cf10ea270430889050c4d12ae1bc8d9c88af009c22b44a997f20f3401380b3002a008c96a860719f602dc25495790f3d115e14788df1521096e2f281f9907e15e4a4140278ca602cc266828f15220fe432d866509c6013446c86b903f22bc412d87a30f8e223c4638457048e16643a3802688af274451f94e71491009e3298015043a009c255425b95e202cc27180050cc2194c00e801500461c3c3758a2b264a02ec99b41f98ca6196c35c8a4d0cb619943ac8419082e24dc70d837704b5009e1e4802710cd06564a681f3130d02ce05984ff149a091c1478a9103f257d400e841b082e008c0ca95151ee212dc2e080830b3e16a457880eb01be261c0f489ba832b02cc526828f152207e4afa845709a603b453584ff0d920a3c54885e5032a233c3dd8a4d08ae134c04781f90072020c2588671255d1caea0d8de68ce30a3c54885e509fe293412381f92bea194c33289d912e20f140e381e903e603f44d3893907e2187496384db0b3d115e364808f09fe2934123856d051e2a440fc95f50072115c25892af0c162a5c2f294830329115e27f8a4d048e15b41478a9103f257d420d8417096a177c0268627111e231c54b81958f1e06541e28954816713fc52681f9002a105c01180b308ae12da27fc1f9149a106c20b958f11ca115e1478a9108ae134c48044578832105c53a870708ad12ce1e68de683f313fc0fc433384fe09e48ca41f9800a198432987150e221e8c37540398daa173c2e381f900721c34429403983f20e6c1d195910966106420b872b182211fc000841700723bdc754827b13a100e600284c50ce200047cf8eb51e0e00e413d8332898b000412c82551d4112ce0fc86610f02194c37584c509661e0420c84171822213e51f89d10da62922262c39b0746224a259c72b0e1a3eb20fcc005083225047c38f6503f239642628a6e83f310644a08f65082e23040fc8f39109d07e620b80010012198432985c7083612cc1cd865b0cca008c0fc94610e0e3bfc1278f7e928323041478a9114de134c47c884f93320e6c1d1828f080601242e783a30222213a460c28f152219843c086530dd6001420c88c1128225b44eb899d134609ec77d84bf1e1d268e00085cf0b8e001420c841b083a3af425f8eac933b0004004827b1dfd25b600084d10012093477f494194d6293c36989d8918310ec7c1428f8f4e0a3a3e7c3ad1ba10a3e36a801d00460a3c31689150f9e52aca5089408f9f0a3c2fc8653000a1b5431685f70cc21bea147c28f09ca2452147ca6f0c76186432d8665051e1d643eb8e1b0f9d1f5e1bb88d28f9f001420c925b24fa12fc921428f905e0a3c4a6898703ca2702080c419082e040222fcf391eca119c79f428f83721b5400286610ca628ac14792af0c52117c68888e50df71bac389445f83720a3c957861b0daa18a406e83cd2506001438a840b08124fe41f6801d0046037c480801d0cb608e41d78005083223040028419047a09343e7911a875f002412695e6851f0f341d18408800b198432d80051522117c1d787a7051d0ebe51d80051522117c2fd81b9133a4abc37d8853000a2a4422f85fb073607444b68001075a005401187050dfa0a541d780b68df71f5c37d894c933b1bec4a680051522186c51d87d783d627023bbc5eb09d60424a6a46fb800a2a4422f86d50b3a3524abc8a4d0eee2c9c54b8a4d000a2a4436a845f0bf61ddc37d862910a51dde22f8005152206e436a8419082e1c0460882b28df7001454886d50b3a117c6a495790832105c3bb921924b2114c920445f88be001454884df075e1b9437e8417083617dc25a92fd12da1bec686804889b71d24518445f88be)) (q (ReplayFast.packedGroup 6 0xfb450689e9143627d410081ff058a089410490bc9383082416290dc8ddb1bb402582a7054a408a4ddc25f265925c61278970847708040ff823b1e0e3a8411f8ec8847708040ff825904763ad24b8c971131a004c010801b040608141e783b1005657d405d49af9fc2070c82c497b92f609fc13e90d892f73f4c13d8fe092e325ec4d78971137526b67ea823d1f9125c61e489ad040207fc4b88f3304f6090c86549bb881226be1018205135e0ec40ff82010c8926be20081ff040225a645e865d0caa1ae24b2c9690e6225924bdc08f25820f24506897b135b19543338749040207fc46ac8d5049a08f489149a781a20ae24d1d05520b20914838499da18609148804979840207fc3e4494fa1c645bc13c8fe6924f254411e9116810b080c10283cb2b8a02141d84917929e26bc4bc419b924e043448b4199833606640c8905c92e704144b949998bee523a4adc1070212256a495c99906a20d344954999924e0d5c4fd498d83721e041ed92c0930f197400d93050acd25ee3988a9292e3271c39889e492db184430b8e0292d3281c39a8a7692cb1cbc500432785a20c9a4afc6a30ad10bde2c282f692ab2b5c2688ad4929b0afc95386d48f9f00041d687cf0526251e37e86749283005c00680b4927f0fc4a46493d829a0d4c3a983e9253923a600b800d11d124e621e945e926f123c2dc85089267186c422492f87ee232223cc26908f124561fb80d103b5243e1fb88a2920b162421085e90a212406163932a91f317a4210849491d3186c39580cd03b923965b192e129e9237e33d881a91b32aec41548b5879a17eca1488b5250523069498f090d3122d69a1886b19a1228e30d88c9000a077a449c8710fd10c7618e831922490c6e84a831b211521ae03b803b000921a6949886787260742429c5f90c360f6c94194292a5e23240ef80770009214613088a3259d213e02e9306908f13ac3068544908b17dc270863a8f9b05640b180968f8f1afc03d847c800b001494a40c7800a031a3cac0051d1d1e160028e988ee700147394763800a2d8239cc00525151cae0028eca8df7001442846d5800a3a0a365c0051cd11b1e0028e868d3300144e94675800a1f32338c005138919ae00294be8cd300147104665800a54a2092c00502491986002950c8cb7001497b4653800a2c42324c0051169157600293088a6700149a64505800a1ce227fc0050cd100a6002802889b74c1432b847c89b3136481d84c1245d136625f84c3206113163d088411a7112c62919316895713ac22fc5eb29a9115e9cf8343046109462e785d51ece5862127c24f08ae000477982511d41115e000824d04ae3a92127c4c5049d007600e956d17d1106e0008ea0849f106c22f8f068477093c11d8edc887710ec000845688bf106c000825908af093475a443b800209141278e9a8837001420d87850f06173c1d1841d04021a948738f010cd21c1c9c7866b0cfa1c04386843b26ea115c79c93931e7d115e2338001049a002221dc0011dfe3a847878f0b1dee3c4c78c81fb0d76103c34a871b1106211c2338f80883b000420e824d04863a6a20ec0011d9208f4750441b9e3a00041268ec488332c1ca448d4c882f03d4959839325050ace27785970a590a3e00283f304c20b647578eb7037e56a49af80291e1a4fa2123c3c7011653fa04bc005012e4bca0cac005013e4052077c00501de00aa026cde30ae6377201bc1b1191a192460e401d803a2f340f98b5c803b07a40f68b4a800b001432d8665032a06e401b801d0daa166c2fd8d492af21d64026947f0c361a6470d92af09b23ed2026c01d0092065401b80051a9255e436a8417122a2a0450889990e6a29844b2893c803b0a3c54881ef138200145058a87032a00dc00e856f150100760ca8037122a2664ad6804d0876189c44788c7104e065401b828f000a2a0400e84eb19f6335450880fd0e6a374a0cac19515221b542b680050b3a166c14789871502079c4e0947f0d32287c70d8a9706b256920cac55d051d064ea708cd4829f0344a52410190e2216a01bccd3000a194c33281cf128e1e52002c0051229009e06883f725e9008e1fb944c803b2a043e58a96802b18747114005949a001454882470d9629742d38015032a091c01381b9133255fc3008841108a4abc21d860b0c3a1dca00ac005048e169c54880270836107400a945b0c3a24ba00ac457000b1b542728015000a008c00e81010565008e0138a21126607c44b440058f421b5427281b91a222664159801d0cc2194c37580050832290442780371f05007620c841708bd005600284e50daa198432980150bf634444cc863b0c32169442086fa802b139400a8023095200744ef8b250175007600286d50c42009c32d86530832007433286c728a2186c31d85f50b4a1d1ca8581930472496493d924122c211740a744a989ca03b2147c027147502ce1e381c681630fb4059404ba052553c8d9402d87de4b3a013c915005a009c1e580050cb6379c02583ef04c239aa025c28f1522196c3328027079600b46f3875b0096194c00e8015082e107411c80b107e22bc420192c71c36087c4af84a90b8212ac26c886b0a5912ae8af9113047646d2254c65b0ca6105c0ef8111033e14cc35c8aac8163009c00e80230162037c05280e28163261c147898d1521012e01680270f46) (q (ReplayFast.packedGroup 6 0x267620a8411028a15122d6c7290005143628685ad0a211bce379899c933f0a2c060498fa5d61d0c738498d84c20e5416f8295257e00f401449899312485422c923a931311b423191f6930f104c20a880e93070d641ae8353171525a60ca937901010cceadd8332921f044c0ca48e98c36230633481de916f057ca5281a70192033409244178372105c2ee48b587b656e2451c243049a4322098c029026204dc04c956490d70f5c0e8434f869e53423e7c0d105791f363e687cf16a604345d547cf820a042460747cd97e22e340838d468027004c3e747c780261f1a3cac01310d51d8e00988e88e73004c3e6472b8026243a37dc01311451b5600988c08d33004c45a428f80260a3a0cac0130329025e0098096800b004c00240c78026031a338c0130f2900be009802e840b004c102466b80261d8a334c0130e711996009872a8cc7004c37d466180261b5232ec0130d31196e009866a8cab004c334465380261992092c0130249192600986608a0b004c32d44ff8026194a100c0130ce107fe00986488267004c2824085802613fa014c013005101469dc879a803715f404286370c1604cc00d8def1bf6324421e83bb03ce2cc460f92a11aaa0d8c9508d550e6215f429c80510efa22dc45c8865118e20fca3585ad1be6151409094c280a303ac42784712439006e2be85390036326c21e84cf243a1124983864d0d46003492284352b95006e2be808502660f94028801b1c0a2ce468892a119c6356436982cb1965014629c8050826714e46408db31b760146267843d243a509c4278050810b15f42ef85fb0bea02146058dcf1b6604cc6e140858afa07fc61a8c1f18560eec397808528d507fe2be81e7195e32446518133a8d21cbc042c42109d64cc200dcc9b1846079c6dd4013840207fc4b4865d0caa1ae40ff82010036004c7a0401b946e198c00d83cb0266198c1ff808492f3072c0e6839312e717040ef40138596004a301c60328cd25962f2858f0c1e134c52a49578bf60f7a4a4c61b147a16743868044928717d42d247d186961f4249dc61b125317e42729376924b1104024492184120bca48dc6250011245e1e987c4853b0a740e547c9878a539c369947a843b08743e449118bca520c5b1490986c622ba476c4ef0b2e159235ec7150d7a1c5a345c68b03bd23862f6810d0a15236e006930689231b4c24846c380f6126c36148d78bca1cc445d883e90cf0f6cae6485383ba076c2e08866908f0044006817c8f9f0254329812527651f1e0de86532b511e1614b8747a73212da199c3331fb51bb64e194868d8f15bc42342478be2091a250c10d13d90f7600093da864317d419043c3931a214a159c5f505650e9e0cf9404863b19ec9b440b5873e02d2185c4a10f8d0bd67848e7885b71dfc1e1429ba25a0a6a102c3d30f09080e1d382da8183000417a40b5875a1b1a012c3ed1091008616f815926cd004e4f483dd040a27a400983cb07ae1d1c18588ed11b603040fa89088027004c10181ff052602944884013ab8a1b9410181ff0526004c01080b5004a1d1c185c31d0dda245a012c013004a27d4a3083ef0f9e0c2a3a3c95713de07d406089f0840b0b2410289e887bb0f641ee46ff81523b6a102c205146d1bb60608a36840b0f2cae286c9011e198c3838201040608140ff824f07620ffc45e46638cba195435c86628ccf1bb482182a322b900d61eb80348cc7080410e8978810b021400d42ef869a0b4417743dd8dc65712185c3ef010908ee27c943e83371bfc15e417783460e0a099d5c50e0e08ea060c0c11292260c331817711ae195400980250cce07fc0998e9482ef0c2c33180c11292260c1fc865500260094333874902620f743a3929102ee25940cd8e7f1d024b041fa891a861703044a4898307f20c2c47081772a16246a470c663018225244c183d11df2235e0f8891b12e6235a185ca930cc603044a4898306161d1e32a8013004a199c3a48131252225944e74663869603044a4898307f2195400980250cce07c448d950b128624a446b85f307c20054492897306fe04cc3a3893b138a1cbc49082c7115d03064a4859b0cba199c060947f02c21d6c4c340c19306079c4a483b90cc6195433389b711c217cc27283df255217dc4d4874728d21cbc46787bb13121bac9d5820503fe514c0e3898f01fa03024c4c99f002600844e8898901761b4c0458ffc93a3080c0ff9289052e263c0419452923707c40f3891a939f066c82f49c5840a07fc06048e183ce23824dec4e113310c2e2f983b9040608140ff83d106160c2439480fd0f1a233c3dd946d052525264c189c503e2079c4a4947f137927164e28359143527164c181e703e22a4c4a48a83137a244450d875312e229f44a9c5f50b3a254a4b9c5f50b2e254a4b8c5eb0e5e15cc241495389ca4d4a490c92103e2254a4adc2d129bd24ae2f28ee28c6b16043a9877a864318642cb8634863b080410183f7134d066e18e819b12750c764ad89731401074e30381d282ef24ac4fc8a1306c224a200dc9cf138a25c41f783ed07e20e4c32e801b004a199c10281ff0eb627a44de89f5058a0c740bb83790612049c20587a31df10c76100831b06f22524112814321150c6e4e8831d0636423a18ec321063a445a4e8d173063a42524e7c97107da286a4e3c2c5041243624e2c97107de) (ReplayFast.packedGroup 6 0x10544d5845f1321266e3068987132f07bc5194987836a07bc51485bf13f925f61fb866103b525d62f58a1292df006c3098a668b7f1dfc2078415082617ac39b85be91df103c20a84130bc227d22b8c5711295238e43e83f50c02076c94981690b9a06544b488dc90fb033495d4571831615c4292898503da104420a860d0a8a21f4448887b118e21640fb88e3147223bc4b5c811122523be52f92d5010654bc66a83db0c0e104420a860d0a8a21ec42c85390036103c20985e3092a1b243cf935b0a4e3d247a281fe91c7103c20988ef135626e44cb88e30c021794408957f25b226844c5808312cf1b4c24a48ef8c1a259c5148a3311de334c2f2957f13fa189c4e683c1099a539c3c78a230d921f14053884507262be494949678c1a25ac31389671206204452884d114c525ae2f185e51481259e30092d9079a4d642668913032a251606680ea91bb1414978487f8b9a25a2422c0cd144d1b561e683f10da921061f889732641203641394e08f8713444d2457180362a3c2078415082218340fb85e1130a244c51c881114be29b42688627111a223c43288270a8a06142844329844a0ca2292ca8f003715c4292880d13de006c4c285fb285a4c841e6808301fa16b452f87c5122516b62078415082629122b8ca010035149642285710c2a1f0c2d68525028a252a292c9ef0ae21f0c30a85ad029a28741f6813d003617b40d98a3106ee5094a908395152a14941a145ad803617b40d989ef081e1054208854503fe21ec3bf8827152a16b428347c38ae6006a2b8c01b0ae2266c2b987c28ae3006c2b889bf0f8720344f7801b0822104c6689343017e04f43e18a6c901b27bc3d38a4b099a18f42b689ef0036203431d860b0c3629b44df84cf036a297cafa89c5152920362fb8a6d099e297a292c77f0ea21ee200dc01b1472149453f8985141a21042ce894b101a2a5449f81e5137d20362fa8a0d108216744a5880d150a1dfc2f989d3105e26fa420c7a70c791ee620a8411130d14964228a7f0f4e2fe41e685fb0382104420985250c7218f44eb894b1496182c266857f133a29b443f87b90992030ca3089f68a4b334c5fc85fb26420704406840f08221494420852313ae252c5078a95028a1cc484e942723e52116542880d93f6165c53f89ef13f625ac4b394a1101a21142cd856d11ba25140838a9513d61cbc123496b93f6165c53f880d13f6166c2b688dd128a25ac4f289b8928b27944a248dd91ba211430c85f913e2133431d496b83ca2032422c9130c32259c4228a5e92cf27ec2cb8a7f11bb20344fd89ef0f4a15b44f28a94901b27bc30c896b11ba13344f7861912ce17ec406496791ba259c267896e91bb27ec2cb856d081e104c51f8a4312ea23744f885e912fa21cc42e848f09ca4eaa521c9ef13f6165c2b6840f082a104c2fd942d2642020c07e8a43120629162f48101891e04042844a4393de1e9c2fd861909ca18ea51fc9ef0c3225ae4b585fb147e23ec272880c947f27bc2fd8619147d25ae4f7861912d623743d388449483296c408890c92fb26dc4be49f18bd227bc4fd856d081e10542098b5100061b2439489f0947f1e9c51dc4df0c7526de2078415136d24d65288bf9126928c63d389ee945b103c20985ef2996539a4fdc9ef0f4e27ea515c619144927be51c801b945a17dc00d8a4b130a137c0f381f1122626fc4a5893b26a6167454a8a2b14fd07fe20a841113dd006e0ff8a4b146228ac0e0801b139e29fa0ffc94b149628c4515801b14be29fc26f92a903d626fc489861b0f8a247c1c981e1025607fc0ef4a37923e029c6ef4a31946228b251ac7350a1928c651887a1152928c65298a94945b006c52f4a2b8b122742513c0c90a0a247a512c5f709be18da476c61911d91fc601f87f09443093c2ee4a1b88924c1c326800d086927a621a82b2803727a400d87a113f7283431e401b8036286c4fd89bf152a252c506877f0bde4aa44e98a848037286c4fd89e908fe0fe45258a0d2552006c5424a1fac2a158a50dc61b13f627a40228a0d89ca244a4fdc9fb14fd282e2fc8a0a93f7283450d87a1141a27ea50dc9e908fe103c208920f246610cc218800d27c9284e207841516c6284639b9330941b280453f4a0b8f4218e2500c589149527a62078415082615b45058985141a29fc2f48a01137e07ac4a58d49141e274439a8a950a0e1e846ea92d510e61b2404189e8940328345058985140211fc30d8a7f150a15b420789d10b4a2a546a4873f19aa52b45078a1d0eba06941b18753238128364898a0b130a16744a581eb137e334c507836f098a3444a288a9513d627dc2f78731058e0f8c4574a0b941616740f8894a9417244c2b68a7f13a22a5449d81e7137d261e4c39412940328044894a078c9e11f2500c5970c3215b453f892913f7274454a49f9a56a539a3cbc431225a1a1c3cb49f5a7da14224f8c48d0202141a46dc8db086527be4c3887b0a8927b6a7386d3119a27a642e849493cb17cc207841528d21cbc99849d793ae26fa4efc7a72915276630d85fb0c7526a62f585731351275e34c898492c71b24433492d925a28a4a72896293a706d420a84130c2a1604407887b1339274620784150e5e17ac99887ca939f261452f89b3122527162f589a8936f1cbc2f585069353103c20a84130efe1cbc2dfd4650b7d)))) (q (q (ReplayFast.packedGroup 6 0x1e8ca12441390ae0fc43c483c910ae006c29281f30bce06cc20a8413152a252c507877f25a24ae436384768f13215c1f8801b0a4a07cc2f381b3082a104c54a894b0efe4b4454286c70af226a441487b914fe233c3a992b921d6287450787290f11215e00d852503d226fa363c6c70a4902c627194c88037006c0588a8e88230fc430e84110d61078e30e865303c5103e95882ee8163261420788a10161188e04d80ad0051143e0e7839325a1103e20780b10a1e539454a440f8162103c287c5930b1e24c2207c0b1081e273c450440f8c4a188c2f2877f081e1054209886310fe20ac42b850e90ff189443181b510fe2282287c48f010633d43ce8a7f141e27ac1eb94f9081e105439b8b63265e143a450c58514fd1b1e30686c690ff4be40e78cf511ce21fc4c54893839e33d443fc3950726027c04985aa90f7247c05386052a92044c43f4873823e39f43ce819502ca06a20ffc1ff2946047408989a48f5b187427786010372077494988690ca60e8c3d648638da628b2406c3d7293907fe0b092d1294625e41ce8393019a4a0cac48194832718744d281dd10e621a2058c01b151e064c2f08a7f130a02c44068193152a178c0ff83db1472073c0fb894a83ff25ac52f4193816226144068a9510c626140ff81928f87187435883f125aa3354208c79503bd07fe0ff894b03da26fc208891283ff335407e92d5081e2bc45fc89bf14fe06d430888ef122620440ff890e8327218c4c28a3903de07dc48983db1a1e21ec48e89a1039e26ac3e1819290f74b54049952f19aa1874329894b03ba033448741ffa95a05940ff8e8c90e7024c329486381622a12406c80d1509216e30788a0901b149440689bf0bca244ca858a1d0c3a388c4fb83e7082228e44e8835914fe55fc66989eb141e0b1c39888ae882320442088a5e901b06d430881ef03da271451c894b17f229fa363c60f14c9104600d8a8f081e105430e83f10d621b540ef8f0914da02fc53f816b032a13442089609101a218a2d6d4e7058e4a8a2b8c4f702d6046498941938bc6103c20981932aa2123a0c9c40f082a216c43881928823104420983898c1e1322058c9850a4a15c44b780b1071223ec4398cd501fa048448195510b590e2648686c7071221ec30688fb10e6103c20986270512223c473885907ae54ac247487b8036242a439c4d111fd0e264868121023e1b1c4818a1311d502c64b78571003602c45fc94e525f2073c67a83950726027c04985ab07121b1c52d85e315111b1e00d85e50bde295a1c4c0830036103c20a841307122a2452b89b113c21dfc0da86150da620ac42b84948713020c20a84130c1a0e240da89970efe07bc4158857133516fe0ac816303290e261c489b88b573b0c4d285458cca076a058c57112de02c42a285ab0a4a29fc66a80fd081e1054284887310ba4b54041840f14da02f452f45ab803626dc53985e914ad151600d85450bbe16ac2d99587254216fc5444545952a151407e840f082a29fc284886d10ca0e2408f801b0d8e25d450246c7823e044c08e80fd08221b1c09e899d10a72694429454580361054208887b14e629e44d58a510c1a0e240e5897907ae04f44ed854525be539a43dc01b10f62a2452b89b1125a027c049889305e228ba496c01b081e10543ce81cb140a0f5c39b89e10a0e4cbc6a248938036103c2098083013e024c052866513c2245436989f3092a38a444c487b952a183420a841107121e740e583d7112621ec2a2813d12f225d44c84893881e105441388c70a0e1cdc4ff94e713910e2604180a514be27ac207841313d90bc63328840816315c44b7840f082a10440da86150162259c4db892d112624d44e58a5b05e2582404183890a8a21ec42c80bd14d10e260a684b314310bc62078415082603f408f850911de2824439887707120e3c42e87bd130e1cd42d6848d04fe0bc24e5c967136e103c20a92d519aa52b407e890f0a12272c4364935925a25bc2b88967136e02c40c1840f082629e449a92d519aa52b4041890f1396215c24a86c90f4637524e5c615036a1054208841310ca20ac0ff8544912702c44498a79294e276a449c967136e02c430a81b5081e1054208889325aa3354a5680fd121e142447781ff2a8e21b2449c40f082a279c05284b301c6582450c80bf01fa55ec4498508925b25bc2b88967125a26de2f085e314a124b62b8896f12ce02c40c189b710da265c207841519aa03f428481ef125926de4b380b10c2a06d420a8411082621944158545139626dc0f78a2293974b544cb49b7936e33544cb49b7810603f448781ff295a261c2d68a78930f134453441ff881e10440ff4967816218540da801b081e10542088413151229cc52b92d519aa52b42f4890f01fa14244368865105615140ffcf3d03ae017472940b18c2a06d400d840f082a104c3bf898725421e744e185df010620ac3dc81ff10ae23143a8813d029a02c44cd81ef13c2259c52b499b881e104c4e68967144502c60588a1529ce272a4c3c7870efe18540da8415082616fcac38987105607fc436814d136e12cc50b45bf803629cc2df8a0492df15c400d8605122626cc40880a725424b5448f9549022621fc4cd89b1151225bc5398a05036a16fa4cdc0fd1336267454a487f83a20e4c4d281db10d2057443f8664934b03340648028933b) (ReplayFast.packedGroup 6 0x4ca424583831fd105c6acd8dbb147e302c6e7860f0c4e0a244478ccf118e336c05289e10b8a15c47828853134a05c2094c3d30252072a537cba9163a07b40f98c811816064e30e87811baa181c96a952f0616105c0c947618c3a06e43d487610c0e0f6c96a8cd52a5e064c08c9359082e13dc4e7c30b140909061208b1284434a4c1cf89cf10d1074e1108041007a074a43fc26110fd29b657b8adf01862ce20f1d51b03c529ae606925e94d31cbc59f486f80e621bc19b856694cf095486e423f847e00220f1c1731e46078a532c25904864562333c259049a443a025c66700951d6e3ad856694c7183ca48423fa27e447411f919290ff08ac43f80ef076118fe31f8469065a298a4fdc01113f5298e1f7826107960ec437e8b2290ff0b84116887e94c31cd46504a5f81820a4a52ec5c1272d296ea67821e94b30e9407d85328a57503c2954a5787e22bc4a8583810805295632892cc83c705cc77581e294a31cc446a475b89ea1d6a527d011250a1e7a526c59316e1292e2f385e1185529269e882988baf4fd42b0420f8bae083a3f7c1bd0fdd291e2f285e31769291638a86bd0df1290e8d3824322a11a1614c868505251c9612783b0841f175439283b0810300a4107808094830f041df8c088f2354043c84a3f8b262ea251cc5c31c551f5635087d4853710c4343829a946713bc2b08061272128c61f18d1c945f183c23a84d1099128b659c8a2989a62caa50fc39f25a11e160b0861d143e4e12057c0af0f09289e0de8e6c9447010c0d44a1d966e13445974a19ab0a2a8a50bc36f1609285614c8297008214ca509c3d725052816a038866940301fc23e4983940a260c5004a0f8b0a341a506c74b13fe49b2502c983140928260ba816d005128161b78363171128065cd83691a6127fe9b98d410e5e34f24fec593153527ee1718659046d27de59684d1166527d63078b3893df27bc6bd49f38b864f9a4f8cb1d168e1f2c59f49ef97463aea4f6c5e50bc22cf2281c7570eaa140a4f5c72f0a15279e849846d08c647aa0b8c1710ca614cc04049db93b627965d0834d173127866a195111b9d276e1ab83611a6d275e9cc93eb0a59274e8e18459239527463858296939f171404044f7803e13dca1f482b82ca20aa107c099041d272e2c285931789198630e83f72526077c0b5866091cb17842f18c88888b1cdc6444131826207a42228ac691370d6ca4f413182622b7a426c4d5081920ae0ad802889972b2c0f68a9e888b04c4ad889cb114e11144e5886313962fe459f813115be184494395bd168e23945814445823e0de473e879d013200a40b281a68847183c26894f4817b18440da80c309a211d4a7a888d111e218441588590996132427680bd0de21bbc21184211136213422249cd8c1e134448849cb82622c744dcc1ef15bd09062688b14826318744dc83d702620fdc130929303be034c32980ab2a96072a098c9b9048218741f881df02d61ac45788131139625aa098c3f11e120f5c06c8ea7001e04c4b0449cb8c3a0fc40ef816b1e1206ec78285331d4e4b64b0485c727950906120895b963a1b9e0fb8ab08d130b441a694ae8ad70d444ad4241a5a20e744dc897929460584287928707ae542c30e862104820df42b88cfb2542047c3ce87a90b86026401484e700ba15ac82783110b92568438b424182c226e44e594a32a16546c4dc862125a20e7c287861d04821a243d442418dce1d2c12049cb823e069a120caff0482479a344d28707ae06ec371860725aa219c44a829501321a2423e94768dcf06ec30392d51baa2c9c18586e728ed26e64dc89c9963a27160fa8ac6937f093486549b995e226de56389b183e62ac24d5c019001a04da079c01f01e6502224ecd33093a219a4d4c2fb1c2504ee04d87a1027506860d0929e934332fc31e499d8b121cd43be499ba3aa08b436543c387ee0f0a363c6c7057125d62c28ce485cf1fec1da83e304be0b9caa1420f815600a2106c20d041e25d24cbc3f704c20f5c4bc868b12fa19843328f1f25251a2e0ab81130d1501162ce804493230e4c753498b8842123a4c3c97d0b96044c97d49859ac61cdc704493187c624c24bcc3d72ac51fde3fb93c885e3026417849758016220a4b7c60525b65524990809b022619944be496b87e25072453c11d01565822416c78326311fde453882c8037006c3fb472d80361cb23d9c01b0f6520b600d882c9107006c441489b8036226a325c01b0c95002e00d800a8f5f006c3d7496787de0f2c13093c321f525661e49460929b0fdc0dd86e507a2098410a93e31c8a2c8c05786551d6e25324a5d41121fa230a49ac3d311d124c61f08cfc925f0f8c694478b8cc21e2a496c60f1771247696d888726b2026c334897c9227169caeb490d8b26242e1b488d69213183c70049038e62242247fc2d91de923ee1ca8ef491df546c118805f263923ae1fb892f03be055c33048e98bf650a4941803b11cf0fd4474807711912286a238bac90ff196c4c648638c0e256242bc6c508151ee62fb84df105d1b1e07b86c68f13335408992d52a5e25f404d86648d8f017c0be45258f4e037223bc1952ac1104e34384308037006c29281f51472215c00d852503e6179c0d983f10826252c9688a850d8e15e423b875d143a1d4c3dc87a31f7511de292801b03e6252c2098415879e)) (q (ReplayFast.packedGroup 6 0x1046118c3507961344201862706962234447881d118e54445fb943717fe051c3a9832892cf07cc618492190fa05a40ca80e2921336e4a738cc68daf017c102ca9f01d503ce96a809319aa0f6c30381b907ea21f40ca8505040a03cc36b8a048e8b33b47008a971c290e9e1f8941d2a7a029466d957f2c1217040ef83a70e891f267228654846f245471185cf01a20fdc0dd846925ea259c02f86f7046d1b563068908806b161c5db80350b0e1b5400a8b308dab161c0f68c908b0f161c52b8ab08b0f1f2401a86610c3a295c09888312a5e256c36a858686d30da41de892096a3183c6dd4a578f92187471180348f93295c3e48b7094af56c40f787c9006a295c9928ba8823704ac08d8b1094af07bc3e48ba90f92130c01a8b510c221f2452b8aa116fe2f2c4e5828896a307bc3e4803517522a8c52b46878d061a1caff4b4b944e54e24f0ce8516351f264f08131006a07b475193250f912cf6623883f18712cbe1f9934093fb08b41c0422f845e0af2342c3f303720f5c13080a5257e1a14416865b0caa3b324f0c1f713fa2782596c12b0237046c591c0cb019e00a243fc00110fd2c461f982bd2a4608ac2824b0786ca4dea4fec03515264c940f689fd154709845518a8a960b0f34b01935903292ab6a73883f19792a8e052869a95430fbca0e92ef079a334cb019359032a53640678d51153f1c1415e4a9ba88620fa54bc59310b51f0e045847509a205c6398812c806b00d40b88bb703e607b460f8c9116621f0c094861d2a1637ec6aa86d51b0615ac6f94a95858a468a547c5e310ea20cca7e4035806a2bdc01a8171151e1acc5c381ed006a3152547cb8714c707cc5f74a4d969a07a45af46c58b06244201ac171006a4fc4362483183e62b1a362c83102e200d43d1840b0d8a295a3ccc7a3079e1e643718299236e0a52418c171006a1e8c2058a930d8b1b14543455b83da2f82097c2c5237100d60b8812f149a00d43598ab0806b2934097803502e2156c5bf8bcb16e22e8412f94e7078a1dfc0da83eb119e2344418887505a22e646698bc508462ef22add43716fe2f2c2ad8b98949b05c40978035149a187436a86b30b0f161c5a38aeb10b62ce2359c3cd0d6529360f6803513fb31245268caf12ef216c64d49558c02334c9908c6901fa35e2450c4d119311f264fe95dd15ba2b244aa82888ec3298c62f855b84be0b1410487c8825f00d40978bbd16fe2f2c5ad84f5a9ce1b4c04588a083c707a45b8412f83e6164c020cc351846216c5f5403582e204c409794a12916102c1cf81e3014a55fc01a960900820c0454741e3a942102ca45839f14ae04c454980a5006a156c1809608825f05c409781e309ea04c405296090ec225dc548c70b01d91d86098957f04da178c5e58b9917420d4c3b0423f84c6037a0f1ca91025e04c40b883cb14ae0fc430e8f0903be1ac4201816b134a13fc1c081e304260a5c383870b098608fa548c12f2a16295e5b889d183d22d6a304c58f0c4d04be0988171079604bc30486b38252295a304c131014a5824abf81ed0ab625dc364860909a2326a304cb6901fa178c6578bd51945156e0f681312afe2da464d85e30c1e1344313888f118e274227ac131014a5824abf950b286e26ac5458263266d04be0f681f3026205c41e58621152204bc3048be103760fc430e8f0903be1ac4201816b134a13fc1c081e304260a4c14b83ad14ea1bf438385dd09ea15642ad86b30cb504be0b88a9102620f2c54981bb07e2187478481df0d62100c0b589a509fe164c1c081e3042604bc1498297074a0eb453a870706222654ac64a9383da07cc5f04a9183da07cca858be0951f26ac09b801f266d2a2e1e680a5006a55ccb044a8984be515a543d2ef07da2a161c0840a95070e7c4244a6394c630fa540cb4729ce2baa531c1ed16ed2746657883f18d11d164e880ec842f1d14097821694bf2ec42108bc4949f2b1c0458aea93f7010c52740818a6602024c7c00d13f511de008847680ab0f544c7401b80aa006a437c86f1dcd1dde2688a62893b00f424e45758aea1dda520c3b514811a6e87d826107de56a41e58a5e85b70d8c16d401b8d36006a53fcb231c6518d61ae8634851f0f441474a7d87b21b8c3cf4a7b87c60f9462a417194f637bc53d817109a6375a53dc17109aa13446ec44c389a22ef2160c2c11b52134c6cd42c189aa0b02156c2ad09860aaa53bc60f193529d6131826508f929c62f185e11765240632981de8ec32e845cc8bc516fe1cdc16883d7014a53e4a574193876e24020b8c17103de07dc5b8817103ee29c4310950b032629d4094898306fe1ea48e98a7914ee1d8253cc61d09de088470c80cd01c2237253bc74b23ce1cc43978b9294eb04c454f8aa1153a2a9c5578a7386b216b23b0c74b0c422e5c5e187350b0a16a48eb41938c422ac43b0819294e305c4537c1f70f5b07d45ad45ad877616b22b8c7cb25c2108a1a3cd71068e373a110c6010c3a1eb404f8868825318742b88129013e024c4d2865303b904a630e85710252214c32989a5044105c60b8950b147f2ea44f0c1ed19010d1e6e1856b1a8505c60b88ba903da07cc58e8c810c421d84605417197522c745378db32b3607b40f98171068e31ac63f8c7706ba164c30786270512223c61d8827118e0f5c052957f039631e407e872f0a1a) (q (ReplayFast.packedGroup 6 0x22c60347e9825a2ac2264c03b164a000cae8888b11a50ca65a4814d169d04b65068bc9025a13943d386190c7617ec494944f06522aeca288a93176d0ca627287a7289e2a540248bb70c3224a43d3944f09ca0ca4a558bc51796297c5de872f099e4804acb938f14890ca627287a70c3218ec2fd8929289e2a4c4ac8aac825b2f242728a0d025a20bc2fa87a70b4a5262096cbc9141a0ca40968bb686531e9c205834b13be52ac5e38b71177a2e1c1f680c3174205343a9957b0fd22084194412d979228345b387a709921494a308bcb177a2dfc5ad83c908ea022c5cc8731025913265e48a0d12162dc45b38bcb0f4e139454985ef0bea18ec0248bc7177a2dfc5c38b5b0c16133c21e84750da6022c06184c90925242e5e48a0d0f4e242c9778bc716fe2d845c34a93970e2f2c5bf86d3058a2a4a5b3d325164a52345c38b7f178e2dc45b0c3ed02f61d745d0814d0ea60b1484a412d825a133c0244a938bde2f145bf8b8716b61cbc12f957493d713ac4f544c9a6c6132247cc4210b123ebc47c4a0d975228345584a5793120122506cbb7179228345b38a5709ca4aa45494aa189fe03b2549c4e5178e2ef45d884cf15261d745d083590ea60e0c8e84a9397622f1c5de843d28a22e1c272887d260e0b248c24a57979228345e28aa11a222d6c5de8b691761190e321877c941b2f2452b9451170e295c506893b17962dfc36994e7119a1ffc44c808b16b528c63698b8d29cd2836a288b8703aa514449d84e513b228345188b7f178a2f2c5498bb10bd2108436988cd099e2174a634a3199a619744c18b7f0b5a2f2a506cb8116ee28c45dd82c70bde16b4481835917220f4c5064a5794ae2d825c9c2cb06da0ff252bcbbd16fe295c5e594e70da617bc27288cd10ba2e4c5e392a90092297c26794c6972723142f7877f16e20f940da847509022f146698b990596240a5c6ce2f11992e2641384a096d317c439785890f96108446588cd10e2217428881c31315120630984808e8b06d430a857309d61d125b3cd1116c32d6c0f38b7096bb20f40c9498b8bd211d4267898a96a70d8c0c94b3d86ce53b2263c61308ea133c2634b2981061252569c3e5036a0b4416d49018c3a2402567c70501d52aee3d394a0955b2dfc5e58b9916b61f8c5e24aa1964a2f2a54fcb290e292a5e1cb82671c9d25564aa8448952b44b487a871695271e84a738bca82330f4c7128119150f06540e84a578f42139426289290c7a18642d24a0d96ce23a45ce4a0587b21e7c975938292cf47ec235924492c70c4c0754955909e1aa49c982bc92171a645b848e38ea6235a46ec7a3150d20c6020883103ee07b46d993f1192103ce3c094a701e520c60fb8831008200d46fb8db31bf60f3446e8d5503da334c6488b311be60fc40a394370806337c6c1834b1409237601a80411bee15ec41885751be6242c0f6875319222cc432e8d82880f0f242034831808207cc60f48299ada10f46b5465d90fa238c064865d11ba14141ca809f032a19a4a5d4793918a2b4c465414787ae02940a346d78bfe1b243c986d7298d1d86394896317591d1655d88288daf107c29a4635849a4422293c4d1070d0e9e1db83b51979051e78286d7039501060fb8041028e2c720bcc70b25d5051e020817915d600d44188b410af618340f68147168e56f41444179806a20c45a085e310c62d1c0bc8b0319a62cfcade838682f315ec306883f119e21d4ade8626828f4b5430383cd1c9e01e4ae892ff116a33543c08035168206e431087a3164e149c0a383f1263a57c41d8832f1c75051e3d1857b02f200948598147159d0d1e1f880a519b658242e0941d1e124c440ef432781a22282020c03500820c9c6e483a71b7615eca8385e309a2189c447889110b21edc3b08d71068e4b540418bad0d92219c3948634868f373c42d8ccf07ae0294abf81cb0e8a0d1a3b0c6210ec2333c42d8dcf12431e04079d2d52a5e03cc04986691229066e02f87cf03361c146ea48a187ea24840ed4761a94e0f5c052957f0f52072c2d18a0d0e8b3c1436bc119134a038a1d3c1ed00823202193c04103e6302a020c041079a07b401a832715464c949a5834b0b260e9c36b8aa1195e31c46248a0519451b5e2bd8593079a51849928aa303da1884a1b95530dae319c62382090e8a228400447458e1a01242d386b722011b5e551857b12ee31222c9c3cd269651840688e23122a170449093210dae4c421d3d325154607b46218ca70b26216c64a432783da178c3a2860d0af61d849f883a712aa259c6978e051b3213440a3875307ce189c446881d10ca0c9ca6e8d6919a6383a4b3c3f1283a0d2c1d3857b12ce334c52b84d110b60e1c6754a579b1237f46718a058ea656024b3c3f1070250724aac57b0c4250dc43e8b050b461d2c4aa8d2f19e635a47078735152925562bd860d0bc62ab446788750c4e13446ac85751bf91d862bd81ed0bc618843b0875d02f631c40a3875306ba42c485d85a30f46255465747618af618340f683ed286e21246578c690ec215d46514761aafe50dc2f187610c4e0a2444788c716791d86abf943709a21d84627474599524fc41d387448d5703443558914808307b40f9803512ce4c94502857b152608dc0204a0597ba30bc11b85931842216c5f3496783e6178c4b3860d0af62a4c9f883f117de) (ReplayFast.packedGroup 6 0x2672009c0250162009402a81d307f204b43718df91b2e2da400983591ace0bac157809501420c94191866ba94639f44d243239b2e0c8c70943258cca170c2e081df03ba0e7406689a50cd603ea191c025010637e453e87292a6e22e442c8324855f00945b48d2d1b2e0f6414b829904260e7c1318f510cca4b4416481db0eba4ceca8d912483a7015401281d301521ba42718af90e7e2f220e9c05503aa0fe4096814f03a637e202ac28500a9074e00982ae8217529c01240558216009602a95f51b9a00946878500804b33c4191802507aa01547ce87290dc24bacafa8e0d1b9a2f2407f94491b2e0d6442b88351072200c3db95371c261a3ca518d2d017e074a42bc0552bea3734a248805876e2e4a191c02507aa01543e295f513c5074e12f82c71ea20aaa036c7a31161015601280550f46215c45887e927e255a202acdcd00aa01b40f88183004a37e461980f30252334c6cb875d1c264cec70685a3295a518c6f440ffa94a057c43e837501fd01b66e6890b100900966788d6700da17fc01281d327e21e8c1e7840b28c2379ca79834b077a365c6568d2d1ea20b4412f8209058a3a7c19141d3804a281403681d31215089e2cc84ef044d074e27186e101d603b406480cd014604940e986651d8606a40d38395073a04447ce852114b9074e2ff81d294b757a405d81251db1287e065952290670b7c08b94ba8e9b472422e91d080db0094419874d0f460f3c20595f51bce0d2c0368d66941b1ec440f889a80db30cc1de8d971c1a37e4168820900d91d366b3874d1b9923d612f81548e9b0094419874d1866060c6cb8e0d00aa2ab427193aa8e9b359c012874d140a053c696474d906600940c18a050e7e542c02a86e109c62be4041874d11e9281641989e39b9a26a61428c329217060c02a48f59b7e2e0460348338c0e0f6c66a92d501fa020c41987a32a3e518459386c90e5223d46b348ff844a0b1489248f59a5a0ef4a8b94e311e920ce01281831a1e01566e680551bf1009601288dd10034fc4ab540259b9a009447f41d38dc2138c23d419b858e34b2012ccf119aa4b54a97809310020094068891526c203ac0cd8504804b00940e983db0f8a28341bf8e931ace278c419480187b61f1450688011b9920ce68482c52c09009601288328f67138c3d948339b9a20cc47fc501179120ce1ed80f30f8a2016506880183d632b223dc09708f51ece1fa887d03b61ecc07447f9a6fe038a2a4c57d0a911f060868735290a12823d9c169012d1cce8b6942f21991bbe2c089a88c9705740ab8617812e038a25dcb212a1212ea30ac4a118262eaa23dc4b7097210b423d80288a5f185430b8dfe8a0307c4619449da7b20d220e9c3db0c0e53c40e942af9ace0abc65642eb9ace2a9470642af86ea0fd447f42278f0a528a009c2e500260d7c3f48055294e2aec1138c328507296c38842278366391c1da83d90dc632b46cb8d2d05a20a0c70685ff140a09741cf82c9055e4b441134283955a0a0c0418e13143e0a62009c7e900aa042c0f38012846b08d41a44013876a0b941ec86e31a5a32b41f1887d0e7e057ca8594a507ea0d8c2e585c11c2602fc0648a7d0e524e0c164825d074a4cac41a88371072200c41387b7055612841118e0d0692004c0928ec30ea20a5c987877b0ada14ba085d4a7186501b6a2a810d05d5015667887e900da042c24e8b490c96359c6cb83591b2e022c656868f122a0fdc35582cb0eba4cec0ab815d074a099c8b98fe3022a00a40d1805520b600fc8d28e0d0a024602325c7e903ce2d22192c3251c051276678849d05ca0d7c1be864b1b2e32b434782cb0e65192e0ea8284893b0b941af8c3306fa0b941ed955313c5042e3f4806d0216053c142c1e71959042e6788c330c0e0f6c94192d519f6127448780cf045603ac15e870305963d02036cd2d0fd201b40858d6719e233ec619808b0be2365c0f38cad044a0a12192c98b1bd10abe11287b1100a207c155949f017e528c99d428586b20f5412f82c7076e0f8c0c98835106e20e4401881d0fba1fec3db82ab038e0a1414080bf01fa1b2410394a325d6384c99d8e0d2a6e2a4c192410b99e201b43f4810b1b2e0d343f483e304be0b1c0f38cad011617c41da8aad1c1a064c6cb82d1036620d441b81550fba071c07e822702c2214a113d33b0eba3c5a085cc331b2e181ca7283db25060d3470680fd121601d6409807480db1fa43d9806d1ace0dd40f38cad10fa057ca5280ff819204540d3406d80da33c203ac837032501b60f38cad1c0611d4a5280bf151a022c12f82c7077217c41f1836304120a043fc87fd1002200c03a88150f7620cc15782ab038e1bbc3788227021603fc32587af0da21f0424984cf00d91ece3d987e9169330cc67d8d668f6733c461992d501061d3612f82c7076a0d8c0c988370ff6082414046dd8dba1d32396c3751691192e3d9864b0e5a0b5417648538b3206a2040c0a5134a214c0ae8080976b0f5c4bc80a50396038c0898b22976704740e645bf8b7e069a5d5c3bf28752e761df94530e6a53125c0cdc516ef514c8bf84a096d324540688b6782ae05745b0c4ff01c52d3e1a694ee96930b648134abb83ce30ca556ca5f25ae514a141c7530506535c52f4a93859e39ba52fc10d121525663f3957a822b0454091802892171cd41774821999a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x283e57b8c5503d22fbc47fc3790c4223fc2cf95d291ff0de408f960911f7069c049809f105520264048457015623ec0f781f5179e227425e8c51189a15c462748fb989607a45f68aed07a6334c3e289c3141e340c658885b1a09202622b80ab1a5e31540f48cfb17dd132e08a81ae88af33e40558457170e132c418881103da07cc5e744578156115c5c086210daf245c459445781563a8a091c37702be379c9e9839508ad02ae05581230dae33e47b18d0a8daf048c36b8cf917022e1c48b8a628daf048c57b469f8cb24e8a274c1f317ed048e34f86d7024602ac27480b11a862bc4a5083cb1bce23bc3ae8d631ab2355469b84d10ea608948a291250e1a09648ab44e989d21b5c57883f1024632f4404884586ee23ec6f348099ac61d7469b87531a6e23bc47f477b802e003406680ba8daf048c36b869f09d2048c408877a8daf2fdc0f98b9881cb2114072469f82462c0a2a1c7531a6d13a609180ab1a8505e626882f6824702ac0918b5d1ec603fc6b8869f1b921d746dd8b511726302c0bc84c789a6369a0bccd710ea615e42f381b30c42189c446888f10c221642a18dc3024e29a46d9847502f23e3492d880f0f5213a436b92ea82f335c43a986211b4e10f42638a2f055220240bc87a89013458c86f92428a8721942bc84eb0a8610f46d3469f9b760f9c5c98c0b294602fc6d3822510121a7c66748098bce097c16282ab101221d45574bd58af23682534ca6909c61ea492d4b5d824602ac7b18b1c8af71d4c58741238156048c2bd8bd516b62f545ae88311846138ca1b8bff11de08940588beb058a44742698c1697ab2d746698129102220c45de8bc5178e2edc26893f1070e2f2a5aecba91062245c605457b824602ac2bd8b1d07e22d745ad87a326912d7658e857b2bea20c2552c7531b1115ee58e857b156127b655280348af720c42bd9287158d15ee41883c90af62a94563457b90622d042bd8b5d158e181499080fd15d62d1c4f68b3f078a27ac997946a96bb334c5634aa58c0a4c8420881d08247048c4d880ab03e62a945d44aaf8c1e134c3044aa58c4250dc5d088ef044a2a9401a8bc70eba15e43a985a7229d2a962719437174208940588b7f058a44742698bb08dff1d4c6cc412383e62ef2055c0ab024633e21aac359155d02ae09180ab154a07d46ac860f17aa0d5437f8bf71aaa358c04089210bc613442bc8cbd1a6e189c1ac8b5d112d2f560fa887b17ed2a9609181f717311dee4188b988dff0d543078bf71aaa358c6b4808109a232f414485771a9d0d560ff8bf68103203466d897902261714040432581521b94adf86fe824702ac09181f5064a2e4c5f743259702245c157c1f517dd048e0558aa501fe2e4c1fc862106aa07d460f8bff0bc60d640918c310eba18342bc875317aa2fac1e88c2309a2189c44887b70ef61ca45f887a90dc629f4157802506492fc616491b897ab2a9407f8b9306aa07d45ff8c1f0bc6048c618860d17aa308a091cb9302461a7c5e18c230ada0ab45f54be98af216146124bcd99da1d4c6614355954a03fc5c981f506aa17942f08c3514d230aa1aacb9318460d545f58bc3179a2f566188579055a2ffa5e6c4e30cd6028c0764aa597aa2f34a538bbb179a2f543718aa501521bfc27195be979b2f543108bcd006a20c40fa8b7f16b62f1c163892119a615e43ae8ba10b464c8a5f3c4d10c4d2f565e6883103ea2d6c6698bb7177a2f2c2b88bc4979b245c5374bc38c1e308a496c60d12592eee41887ac864b0254192483b876e0b1c7c5469f87a219ac96880a104261a7a1aac0a907a21b9415742ad84be0b1c1f18355044a064c41a883b100621d415686269773138c0754b93a5421e7404f80930649048e335812302c206a2055c0ab15ed2e064188b86955f1d4c4b840ab960602ac3738cfb13892aae4188ab0954f15e45a04a738b1e16146f04a6987aa1d0c7ce40ab87c627141e98a73154e12f40e780ab18060d2c5a382c914d222ba553caaf03ee334c9438aa9155615c45534a73970212f495085c10e7e29cc5a34ae7858e2b9a5c0c3e3155e17940fb8cd327822aac397836d115d2abe0fb8aae94e72bac5878a73166102ae08f879d0156026433281a68fef1aec3fb474789c602a437287470dfd1d3e3a7803b01c502ee07580e309c602ea5a4c0cb159e287a47cc5f30efe0ef40458a8329ce231446781550f76540a40bc4e3014e03a213bc3eb297109ce16883bd106e09dc40994ee84e317a4138827304de205c40c885d10be23e2412c93d104a54da55dc4e3155b029c0764a938e7220cc04b4a8d848609647eb4a838da6022c95294e694b30f34aa942778efe20d441b8155118e09da506c4e32ae12816a84942f0e1d1cce39990cd0d6a50ac78d44bba6fe12ea4f1cb630e6e04346b948c182b252da110c845044120061fa88c0849320048858249218d242e1ca936e91630e5407d4857802200340c0480184aa08f48aa479988de11cc4b346ef80b24c5434846e9808610d2280d25d04924522191cc4504123192166c00f0599042e2248924804b028471a4013821600940098183294e2002182c1830ddd042e6e6801302161402175c1ad060a06a2157c2970532084c1cf82630cca077c0ed85cb019a045452c41d385a22832009c013004a3734096c7a308162a0c3cc4055a9ae) (ReplayFast.packedGroup 6 0x132e26a84d3190d101e0a48caf192205244bb43a1829201b4180cb811901063e0c792a10b8212f467d806d05ca147405583f725a20c040888aa70c421ea41d095bd24950e8631084e68603063c66982e50a3a02ac95085c107ee4a4c96886210b3e132a0c7c9c900db0b940368041031e0c0400a859300da0b940208301031e0054a1b891501a2211c71d80ba8603063c172806d00820fbc1e486210742334c4f6932525020bec2d18407156220c4331860501aa08bc9908f11060256721d0c06d136d063e03681490a3a063c40882f790622dc2143c4d30091063e03681492bd901b61e482e506f2145428e828707920de428e8de7258e0e841ce950f0746063c036814905ee012228ec14915bd14569a580aa80db3d8c0a4806d195d115e0a48c48867f4a3c401833f02a9090645d95ea829309044e8814919a6075453481ef1b9e333c6d98d9f10b636ea18bc09701d90906601814993a20c5c66981ed03aa0b9431082410082101cad88811006a0bec2d187ff0291101e1f78373113a101a120ccd311fe0b943108a6508ae12f41bc83c903d20904598431783da07a45ad83c913a207a40ea862106f2299456392c71bce0e741d083a3062e299c0c7c2e5017a14e43108127061a069c42b92990a3a145430f818f0bba038c03d80ba862f07a44e882e5062e115a533c1e9185529961bc889d081527464e881ef03da299467d8ba894cb300c4e8c2e500da4c940204981911e231c65794e7192116fe1ba85be92eb15e44ba49098f52476a47dc03f1745227694087a880b3016495547f38c2229da3e4c3d50eb61d0c2cf47798d6e1de2265c0d301aa132a3adc79b0e161e7a37bc0eb01da033c04b46f38bce178c5aa4569a60615a2333c45d245518d631a91a687a3199c53391ae842b2994aaa91ae804f0fdc0dd8261042a0f443e480268a8342942a0921c845f1bdc117447981a211e43d446c7874a1b1a324c75b0ac511e627183d50dc23e743a0873b0caa11e415e87110d4a19222c3c7f30451130681f92330982492a020c0bd015601042c389d10de5161e020858719a62dc429c82fb0c42168ca1b87ff82f61d745d0814d2b691bce0208b708b0f2dc40d8c1ef175101060f68831008207cc3ff81ed15bd01060fb81ed0c423a8c36b804118e902f605581b1017a161c5a08287195207a46184587968205242c381ed03d22d5a2c3cb6b03e62f720a4c81102922ae2143cbf911fd05260f68bc6817b06c440480ab050e242423f8587159250341e4837900da100c44e839f11f607a44c08c3517fe308c26880bd18561664093955d0092163c1ad82250de502f63bf85e30e5e108c446888f251e231c13b932902921b2494680bc913b11fc2c388fb03d22272564c3c908fe161c1bc81e902622b24120c3eb036a2b1c575811f0f3a097c0418240959307a423f858719f62b1a484c47f0b0e0de41e480ab121201b4201839d14ee2b245688127061a012439484d5195e163cafd4ad188fe161c0368ac902f329dc6578ca302f2326a564c47f0b0e0de447d8be0921302ac56f4241968e2a043bf83c50da60902143c1b110120a1c48481e91592307c1bc88fb16612b26afa84bd03d20de41e48ac9281a4b1c1cf9481113b2274615831798462fac61a831717fd2b2625e8ac6941f07a456348fb823e23ec3ce49e19056069a484c287036256bc0f481ed006a20445ad4287836202ac1438c9106f212f40368049113a0bdc657489d8b324a6217bca7717c2326c65184d305ed1e563ca81ac850f06c4055828715bd1ffe4088be0850f00d440895ec8483231446681550ffe0b3c7558286836306c45ae88090156242444e89e103de2d040fa8bdd138633ec3ce8c430482329a4f0c04103de2daa44ec0ab16ba06c448489e118f62d045078dc703d230144e1889d199636f442d8db4941f33ec0f48c0493c301045d2490983622d740558c8b03de36b2120c083146106c60d881ef04810c7e1a581a6848306c41208cd3063d1bce89e912b22a2447c3868c290de509060d8861116ba02ac0f48c0b006a0f4c08f81cb1212283c56883d3006a047c0e58cfb2b8239f41208873032a15b40b28049034e13541a582890c4e332444886b70e5e5102120c08315c62c5c4f086d30b0a233c1208a8e941f0f4c01a811f0396570473e8dab1626161439789c3032a33140b28d9b2bd6069c465834b0f6e564a484c3d3006a047c0e5808319f62c6c6d88dc11386012426a840d111e2164463898b121106c65078b5d101202ac0d88cd3170106c60fa8c11181e567c5648bd903612b2601a83d3023e072c56a8ac915a302940984ac987a6047c0e5808307c639f4564819502ca069c1a585ad186e23f46204ac995a22b647d48ac895ab0f4c08f81cb1cfa322456a87cb138606544688c3d02ca20f40d3834b03252f665ed857117b130466578c0f970233ec01a4c0984be0b14a824b5d96ba02ac604431f83d2302a18bc3c504be1dfc1f581b50b0a51ac39788c511964a3c0aa87b704ee0c5c18f4c0994d2300e0f481ef181530062c28cea979f163c6d24b5d81562d72192c4e306492d765ae8c80970307d45f04b5d83ea29a45f04ab990622daa534c9171d4612f455c4a6383de2f82507c0ab1901202622b8cf88b7f047c2df879c88af115c055880918aa07a45078bf917dd)) (q (ReplayFast.packedGroup 6 0xfe407d82ef0bc22d0420a80ab074e03f466a8af707c62d1c5708902874f0e9c1f18af6874f02d41d383f90bc22b841b189dd2b660ff220ac0fb05de56ac5a095490f1210542558b4709ce2c3a284d32101fa117a260c96f163912ae05a8b02882b1cfc0af898685df105417780fb10f607fc2a14415816a14243a582ef01f621ec0ff95ab082a33b470a8e0110b637da20ac415015621ec25584c11b76381427384b31b1113062938415015621ec05a84c1139a373c39a83cd2aa6271a255cdb319be37ec6f784e7096612aa293c41510f607fc2938d288a130bbc07d8415015607fc43d8cd52a5e4b5407e811301262694332931d0bc237246d986171b750bbe07d81ff10f60bbc2848e0f19d637f46f995ab10b5142607d841505de348c0558cd525aa03f4041892119d601d46c742ef81f6105405581ff10f614244ba82ef0982338a177c0fb03fe14244ba85e1082a02ac36a887b19aa4b5407e80831242330c67182ef19bd14262b880fb082a02ac0ff887b0c961b54ad582c707c6178439d850912063812284c5e10a111cee4818dfa8c9715c407d8415015607fc43d8cd525aa03f4041892100ea36542f08d891b06185e211860b908627722b8c0fb082a07fc43d860b0a4e346468a85711a4d149e68e8d170a4e34ba305c0fb082a02ac0ff86d510f6335496a80fd0106248469485e10ade347468b82ef1a01130667989cd19bd0bbe2688627111e204c42c876105dd12ae6c1885b1b3101d612f82c7076a0d3403a819305de20dc39487fb1dbe219a20ace23122a03442e085cd02ba055c0ca8969176600a2155c3e317dd03ee1558b3f055603ec5598617098227245788b410c1a13ac30580ab021a117c3258415143a12aa325c9c915e22d04055864b0c1a12ac26882ff1615192e17f8b088c170aac30b89c915e22d0427584c1016a2c0c086845f0c162d1a30bc2ab158d182e1559325139116f605a8bf68b7715e4273453181160b441a98b9c85570aac29881f50b76370c5788e088b7714c40fa82ab01f614e42a1cdf31b8633acad58dfd10b64fc4707453198560aae07d8ab3055607d429885430b762bc436a8ced1bee3804a2a84d10fba223cad586268b772bc405a8d62895715bc25545438a860434275856f08be2bc436a8b89111e189c2dd84d127e238122ddd3f11bf5150e2b78af10daa02ac48a80d1029e04f407584cd0c4e2234432880b016a150a298c0b51b66333c6a1945516a236ec3ee84d1111e367c31342ab81f60aac5788c310ade147660f8beb1846216c9f88c3488af1d4c5ff42ab81f62acc22b82ab2a1630c439f860b016a2fdc2b78515983e2fac6058c2317de14262688627112e20f45a942ab81f62acc22b8bc3016a2fdc2c282aa892f1834155cc1f17d62ffc6058c2317de0d3426882ab0325115e07d868f01a230c45e18ab30ade03ac07184cd0106189c4478859183e308c4c58c1681f7292c22b81f501f6125c2608b1715e22a9a260c56f16822bc44e4449781f62cfc22b80fb016a125c4e48af1168213ac581810d08be2d1a24bd5f51391115e56380fb81f6125c0a480ab15e257d422b84c11c12383cad58d8f09cf0d4c47144c1821a56ac2608d95069e3852260c10d09d6117c17f8d988957189c5c4888e892f03ec0a480ab15e257d45f4845718560f545f5445782920fc442243d5986230d45ff873706a61d4c12040fb829203ec05583d503ea342c22b8dc32a1607d40868dcf1b9211e62b784aa88af02ac52081f51b8606cc6e78d71199e1dfc5b1840787ce0b444dd43d5981603ec0a480ab17de0f8c61a8beb07430b1c48142238ade244207dc149044607d407d42ff85a20d4c30a40fb81560efc27186e105fe1cfca85887d02be172c57c8a5d0106025c20f82df01f603f46de81c70fbe21c46e193f31b910bfe0558d0b077e370c6b88ccf021a0f9c168825f05fe372496883931f3a1ca46cf8353175616f440c85bb10be238217fc4e301da020c5bb42ab892e189a111c149015602d417f873f2a1621f40af83f50b96173427186e115f23bb404b841f16420b7c07d8be91dea088c0d28be317da0b1410490d48447542c07e94a5017e30ac5f58bef1862097c16383e30ade13ac284886d10ee200c41e82ab0326088c3e842ff98160524156c0ab1786308c5ff8bef17d6138c05a8a0d055a082448d418f86f24d2a0a4c91501a2192a05ac06d029202d44ad4149816a05240c7883116e20b9405a8041031e00d43108e23122a03442e082ff19a6046417d85a300b2017c075870514850bfe05a883100da2eec5d442f98f5a2ea20c7c2e5016a010403686210dae245c00a891501a2138c23c85a7036e509c2608a6f1b7502d61d0818f05ca02ac48a815702ba034430b818f05ca0e840558e230b9e17042e580d117260fdc96881bb00da02d42b683d503ea2fa409392990a620be417f83b104ce296c07143d585ca02ac1fb92d117a902d617283a10156063c1fb92d10daa03445c9806d01d6133405a83d5080e07d461a8289183d101e6e782891b650f5666781f517d502d617283a10156063c1fb92d101a203ac48a942701c6388c2e08b9300da18841ea87c90eb61d0c39d87412822195401187cf016a1a942208da703ea305a1d0c149031e0e8466984070ada21cc64e440788ae0e8425e8cfb080d) (q (ReplayFast.packedGroup 6 0x1b4c1db815b02ce05940ca8cf50e9605fc637873107c20b442848b4f05b609e47204389a9ce233c43a88cd10ba1b4c0bfc5150091021e18a85110556042c03a80870846328403a80b502fe0e22211c12110a50e261b180750b0a1cd43218363076e22e445f8813107a0bb41c58804810f01d428889b5062a0aac28785e30216056c0b2819519ea3284aca80ed0092038c26680bf193211d4211888d111e218442c882707121ddc34b80868a3b2844a73451589aa178c210884d0b6e1232288c1ef0556335496a808301fa5394287807519463214080c5e309aa10842c18511111e189c2db85b50201144642c8827126d143e0f7843f00ea3242207c40f0a130f84af9410b821601d44dc44458b3e06b2085c2ab087e01d40f7810b024253949788083195e3244a7386d3119a21745d68c9a821707bc03a95e1087e02d431088e502161ea43a58c9d0a12189c6488caf088a2314465887119461dfc3978fb711b213ac6544509911e231c6578445a9ce24ac2228c5c82ff0824633410b887e01d4155862125aa024c66a811307b652b430387810372187c085879f112a11f40bf85dc8217335496a81130c0e1e040dc830b0bba13e432c871f164e1c1c2cf810a89db51ac63344c787264c0221fc43f163a01d40f78adf087f2aec15541038e6e2d8c99785108113166495e408788ea1cd4210898b120a10fc24685070112021c081800b0d9e1b44276888289771bdc255c1591065125e1048bf6880f01d4624431580ea0c521d3c60f17cd0c5605a8c68855701d41558c0b03d23202155c1ef0601052609c81bd0fb503ee62f81e917e501d603a814901f60aac5a041738f0a05ca155caf10a1e272207dc0fb055601d467a808329ca05245758b3115022d1c46686d310ba142207dc075055653940a480fb015618345a38b391656179426981f885570aac0a483152b790aae0a483a70bce0aac1f8860d016a2c0c0fc8849168d0e9e0a48ac6874302d465e4315829257dc05a82ab2bea18345818b47145a07e2156ca4f16610aae0a489c8850342a4924853d244d05c623a8170829301d411382ad029212ac1d38149855a0a040a48075016a131c05582ab0c1a17941d084bb092e0c546dd43a19b06125c6d942ab83ea01d414084c701561794449840717de2fac15583a0898f0ab41408149016a053c25dc60d0bca34dc6c48d83062b13440fc42ad862a0a040a48075044e224c05a8c31055a33b46fb87c31c010c5614083150b7602aa20ac25f036623e218ac0d10502052405a80eb099a0c5420a85bb19791056306857905110c562dd8d54850301d4113831505021054255cd95092e372220ac0751126089c20a8281862a01d4140849727e2366224bc377116d0a0624b8315095612ec05583bf0bce18340a48ccf1b66342c2bc808b04be36ec26882c50412189c97182808977053c6cc93f11ae112ae0fa84978c1a0c540a48075112602d460f8bf717fe101c2f1814f0af20fe428a4315862a01d411384971c2a4fc46e44497862a0e9e03a81f51126089c6184315862a101c0a484ab092e02ac16885e70c1a12ec9f88d2f1c0a13442bc87530c4e0e9c44644bb85a218346dd8d0b06a615e43a984d10c4e223440e949e892f0c540a484968957179c306891501a204f424b84ab01d613349f88e050af21d4c313888d10ca15246f544ab8bce18346dd85790ea61344313888d10ca15246d344979bf64fc46d94407829201d44498c0b0af2147218ac1f507f2183418a814900ea224c05a8c1f17ee178c2bc8753092e178c48a813d184622142688c7310450ab605580151ac5052603a80b510f6052405582af055a089c2558d2907821dfc6188d9519da54440d98406895701d405a814901560abc15682270daa17942dd8d8903f2134c6be42af8bfa1cfca52887d02be17340648a93106612ec01481252a650ab603a82ad055e089c70a42af82920ab469780ab10f630d47028d990bce0b443a982af074f207444d42af911a2abc6f542ad80ea21ec15793f1044e0ab420a8dc8855b01d4113875d09c64fc40a480ab10f60ab46058dbb199e35c40d983bf04be0b441f38753074e05542638f8c874f179c4468aaf1b4d0ab643d83a703ea0524055834d05a20f8c43d8beb032620dc15685b10b66550a20ac1f518610abe0a493f11a16052443d82ae874f07d45ff42ef8b7635fa03ac2ef00ea2cfa07dd54901f6055c3c5866481f70fdc4be81df02261a2c2e588b080eb0bbc1d3841500ea0bbc07d8b410c1a15bc25580ab0a4e56f4273452781f60bbc03a8b4119aa03f425580ab0ade142e30685e12b7a182c313450996722eb459844ab89d615bc30685e12b7a189c447882709561304273c911168d130605a8cbd1ab2355442d8d6889570fdc66a86072a5e4b541ed80fd0226393c28582670e522c9c4a38866874f01d417780fb09562d04a51868f2a1622d405583f9074e2d1a255c3f900ea178417780fb0c1a15bc25595bd0c4e223c46389f10ade178430695bd0c4e223c4138cd501fa27721d3caf715c25564587407585de01d41d3841595e22c721d3c07501f60bbc3028b412b5613ac26080ab074e2d1c2848b1c874f57d458e407581f60bbc30285e1074e4b44347950b072602ac94181d101fa020c03a8b47161e1cdc344407595d62bdc03a8b0e874f) (ReplayFast.packedGroup 6 0x263a1eac9cb25890ef653887e887430b9c37943918c2214ba199ca470fd10c564048cf680830b9402040bd85ca02f2173c183106103ee16382e6810f06f427b401f803e25a2028c78300a101d65b480aa80ab03ec03a805503d2312202ac0fb010e01545fc8bea85df57d461a42db8666002207dc0fb03d201d4024808705b60bbc18a805512ca2fe46114315810e01545fc8c3485df021c02a8bf90b790b6e043805517f201d405a83cf0f464c94a2282ef05b503ee03a8c8501f601d405a8c69195e259464d42ed98d232bc398883f05131adc1b3944281f7021c02a8bf900ea02d41e787a30bfe4c94205879b15ca0b6c4e08c5480ab0154675805515d61614144808700aa03ec17683151022184403a8cf319be24441a7c4d500910c560f48bea85db01546008087079e02d43d19445081603ec02a81e9062a2faa144c055074109fe1b3959281f7101c02ac0fb00aa2cfa085c1b515ee042c587410186ee06b202ac0fb165603ec2c28075016a015414481010c22139c2698b38820317845808aff2bd6233c43a8aaf15f90156043827f01f602d466a92d501fa020c08095f500aa2bea144cacd15ba259456b4287abea1e8c343843084ff03ec03a8a0f15bd09d62af844084e309c4ac5827d1f9d09c68818647233d04be3ca81ae82170fa454440fb94e60a24043807501f620442599587025e184413a82712a22233c43a862700921354a8888cb102a1cc40858d8284e3021c07d881104ea04bc14484b3016a1d2c03a8a59077a06d46fd8d991c1e08241b383e905a21cd475f90d9072209c4024427581f6021c1448811098104be04380fb10220a2403a8caf12ee324207dc289010e04bc03a80fb06ee059c1f68de7072a0ecc1a1875104ea09fc143836711ad09fe03a8289010e03ec1f6812f02ce0ddc6f383b3072a0d0c3a8827f04eb02d413a8c6718c2316c276872f11961edc3bc40fb851201d41a780fb050e0bb40f483d52a22232c40a873102150f565fd885b17f90bb61448075069e03ec14380b50e9604bc2718a0d05da1cc40f489c717dd0bb637b815b0e6254444658815077a08241b3951705da03f41679524850f07a461a40fb80ea0a241a78bd3016a35a41e2861100ea02d407d888f118e51ac6ae40fb8c4e0a1c07d434f97a602d46348caf17c2328c638810d069d0a260438075016a0f3cafa93250f46379c2059445062a0b6c14481e905df27045f742898512324213fc0b504fd0a265f08ca30a6231c213acbe1194632140868054825f021c05a82ef0bc604bc21f861109fa12cc211850910b60a2424689851c1206d41ea82751b091236a7388c5103a06d424684908a13385470785111b31108e30885e31ad2539c14488cb119e21c46b184231ab913f609782ef087e07a430885e3186a0a2461594e7119621c446784231861123627583d4887f04bc17785e308fe01d44c083a71935108e3bf872f0e890f56a7388c50efe4e0428e412f810e01d405a83cf264a1e8c6f3840b288a0d2c097831599aa069431a412f816a04bc18a81e9186212345334315994632a421f8be0825f1d74404827f18ae318c3a9812e85df021c03a80b5062a20441ea84b31aaa32446fb842305de37c2211c5111b050f56043831519aa03f440883d51bee20446f985e108450f5605a80871022355218ac075016a0c5416d83d509fa07a465144fd83d213f46538c8b2a22138c46787bb2756514a27ec1e9021a11e465743d5985630c405a8075010e0c5416d83d506ee30d460f847909c603f427e80ec87ab2f4c1ea44fd8e72069a18ac08700ea02d41e795f51bce355418a81e917f630642888c1a862b2f5c64583151911124649e8d8e891b14445ff43158e6a043418a84a0887f0ef410487c085b731a413fc1e917ed021e043827f199d0aae39a85e30efe54443c9891084ff021c21f82ab04fe2c4c16d8b1b091a189427e812125e2020c248841f1af62a9a27ec585162d1256976848f8d021d22246c08704fe0b6c58d843f1626216c58a42db887e021c13f82ab25aa01d4a728cd516262c5c07e80830202012213fc087087e0aac03a827f091e0b6c0248495091a367a24ad4e7119a217446788750da6145426a8289151e18440418cf518f10b6e247827f010e01d416d42758b7206d4a7388cd10ba232c40a88c50da60f143bf83e906a60b44a6894f702aa13f413a849485b70b6c0248bd52b05123e13f8087087e01d405a80491a7625946d4427f80ea021c2878c7f0c22149c2f18509087e0aac05a862100922f3c26a8627111e2164413827f1b82123609092f1013e27ba13fcd4109f6108439a874b0a0e16e4247848d04fe1ea490c8b212229143e2938087055601d4a728cd525aa03f4041850f0091149e043843f055601d405a8d3b1b62539466a8dab01fa012402ac73506ce1adc02a95168a231cd41a988248a1302d403a82ab087e021c28480491b9e539466a92d501fa020c287c1011b85142669d8db11b5a539466a95c11b5603f4211c73513ba0c5643b87bd2a2d05fe26a817e85b718343088c7a82ff15dc144410b877a0824a7b408783de101c0f7807515be07bc155810b00ea0c54043817f08460b6c024838992ca324a16dc0750a1e0e24043417f816a01d4155810b0a1e144418a808729ce234441e88cf10ea233442e88cb102a)))) (q (q (ReplayFast.packedGroup 6 0xe544b042f984123122122d07f20fa091484142f7858a089485e42ef8ea635c2160d307284e01740ed41dd8cca07720dbd30700ba038a073c5c103a101b624b8bea806b00d40db80e7003e07b40fb81f30082204448b8c588083007c03a862111662f44036804081cf007c0db80ab01ce02d409984e9006906de0db80350aea007c0f681f705822044640801f1022138c6e180e5814e0392160c035036e07cc155c5e52a22233c43a8c23155e305a103cd0f003d06de01a81f3003e06dc40882ee836f00d40fb8dcf006a07cc0fb801f1a1e302a0bfd5f51795039e06884e30152039a099c0d1102d00d600f8075006a04cc408817f03622934036c06d01521a6a0d8c041060207a45a6417f80ea00d409980ab046e0e82099c01f00ea188409986d716be07bc5c54133803e138c03a80ab01a2205c0748389015202d201ac03500ea03ce5de8965176100d601a801f2bea01d45e54035803e03cc01a84e30c421ea400f80a70a7201d45e58133036203945b8413385ca18843a582fb0b461cc493640f380ea0be201ac075003e343c17c401f80ea0b9c01a8bc701e60b9c03a817f036e2a8c05a8b9900ea03cc0bf81b7154602d41e6934b070203cc0bf81b7154602d452c807505ce007c0998bb70c2206d401a86210af2081c3a585a3178a13ac39a82ab220a08245be42078af203cc0bf81b7154602d41e68a5900ea007ca3083ef0372075401a8621160a1804b0180cf04564c8430f8b1105721c04a0583ad089a56320dbc2e700ea2edc03a804105ce2e6403a8133063d05fe00f81e9040d04ce03a803505ce2f1c00f81d500ea00d4079884907da05ec992804103d21e8c173935d0eba42ec46e832881e701d417381b1003f007c07982f700ea0b9c19993f106020b9c1de8bb7006a0b9c496813281e70bdc00f8075006a03cc71180d1122a170416088a119b6211c05a936119aa05fa079c01f058201d402082e7060203cc01a82e70c420bec2d187a90e9649b43988bca81e7529c03a803505ce03cc0db43a1816a2e620fcd35d178d007e03a81f9003e0b9c1998b7085ef01d417b4333a64a01d401a82e7046e164c05a8333172e2d345c78b9109ea2dca199d32505ce01d45db8075063f00d4173892d066604ce5de84d1063d007e03a82e716e207e403a80350376388c1fb80d1122a17042e682c12afe197400f86c7026605fe03a82e717962edc03a82e7006a2dfc5e3817f176104ce1ed8cd525361414075822f02661d6a1c4cb4d03ea2e2a0fcc3d9074e01d41738301008200d41c483a116ca2dacaf085e311ba07e45b743a180ea00d417393f1125a0ccc18f4389874e01d41738b7100ea0e841738301006a4fc41c443a7874e0b0403a82e716e201d401a82e70cba06de02089830eba0dfc31085a7036e45ac8ec935d17062e941638b78874f0e9c1ecc2e700ea130c5db43a7aafe0b044ae807507420b9c180803505ce0e26496831f806a0b9c5e381f917950c0602080ab16bd0b0603a82e7040e07d45d4420780ea0b9c5ad41799a160f9c6b8412d8cca1a4205ec60d03f101d60bc804900aa02f409695f902f201d45788deb1afa16ec6f240bd82f202f40fa8da682f3081c02a82c1063e02c405e81e90b1e132c1808c9100aa0f2c3f9817918d232bc9638379024e3b1cafd431f8582081c05e81e900aa02c4265831f12ca32ba18fc7f307b10b0610380bd03ea015403a82e501620c7c578822716a20b04206431f80aa01d40588207017a07d418f83a7017e0e246f789651bf50e2636a85e709aa0e241ecc5e70b1e189c44788c7257238121d3cb6726390e264b28aaf111a2184517843d1c290c7e36a85e705822f54313888f118e4ae46e7420780aa02c402a812d017a0c041038074860307a40e08300840f02f40fa85e727e22d4416082071b3e189c44788271b66370c08683a6840f02f40fa93f105822d441df80550dc60f642f382270bfe2f5453e86270e52223444788610fba204c6d98dbb071202fca5280e30106028404a81c70cca03f40ed839f052a081c18f94ef1ae10e262218a2e817b015405e808107120122206cdcf1b861b146a143898712184402a80bd014a03b426683d7039603f43e292f9294e270c2848d691aba10344478d55104e1cbc48245098712184402a80bd014a03b426692f90a121b144b28dfc8a130e243088055017a029407684cd07ae072c07e87c525f2529c707840d111e209c6fd8583074f108451a438980aa02f4040804900aa02f405280ed099a0f5c0e580fd0f8a4be4a5389c301020e9c3f98c690d8a0e221d3cc67191e3264aca8ca1074e1cd44478827120902f660b80550162142405e8a631816308ca87932517ee259461a428f86ea0a3a05ecc1f009201542f184d514c62fbc6058c2317c257e435b8aaf08ea030c5ff88911c3a0d6c3db80bd17ee26744b28c2b12ba30d2284cc1700aa02c460f8055016214242878af11815143e02a80751786178c26a8c0b27e230d40fc8c308a1301545b480751786307c2f184d50c12225c41e8bef09fb0ed4164938689ef24641fd95d889db4bbc1cf86ec820717ac081417f8c1a05fa23dc5fd08f5139e1df89e289a70f1454144c18bd627aa248c5eb29a1007e00b801e874f178c1d3448d87ce302221fc3cd13d9108e2b68798880f1d1c50642138426) (ReplayFast.packedGroup 6 0x59457f929710de05343df86b70ba1053682091ab1e9642d2085cb2501e5014600f9566806b01441e98035031e01446a4814d02c6078c396810a83c705340288d4907a600d413084430216058a0a6ccfb00a3014458141318c3623aa028c051006a1494079405180a200d40798b1d026205341b185390eba15ec56f897107ee2cfc59c859d058224e4595414d81e600d45a383c315bd04c658e805102622d1c398877f07ca06d41b183b5161e07cc168893d25f2207c57588130f6209bc0f1413183ea014658e80f328fe014409892f9029a2b7c1f281f6829b16740a641f7966217bcaea8902826303cca3f8adf01e601441f285fb167e04c43e580fd11a24a0c41e83d7100a2baa028c03501e60fcc0288b4680eb06e41eb87e101321032028c5fb03720f6ca728b2500ea1e8454b8051164e1b746ea41f5a9ca07ce5878511167d07be1f081e283db007c70b41e9803e32b20f1c3c107fa22bc2d9827283bb15f413f41b1803e33c20c0cd5d06aa34da01ac0f31a9200d4581417f8ae64cbc2604163803e2d0a085ccd3003e2c640858b3a8267007c6b3410b803e0d5458640358266042c079803502fe0484691410b826606c40b18035021603cca3f817f01fa04845738180836300d40798699026605fc0908dc2826700d4079810b026605fa0d0c3931c9105fe2fd861b118626449414163806a042c07985fb0d3251fc30d878705ca0f5c10092f912f24a0c00b815d03ba016c02e816302fe2cfa0c0c3c10e62103c6c7417f8af60d8c4b841638a721d743a589ff05de457c85c923f0a7a49ac0d28829063247920aac01f1b2d052e3ae813b2371042e01a80f30c3617ec5a383db19aa01d45928a0b1c92068201acadf029600d40b18a7b0bf6055497c83f915c2052c2fd803502c629ec0aa859d25f20d8c1e0877f12060ff457585ef106a2cc40a6810a82ab0d8c1fc8b3f026221e407e8a1315c1052e00f8adb003e00d40b18e9102fe06d41e0877f15ea241c3988363166a030c97c8cf515d2020c12f82c70326240c6598835106e16bc366928f100605543fd8813085209dc9b882d505a62bbc0a586f1041905fe00f8e9115ea2cec1b182c910f1058e01a8b1d17f203cc1e687a7284a14e43ae82e50f0e1d2c2bd8b3f01b61cdc5369044829b33d409084ab0c46058c0d440bd803e02f209dc01f268904ce07e813189d615cc22f4055803e34b201acaf7168e03cc01a80750f422c94a7292d519aa375404180fd0d922cc45758b3f113217a402a40f3803e2d1205ec209198101d63d08a52806b01d405e8b470c0a4c840899549006a1e9400189a11116102a01ac01f17f238342598034817b373c00f807507b6373409d9428816b007c7014075803e01d430980db163a0f345fc80b51c2e32bc6fd8e0f14da1e9c0da84750bd213ac7319425101e25646cc40b5879a036c172853925aa3354a9781130f46218ca12821925fe06045369017201e02d40a682f8816b082466140ab803e373203ac0751b7638141e6853925aa1e8c45a95d125fe50940c08a6d193636240a6900e80eb01d44318e0480eb36e400f8b251b9901563fe887113b9010600f8db6806b007c6cb85111959007e01a8075003e015402081f703de07d45ad8b71178e081c48b891f0442542c5e58b9901fa2f145d089db092100d601a807580821b9c02ac055008201d44e240558156010403a805503de265c56f40ab817a02d4055804100ea01540988b4103ea2b1c97c9287167e56f411140bd816a02ac020807500aa04c45a081f5168e2b1c66a92f9250e03f4acc850b167d02d602080751371010602081f3016a05fc05e81e9016a04cc02040bd816a01040f981c1036203cc05e417f808207044db80b5816a0154284950f0f5601d40988b41017a05fc58140b5816a02ac28480550796379c03a8131168202f40bfc5bb161d02d605a8040817b010405e89b1003e07cc0bf81e283d3005401a8bc683c701040f980bd175104ce0f981e2817b010403a80550a1202d4a5087a3168d02d603a81e915bd010626880bd016a01044db8133002a00d4618404196b607b44db82ab01560102099c55b16b502d605e84d104b604cc1d383bd05ce4a1c05a8b03077a13541738605264203f41d383d9168211e459f84c30af62432099c34f05ce096c178813316390d3e05e8ba884b70d3c1d38b3914520d3c1d384d1017a0e1c1ec8b4113ea096c05544d583da0e9c56f43bd874e2ac21c3c3a72b610d3e58e801f05e202ac05e84d117520ef46e482212a16370c2b584d485e328fc05ec0bd00ea2b1a05ec50900ea134402a813116824be44bc9287069e13a405582f101fa11e44fb85e500ea015409880bc85e30bc4b04434f80aa4a1c03a8b31069e015494380751662015497c8075167e134402a807502620e1c5a0450980ea2c7227ac39303bd13a64cb805489a313a4268801f040e57d460544e9968e2b1c58e88632bea015455544d59ae22c3c1d38bfe89a3373c1d38c3489971e045a544c3879a2472221c1b9023e0dd49d08001165d10fe13083f3105a1954206c26107e620b4967822d10fe196c14a43d995e210fa1dec03503ee2c72111c60d044502f605e8b40874f204400f43a18d4a0d121c4c45718610cce81b90330a7640ba194d37f2866073218fc3f128410c06a74938e85f7)) (q (ReplayFast.packedGroup 6 0x17042e787ef26411616398836885430a8421f80c30629160e342872c8ae315c41c345798f5201422bbc035023e2d040b381a68ae30dbc055456f8cfa1a0c38b40478142011a2b3d597271d0896157822509d1071623381c4803f007ca694563803e3d42009c01f0025157e00f87e88ab7007c410404d803e01320e2c01f03890d7e00f835e8a93007c6b24545803e55da2a1c01f2ab514f600f95448a73007ca244531803e3c9a26bc01f09ad14be00f8b6c8a4f007c5bd451d803e32d228ac01f18a5144600f8b848a1f007c695450b803e37b226ec01f09b9142600f8cfe89fb007c69a44eb803e3602274c01f1add135600f8ddc89a3007c64f44c7803e2f02261c01f1b19130600f8dbe8957007c69044a1803e382a248c01f1c19120600f8df488f3007c6e2445f803e384a22bc01f17bd110e00f8c8c887f007c6324429803e31f2211c01f174d103e00f8dca87fb007c6d743e1803e368a1ecc01f1aa50f0e00f8b94877b007c6ad43a7803e34fa1c7c01f173d0e1e00f8bc8869f007c5ac4331803e2eba194c01f19810c8e00f8cee8633007c62242ff803e338217cc01f19b90bc600f8ccc85db007c67342e7803e301a172c01f17e90b5600f8c2685a7007c6c342c3803e346a157c01f1a110aae00f8c968543007c6ab429d803e32aa142c01f1bf109fe00f8d4a84ef003400c829d10d509be27288b284472c740f58ade84431b2436f808f087d08362fd92a100f1082e30d88c91c321bea103c393275d08061cf82630a89026604c89e08343253c13d827d1f95066e0558181803e06840c0819b0026357c6168e1106c64ae446288d1103a20f40f38193194a34940a789151b2204ecaa6419b830206840cd8c3112765144a3f8d6312a60d8c0d98931076e088c163825f032620d410094fb0efe3852100cd9310f2362a0cdc20d0303007c0c0801303421ea412d81330336053c09d875d059646e20cdc01f04b6004c0cd8201059601420cdc01f02761d740cd91b88403007c1b1801304da0abc70b8d2d0b5a37e20c0c20703420604a28947f2342254c1058201127609dc2f98902840351441638200841709bc49d8c348303081ca3f8953127606046b4420783420884105827f06c613940f38caf12521e8469c859d0392081a13fcc350f4234e42b6859d18561cd46118c17087a09fc5f789550596463a13fc363032620e43db827e84170684110836304da0a1495c88c51196234440e8871107a12840f38193194631542ce85f509ca18dc07680eb1aa2172c03b812514b606a4549813d041631c2142c1a104422f841b183e5050a2fbc1508c2b059621e2150cc2309ca16742fa80450c7a172c15086f709561d7422b8c1712aa24e2150c26d183e2b4c5ff83f301da2d2452d428586c60b1c0c985ad196621e441b8c1f0d9230ac3fd859d137a020c24b883a84eb0174860422184422fda12dc01f1351077600f8c328343096c0d081dd1c2a007c7098c312572079c465881509ca32a4a3f861b1b2a011452f8e0883bb007c0d081dd1c2e077412d81a1186a09d413bc61b28fe13940228d9905fe383a13ac1e7195d077612d81a103ba4ae4468883d04ea09dc00f8cf116d213f46964277803e0a1213ac1dd2572232c43884a111a220f446281b30efe09d4a28861b28fe1394022881d06c60ed46918d8f23424cac3a982a084eb07740f385f3190a15f4176426f98560d545ff41dd8e622fac0588c1f0bde20fc46587b703ba305a12dc1a11ad2358c00f8d6717ee0884a3f861b0302139402242239a3e349c3918cfc8443079c634420d9862079c65442078366328c64d8c91094217b430a847510da0e3c24042019a020bfc69141a1803e004c592893b03410726370860314ba1fc457c41a19892079c5f5419f806a2d04a5181a125a101e60858035168203cc2cd86190bf601e4a5192d1072628947244079806a2d0407982070b3618642fd863900f20f7c0858a250e1a1c14724894b01b60e4c1cb82bb2726249205bc0b718c21cbc63340b78e62298203cc035168203cc2cd8a2b00f203cc2fd803516820f7c2cd86190e1a18e203cc20d01e600d45a0859b0c3217ec31c83df0216081c3a5894b0e0a01e40e4819f11864a0c26380b68393086413a804880f303cc2fd803516820f7c2cd86190c721c14103820d021601e4a148393072e0afc05bc74b15fe2b84100407981e600d45a0859b035204740d685fb07be186431c87050216072405b807906fa03cc2fd824f021606e40a982c306522b847a04219843229ac60691dd0ede49d210cc72911123034930877523bd083601a8b4101e618642cd8a0a840f048475d8cf50b3235ec10388fa840308040244207aa9206a4969809b105508068d58473234507de253941083eb4d1c2b341f3884607cc4b38467240d07ce23895ca83c7007c66682091a7d063e00f832282c7007c1b683671a7d053600f8de88217018c01a8b4101e6166c30c85fb0f4e18e203ac7071491018e1eb8035168206e4079859b0c3208040e7928702ca042c130899700c60174aab85670ac6175419886490c9a1a84798892480c7042c0798035168218642fd859b0c7208040b283df0e0a08bc03a82bd00c61922085c10b07ae03cc0e78035168218642fd859b0c7208041ef870d029a05941be81ac829b166ca3f80db0e96) (q (ReplayFast.packedGroup 6 0xddca1b83f3074a0eb413082b1056a0d2416f84e302da1b243c78205070d05b62fe87870e2211ec07884f302da187c2ee834312250b7e2af85850443070495c843e82a7008c200832d012e0fcc0a9832f0e49054e0118401065a025c1f9882d04420aec12781528443008c03680b7065a025c06780cb080208842f08377286e0fcc15b87050dfa1c0432a8349062a0b7c591847b085e1614a4d868c84430fcc2068221056e26341a4432d80460fcc1e783b3065a1374a45432da86e0fcc1968409072e5174287c7f901d61c0c1e8432da86e008c3fc806d016e0f3c24e832d038217841bb83f308022ee45678a1f057e03ac1d583ad0e1a1c2c2c290eb0e524e74287868d085e02ea2c2c55f040b0f1c2f988cf0f7608144658815038210fc00e81c30b0908160e08205038d0f3e1f9833705720af41cb83ce8bc3034498e8603066e0e5c3e783cf959e51821dec215285e03762f082431e6502de03681c10f0e008c1bb9437026a1d2c06e83cf016e1524304860707791826a1b87870a921d2c0e08377026a041c83c460387e6034498e8337134d02de1e780dd286e1e1c011874b00da07041bb813528a202dc3018607820a41e2301c7870e9641e408381e518c102dea2883cf00da50dc3c381e5016d0f3e06e9437004601b41bb855f079e13842fb8497a9b618f21e7c7870e96070409a8549078651c426340dd804601b43d394370f0e152487588cb0f6e1d2c0e0837706960372102c105087d037609a85a907aa1df483686b70f9901b610287a701ba50dc5fb9437040a52ac272831501ba2fac24b87870e6244543a5944f00d90c569bf80ec80db1e1c398806d1862305c18a89550d6e43cc87683438d3e4e3a102c20501ba0772102c02306ee08140ee88110316157a102c0230f0e0ddca1b83cf068602fc0ee88110abe180c10283b3160a15243a583050b4642ba301c0bf0046180c19b817502da0af40ca870501d1180e551943714b21e1c1d98b050a921d2c44044dd8f8e18fa102c33704090f3e19381dc86870d0c01143b380460ddca1b94d9019e12721c5c787026606c4142873104121b4c843849521090d0e1a5943703ba2a8c40881e9026606c4142873112da0f0410486d30bde35143c888c5071623da011c3f3283a102c01187a703b9008e9a583cf0816008c1a0c7a703d9008e26e834126960e5ca2e80bf07e60e541a1813d00460ecc20590fb0f4e07a439892b9118a232c94788150c060e2c2ff460392da07622ffcb3d0361137620587a7286e04ca1a0c341081510fe21f81e505c90d069a583f3072a0d0415b8ace84230fcca5840ef85b20fcc10893a1061a407c38e80ef0e7a1b2a24ec3f30939121e243866d256e13722f6c6a3196d17a64f485e78566010c9484361a37a11648e2435786ae0d8427e456b874e103c260856b09d112ae3d485492981039e28880e70955179608383bc8bc71dfc0f645e1937e449a2edd12f23c60a948b845d587fa0f641a684ea8ba3004c0f645cd99160c846444489891211c423786668a0701841a4850328f11226244847308c2487a2e3c1f103b917162e193dc8b7b117476045bb93ca4df45c545b78b6e11c44f345b793ce119c22e91ee83570dd40d545b58b8a4d5a2d9c18113fd16be2e292c28b2727cc1ef458f9a92245c2af450f87e6266a278c1dd070e135e0f880aa899700fc9b644bf89e211ac2309176890b12148c3847323111216230846323390bbe1778dc88907524c2af44399c46170466d411d8ec6186c2fd890f023a269443443a98ea635f21a3c25315090c8e01f80ec862b308c21e8c16861304a42fd861b0f02343ca9c84cb25aa273c043415b8e5e17ac241411782b6045ca9242398c321e9c2fb8a3a837b1cc43978cb8832f08240994097846a06f41cc81bb07de065c59180cf0056100c01d80970abe399c7cc8373066e01c20cbc235073209ac0dc81bb032d01c63228071001a03ba11ac23506ee0eac0dd83ef04720aec735805b0a6e3364352802b007e176c0244239837608d41f7839908120ddc809941f00920de4380823884d71e9ca3042398c824e642ed423587de0e6420140718c8a4f1403842118752000418440058d3203cc359800483a3064482b40e78a1e14242b58314818f1cbc1914005800a16d202fc13314a207b2002c3cd000a084411a81d10b821cfc02f4005800a039c98e8841019a243c06340e7800a024c04f8665018e03ac02fc05f2a79031e002834701a225ac06680c701c220442af86990b460c14073400587e20f340e581d10b823df40ef80c9000a0474423423581da084643e832707e2027c0ca80a5012619a42c782df04d6197c32b87590469039e58283f110221a641e6813b0eba4924073809f032a024c2c786c104d64e24108864f0cae49a421c823908a248348a79231090a114c25f84d681cf072c0e8931112e5017e34c85931022157c1f883cd0e1a169c39385af0276017c98e81df01c2039a2d7c96b0d32004c1b9865d0a921d2c8d1825924bd017e1f88e3b00be4c84b0485c11efa038471e405f8eba1a6471d884712d61c3407893110b5e406402f85c125b216cc2af85a70e4e453c12191a48b6b1a6407945b3894e169c2d8c441029916be1f88f7d000a077a2c7c3f1079a06e42c78f7d03be03dc00283b10b8e4c822c7c3f1079a) (ReplayFast.packedGroup 6 0x138c5da828f03020b7c20783e108f20e9c73a805e80430fcc01092cf0e0a025a010c16d00261ea41f980210576025e3818214804305b427184cd00260e5c01083750082554c0e782908083004c0c0840f00820ff417883a7065e05c2010c267072e0e940b680131e760084840802908ee025c0b181811e36078ca178950812f0e9479d826904ce0e5c1f98115261a407c077871d0e7a195404b4099834e06b4092859e812f1abc35092cf0dd61c3a03ac1992532157a016c02d01e5017e2be80b6805b00b47b1950f06f257e402f81e902aa02d402a80c306b63c6c86f951b205640b4231814c80bf00b4963839f079657e415a8f632a1e0de408b87070e021c34103829501d6025c04a8691034e049c183815500aa12441ad872f0bb500b6afc8117079600b4964934b073e017c03a94171e35025e07680eb012a067202fc02d25920e7c1e58295269657e408b87070e1603aca8d8f1a805b093c08b83ff00be09841e5802d05260284afc82950e1603ac05f86fd0d92023c33a807516d2026415a834b0fde0ec408f80f701bd00b6000805f022e0ffcafc802d012e1c14a934097800209841e5945d1cd6025c32683b10426087a08fc2cf076208d472582591cb500b602f826116d20264afc82b5022e0ffc1a583cb08d200b403880bf019e1c141d88aa1059e03dc3f780df835207a40ee813302aa51cc60a84910b32117a02fc0992bf20ad40588e75022e0ffc1e581dd078e037c050809500be0004a0b828b043e047c32880e100e20ec417181b301ee4c740f441b3843e29549e2941703aa06cc2b687bf009202dc15041b3843e19349e29399124a1124982820f105627cc00c89d7027206a202fc0df012a028404195f9056a02640588e75022e004c0ee83c70366178c1e581b701c21c2c386829504ba0eac53a820103d214f402f8233048a04cc0aa81d300a9091609d882b1e821efc12681d7048908ce86f952d04663b9c34f826480bf093c1e3805f21be54b4119869f04ca16642a490eb119e1eec0e38491021a04ca132c13b00920e2c166405f8522166430f899500bd06de06f80a12bf2045c00983ff079603aca8d811f036e1b2436f828d011e093c1d8872100bd06de06f80a1023e025407595f92a3602c408b83ff07960a541d28265036e0a0c075951b00264e3c02f42918e96017a141c0df014257e4075951b023e004c34f805e836f004c38886f90c9a1aa434f81b70a9209220dbc5ab009210d42db411f85224f1414140df822e0f2c06f8a910531037eafc82b50132045c00981dd07fe0d2c06f856d034a03b4071870b0e1a546c14b9399023e167c09d81b7071a04442e585c106d214d21c6c13b0eba0124aec825912450b3691f846324e9047e0d285990e9615244d789a303862a3206fc263022e047c57880ed0e161c3414b939901c6249406f84470625047e07681170e161c340db8297273216c204cc11707962fe49438005114e026405280ed0396038c089811f034a1bb4299805d0e1a10cc492411f8132029407681170e164eea04cc8a7021600d408f879d06f202645a04117822e13b4079411781e60f2ca308055079650940aa83cb0812102c1bc834b28c25284a12839f073a004c0ee81e90266158c05a81ed078e17cc168873128ea030ca5e849108be166408b8ee720460e7c166838d296a081a1c6c08309fe3b5407e938b038d0e2e398813286d31ca463643678b3606a21a3c3ef0d550cbe2ad83fc865b17bc29c94cd0da606c216fc2df074e0ee417242df876a0efc17340bd817a13f215ac27303d90ac630e8426853f0a7c16482311d1109ce00980f283270f9c1398192851315ac21142478e5e15cc636424186ea15da0c7c4e507de03ac12994ab062a008c0c78e510d4a0f420c7c3ef04a60ef20c4d3032609061601183ef068d054e328960e804705b4469816d07de277c1a5816d031e06241f7948d00461d440a98beb19e61cc4636856d0f4e52620a9c189286e05b4272831500460cec1bb818f041209043d38153211204d40c2905284830ddc0b684e50abe17dc3d38153092d08760f2855e840b0414123418f8a4a05b20c4c18902da50dc2928bf6831350dc0c4816d28a2063c1bb8b5f06960fbca468c67078e008c3a88eb318c2054e1bb8023067205b4a1b83ef09ca277c3d38153062a4aa435393d5043906260c783770311063e469816c831350dc0f28b9882db50dc0998221031205b42e894370782081427187470482115c0c787312572139c46584d1102a0bcc08284bb0a5d0906a1b82050e8e138c0c4816d0ba206c40ee820909ce124412084bb070d081614285d12a7e08840c482052bf2157c135c1e9048307940ee4205840a06c2110c02307de17849f78220840b06242e888cb102a0f0439881dd0bfe08241024221922a22944d34205871a134a0c4c16d0ba2008c3a8943707de20441e684b3283a2a8caa9855f067606c40998285071617bca7387311196090440a818906d105b6a1b8367026501b61b383710785008e011801300da07b2011c99300460adca1b83ef09ca277c3d3831501b9008ea1b802306ee054e1f784e504d61e9c38983970e2a19e415d89fd0d7102de39882890f1901b60118377070e0cb405b81532956008c03685e106ee50dc1028220816f033c04b802300da02dc2f085f3078e))))) (q (q (q (ReplayFast.packedGroup 6 0x175a0c4c58b0081061656081e7162d05de56381e7163905be58a81e7157d05b60938379035d057613987a882af157c2ce90f4829f0564a0f871481d30104583838502ad01fe03f80e88263257c075411982ae0102088c1a7208e157a07cc1f3008103de2fc82728003000486994030932473a06ac43d0081034e3d38184812315ec5a0406d80820fdc036816f0bee137c4178091070502be35680af1f9a09ec7f740af84f209f487740918c3604449a9406d802a03cc26f85f701a60fdc00a80af25a220bc5a0809100da15ec06a83fb163903568cc845d2319034e057801502de17dc26f882f029d01b605783f712aa4b440b187b9250201b2057c16f02ee186c2fb863b002a03cc0bb816d01aa03dc96e81570e0e1c0412780d307ee06ec30d85f7105e4d4c0ef818d02ba0e5c15d83dd015e046446184ad01f2188a057c5f70c360fdc4a680af052e2404098849f05e905760b6817701ee035496e81570bee4d4c0c6882f0c361c1c1279283023225349eb411982ae046400a815d16821d742bd874c82bb0fdc0ef801503761a3c330854d007e057207bc0d507ee03dca0f82c103121c4430e83970dc2077c201844b144a1ea20bbc4df02df005407940f78b7a03dc8e2416d87ee232400a82b102da2d044aa82b50f0e04ec3ae87a9248610f405a416d802a3344079416386e20db41ad8b9a82af055c1b0415d885a500c19581a1156a2a740f88ae282af119c22e91ba829f285c50c411f96ea409208cd16908ba459a068c0411312434c1e8406b80d6010205dc38f069a0f0a02cc489008100a62b78436804f0c141c34015805251440138015122a034407580e300b2138ca0883970082509c2cf811f267100a60148027044208dc00283f701a24a4c2e085cb002a245407580e309c6016413380bb108e068c52d4059804e08841a34029804e08841fb8403072e0d1a013d4510156245400a945101a2509c02080e301d600a401381f709ee1c342cf88a8804f245400a945101a2009ca138041294a053c0148bb901c60fdc94985c10b96004c093859127c21ea409d875d0a4246e41fd89d2804f053c013801501a224540ae8e3b108e02ec0ab83f701a2245400a814f02c600a494985cf0b8206ec48b83d31c4a334c08c83b10a56018402c80eb0e0613dc020415da8a203443d9855f064e171c0abd4510155053e014891528a203440a78157064e05bc0b487b30e9e157c04b815d074e0b9c0828b610ff2078c826415da8a2055c0a780d10f66157c19385c682af053ca28816d070d053e00a891528a203440ab815d029d05b6a2880ab28a20d5c15a83bb030603442788817087206c414282cb0659053e0718195033500a600a891528a2004c3d4802902ee04ec3ae926f0082509c230924280530344a288327029e00a4075416385b21b1a0adc0531cbe05662db8040829b1104020411f8e1a1102086c4210081042696c807881ef11c422e91c681df1654020c11f0082369a024c51314710106020814d00920fc430e937501ee043449f815b02b215543d3825308161d2c07781350832042482c90e7048641520adc7a729322caa0acc7a7289d04a6acb811681ef03dc08fcb2b029a047c02480410b36528c27285c50f09047eb088049029a047ca288b2a823f0104024814d07f2542c6be8359165634440ff811f02520c241bf874b08323cdc6898d4f19ae064c6f5411f94f24aa208bc11f24ee045c93f411f823e1d943b8926e823f49e43b39262822f1dac9364109822e0424077811e821309fc26a81090661047e1c2876c822f41e483d876520e503be07e94590f9901060778bb1029a01240208c1703e2369c59584e50f4e20bc4a1863c81df03bc086c049029a001449f83f1182e37ac4ef87a70f72335c51e951d1bae37843f18d4e81df37946d3814d0092186ca3f8b2b1afa24a46f5895306aa3782020cde5029a17ec0778d7d0082043401a92a11a9e01241a980050c36224c6d38de10ae6056c4948dea821b03bc6be814d0bf62ec41ae8049000a186c5958da71c4634446898cd7125213946f586370b5a16940728dd681ef369c002804881df37940a680ef029a0f6c474804881df37ac024947f126a2ec46a78575165619746f040df86de163a05bc4490cb2195c05b404fa2f64074138804f233d02de9838017003208ea04cc31b22d2459c8b284531af9025e1b58365074d007e00f834f07860434263401f803e1794172408598f607946024075a8064092031cd111a92018a02fc4352c1610ca026c0eb158501061d48de480570f1416589f88053004c01187a909c6157c2b883f31166034447885a70e4e476c0ed8337012e1f3a010c021002605b43d44021809a00a42c1837507e6287c010822b022a017c1168955049e053c271804101c202640d7802b1182167c30f8b23042e0b7435c80850e1e1afc03a404185b20fcc50f82bf072e407c35c8040809b017c0108955049e053c27182b70e06187c287804d037e0dd407186c300ea0c3c52b407586ea049c03a81a7132a0cf43b6404d92aa008402f82b70a1e160c381814f0083038c05d803f14ad00a626684e302da017c0208021045625541f98a1f009a0afc1cb81cf08ee167c014811302b206a2026c01301c233d42a4874b0b3e12ac92084610099026619c833d0131017e009816d049e) (ReplayFast.packedGroup 6 0x88413091f686e7084c919420fa2ca459c107916a86e30dc48fc822123d50dc6130821324390d761ae91fc86df44cc109913886b30d648ff42f585ea461a027c2a3009e3f721b2c21323090d8e3188a2086bb084c91042758316429a0e9c7311535073e10f823b23e1037e2708aac80af037c02b8dc909ca060c2fd93210f4e20bc1e684090c7a0fb40bd85a50a460a541a7818b2155039638a827502b1015e069858f00ae03940e98e1481cb12a405381cf06ba13942fd8cdb01ca1e841808b2681cb35843a58e070e6a03921aec0a709ca17ec66d80eb02b2053c02e827508a21e842f641cf89ca12a4053812880af13942c785fb19b61e1c02b8121130a1d2c07680a701c9015e272891f1186027c0e7859d0b8a015a0e7c7870b1e26143a5891f09ca17ec66d80e581d604a4197805d04ea17b422840df8bf6336c0e08ced039e32a400a81bf125e34a470a82c701ca38242f5890311fa037c6b141cf89ca07041b78d6303d6012407283631c120d9470a87a11a1e33540e794ad034a0d721b2c5fb19b633b47d188d1107a0d921b7c1eb0b1d0d961f2880481cb0d9461880e503d601244d984e50b3a33d409085c5013e015a072c4e506de0394654436f99a655fc3d08ca919da37dc70a8d63002a0d8c2d68d2886d3329c00a8d2686cb0d942fa84fb09ca30c4abf89d919a618f42da859d146e157c0f58ca7192a310c63187310b9a1b4c1229259092a495a1b2c1d31861021604281eb03e22f721b0c6e90a521934196801726090d768e1823b23a50d6e0f58c9086b3084c11d922286af087c91643558426427a124c9ff0e9609221a9d47925ca509c8ea4351846656321a7c21f047647da197c32f244a084c900434d847649321a3c347045a082c9164347a4ba088491a433fa47a084c90b433d867a48241059210867b0974130925c86770cec904822123e10cee130821324590cde11d823724110cc6339867723f90cbe11d821f23e50cb6327842b08f90cae0c8818b20910c9e193920f0476492a193c261046e4812094d41101d9047608e859b02ce0dd40d6411d81e604a408e81dd281a03fc18dc1e903ce02aa178c5c10b860bc20bac2d90f521ae41e483732b6d04a609480f7286e1ea2094c405023a542c459411d8c0a17ec300943701ee0c6c08e83d50b521ea42af81290676062c85941298c0217ec07b9437023a16a43d485c10b8615942b0817525ba04a4982431b8bf650dc08e857101ee17ec3009437023a0f542d48908861f130408683fc85e34d542b042af83320abc16282f0820f108c23c810709810b9e0ae917483df1cc40f7416d8b3205b209ac3eb067d02ee05d82e70845007e3a5801f026a41b2184d1830426463a182c213245109fe263872f0abe0fe41f18571115e0b1c192852684731bbc07541c784e2088405740d395620126184838704722dc42af89330f422f2c00a8b8701a62ea41828b7f058e0edc1f184e10bee4d4c30d81bb0106029c05188e716b62e842f9835904fe4cac45788fd0d9220dc3948bc50fba01240e3824f01fa54c2184c483070d0c161c394950abd08e62af823916b62aec558423981a6079c5d440d381a62e1c1848b7f070e157c3d384df04722e842028b992ae20826162820884730e1c0698b87177a0c145b880c306122dfc2af8239178e55ec3f588070919034e1c380d315610c262af8387292a2ac2182c3870f72157a17ac21322f50826104829885cf02ec2748351074d0a0614085410a7e14ec84f42e5a3621c0c15e42e384c2082c7f542df82661cc40f64035806a2d0216ed48b07960e7c52442bba406084c913407b80f60aea16dd2e502b10b561fd82ee8577126c23e42a385460aea167c23704424612166c23723350aee11b8221230a1c348c742a3a76e08dc13091790e1a460a14cc2a321aa082c11b829921ad0ade03b934f0cc203620b7c16f15ad0ac630c91ce854b09cc40d42a38546435c152820100110a9615190d7054a08b486842a59d3a0ac486782a50932128c20d854f0fda0a8c7a042b18546097486b42a58546435c116825d21a2433c21290d90546435c3b282a485470a8c14cc29900110a8e151821f21a10a9e0068436854b212c86d42a38532002411d93b7219d0a6638690dc852b213c075417fa49e087c91b4107820e05fa148c291052a0a9c151908c852b4014152900a8523422c84882a9200d0a3e0f28ac6851717ec01a949716810a0e0f3808b1462145213fcb8d0f1d05fe0bf946a80e701cca25815884f327cca4b4185830a2b6213bc2bd15c1099613281e7177d09960c2872f1589015e2fa8056842f0b6c1388217015d01a601681b0808301a4020426188d6010212ec46d00810916267804084831624020423b88ce0102033c067008108de2378040846b15fc02042338afa0102116c463008108862308040843f1174020421788b60102109c4590081083e22a8040841711cc020420188e201020ffc6b7008107ce2cd8592825704ac10541e387ae09da084ce27021107162328486823b16fc120403380660712089c113023906061fc818082f346840bc41db9252004a0e9c4c50025073e69c8012837f24ec00941b7abea13220d9c6db01f106be02084bf21ea121205dc357017506860ba80cf045612720cec5eb0be60b520ccc2cb059214720c9d39109de)) (q (ReplayFast.packedGroup 6 0x82c7ef4037800a03ca010c2c3002a0aaa002c4e5002607b403d84e5000a02ac01084e500aa00e4010800500ca139401b85ad14620a0c04181dd19ea15c201bc2c700721dfc002806509ca138c2858443036a030c0f580370abe334c0908cf507b2020c070900301f620dc5a940398042001403284e509c6037c02a82c70072142c04581dd03e2157c3bd8227260e120406a815d231d022e00f803909d60b1c66983d90baa07ba01cc01f0b5a28c404581dd19a6224c05d402189ca138c14284e5056a133406f80c709ca037c0d884e500ca0ad436994e7119a217405a84e5056a17bc26684750926020c9788b2d01c5001601084e5015a037c26682b503d200140634021815a139401c82b50bde1dfc03284e301be13340ea81b507d2032cb018cd317f225b404180210abe06c40a183c50da6539c46288cd251e21740ec8493054211d416888f50585032e05684e5056a037c26680c783ba17bc0d880cb016900e605684e50026037c266803903ba033c011801f018e17c414e831901960aaa067c5f1056a0b4c19480cb88ea50f2063c0ad09ca077400980df286e01541f580c72ade0d040d884150265031e271821c807301942718bf9071500860108381007102b627284e30509019627284e3050a139415a85ef099a037c0d886d329ce233442e8491021a0192049d4e7050901ee27280df03610196a6380b4804301ec010802301be139400984e30f520194049830f06da02b416582f9021a0bb2056d17506ea0142049c4e321ea1c2406f84e50026460c90b80ad0596024c20740ad85da031c2b3921881270b2c36983fc80cb008c272801309c6019203dc02100461394009807b0f5216a41ea81ff24c501ee27180210046037c27280130e121c3487a85a907aa483c93391a7061e02b416582f88043008c272801309c60084032c7a901a10086381806507e6287c03d82bd04560494010406580ca008c049407b80ca008c00a84e5019e032c03d81251165024e00a826e80431394010407b80ca008c00a84e511660086044802080cb180403280e1165a0732032c06507e6084415c82bf0dea01ec27780e3013e024c50485050ab901ee00a84e50c3e18040dc819701c60e6c03d93c70329019630081b9002a138c2728397075a099c134847d01e2038404f9283032e046c115870300ca0d4c30f844d0a520532078c3972ac901960d08a090a2e0192074c01511dd037e271838b09ca00b400987a901bd034606893930429037e272802d01be2ed40ee801509ca0c6a06fc4e5005a138c02a80df272603745f2821481bf034438480df21a64fec14b40df86120b2405540d98922043414240ad821a128436982ec81373524085401f81e6542c056801f0cba077426b80ad003e197404d8386815b00541fa887d015a048c06940ad802650dca85801f0cba0774056834b0ba204cc1e385f3020a117c16f8581107e074c465881504aa0bca056c013003e19740ee950b286e0fd496485d1015a100c06c87510e4e04cc16f830281b321f417d8169010102b609981b1050a0b7c102401f81be018406c80ad0f0e542c00f40df815a01840ee819d01b250dc07980152a1603cc1e3810703e209fc28840d987ea4b4406f806101b1037e07f80f281b303641bb815f088903660cd80f2815b03cc0df81ec813703fc0cd402786fe0dcc907401f8a92168c013801e8133143428380fd0b722ca40e5408189c60c5a039c4c109d211e43a9824680db03cc6a4838a80c71cbc56e40618102018c00280df00c212f403c406180c6037c9438605000a01b4443942911d24a0c04d86fb0e560e74030866301320e0c08f8ae100e602b494f805d02b24f7c0b18926815b194c0b1875d0709026626f806280c3018c943800501be18140369283110e50a404d872b15c206bc474861b03720dec04c931f094e105c2ee8623026e13bc2268b410c7202b494f806105ea083c11a85ba815b0174386814c8133018c03688872852026c0d786052506186c0dc9353013212b407a84b08133018c302935300da23a4002837b250e037c94188872852026c3958ae100e602b494f80d9135601742cb81630eba0262056c37b01e2194c80c816301d21d740fc917280db018c06f861b072607847848113015a188c473806d2a69044e03184df07a6018c96983930c36077c078812b1e120f6c0f0839701be18149a989d902fa50d4a85817880c700141c5808100c6186c2fd819f0226230c941809f0126199427a41af8bf60e8c1cd86fb250506660e7835c82574c5c28d812a82fb12dc25a87071d1615a40ac417982fa165c2a9809795fe0cba040c081000a025c079801502f20f4c14481af06be0dec07381990e6506be00a81990cba542c0738299080e086c32684490b4206ba144c0150332004c00288930af105e6040809701e61f1400a801302f2157c0f681b100aa0a141b585ac832f18049ac8a8682f300540cc8b932aa6051e14c80e7832e06c2040c38d010203ca04bc0050155020694383d72afe203466d80a5010217042ef855f028e26aca9d809707ea542c40080110086285407687090b420b040a64097828e00540408013101a55fc00285d11356025c0bc837b0512039c164829f115e13f439b84c2871b00149438063071701ac2af4385812245ca1b2c36522f10c16182920486ff) (q (ReplayFast.packedGroup 6 0x258a022c387003e07ac0f4402580c2011415a80ab004a01940aa80f303ce07745da8071017e117c079957b0fce231c55d802080e303cc00280ea80cb03cc0128061000a02ac0f380eb01da077404f80a713de04a40ae807680c3007c0f44045803e01140f4405181f22dd47a0404d859e087c8c34047a322082c16786db2325011602280f3000a02ac01282730f52466c0a580470b3208ec0f380ed230607740539410808f011407982730f5200140264045815603cc0028055058e06c442a803d83ce0772019c9b300a1009600f80ab03d207ac1c34021812606c200fc03d01e600140108025062a007c0748033011606c407382f6806703cc0028021004a0c5400f8015017a142414c82c506510096010803d005a0192010c0f3007a3dac00f80e907e206ec010804504c6011c01286710eba04ec030899f114600ca030c00501d9011e022802101e6001414680ec808b008401e83f101e6094c7b583c9003e03a400289450376030453f829300661c1c050809508761dca010c0f3000a005407680450d820082022c0470043007c079803d01d2011401981bb083a0fc400280ed01d603244a283c90ee6028c0ea8021075e0914142404781e6001407580151c6e01f43278657008d00860798021058a0bfa023c6b90e210116079803d1ed60fc400281bb018203b40798005002a172472f93890e2100ce01e83f101e6094c7b1801f01d200144a28299008a0c7c358816b134a0c8c0768f41075e020420887070abe0744019823d2231011601e80f3003e03a43ae813b047a449201ec0f3000a005402382af008a007c079801500e20184023877b04620abc079800501da03ac03989a5007a057406e4073803e39f40ae814a808f01c403081dd01e6001400f82b5002a01e4023866b011603b40758095019a04b44d281151da2069c1a5815d00e61d7409d8bf0811703cc00a8054808f0c8c023407980e203cc00f806103ba0d7c0cd822725a20e4c1cf801f056a05540999475092101c600f83830a6201840ee80f3002a01c40f8851105920b9a038c01f070614c40798005002a089403c815d153e01c203cc01f01e6005411285310706512c038c15d2261019600f83f107024b22022c315028d00de2a2801f0a71004e00980370089004e05c80ad008a18c42cd861928fe093c0098167035a06a41ba83770e1a022c03c80652afa02ec758930500e2193432b8fa7010e1e8438581390076557c14b82bd15c22bfc0ff91aa8177166c0d486190db205342e98a23029101c626f804480cb166c0b38045035a0dd404581a90c32004c47696010bce0acc3ab930509be005c127807100c902e60028044815b011400280ad289e03ca056c16701e6166c145949704f20d9c0d682f1023a1d5cabe930481170ce4087408985c63fda03ac20b04c24852022c045229a011407980eb01da01d403b803f005101de06391b1029d01d607680eb00ee059c2cc8089024a0c9c02e856f03ea0162026c2cd234d0116022859b009a0ddc0ae404d808a166c0ae804d008a16640b3808b00ea4e4c0ac9395086d022e022859b009a01d49c981590d061c44327864d0df2008c07940758b32059c1a2855102b2500c45e404d808a16642cd801302ce05741bb87a3009a01d432681750a920cbc42587d880eb1ae49a383a0809b06340d3404582ce01140d6837705e20f7c0ae404582ce4e4c022834506ee242c4f9950b03e606a403a80f90d46013203ac0130f523e744fd4065a1fa10d41968528808b155c0b98757260a059c022804d862606b44b1837506ee01e4026404582ce255c1ef92a903520474abe40138026166c30c824f02ce019403a85f509de23b404594a9008a1d543ab9369063a4e4c98295190c9e137c00b847d0c82177203ac0130b36059c175874a80cb004c3d0806480270194079801300ea1d2ca0687a880eb004c0b3859902021ea2032c06501e601d41ba806500261d2c1a1869f0b32001438a80b9148a1af402c8eb10ca20b841f993930a0501d6056806501e6004c3a582d902ce001405d834505f64e4c03a80c7869e0c1205dc2a511be1a0438b40b9a71a123c38b40ad82ce16640d64065a89e02b41ba80650e9502b62cd93bc8117166c09381aa80f70c8c9cd406d852e2baa032c5f9292d00e601b81d5000a00e4036808b0a4a29b201cc03709be00e42af81e500ca1e9c00284cd07da50dc4ef8409291a0f345628abd157e2adc0b88bea80db00dc26f80390abe07940028ac700f600dc26f80390abe1e9c0ea8005285a5164292806d007606dc06d80ad289e2bfc3a5936103164032056c1d501b6157c5a0817b1de101ee01b84df0072157c0f287a703aa001403d808b0a4a1a7406d8619168205ec4bf408b800a00dc26f8039051e157a03dc23503122d0430c944f0d3a2b02032c037010650b426f80390abe00141474039806e137c01c80050f4e0a2c156803711a61e9c1bc806509be034201cc03711a60de43d384df00720344032c70905b900e601b88d306ee0de400287a70516137c7f280b9140a00e403282991f7e26b412a93a91fbd019612c8243049a3f1c7de93a91fa100e601b88d3000a1e9c14584df01720de47f28a050072075c0328243049a3f1c8738fc280cb00dc46980050f4e0a2c26f80b9007209647fd403983ae3f140d18fdd0546) (ReplayFast.packedGroup 6 0x3ce00280f881e300f419f40d1810202642898a208183084c91a407f886210cc328864f002213e403f408f807a015a042c0a5010213bc510407f813200b4007800d049e11f4870407580ea498c12e920e80af015c91d825d23ed015e1168213242901260688061012601fc06980491952015c0f28c3080930344030809300fe021464d80d100c2024c02480d3028a021403f808f01e603041f68409072a07fc85b930b0692275402d80ea81830344030809300fe012404782950eba2a9485080d100c2024c03f8049011e087c854408580c20354068809300fe012404780d3052a062c851404981a204ac06880610222024c03f82950092157c0608085048a03c2024c04908fe034408880f080930184049804882570444030809300fe3202078c1e51816018404080f1146e36ca088c06101260124030809300fe07ac0f88be103d60184049807f010203c451b835b19360fe4030809300fe0a541228084818336ec0f58c9a810b48a406a80570109023e079823880ff01e4030805501021692019c13d007a1c1c03f8033012a44b40ac40338e0e01fc09e803d02b204f406085a50d92023c0508033049e04ac808407f80fe112c09e40c18e0e01fc09e803d0182024c0d1912d02b21fb478d4087806a0524048407f827a01fc2af8087022204ea0a5c941260d04ee01e80c10e0e00d4039813b029302ec0914087827a01fc2af803d01820a5409e803d02221c1c0ac407f810e04f401e80330e0e04440a481590d92023c127807f0a9d052604381110e0e04f401e8135852a0562043c1110e0e04f40508033007a093c0ac81470e0e044409e803d00e61bf40ac80870fda213c15e818b05222b2c0f58aec810f01cc0c181350e0e044409e803d049e00cc05086c9011e056404a854f0d7e376c1858087001e227a09dc75d0122007a088c073027a028401e93fd21a644b4257813b0162024c290813502220cd40ef412b8a26003c095407f861601fc6ed4147837602d40ef805d109e0fdc456854e819f1cd408680ce827b1c2c383813c8047008c8be8261233904f602c80f9026e44b209dc323202104e61b88237026504de0568a1b036504d6111844e82670dc410f823b23d904b65988185021a1d2c0908aff241503a6074810b8d461ae40748013011614dc33f83af046e5672074c0a5011603a42b0810b14aa029404580e9268e1582085c08b02ce03a4085410789de041a095cddb0bb9049604580f8824705dc56f40c1824602b487b80c08247022c030870701f1018e1328063030904861208184823f30dc0f382cb17d5047611980d503fe48aa00ec7d70039026e04d801c82370d8c00e405780ae007208ac3670039044e145801c821f09e400e410b8db20072083cd7700390416158801c8207083400e410182ae007207fcc830039017e02f801c81fb255c00e40fb8bd20072079c18f003903c62da801c81d3171400e40e78b5e0072072c94b0039038e512801c81c3277c00e40df9416007206ec949003903664cc801c81a30c8400e40cf85d20072066cfe50039032e9a1801c8007000c00e40c985ae0072061cd49003903061ef801c817b513c00e40bba8fe007205ccd11003902d694f801c8167234c00e40b191860072056d2a9003902ae9a9801c814b186400e40a18c56007204cc629003902562cb801c8127167400e408b8b360072040c5f5003901f63d0801c80f3186c00e40738f4e0072034c4df0039018631e801c80ab18ec00e40458c6e007201ec633003900de318801c806718bc00e402d8c5a0072015c5fb003900962fb801c8047082c12e917a80431a8c9c983130579007e00f825d0476494200fd2130402480a00ec061003a00840118025003e00ac0b680f303ca0122015c02100c2079407980490046018429e8025003a0ad401085f301e600141bc80eb017e25b42489469118a233c94787bb03b204f40d380fd0059007e01180610a7a00840f28025003a0ad407980050722034c00f802b118a51a4248402b90ca0554248854708bd007e963839d06f20f24093830d034e1ca409e90eb01d6231405f88f6803b007c011802103820094135802b00d2007c079855f01620072015c02100460ad409992b911962054136802a805b4eac059402b878e0554139813305be039ca7b402183ba008c01280f310220ad40198049005a008446588cd10e221740154033804603cc15a800502aa007c0f481430a7a0094079881112da007c0f480f301d603b405f80a503b21f94010402b81e6204414285ef079a00b45fc81b109220364369872f04820262011c02b286e00dc0ee8133077e007c2a18273005603cc011805507da178c01981e903da06c40f292b904be0124462837712da02d406182c5026900de01580f30046015401983cd2aa604cc10481b0805700ac0554033805602aca1b803301e600dc00f802303d203cc058855f000a007c0f281dd014a280c54581e3047d00de019802b04e615c421187a9005609cc6e7801f08520e9c0f281dd07ae03cc0528731000a55fc66d81cb09821d2c2ef80fd0b1a040c8009259038a074a019c02b2bf202aa015c0f3000a007c015885504b500ae01982b5006e06c4142836d005500ce02283f9003e09cc01287a903d206c4165803d01e609cc2df803280e3001438b80eb01da12bc07240658d46)))) (q (q (ReplayFast.packedGroup 6 0x565c9d284490e9601a423f80b3015a005407687f1005e056408c80c701561c043838031060e069c39c82d4815b01a405480b30116024cacb93a50892021c2b380528153024c034802500fa023e0e4805480ff03f401a4043807e010c058406f80de0d5484c406f843e08ec84b406b80d63e4c1308f4c80d7082c12e8f46807300e456f405b80b6035a032c065238a08048e34065845a087c8e6405381ce494410f9238803f1b6ca3c801e8097023c0ac403d815600f4062404980d6034a017c005005e0d92018c00102b200241b2803106b207ec198827b0d2a1fdc9e487190e3622ac19787b50cf605443a44015802a02cc002808b00a604c4049807b009200bc02583fb05de1d7403240538116024c11d8015009200140758053064623cc38890131e35014e00281590fda092a024c049012601bc0298005064610da037c049002a024c045800501da03ac0a98135000a04a43418739163e1c42024c005012601ec0458131005e005412b804a802b024c002807f0252022c038813100de01240618375069e00bc002807d0ace1d74197806505de0e2416481e7015202b465480151a5102b639787531b1d02a637f836880e30014075815900e2507c01987108093024c024406f8126001403f812901d6022c039806f029d01fe00280ed0126028c03f80a9005300140398028815301fc00280eb011b01cc03b407f800a03b405180a9012601fca019513011901fe056800501da12bc0458053026201fa029c00500a502b600280ed0146069448f80eb0126022c046939b01420604038871100fa147c12440a1800a03b40518093086e19349cd80a901d6022c1ba875f1ca203fc05082ef1e820b2c5e640a1800a039c8d6824d221902562ee820307320c42046c00501da028c05481a5123e03ac0d18093011628e414a8159005e01241ba95a30dee269408f930b05de019203fc707069d01be098834e809708ec10f91ba8093001407591b1043e001403d802f01da08ec12693cf21c900be11d821f22ed000601780010016066402490f5004a4e6c01f8af900de012c02a406f8016000403792210442491a037c001046e0d5a025c00b005e00040cc804921ea00949cd803f097217640219403011a012c037821f00cd01be05892211fe6419c0e18191157e2a6406a808b1681012603780490016087c1109247012a2d0406a8001033200bc0c6906701260644554406f805e00040058199244208dc1ab818d0126418c0c880d280cf0a5c0578aea809300040058199005e023402280671eda0122033c02f008a00040058199011a087c7c180498092012e050807b01da0c8c28984ad26d900be0058001005e080410f9234805f4934116922080170004046802f068e0304005806900be157a005c02d013202340c1819100964ff429184a70932002c510405f80d200b404c808b012610c421986510c9e003c008847d09f22882025d06f045a418a020c0690116024c0fb807e805f000401780f1067500be034802f00024fec00290d3038e01b2017c02f030601a4080402fa7f60634058803d000200bc002907503864cf2017d3fb1fde08847fa803d1ffd002e02180f5113e573a000c001083e002c19e802f04ba00f4939402f8016000412e834c80170004351939327ea0c4c005804b005e01040648701016a0af40759423047609d2020c04104c2491a025c70d0015010620f8336805f08ec81a400b8002002c00286db017a1a8c189939300d21c0c59882e5021a012c579400ba7261a8c000823b228208f435c867f0011000600093930016454c12191a8801701040058001005e023436d92dd001a4e6c0828499015901069c98001242244d4888867f047a43a2005c001005e023402092110db64fd402f91fd00160cda02fc70d242d010650d80a50256017c007800d260a136c32684310a3203ea017cf9b1ea619f4017400b811603a42af4001840203bc000800b0082286c04680d101fe148c83381870896429a020c001040202342a9804101a209d2020d3fd0655002e077820b0002019c0208201248e002c0528f97011a01bc079812b86c243f2037c20b040201a4923400b8fda452434994271436213c97290ad094e40e49328ff5055201bc00540f3832241aa000c20b0d6a03cc00087ed0a010006105820101e6491c04680a50002095488140f38402023407980d102560254a018255001104ae04680f301a203fc29092551096129207fd30701fe1122088c08b0126032498380ff8c9a0a9a079c55f0126022c46d40d1805a026424c80d11442152c00cd30708920064ad340ef84021ad419e91fd007a485a060c0c1242208b48f840c184ba0302074c18b2135039e1168201244d031690d8213248502ae15d80658476087c8fa4053811604d2026c07300c1011e0268046808b019400280ed018a044402c867d008a014c05593bf227502ae121918680a7019433e8005043e46449df824322790116002806100e603b40328323018a044402c936d0152029c02280a5015612bc167823700a60024110922104f6039a029c00500ca014c07640e797d608cc66581e71885031604080252821002e005813f0282161a005c1fd00161ebc3fa87d30452050c062406581e6001407380610e0e03fc074855f01de019409940e9800a04e407481308223001402280a50529) (ReplayFast.packedGroup 5 0x528c5988aeb0916026c10380e10242018c90540118106003c045806b029a00240348003008a0294a0f831300ba1c3c32b803700e6280412785dd0212289c2ac8aeb022a06b41038a1505fa4b44096400f81160024386802701160114004870d02261c0c384806900064e4c8d892dd27ea00844a0810f022a06b4ad0957d06f20a5c570804e8013022c092810b0271000e045808109de14b400980a500061f540c94003811602940a680df0116041c093808109de14b434f8013014a4c1403580f9002e0594519806904a24da45038516800300040018069003a01f400d40038002024c04580030012005400c804b280610cc218841321fa003c00886510c9e11f427c808702a6014c04c802d049e017c04a8aff1f65006604580350126112c0648111260e51e442780190cae005c05a808708fa2cc40c2801f021a02640168f5b14410056045809301ee01f43cb801502b2021c00f401580fa024c07b87970f02022c01a8099002a112ca3c8147016e021c5988185021a3d6a00ac07d012603dc3cb80568013000c045800100e6005400482db0e29002605981a3019600e2001c08b0002024c0c181010db6002405983790602068c00180cb0072025a004c08b0002021c36d81830202002401e401b8002024c012808f003900560008093050e010400e8a94801300d40a4875c800300140498001001201f40e481da801300140458295000a03b400080a30126022c004807b086e054c014805280130004002808b02b200a498580aa800300140458093025201c4098800100620cba000c01b0e52024c0028129011601c4098802f01da0054063807d00e61c1c2d980010172027c6ba800904f606f46748cdf019e32ea00dc08b000a024c09480710262031c0458005012604a40388131002a01cc380870706b2000435d866f01160014098802f01d6005498580ab0ed204640d1837500de0bbc9d482c900360dba018c08b012600140948071052a00c403e80c68063024c2b34029800a022c14a801501260244014832f244a01ec116817e8053024c002808b052a03ac07680a30052029c192847f002a1da42d98031280601ec0508064806300140ac80770e021c1c0ad803080530014014808c803b022c5a08055010e1d4c00e8b0e80ab01a402a801f8116044400f405580d20244045807f01260154091801d01661d741bc80ab00a62bfca0193b50d4a235202ac08b168202440498069004a01e405d80550eba02ac029940327361c1c01f8001052e019c57580d512f62ccc3978b368123024c045806901521d2cacb8449274a02b41ba856700a605643f880ed012102b604580930152)) (q (ReplayFast.packedGroup 4 0x29b2008c045001204e42578011007e01649cd80dd00c21c04009809d002e036c9a7805b10a23b549fc812e802f0024001805900c21c04039804502722d0401f939b01ba00d4022816f0466136200ad3bf0579004e001800900b20184380804700e6011409c867d006a3e1435c86a504ed004609c84cb00b100260018045006a002402295db260d00260018045006a002497286db26c90026022814a8007029404580e30006022c0228009037200ac03f810901360394021931f0109002600180090862104c87a80130116295408b821900e6004414d837c8023004c0018009086229540018009082643d4045912d282243f486981a902c2045c03980450242003e1388aea801302f40458073044e011409140038116029406f800f0116053400180090e96565c045930502ca0baa005c37901650026007808b004600240348011001600cc007808b00e90046045800f029a4e4c035800900d2011405286c900220054a0f831300ba1c3c32b8a010236156408a8a8d00760ada00ac6c9002a003c004808b008a528c00b811300e6040a00bc14d00d201144a08eb10e1e01cc091401580221b2400780090006022c022808929462bfc00a80c3019a018c039870e802b022c022809b040e038403140118d9209f40088083001201a4001808b008a) (q (ReplayFast.packedGroup 3 0xc5a0800700121c2403480050016434c9fd8233052e003a005c003000e002436d870d004d00260088003000e0024a3c80691436001400580870466498412e920c8017000c0048011260e003497287ed00e6002c38794b306a100460038003000a2d02004c007000600145a0811d1671001e000800700c2004409c80590e0e036486980088023000c36d80030fda0004022804d000e03e400880d9109e4c1c22486e5045e2b840284011826e236a004c045042e01b2003c00100120114001813900b200fc33e939b01ba2d040088013268e0a0400383328027002402c80610e0204e401f939b01ba19f405f8015008a) (ReplayFast.packedGroup 0 0x1240008007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34114 : (runProg 6 (evenMask 217) (s34114,get4 s34114 0) p34114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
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
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h4 h8 h16 h20 h60 h63 h64 h68 h80 h88 h100 h103 h120 h124 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s34114 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3533,(R Z7035 u64 64),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4442,Z7745,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1645,(R Z5138 u100 100),Z1645,Z1645⟩,⟨(R u109 Z2362 109),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z244,Z3722,Z7312,Z244⟩,⟨Z1116,(R (R Z4672 u63 63) u127 127),Z1116,Z1116⟩,⟨Z1925,(R (R Z5267 u63 63) u127 127),Z1925,Z1925⟩,⟨(R u113 Z2553 113),Z6224,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z466,(R (R Z4020 u8 8) u103 103),Z7546,Z466⟩,⟨Z1347,(R Z4836 u8 8),Z1347,Z1347⟩,⟨Z2151,(R (R Z5531 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u120 Z2871 120),(R Z6466 u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z564,(R (R Z4185 u63 63) u127 127),(R Z7650 u88 88),Z564⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z4971 u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 Z2252 60),Z5675,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6610,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,Z7103,(R u65 Z29 65)⟩,⟨Z934,(R Z4516 u100 100),Z7771,Z934⟩,⟨Z1723,(R Z5166 u103 103),Z1723,Z1723⟩,⟨Z2435,Z6034,Z2435,Z2435⟩⟩,⟨⟨Z285,Z3774,Z7368,Z285⟩,⟨Z1149,(R Z4739 u8 8),Z1149,Z1149⟩,⟨Z1960,Z5296,Z1960,Z1960⟩,⟨(R u113 Z2603 113),(R Z6356 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z498,Z4062,(R Z7572 u88 88),Z498⟩,⟨Z1380,(R (R (R Z4860 u8 8) u100 100) u103 103),Z1380,Z1380⟩,⟨Z2176,Z5567,Z2176,Z2176⟩,⟨(R u113 Z2928 113),Z6496,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z595,Z4219,(R Z7669 u88 88),Z595⟩,⟨(R u93 Z1491 93),(R (R Z5001 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2290 u100 100),(R Z5711 u100 100),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u120 Z3304 120),Z6664,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,Z7160,(R u65 Z69 65)⟩,⟨(R u20 Z994 20),(R (R Z4560 u100 100) u103 103),(R Z7795 u64 64),(R u20 Z994 20)⟩,⟨Z1787,Z5215,Z1787,Z1787⟩,⟨(R u49 Z2490 49),Z6089,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z315,Z3866,Z7493,Z315⟩,⟨(R Z1199 u88 88),(R Z4761 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1984,Z5449,Z1984,Z1984⟩,⟨(R u113 Z2714 113),Z6394,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z515,Z4104,Z7607,Z515⟩,⟨Z1408,(R (R (R Z4893 u8 8) u63 63) u127 127),Z1408,Z1408⟩,⟨Z2209,Z5606,Z2209,Z2209⟩,⟨Z2990,Z6538,Z2990,Z2990⟩⟩,⟨⟨Z671,(R (R Z4252 u63 63) u127 127),Z7695,Z671⟩,⟨(R u29 Z1507 29),Z5037,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2313 109),Z5736,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,(R Z6916 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,(R Z7256 u64 64),(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),(R (R Z4620 u63 63) u127 127),Z7821,(R u93 Z1070 93)⟩,⟨(R u4 Z1827 4),Z5240,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u113 Z2516 113),Z6156,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z383,(R Z3982 u8 8),Z7516,Z383⟩,⟨(R u93 Z1293 93),(R Z4799 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2071,(R Z5483 u103 103),Z2071,Z2071⟩,⟨(R u120 Z2774 120),Z6432,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z545,Z4146,(R Z7631 u64 64),Z545⟩,⟨Z1425,Z4926,Z1425,Z1425⟩,⟨Z2236,Z5641,Z2236,Z2236⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6568 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),Z4351,(R Z7722 u64 64),(R Z774 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5072 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2330 45),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3456,(R Z6979 u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3542,Z7061,(R u1 Z12 1)⟩,⟨(R u20 Z894 20),Z4463,Z7749,(R u20 Z894 20)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5146,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2381,(R (R Z5842 u63 63) u127 127),Z2381,Z2381⟩⟩,⟨⟨Z266,Z3739,(R Z7319 u64 64),Z266⟩,⟨Z1121,Z4703,Z1121,Z1121⟩,⟨Z1940,Z5278,Z1940,Z1940⟩,⟨(R u113 Z2557 113),Z6250,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z475,(R Z4030 u8 8),(R Z7551 u64 64),Z475⟩,⟨Z1354,(R Z4840 u8 8),Z1354,Z1354⟩,⟨Z2158,Z5537,Z2158,Z2158⟩,⟨(R u120 Z2878 120),(R Z6474 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z569,Z4194,(R Z7654 u88 88),Z569⟩,⟨(R u29 Z1472 29),Z4979,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 Z2256 60),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3179 u64 64),Z6620,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R (R Z7117 u64 64) u88 88),(R u65 Z34 65)⟩,⟨Z962,Z4527,(R Z7775 u64 64),Z962⟩,⟨Z1736,Z5176,Z1736,Z1736⟩,⟨Z2466,Z6050,Z2466,Z2466⟩⟩,⟨⟨Z289,Z3816,Z7375,Z289⟩,⟨Z1167,(R (R Z4743 u8 8) u103 103),Z1167,Z1167⟩,⟨Z1966,(R (R Z5302 u63 63) u127 127),Z1966,Z1966⟩,⟨(R u113 Z2613 113),Z6364,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z502,Z4074,Z7578,Z502⟩,⟨Z1384,(R (R Z4866 u8 8) u100 100),Z1384,Z1384⟩,⟨Z2180,(R (R Z5576 u63 63) u127 127),Z2180,Z2180⟩,⟨Z2946,Z6504,Z2946,Z2946⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z4226,(R Z7673 u88 88),(R (R Z613 u68 68) u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5011 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z5717 u103 103),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6674,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z7183,Z88⟩,⟨(R u20 (R u4 Z999 4) 20),(R Z4584 u100 100),Z7801,(R u20 (R u4 Z999 4) 20)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5221 u63 63) u127 127),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2498 49),Z6118,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z328,Z3875,Z7499,Z328⟩,⟨(R u20 Z1206 20),(R Z4769 u8 8),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1999,Z5457,Z1999,Z1999⟩,⟨Z2734,(R Z6404 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z529,(R (R Z4118 u63 63) u127 127),Z7613,Z529⟩,⟨Z1412,Z4904,Z1412,Z1412⟩,⟨Z2214,(R Z5611 u100 100),Z2214,Z2214⟩,⟨(R Z2994 u124 124),Z6543,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z714,Z4319,Z7703,Z714⟩,⟨(R u93 Z1527 93),(R (R Z5050 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2317 109),(R (R Z5742 u63 63) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3363,(R Z6947 u88 88),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3690,(R Z7271 u64 64),(R u4 Z156 4)⟩,⟨(R u93 Z1083 93),(R Z4643 u103 103),Z7828,(R u93 Z1083 93)⟩,⟨Z1832,(R (R Z5246 u63 63) u127 127),Z1832,Z1832⟩,⟨(R u113 Z2521 113),Z6178,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z3992 u8 8),Z7526,(R (R Z403 u80 80) u88 88)⟩,⟨Z1323,(R Z4808 u8 8),Z1323,Z1323⟩,⟨Z2083,Z5492,Z2083,Z2083⟩,⟨Z2780,Z6440,Z2780,Z2780⟩⟩,⟨⟨Z550,(R Z4152 u100 100),(R Z7635 u88 88),Z550⟩,⟨(R u60 Z1429 60),Z4930,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2240,(R (R Z5652 u63 63) u127 127),Z2240,Z2240⟩,⟨(R u60 Z3056 60),Z6580,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4366 u63 63) u127 127),(R Z7732 u64 64),(R u16 Z781 16)⟩,⟨(R u29 Z1565 29),Z5097,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2334 45),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3463,(R Z6991 u64 64),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,Z7086,(R u65 Z21 65)⟩,⟨Z908,(R (R Z4468 u63 63) u127 127),Z7754,Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5151 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2386 45),Z5855,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z273 u8 8),Z3760,(R Z7339 u88 88),(R Z273 u8 8)⟩,⟨Z1140,(R (R Z4708 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1947,(R (R Z5284 u63 63) u127 127),Z1947,Z1947⟩,⟨(R u49 Z2578 49),Z6262,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z485,(R (R (R Z4046 u8 8) u63 63) u127 127),Z7559,Z485⟩,⟨Z1358,(R (R Z4849 u8 8) u100 100),Z1358,Z1358⟩,⟨Z2162,(R Z5546 u100 100),Z2162,Z2162⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6482 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u16 (R u4 Z576 4) 16),Z4203,(R Z7660 u88 88),(R u16 (R u4 Z576 4) 16)⟩,⟨(R u29 Z1483 29),(R Z4983 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2260,Z5693,Z2260,Z2260⟩,⟨Z3183,(R Z6628 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3596,Z7138,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z983 u84 84),Z4536,Z7780,(R Z983 u84 84)⟩,⟨(R Z1759 u100 100),(R (R Z5182 u63 63) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2475,Z6062,Z2475,Z2475⟩⟩,⟨⟨Z293,Z3824,Z7381,Z293⟩,⟨Z1186,(R (R (R Z4750 u8 8) u63 63) u127 127),Z1186,Z1186⟩,⟨Z1970,Z5420,Z1970,Z1970⟩,⟨(R u113 Z2617 113),Z6372,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z506,(R Z4083 u100 100),(R Z7587 u64 64),Z506⟩,⟨Z1390,(R (R (R Z4875 u8 8) u63 63) u127 127),Z1390,Z1390⟩,⟨Z2185,Z5587,Z2185,Z2185⟩,⟨(R u60 Z2959 60),Z6514,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z618,Z4235,(R Z7680 u88 88),Z618⟩,⟨(R u93 Z1499 93),(R (R (R Z5020 u63 63) u100 100) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2300 45),Z5723,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3325,Z6696,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3647,Z7212,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u20 (R u4 Z1003 4) 20),Z4595,Z7806,(R u20 (R u4 Z1003 4) 20)⟩,⟨(R Z1817 u103 103),Z5228,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2508 113),Z6130,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z334,Z3879,(R Z7503 u88 88),Z334⟩,⟨(R u29 Z1255 29),(R Z4773 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2032,(R Z5464 u100 100),Z2032,Z2032⟩,⟨Z2753,Z6414,Z2753,Z2753⟩⟩,⟨⟨Z534,Z4124,(R Z7617 u64 64),Z534⟩,⟨Z1416,Z4910,Z1416,Z1416⟩,⟨Z2223,Z5618,Z2223,Z2223⟩,⟨Z2999,Z6550,Z2999,Z2999⟩⟩,⟨⟨(R Z721 u80 80),(R Z4332 u100 100),Z7710,(R Z721 u80 80)⟩,⟨(R u93 Z1531 93),Z5060,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2321 109),(R (R Z5753 u100 100) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3382,Z6953,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3710,Z7280,(R u1 Z200 1)⟩,⟨Z1098,Z4652,Z7835,Z1098⟩,⟨(R u4 Z1837 4),(R (R Z5257 u63 63) u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u49 Z2528 49),Z6194,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4008 u8 8),Z7535,(R u65 Z434 65)⟩,⟨Z1332,(R (R Z4818 u8 8) u103 103),Z1332,Z1332⟩,⟨(R u109 Z2115 109),(R (R Z5502 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2806,(R Z6450 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z556,(R Z4160 u103 103),(R Z7640 u88 88),Z556⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z4936 u63 63) u127 127),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2244,(R (R Z5662 u63 63) u127 127),Z2244,Z2244⟩,⟨(R u60 Z3066 60),Z6590,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 Z789 16),Z4402,Z7736,(R u16 Z789 16)⟩,⟨(R u93 Z1582 93),(R Z5117 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2338 45),Z5800,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3498,(R Z7008 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R Z7095 u88 88),(R u65 Z25 65)⟩,⟨(R Z930 u84 84),Z4507,(R Z7767 u64 64),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5158,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2409 109),Z5919,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z281,Z3765,Z7354,Z281⟩,⟨(R Z1145 u88 88),(R Z4733 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1951,(R Z5290 u103 103),Z1951,Z1951⟩,⟨(R u49 Z2589 49),Z6350,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z491,Z4052,(R Z7568 u88 88),Z491⟩,⟨Z1368,(R Z4854 u8 8),Z1368,Z1368⟩,⟨Z2170,(R Z5560 u103 103),Z2170,Z2170⟩,⟨Z2893,(R Z6488 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u16 (R u4 Z582 4) 16),Z4212,(R Z7665 u88 88),(R u16 (R u4 Z582 4) 16)⟩,⟨(R u93 Z1487 93),(R (R Z4990 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2272,(R (R Z5707 u63 63) u127 127),Z2272,Z2272⟩,⟨Z3206,Z6654,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,Z7153,(R u1 Z45 1)⟩,⟨Z988,(R (R Z4551 u63 63) u127 127),Z7785,Z988⟩,⟨Z1763,Z5209,Z1763,Z1763⟩,⟨(R Z2484 u80 80),Z6080,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z297,Z3859,Z7395,Z297⟩,⟨(R Z1195 u88 88),(R Z4757 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1974,Z5436,Z1974,Z1974⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z6384,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z510,(R Z4092 u103 103),Z7597,Z510⟩,⟨Z1395,(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),Z1395,Z1395⟩,⟨Z2189,(R Z5598 u100 100),Z2189,Z2189⟩,⟨Z2978,Z6524,Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4247,(R (R Z7687 u64 64) u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),(R Z5030 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2306 45),(R Z5730 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3335,(R Z6708 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,(R Z7235 u88 88),(R u65 Z125 65)⟩,⟨(R u20 (R u4 Z1008 4) 20),Z4604,(R Z7816 u64 64),(R u20 (R u4 Z1008 4) 20)⟩,⟨(R u4 Z1822 4),Z5236,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u113 Z2512 113),Z6140,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z3976 u8 8),(R Z7509 u88 88),(R Z349 u103 103)⟩,⟨(R u93 Z1281 93),(R Z4777 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5474,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u120 Z2764 120),Z6422,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z541,Z4136,(R Z7622 u64 64),Z541⟩,⟨(R u60 Z1420 60),Z4916,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2230,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2230,Z2230⟩,⟨(R (R Z3046 u124 124) u127 127),Z6560,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z750,(R Z4340 u103 103),Z7716,Z750⟩,⟨(R u93 Z1535 93),(R Z5065 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2325 109),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3422,(R Z6973 u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3716,(R Z7291 u64 64),(R u65 Z226 65)⟩,⟨Z1107,Z4667,(R Z7842 u64 64),Z1107⟩,⟨(R u109 Z1905 109),Z5261,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2549 113),Z6210,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4012 u8 8) u100 100),Z7542,(R u65 Z447 65)⟩,⟨Z1337,(R (R Z4828 u8 8) u100 100),Z1337,Z1337⟩,⟨Z2133,(R (R Z5520 u63 63) u127 127),Z2133,Z2133⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6458 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z560,Z4170,(R Z7644 u88 88),Z560⟩,⟨Z1451,Z4960,Z1451,Z1451⟩,⟨(R u60 Z2248 60),(R Z5667 u100 100),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6600 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4422,Z7741,(R u16 (R Z798 u8 8) 16)⟩,⟨Z1606,(R Z5128 u100 100),Z1606,Z1606⟩,⟨(R u109 Z2358 109),(R (R Z5810 u63 63) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3527,Z7020,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,(R Z7041 u88 88),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4444,Z7746,(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5139,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2363 109),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z247,Z3733,Z7314,Z247⟩,⟨Z1117,(R (R Z4690 u63 63) u127 127),Z1117,Z1117⟩,⟨Z1930,(R Z5271 u100 100),Z1930,Z1930⟩,⟨(R u113 Z2554 113),Z6238,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z469,(R Z4023 u8 8),Z7547,Z469⟩,⟨Z1348,(R (R (R Z4837 u8 8) u63 63) u127 127),Z1348,Z1348⟩,⟨Z2154,Z5533,Z2154,Z2154⟩,⟨(R u120 Z2872 120),(R Z6468 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z565,(R (R Z4186 u63 63) u127 127),(R (R Z7651 u64 64) u88 88),Z565⟩,⟨(R (R Z1464 u84 84) u124 124),Z4973,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2253,(R (R Z5679 u63 63) u127 127),Z2253,Z2253⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6612,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,(R Z7106 u64 64),(R u65 Z30 65)⟩,⟨Z936,Z4519,Z7772,Z936⟩,⟨Z1729,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1729,Z1729⟩,⟨(R u16 Z2442 16),Z6036,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z286,Z3810,(R Z7369 u64 64),Z286⟩,⟨Z1154,(R Z4740 u8 8),Z1154,Z1154⟩,⟨Z1961,(R (R Z5297 u63 63) u127 127),Z1961,Z1961⟩,⟨(R u113 Z2604 113),Z6358,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z499,Z4064,(R Z7575 u88 88),Z499⟩,⟨Z1381,(R (R Z4861 u8 8) u100 100),Z1381,Z1381⟩,⟨Z2177,(R (R Z5571 u63 63) u127 127),Z2177,Z2177⟩,⟨(R u113 Z2933 113),Z6498,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z601,Z4220,(R Z7670 u88 88),Z601⟩,⟨(R u93 Z1492 93),(R Z5002 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2291 u124 124),(R Z5712 u100 100),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u120 Z3305 120),Z6666,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R Z7169 u64 64),(R u65 Z70 65)⟩,⟨(R u20 (R u4 Z995 4) 20),(R Z4564 u100 100),(R Z7796 u64 64),(R u20 (R u4 Z995 4) 20)⟩,⟨Z1788,Z5216,Z1788,Z1788⟩,⟨(R u49 Z2492 49),(R Z6100 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z320,Z3868,Z7494,Z320⟩,⟨Z1200,(R Z4763 u8 8),Z1200,Z1200⟩,⟨Z1987,(R (R Z5453 u63 63) u127 127),Z1987,Z1987⟩,⟨(R u113 Z2719 113),(R Z6398 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z518,Z4114,Z7608,Z518⟩,⟨Z1409,(R Z4896 u8 8),Z1409,Z1409⟩,⟨Z2210,(R (R Z5607 u63 63) u127 127),Z2210,Z2210⟩,⟨Z2991,Z6540,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z682 16),Z4314,(R Z7696 u64 64),(R u16 Z682 16)⟩,⟨(R u29 Z1508 29),Z5040,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2314 109),(R (R Z5737 u63 63) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3353,Z6918,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,Z7260,(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),(R Z4623 u103 103),(R Z7822 u64 64),(R u93 Z1076 93)⟩,⟨(R u4 Z1828 4),Z5241,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u113 Z2517 113),(R Z6167 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R Z3983 u8 8),Z7517,(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1304,(R Z4802 u8 8),Z1304,Z1304⟩,⟨(R u120 Z2072 120),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2775 120),Z6434,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z546,Z4147,(R Z7632 u64 64),Z546⟩,⟨(R u60 Z1426 60),(R Z4927 u100 100),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2237,(R (R Z5642 u63 63) u127 127),Z2237,Z2237⟩,⟨(R Z3051 u127 127),Z6570,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z776,Z4352,Z7727,Z776⟩,⟨(R u29 Z1555 29),Z5091,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),(R Z5774 u100 100),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3458,(R Z6980 u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,Z7064,(R u1 Z18 1)⟩,⟨(R u20 Z897 20),Z4464,Z7751,(R u20 Z897 20)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5147 u63 63) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2382,Z5845,Z2382,Z2382⟩⟩,⟨⟨Z267,Z3756,(R Z7320 u88 88),Z267⟩,⟨Z1127,Z4704,Z1127,Z1127⟩,⟨Z1943,Z5279,Z1943,Z1943⟩,⟨(R u113 Z2558 113),Z6254,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z476,(R Z4031 u8 8),Z7554,Z476⟩,⟨Z1355,(R (R Z4841 u8 8) u103 103),Z1355,Z1355⟩,⟨Z2159,(R (R Z5541 u63 63) u127 127),Z2159,Z2159⟩,⟨(R u120 Z2880 120),(R Z6476 u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u16 (R u4 Z570 4) 16),Z4195,(R Z7655 u88 88),(R u16 (R u4 Z570 4) 16)⟩,⟨(R u29 Z1473 29),Z4980,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2257,Z5687,Z2257,Z2257⟩,⟨(R Z3180 u64 64),Z6622,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z7119,Z35⟩,⟨Z979,Z4528,Z7776,Z979⟩,⟨Z1755,(R (R Z5177 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2467,(R Z6054 u88 88),Z2467,Z2467⟩⟩,⟨⟨Z290,Z3817,(R Z7376 u64 64),Z290⟩,⟨Z1169,(R Z4744 u8 8),Z1169,Z1169⟩,⟨Z1967,Z5305,Z1967,Z1967⟩,⟨(R u113 Z2614 113),Z6366,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z503,Z4078,Z7581,Z503⟩,⟨Z1385,(R (R (R (R Z4867 u8 8) u63 63) u100 100) u127 127),Z1385,Z1385⟩,⟨Z2182,Z5579,Z2182,Z2182⟩,⟨(R u60 Z2947 60),Z6508,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z615 u68 68),Z4227,(R Z7675 u88 88),(R Z615 u68 68)⟩,⟨(R u93 Z1496 93),(R Z5014 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),Z5718,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3318,Z6676,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3642,(R Z7203 u88 88),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u20 Z1000 20),(R (R (R Z4587 u63 63) u100 100) u127 127),(R Z7802 u64 64),(R u20 Z1000 20)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5224,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2505 49),(R Z6122 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z329,Z3876,(R Z7500 u64 64),Z329⟩,⟨(R u20 Z1212 20),(R Z4770 u8 8),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2001,Z5458,Z2001,Z2001⟩,⟨Z2742,Z6406,Z2742,Z2742⟩⟩,⟨⟨Z530,(R (R Z4119 u63 63) u127 127),Z7614,Z530⟩,⟨Z1413,Z4906,Z1413,Z1413⟩,⟨Z2217,(R Z5612 u100 100),Z2217,Z2217⟩,⟨(R Z2995 u124 124),Z6544,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4323,(R Z7704 u64 64),(R Z718 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5056 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2318 109),Z5745,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3373,Z6948,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z3691,Z7273,(R u20 (R u4 Z161 4) 20)⟩,⟨Z1091,(R Z4644 u103 103),Z7830,Z1091⟩,⟨(R u4 Z1833 4),Z5247,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2522,Z6182,Z2522,Z2522⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R Z3999 u8 8),Z7531,(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨Z1328,(R (R (R Z4812 u8 8) u63 63) u127 127),Z1328,Z1328⟩,⟨(R u45 Z2084 45),(R (R Z5493 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2785,Z6442,Z2785,Z2785⟩⟩,⟨⟨Z551,Z4155,(R Z7636 u88 88),Z551⟩,⟨(R u20 Z1430 20),Z4931,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2241,(R Z5653 u100 100),Z2241,Z2241⟩,⟨(R u60 Z3060 60),Z6582,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4367 u63 63) u127 127),Z7733,(R u16 Z783 16)⟩,⟨(R u29 Z1567 29),(R (R Z5101 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2335 45),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3464,Z6995,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,Z7087,(R u65 Z22 65)⟩,⟨Z926,Z4470,Z7757,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5152 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2393 45),(R (R Z5856 u63 63) u127 127),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z275,Z3762,(R Z7340 u88 88),Z275⟩,⟨(R Z1142 u88 88),(R (R Z4730 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1948,(R Z5285 u103 103),Z1948,Z1948⟩,⟨(R u49 Z2579 49),Z6270,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z486,(R (R (R Z4047 u8 8) u63 63) u127 127),Z7564,Z486⟩,⟨Z1359,(R Z4850 u8 8),Z1359,Z1359⟩,⟨Z2164,(R (R (R Z5550 u63 63) u100 100) u127 127),Z2164,Z2164⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z6484 u88 88),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u16 Z577 16),Z4204,(R Z7661 u88 88),(R u16 Z577 16)⟩,⟨(R u93 Z1484 93),Z4984,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2261 60),Z5696,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3195,Z6630,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3613,Z7145,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z984 u84 84),Z4547,(R Z7781 u64 64),(R Z984 u84 84)⟩,⟨(R Z1760 u100 100),(R (R Z5186 u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2478,Z6066,Z2478,Z2478⟩⟩,⟨⟨Z294,Z3830,(R Z7382 u64 64),Z294⟩,⟨Z1187,(R Z4751 u8 8),Z1187,Z1187⟩,⟨Z1971,Z5422,Z1971,Z1971⟩,⟨Z2626,Z6378,Z2626,Z2626⟩⟩,⟨⟨Z507,(R Z4084 u100 100),Z7589,Z507⟩,⟨Z1391,(R (R Z4876 u8 8) u103 103),Z1391,Z1391⟩,⟨Z2186,(R Z5588 u100 100),Z2186,Z2186⟩,⟨(R u60 Z2961 60),Z6518,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4236,(R (R Z7684 u64 64) u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,Z5022,Z1500,Z1500⟩,⟨(R u45 Z2301 45),(R (R Z5724 u63 63) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3327,Z6702,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R Z7214 u64 64),(R u1 Z101 1)⟩,⟨(R u20 Z1004 20),Z4596,(R Z7807 u64 64),(R u20 Z1004 20)⟩,⟨Z1819,Z5230,Z1819,Z1819⟩,⟨(R u113 Z2509 113),Z6131,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z340,Z3881,(R Z7504 u88 88),Z340⟩,⟨(R u29 Z1260 29),(R (R Z4774 u8 8) u100 100),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2035,(R (R Z5465 u100 100) u103 103),Z2035,Z2035⟩,⟨Z2754,Z6416,Z2754,Z2754⟩⟩,⟨⟨Z536,Z4130,Z7618,Z536⟩,⟨(R u60 Z1417 60),(R Z4911 u100 100),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2224,Z5620,Z2224,Z2224⟩,⟨(R u60 Z3009 60),Z6552,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z722,Z4333,(R Z7711 u64 64),Z722⟩,⟨(R u93 Z1532 93),Z5062,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2322 109),(R Z5754 u100 100),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3384,Z6956,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3712,(R Z7282 u64 64),(R u1 Z201 1)⟩,⟨Z1099,Z4655,(R Z7836 u64 64),Z1099⟩,⟨(R u4 Z1838 4),(R Z5258 u100 100),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u49 Z2529 49),Z6198,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4009 u8 8) u100 100),Z7536,(R u65 Z440 65)⟩,⟨Z1333,(R Z4819 u8 8),Z1333,Z1333⟩,⟨(R u109 Z2116 109),(R (R Z5508 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2810 u56 56),(R Z6452 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z557,Z4162,(R Z7641 u88 88),Z557⟩,⟨Z1440,Z4953,Z1440,Z1440⟩,⟨(R u60 Z2245 60),(R Z5663 u100 100),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3067 60),Z6592,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z790 16),Z4403,Z7738,(R u16 Z790 16)⟩,⟨(R u93 Z1590 93),(R Z5119 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2339 45),(R (R Z5801 u63 63) u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3501,Z7011,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,Z7099,(R u65 Z26 65)⟩,⟨(R Z931 u84 84),(R (R Z4510 u63 63) u127 127),(R Z7768 u64 64),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5159,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2412 109),Z5939,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z282,Z3767,Z7357,Z282⟩,⟨Z1146,(R Z4734 u8 8),Z1146,Z1146⟩,⟨Z1954,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1954,Z1954⟩,⟨(R u49 Z2590 49),Z6352,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z492,Z4054,(R Z7569 u88 88),Z492⟩,⟨Z1369,(R Z4857 u8 8),Z1369,Z1369⟩,⟨Z2171,(R Z5561 u103 103),Z2171,Z2171⟩,⟨(R u49 Z2895 49),(R (R Z6490 u64 64) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 (R u4 Z583 4) 16),(R Z4215 u100 100),(R (R Z7666 u64 64) u88 88),(R u16 (R u4 Z583 4) 16)⟩,⟨(R u93 Z1488 93),Z4991,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2275,(R Z5708 u100 100),Z2275,Z2275⟩,⟨Z3207,Z6656,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,Z7154,(R u65 Z66 65)⟩,⟨(R u20 Z990 20),(R (R Z4552 u63 63) u127 127),(R Z7786 u64 64),(R u20 Z990 20)⟩,⟨Z1765,Z5211,Z1765,Z1765⟩,⟨(R Z2485 u80 80),Z6082,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z298,Z3860,(R Z7397 u64 64),Z298⟩,⟨(R Z1196 u88 88),(R (R Z4758 u8 8) u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1975,Z5441,Z1975,Z1975⟩,⟨(R u49 Z2682 49),Z6386,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z511,Z4094,Z7598,Z511⟩,⟨Z1396,(R Z4884 u8 8),Z1396,Z1396⟩,⟨Z2197,Z5599,Z2197,Z2197⟩,⟨Z2979,Z6534,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4248,Z7688,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1504 29),(R Z5034 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2307 45),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3337,(R Z6711 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3674,(R Z7236 u88 88),(R u65 Z126 65)⟩,⟨(R u20 (R u4 Z1009 4) 20),Z4615,(R Z7817 u64 64),(R u20 (R u4 Z1009 4) 20)⟩,⟨Z1823,(R Z5237 u100 100),Z1823,Z1823⟩,⟨(R u113 Z2513 113),Z6146,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z350 u103 103),(R Z3978 u8 8),(R Z7510 u88 88),(R Z350 u103 103)⟩,⟨(R u93 Z1286 93),(R Z4779 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5475,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2768,Z6426,Z2768,Z2768⟩⟩,⟨⟨Z542,Z4138,Z7625,Z542⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z4920 u63 63) u127 127),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2231,Z5633,Z2231,Z2231⟩,⟨(R (R Z3047 u124 124) u127 127),Z6562,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z771 u80 80),Z4343,(R Z7717 u64 64),(R Z771 u80 80)⟩,⟨(R u93 Z1536 93),Z5066,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2326 109),(R Z5768 u100 100),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3427,(R Z6974 u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3718,(R Z7292 u64 64),(R u65 Z227 65)⟩,⟨Z1108,Z4668,(R Z7850 u64 64),Z1108⟩,⟨(R u109 Z1906 109),Z5262,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2550 113),Z6212,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z455,(R Z4015 u8 8),Z7543,Z455⟩,⟨Z1344,(R Z4829 u8 8),Z1344,Z1344⟩,⟨Z2136,(R Z5522 u100 100),Z2136,Z2136⟩,⟨(R u120 Z2867 120),(R Z6460 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z561,Z4172,(R Z7645 u88 88),Z561⟩,⟨(R Z1460 u84 84),Z4961,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2249,(R Z5670 u100 100),Z2249,Z2249⟩,⟨(R (R u60 Z3075 60) u64 64),Z6604,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4426,Z7742,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1623 16),Z5129,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2359 109),(R (R Z5816 u63 63) u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3528,(R Z7026 u64 64),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,Z7055,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4451,(R Z7747 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1654 u88 88),Z5142,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2364 109),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z255,Z3735,Z7315,Z255⟩,⟨Z1119,(R (R Z4691 u63 63) u127 127),Z1119,Z1119⟩,⟨Z1936,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1936,Z1936⟩,⟨(R u113 Z2555 113),Z6242,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z471,(R Z4024 u8 8),Z7549,Z471⟩,⟨Z1349,(R Z4838 u8 8),Z1349,Z1349⟩,⟨Z2156,(R Z5534 u103 103),Z2156,Z2156⟩,⟨(R u120 Z2874 120),(R Z6470 u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4187 u63 63) u127 127),(R Z7652 u88 88),(R u16 Z566 16)⟩,⟨(R (R Z1465 u84 84) u124 124),Z4974,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u60 Z2254 60),(R Z5681 u103 103),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6614,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R Z7111 u88 88),(R u65 Z31 65)⟩,⟨(R u20 Z941 20),Z4520,Z7773,(R u20 Z941 20)⟩,⟨Z1734,Z5172,Z1734,Z1734⟩,⟨(R u16 Z2453 16),Z6038,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z287,Z3811,Z7370,Z287⟩,⟨Z1155,(R (R Z4741 u8 8) u100 100),Z1155,Z1155⟩,⟨Z1962,Z5298,Z1962,Z1962⟩,⟨(R u113 Z2605 113),Z6360,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z500,Z4066,(R Z7576 u88 88),Z500⟩,⟨Z1382,(R (R Z4862 u8 8) u100 100),Z1382,Z1382⟩,⟨Z2178,Z5572,Z2178,Z2178⟩,⟨(R u113 Z2939 113),Z6500,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z607,(R Z4223 u103 103),(R Z7671 u88 88),Z607⟩,⟨(R u93 Z1493 93),Z5006,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5715 u100 100),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3306,Z6668,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,Z7170,(R u65 Z71 65)⟩,⟨(R u20 Z996 20),(R Z4568 u100 100),Z7797,(R u20 Z996 20)⟩,⟨Z1789,Z5217,Z1789,Z1789⟩,⟨(R u49 Z2494 49),Z6102,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3873,Z7495,(R Z321 u8 8)⟩,⟨(R u20 Z1202 20),(R Z4766 u8 8),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1996,Z5455,Z1996,Z1996⟩,⟨(R u113 Z2720 113),(R Z6400 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z519,Z4115,Z7610,Z519⟩,⟨Z1410,(R (R (R Z4897 u8 8) u63 63) u127 127),Z1410,Z1410⟩,⟨Z2211,(R Z5608 u100 100),Z2211,Z2211⟩,⟨Z2992,Z6541,Z2992,Z2992⟩⟩,⟨⟨Z688,Z4316,Z7697,Z688⟩,⟨(R u29 Z1509 29),(R (R Z5041 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2315 109),Z5738,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3359,(R Z6920 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3684,(R Z7264 u64 64),(R Z139 u68 68)⟩,⟨(R u93 Z1077 93),(R Z4627 u103 103),Z7823,(R u93 Z1077 93)⟩,⟨Z1830,Z5242,Z1830,Z1830⟩,⟨(R u113 Z2518 113),(R Z6168 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),(R Z3984 u8 8),Z7522,(R (R Z401 u68 68) u80 80)⟩,⟨Z1307,(R Z4804 u8 8),Z1307,Z1307⟩,⟨(R u120 Z2076 120),Z5488,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2776 120),Z6436,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z547,Z4148,(R Z7633 u88 88),Z547⟩,⟨(R u20 Z1427 20),Z4928,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2238,Z5645,Z2238,Z2238⟩,⟨(R u60 Z3054 60),Z6572,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z778 16),Z4362,Z7730,(R u16 Z778 16)⟩,⟨(R u29 Z1556 29),Z5093,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2332 45),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3460,(R (R Z6981 u64 64) u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3551,Z7065,(R u65 Z19 65)⟩,⟨Z900,(R (R Z4466 u63 63) u127 127),Z7752,Z900⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5148 u100 100),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u45 Z2383 45),(R (R Z5846 u63 63) u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3758,Z7328,(R Z269 u8 8)⟩,⟨Z1131,(R (R Z4705 u63 63) u127 127),Z1131,Z1131⟩,⟨Z1945,Z5280,Z1945,Z1945⟩,⟨Z2574,Z6255,Z2574,Z2574⟩⟩,⟨⟨Z478,(R Z4043 u8 8),Z7555,Z478⟩,⟨Z1356,(R Z4844 u8 8),Z1356,Z1356⟩,⟨Z2160,(R (R Z5543 u100 100) u103 103),Z2160,Z2160⟩,⟨(R u120 Z2883 120),(R Z6478 u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u4 Z573 4),Z4196,(R Z7658 u88 88),(R u4 Z573 4)⟩,⟨(R u29 Z1477 29),(R Z4981 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2258 60),Z5688,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R Z3181 u64 64),Z6623,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3594,Z7122,(R u4 (R u1 Z36 1) 4)⟩,⟨Z980,Z4534,Z7777,Z980⟩,⟨Z1756,Z5178,Z1756,Z1756⟩,⟨Z2472,(R Z6056 u88 88),Z2472,Z2472⟩⟩,⟨⟨Z291,Z3821,Z7378,Z291⟩,⟨Z1170,(R Z4746 u8 8),Z1170,Z1170⟩,⟨Z1968,(R (R Z5306 u63 63) u127 127),Z1968,Z1968⟩,⟨(R u113 Z2615 113),Z6368,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z504,Z4079,Z7582,Z504⟩,⟨Z1388,(R Z4869 u8 8),Z1388,Z1388⟩,⟨Z2183,(R (R Z5580 u63 63) u127 127),Z2183,Z2183⟩,⟨(R u60 Z2950 60),Z6510,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z4228,(R Z7676 u88 88),(R (R Z616 u68 68) u80 80)⟩,⟨(R u93 Z1497 93),(R Z5015 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2298 45),Z5719,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3319,(R Z6688 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3644,Z7204,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u20 (R u4 Z1001 4) 20),(R (R (R Z4588 u63 63) u100 100) u127 127),Z7803,(R u20 (R u4 Z1001 4) 20)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5226,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2506 113),(R Z6124 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z331,Z3877,(R Z7501 u88 88),Z331⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4771 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2030,Z5459,Z2030,Z2030⟩,⟨Z2743,Z6410,Z2743,Z2743⟩⟩,⟨⟨Z531,(R (R Z4120 u63 63) u127 127),Z7615,Z531⟩,⟨Z1414,Z4908,Z1414,Z1414⟩,⟨Z2219,(R Z5615 u100 100),Z2219,Z2219⟩,⟨(R Z2996 u124 124),Z6546,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4327,Z7706,(R Z719 u80 80)⟩,⟨(R u93 Z1529 93),Z5058,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2319 109),(R (R Z5746 u63 63) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,Z6950,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u8 8),Z3707,Z7275,(R (R u4 Z163 4) u8 8)⟩,⟨Z1095,(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z7831 u64 64),Z1095⟩,⟨(R u4 Z1834 4),(R Z5248 u100 100),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u49 Z2525 49),(R Z6186 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),(R Z4006 u8 8),Z7533,(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨Z1329,(R Z4815 u8 8),Z1329,Z1329⟩,⟨(R u45 Z2089 45),(R (R Z5498 u63 63) u127 127),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2787,(R Z6446 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z554,Z4156,(R Z7637 u88 88),Z554⟩,⟨(R u60 (R u20 Z1431 20) 60),Z4932,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2242,(R Z5655 u103 103),Z2242,Z2242⟩,⟨(R u60 Z3061 60),Z6584,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4368 u63 63) u127 127),Z7734,(R u16 Z784 16)⟩,⟨(R u93 Z1580 93),Z5104,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2336 45),(R Z5791 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3471,(R Z7000 u64 64),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,Z7091,(R u65 Z23 65)⟩,⟨Z927,Z4479,(R Z7758 u64 64),Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5155 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2395 45),(R (R Z5862 u63 63) u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z276,Z3763,(R Z7341 u88 88),Z276⟩,⟨(R Z1143 u88 88),(R (R Z4731 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1949,(R Z5286 u103 103),Z1949,Z1949⟩,⟨(R u49 Z2586 49),Z6278,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z488,(R (R (R Z4048 u8 8) u63 63) u127 127),(R Z7565 u64 64),Z488⟩,⟨Z1360,(R (R Z4851 u8 8) u103 103),Z1360,Z1360⟩,⟨Z2165,Z5553,Z2165,Z2165⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z6486 u88 88),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u4 Z579 4),Z4210,(R Z7662 u88 88),(R u4 Z579 4)⟩,⟨(R u93 Z1485 93),Z4986,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2262 60),(R (R Z5697 u63 63) u127 127),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3204,Z6632,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,Z7147,(R u1 Z42 1)⟩,⟨(R Z985 u84 84),Z4548,Z7782,(R Z985 u84 84)⟩,⟨(R Z1761 u100 100),(R (R Z5192 u63 63) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2482,Z6070,Z2482,Z2482⟩⟩,⟨⟨Z295,Z3854,Z7385,Z295⟩,⟨Z1190,(R Z4753 u8 8),Z1190,Z1190⟩,⟨Z1972,Z5426,Z1972,Z1972⟩,⟨Z2628,Z6380,Z2628,Z2628⟩⟩,⟨⟨Z508,Z4087,Z7592,Z508⟩,⟨Z1393,(R (R Z4878 u8 8) u103 103),Z1393,Z1393⟩,⟨Z2187,Z5593,Z2187,Z2187⟩,⟨(R u60 Z2962 60),Z6520,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4245,(R Z7685 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),Z5027,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2302 45),(R Z5726 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3328,Z6704,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,Z7224,(R u1 Z102 1)⟩,⟨(R u20 (R u4 Z1005 4) 20),Z4600,Z7809,(R u20 (R u4 Z1005 4) 20)⟩,⟨Z1820,(R (R Z5234 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u113 Z2510 113),Z6132,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z343,Z3946,(R Z7505 u88 88),Z343⟩,⟨(R u29 Z1261 29),(R Z4775 u8 8),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2041,(R Z5467 u100 100),Z2041,Z2041⟩,⟨(R Z2757 u56 56),Z6418,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z537,Z4132,Z7620,Z537⟩,⟨(R u20 Z1418 20),Z4912,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2225,(R (R Z5624 u63 63) u127 127),Z2225,Z2225⟩,⟨Z3041,Z6554,Z3041,Z3041⟩⟩,⟨⟨Z724,Z4334,Z7712,Z724⟩,⟨(R u93 Z1533 93),(R Z5063 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2323 109),(R Z5756 u100 100),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3385,(R Z6959 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z218,Z3713,(R Z7286 u64 64),Z218⟩,⟨Z1101,Z4656,Z7840,Z1101⟩,⟨(R u45 Z1873 45),Z5259,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2530 49),Z6202,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4010 u8 8) u100 100),Z7539,(R u65 Z441 65)⟩,⟨Z1335,(R Z4821 u8 8),Z1335,Z1335⟩,⟨(R u109 Z2121 109),(R Z5511 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2817 120),(R Z6454 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z558,Z4163,(R (R Z7642 u64 64) u88 88),Z558⟩,⟨Z1442,Z4957,Z1442,Z1442⟩,⟨Z2246,(R Z5665 u100 100),Z2246,Z2246⟩,⟨(R u60 Z3068 60),Z6596,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4418 u63 63) u127 127),Z7739,(R u16 Z793 16)⟩,⟨(R u93 Z1591 93),Z5122,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2356 109),Z5802,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3505,Z7017,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,Z7100,(R u65 Z27 65)⟩,⟨(R Z932 u84 84),(R (R Z4511 u63 63) u127 127),Z7769,(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5160,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2421 109),Z6030,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z283,Z3769,Z7359,Z283⟩,⟨(R Z1147 u88 88),(R Z4736 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1956,Z5292,Z1956,Z1956⟩,⟨(R u49 Z2591 49),(R Z6354 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z496,Z4055,(R Z7570 u88 88),Z496⟩,⟨Z1370,(R (R (R Z4858 u8 8) u63 63) u127 127),Z1370,Z1370⟩,⟨Z2174,(R (R (R Z5565 u63 63) u103 103) u127 127),Z2174,Z2174⟩,⟨(R u113 Z2921 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u4 Z585 4),(R Z4216 u100 100),(R Z7667 u88 88),(R u4 Z585 4)⟩,⟨(R u93 Z1489 93),(R Z4994 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2281,(R (R Z5709 u100 100) u103 103),Z2281,Z2281⟩,⟨Z3208,Z6658,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,Z7156,(R u65 Z67 65)⟩,⟨(R u20 (R u4 Z992 4) 20),(R Z4553 u100 100),(R Z7790 u64 64),(R u20 (R u4 Z992 4) 20)⟩,⟨Z1770,Z5213,Z1770,Z1770⟩,⟨(R Z2486 u80 80),Z6086,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z299,Z3861,(R Z7489 u88 88),Z299⟩,⟨(R Z1197 u88 88),(R Z4759 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1976,(R (R Z5442 u63 63) u127 127),Z1976,Z1976⟩,⟨(R u113 Z2708 113),Z6388,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z512,Z4096,Z7605,Z512⟩,⟨Z1406,(R Z4887 u8 8),Z1406,Z1406⟩,⟨Z2198,Z5601,Z2198,Z2198⟩,⟨Z2982,Z6535,Z2982,Z2982⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4250 u63 63) u127 127),Z7689,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),(R (R (R Z5035 u63 63) u103 103) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2308 45),Z5732,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3339,Z6887,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3675,Z7241,(R u65 Z127 65)⟩,⟨Z1042,Z4616,Z7818,Z1042⟩,⟨(R u4 Z1825 4),Z5238,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u113 Z2514 113),Z6148,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z3979 u8 8),(R (R Z7511 u64 64) u88 88),(R Z351 u103 103)⟩,⟨(R u93 Z1287 93),(R Z4782 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2056 u8 8) u56 56),Z5476,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u120 Z2771 120),Z6428,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z543,Z4140,(R Z7629 u64 64),Z543⟩,⟨(R u60 Z1423 60),Z4922,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2232,(R (R Z5637 u63 63) u127 127),Z2232,Z2232⟩,⟨(R (R Z3048 u124 124) u127 127),Z6564,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z772 u80 80),Z4344,Z7720,(R Z772 u80 80)⟩,⟨Z1552,Z5067,Z1552,Z1552⟩,⟨(R u109 Z2328 109),(R Z5769 u100 100),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,(R Z6975 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3719,Z7307,(R u65 Z232 65)⟩,⟨Z1111,(R (R Z4670 u63 63) u127 127),(R Z7851 u64 64),Z1111⟩,⟨(R Z1920 u103 103),Z5263,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2551 113),Z6218,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z459,(R Z4016 u8 8),Z7544,Z459⟩,⟨Z1345,(R (R Z4830 u8 8) u103 103),Z1345,Z1345⟩,⟨Z2145,Z5526,Z2145,Z2145⟩,⟨(R u120 Z2868 120),(R Z6462 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z562,Z4183,(R Z7646 u88 88),Z562⟩,⟨(R (R Z1461 u84 84) u124 124),Z4964,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 Z2250 60),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6606,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4427,Z7743,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1628 u64 64),(R Z5130 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2360 109),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3530,Z7028,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R Z7056 u88 88),(R u1 Z8 1)⟩,⟨Z883,Z4462,Z7748,Z883⟩,⟨(R Z1655 u80 80),Z5143,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2365 109),Z5841,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z257,Z3737,Z7317,Z257⟩,⟨Z1120,(R (R Z4692 u63 63) u127 127),Z1120,Z1120⟩,⟨Z1937,(R Z5277 u103 103),Z1937,Z1937⟩,⟨(R u113 Z2556 113),(R Z6246 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z472,(R Z4029 u8 8),Z7550,Z472⟩,⟨Z1353,(R (R Z4839 u8 8) u100 100),Z1353,Z1353⟩,⟨Z2157,Z5535,Z2157,Z2157⟩,⟨(R u120 Z2877 120),(R Z6472 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u4 Z567 4),(R (R Z4188 u63 63) u127 127),(R Z7653 u88 88),(R u4 Z567 4)⟩,⟨(R u29 Z1471 29),(R (R Z4978 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2255,(R Z5682 u103 103),Z2255,Z2255⟩,⟨Z3158,Z6616,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R Z7112 u88 88),(R u65 Z32 65)⟩,⟨(R u20 Z942 20),(R Z4524 u103 103),Z7774,(R u20 Z942 20)⟩,⟨Z1735,Z5173,Z1735,Z1735⟩,⟨(R Z2456 u64 64),Z6046,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z288,Z3813,Z7372,Z288⟩,⟨Z1158,(R Z4742 u8 8),Z1158,Z1158⟩,⟨Z1963,Z5301,Z1963,Z1963⟩,⟨(R u113 Z2612 113),Z6362,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z501,Z4070,(R (R Z7577 u64 64) u88 88),Z501⟩,⟨Z1383,(R (R Z4863 u8 8) u100 100),Z1383,Z1383⟩,⟨Z2179,Z5575,Z2179,Z2179⟩,⟨Z2942,Z6502,Z2942,Z2942⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4224 u103 103),(R (R Z7672 u64 64) u88 88),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1494 93),Z5007,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R (R Z5716 u63 63) u100 100) u127 127),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u120 Z3310 120),(R Z6672 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3639,Z7177,(R Z87 u68 68)⟩,⟨(R u20 (R u4 Z997 4) 20),(R Z4572 u100 100),Z7798,(R u20 (R u4 Z997 4) 20)⟩,⟨Z1811,Z5220,Z1811,Z1811⟩,⟨(R u49 Z2495 49),Z6114,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3874,Z7498,(R Z323 u8 8)⟩,⟨Z1203,(R (R (R Z4767 u8 8) u63 63) u127 127),Z1203,Z1203⟩,⟨Z1998,(R Z5456 u103 103),Z1998,Z1998⟩,⟨Z2731,(R Z6402 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z522,Z4116,Z7612,Z522⟩,⟨Z1411,(R (R (R Z4903 u8 8) u63 63) u127 127),Z1411,Z1411⟩,⟨Z2212,(R Z5610 u100 100),Z2212,Z2212⟩,⟨(R Z2993 u124 124),Z6542,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z696,Z4318,Z7699,Z696⟩,⟨(R u29 Z1510 29),(R (R Z5046 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2316 109),Z5741,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3361,Z6946,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3689,Z7267,(R u4 Z150 4)⟩,⟨(R u93 Z1082 93),(R Z4631 u103 103),(R Z7826 u64 64),(R u93 Z1082 93)⟩,⟨(R u4 Z1831 4),Z5245,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u113 Z2519 113),Z6170,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z3991 u8 8),Z7523,(R (R Z402 u68 68) u88 88)⟩,⟨Z1315,(R Z4806 u8 8),Z1315,Z1315⟩,⟨(R (R Z2078 u100 100) u103 103),Z5489,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z2778,Z6438,Z2778,Z2778⟩⟩,⟨⟨Z548,(R Z4151 u100 100),(R Z7634 u88 88),Z548⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z4929 u103 103),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2239,(R (R Z5646 u63 63) u127 127),Z2239,Z2239⟩,⟨(R u60 Z3055 60),Z6578,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z780 16),Z4363,(R Z7731 u64 64),(R u16 Z780 16)⟩,⟨(R u29 Z1564 29),Z5096,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2333 45),(R Z5781 u100 100),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3462,Z6987,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R Z7067 u64 64),(R u65 Z20 65)⟩,⟨Z901,(R (R Z4467 u63 63) u127 127),(R Z7753 u64 64),Z901⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5150 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2384 45),(R (R Z5852 u63 63) u127 127),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3759,(R Z7332 u88 88),(R Z270 u8 8)⟩,⟨Z1138,(R (R Z4707 u63 63) u127 127),Z1138,Z1138⟩,⟨Z1946,Z5283,Z1946,Z1946⟩,⟨Z2575,Z6258,Z2575,Z2575⟩⟩,⟨⟨Z482,(R Z4044 u8 8),(R Z7556 u64 64),Z482⟩,⟨Z1357,(R (R (R Z4848 u8 8) u63 63) u127 127),Z1357,Z1357⟩,⟨Z2161,(R Z5545 u100 100),Z2161,Z2161⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6480 u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u4 Z574 4),Z4202,(R (R Z7659 u64 64) u88 88),(R u4 Z574 4)⟩,⟨(R u29 Z1479 29),Z4982,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u60 Z2259 60),(R (R Z5692 u63 63) u127 127),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3182 u64 64),Z6624,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3595,Z7137,(R u4 (R u1 Z37 1) 4)⟩,⟨Z981,Z4535,Z7778,Z981⟩,⟨Z1758,Z5181,Z1758,Z1758⟩,⟨Z2473,Z6058,Z2473,Z2473⟩⟩,⟨⟨Z292,Z3823,Z7380,Z292⟩,⟨Z1172,(R Z4749 u8 8),Z1172,Z1172⟩,⟨Z1969,(R (R Z5312 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u113 Z2616 113),Z6370,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z505,Z4080,Z7585,Z505⟩,⟨Z1389,(R Z4874 u8 8),Z1389,Z1389⟩,⟨Z2184,(R (R Z5586 u63 63) u127 127),Z2184,Z2184⟩,⟨(R u60 Z2958 60),Z6512,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4234,(R (R Z7677 u64 64) u88 88),(R (R Z617 u68 68) u80 80)⟩,⟨(R u93 Z1498 93),(R Z5016 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2299 45),Z5720,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3320,Z6690,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3645,Z7207,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u20 Z1002 20),(R Z4592 u103 103),Z7805,(R u20 Z1002 20)⟩,⟨(R Z1815 u100 100),(R Z5227 u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2507 113),Z6126,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z332,Z3878,(R Z7502 u88 88),Z332⟩,⟨Z1254,(R Z4772 u8 8),Z1254,Z1254⟩,⟨Z2031,(R (R Z5463 u63 63) u127 127),Z2031,Z2031⟩,⟨Z2744,Z6412,Z2744,Z2744⟩⟩,⟨⟨Z533,Z4122,Z7616,Z533⟩,⟨(R u20 Z1415 20),Z4909,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2220,(R (R (R Z5616 u63 63) u100 100) u127 127),Z2220,Z2220⟩,⟨(R Z2998 u124 124),Z6548,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4328,Z7709,(R Z720 u80 80)⟩,⟨(R u93 Z1530 93),Z5059,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2320 109),(R (R Z5752 u63 63) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3376,Z6952,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3708,Z7278,(R u1 Z195 1)⟩,⟨Z1096,(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z7832 u64 64),Z1096⟩,⟨(R u4 Z1836 4),Z5251,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u49 Z2527 49),Z6190,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4007 u8 8),Z7534,(R u1 Z408 1)⟩,⟨Z1330,(R (R Z4816 u8 8) u100 100),Z1330,Z1330⟩,⟨(R u109 Z2110 109),Z5501,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2803,(R Z6448 u64 64),Z2803,Z2803⟩⟩,⟨⟨Z555,(R Z4159 u103 103),(R Z7638 u88 88),Z555⟩,⟨(R u60 Z1432 60),Z4935,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2243,Z5658,Z2243,Z2243⟩,⟨(R u60 Z3062 60),Z6588,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z787 16),Z4378,Z7735,(R u16 Z787 16)⟩,⟨(R u93 Z1581 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2337 45),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3496,Z7004,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3568,(R Z7094 u64 64),(R u65 Z24 65)⟩,⟨Z929,Z4487,(R Z7762 u64 64),Z929⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2397 45),(R (R Z5868 u63 63) u127 127),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z277,Z3764,Z7353,Z277⟩,⟨(R Z1144 u88 88),(R (R Z4732 u63 63) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1950,(R Z5287 u103 103),Z1950,Z1950⟩,⟨(R u49 Z2587 49),Z6280,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z489,Z4050,(R Z7567 u88 88),Z489⟩,⟨Z1363,(R Z4852 u8 8),Z1363,Z1363⟩,⟨Z2166,(R (R Z5558 u63 63) u127 127),Z2166,Z2166⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z6487 u88 88),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u4 Z580 4),Z4211,(R Z7664 u88 88),(R u4 Z580 4)⟩,⟨(R u93 Z1486 93),Z4989,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2269,(R (R Z5701 u63 63) u127 127),Z2269,Z2269⟩,⟨Z3205,Z6636,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,Z7150,(R u1 Z44 1)⟩,⟨(R Z986 u84 84),(R (R Z4550 u63 63) u127 127),Z7784,(R Z986 u84 84)⟩,⟨(R Z1762 u100 100),Z5208,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2483 u80 80),Z6078,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z296,Z3858,(R Z7387 u64 64),Z296⟩,⟨Z1193,(R Z4755 u8 8),Z1193,Z1193⟩,⟨Z1973,(R Z5433 u100 100),Z1973,Z1973⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6382,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z509,Z4088,(R Z7596 u64 64),Z509⟩,⟨Z1394,(R (R Z4881 u8 8) u103 103),Z1394,Z1394⟩,⟨Z2188,(R (R Z5597 u63 63) u127 127),Z2188,Z2188⟩,⟨Z2965,Z6521,Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4246,(R (R Z7686 u64 64) u88 88),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z5028 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2303 45),(R Z5727 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3333,(R Z6705 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3671,(R Z7233 u88 88),(R u1 Z104 1)⟩,⟨(R u20 (R u4 Z1006 4) 20),Z4603,(R Z7811 u64 64),(R u20 (R u4 Z1006 4) 20)⟩,⟨Z1821,Z5235,Z1821,Z1821⟩,⟨(R u113 Z2511 113),Z6138,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z3974 u8 8),(R Z7506 u88 88),(R Z348 u103 103)⟩,⟨Z1278,(R (R Z4776 u8 8) u103 103),Z1278,Z1278⟩,⟨(R Z2052 u8 8),(R (R (R Z5472 u63 63) u100 100) u127 127),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u120 Z2762 120),Z6420,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z539,Z4134,Z7621,Z539⟩,⟨Z1419,Z4915,Z1419,Z1419⟩,⟨Z2229,(R Z5627 u103 103),Z2229,Z2229⟩,⟨Z3045,Z6556,Z3045,Z3045⟩⟩,⟨⟨(R u16 Z729 16),Z4336,Z7715,(R u16 Z729 16)⟩,⟨(R u93 Z1534 93),Z5064,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2324 109),(R (R (R Z5760 u63 63) u100 100) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,Z6965,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3715,(R Z7289 u64 64),(R u65 Z221 65)⟩,⟨Z1102,Z4666,(R Z7841 u64 64),Z1102⟩,⟨(R u45 Z1880 45),(R Z5260 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2532 49),Z6204,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4011 u8 8) u100 100),Z7540,(R u65 Z446 65)⟩,⟨Z1336,(R (R (R Z4825 u8 8) u63 63) u127 127),Z1336,Z1336⟩,⟨(R u109 Z2122 109),Z5516,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2820 120),(R Z6456 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z559,Z4164,(R Z7643 u88 88),Z559⟩,⟨Z1445,(R Z4958 u103 103),Z1445,Z1445⟩,⟨Z2247,(R Z5666 u100 100),Z2247,Z2247⟩,⟨(R u60 Z3072 60),(R Z6598 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4419 u63 63) u127 127),(R Z7740 u64 64),(R u16 Z796 16)⟩,⟨(R u93 Z1593 93),(R (R Z5126 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),(R (R Z5806 u63 63) u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3506,Z7019,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,Z7101,(R u65 Z28 65)⟩,⟨(R Z933 u84 84),(R (R Z4512 u63 63) u127 127),Z7770,(R Z933 u84 84)⟩,⟨Z1712,(R (R Z5164 u63 63) u127 127),Z1712,Z1712⟩,⟨(R (R Z2433 u103 103) u127 127),Z6032,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z284,Z3773,Z7362,Z284⟩,⟨Z1148,(R Z4737 u8 8),Z1148,Z1148⟩,⟨Z1957,Z5293,Z1957,Z1957⟩,⟨(R u113 Z2602 113),(R Z6355 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z497,Z4056,(R Z7571 u88 88),Z497⟩,⟨Z1376,(R (R Z4859 u8 8) u100 100),Z1376,Z1376⟩,⟨Z2175,Z5566,Z2175,Z2175⟩,⟨(R u113 Z2927 113),Z6494,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z594,Z4218,(R Z7668 u88 88),Z594⟩,⟨(R u93 Z1490 93),Z4997,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5710 u100 100),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3209,Z6660,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R Z7157 u64 64),(R u65 Z68 65)⟩,⟨(R u20 Z993 20),(R Z4556 u100 100),Z7794,(R u20 Z993 20)⟩,⟨Z1772,(R Z5214 u103 103),Z1772,Z1772⟩,⟨(R Z2487 u80 80),Z6088,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z300,Z3864,Z7490,Z300⟩,⟨(R Z1198 u88 88),(R (R Z4760 u8 8) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1983,(R Z5444 u100 100),Z1983,Z1983⟩,⟨(R u113 Z2713 113),Z6391,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z513,Z4100,Z7606,Z513⟩,⟨Z1407,(R (R (R Z4888 u8 8) u63 63) u127 127),Z1407,Z1407⟩,⟨Z2199,Z5603,Z2199,Z2199⟩,⟨Z2989,Z6536,Z2989,Z2989⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4251 u63 63) u127 127),Z7691,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),Z5036,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2312 45),Z5733,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3351,(R Z6889 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3677,Z7245,(R u65 Z128 65)⟩,⟨(R u29 Z1044 29),(R (R Z4619 u63 63) u127 127),Z7820,(R u29 Z1044 29)⟩,⟨Z1826,(R Z5239 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2515 113),Z6154,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z3980 u8 8),Z7514,(R Z352 u103 103)⟩,⟨(R u93 Z1292 93),(R (R (R Z4783 u8 8) u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 Z2070 120),(R (R Z5480 u63 63) u127 127),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2773 120),Z6430,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z544,Z4144,Z7630,Z544⟩,⟨(R u20 Z1424 20),Z4924,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2235,Z5638,Z2235,Z2235⟩,⟨(R Z3049 u124 124),(R Z6566 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4348,Z7721,(R Z773 u80 80)⟩,⟨Z1553,Z5068,Z1553,Z1553⟩,⟨Z2329,(R Z5772 u100 100),Z2329,Z2329⟩,⟨Z3454,(R Z6976 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3721,(R Z7308 u88 88),(R u65 Z233 65)⟩,⟨Z1114,(R (R Z4671 u63 63) u127 127),(R Z7852 u64 64),Z1114⟩,⟨Z1924,Z5266,Z1924,Z1924⟩,⟨(R u113 Z2552 113),Z6222,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z465,(R (R Z4019 u8 8) u103 103),(R Z7545 u64 64),Z465⟩,⟨Z1346,(R Z4831 u8 8),Z1346,Z1346⟩,⟨Z2150,Z5527,Z2150,Z2150⟩,⟨(R u120 Z2869 120),(R Z6464 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z563,Z4184,(R Z7649 u88 88),Z563⟩,⟨(R Z1462 u124 124),(R (R Z4965 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2251,Z5673,Z2251,Z2251⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6608,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4435,Z7744,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1639,(R (R Z5137 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u109 Z2361 109),(R Z5823 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3531,(R Z7030 u64 64),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34114 ok34114)
