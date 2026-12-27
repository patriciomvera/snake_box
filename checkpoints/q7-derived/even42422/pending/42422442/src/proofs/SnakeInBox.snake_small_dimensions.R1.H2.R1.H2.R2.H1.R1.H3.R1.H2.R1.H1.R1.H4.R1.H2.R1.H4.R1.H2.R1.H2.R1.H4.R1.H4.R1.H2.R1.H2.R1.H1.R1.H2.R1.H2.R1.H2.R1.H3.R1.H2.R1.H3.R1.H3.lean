import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s37003 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 57349) (lf 57349)) (node (lf 19059081228) (lf 116553870327875) (lf 19059081228) (lf 19059081228)) (node (lf 4362592303) (lf 8265096207105371308084) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 101166076067876) (lf 1826911) (lf 1826911))) (node (node (lf 40133852274697) (lf 3391835) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416491657) (lf 7896071233846752313360) (lf 12416491657) (lf 12416491657)) (node (lf 1035945575395639430) (lf 1098987171132375110) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 130856380121176) (lf 15906676901) (lf 15906676901))) (node (node (lf 783713206245908618) (lf 1008913528579162128) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 131403384971407) (lf 6420241643651337650206) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412361) (lf 8560181037701221892104) (lf 53331750412361) (lf 53331750412361)) (node (lf 13651122103080490516530) (lf 1044943977013116998) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 30238650327059) (lf 810743601377476654) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772796967) (lf 7896026213243641315372) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110881991) (lf 891809492772634638) (lf 122610110881991) (lf 122610110881991)) (node (lf 140753999085790) (lf 9002902928456405270596) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 1597579) (lf 3506479) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 7084234350616960499728) (lf 319523) (lf 319523)) (node (lf 175926223028280) (lf 105558351347776) (lf 175926223028280) (lf 175926223028280)) (node (lf 193520556818520) (lf 135251071254566) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 1006739467) (lf 3342691) (lf 1006739467) (lf 1006739467)) (node (lf 7181033515) (lf 7084261376612771282968) (lf 7181033515) (lf 7181033515)) (node (lf 57729259970569) (lf 91268592222216) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 17181868148) (lf 16577847527) (lf 16577847527))) (node (node (lf 114908697043081) (lf 107212584845336) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751766673) (lf 8264925058224903012382) (lf 106114751766673) (lf 106114751766673)) (node (lf 16309199059) (lf 9076770936559321677832) (lf 16309199059) (lf 16309199059)) (node (lf 7852564533) (lf 1098997068146311256) (lf 7852564533) (lf 7852564533))) (node (node (lf 118209782161559) (lf 98961281417251) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 8265105209906579554348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 1153055654555844622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326211) (lf 9003074065242245660740) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (node (lf 12148056197) (lf 6641602564839673528336) (lf 12148056197) (lf 12148056197)) (node (lf 1153027620231119024) (lf 963886874261880910) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 843877) (lf 118759604551736) (lf 843877) (lf 843877))) (node (node (lf 3020005381) (lf 3187075) (lf 3020005381) (lf 3020005381)) (node (lf 95119232770189) (lf 7084333434206809341976) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027415693) (lf 7674593206973476683784) (lf 14027415693) (lf 14027415693)) (node (lf 16040943787) (lf 972874287676063782) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 864777994168983582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 7822284265248361283614) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 108861046964236) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880279) (lf 7969885253729721565240) (lf 16577880279) (lf 16577880279))) (node (node (lf 48929945346069) (lf 954863182198366262) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719541) (lf 7822284274044454305838) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973385241) (lf 8707908119275567382548) (lf 5973385241) (lf 5973385241)) (node (lf 3162383) (lf 1153055658313941062) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3457353) (lf 4764852231) (lf 4764852231)) (node (lf 11745419399) (lf 6715425569931664982032) (lf 11745419399) (lf 11745419399)) (node (lf 14295801989) (lf 13288824902) (lf 14295801989) (lf 14295801989)) (node (lf 8929278100447367282850) (lf 114362497499206) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43433863536651) (lf 774708755769425936) (lf 43433863536651) (lf 43433863536651)) (node (lf 25841409253391) (lf 7896026202248525037592) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970471896088716) (lf 7305739390291907379208) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7449731119) (lf 1044936280431722552) (lf 7449731119) (lf 7449731119))) (node (node (lf 117108257235077) (lf 810742501865848876) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 783720897994670124) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 82472901722126) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693418338862825560) (lf 9076770962947600744504) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 119309428007063) (lf 963875879145463872) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548467) (lf 7822239241346715402292) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 1062946279149895702) (lf 778315) (lf 778315)) (node (lf 3375389) (lf 9076897081329353392216) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1288081174635470870) (lf 123151745400899) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4228243487) (lf 7822284278442500816950) (lf 4228243487) (lf 4228243487)) (node (lf 6376054863) (lf 127554355527716) (lf 6376054863) (lf 6376054863))) (node (node (lf 9740205143286557491204) (lf 3539291) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637881009) (lf 963849490866438160) (lf 15637881009) (lf 15637881009)) (node (lf 40136939708425) (lf 1098997066737025112) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 129757942218856) (lf 7449944167) (lf 7449944167))) (node (node (lf 9346855575561) (lf 774708756306296856) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781442908838841073806) (lf 774706002158518302) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412305) (lf 1153030365385375752) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 1107994371796418630) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447049751) (lf 95668451000366) (lf 47832447049751) (lf 47832447049751)) (node (lf 30239992635415) (lf 7822284272944942678060) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 1153022669206519822) (lf 135804250415255) (lf 135804250415255)) (node (lf 135255903944894) (lf 8560226106682844512324) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1089541) (lf 3424565) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 7895891089861657165840) (lf 1368227) (lf 1368227)) (node (lf 175926223028280) (lf 954868679756595264) (lf 175926223028280) (lf 175926223028280)) (node (lf 141302345490649) (lf 13288996934) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 9814001136676590682123) (lf 3408241) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 15772000427) (lf 8264852997332330070040) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 108860778528776) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 972874287541846052) (lf 16577781927) (lf 16577781927))) (node (node (lf 7674638247921714299016) (lf 954846689523949592) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3691421747) (lf 810734799580200990) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 9076842994153359736840) (lf 16309182611) (lf 16309182611)) (node (lf 134706416615636) (lf 1071984266475061352) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 100615985488007) (lf 954862087988478004) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 810743595673223214) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401685) (lf 108861583835156) (lf 5973401685) (lf 5973401685)) (node (lf 3482023) (lf 8707800060372300988486) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 774698305979777040) (lf 125906229436549) (lf 125906229436549)) (node (lf 614467) (lf 10402988040) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 134152767569976) (lf 1925349) (lf 1925349))) (node (node (lf 11610988683) (lf 3416479) (lf 11610988683) (lf 11610988683)) (node (lf 103915728511117) (lf 7895990173451506008088) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832771269) (lf 828759097586679816) (lf 14832771269) (lf 14832771269)) (node (lf 7315742765) (lf 7674728331454972461094) (lf 7315742765) (lf 7315742765))) (node (node (lf 1677893637) (lf 107212987498526) (lf 1677893637) (lf 1677893637)) (node (lf 64324987412517) (lf 954849988058873886) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007239381) (lf 129751768203276) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577650871) (lf 9076689898154307928120) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759285257) (lf 1008906378532118582) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719513) (lf 954858784151896110) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973286937) (lf 108861718052886) (lf 5973286937) (lf 5973286937)) (node (lf 3457297) (lf 1153040265822011472) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3408207) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 7822230214356251344912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834058006599) (lf 15838961772) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 134153707094086) (lf 7047258149) (lf 7047258149))) (node (node (lf 43433863667727) (lf 864780748316999696) (lf 43433863667727) (lf 43433863667727)) (node (lf 11142328850567594852390) (lf 7896071238244798824472) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 61028331806791) (lf 1153022668803866632) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449976937) (lf 140749837828152) (lf 7449976937) (lf 7449976937))) (node (node (lf 954846693886673028) (lf 94568939323436) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702859493557) (lf 8264925065921484406828) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106488855) (lf 11812323342) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693417238545760312) (lf 9003056044246666379320) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 828746454143238280) (lf 1008913531800387648) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564843) (lf 864790089736650804) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 7674674279463350894614) (lf 1810643) (lf 1810643)) (node (lf 3490077) (lf 9076897090125446414440) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 1335429) (lf 1335429)) (node (lf 122606218043535) (lf 1008922871206674499) (lf 122606218043535) (lf 122606218043535)) (node (lf 1581247) (lf 954863182198407222) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 11812519974) (lf 1843423) (lf 1843423))) (node (node (lf 9731907719) (lf 3440993) (lf 9731907719) (lf 9731907719)) (node (lf 1044936280432230564) (lf 1008885487811280912) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57730333745223) (lf 78074452492296) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927719) (lf 17181769832) (lf 7449927719) (lf 7449927719))) (node (node (lf 1224988445433233416) (lf 819738698689306648) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11879702701) (lf 8264916051025648255006) (lf 11879702701) (lf 11879702701)) (node (lf 5436416017) (lf 8781587002582412951560) (lf 5436416017) (lf 5436416017)) (node (lf 958579) (lf 1062963873080770640) (lf 958579) (lf 958579))) (node (node (lf 87421443301523) (lf 1008901984982138926) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855654) (lf 954857684640268332) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068487) (lf 8707800029585975410702) (lf 135804653068487) (lf 135804653068487)) (node (lf 3187075) (lf 9076734940747651481668) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338053) (lf 6641539514444890226704) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115557171377) (lf 8265096213702441074752) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345474257) (lf 15839133804) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 11476787339) (lf 3506547) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 7084324427007554584600) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 129751499767816) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 860261) (lf 8707836070477622345764) (lf 860261) (lf 860261))) (node (node (lf 1204243) (lf 1008913529116033048) (lf 1204243) (lf 1204243)) (node (lf 7717937171) (lf 7084369466302363254814) (lf 7717937171) (lf 7717937171)) (node (lf 48933972254741) (lf 1153052355618258952) (lf 48933972254741) (lf 48933972254741)) (node (lf 1103514964915290292) (lf 140753864360052) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7895918115861830975622) (lf 1008905279020367907) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655861) (lf 7084369475098456277038) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348761) (lf 129752305074196) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 1153035867104346182) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540203047) (lf 6641611572038928285712) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663171) (lf 10403020812) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 114362363281476) (lf 1925351) (lf 1925351))) (node (node (lf 11610988677) (lf 3539325) (lf 11610988677) (lf 11610988677)) (node (lf 130304812884109) (lf 810731500642664472) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906611397) (lf 972874285662797832) (lf 15906611397) (lf 15906611397)) (node (lf 15906726061) (lf 9002947947960004640806) (lf 15906726061) (lf 15906726061))) (node (node (lf 3556941829) (lf 954849988058832926) (lf 3556941829) (lf 3556941829)) (node (lf 64325255864341) (lf 963857187447881758) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771093) (lf 792723703766220812) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913337) (lf 8707800052675719594040) (lf 7986913337) (lf 7986913337))) (node (node (lf 10330573028832560988180) (lf 105557948653632) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416622745) (lf 963865983540903982) (lf 12416622745) (lf 12416622745)) (node (lf 123709622493337) (lf 130851950936086) (lf 123709622493337) (lf 123709622493337)) (node (lf 3227925) (lf 9003074071839315427408) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10134610055) (lf 3424597) (lf 10134610055) (lf 10134610055)) (node (lf 11879637129) (lf 819734301850910736) (lf 11879637129) (lf 11879637129)) (node (lf 98531217785703672605851654) (lf 2097307) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 127557308317776) (lf 7852564517) (lf 7852564517))) (node (node (lf 87420906365063) (lf 89619861979152) (lf 87420906365063) (lf 87420906365063)) (node (lf 91277957943849737030778894) (lf 963853888912949272) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 43435743043599) (lf 8560172030501967134728) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657385143260479568) (lf 1044942877501489220) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 954862087250813060) (lf 954857689941966892) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702322458773) (lf 810742496161595436) (lf 134702322458773) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 114358739402766) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3113068) (lf 1153051259327840312) (lf 3113068) (lf 3113068))) (node (node (lf 972878684850667656) (lf 13086867528) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1400987) (lf 98961281581108) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 7674728322658879438870) (lf 1827019) (lf 1827019)) (lf 3440927)))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 1335431) (lf 1335431)) (node (lf 999903581552459918) (lf 6346364587667236257808) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 963870381587415094) (lf 12819226783) (lf 12819226783)) (node (lf 1826975) (lf 114360350015526) (lf 1826975) (lf 1826975))) (node (node (lf 10268778629) (lf 3539297) (lf 10268778629) (lf 10268778629)) (node (lf 1044936280432214152) (lf 6346391613663047041048) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729796874309) (lf 1152999579059339272) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 134156391448686) (lf 16040927463) (lf 16040927463))) (node (node (lf 114908697059469) (lf 864774695835664408) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879702673) (lf 783713201413275678) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 8560262102494514708488) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 140751448440912) (lf 958549) (lf 958549))) (node (node (lf 100615985504407) (lf 864790095440904244) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669463) (lf 963864884029276204) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 8781623034677966864398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3252619) (lf 8781623064364780814404) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 7822131135164449013776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 869299194305118384) (lf 123151745400904) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214564942040) (lf 2097328) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1140957195) (lf 3424633) (lf 1140957195) (lf 1140957195)) (node (lf 1351139264859291684) (lf 7895981166252251250712) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1925323) (lf 17180983304) (lf 1925323) (lf 1925323)) (node (lf 13355938164705535279146) (lf 828759099599945766) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 12013707411) (lf 810737553727979550) (lf 12013707411) (lf 12013707411)) (node (lf 16308936883) (lf 7896026205547059920926) (lf 16308936883) (lf 16308936883)) (node (lf 12544182333624451366932) (lf 91268860657676) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986896951) (lf 8560172056890246201400) (lf 7986896951) (lf 7986896951))) (node (node (lf 7896026205551422750854) (lf 864791194952532022) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953542169) (lf 7896026214343152943150) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332425) (lf 792724803814735892) (lf 53332287332425) (lf 53332287332425)) (node (lf 3358987) (lf 9003056051943247773766) (lf 3358987) (lf 3358987)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 2617319431) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 783705505234534416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953940559313576148996) (lf 11141341222) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990891) (lf 130855037943876) (lf 1990891) (lf 1990891))) (node (node (lf 43432789811215) (lf 684626312694005776) (lf 43432789811215) (lf 43432789811215)) (node (lf 8707709976289488486540) (lf 7084369463003828371480) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472298791108) (lf 1098975075229401096) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7449960527) (lf 882806693846089784) (lf 7449960527) (lf 7449960527))) (node (node (lf 99516071190675) (lf 1008893184392585246) (lf 99516071190675) (lf 99516071190675)) (node (lf 11363716796102272647188) (lf 8265105202209998159902) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9003002018649834406084) (lf 972874285931233292) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852597337) (lf 1153035866164822072) (lf 7852597337) (lf 7852597337))) (node (node (lf 101715094462613) (lf 105558351306816) (lf 101715094462613) (lf 101715094462613)) (node (lf 516139) (lf 8265105211006091182126) (lf 516139) (lf 516139)) (node (lf 119311374647448) (lf 828759098526203926) (lf 119311374647448) (lf 119311374647448)) (node (lf 3277079) (lf 8707908156658962727000) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 13355901063) (lf 13355901063)) (node (lf 15637733513) (lf 8264961079325340647440) (lf 15637733513) (lf 15637733513)) (node (lf 126458200121538) (lf 1044936279022436408) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638241477) (lf 135253889826896) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911367) (lf 963849490866397200) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458762415) (lf 1008889885857792024) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364581849158054887438) (lf 9076680864566774104072) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 202317522337872) (lf 1107993272284790852) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 30238650343447) (lf 1008900885470511148) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002839869819446395028) (lf 7084369473998944649260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038389123694614) (lf 130851414065166) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249001663) (lf 7969885260326791331908) (lf 17249001663) (lf 17249001663))) (node (node (lf 1269899) (lf 123151745351715) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 954862082686828596) (lf 12685058221) (lf 12685058221)) (node (lf 999920077649821850) (lf 8707836062781040951318) (lf 999920077649821850) (lf 999920077649821850)) (lf 3178789))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 90119) (lf 90119)) (node (lf 1302559) (lf 117653516173347) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 8265105214304626065460) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 108862657576996) (lf 6510338135) (lf 6510338135))) (node (node (lf 9739988966106397196292) (lf 3440987) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637880997) (lf 8265006115321614434320) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453701) (lf 972891879123910736) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 134154915053656) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206245908614) (lf 711652306357305368) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131403384938639) (lf 6641602572536254922782) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465225) (lf 8781541966586139164680) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 1062958375522631750) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836371475) (lf 819750800632234030) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772698647) (lf 8264961094718503436332) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 972874286065451022) (lf 122610110881943) (lf 122610110881943)) (node (lf 140753999085758) (lf 9076689904751377694788) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 1335443) (lf 3277107) (lf 1335443) (lf 1335443)) (node (lf 352291) (lf 684626313029550096) (lf 352291) (lf 352291)) (node (lf 175926223028280) (lf 954868679756546112) (lf 175926223028280) (lf 175926223028280)) (node (lf 193520556818512) (lf 17181229094) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 2885787659) (lf 3359083) (lf 2885787659) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 711652308840333336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333810761) (lf 11812274184) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911047) (lf 17181884534) (lf 16040911047) (lf 16040911047))) (node (node (lf 114910844559497) (lf 83568118489112) (lf 114910844559497) (lf 114910844559497)) (node (lf 12953460881) (lf 6715425577628246376478) (lf 12953460881) (lf 12953460881)) (node (lf 14295916691) (lf 1153040260990173192) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 1108004267401068632) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615985488019) (lf 98966985883700) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 6715425586424339398702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 11812372500) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 1153055658179723332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3473729) (lf 11074084997) (lf 11074084997)) (node (lf 15369412773) (lf 6715389541134645952528) (lf 15369412773) (lf 15369412773)) (node (lf 1153027620096901296) (lf 1008922871206674510) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 843843) (lf 127555697705016) (lf 843843) (lf 843843))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130303739125925) (lf 783709902878392344) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906463941) (lf 7969741112153366380552) (lf 15906463941) (lf 15906463941)) (node (lf 1071986469458493610) (lf 1098975077242667046) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1220629) (lf 864780749256523806) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 7896071241543333707806) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530389) (lf 114358605185036) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880247) (lf 8560181064089500958776) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301641) (lf 963870386754863158) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639157) (lf 7896071250339426730030) (lf 12416639157) (lf 12416639157)) (node (lf 6510288969) (lf 91269531746326) (lf 6510288969) (lf 6510288969)) (node (lf 3244303) (lf 8560262142076933308496) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617434119) (lf 3539273) (lf 2617434119) (lf 2617434119)) (node (lf 15503581351) (lf 7084360451406527102992) (lf 15503581351) (lf 15503581351)) (node (lf 15369543813) (lf 13959913552) (lf 15369543813) (lf 15369543813)) (node (lf 1876069) (lf 118760544075846) (lf 1876069) (lf 1876069))) (node (node (lf 25840603750407) (lf 783715955024183312) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026049810471) (lf 8264961083723387158552) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472298741900) (lf 7674674271766769500168) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16040943791) (lf 1062950678941237304) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136316053) (lf 819749701120606252) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573477) (lf 783720898397323308) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834291348) (lf 792716007318929422) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1693418338862825528) (lf 1153040264211398712) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 119307280490633) (lf 1008911876090232867) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548459) (lf 7896026217641687826484) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 1071953478404653078) (lf 680011) (lf 680011)) (node (lf 3391773) (lf 1153055659521900632) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 1106053) (lf 1106053)) (node (lf 1288081174635470862) (lf 963886879429279828) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953575607) (lf 7896071254737473241142) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 130852890460196) (lf 6376054815) (lf 6376054815))) (node (node (lf 9740205143287027277830) (lf 3318163) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15637815433) (lf 1008885487811231760) (lf 15637815433) (lf 15637815433)) (node (lf 48933703852103) (lf 76974940848136) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274567) (lf 130857453863016) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361898509) (lf 783709901133471768) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959783715651726) (lf 774706002561171486) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436465169) (lf 7969930263337716285448) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 140750777352262) (lf 16577880243) (lf 16577880243))) (node (node (lf 84022336846697872777953286) (lf 954858789453594670) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424633258023) (lf 7896071249239915102252) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 7674728318260832927758) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248821441) (lf 8707800059272789360708) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 872488965) (lf 3522869) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 8264825971336519286800) (lf 1400995) (lf 1400995)) (node (lf 21475369016) (lf 963875879145553984) (lf 21475369016) (lf 21475369016)) (node (lf 141302345490641) (lf 13960085584) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9597722763) (lf 3457393) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 6420241640352802766872) (lf 11745452171) (lf 11745452171)) (node (lf 99135754527527676485877828) (lf 114358336749576) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 1098975077108449316) (lf 15503777959) (lf 15503777959))) (node (node (lf 936845489248256140) (lf 963853888912646168) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3557187603) (lf 7822230222052832739358) (lf 3557187603) (lf 3557187603)) (node (lf 8929188018558074372242) (lf 1153049057083326472) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134706416615604) (lf 1071986465498316908) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118208171532423) (lf 954862082686738484) (lf 118208171532423) (lf 118208171532423)) (node (lf 1515577) (lf 7822230230848925761582) (lf 1515577) (lf 1515577)) (node (lf 48934106603545) (lf 114359142055956) (lf 48934106603545) (lf 48934106603545)) (node (lf 3514795) (lf 8781587036667273412678) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 7822194185559232315408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 891797947497889800) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 135252279214136) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743109) (lf 3441021) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812916909) (lf 8264925054926368129048) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906513093) (lf 882802293115224072) (lf 15906513093) (lf 15906513093)) (node (lf 7315742765) (lf 7674737338654227218470) (lf 7315742765) (lf 7315742765))) (node (node (lf 3556974613) (lf 89620801503262) (lf 3556974613) (lf 3556974613)) (node (lf 64324987412501) (lf 963857187447832606) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510599237781) (lf 134149814779916) (lf 121510599237781) (lf 121510599237781)) (node (lf 1112522164304265398) (lf 1153030368606601272) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48929945329673) (lf 1008913531129298998) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639129) (lf 963865983540854830) (lf 12416639129) (lf 12416639129)) (node (lf 123709622509781) (lf 114359276273686) (lf 123709622509781) (lf 123709622509781)) (node (lf 3490065) (lf 8707908152260916215888) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3440975) (lf 10134560903) (lf 10134560903)) (node (lf 11879637157) (lf 7896017190651223769104) (lf 11879637157) (lf 11879637157)) (node (lf 43435608825863) (lf 15973179502) (lf 43435608825863) (lf 43435608825863)) (node (lf 7852630117) (lf 135253218738246) (lf 7852630117) (lf 7852630117))) (node (node (lf 81605370723237347941498886) (lf 864770297789153296) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11142328842320922066958) (lf 8265006119719660945432) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535523106831) (lf 7305793433487435923464) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449976913) (lf 891820490170613828) (lf 7449976913) (lf 7449976913))) (node (node (lf 954862087250813074) (lf 107213927022636) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702591025317) (lf 6715425585324827770924) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 101164599672846) (lf 65426915254295) (lf 65426915254295)) (node (lf 25502318700) (lf 9076843020541638803512) (lf 25502318700) (lf 25502318700))) (node (node (lf 972861642219094152) (lf 5235081251) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564827) (lf 7822284277342989189172) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 7969822184643240591382) (lf 1810635) (lf 1810635)) (node (lf 3522845) (lf 1153055660595642472) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 1597573) (lf 1597573)) (node (lf 855771350710796430) (lf 1008922877850550356) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292335) (lf 963870381587365942) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 101166210285606) (lf 15101321375) (lf 15101321375))) (node (node (lf 10268778631) (lf 3473761) (lf 10268778631) (lf 10268778631)) (node (lf 1044931881714614408) (lf 7896161305839299887120) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 48933166964745) (lf 792711608869699592) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798663) (lf 130857722298476) (lf 7986798663) (lf 7986798663))) (node (node (lf 1225023080250851340) (lf 819744752580083736) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 106114751783085) (lf 6641611579735509680158) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223377) (lf 9002947931467330224136) (lf 6510223377) (lf 6510223377)) (node (lf 7852679221) (lf 1071971072335528016) (lf 7852679221) (lf 7852679221))) (node (node (lf 100615582834835) (lf 1008901980485607470) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855638) (lf 963864884029227052) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 8781587005880947834894) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195139) (lf 1153035866970128452) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927599370608674) (lf 7084261372214724771856) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 141300197728441) (lf 8265105220901695832128) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345441489) (lf 15973351534) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 24741897609229) (lf 774702703623634968) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 130851011411976) (lf 1663051) (lf 1663051)) (node (lf 860233) (lf 1153040262869221412) (lf 860233) (lf 860233))) (node (node (lf 1543675923) (lf 774708756708950046) (lf 1543675923) (lf 1543675923)) (node (lf 92487031301390908245950482) (lf 819741998432305182) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610133) (lf 1153055654153191432) (lf 64327403610133) (lf 64327403610133)) (node (lf 134705476960436) (lf 7305793459875714990136) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 7896026205551489900690) (lf 1008905283517022260) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558553) (lf 819750794525327406) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973401673) (lf 134150351650836) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 8560262136579375169606) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 56628003266567) (lf 6715398548333900709904) (lf 56628003266567) (lf 56628003266567)) (node (lf 1728707) (lf 10403037198) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 118760409858116) (lf 1990887) (lf 1990887))) (node (node (lf 774698310208405636) (lf 3383707) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 810731501045317656) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832672909) (lf 1044931879700856840) (lf 14832672909) (lf 14832672909)) (node (lf 15906676909) (lf 9076734924254977064998) (lf 15906676909) (lf 15906676909))) (node (node (lf 5704425477) (lf 963857187447791646) (lf 5704425477) (lf 5704425477)) (node (lf 64324987297813) (lf 1008893184392675358) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 828759097855115276) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986815065) (lf 8781587028970692018232) (lf 7986815065) (lf 7986815065))) (node (node (lf 84628054252196339615170568) (lf 107215269199936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953526425) (lf 1008901980485697582) (lf 12953526425) (lf 12953526425)) (node (lf 123159866687700) (lf 135249997512726) (lf 123159866687700) (lf 123159866687700)) (node (lf 3277077) (lf 9076870055333542608976) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3539285) (lf 11208351879) (lf 11208351879)) (node (lf 15637815463) (lf 819734302253563920) (lf 15637815463) (lf 15637815463)) (node (lf 98531217821732469624815622) (lf 101166882185272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 129756331606096) (lf 6778560549) (lf 6778560549))) (node (node (lf 96216999387271) (lf 79170072240144) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524510351) (lf 1008889885857742872) (lf 97318524510351) (lf 97318524510351)) (node (lf 61028197523471) (lf 8707745983091911983112) (lf 61028197523471) (lf 61028197523471)) (node (lf 202317522370664) (lf 1062957276011003972) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1237015) (lf 963864884028997667) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 7822230229749414133804) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 118756785979406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 25502318700) (lf 9076897063737167347768) (lf 25502318700) (lf 25502318700))) (node (node (lf 972878684850651272) (lf 116553870278723) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 855787295240175770) (lf 954862082686779444) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1728715) (lf 7674737329858134196246) (lf 1728715) (lf 1728715)) (lf 3473695)))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 1597575) (lf 1597575)) (node (lf 8191210140077751713934) (lf 6420151563962208682000) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564847) (lf 1008906378532208694) (lf 1564847) (lf 1564847)) (node (lf 1843297) (lf 118758396592166) (lf 1843297) (lf 1843297))) (node (node (lf 10268844169) (lf 3162467) (lf 10268844169) (lf 10268844169)) (node (lf 1400875) (lf 6420178589958019465240) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 81372987424776) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 135255903092846) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316511015049) (lf 83567715835928) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751783057) (lf 783713201815928862) (lf 106114751783057) (lf 106114751783057)) (node (lf 5839167571) (lf 8707836055084459556872) (lf 5839167571) (lf 5839167571)) (node (lf 958517) (lf 1044953872617767000) (lf 958517) (lf 958517))) (node (node (lf 118208171548823) (lf 98960878764067) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968418967) (lf 1008900880974069804) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571222) (lf 1153040261392826382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 9002983993249698086980) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 12148121765) (lf 7895918111459421437968) (lf 12148121765) (lf 12148121765)) (node (lf 9445602264933595545776) (lf 963886874261880904) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564942032) (lf 107764488110136) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 3020005387) (lf 3449251) (lf 3020005387) (lf 3020005387)) (node (lf 1351139264859291660) (lf 8264916047727113371672) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1663115) (lf 7969732104954111623176) (lf 1663115) (lf 1663115)) (node (lf 16040960235) (lf 882802295128490022) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161191059) (lf 810734798842003486) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 8264961087021922041886) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486623764) (lf 11812306956) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986798679) (lf 8707746009480191049784) (lf 7986798679) (lf 7986798679))) (node (node (lf 1253401) (lf 864791188510081078) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 8264961095818015064110) (lf 4362543157) (lf 4362543157)) (node (lf 6510288981) (lf 972874286468104212) (lf 6510288981) (lf 6510288981)) (node (lf 3178765) (lf 9076843028238220197958) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 4764803079) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 7822203192758487072784) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 1441947) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 134153572876356) (lf 1925283) (lf 1925283))) (node (node (lf 43433863553039) (lf 734173610343907344) (lf 43433863553039) (lf 43433863553039)) (node (lf 8707709974640019669132) (lf 819738699897421848) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990906280788394124) (lf 1107982274484158472) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7449960495) (lf 891813893100847160) (lf 7449960495) (lf 7449960495))) (node (node (lf 117108257235091) (lf 783720896249823267) (lf 117108257235091) (lf 117108257235091)) (node (lf 11363716797751741415444) (lf 6641611587432091074604) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 8117540287063797563540) (lf 1098975075497836556) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852597305) (lf 8560262128882793775160) (lf 7852597305) (lf 7852597305))) (node (node (lf 119307280507029) (lf 954868685058244672) (lf 119307280507029) (lf 119307280507029)) (node (lf 417835) (lf 7084369478396991160372) (lf 417835) (lf 417835)) (node (lf 123159866687640) (lf 891809493309505558) (lf 123159866687640) (lf 123159866687640)) (node (lf 3408153) (lf 9003056061838852423768) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3473751) (lf 13356032135) (lf 13356032135)) (node (lf 12416589989) (lf 864770298124697616) (lf 12416589989) (lf 12416589989)) (node (lf 117661100425350) (lf 1098986071620747332) (lf 117661100425350) (lf 117661100425350)) (node (lf 15638241445) (lf 17181573200) (lf 15638241445) (lf 15638241445))) (node (node (lf 6420178585566483398790) (lf 1008885487810928656) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221903) (lf 7896161310237346398232) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465358) (lf 1153029265873731592) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 202317388120144) (lf 140750643134532) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 47830836387863) (lf 1008900880973979692) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 819749695013699628) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748167) (lf 135249460641806) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248936159) (lf 8560181070686570725444) (lf 17248936159) (lf 17248936159))) (node (node (lf 19059081228) (lf 123151745351747) (lf 19059081228) (lf 19059081228)) (node (lf 105565801316524) (lf 963869282075787316) (lf 105565801316524) (lf 105565801316524)) (node (lf 15101305045) (lf 1153040261929697302) (lf 15101305045) (lf 15101305045)) (lf 3195173))))) (node (node (node (node (node (lf 286727) (lf 3162407) (lf 286727) (lf 286727)) (node (lf 1288063580368977934) (lf 117653516173379) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4228309039) (lf 864791188845625398) (lf 4228309039) (lf 4228309039)) (node (lf 6510338127) (lf 114360215797796) (lf 6510338127) (lf 6510338127))) (node (node (lf 79791760533807327459983364) (lf 3473755) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637717129) (lf 79170072281104) (lf 15637717129) (lf 15637717129)) (node (lf 48933166964805) (lf 1044949473161969744) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 135254426697816) (lf 16443547813) (lf 16443547813))) (node (node (lf 783713206178758790) (lf 734173610880778264) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7010555477762724118670) (lf 6715389548831227346974) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523123217) (lf 9002902895471056437256) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662547) (lf 1071965574777389126) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650327047) (lf 864786796906020910) (lf 30238650327047) (lf 30238650327047)) (node (lf 65424767508519) (lf 864785691287486508) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415303) (lf 140749300678670) (lf 135804250415303) (lf 135804250415303)) (node (lf 140753998954686) (lf 1153030369411907652) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 1597587) (lf 3309875) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 684626313432203280) (lf 417827) (lf 417827)) (node (lf 175926223028280) (lf 963875879145504832) (lf 175926223028280) (lf 175926223028280)) (node (lf 193520556769360) (lf 12349472824) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 5033271307) (lf 3285391) (lf 5033271307) (lf 5033271307)) (node (lf 11745468587) (lf 711652309242986520) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 101164197019656) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 828759099465728036) (lf 16040911015) (lf 16040911015))) (node (node (lf 792713258540826760) (lf 83568118751256) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 864788446912544912) (lf 7084360459103108497438) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16309215443) (lf 8707908112678497615880) (lf 16309215443) (lf 16309215443)) (node (lf 134706483601589) (lf 140751985311832) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118208171532435) (lf 98961281540148) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 7084360467899201519662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 101165002326036) (lf 53332287348821) (lf 53332287348821)) (node (lf 3416479) (lf 7969930297422576746566) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 7084324422609508073488) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 1008923970718318670) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 129754720993336) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95117487743115) (lf 3375485) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125901) (lf 783709903281045528) (lf 130303739125901) (lf 130303739125901)) (node (lf 13624713357) (lf 8707610875103090622472) (lf 13624713357) (lf 13624713357)) (node (lf 1941613) (lf 1107982276497424422) (lf 1941613) (lf 1941613))) (node (node (lf 1677893651) (lf 864777994370547742) (lf 1677893651) (lf 1677893651)) (node (lf 64325255864371) (lf 8265006123018195828766) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470319301) (lf 118756651761676) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781975) (lf 8707755016679445807160) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945346057) (lf 1008906378532012067) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107974297) (lf 8265006131814288850990) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287234073) (lf 11812388886) (lf 53332287234073) (lf 53332287234073)) (node (lf 3375377) (lf 8781623070961850581072) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764917767) (lf 3244363) (lf 4764917767) (lf 4764917767)) (node (lf 12282290311) (lf 810727102596153360) (lf 12282290311) (lf 12282290311)) (node (lf 1026937276495052932) (lf 14496784472) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315726437) (lf 127556637229126) (lf 7315726437) (lf 7315726437))) (node (node (lf 43432789794823) (lf 810737552788455440) (lf 43432789794823) (lf 43432789794823)) (node (lf 61026049777679) (lf 864774696171208728) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523139599) (lf 7969822176946659196936) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040911023) (lf 1098979475960266808) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136283269) (lf 864785697394393132) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322573461) (lf 7822203208151649861676) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 7674521152677973508110) (lf 1761367) (lf 1761367)) (node (lf 1693418338862694456) (lf 8707908139066776682552) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 119309428007061) (lf 1008911880586788928) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548443) (lf 8264961099116549947444) (lf 1548443) (lf 1548443)) (node (lf 190221820510282) (lf 1107982275423682582) (lf 190221820510282) (lf 190221820510282)) (node (lf 3440925) (lf 9003074085033454960744) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777367054) (lf 963886874261880899) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575599) (lf 8265006136212335362102) (lf 12953575599) (lf 12953575599)) (node (lf 6375989279) (lf 135250937036836) (lf 6375989279) (lf 6375989279))) (node (node (lf 9740205143287027277828) (lf 3375457) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15637880969) (lf 954842291477528592) (lf 15637880969) (lf 15637880969)) (node (lf 57729796874311) (lf 792710509358055432) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 134155988795496) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898505) (lf 783715955561054232) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781505959783715618958) (lf 7822194193255813709854) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223433) (lf 8560226073697495678984) (lf 6510223433) (lf 6510223433)) (node (lf 1108019665060905138) (lf 972891880533196880) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 84023517438318590189256710) (lf 963865983540641827) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65424633159703) (lf 8265006130714777223212) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 7674737325460087685134) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248813248) (lf 8781587035567761784900) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 6346391609265000529936) (lf 1466531) (lf 1466531)) (node (lf 141300197744825) (lf 1008911876090347584) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709890961617) (lf 14496956504) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 15772016811) (lf 6641602569237720039448) (lf 15772016811) (lf 15772016811)) (node (lf 99135164195684672269221896) (lf 118756383326216) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 8707745998485074772004) (lf 1908841) (lf 1908841))) (node (node (lf 936845489248256136) (lf 963853888912908312) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3691405331) (lf 7896017198347805163550) (lf 3691405331) (lf 3691405331)) (node (lf 1744981) (lf 8781713103371979554824) (lf 1744981) (lf 1744981)) (node (lf 134706416484532) (lf 1099008063262589036) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 118209782210711) (lf 963869287243235380) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558581) (lf 7896017207143898185774) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 118757188632596) (lf 53332287348809) (lf 53332287348809)) (node (lf 3547567) (lf 9002947965552190685254) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 7895981161854204739600) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 972862740790706184) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 17181376568) (lf 1876163) (lf 1876163))) (node (node (lf 9731940485) (lf 3473789) (lf 9731940485) (lf 9731940485)) (node (lf 130304007577741) (lf 6715425574329711493144) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027366541) (lf 891809492369981448) (lf 14027366541) (lf 14027366541)) (node (lf 893029) (lf 7969930279830390702118) (lf 893029) (lf 893029))) (node (node (lf 5704458261) (lf 86866653634590) (lf 5704458261) (lf 5704458261)) (node (lf 31339638464533) (lf 1008893184392626206) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771141) (lf 135249326424076) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913385) (lf 7969930289725995352120) (lf 7986913385) (lf 7986913385))) (node (node (lf 48932092846101) (lf 105557948629027) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953526453) (lf 1008901980485648430) (lf 12953526453) (lf 12953526453)) (node (lf 119311441764505) (lf 118757322850326) (lf 119311441764505) (lf 119311441764505)) (node (lf 3522833) (lf 9003056057440805912656) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 11208302727) (lf 11208302727)) (node (lf 15637733541) (lf 8264952072126085890064) (lf 15637733541) (lf 15637733541)) (node (lf 56630687948871) (lf 16375832692) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693605) (lf 17181491270) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365067) (lf 79169669324816) (lf 87420906365067) (lf 87420906365067)) (node (lf 11142328850567594852366) (lf 83568118792216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 61028331806735) (lf 7674728314962298044424) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449944145) (lf 936856486444400708) (lf 7449944145) (lf 7449944145))) (node (node (lf 7822230218758660702340) (lf 94568939372588) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025301) (lf 7084360466799689891884) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 107761669537806) (lf 65426780905495) (lf 65426780905495)) (node (lf 25502318700) (lf 8781713129760258621496) (lf 25502318700) (lf 25502318700))) (node (node (lf 972878684850667668) (lf 10939383880) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1466539) (lf 7896071253637961613364) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 8560117995003019984918) (lf 1810587) (lf 1810587)) (node (lf 3359007) (lf 1153055660864077932) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 1138823) (lf 1138823)) (node (lf 999886538786652302) (lf 1008923970718318659) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292319) (lf 1008906378532159542) (lf 12819292319) (lf 12819292319)) (node (lf 1827031) (lf 107763280150566) (lf 1827031) (lf 1827031))) (node (node (lf 84122371432581) (lf 3490145) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044936279761125512) (lf 8265096187314162008080) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729259986953) (lf 7969633025762309292040) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 135255768875116) (lf 7986798631) (lf 7986798631))) (node (node (lf 1225023080250851336) (lf 819738699561877528) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 97318524526737) (lf 6715398556030482104350) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101206673) (lf 9076734907762302648328) (lf 15101206673) (lf 15101206673)) (node (lf 7852679221) (lf 1098992670099800144) (lf 7852679221) (lf 7852679221))) (node (node (lf 118207768879251) (lf 819754099167117364) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730988573316399126) (lf 1008900880974020652) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116066455) (lf 1153035863346249742) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 8560262135479863541828) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 711647910793822224) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197728433) (lf 116553870327880) (lf 141300197728433) (lf 141300197728433)) (node (lf 9445746397716005191888) (lf 16376004724) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7453250302387237781643) (lf 3277175) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 774702704026288152) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181295691) (lf 134149546344456) (lf 7181295691) (lf 7181295691)) (node (lf 15638249700) (lf 8707908128071660404772) (lf 15638249700) (lf 15638249700))) (node (node (lf 3422724115) (lf 774706001822973982) (lf 3422724115) (lf 3422724115)) (node (lf 12282405043) (lf 819741998834958366) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 81373255860236) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 7674728341350577111096) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 1008905279020490804) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543159) (lf 819750794927980590) (lf 4362543159) (lf 4362543159)) (node (lf 48934106505241) (lf 135249863294996) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293449) (lf 9002983994349209714758) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 1006706695) (lf 1006706695)) (node (lf 10846928735012479320070) (lf 7084333429808762830864) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1613893) (lf 140747891392526) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 127556503011396) (lf 1892547) (lf 1892547))) (node (node (lf 1171471) (lf 98966985793588) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486564) (lf 7896017195049270280216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906414733) (lf 1062946278210371592) (lf 15906414733) (lf 15906414733)) (node (lf 130307833233580) (lf 1153035864956862502) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 5704687637) (lf 1008893184392323102) (lf 5704687637) (lf 5704687637)) (node (lf 11363716797751741530148) (lf 7896161313535881281566) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 121510330671253) (lf 882802293383659532) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986815033) (lf 9002947957855609290808) (lf 7986815033) (lf 7986815033))) (node (node (lf 10330573028832560988168) (lf 105558351282211) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 864792845495992472) (lf 7896161322331974303790) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1008925627905638552) (lf 17181098006) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293461) (lf 1153052360450097232) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 13355835527) (lf 13355835527)) (node (lf 12416508041) (lf 7822239221555506102288) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821735768159698950) (lf 107763951951940) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906709733) (lf 130855843250256) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938927759) (lf 954842291477176336) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524477583) (lf 954846689524039704) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465414) (lf 8781532959386884407304) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657385143260479568) (lf 1071964475265761348) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 30238247673875) (lf 963864889196724268) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002857885867424759972) (lf 7896017206044386557996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511405016791359471638) (lf 127552879132686) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17249001711) (lf 1153055657374416952) (lf 17249001711) (lf 17249001711))) (node (node (lf 1302683) (lf 116561319460936) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 963869282075738164) (lf 12953559221) (lf 12953559221)) (node (lf 1728667) (lf 7969930271034297679894) (lf 1728667) (lf 1728667)) (lf 3490079)))) (node (node (node (node (lf 1204363) (lf 3408175) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 6641512492847125954576) (lf 1335331) (lf 1335331)) (node (lf 1564831) (lf 8265096208204882935862) (lf 1564831) (lf 1564831)) (node (lf 1585320401457315920) (lf 127554489745446) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 684626317392527492) (lf 3195235) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3154485291) (lf 6641539518842936737816) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 7674521149379438624776) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 17181818990) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697059465) (lf 89620398800920) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953460909) (lf 7822203200455068467230) (lf 12953460909) (lf 12953460909)) (node (lf 7718232147) (lf 8781623031379431981064) (lf 7718232147) (lf 7718232147)) (node (lf 7852564533) (lf 1062968271127281752) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615582834823) (lf 98966985834548) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968320663) (lf 7896161321232462676012) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 8707908115977032499214) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293443) (lf 1153040265016705092) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 8264852992934283558928) (lf 11611185285) (lf 11611185285)) (node (lf 1153027620231151800) (lf 1008922871206674504) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564909264) (lf 108863999754296) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1140957189) (lf 3506553) (lf 1140957189) (lf 1140957189)) (node (lf 97318390292621) (lf 6641611576436974796824) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027415749) (lf 1153011673687425032) (lf 14027415749) (lf 14027415749)) (node (lf 15906726059) (lf 891809494383247398) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 819744752982736926) (lf 12013723795) (lf 12013723795)) (node (lf 16308953267) (lf 864777994706092062) (lf 16308953267) (lf 16308953267)) (node (lf 12544308436063486509076) (lf 101164465455116) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986667575) (lf 1153029269094957112) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 100060793167926) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639449) (lf 864786790799114286) (lf 3825639449) (lf 3825639449)) (node (lf 53332287332377) (lf 9002839851673342902292) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 1153049061244076102) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543626759) (lf 3375433) (lf 1543626759) (lf 1543626759)) (node (lf 88859811120685952352403462) (lf 7895990169053459496976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940565910645915652) (lf 12349300792) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990851) (lf 135253084520516) (lf 1990851) (lf 1990851))) (node (node (lf 25840603750411) (lf 711647910458277904) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709976289488437388) (lf 819738700300075032) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963874826322060) (lf 140749300629512) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7449927759) (lf 936849889374634040) (lf 7449927759) (lf 7449927759))) (node (node (lf 117110136283283) (lf 783720904101576748) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740197) (lf 6715398563727063498796) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 8707908114877520871436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852466233) (lf 8707836081472738623544) (lf 7852466233) (lf 7852466233))) (node (node (lf 101715094462601) (lf 954868679756505152) (lf 101715094462601) (lf 101715094462601)) (node (lf 172627486720042) (lf 819754093060210740) (lf 172627486720042) (lf 172627486720042)) (node (lf 123159866671256) (lf 936845489583292438) (lf 123159866671256) (lf 123159866671256)) (node (lf 3424537) (lf 9076843038133824847960) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3490135) (lf 1122313) (lf 1122313)) (node (lf 11879620745) (lf 864770298527350800) (lf 11879620745) (lf 11879620745)) (node (lf 126457193447558) (lf 972886381565771846) (lf 126457193447558) (lf 126457193447558)) (node (lf 16443613413) (lf 127557845188696) (lf 16443613413) (lf 16443613413))) (node (node (lf 711647915559436422) (lf 1008895936393117712) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 96218744414351) (lf 8265096191712208519192) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929432590) (lf 7674737322161552801800) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986913395) (lf 936857585956028486) (lf 7986913395) (lf 7986913395))) (node (node (lf 30238247673863) (lf 1008913530458210348) (lf 30238247673863) (lf 30238247673863)) (node (lf 9002857885867424645268) (lf 819749695416352812) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415315) (lf 17181032462) (lf 135804250415315) (lf 135804250415315)) (node (lf 17248936127) (lf 8707755023276515573828) (lf 17248936127) (lf 17248936127))) (node (node (lf 2326548) (lf 123158389325896) (lf 2326548) (lf 2326548)) (node (lf 1564735) (lf 1008905279020580916) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 8707908120375079010326) (lf 1843421) (lf 1843421)) (lf 3227941))))) (node (node (node (node (node (lf 548871) (lf 3211559) (lf 548871) (lf 548871)) (node (lf 1288081172555022350) (lf 123156241842254) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4228309023) (lf 864791189248278582) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 118758262374436) (lf 6510338079) (lf 6510338079))) (node (node (lf 9740205138888510980100) (lf 3490139) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589961) (lf 954842291477479440) (lf 12416589961) (lf 12416589961)) (node (lf 57729259987013) (lf 1044953871208480856) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 17181638744) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 711652308504789016) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 7084324430306089467934) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223439) (lf 9076689871766028861448) (lf 6510223439) (lf 6510223439)) (node (lf 16443662515) (lf 1098987172541661254) (lf 16443662515) (lf 16443662515))) (node (node (lf 47830836371463) (lf 95662343831587) (lf 47830836371463) (lf 47830836371463)) (node (lf 65424767508503) (lf 864785691690139692) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 7674674275065304383502) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753462083774) (lf 7969930296323065118788) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 7822104113566684741648) (lf 1351843) (lf 1351843)) (node (lf 21475369022) (lf 1008911876090298432) (lf 21475369022) (lf 21475369022)) (node (lf 123710025179345) (lf 13154779204) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 5033287691) (lf 3375473) (lf 5033287691) (lf 5033287691)) (node (lf 11611234443) (lf 7895918115857467949080) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 107761266884616) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 891809494249029668) (lf 16577781959) (lf 16577781959))) (node (node (lf 936828446616682632) (lf 954852741401444376) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1466419) (lf 810734799177547806) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 9003056017858387312648) (lf 14430134419) (lf 14430134419)) (node (lf 134705544077493) (lf 1062977067220303976) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118209782145171) (lf 954862082686615587) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 810743595270570030) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 107762072190996) (lf 48934106603593) (lf 48934106603593)) (node (lf 3449251) (lf 8560226107782356140102) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 774698305577123856) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 8265105231896812109908) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 130854232637496) (lf 1892581) (lf 1892581))) (node (node (lf 9731940491) (lf 3391869) (lf 9731940491) (lf 9731940491)) (node (lf 130304007577765) (lf 7822203197156533583896) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906463885) (lf 1153012773199069192) (lf 15906463885) (lf 15906463885)) (node (lf 893035) (lf 7674674288259443916838) (lf 893035) (lf 893035))) (node (node (lf 3556941843) (lf 86866250981406) (lf 3556941843) (lf 3556941843)) (node (lf 29140480991253) (lf 86866653675550) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 127552744914956) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 9002902921859335503928) (lf 16577781943) (lf 16577781943))) (node (node (lf 48932092846103) (lf 1008906383028650038) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953526455) (lf 95662746697774) (lf 12953526455) (lf 12953526455)) (node (lf 6510288921) (lf 101165136543766) (lf 6510288921) (lf 6510288921)) (node (lf 3408145) (lf 9002983999846767853648) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 4765048839) (lf 4765048839)) (node (lf 100617059360903) (lf 810727102998806544) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 15570526312) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 129755660517446) (lf 7047258181) (lf 7047258181))) (node (node (lf 43433863536647) (lf 819744752043212816) (lf 43433863536647) (lf 43433863536647)) (node (lf 11142112669538808283150) (lf 864774696573861912) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 52232238784583) (lf 8560117987306438590472) (lf 52232238784583) (lf 52232238784583)) (node (lf 131407344877742) (lf 1107986675215024184) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 810731505810817156) (lf 94562832187427) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 7895990184446622285868) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254343) (lf 90169483231246) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338057388088) (lf 8781695115361749106744) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 119309428007049) (lf 1008911876090257472) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564851) (lf 864790089333997620) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 7305739397988488773654) (lf 1827037) (lf 1827037)) (node (lf 3473693) (lf 1153051262549065832) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 1204357) (lf 1204357)) (node (lf 105014031999119) (lf 1008922875703066708) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575583) (lf 100060793208886) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 17181212708) (lf 15101321431) (lf 15101321431))) (node (node (lf 84122371432583) (lf 3408225) (lf 84122371432583) (lf 84122371432583)) (node (lf 828759099600830600) (lf 963849490866487312) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453641) (lf 8707493781512778776584) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 135255500439656) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361882121) (lf 810737553325326360) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 7895981169550786134046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750363153) (lf 8707800026287440527368) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 1044949474571255888) (lf 2007157) (lf 2007157))) (node (node (lf 84023517546404981246148614) (lf 963865988708352046) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93694038668630720082395158) (lf 94563235069996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164759) (lf 7969885230639977381902) (lf 135804116164759) (lf 135804116164759)) (node (lf 3162371) (lf 9002947964452679057476) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 6420178585559972954128) (lf 1351717) (lf 1351717)) (node (lf 141300197744817) (lf 7896161332227578953792) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345474265) (lf 15570698344) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 13624254603) (lf 3539313) (lf 13624254603) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 6715389545532692463640) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485877768) (lf 127552476479496) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 860263) (lf 8707755005684329529380) (lf 860263) (lf 860263))) (node (node (lf 936845489248239752) (lf 1008889885857701912) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7717969971) (lf 8264952079822667284510) (lf 7717969971) (lf 7717969971)) (node (lf 64327403610181) (lf 1153051256106614792) (lf 64327403610181) (lf 64327403610181)) (node (lf 1103514964915290292) (lf 140753327489132) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6715326495144419672198) (lf 963869282075697204) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772813337) (lf 8264952088618760306734) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288983) (lf 127553281785876) (lf 6510288983) (lf 6510288983)) (node (lf 3383707) (lf 9076734941847163109446) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 13221798021) (lf 13221798021)) (node (lf 30239724199943) (lf 8264916043329066860560) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630403) (lf 1044920334828765192) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 108864805060676) (lf 1876131) (lf 1876131))) (node (node (lf 11611021453) (lf 3506557) (lf 11611021453) (lf 11611021453)) (node (lf 130304812884133) (lf 7084360455804573614104) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906513037) (lf 936845488643768328) (lf 15906513037) (lf 15906513037)) (node (lf 892973) (lf 8707800042780114944038) (lf 892973) (lf 892973))) (node (node (lf 46732801155093) (lf 954852741804097566) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864357) (lf 954849988058923038) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307415701) (lf 17181016076) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913369) (lf 8560226100085774745656) (lf 7986913369) (lf 7986913369))) (node (node (lf 48932092846089) (lf 105564055601216) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288703129) (lf 954858784151945262) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622509721) (lf 127553416003606) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178773) (lf 9076843033735778336848) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 13355786375) (lf 13355786375)) (node (lf 12416589991) (lf 7084369458605781860368) (lf 12416589991) (lf 12416589991)) (node (lf 47834057990151) (lf 16510050422) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564549) (lf 118761215164496) (lf 7852564549) (lf 7852564549))) (node (node (lf 96216999387275) (lf 107212047974416) (lf 96216999387275) (lf 96216999387275)) (node (lf 11142328850567594819598) (lf 954846689523990552) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 61028197556295) (lf 7969876220142187741192) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315726417) (lf 972885283463430212) (lf 7315726417) (lf 7315726417))) (node (node (lf 954862087049461892) (lf 954857684640038947) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702859460757) (lf 810742495758942252) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215151174) (lf 108861181181966) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3113076) (lf 9003074058645175894072) (lf 3113076) (lf 3113076))) (node (node (lf 7969822186296669536392) (lf 5235081283) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466523) (lf 8265006135112823734324) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 9076626829067826954262) (lf 1827027) (lf 1827027)) (lf 3408159)))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 1204359) (lf 1204359)) (node (lf 999903581552459926) (lf 5829855753602429288464) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564855) (lf 954863182198456374) (lf 1564855) (lf 1564855)) (node (lf 14967038111) (lf 108862791794726) (lf 14967038111) (lf 14967038111))) (node (node (lf 9731907717) (lf 3514795) (lf 9731907717) (lf 9731907717)) (node (lf 1044936280432230536) (lf 8265105194513416765456) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 48933703852101) (lf 8707502788712033533960) (lf 48933703852101) (lf 48933703852101)) (node (lf 6912794663) (lf 17181802604) (lf 6912794663) (lf 6912794663))) (node (node (lf 97316511015053) (lf 864780748853870616) (lf 97316511015053) (lf 97316511015053)) (node (lf 12953460911) (lf 7084333437505344225310) (lf 12953460911) (lf 12953460911)) (node (lf 15034097808) (lf 1153035862943596552) (lf 15034097808) (lf 15034097808)) (node (lf 958565) (lf 1107999869354557520) (lf 958565) (lf 958565))) (node (node (lf 87421443301511) (lf 864790088797028387) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107957911) (lf 954857684640317484) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 8560262105793049591822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 8707836088069808390212) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3473723) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 711647911196475408) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197695665) (lf 117653516173384) (lf 141300197695665) (lf 141300197695665)) (node (lf 1013431976714764496) (lf 16510222454) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 1351104630041640972) (lf 7822194189957278826520) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12175328513094792527882) (lf 135249057988616) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449976939) (lf 1153055656032239652) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 783715955963707422) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 7822239229252087496734) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623812) (lf 90169349013516) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986896983) (lf 7969876246530466807864) (lf 7986896983) (lf 7986896983))) (node (node (lf 7896026205551489900678) (lf 1008913530995081268) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655833) (lf 7822239238048180518958) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 17181081620) (lf 5973401625) (lf 5973401625)) (node (lf 3326217) (lf 8707908146763358076998) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 1543577607) (lf 1543577607)) (node (lf 10847144912193109418018) (lf 783705504831881232) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 11953940565910847266882) (lf 10403102742) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1892515) (lf 129755526299716) (lf 1892515) (lf 1892515))) (node (node (lf 25840603766799) (lf 734170311808974864) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707655931444491223180) (lf 8264952076524132401176) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906611341) (lf 1071953477465128968) (lf 15906611341) (lf 15906611341)) (node (lf 1957999) (lf 8707908129171172032550) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 1008895937332641822) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11363716797751741530132) (lf 8265096195010743402526) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 134704470204565) (lf 891809492638416908) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986683961) (lf 9076734934150581715000) (lf 7986683961) (lf 7986683961))) (node (node (lf 84122774184073) (lf 105564055650368) (lf 84122774184073) (lf 84122774184073)) (node (lf 516147) (lf 8265096203806836424750) (lf 516147) (lf 516147)) (node (lf 1008925627905638552) (lf 792724803948953622) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3162391) (lf 1153055658985029712) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 11208417415) (lf 11208417415)) (node (lf 15637880999) (lf 7896026197850478526480) (lf 15637880999) (lf 15637880999)) (node (lf 127008023044231) (lf 936849887965347896) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443580645) (lf 134154378182736) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911371) (lf 963849490866135056) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221927) (lf 963853888912998424) (lf 131403519221927) (lf 131403519221927)) (node (lf 100948774286038799349235726) (lf 9002893888271801679880) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 202317522370640) (lf 1098986073030033476) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 17044108140551) (lf 1008900880973791267) (lf 17044108140551) (lf 17044108140551)) (node (lf 9002857885867424759956) (lf 8264952087519248678956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215052822) (lf 129751902421006) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17249001695) (lf 7674737355146901635140) (lf 17249001695) (lf 17249001695))) (node (node (lf 1269907) (lf 117653516124227) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 1008905279020531764) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 9076734915458884042774) (lf 1663131) (lf 1663131)) (lf 3522847)))) (node (node (node (node (lf 1335435) (lf 3457327) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 6715299469142098378768) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 8265105215404137693238) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 130853024677926) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1138699) (lf 3309923) (lf 1138699) (lf 1138699)) (node (lf 3154468875) (lf 6715326495137909162008) (lf 3154468875) (lf 3154468875)) (node (lf 48933166948361) (lf 1153003977105915912) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 135256305746036) (lf 15638257831) (lf 15638257831))) (node (node (lf 114910844559503) (lf 83567716098072) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879686289) (lf 7895990176750040891422) (lf 11879686289) (lf 11879686289)) (node (lf 14430150867) (lf 9002983960264349253640) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 1071975470382039128) (lf 7852433461) (lf 7852433461))) (node (node (lf 118207768879239) (lf 107214463893556) (lf 118207768879239) (lf 118207768879239)) (node (lf 7010591510958326464662) (lf 8265096202707324796972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 1153051256509267982) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3318163) (lf 8707908145663846449220) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 6420241635954756255760) (lf 15369347237) (lf 15369347237)) (node (lf 1153027620231151792) (lf 1008923970718318664) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214430691536) (lf 114361557975096) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 3020038157) (lf 3539321) (lf 3020038157) (lf 3020038157)) (node (lf 130304007577771) (lf 6715398552731947221016) (lf 130304007577771) (lf 130304007577771)) (node (lf 15906513099) (lf 792724803009429512) (lf 15906513099) (lf 15906513099)) (node (lf 16040943819) (lf 936845490657034278) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161207443) (lf 819741998096760862) (lf 14161207443) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 864777995108745246) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307530437) (lf 107761535320076) (lf 119311307530437) (lf 119311307530437)) (node (lf 13798700558169410289718) (lf 7674737348549831868472) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 31337759301653) (lf 954863187500105782) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543129) (lf 864786791201767470) (lf 4362543129) (lf 4362543129)) (node (lf 5973385289) (lf 9002983966861419020308) (lf 5973385289) (lf 5973385289)) (node (lf 3293453) (lf 9003074066341757288518) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617368583) (lf 3408201) (lf 2617368583) (lf 2617368583)) (node (lf 12282355879) (lf 8264925050528321617936) (lf 12282355879) (lf 12282355879)) (node (lf 15369674949) (lf 13154607172) (lf 15369674949) (lf 15369674949)) (node (lf 1990819) (lf 17181474884) (lf 1990819) (lf 1990819))) (node (node (lf 43432789794827) (lf 774698303698001936) (lf 43432789794827) (lf 43432789794827)) (node (lf 1433647) (lf 7822239225953552613400) (lf 1433647) (lf 1433647)) (node (lf 1062970472298791052) (lf 7231952413996934955016) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7449927727) (lf 972878686393663544) (lf 7449927727) (lf 7449927727))) (node (node (lf 99516071190661) (lf 810742494416699427) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025331) (lf 7084333445201925619756) (lf 134702591025331) (lf 134702591025331)) (node (lf 9002984002601856041108) (lf 1153051256375050252) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7047159865) (lf 9002983986652628320312) (lf 7047159865) (lf 7047159865))) (node (node (lf 119307280507017) (lf 963875884313002048) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564861) (lf 819754093462863924) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 972874286602321942) (lf 778323) (lf 778323)) (node (lf 3490073) (lf 9003074076237361938520) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271621) (lf 3359067) (lf 13745036271621) (lf 13745036271621)) (node (lf 15637815461) (lf 7822284257551779889168) (lf 15637815461) (lf 15637815461)) (node (lf 1035945575395639430) (lf 1044943975603830854) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 129756868477016) (lf 15906676933) (lf 15906676933))) (node (node (lf 783705509597364358) (lf 1008885487811190800) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403384971431) (lf 8265105198911463276568) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712209) (lf 7969885227341442498568) (lf 1712209) (lf 1712209)) (node (lf 7718199347) (lf 972886382975057990) (lf 7718199347) (lf 7718199347))) (node (node (lf 47832447000599) (lf 810743593928343587) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 7822239236948668891180) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 882802293517877262) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577847487) (lf 8781541999571487998020) (lf 16577847487) (lf 16577847487))) (node (node (lf 2326540) (lf 116553870327843) (lf 2326540) (lf 2326540)) (node (lf 4362592311) (lf 7896161325630509187124) (lf 4362592311) (lf 4362592311)) (node (lf 1810645) (lf 11812503588) (lf 1810645) (lf 1810645)) (lf 3260709))))))
set_option maxRecDepth 524288 in
private def p37003 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ee3b79077a0361bea834c84320ee1ea445586f90dae1e243a49068a0b713fc48e906320b541de42187a9115620fc3d288c7148e1b3c838c76d0eb21bea82dd07120b610ac42187a9115641a43a487890dae1be43a983c31c9541a641f87a5118e41a43f1907b0c1207fc05f9076a0531ebc43f85e498db17d4632907918da317482d83c51546288c57885a920fd31b63ab875f0eba31bc633902918d941fe201860b084e405c41f80d90f4a30d483ec7e3118e41960fe876f02861c3c2ae48ef89fe247483285f518ca16dc477907920f72d2c8198c36a0f31d242cb87890b36113c83c48ef91de2a243a485970f12166c83cc6a300f211f2832c3bf20c64192828c6cf20a141de5849075202d419627f83bf20c941d658480d9171d41ce36782baa0cb4194838ca35148e100c837c6cf20db1094835d04f0ee14196215883d107e210c3d787a50f521fb43f188c70f9241a483290671611419620180d920c941a65c790678d9e1dc2832c115040a06f40fe5063a0b6418619a8920a0b7416c215883f0f4a231c82e905f8e361dba82ecb2720662fc282dca3514ca100c82cc71b20af109482ad04f0edd24760fa8217207e05cc0d6891d14462a2482a83bf0b6e39041cb892114ca1c6c0a5876f03a2231c46487da923b07d410c80d5207e415c48e904b066a24847fe8ab292430a941fc83f2923b07d410c80f7042e01c40d1903f123a248401381ad15e210ac829883f0b521e9457787e3118e11840fe876f02861c3c2b1505783ea086406a83bf085620fc42187a50f521f8c3e4811520a6072c0fe505383ea086410b8e2d1c820bec829505583ea085c0d6903f148e288c544904d077e16dc36b8e4120a70e643c4505187761c6c211876d209f406441f504d8d9e4072825c3bf07762b42824c23b05b5411e20083ff176540e617683db0725226e1948392903740e444d8bc718421004213883d1082210c3d787a70f521fb43ee87c91036411c0fa8217207e05cc0d68aed186e0efc2db81d11c820f0c0a58bf0a08f2f1c610840102022d1c06b82051ae604540b981c500fa2bb4821c3cb03e1206e5e38c210802109c42187a911561f2441f87a5118e20f43d7882d1036303c1da904302022d1c06b8d731ad235ac144876f0eb235d2821cc0f178e07d410b821902e601c406a80ff022a0074059807d0bf2410c3c486d70df20bb41ed83930e9a1dba821c173181e27c439a87090b1e0e4c29581b506522fc474cc3d11d17058c0f9489ba072226c36b86e10f122ef439a8e8b03ea085c10c817300e203fc05985f90a32163c5e586091d322ecc1ff8427107a1ebc43a887f0af213bc2f24e9983ea085c1cc903f15860efc2db8e409d1740cc58c489b91362ef474587751d32109c215840307fe0efc58c8bb3158640fe0fa8199042d3a6641f88430f4a1ea446388ab0df21dbc3ac874d1d093a2e5de87891c663a0474c842b1c8e20fc14487a51d16231c3ac876e9d330ed43af875d17663a2c74c90298e8e411244dd03901b6226c63587891c663a046bc83250202085c03880ff001a007405980b10bf21c242c79029036a02741cd839919660fcc72383f9039e2b441dd8ae4a05306643a586470d363a2c3af87591c8e3a641e8872a913740e406d8775207e226c2028409180a2cf40fa8217043201c40cc81ad034603fc5728c25001a16dc8218e4107862f9c0b3814b1b59226e81489d1139a410c823889b0df222a43d288c70ede1d3c7168e41051239f244dc9d1139a1abc35887530e9a38b4720876f050e09ec13788c5195a381c70d87af00b200bc11a881b0ff20bb43c882a1100a226c322873904b5411e6378e851af638dc7258101050e09ec1378217051232dc7068e2102e601c47478059005e19a411a80ff0d5e1d643fc809f0ede1e44462878f100a1ebc004825b105a0cb41c95043a0863a143af875d1d1e3a7c34c90458cee1ad2821c7550ea21be480d876ea07f1004213840101b620f442187af0f52206c41687c911560bbc176811502263fc437b83db053a016401580b70cca1abc362903f0ea61d346328e831ae6040410b807101fe003401080b30bf213842a290418d06119281fc22118de3a146bd8e370ebe0404725821704f605cc7068393046a096c81ec7f9207723044025039950a29ec52b84010dc2109c41f88430f4a1ea446388ab1fe21dbc3ac874d1d021dd4742502f8a2a18cc8178a85083a106c3be8a350202295c81ac0e9206d40be817841d082e106c3bc877d020240d458c8b4701b640de3708d78a06b40cc5e38c0f01ae0ed46b48d7b1ae635ac3a982891ae940ce06c90318c1a405a817c78b083a106c3be8c21167a2ef406c86e11af2040608080150205211e3d68846a0531b3c814502d8f22226c322481f915a207a815c16303d940a6370829d0dee0bb4453902791a6206a812c137004d408e0fa8218a043147c2ae501f84820a5280ec6f70ee2406e45490199192231a80bc403202b109c809c20b202320f4807c8d30fd91fd644b87f4a01b10e41f083a0a0170f34804c3f50871401e1fc82d4a00b1004801c427200302fc42281ff1fff1eac3f44ffd817e3fee0ff81130f8f1f8c46487c69ff3141c7fbc6050c453fd632c865103ea085c0cd81990e953fce303840304113fc637086f89fdf0ecc214c3ff0851) (ReplayFast.packedGroup 6 0x18dc26d878d0be6156c1b6836508720afc1f951218cfa130c268877b0bf21c142a28728a23f0dac169511d8e0a17e288dc34d0cd200e411b5119854a02c407d51178336185c10d51158c3210743c3503f882a40fa883d1070c41444e30a87490f09444620381790411443e20480e9041544362008426a217180c884c623220f109c882c895112e211210bc1f5042d440e308878b08221e1a880c60b02f6081c87fc573088742ac3f841718c4214cc0fe416b82d6003c0b8444188860f7c22047958f661e4e00487950f25120603c84808fbb0c4c844459591761f72240c44f0b2a1a9c2404dc388361e22081c05700b2016c02a8053020635bc6e48e291c2e0bd41398e651b861aa4735875504de38f26e1c2731cca08a413782691c7a0e743aa8e6a88f719a411a4103820e015c02c805500a6113c23d8c571ac2370c6e282f50d56040c24090bb0c2e105410b447b820e016402a8053220611ec35590e704de440487f8273220a35d2880c6ab04de439c17a9101220b35cc3af8d6aa1cf113c8735103a1aa3842880c2f504e635d287fd0bb0d56113c08181ad090143f62a885d68fab1e7c3ea45538a8a154c2fc42fd81620bf407d50fb867a0fca87cc5ff09bd43de19a83a0a1eb00740d8447b80a611ec87a8e1a88f7113c23d50f580a643a470e844f21ee120435390f4a1ef014c8748e1d0b2a43d63a98e20a1e71134113804f004d43c628f85f8a1df222c42850ed91861fea875c7030e9511ee2c3847aa1d31a7486f50e78b0e11fa872c7a3100502d60fc80b4a1c702cc07e50e1889e11ea86fc44f08f9435622790d48f5b1fdc31187ad11314336303860d17351fb686687eca1bb13dc86dc7a90fe5436617a8294a1af09a435286a90f114356355847ca1a708a413450d1854a0c4418550cf8c0a13dc311886790ce4336469888ca197056c0b08026a193196439550c78bfe156a862c44f0901430e8578622a1830f4c85e50bf87a60fdc85ec31d087142ee11486ab04d142e628f8560a16f22cc3de50b591a6219a427c157109e1f4e45287d2a1671c0c394482b8f5a20aa858c8c3109921d6469887490db420c44747a98f5221b240bc8c9102d42be80c888ea15b21d446988c490fb225c43e50ab8f4e21e2003c317087500160038005000219cc22c8237215321444458800a14f0fdc81750a5905222ec3f250a383ea07e407e50a18d761b5284fc317210d427641488bb1195426e1528306a1331a6c35a5097854a1b4c11f82d4a12b19dc39586530d69424e84987590eb63902849ce430eba39f2848ce491d061d7c746508f85a60fcc117832706a942367ff88cea11702dc362902e91571ea4455508987ee10e2843c3d3087140261e79008a10308ac11683f2a05f0a9416c48ef900a2304425481b8ea21d3c72044ef897617e210cd02f0a2a18cc31585fd09fe1e2c40d88ef09de31b410c507d8e9e1d3473e505d80e203f2818c3ff20ad31b61dd842b133f20fc3f4c7a5118e417a3f1c3ff113508662fe85150fc60864362907f21022f7210cc7e3054a41fc5ee899d133e417418883b503ea085c10c8e2501ee03e41ea8191004e08f406882d68fc71f8c3f4496b8f521f2408947e38d9e2dec4b5896920620ffc1da81f50846086441f80f701f21e943f188c703fa1dbc0a1870f0e322e44636907ca10b20fc841c8c90fc51fa63f48a7121030ffc1da906c8f97413c21147ab8f561f2a3f4c771118e233c3d287ab107e1fa421581ff076a02fc5bd507f87f20a94188823b20b6133c16a48118f22204415150798e6a1b5c3c4507587aa389282dc23b07f20b4a815c0f90431274e09f82168f5f114422985f889df23bc53d8c210f5e13ba43fc32906ad1f162d4851b0a751ebe06a80d920462cf2277cc0509fe1f1459e84ef1ffa2e12277c1f5043203dc10b807102e6274c4e784ff20561ebc43a887f20b6231c46787a50f5622a43f481fd03fe050c05b9075184613bc013813f0bf212f42ad507582e60534572819b184a1cf42d490718c12418e28d857289df11842ad85190be6147c2708c250d8a1cf430485790bca13bc37b505b854a274c4e787710ede1b1438d8be707f2248419b802720a7034412282daa057274c4e787e1118a07f43b781430e1e1c64611855d18db158c2918461004d1f16306840704161fb43d788c50f8a417c5f347c5918a1f843e28c6d170a02fc0894c6d854a0fe43b881ff123b1b1405b904891df13fc4778a7b1842247459e860d01b231b482d905317ce41848158b8502e61b3c10387ed0f5e229c4629070a0a729ec6108b3d01b21834829502ba0c22e1482686d70f121d2461285b70b522b9461183c52055416e53d8c21167a03640fc85f518a603f483c807500e23094630856918ad31b653d80d90c1a31946368b8520c22f9c829c71b0ede231446787af0f561fb43f4820703fa05cc0a1814b15ca0f2c0f64c6d98da29ea48ec1f5042e40fc0d68ae5184a16dc48e8b8518db1b3c73f84cf017e351248ed03f15ca07d410b81ad184a16dc8308be7077a414a477c4ff123a23bc636905b20c641fc818ca4716122e3c83a9030a0ff1b3c3b88e7f118e133c3d28d45107e02fc834c427080628d2831d06320c20eec82e505b89fe247482d83bb20d2418482ed05d14c941a63ae875f20d2109c2018b090d9e)) (q (ReplayFast.packedGroup 6 0x45f2426d0830fdd1dee3bd884ca2ff088434a838d04b545f60268464a2f7088434b825aa2f3107430c8784a2ef21648b582588d27111c349856708e545d620e91738c32085a8b8c00b00361a0c2a684648593153c0b442bd85920af41f9516fa162215a8b6c74b0d42440a8b5c88b1019160e2f884d88aff160c2bf85f8a2d31b5432c87288b3f1114337852f08b516762ce85ef0b3d435603d90d4a2cf17348b2c51f0b35458e341854d058d410622690408f6b022423fc88b0f690e9e353806f08fd0e961d283e7074d446e10f911aa2c31044804480990121f0e45987c2a2bf003c00581aea2bb002c0d8480584420964402808888f3113c23c515b844204cc0df838304b645660c7880b0fb322943ec515780ea11f21bec24102ca0de61be83e106f145562fd860f0c6d454e0cd86170b3545462c28478a29f19e435a514d882e1e120dbc1b71b4a072c72041b78392073c6d641b3836e005c0d94db79d42383c1a98db6a297100c30391068e6704dc0b3472d8e66192c3965149919a20664568818a28f0a7417651458d0e092a8a1c5470bf14506285904c918f0bb446388c9103944fe05580d2a27b1c0c395513b8e061a0c39551398bfa44de3088636a26b104c1cf5133826e06c2897c50b225d44c67a78f530dd23d42897c0db0dc2364a896c67f214108d610f8035056a08d2894c0ab01fd449e05580fa9e273c4478986e91e1d0b0e1ee82c31189274e0fa89d30bf1448611482698d5209a288fc0ff054e02ac16d463f863a0fdc208843e8c7b18fc2f3863c90730f744248838906322ec41850bd8c2618da386c5210e193f8605580fc9ee708ac15380268e0b016c3824365a0160d92704c38504b5354620684389a8700643304c738d2e11c6223847091df23bc3ad87591ec123be7b9875f1fc122e6223806708e522de19a83f290e31d443a78f5a90ab01340b4485184521a943304805a0761ec2401c13f0afe14aa002c48f00091ff609c81668ff71c6c38c8a688fb7021c3c8c7fb0ef7230c3d944598a7e17e2002c00508b2021a382c44708e2021c263c85508b323043d843ef802e007407e436b8a6e0d7e46582d1917621c2163c44d008a1192162c6610e1217e2002c44704420012014c61b0f190016402885504b61cf423940038cfa1b5400184d509a21dec3ba877d22420b1400286370a9a1ccc394865307ca0fc4637875500520b4c1b58c7280530c4437340058cfa1b5400184d50ef61dd43be9121058a0f941f883ef0f1a0b44002802908720b1c1b985570f210b4635687330a9a0b42162c4d109aa19f416287330a9a425416842c58cfa0b143c686370a9a1ca432986b518cd0b161fc83f1217a00a61fb836b086e0b4a002c3f70626447c3ee40038cfa1b54162877b0eea1df4263802900060b2c16382bf21020fcc19387070e521cac2a4855106820d7c19a87af0cc21b9434c86a3063a0ac40028e651ce23954721848304721c12002c78d0b961acc35887050472001422c4239876e0efc6024005844634f47008e3b1b4a00cc0518239088a00140a287bd80121fe4460878e8e0b1e342e585d115b62b94578873d076a392a22cc459184a301439e83b71c9511661df904708560f7441e82c391a620ca001c67d098e00a43be82c50daa0ac438786c500060f8c1f682a505861b9c32986990e521cac2a8834106e61c147158da31c4e37fc7178149088a199c24c84590f4b087c85482388ed71da489888b68e0b1c141d585a30ed6231c3d2883f116e1da43598ac30f3e402c57247a7918e1e943d1c88f0c411e7e20084248f331e9c45c47918e52194c37344d7888a116213ac8c110a900a62f685f709b5000e263877d0eea0b1433e86d505621b1413a82d300520fe41fb8107025e04ac39587330f1a01a4329865d0a5a15442e5847f212a1b9c16f83030f3e000c6a18d3f1a6a135c6a040039bfe00d4334821f000608d470c8e151006449c3d1885280071a341108669006a08d43fc87fd0f221e6440287bd04b2000c061479f9a8e399470e8e091caa3a3c110869500ce00d43398235207a096226bc48d088e199c01d845710a21e7c4008d51059f087c11a42758cfa0b3c1f9870706c61caa014c5a305621c3c16983e107f20fdc39587330f1a194c32e852d0aa217442e590950dce11e4894802900a209d426b8e2484eb01f416f83ab07aa09d41bf83a902e61f6c7328e1d1c123954747844704421a54033867308ba23bc12d47dba25e44b40ea87db22631e94463876ca25f38a4223912f2262389c333845d10a21e7c400850b1bfe27ac11a51318d16111c7288e190cce117411088ef04ad44be24684871ca144b63598a22a25344a41ea825f05260ea4895c06b013944a6148829904c2027226bce370eaa38ba263c77b058a19f436a82cd098e135c62d85f9223a150439451238d321ad2382c5d1079e1e32162c67d0daa1dec3be82c503ee0f942f685f50bee18dc26d878d059a034421c900b0e66156c1b2c3d302cd0b466378c650ea6319a162c77d0ef619f436a8365059a131c26b82c505a218dc2fc83f30f1a1c1421c835f0e550d963be877b0cfa1b541b286530e0e448c2fe85ff0f1a1ccc1fb83f3057e402a893c4450cce126422c5125a16e1ff2891c77d0ef618dc3c683f70dce0a941f943658cfa1ca439585ff07f2) (q (ReplayFast.packedGroup 6 0x49960a581fca4c70dec930c3ed05a9497e1f482d4a4bb104492dc78b087d465e38c876ea2db45b43509196a4b3104421e525785a214da92ac40d087d494e206830a8a8315042fc525188d215da927c17f072549361948832a48b183c922524b81ea2282924c5fb0c71491e1e98323088149162e58638a4871e6446552418d4e11f291fc8cb0f321da291ec25f060948ee3d484f6a47301e4870523788160f2421e52358f921fca263c05909261a5c04484c708e548ce5128a1b01d2285a918c67b224540960389024a45f1a5c12c522d82720cfa2a5c0730a9522c6334802f0f661ec4876903b08f608dc458829d245900060448103000148b634680591162096c194840507bb0bb440f83dca45718443c251a980ea46da2cfd1a90b3d48864198815057547d63299196911713ac3824643805a127c8fa418b8f621f5c81d87b3044247fc1c181330c860954445818a8d0f1a1c910522990ee15ba913c6c1055d48960188088a35f00ac02a91aea447161c3555221809e119290fc5810af617e290ec4bd0bf11ffe3ff8236a437199c26b502b809a40aa90cc07b21d148561a79214a42f01e487452158ce208da909c67309ad4846347802b021e13a4382520f89721b0a906c3350745482e34e91568fff1ffc0ab5209823e03fa903c78f240b1eec061520383be44aa900c40b201500ee01d834d046d47fe031838304b547f63198516a3f7179c2cd502f87f240ba8fcc195028147de2f78636a3eb14c422d51f380860b5a8f8c3f7087247be1f482d8a3db43b41d88236a3d70dfc12d51e9a1da08da3ffc7d30ffd20be3d987b121da40ec11b82cf04b2096c1a3829d080a1ee44178392a3cf01648d644e38f1a10b43c444dd89ba17ac271454b86061a9486945298a521c2c0a045438a96150a0c5c133037e062a8f2c3c90871478e205843aa3c31884409888ea3bf0cd41b951dd867a1c328edc2ad0cc147662d48a26a3af1a648c051d5882e0fca8e9d08303f947461cb81b4a317018c8c551cfa0521f828e6c6a32189472e20e91c98c32408a8e3c5fd09b147160ae8140a32b05fc23947c38f8603aa8bbca67077629f23e1c7c30f2d435e2ad90978be6136a849c619042942462f88636a057155c82048d380de4382464c06f1129230625d80b4917720f421248b58b5e171c57848b38d1611c2458c68d04b122b6639885922f5229633a86b4913f227c63948a3a032419a450c61320452026075880904b1227e42d880f04b1225e3e980088d571aac86248958d3a4312445c0dd0f25001634a8004900b016440248898d1e45da001c6bb0005221e11490d6910b424c848488380ce4652438c74d10e111ee10f847a8467087c1194237843e08da22bc44508ad1176222845c8fc70eb43f1425d8442097212ac22104a911ce223847284b3088412c42578442095a440c41920552126188909688eb111c23a47f790921fda3f5c8490fd51f3642487cc9047225c411483b912e22523efc8970fbd1e8641d87a08f6f20ec3db479d91161e723dfc88b0f7d218645688608f9322b43e44829917620a2409c8c910251ee646487b88d73234c35c40a991a602a2416c8d310591e6e452879a90cb229445a44b7916612da3c7c8c10f1d1c0645887008d73228c35c46459142191241bc89f0c89179644485e4906b220c2f24825910a1792411c8870bc9204e44085e4896f219425b43dd906e0f723dcc83507b90cce41283328f37208c19942a390260a8a054c7b9015100263cd80088f2f1e5c004478f8f1e00223cec79d00111e863d08008a2d319f48b451c38cb21b528e0c6a308f145562e59154a2f7019c8bd5157889e455a8a2c227228908d633682349007114c4014c7380ce31ca88bc1f5222d443e306910e8fbb10343ee42fd80e60bf20a0c1f702810abe11582ae8497089c125433f845a0cfa295c4530a5508560fa8214843707d410d421383ea084a15fc22b057d444e20b9112a17701ec85d51bf87da0fa41d051bd8a3e165a16ec191004d0b5e16b83e305b946ee35390dea37301bc8dbc6a321bd0e9e2278585074d41862099060901f20ec40751b5836a007407f51b3886a0fca8a8c6a722a121be464886ea36342142105143827617e22aac5552285466611082e504b1116e222845a84b7088412d518b84421a348c542bf8d7a0afa134c2f704d145de110919905ca45da8d7c109010d09a603b8229073a09a28d6c02d0396022243cc5e510f222ec44151ab80e206d28d4c77b0111230e2c888c2a1cf01e487345438a8617e28adc06322b5469e2ff855c88fb113c037847c8f8323043e0515980b606f40999158a31307848c45159871a15b48ac917aa34b15342ec51a38cf245f28d0c6110c7545f62a7917c9067234c41983dca33f1a748a7519d87f20dea8cdc6e70cb21d2a8ccc68f09e611c28cbc6590dcd46561c1917aa327078c8c8c0410139158e208900a8abf157c2f4856288cb1134232518f8c921b9a8c6c3e306091f5e46087d6a3170e0c12d51898b120e640d9408d844202328c3c133031d439e34e90e6a2d7195432b802690b345ac42c44d389a613142fc48c38b1617e215fc2f3057e02c4157489d9186227432251858156045c07f4e0984420164046c6951c11022e20d83f28003022c000808ca3071114018845aa3031aec373517d889a) (ReplayFast.packedGroup 6 0x100c10553a981aa408a9d3c0d7274b05e410253a38dc6483a9d0c3111c714e7e06c820aa73b211c213539b882a0fca9ccc189272f182c10453958be613629c9c24305314e46833908d260d4e3e3678e96a71b0fb416d418b80c6062a276c05f09d94d0602c9340800300d400050638c06418a9bbc67126ed11c602d8470a5b3105c96c52f981264be2981c0f326054cbe305932ea67700b499d528187f24a028f3c4a923cd474609e91d0916b170c45a4333844a0cca3cdc2250f350a8e11182a29023088c40844b7889212da9c4c311271148be033922ea51f0c64947522380f2488a8a8c44f22a123be20788a0910323bc3a687550ea63d7a355c1f5110101ee03d86aaa28b013c8a2538b881e4c629c4c41b0dca098c84d527ba10640640fe927b0edd4e1e0a681fca26b097c89a514d8c2245329c2c33503320f148ac909306064e0e3c69114a703180c310537f877e10aa87fd0ff041148d610592350229225e0508033112d4986305817b0411418e2d29062a47b104c91e5159833210541cf503787da0f8411d82d48eff0fe4930837489a310442688c270bfa1044610841d083604045de8b3d14f6035c3bf877d206d1dfe20884d1184e184431d84ff0c72107459e841b177a308488787f30f52207c3e487ef210618340808a7b01ae105c60283fd07d6045437084fb1af213f417784b30efe35ec0fe838522b235ac6b081e10afe06ca268c41d08222cf41fe841b177a29ec06b86070416403c4468c210a12188a261c4c309a217e29bec6090a364c7698e857088b700f4339845aa6f717242e385b7187d4de6628810918a54dde1a98236a6eb002c86f537380e206e29b8c07102094dbe62f8c65090a3182854c6732151315e0bc8c56913f019c44f50a9807a42a2444c0671111484e01e9212a6db00f433982cea6d701d48514d438036350a854c4d721520b3a3dac03b03921ed4400489f8d2e227a01dc67300751f5e0aa814d1439063e3fc87d7031d430e861877085eb01cc17a5353809a4d4a1d4c74907514da635282f723014d9e3529180a6cb06840f642f583f207d417a80faa69f07dc0fc934ea6c71a8437351ad8ef646b23ffc67106a61ffa9b0c79122354d7e81e82ce88e3122423847db8fb60b3a404c2fb020113b6172869109da20229aec5cf08f14d6e0058104a6b3443c9abd01108494d560a68bcea6a707dc1645211891e484244bc89702ad4d4626582d8898f07142b484c6a69f19343278026a66f4cdc62f534d83ee07e42268045004d4d2e34d8788a193432436a53499146223a892d12501850dc60258370a43742c490d447380b611ca9a3c6bb10a14d16403825aa68709141695341839e02228b5c1f703f245aa99fd0e50c894cf63c880828003000411a533b80ae06f40415339a07a08d299bcc61090e319a000c80108fe000299ac699229d4cce303930aa30f015c0de9186a663100c212532f82f6081a996c25f07960a5a995c16307a207ba994c42510622102993c6bf0bf14c960d281ab004d0dc61b892fca647113422884d8a643105430b81ad042d1cbe32986470e5d4c7e20a819904254c7627b931b8f5221ea98cc6170336085a98bc4150352084a98ad30710da1882989c5090c0a4c46983886d0c454c3e3f68624a61b1f3444c530b84164c263f68620a60f02fc0ff4f899f1234342448fa6a60b120c24d8ce0a607024418c812ca603146c2d5853aa5ff20fc211528f87c60f7c130928ea5fb1a1412552fb84c20a3a97cc3cb04ca0a3a186c6150f090c2618683e906114bde28d9028a5eb097c1d252d98e924b62979c3bb076a2f72978cef70eba3bba977c7350f0946fe12f91bf060d4bb633d824aa5d7106c3c352e9a032465a973d19718454b9630785cf0c6d4b76208878b25b94b8e4168826a5c3409c173509f881a427a96fc50715094b761fa83cf08794b6e14e80e905d94ade95b88caa5b306841d152498ba2492296bc6110c714b564148354a4f7050c93d52c3881a4b0a910c29d24414b4e09d92d18e1214aa967c3f5087946863c591a0902b20cc40a82b8a59b0bb43fac7f510414b2e84e8354a48b17ec92252c987c60f7c1f0825f060e1dd41d052c786520ec41aa52c5919a206496052c386364022960c29d05754afe03e8294a57b16a438c8764a577146c2d48572a57318443c452b785a214ea95ac73d0725099e1339134a5671e7441b51e588164792958c8d1232d4abe18e92ad878e10e2955c23b066e0dca953c3f9254d4aa628a85fd0c6d031606580c4a54f0cd411d8372818b031401352a5863e08ec14752a385a212cc29b845509b54a8604d81f28cff19fc23248738e7a1f8a415c82b10e54a7e3919284a4871d94921876ea53b17cc26f529b819e04ba94cc32925094a5e203860b03121cf41068393252b20c43f852498c224922949c52302814a46133928f81e60c12946c7eb10e54a2e21188bf908e22fa944c60d01d20832943c3f7063a4972942c3571052232c3b750c187ee104486052838d8a1dc2940c23b06e949fe45586f8a4ab0fdc1899254a4fb147c2cc527b8e1e0dda93cc60f0b9e18e2848d09109bd49de38c871b17e549d60348104a4e7233c938c83b0c39436e86d84faa4df184c81f526d8d9e419c8a482b8a4971064925526b8b5e1892934c6a708f1499e05b822f05a5)))) (q (q (ReplayFast.packedGroup 6 0x52e620c8920a96f06b41d154b582f20e4aa59c173042d52c682d83ed06e552be06b8114a95b141408a54ab86e652a6387814328b5529e05b86c52119529641690272046085c06a817305ce0f6c1c754a38102328aa12d42529431e3471c542586225092a4fc78d1c99527630c841d2839526e41f910ca9330cdc09b8372a84b1e349f2878d028238e411d8e0f05620d04a1283ab04de0a241e182870856388c74893ef197220f4334868d00b2409c41682330ff240ec12c825b083a40e630c911522f2085c81186d70e6a05cc06a9038a84b1e3463883f91c9a50d4a128335082a10041f9829b221a20f4813911523921b5c06a82eca92f1d243c453e5820e4f92a4ac335082a524e1f98619287d524641e842aa91f058c1bc548d87f24e341b9548b8dca370aa00c6e50dc650028c7c6a1231d25ae28593c501b225aaa44c6b30ed1521e3059016a90b02fc69d53cb864e4f2aa3cc24106f11aa620d86e5060e1aa49df46db85421b6c176547781ae405aa38c3e905b551b612f9158a8a71b5c39a93be82830f440a049cb83c2085a2a5c403278905060a083351396152c12f913522b205cc0d0944d0806109c41e883f201e420c104860b28ed51369c88b10a73f100c213883d107e403c84193c528e105069c8814092fb1acc37d41419396152c4be89791706106c1ff8427107a20fc807908320324e7c0ff81fd0ede1dc405b81430e1e1b141bc8241028250348e4539f962243349cf5293a78a2e6a0a0c33703224a4c0a08687288f17a42f984e0a847058c19b9292a70b08b4a02508d8ee242340ff49cb820e152ca11840313964e148308b4d0a22145c63149cb87fe106c15283f927ea271c4e58c1503ea4e0c28889210dae1b943718339203a1984362824705aa0bec8e45423884e20fc2a594232032420c0ff8771016e1b1481754238622152a9ffc2a907e54fce807902727fe20ca3d5c7ab02290b760cb82dc9b134fcc213454b8a96362419a92d9288650ac213883f210651e4a394d89820e152c1928d88a7ef4e445b453a98d9e0a7415c4d89a7de109c41f908328da041c28b94710a0a38aa2a5c54b020e513419a942b2845152e9f7854b27be041c080878d27ee36222a5c619083a4ea420e86192706152c36b93ef288e2f34288842710861f2445581150df201f43569452a90750c40fe5447820e511c9c152bf822a1ab495f5447883a18642a586d703ea4fbc1fc878d22f24d8c35086490d761ad4a2391170476447c14a5481907e109aa3fc41d01aa4722a3ec3f907e60dcc1228f72a88f511c3a55479907a20fc807908328f151361fc8335289925ae4b587f2a8df51bc23485e30af151ee5a68b5308d22d62a3cd475289e51de9838ba0a8eb4c1c5885473a60e2da2949c191252551c69838b9aa8df141423484f6a8db4c1c5ca546b8a0a48d2a34c1011ad1519e05b90f8a8cb0c9c41954638812082aa30d0610f1a31c2a10c33525b230cc3058bc501ae102410587ef066a5082a2fc1f7066e2482a2ecb45178a1bd637a8c2ca8b7512c0fe481f8b4607c21cac2e707b60e5237ac0d7080e0fe4285860d0dc2443c91a92cd0fe601f414d87c9103e22ac08982ef016e093411d82db052a1b1435686f4a8b31b4c16a540d81f25032a2bc24502be0de2a2ac78d22f1514e11d8294a8a31c642e09242a89f035c20493aca89b105c0fa915903320fcc84982a700e603faa25d08d0edd4fde21383b5107a403c9fb544981aa424aa23c3390e060fcc1bb829b02860bb48e9881ca88b408c05593d8a887186481f52e18802443414e92e11079510608781d4a87f408c05893d8a87b1ca41bb53f79676306c30693f6a8771ca41bc53f796764fdc10554398c1a4442a1bd011040950d61df83b515c550ce1f68306a8634214213542fa022109aa16c403077e4d5c930539f96224e7c5cd542b8802100c5905429828607f2a13d325042d50961df8acaa847109c41f942187f249eaa0fc4bb27b1507644380732391506e323918e8a97152c44380770435506614d83f2a82f0fcc15486e6a82b40ec12b43f187da0f8c1f891daa827142c08a541195fe0624554540f87da0f8c1ba540d81ee009aa05c21713a606d2a04cae3183e05ec59d5407973603645885055a0aa109a3efc7df1089501619b8026a80749fc421540187f2248484083390cc14b36887840925994ffe173838904094ff698393fba11a1dc29fcc3f3055e17e29dbc747276d1eae3d58844855f12e425d82aea3b742048ed83f2a7ef306c06c8b3aa7eb100c1ff8b3aa7df10049f753f3a5d220fa9cfc403273d4fc6842842aa24f03646b85119a232449c82d53ef87fe2eea9f6c0ab20b54fae19c83f2a7d3192c323874aa7cf4e341bd53e582024f7c6be53e3901235f29f0c3f321020aa4330435d87f20d729efd3df17a6036459053df81ae036c5a953dda6ae44429edc2a701fd4f6610b902327af01c407f511f80d2447a9eac01d03694f4e9c88b8ca7a340f411b53cfa6c645e29e6c06921254f2e0b98392a79340f411953c781620aba9e2c0d90c1a082a9e1d17926c644529e0c24505ad0d7616a835d07e54efe30c841d0f114ef63728660a7770d7416d53b9a7222dda9dbc7430cc1483e154920ea76b211c21253b3a0d610aa9d8c399042d4ebe11b903d04b54eb6305820aa757) (q (ReplayFast.packedGroup 6 0x1864a4e825103fa07fc0a4814501720a84462876f0ee21c5c38886c728d50a86202883305423924a5287170e224aca128d49d0c320f9c193824715760edc202897712f60d043f087eb1066234414f82a10ede1c5c388947306c252947008251267e08caa39cda502920514a35ce132567094412792b2a8b32aec58880d702f235ac6e3941d80e206ba9d3c40507ea0b8c123810706ea0ddc93d804b02861fbc0fe945d274e1fac5cf8b1111a2104430c81f50ee20fcc36282af0bfe1554056c4e1015a034a9fbc24727ed500630b821a856f0b8c1239401178a2e3498380bf053a1f9c3f5881911a20adc117837902c6465c6185401848e4fdc839824708220fd421c93f705c650041bc8377045e09f413f8335066e07a40f98b8302e6168ca0e938b23962e8406a8b9b0e7a1b84285944d114e1be43598b94a89b182485a887509f6178c2b9541d970610140b9944d224e08143f79019232e2e7c2e681b9172a01c43598d74a803050c0b1945d173d0b8e171941d28024f7ca2c9425848e041c5c68abb08022e540409425083a186489093d9001a02741df8ca4a84b2aec5ca808116224334a358b9aa7bf03548e593dea83b091c0a08269978a2e3461382690a223ff295ec335296d13662ff84d885c70b8ca009459048e1c3c55d92bd1736142c3b788cd0f92045495fc08117294af612380db173547260a6945c872b185c0d6821a87031b8496642e38e1e5084123870f07ea509420791c9271606ec1a0897b12ee2e843b788c51196233446788d1204e20b43cc87c911563ffc0fe81ff017a02e430c903f283a085c8118b8302e6035439e8405072a093c1718839065a0e043c792bd0f9e055a171c24703ea0a6c17183f306c62e6c28592bf0df15096387824723925164a125461866a4b62a2cc70f284141ce14e80bf260e1f9c40c9072a84b091c588840901ae1c3ca1247958f2a0222a12c76f118a403c866820aa843512c98354018e1e091c8e453ed881e40229a5d39117054c063f59128a393512ca39512781ae51d458887e7017e0a7440c82b6a1ff1a649a5411381b6044a87ec73d0a36182c87f50a3854a0c4416a47dd880e1f724f4c22f28f9099e0ce82669193053498046f587ce10f2123c24708361bd23eec7e1201e4fb237ac24707fa5094208841d082e2f145a28c0d0dea0eac61383d115d64e9c0bc88c88deb50941238411178a10745a284170de909a606d8c2c848f509408382690fba091ca1090fd214651844f48c0ca147309c0838511060630b428b91c9224e2d124f4c3ab049a0a94185938313d201cc5a28c33080e0354305818904161fc4418838f064e428c49050fda84243f24f4c6150f1a4baa123d4250fba27a413482a52842426c1238c5b280150861888268a8270364a0953eda78a30b29edc48719f91f761e687dc848f0fe412394588fbb1f74134511f866a0e7a464c7f1010217242ca81d484d3447c4648269284a0f445758c2729920a34a5153cd80d64f32894c8d10ee5448610b80712045447e1e688c89c2338446b482e51c6544663948374a1fb08ec1fc90fd29564a0287ec3ed206e529c82d4d6187da0b4a464d42504d20fe46b088c904ca10e45e28107299608ec1fc833506e64a04a12843913d24c84619911915d643f42db8e2ca23307d419a94209ac308ec46483f908722f146b082990d3e434c03980770426447c5a24d6187f210e4606823b11922f144f289e9020e01b48908aeb22522d1488c80d702f23584a4c81aea2534fb4109912927b6416a9f6d4b104760fe4a4c94c70c2e4fb481154b184760fe4020803f29614fb69928f7327d94486464806d224209e485d83f9087230345e28107184e52745a2911901ae35bc6bd8d751ad60e1c2488d6103be35ca464c3f9087227944f4823b051e0a444648c0d066a0e841cf928106e61a6ca4c806b0e0619dc02080270cc207e49ff48c987f210e44648aeb076e3892a66c03f013923261fc8439178a08ec148828f020e024c61388c929972d1488c911f81ae35a2464cbc5020e4c6461988c9185a1cf406d84691ade39ac88f869b114909a61349425063a0a24a64c78d1d221acc613547d82860dcaa2ec1fd25631fac95847c78d661be2088c1ff0f8e0442a13c533112d44ce73f8e810dd239f217ec33707e50bd60a181ee84d30c74a128bc504d22d1489980d707f2041ca13833505ea0fcc3c682fd1af90bd617a8c52a84f1bd45e24269a266509418e89e904d207d4a4e92a7066a0994a10c15928f909a68999425063a2bac138949d066a4a9c940878d22f244548898269186643f42db8f631bf6070c69146f58dea3032899d425063a2f1411d83f9284e2d1406b945d181a0cd41d0839f28420dcc3a491330f1a01c46be545da84a5172a13d425063a08ec1fc9427066a0e7c940837322b21e340d68aeb186643f42db8e86a98f01ac0da5427863a1e34a1289e513d245e488a94c70d42186411d83f907da0a9c154940f06e61c0c3a586610cee0a540209426a98f0c743c69425222a45e43508c0d03ea0fe41f983390e96393498c88af876e2baa3e6c1150df21f34457547d87f20fcca3e815f1ee51dfe123877ea98b0c7480554c3863a158aa60c31d088152fe207900aa97b3c7c78d86e91e3944860369120a84b107ca12540188365002a5dc6b31829) (ReplayFast.packedGroup 6 0xbbc4d889b5175e2f9456b8405076e044409c829b015207fc0fe80b9017a051419787650e221c5ca5186c50ee22314465902710660b042ca83892566075408486daa9470fdc18e81fb015a2b5c08382d7047a2fdc86994a28ecb0fdc18e81fb15ae0cbc1db84050c3210443b788c5119620cc3cc82c107161d92197c5c917ed0b0620294a481530edc30c81f5015a1f843f287eb0b2a23443b8876f232e19ac60080a9180616dc0bf81d501022fda054c40510660cb41979027015a26d44d880a917fa02e405e80db05da533c173413985b20fcc36286d30e0e1dc48e488cf18023ffc2ff947b03fa130c0a18560822302b45f283f7063a07ec56b83b7080a18640fa80b703fe1f843f287eb0b2a1e64468813905360b043b8876f232e19ac60080a9180616dc39e817f0ece0754356807d052502a62ff840510660cb41979027015a26d44d8851f17fa17e406d84b302220bb417380a900fe533e35b92b282730fdc18e81fb0c3207d420883f3064e1dbc3878719180217fca3d85f9098a15840a1813885df0fdc18e81fb2a020bba383c7070e550bbea678acb05de42968529264a99f0fdc20881f529ae540c14d94d129f210141948839299d540e38d909da0be42748475501816e53440ff42efa9ae2b2c1778bbaa55f104494983f7255d53fe3a49166a4cf07fc9338354a80f53fca038beea9ff0eec1d88c0ca9fb0c4412f8413213553ee391814f250953e69328ae2a9ef0c74a7ac40b255953cea6894aaa9e30ee48d89264a9df53249da549b844e08a41485419a992526a843c23d01a20b5a0fdc40f210d04e605b804703f6059c3f08139283220caa76c3f7255953aea708e38a9d30eec1de8aeaa9cf036499754e1a22a0bec8e55497882e525a38ec40b078e10ea389c7130e3a1912a3cc1550e3e0d5a9d8d3b107a9501e1da8be4872b10541ca42ff84be48f418483ed05fd4ee6a70923ca52751e49dc8b11280e2e0c0568b77080e1fa43f79292a80f4ee4a3c8b11015a2ddca03946d88065262a03d3b928f2539c5c6831704be0f1c2058b11015a2ddc3f487ef28da4334a039433840e05cc97a91350eea50caa36c317078e102c588843b07c24334a03946d2269539ea3c8b6927722c440568b770fd21fbca72d10f1735538e203882d201e0e3c102824d01aa0c12a70c3ed226907460e887e4a9331fa441f93df877610929e9c33b22694ee69ef93b929320eec82f904f08564f4aa3dc5230a420cfa913c3f306030c0491353dfa8f64f7aa6fcee50cfa3b8aa3dd47928f5403612f8317081e4032a3dc0ad16ee417c4678fff288651eaa6ed11522f2536e7fa9362a7bf51e40568b7717061c6c1d893df27162e8439e92430b662e52a6cc31708811e860a381510f4151e6a3c93b8a9af0ef41d88ae2a25320e489450c99c6238d433ec67d21914f7e0568b8316ee2aeca3d814b06521c6c9ef42ef86521c6c0a5835685d70bbc1ec82eaa77302b49dc54d58cf60b5aa69c6c509b953463f594cf91a2417aa65c7e90fdd4ef69de905ea993420c80c81fd06a21dbaa5bc7bf05454ca699487e2a0b32f149f79058a9630d4c3b754ab82aa07f294fc155253d5266a3c8b8ca8fb20fc214508ba1064064845547ba4ca4c1c55d5399880e4e62a3cc71b284151d6323872aa8e71f84462908b83fe422c3b852958312182c1c9929504114f7e8528356a77b233c7ff9264a6034c040ff46e38dc64ef295dc73d2575091e1e893de8283002c0b440ad815a05048e5824727060beca50515fa39610648af843ea86b020408a53f588c20594863539f87324efa9a5c5c909614afe2ff84e10be615828afc2fb222922be4579472848f0f34a3c414182820f0c8af80ad0282104c19a825f226a0e843a484810f1a39b4a3d8247273e4f4a8afc0ad02820c5c9004141848e4d2c1d59435028230545c18c0d0a224fd421186cf108622aca5d86fa8fbf1f7c2e485c118791f7e57e85bf15e51f768af809c82834d2ca1a81410756091c3ef87dd168a51d49fa91b08fbb1f74203900108451f7e5c68abb16222e5495f93f502f2172421287df03a950d61e6934b848e4d2ca3c947d0f1a3934457d435115d51f6a3c814182822d140a087dd981a091c3ee8b8ca8f302b420d83f5062e10e2a39d43518191f763ee9306a8db05cc103546b8cf619dc1bc52bfa57e2aeaa2cc17f02f22d6232cc6590ca21d2aa24c67d0da90926124837885ff1dd417f5149a2921db2752c6150f11354e7718ea5056a354aa12c0691fc14fe634086d485ff0bfc1d053f78ca21b520d4c1a90346009a9efc33528d94e9e20393c4815b091c08380ad27370c94a5050f18bfe43c299fc00b01fd02b61e680aca49f18649ec52278162489a893c1732891434e9e6809c8a8f1cf492743618a4e17e20e8c59503a10b8e4629196856f0dcc3428376855f0cd49cd42a1853a0e02036c291053201b48694269855e0fca128c15f28f102b605693f7200a02b49fb841f02824f7ca1240ad848e09a49fb907327ee0fd41718247020e094419a840b06ea0ddc93d804b02861fbc0fe945d0fd62e7c46887710d8a17fc15081f50c320fcc9fc82af0a8e02b2150c3f505c60cd41ba822f0816091c588912724021024102826b02e6447a128c247056e2aec4bb897b27ee0b8c9a583b7274e0c9c1f3833728b2))) (q (ReplayFast.packedGroup 6 0xfd4aac843caaf7171c312557982f2101ca9450218bf6172c81053e787f208ec9f353bb87f20fb49dd55778c3a42bc3b754d3911e420c80c81ff0ee202dca69557583fa21341045573a4ca21349305571863a0fdc8f2556f883218648e5821703225032ab6c6cf20d741ac21348bd884a4414312487d90fa22f2ab5c69d08f155a6aaa926aaacf180c2d78620870303a41c052b7a0be1c8c95b5565908e10aaa74c40729d14f4e1e593d284a30f4412853a3855a4e8a9bbc03926ed558e0178e04905f00e4417400580ce0012ab0c88f27011dfe33b877eaa97161caa555078b8e541aa8ac37520560dca760cd832a2a3b02aafd1b103fd47e60ac91f8aa9b19e4aa6555d9dda333c2448efcaa1b035ca86555b88064982a31c0d728c5552e03c90c4aa5754ac31154f9aa9653e2aa7cf9519de553c68c45eb8be617ac2ae555987ce0f7c1ba55578c4a5556882842aaaa704ec0b442d5844e0b526a8c3f51aa10cde2918336aaa302040ea454986721522157c1f5055d53e6a7c8a22aa9b01242324f95aa9a3e542448fb285ab08ac16a554f890e33faaa6c49509423de2aa5c5c50b72289a8fcc52723f1447e0d0911eaa9319e423255478b5e16ec5aa554582e654a2aa1c22704520a52a9ac2272a691eb630387ad040d55060668026aa7f0cd48e2c417073d0cde19b91c4a3f30cdc8fc53098c0e4c24103553d8806109aa9dc72706e954e67388e770eb638fa2a4c7250e1915062a48540aa6f4efc20e8481042d1dee3bd9340a7c30fe49f045258a4a1d042cd553584520a3a7e1cfa51f8612546855533882e1e22a98ce01056a3912931c3f924c554be1f383df06f554b60af8050aa47171ca91552b8fda0822a94c60726120822a93c403202554969db8788aa4716bc2dd8afaa3ab0cd48ea55218d061ca2a8fc3ed07c60deaa8ec5af0b7630baa8dc6530a555016840940507e55466037812caa2f413c2154a878b76170c543551585ca3c7aa89c6530c8e1ca288cc227045a197c32791188f971f2c8cb4ea99ab20ad475455118c0e100ca87c6230fda082aa86c4092665542e1da8b04a2b71a448ad55098b8616ec61155078b5e2ae2985c60708064c2aa1ec3770e060adca1e550590761892a81c603220d54061da8a1ea9f316f454347ab8f5610aaa76c3b714dd4f5600a93d4a15b42b4831420588120812a74c60b03120832971d2e306ad50462049260a50b0f2422042c1a10640640ff8771016e0b02170c71b25090816807882d10660814170838ea8135044a0454e388224b3aa6bc6e50e95533e342872aa7431c6c9d047b580621ed2010c39100421982a60c07103615166340824aa6e704f41f940fb81f64dcaa0ec0fb28395046a2c941087370e641ea413d873604f23fec3ff0ff952ee69d94b5994604246b4533f801a4cfaa58c1dd042d03f6006800b01f903ee00e801701f50b163d782c49a871c6c92140219a86008407d54a5a81a4d8aa51c6b5052104f609e870aa8f70f441208099051d1c2e385833ea52b101c94a547387a653029e9c19327a54b3e1e692cea8d3231483353e582f2538a9d8c61722c94e8638c8c00a2530acc1a7834322514276367909c8fc705cc3f153298d1a1a4437942cd859a0c92957cbaf075a2eea949ccd119a61244666526789be49362f8941ea31f0a743dc509d8e361db2847c329075e52d282cc3d30881403620583c708790d2680c876d102e1ee41a482b89fd70a7440b87b906864ea209cc3b927e24992054c0a925264e8409c4f75a34e17cc3de4eb7a96207f26d1c3bb0855303611f82d693c705546d9484989724d8a3fec3ad26511ef62ff851709bd02a6054878c827302a43c681391c711d960a581671b451c1e7188e330dd238ba1c8c01f003203ea1c4c6df0d5e1be2197c01d002e03fa09cc13901521e349f24139815202b409c838917ee1e340568bef17ca2ebc2028427108622ac288832e871302a409c878d01524a4c15880ad22f21cd4a03905929a207fc0fe80b9017a051c1c4840529320ca44f189e70e36417c46288cb105a20a43cc839107260d543b180630f7a11ea1c4c99f177644346064139815202b409c8baf17de10042138bf710861444455878d065f445436b87c6827302a43c68619083a02a4056911522f21d0c09c83cb015a1c6c82f88cf1ffe07f41978f7507760d3475b827f184e1acc7f5432fa31e1caa09cd4e927623932054d293015204e41c483f7062602b43838b2f17ca0cbca394707871210441fb83130eca21249c482a5015a041c82f88cf1ffe07f41a88c5b07e61c1c1d88c1b0a1652ec35a85171f991d96152871b20be233c7ff81ff016e316c84e438988220c4ca764139a52602a420883f703ea0c4c30c81fb07120a941f980ad0eca2b5c8e48c0128f6212409c870701a21ff41774765854a535ca6881ff016e540a1c4c31307ee0f1ca7e871d0eea4032054d293255e02a2177c5ff0bf213142b040a981520c7417780ad175e2cbc06b810728d10cbe80793a717f90bbe05483f7063a0bbc5908bbb0e36417c19484070762231446588cf106620a47ff829b24cd0bbe20883f729a207fc05b8c5b0e36417c46288cb201e20a4177840506520ec4419829b211d0bbe59d8409278a306a160c6c505ad0446202924c815352741fb831d03f618640fa8411015a) (q (ReplayFast.packedGroup 6 0x51941f955dd83ce07742ce4007881a001aaedc48d094e33aaaecc0cf09b5053e28d814f256d478e1fa91e2abaf2524932401b81ea006aaeac78d1cf549761fb831324b9574e07a91caaba3556c8089330ab9f05ec6e555cd892a33b2885c3ff2215363606c8d8cab975134446861ca20b441421255c98c3a571e3f4888eab8717fc2b055c1882e186410b917907321102ab9c4092ae556c61e0843cab371fb4abd558188220fca3e2c71f0f8954aea55928d0a7552fe395871b1c69489e19f9226a59b0a7407492cca6df1b142705337883e1e326d6d5b31b5949b614e926ca6470c8c2b152d7864652fa8f1c3c123c5369e1fa8da6a52b1b9c9df50a7883a4c6281bc6190bf13e5619483b10e7a4a52753c41d27b1377e81b92809b4f0cd41e0837694270cd41e0840b073d2526436862492631b9c6bc484f8626429a3d7c78b25ad1e96ada8dcc8cdf377c77f465d8c1e166232acf031d4e0ad46ab464d879e35422f6c69123fd0bfe20b82fe8a633e5424984a9093e3dea273c6150bf1114e242849119e1114601e87a4889f1274680444d9ca6398c2448cac804b181c203952a803710648114013889e11342738013003600949b78c6109062522012c02508a2114c29885ed0c5218bc2fc45ed889e1954ad8453188a2114c01bc62b0c6217e2012c01b089e39b4ac0848512923a1a00dc7af089e113472f8e4f18be122c2f68e528027139c227844d2b36195401b8e4f1ca2395424a8491194e394c0128625111e40643b7801303ce1d6c71d4013889a006c009864d0139009601b844d089e393c273959b0caa395424a8ca71ca20094298864d8246389a012c037089a113c72784e70caa39542488e53092a329c1a080251b4e052c326893103ce38ea012c0250026078c0b3464d8682193432e844d06a21cac72d403789ce566c32a801b266e122424284871ce239f465795c31c8600dc05b812103fe464c84187eb1b5e223c46886250ede0d44298403789ce4cdc243959b0caa39c42428e7d091232bcae18e430036004c6a380372b82464c901809d1b5e373c0dd81330cde223c3128531068253cc9918a128cdf5724a64884f0cdd5706273959b0caa4cdc2438489195e5704738466fa03257243b7866f08b9570e00d801303ce0274ae0c1231c5d4cde273959b0caa113c00d80131cc23994250849d1952398c99b8e3d03ce02740918e28a66f139c22786551cca39b424e8e63089a4cdc32684510cba570439485410eaa1ddc73555c1889e1954732875b1cd140f681e9214ab37139c32a844f089a566c727848d1ca9566e24184991cc95606227844d1cbe120c73654d3829a36b232ac6550c9a1ad29edc4a127b54c8e326865d0e56114422684530bfe158427081430d8a4c069fd81fc98c70f1488f49fd844608943dc49f58812566a4f8c8ab0de125264a48c630bda39ea4dbc31f04760b5a480c7192aed1ebe48095c3089a18ac3188c5f0f5d24062268e508bdb18bc31487ae887f0fd421f4531920202b44db44e78a6227f42f6932313ea139cae0888f29a6188c27f930089cf17b42278e6309ce223c2ff95c689cf14c44fe86250c42139c4f853238a6227f42f6844d2b02394cae4888f0c4a188427f9322ab93420c80c81fd0a6a1dbaac0c5310b7627f2298c5ed2b0227d438c85ed2b0227d4326865d089a1dbc4678fff03fa1ca42988e82ab03113422985fb2b0252a42ad5581889a114cac045ed8b4617b2ae3c44d08a6420c80c81fd0ede050c3878560929318cc63895ca8bdb17b499195c9129207d4ae595c6ab9318344f85323a64617f4ae3c9fd29a718144f845eda9a613fcae385ed2b9627f431095772b92223c2ff908313ea14d40fe55cb8c4e18b43d745ed89fe17b4ae489fd0c6631c2ae4c44d08a61884abb888f0e1e420c0fe81430a6a15844fa55c7ab8e534e22693230bfa27f4a698620ab8f571c4fe86332b85571e27f844d0c4a55dc447870f210640640fe81ff0ee2050c05b86c5257e1c644fa532388a2113499194a709b5571605b908cab87113472f530188a2113422985ff0ab2136426d870f0d8a02dc98055c1a032420c226876f03fa1c3c0a185330abe27d2adfc5f309b1377e791856d1bbd56f60848082ab77015408684a7010d465681d8275232a096a3edc05b005e1f6aadcc6130c7156461899590ab6f011482055b1ab6239f4737848d1cc556d6ada8dc90ad639aaadac5690ace374aad9c5311b4e14bc6d945318a6614c472d55b1ab6239c42488e60ab63128c2458e64ab5f17ec31b55ad8c22145aad5c88f1ff122ce10c863880c3018427588b2ab53016c01681c90111097611086fd071a1914407825cab4f08e456d83b515c9569609b81db0369568e015810f010d48962509224ab43173c469559f8b0e48e284bc5ff212e1582acec14d03a24e1aacdc51301ae543aaccc4030c0e4422acbc0e90541565636790c2aa1f181ca8755938c0e430aac8c3f7211554962099524ab1f03642849510ab1b0ed4214558b8c26103c10b47a58ce61e92a0bc3f91242505a2c8c59124d15626034809c90f300bc043457990f215e245cc69711711a3e347902cab0f0d3c7c75585a4961b9a2d2c5a52701560e2fe8638ab0317ec2ac4fd78bfe15623d2c7a508b93d667028fd7069e3d62abfc1230881050600b8140aafb) (ReplayFast.packedGroup 6 0x8c21983651b6e47144b04db78c9e197c39582271b6d4716846865b0c9e089c36a9672a30708ac11683f72c0d424638d88e49d6f16f4a694e9382aa243a6a5c4cf05a534fe32d864f12ca1b543678e92889b58742264d398bfa4242210ce0f1c9a0d342104d37a1064064a648eb71c0134d6ae986e72229322e04d953498a30b04a3e477b87fe10044c145578cae006486f4421869e516a1b7c36f075e0eb448b436f921e0ecc4cc407f8622582201dc1070022007c210807f00760dbc0698d3d1a760a2c3ad8d4686df01fc114822d238a089c114807f007610841bf836f1a6e34e469e8c8b0ce20d3c01782370ff240ec8bd8e091a8212046a6436f820e004400f80d28077105c6a5807f0842041c32782290022197c1168227003e0dfc1d0839f01a634dc69c8d3d0e520dbc2a8854d1a6a34fc01d87f9207645ec2408d4086df10840838011003e352c0698c510456197c327807f045a08a41cf83f30e5234f469c82271a6e35141b78d35039a155c0f9875f1a8e0a2c69d4557a84224221b7c52d06de155c3998d3f03ae00f43398c8b093e1dec8c14d4b803e0044083842101a6352aa37c93901ae260203fc421020e004400f837f07860f2c069807ea75f58042155339882e42026b3c71b12c101fe327865f0e56352c927871b1ace01fc69d82871915493e38d890e9acf08a469c82271a6e34ec14482871a8e322c334868d00b24eba210c0bf084122eea93842a8843359c99c83cb078e24244b28421249e24cc20188bb080659a2927c417264225d44b685b70c32472c10b83990f0a1e2417d850b2ad238ac716863312f110866b39339078e259420b8107003e25742008421107a403c927896512ba1004b338932a673359c083933912ba51bc20a89330722035c6b5546fa672359c62e81072102389419284351c994ce61138d671c0208a4709865b0c9e08b41bf8413226a0e8499c880721da08d436a8e44a67345ec2408e3c9acf196c32786d5075608a41168d67082e0e826bbc209201e20f4a9e4d67817e0eac11496752cee25d432b801912d243146b38e1708d225b26b3c3ab017e59d4114822d22b224cc6b380d912d9359e1d5822d017e0dfc114967522b2006432b9677218a359c89a817312d224cc4ba860b0e6a081c3f987f10f5242aca37896c9acf24cc083822712ba0e4406b8d771ade359c99c917aacef08b496c5675817e24241d5822d044e59d41de896107ea0dd61b994a906e959d648483bf12c959ce7189671856a37fab37c229045a4712b36c3df073d59ae38c89a8acd3403cb33d3c512d91c363a486150e1a1b8c6e152dfa81a472a7efc50d25bd3dbe12f90f69ebb3f7c7ae874f1edd3f7e3a887571fbd24062dd8900a68f144c2838a2486170c2c9a38304ab235644447530d822a4c343115665815a2a2a9abc45319d507460e881fc913706241d8873d080e226a87ec5a921f908569ab8208802b00540058214acc7058c8105661866a0f141bb565f9c9639043a98e42acbb184c0ce565b88322282b2cc46909f9595e2878624acab05ec2d895288427106407a82129d4f18647535653883258f2808d011221d085630982dd01e20852b28c6772165593e2068317201559369868114802703b4009564b8e8a1d0433056498b624e02a63d4c7001e480ab23d58b2c6a23bab22c5c1077e5672b21c6110f1610443c251d38286474ab20c6130d5558fe8078ff28f0318543c0563d8c2622840098216a0cb420c80c9064ac770efc8d8d1b1270d58e638d83bb248554ae0aa952aa6bf00bc02c935f04b53b161c383831d8958de6f283851bad58d60558047002558ce9f89306ac3706f4b0d563180ea4382b17c055005656f2b16ce791af6043465b562b918a233c8078fff0416225e0fe889703fd58a620e89d2a09f465c8278feeac4f183c8de419d8bfa145431d419383260674aa05025a3aa1d2a009c013204954960099524aadf004cab753e180264f829c2c0132709529600994a4a80b004ca0241a9802606a216ec01305b91b8e00986e2a81b004ca0651db8026476a1f8c01307e14ede00993b6a68f004c9a3532580264c92865c0132195031600980c49ee7004c7b9485180262142330c0130cc1009e0098026ac4b015c0e180828d1f111c34751ed8d1a0164017962504b647b41db8088a3db19a48f687b2ac4b0164334802f100e2034876847f046e0ef404448b180b222c443c56239cca39a43ad8e3cac433a243758e709117043444551ad8a9e1762321d1ad0c85587e0f091a5099212f42bf561dac3a32a42428ca6ac3b127c2498e4eac3700bc02b8088ac3349042cc56178e5a44ec2ad56158cea1b5243cc05910f1584e5b18a3f01b22c02b08c04100d6075c04e4ff78a123fdab07c403286207fab06c3b92ba1156628f85cb0ab1582e2899108ac130a94209960798b60fcab02c4111d49580e1f683e306e5550600980c72a8136966e38ca5037a36928aec00f22b95806422883b0c4157fe2019528abfb15b473155578a26555aafdc3bf2aaa55eaafcc5130c4957de8e9888eabeb0ee421255f38c221e02af8c4170f0d57be30a927cabdb18542cb55eb81aa3842af4c56d1c51578620595e0abaf171caeb55e79c423a6c1728d7aabcb0fdc84f55e3a0ce233c41d957aabc30f0490655dfa0be16bc9395465918a))))) (q (q (q (ReplayFast.packedGroup 6 0xdbca798a0e86df4714327865f0e62278c1dd905f28da415c467894f07fe20ec4df95670752282a1b4c60513450d9e69b883e83b30044011836f03b20d9c2e5816906d2249c2e591c50c9e197c3948db286d307641b783670b960da44b8436783b20dbc1b3893d121208a411689132cf2155c11389752d06258a4bac3ff0852474c82b491392ea0efc1da891292eb08a411696790aaf0f7c2ab49718c9e0044011865f044e05a4a1d490983b20dbc32780110046197c484493d83b20dbc32780110046197c48483671aed155e3a483a086cf07641b7864f0022008c32f890906de0d9c39a893d0aae589a49ec1d906de0da632780110046197c116822702d21ca449e436783b20dbc32780110046197c484836f03b225c41fe836906ce31bc8404971875608b4113842520ae20fc387908303fa050c810967f127b0d9c1bd490d8e1e55a21b4c1d906de193c00880230cbe0da4484c72b02ce4084b3f4369875608b4113874906ce3a4c49e842520ae20fc387908328520dea1b3c3ab07f20d9c1b490212d0624248e4897083b30dbc48683d10756193c32f872b03b247144ba905707fa100c98c894e92eb415ca7983fd08064c6449c41d98b9e183c81081d90aae49f2486c90d06de193c32b86b50b9e193c32f872b110925a61dd83b513292436114836f22320f7c88f9319127a089c46bc42723a641521b7c36f11ae24344b4840307fe4ecc367963724de24ca4b4c6570c9e0064ab689750f9625c4862896d0ba21ad44bc8968921b235c32b864f04560064113890d0f96415caaf906d0e3602dc36282db07f226b44d485d1218a267435a89a312f316cc35984691f65243646b8403121a24f4215883f2032465cb3a876e921b10041ff83fd0cae193c32f822d03ea49bc8e593e10e96260c3958f31277e0bec71a48d787560ed41dd88d7121a0ac44bc4ec5880255b24bcc41f0cae193c114822729460c9404d86b52a85243646b86570c9e08a411394a3121a25744ba896112c61004886953f24de20f40b98933201e4e5a486c31f1aee26b44ca88e524de51bca43893891af235c4bc890c9aef0fe4b3c49798cae193c11482270622528a486c22912ea25844b1953f048e05cc49984030c1635da46bc8d72ada4e4420188db24de239a482c4032ad9235e32b864f0452089c18c94a286df0dbc7498979120a0eec48783f9121259f49c8840111ae492c48648c7853a1b844639066920b25e41b78e931d8a493c1fc8909120a58cc46b4ec5aa2e1dba4bcc36f083a3a4c32d86570cbe0efc9de897907f226b476288e524964a54ac29173134626043a583990dc2391a762c5b7277a10ac42188611346267428586b308d20204257497986de0efc749841f0cae0064011865f044e0fec482842b107e420c80c81fd0ede050c387837912f20c941e1874b036a4efc17d9092920b107432d86570032197c94a958522e6472c862874b0732389471e8e47022e047c08d8d3d1c7e4844652436f804600640d8841f1d8a24141d5966f06dd241648288d10ede315c92784032ba253c44d64905908e1fac99881fd120a052c49c4ec59d8a07f40a1919d0e1e1dbc46888470856008c00c81b104520eaca9f9679127a0fe41df967c9d8b008c00c81b1083e08a43f588d10ee24fc41d5953f2cf20fe4762519d844e0de48ce83ab2d02100c4999683aa2e419ab40d67d084a20fc80c96812ba255b44995681a0ce25d2b3fd1c5124e516a8cec22d044e4672b3ed56d121159ee308801f27b13dbe1e18f6ea3a71c3c41f91d306f134e628a8d38acf308b41138374acef184c10b5119845a089c88c56758e1e089c937894f18ae058c1e28378ace314548aa566b8e3216a492152958cb6195c9259294acd3181c10a511986e6058c88c5667a15e559a4bcceab07a20f0c1d582272cd237fc215883f21064064b3381ff0ee20ad44b189790b8e0ffc883860512d959a675583d107860eac215883f21064064b3382271bfe050c32d864f029a59a4b3586d51c6159ae15a81feacd3195c32f896312e240843a589750e7a38dab33c227121207fcb388770ac6f1b3c4b1561d8022007c06988e7290a258a762c6cf1d893526b398d491a7759c469d4db787fe100449e8db7130553eea7883d729f5585630391109d2707d474950fd831243f2a69c88f1132420c42384250802534c4c043a9882a08a411681ad075158263028620ac0f16ec31041298c0e1094aaf883d108a02dc807883b0416188c06a84ff025124f620183ff127918d630785cb0c69580630385c70c41567682f89acaad3050c81055358e7a3792a93c5c12b3936de114822b083236daa69d2651219526e2de86209d2710748404927a9363a4c493549b829a052c4d4547d856620ca773c5890bb522fe21288bf0ecd3ae62868503140d0dbe1b78eb89d8b259448483b312c53ae64ca89b90772244a6eccee71d7258dc6ec4eb9871a3b1475c4ee79dce3b146f254638c0e518a161c29d05850d9620883649e631c6c4ca4d678a7e134a62bc71b12710d961b286cf1d5608ac00c8023045a359c1e7920107ea24244b183f303ea24cc0d78c569acf3aac115822d2c0e10cc327865f0e56359c7984eab8cae193c35a949a9ab7356c15a8eaaa38b1c6cb354db781ea0c121b2cc5b21020d9432d949b2c2a38c21b2c3f50022) (ReplayFast.packedGroup 6 0x36d48ad8e9f26ee1fe4400903b08fe096443c82df020e3a8c21b82cd1d2a1bbc041515b805a43f6341854d08c942a61438e36905f0d347068e370c820a1c65b464180e63a3c1268e3700b212542538e6b1cf21904006800b009246dc6a690a90ff240ec12c82df2412579a320c4cb1d2a190415a84cd1a9919062658e9500e63a3c6da8039005a31bc23d87f92076096416f86410dd23a6a320c6a30dce11e432485811c690d3613d8e3683171bbc73c402d9c6e1904725834d00e63a3c71b86411c96404c742818b196e36d4016866921fa388402c91e7105e1ecc3d8817321da40ec0f5823704b60d041bf83d5086e3a8a87ece370c8209bc72550138d1a073a320c07320263a3a1a6c27b1c19073e1378e2080c3046c73c80611af5062e0c58e8483974354710418b9c6e01cc7988e8e810b0c0c9b34083899a39e2039ce37039636d4039808521fa39e46bd810d005a0154144827f04e6392c7068e21039e0d3404187b3031643b46e9823721ce1904735888b891e222a87ec4cd051235347258033051632dc0e7827f21623832042c08503970a2c65b40859d0a01cc6bd8db500fa015401681cb051209fc72581f31c1a0d348588e792c5a129404287b321da08dc511866d21fa049a858cd7b00aa13346a695bd0f6643b4854c235216101ce85480731c42225489450a9a15244a6706912584fe38da854cdb52152388488fc2731c6d42a6854920b1cd542a671b828b196e19e463788051cf2047c2668d4d2152447c2498e8509963a5411a87f9207648bc16f851701fe189c0068e34a23f000485850a9839222c61448e4a912b38dc1458cb7005e19e4005807100ea374c73584c71d0a468c8b884651b6a3a7c29681bd02661ffa402ce3711623a3c1458cb70512392c402848f094a39ac74288952352468c2c385651d3636d48ad8dd2900b22c47478e37051632dc1448e4b039e00bc02c80890f6643b490a8e9f100a40ac6da480591623a3c71b82891c960a2c65b802f00b2073c04487b104ea1ecc876834d046e190433688051d2a0b7c8cf8e6b18e613a485441cf839e072474291a31b6922c64588d4d09aa1bbc74a48b181aa447c65b84a7021e1bb4458511f9c6e0a1c725875f1d0a44668b191058eb63a7a01ac0a1006943f626a8e94a163132c74a50a9a3ae3a6a847c07122e940e68589212a0271d7c7424f31850e1d7c7254e59877a1c6c91f909c9c6b119470fc4c9097a11622eac5f9243e189c2ea459f8062127c2cf4e0b801e002c0da4d778c66176a69bc31f253534d618a82a52479282e30a8a0a838320f441f900f21063fcc0e081fc921314244844c6b8c3258a262cc40721f91f160aa87c498af07d4a5c44538926114a507c49927b5282e0d094fe8c6b17ec31a4a078b96589a2acc5fb0ab10186246806087e30fa41f849e38da2483a4dfc405207126ce15a9128935b088495949a9880a4fca4d1d1212815151e1db8546933b1864a9b477f8cea1dfa4cac407211d263e30a964b0f09262e0408c4893131e348894013a2e6004c8e549838a46156a4c0d1050c4125e604d812e92eb0ec495a497198b610be115822d2b010e4606782d687174ef44cc42f985f2080c1148e2305be196c32b8019003e1b9c0828e9d05ca35f217cc2df0cb6195c3738e9d0dc244544a542d5845631c411683f3044e0fd44b1898108621082011c3fd0836107420b89851306008cac683b5108a1f2c41d898b248a26447fc89888047260c49b8019004606e44c78205831237520d7c2f91d3a089c17c8e0b04520f7c11581af081e1034217836505a625a415882d5072213542678d791cb239d4af590a90a22238a0d7c2f907be1de474d8417083a106c1138e0b0452387c1fe81af1c8e0e144dc9679073e08720d7c78d075608a470f8019004607644c2894313720e2c1c68dd1040a06bc46283d112db417c10e42f98efa0be24b4c22b044e033c16942f99c72196c32b82f90dcd00d601a9125059d1d964cc801100461d9448b4963a3060d924a7c65b0cae34d249ec3ad10fd235605f88d512da144c1ff8605221124e618882d2924f100c3039599084e042c809491392ae443c503490f98b2314c1728c6a82271424089490981b63ff246ac0bf12c51cc630887868e5326e420289848aaf035c45d43a98a0e56621cfd48306a6415210ec21d13310dbe6bb967907ea25921b4c5ad270108760ec89b306de107c1cf8969132a08741ff958d107e2114a4190191076050cab3959d0c320ea42ab890f0b8e0da488345578cae066c2e681ef08fa49f21d4c51f0c9e197c39583d50b9a469a1cfc36f0a5a07644d98557073e0ea41e5924e87530dbc29681d91366155c3948731083e089c0dd85c707523a4c4d683fb2702223ca69831105810e7e1b7852d03b226cc2ab87290e621054114822d22b20e7c48781ad0b8e26b4aaa93808e6308a411683ab077e4564927472986de14b40ec89b30aae315c201821d07561d74aa2966e843b07644d9836f0a5a155c62b86070806235410e96692abe520c8a588bb0266171c02e94268aaf235410e945b0ede231446788d1201e20ec42395672b1a26b44ca83a91272100c303960104163fcc02e81332c550dbe0ec91c506de26cc4d4876f119e234441d88472ace581cac689ad0c0e26541d4893886df008c008816f03b2)) (q (ReplayFast.packedGroup 6 0x25949c888e88397181ca3b41c58a2656520d7c3f923a900ee2ca88410855008e2af84cd226d008601d83110046072c01081d90f1900860e581c5003e261401089e513ea3a9c4a14021839607144c2865b0cae193c32f81af03ca59ec4a1802101ae24c20f2c1e51309095e40185f8835f072c4c281af03cb1b844eb40238076072c0e2802303b2196c32b89d70622261437386e11d39008e054851300460c444c289f51286445432d86570dcd008e1138e0f18e208a471186570c9e197c11682f90046420415e93e10596353c10e8e97046a10841cf87f907560ffc81d842b04ae210c346869124fd073e20d87308077072c0e28011003e034c01d878d03b24e444b2403b839e076401d41cf8c9e196c36a89650d9e02fc6af403b8c9e196c36a80a900763a5c6a786cf11aa25920e5c1cb07ee0fd421a84310c9e196c36a82271d2e1b3c2108960839710bc32d864f039631a418e86d4839707d40e586cf063a24ca0e5c317082207140e5865f0c9e196c10186570042035c629842e8397072c4c885130c0e565418e895c83971e2c16a41c5838a073c47484310395073e0e283ab039e0ffc200840311ce238c46d91cb22ea186417d83991b85073e21188451076076447e8ff911e1071611381c511d2073cb3c88e503ca0d9c21341e588063a4c46d41cf838a073c47086cf0c9e196c36a88e903b21e3474b41cf838a23a4113831107f2238c4728367221907160e284350397196c327831d0daa23843678c69085d07160e283f524b1071632d864f063a1b5447086cf0c9e197c39590911fd9063e11f90a28317071c0e18cac824709149c24073852e010c1484061826601743c7405580ba02843e1402d80e63a3c0168e5d00aa128465b81c50316392c02a802d1cba01cc74784991cf2121c7358061094232dc037849d1d0a38dc86a81231c42464c6da911b0ff240ec8ff82cc831701cc747802d1cba015425090a9196d01860398e8f0d1a072a02ac0731d1e00b472e8061196e00c490d8e37100e1ecc0308cb7005a39740398e8f0cce015474287590ebe3a7c7258ea3202610dc0c592250c8606ec6da836d04de0f548f58e20831701640e740558f6600b472e8061196e00c475180550376022402c805700b638846e992231cd501563d9802d1cba018465b803100e63a3c35781e51cd6015474d86ed1cf218cc2ed85871ba6015c0c5808680ab00b472e8061196e00c40398e8f235235ec02a95bb010e063c73c41e590ae1ecc0168e5d00c232dc018805b08e211cc04385650a16176c3198e7880c338dc03082711c41018603081c59c1a09f471b406180e63a3c71b80611cd6071440382871e62392c742918b059907160168e5d007a01cc90d8e8e80c338dc0168e5d007a01cc7478667050e392c030885710b643b44078237076245ea030ce3700e63a3c0e2812300c1071645c856500e63a3c71b802d1cba3cc474282871c9600f40e2921b100d07160398e8f22f6462c1bf8dd30107077ca634073810601cc72582891c6d01ce894802d1cba0714039911f1c4201640168e5d038a1ed46da803126823a140168e5d0ce6079411b921506823a7c82285510e5d079640090ef242507160168e5d0062122424f849b1cd63a1473c869d21ce374c8228e9f242a200423f8ea32c4a063e319818b820e145a039d0390f6500b60398e8f005a020e65b828b1c6d00b60168e0d00e64494747402d805a01cc74791a31d0a020c73592191c42485c6e981c503162254874418b805e062c8588e78831700b40398e8f010639ac90c8e211c6e01648158e9f005e468c74284a501121ecc87692151161020e0418e2100e6447c7474083805a01cc74791a31d0a124c0178679009a31bc26386971ba6020c73c84cd099612f46a684651d2a15543368235056a00043fc935f0fb606ec81d837f020e04249178d7b05be0844a0e4083805e00b40398e8f23463a1426386971ba6222c6bd8071100901ce016902b1d3e1d6c016902b1d3e01cc70686870a9e020a039ce4b00e638841378e3680e7392c016902b1d3e020c71b8287196e0164346818f005a013463781e50a9e19fc74a818b00e6133425e84c9027604dc6a685d51ba608d40008e6b232a1fe20c7c02d18de38dc1438cb7095212542538e851cd639e40f2854f00e604ec25e84c90ba9020e3ac8e8480e70134164402d8106392c0398e8f220a063c73580831c9600b40398e8f1b6a458c2a68cb70d0e1254ad493611c19063e0418e4b005a01cc747818f1c1a1a1c2a69104859b567c6e9418f805a020c72580731d1e063c88c8cb6831f063c0418e4b00e63a3c86a8e210c8247b20c7c0831c9600b471b80731d1e36d4345868d0d1239ac7108e9b04d6488c03d827105ee38346e98565196e42ec88d8057037a04cc1bf818e810738dc0398e8f202638dc0e78db5069a383441790a9196e0164041800d001601246a682cd1d3e4ddc3fc8801207611fc12c8879235e0b7c08380ff1af50b3604180491a9a0d34706882f215232dc02c802d1b6a31bc16695a32c3639e4b0f8dd2859b00b42a680731d1e36d401c87b321da11ec11a82b122d23a52041c34d1c1a20bc8548cb7005a020c6a682cd21fa3a7a166c0591b6a00b49bb880108fe21e4ad181071cf247f47514083869a38340398e8f105e42a465b80591c6e) (q (ReplayFast.packedGroup 6 0x183c359841d1276429c4b085c912311ca6225844711c112b630887290bfa12b42d185b30c6e13fc28a885f0f8623cc47c90a7122e23723e1c4ad0e5216fc49a88630c2217f425685a30c6e145449a87290b661f0c27f885f14161ed449f88d9907e563242fc7290b92168c49b8969124a23644b687b510be20fc9908907ab1a2452431c951130a28023e1c953140a261447c44ad8c2224d43e184ad10c51f0e49a89070c2212b43e149358e521acc308841d127624d24b0c445088e3ecc48f8f7892bb43fc35a494f8c22111422386331eee247c7d34943888e1124281898f09f242d442e493ba39646a44ce4935888a111c7278e65123f43fc8a7490786d61ca43088951095a218c2e58953129a112c224898f0c1240a442e47c3923e172c48b87c31409218e39486b30bfa1114223863709fe14542558863108e217c998895d077e249242fc8dd12c2241a256c91f0e521acc2fe8445088e174431b84ff0a2a12ac42f9083203212b43b8905f0ede419c0ff86c512761c3c49a80b702c64f9a256c72912ba12b4479491f86d6254448b8a00807700ecaa84729921a1ca441f894f26fe247a394c943128e184c45985a313221ca42e589f70cbe18244f749918c2622cc4a7c5a3129d250e48685a31286247c4a7c5d1129d243630888b38bfa22cc31b47b5a032420c0fe890d0edd12b61b58a01095a28143da870f0e36598c4d2498f888a111c3598503095525762018445088e1acc28184ab273a218a49bc5bf12b9209610e802708c2156a221c60b03124e6422185708f87249449b894c895b111422584470892100c30587c3104a40a440988610fc21fbc25681ff0212082a4c2c50512d91ca639489f292e346a42ce493f927e25b44de4961837617244b0496d880622c24b4c5b30b9224b24b2c59912c71a9c8ab4961820e11142238081195a394c4a48e628e531ca448f495d8b9224a2458c0d91161255e32f9228929f0dac4f9494b9ca639f48cf8e6292930114037809c9287168c394893713e6172c4fb49378c161b8c221955a92671acc25549318d8a26da48bc403089611243068823108a109a489c1ad0e924ec247ec71f2a5523c6841901903fa07fc3b7877111d3050c05b88e78e1e1b149f348e5866a0f1496c48e3876a1f2a470c65f10ee15c2394c729251a4e1a46dc5fd23411ca6222844b0e51235643785389163111c224860d21ba082a44ac8472a791fde22584490bca1fdc104485b8896112430585b7102621dc37142e3a0520b8a41ac44b089240a441e88c5266220be3ae876e900b1d242ce47c3889611242f287f70fd6082c08581fe8f6b100c82a477b8f1649123b2c60d01b248ec412436b888a112c38c836b232d1cc6201876f0ea21092386c60b0e191ca638c85368e1b111422584490e32495c41a46e38896111c0bd85708d5f185c93e469387ea22da345c38d26bd1a26116821a8ccf0eeca7d466181b2081c3f6926a8cbf112422588128cb7104c8df4657876a0edc1d88ace88b7019c242869322de116a327c3112479190e30981a9042d16f69c385bd129119062b585671bcd1756b328bf68aa327c446644c79bce37bc2b38dea88f711ec0a5815515dd11ee568814d17e50046008898e802700440094473802258d200ac011002910c6008870c832700440c9442f8022592a210c0112ca50e7e008963c87170044b23436f80224b7a1b3c0112a810d960089524869b0044ab742f780225292162c011058906a600881a885bb004416e42b580221b8a116c011281908ae00893b6845300449a6422780224c9210ec0112195031600880c483cb004433040278022009a0ecc06322fd00662e186050a025722008c019045a00440ec8019294107660ec821d122e0e2c00c822b044e079482d94a7200d087600c821d12d20fe43b2421d8032196c327822712ca1b5436796732119004600881d9044e08a405b81ff0fd6234482f876f232e087438789db07a2523a114c019044e0bdc1e8836f191634ec9fe88e880230ad400889e51286181c11483d105ef266400c864f0cbe52fa114c9e50032089c64588e9139e143c2e193110c4a2594160888e8023004400c86570c9e08a411394a307a20eac212883f203225b215ac0110032195c32782290cbe089ca5183ab07960f4415a90a70e9600b417b89c713860be62d7950285ef109441f90190e7a567215ac6570cbe26e485389df0e961cf4016422d86ca0fdc4b84011845a004200fc5fb0bb1004600c82f700220ffc6db961c802300641b282f90022007c4b289b9080e250cae982b501a6521217cc77b0e510bde00c8c5b267200641b28eab07860fea15ac0190cb6193c0088227003e574c47080d30daa3522116c2b500320ff432b864f0cbe08b462d93e1297e087215ac01907fa258a010c11b239500660108323003109be808910c803309bc4eb80210cb6195c00c89432ba61b9c4c286e1063e34fa00cc2b500310b5636782bc8033080c13789d70cb6195c00c801f0dce26140829034859b141cac942c98a0e03a4a8842b586320082137c1d9056a0764010826f12ae100c213883d201e244c18c899084df07641648021080609bc4a583150c0a141caca8932859720ec7fc42c9884e211441d8ff91296566475c89ec857b141c80e42b580421e344a7426f8802100c49b41e583b2) (ReplayFast.packedGroup 6 0x14e40b8841d10bd197e353885a889710bc470417182e20dac411817106d6112c224892923c117962f2836b0896112432f91e10c06181441a938b140920d61b5844b0892197c49691e08cbf17940b8836b0cbe4e2c411c5c3128d197e32f836b0b8627da32fc5af06d517961b585e50c0a197cad545e58a720dac2e389248a730dac225844923c214e4312889310c221741b5860513dd14e61b586050a1a27ba0b8c36b0a720dac303844b089220d42f288230cbe1fac467888f0ede188c0b8836b0a1a27ca41ac44908960dac3038823119e20d4437870f0edd20d61b58607028620d2437c44908960dac3038823119e4a0c1b586070892112c2f287eb03fe02dc2d185eb0cbe223c31184ff21f1218e370904c90bf4c6447c485ba18a120403ac075212520d6225844910c51fde0c4860b04291f9e20b87430f111ca6201955e895b183407488ba888b0ca41d8929e86d70dac223844513ce1ca40fa8619083a12b450a88eb263224bc9de89b5292220b43c696830f0a1e1c889897b0e6a1d144e4941707fe0c9caaf906d072602dc36281732776424c8d48f4a8e634efc28f861911aa424a256c36b141212b4394c36b12b228243068449089640a4462883d06d611144f3883526621cc4475885f142915e6370840925b511161b58445142a1ca4497885b12b22824256c609095a15e2394c36b088a285439487e713911ca61b58445142a510c4ac860b06d6112c2249029118a15e40b987290e6a217c2d989fa8e530dacaf0905f136915e6224844b205223142bc87290e9e1dba3f3c73d0fce256430581890af11f9e1b59175141205cc30485798896111c2248578888b0dac2228a110fce24bc50589c92716256420385cd08961124504860d20521fdc3f088c502e607f482f8143136a0f3c0f647e786d6112c224886f0e3626d405688ff0fce231485a9029141218541b58447089218344ac801b239624fc4c947e786d621bc38d89b50fce07fc05b80ad11fe1dc43629067136e25ea3f3c36b0fce21844fd8a090b92263a437d44b10dd21fe0a583bd10fd21be1b58615088e112493289b5015a23fc3b788c5216a21bc4ac801b2396264c504893f81aa1b8427c850313f521be1b5876f118a1124225886e888b1c641b584450896465c46582d10a6e16fc4fd493781324f4c04980268437185c113821a926b424c3578075016608b407f48f98b8e23e2009c41d002524b630389298c0a253248bc603038924561d6903091f316ec49448f38e1e369a475c36b07560ed41dd83bf139226d4a30892e91c3185428f841d044e4efc10d88d5a3521682458d505119d21ee20e8749257921de39a945490df40a43068a088a73181c29c48698a0e18723e1c0f101da009a386c2dd22e91b8e1dd95568adf03c498b4539889611248f04505acce417a27ac0450cfd12b60b9917486d714141b5853913ee16fc29c84ad0a0a111422588d509e912b6256850506d605340aa892d25ba26ba27ac4f50a720dac25691030dae1c344348a05088e112427c860d01aa472c4a944f58a720dac25691030dae1c3422584470892204c43484f5140914e629c856f0c161b8c256456f8b52141229cc5050ade251c2d485388adf141438684ad0b4e15bc29cc4ad11de035428284470e1a1124ac5817326fa111422596430e6a15d443b886f0a7205340aa892525ba26922b7d1032c861b5c39a856f12991c3627f88db09591b8eb21873510bd12b628284ad06d627844e885a70e1a25148ba81730dc61ca2386c50506d612b44f089d10b4e1c32371c60913b1141625687c313b212b43e1836b13c2274422584470892182428288eb0a0621ec48c85b50dc625148ba91cb02e6035498e487b8f8612b44ee886b8c221d962e885152b5d141625687c313a214144358765128921ae25687c313a214141b589e10c12112c223844922ea472c0b980d509ee21ac85585b30ae11b8e1b584ad0f86278430589d10b6a1b8c43d8861131e27623e1c7c30bf60dac22584470892184488196430f161b5c39a863b0c7213fc2d185d1116223cc470860d09ea204c43448f3925a182c42f48e18f1617ec308863b0c72168c458836b10b62812458d1030dae0dac45889f712a623bc06a8943140922c627f96430e6a440c36b88b10adf112c22384490c1213d498d856e9163590c39a894d0896111cac581730aea21ec43089ef09fe217242fc44b088e255a3e1d6430e6a10443e192dd135627cc1b58a0d0896111c39685b30e36217c4a8860b12ad217e1b58a0d13e616cc3088447127649bc7da89c113960ec47a347c38f1618441b585d92b05132628a90bc86d713243e1885f0992172c1b589510992172c2e789290f86111cb21878b222616242c289c102f237221b5c4c90b460daa42fd58b0b12590a42ec445088e24ca3e1c7c3095a274428189d88f8712b44ec84ad0f86251426489d1083a24ec8ba858922f21acc4a747c3895a13242d185cf12322744307860d088e11244c7885d201e42d488884f513761b5ca4b47658896111c2248764899312b426487c310be25123e1c4ad09921f0a42fc5fd099212b44e8860f0c6e13fc359885f0b9216fc48c89dd141626ec203851513b222c447548dd89720792264c78b0991218e8e781fc8993183c2228e5f0c72132431e485f888a111c4a547c393a2)))) (q (q (ReplayFast.packedGroup 6 0x45d4890898f159226d457b8ad51fee26e64478899299255924c7c513131e217a4b6c913013e072c0fa8619083a45d48e5912101aa25b428989b9137a26d409c89bb17f526f6289896913773fdc44788931132420c3e48847022a10ac0e481fc937330ac9c88ff71716223c841926517da26d6a2f9061036926be11593be933b2f445fd840129e1255e9de8bec9227027c489809f133a255c4d7898f8c0a2bda4abc09f12ae0fdc189898f2116223c7fb4957813e144c4b486051fee071444795072106430c2de957703fa1b145ce870f028625ec4ab49af8a264e443119591157126ae5ce9313188126764b6899d159126964589196933b027c2898af70c0a3fe406d86e1218622ec446888f0d8a2bec85a908309f607fc4ccc4b3132302dc3de496d92da26424c9c45501021acc2584991813e263c30285091fee16f4446888f216a420c80c926503fe1dc442d86e117fe02dc36280db130b1ef425984fa92db027c4c78ff7111e420c80c81ff270e07f43b78771016e050c38786c512da26145ea496d813e3fdc44790190ede1dc4362870f210607f40a181ff016e4f9c4b6498f813e144cabd91c9111e3104841901903fe07f43b78771016e050c38786c5130b1ef44bdc5db0bd525b604f89690c0a142448480db1fee223437090c3216a1b1427d84b312ad25a69c88b9892c3171c1de8d4292b34fac8124957813e2e647fb888f210607fc9c380b70f7a2e724a9d01911e7417c5fd41cb813e23cc0e58aff18662d640568c03080657d44a8c83d201e4f1462241cb91e6027c4a886070396100cb05492d87664f720e5c09f11e6072c4a8860715d224b45c585130c462234447900f2106444460590c30d8a49940ff938717da02dc61790610bee1ef2496cae90c0e24b24a8cb43128e2a9a4a7c60516a125361ff8b38928f144cafd41cb928e027c0e5894492973fdc61541cbab1e072c5e84947813e2d0c58f910d108a20ec7fb8b50928b27d45e14927924e583a496c0bf262a583c2e28c2491e723cc4964943815a300c38d8ba10d9e0c5c864492d813e244e57f80ad277a300a479c09f11e624b4303891307ee0c4c28989210c45244e3038913062e181c0e285130c462234447900f210644449328b8124022dd249fd5230bae38b2496c09f11e62a9c289957b2c9e223c3f48b2c9243422c44748f3813e24b4490860713ea144c311888d111e403c8419019222207f4932876f1772050c4798bac925b4e4458783f7063a24b2497c33524f524b6553841108724ef41e68b2c9253097c17f80d52865249630389f5038a2d9a490c9f515912466a3185132b35244e0e28ab8920f071458748ffab8e580242dd05f175917062e08719247e465a3dfc4192cb6085c0c8822c86d719f4772409f86d628ec42d8a81013e28a420e81f511fe1efc52648ff86d628ec42d88ff150123ae007852a8f8f14343e3437587f208ec19a837490b7216c88186d7120e29342fe88eb2341241e943885b90b62a5c3028a8e90b70dac51d81f510b62a044838a4d083a027c51487bf922629741df93bd14d641844908a77064e56341ff883d107e41b4aaf883321061b1c05182a303fa1efc01980c29227100488694f120d6415441f8a6b0d8a1c3c84181fd03fe050c05b93e6920f0dac51d88ff813e28a447cc3bf2d05216e42d8a97250e216c54b8a4d0bfa23de88191a10dae23ae27f904c91c30efc4c048bba32e42bcb03485f8802442242dc85b149a2a3c42f8ff90a0e29ac44790c32106406436281fd03fe1dbc0a180b70e1e4f9a42fca8f1047571c7fc45e58a0e56521b5c36b0bca2a5c42f8a81151e100ca17882308060ac447b820b0412037c07285392901217e411878b10be495452e485f9046217c51488bb0fde420c80c81fd03fe49943b78771028602dc4738a6a90bf1e2ca3988228bcb208c15888f70bca2a04201942f1fe6082c547805d1ff2037c29c888e8bcb217c52e882307ee0c4c845888f0bca188a46ac05d01ba14e245dd10f151d14e6841853890df403c417485f951e2176204850701d2543a417c83d111a2314212882f0c41216e36785e52185208e5268823120a2a02411c823149920d638791a69047208c54b91030dae2a3c82685031511208e83388cf10763fe454746a7820235f22f2c50d151114e60b881fd03fe04cc019920686d71834547432d8d66140c7f8409f8c3240fc53b91cb22ea0ffc1da819100e20dac04f8a5d01ee0dbcac6883f20321f2c549821d2abe02dc1ff83b50f9640c43b88a930e1e1b14108c461257d083ea2b93bb1241027e1b58211033201c410782df01fe5274a22809f2b1a20f40b883ff076a20fc80c87cb20621dc482f8a930e1e1c5c38886c514d6058c9f383d1149a384c69e86cb053a0304419832d13590dae1da81910f860dac818870f0e3609445fd44478d42466a1b5c07103221f0c076844706d6563441f83b520320ffcaaf919720da40c482f870f0bca14e41288c028bcb09445ff45398d8a02dc2e88d3888931acc7f84447876a55521b5c6050c42581c31185a30b8613fc61d821d0bfe0d9c23090d682e30dac29c85af0b8627dc29c85a302e21a9c489836b0b8e10742f284470892208c3028835219e188c06a8899222e211c4838918906b0dac283882386d614e42e38171083a4c6449246a786d6) (q (ReplayFast.packedGroup 6 0xd76362904885ef0bdc20f835c86a31c6c38c8bfe85ef027c1ae835105ee2d642018951084d0d4617b835d013e0d44489840312550d4617b835d013e00ec28987cd2b3225345a88ff7111e22648419019108e07f43b7842b02861c3c1a88b2d07f2598217bc2f70f1a53aa489c9272ada2c3a3e6c09f0a2641ac82a842722121b14387883f108a1814841883b2bf2520c0ff85a3028614cc05b87cc85ef0bdc1ae809f17b21004056949918050bde1ae809f125e0bdc9cd48eb8802244a17bc2f706ba027c492840111d50bde1fc81f50076107430c9175239606443c69179222a3fd435082f707a208ec4ac815f2c0524be4ab8427107a403c422883b1fee2d44a318bd0924b31b45d648eb884e582c41f860512a51f367ba8c40853f0a7c4d6435d86ba1f3404f88eb128602b460183f70626422c82f88a9119e3ffc0ff80b7109e1b1461f851112f923ae475892492574e445874925813e25a47fb9313111e406482f964f16e9241e303894e8c9b0c4c32648eb87ee427c01d484d8f3a20da3e6c35d1866027c3c687cd1866027c289884d1686181c311888f2032417c4ce8bec909b21345f6905f119e20ec4a5484d854a0fe420c81f527d644548bc91d529ad1fb67fb87ed274d1f365c581c50f431814615463f91960ca496a435d80760d7431f809f0f424e445d0809f015a300c38d8b5917b2035c82f88c51196233c4148fff03fe02dcab883f717b2307c4d4832907620a6c1aa822f0f570c7416947a1813e1e84492894f120d1e860dd809f07ee1e8404f85130db63fec05b8b1f16a218147fb86e1057a22ec44686c516aa42d44c247a18f420f24289860713ea188c4479019125e216a3d0c5130c0e27d445d8623131a2ee44478407004a420c80c950f030a060482f88968db726f458f80db16a11a3642693068c7f027c207863f015a2f646018619239631149ec94450a161b8405994f3203a311c36287bc8c7f103c01d861923964f64a2280b30c7e0fdc0fd840f239618649ec944501660c7431fc09f12d218147fb888f20321dc445d86c50f7a26aa1aec09f18662f0c4a2851316861e348bc91150dae4074362835d18564d8c06d86bf13223fea1aecc2f2a3a269209cc0d70d4d00ee01d863f013e04e41ae8aa70806109c41e900f278a2bda1aec35d27222ae21aec1f506ba0ffc570906118da2b521aec42720d6415441f86c50e1e420c0ff81fd016e050ca4c93e715a904e604f8ac9221a20fc8418139260e2ae209ccaf701b6443441f90190ede1c3c3b886c5210607f40a181ff017202dc42188ab0f9220f4813840112561b6c370850b05d61be408a868d00b24f9c56a87a10e2500ee09c863f013e00ec3d581cb961e100c213883d201e4f145cc403b839604e401d863f013e0d743d5d00126fd0d765cc83bf0856210c3e4965b01aa23aa09cc63f0076027c09c835d054a1eac20189d1077e06bc62d8c5d16960a1c4c547ab813e109c41f9083203207fc0fe876f0ee202dc0a1870f0d8a4f9c4e4435d877e106c152841f0f561b141888e2518b60d741ea47ab929a41aa09cc2a5013e07d44e383ff0f5606bca7e864f0dae035409c87cd17e91eae1df8c190856142c42187c910c222ac60980810d6617243d584af09e61be24e3c1f5054a027c18889c7035e2726213884310c220fc80c908320d6415447986c50e1e53c40ff81fd1392142c05b8143257e2fd422a80810d664d2a4e3c3bf084e20fc20f908b07f241d24a6c403129926761fc8311211523ae3d58b92807700ec04f88eb27222d9a475c03b0c7e027c88688430f9225a406d87ab200a2e4a3d5c081295900ee31f81cb013e00ec3d58bd120662c7a3d5c09f0076443442187c90f5609bc37089c68f5730dc5a8899d010252ba01dc09f11d62f2c5e8850b01020efc2e487ab224e00ea4cec5110a1630da475d10d107e420c0ff80b7080241ac362841d0c2617f4475941f09bd23ae04f910d107e420c0fe814303fe02dc42187c908024154387906b0d8a13fc9f3840129e226745fa80db286905c6475846480c305c4030405582e2015244bc171112d09760b8825c8f2b05c43ca471382e21c4a3d0c1710f4126b60b889ac8f2f05c43cb400982e200223c7c1710f1d20de0b88836913b05c444e464582e219124dac17120591e760b8879c8f2705c43c949578806100458f463f92ae072c57485fd22061e2c8d086d709fe413431f8ab892af255c0e589cf1369275e1e3871d07c244d24e8d3bd1659273e206878b24aa027c9de9391259e2dd24e4d265270e2ffa4dac1cb136a440c36b878b013e271c4de86a6938f2c7c5a58b5101b61f324dac5fd03ea184c20788ef2b1651149ec80b327aa1e2c31c85d90bfa440cb2187470bf2150c2a091810a7e4afa3e6c5110f99255e4da89569383101c0bc814d2ae9255e04f9391171627041528b4312ae309404085110d6630ac06c907f195635c4a128cab1ce20a2c82d49c19686027c5e180d7081230940408511246a183461549b58396027c0fa8613138210649c88b8b2c8226d410b49c38d8a421a4dac9b512ad270604f8bc31856036c28586e1184a1f3604086b30f9926f606b80d917a126ee33a895c931f397c3198e5292db1b848a041cb839602a404f491387fe2ee20e5c913039607d404f896d15d24e4455c8619083a) (ReplayFast.packedGroup 6 0x190e20586928b571054321414f8b56053a327c2a50c9d39ae2098f6e9aa30c4c6a849bf883a26fa10ac4030429097634a825c8fff1a5c8ca403980721ffa470c5c711c139760a595749c97181458d4e378fa60022710c6050c0e2cfa707c37b0d8a4e3245ec5c7077e22f2706c9091711089e11382169bdf031482d4de7876a2afa6e9ce3f0dda391a6bec615292e1d246be4731835a1d243984dbb8d3a165a6dbc8811fb536d630388ba8f5b03540b987ac9b5b102cad84ae193ca0c74570861b1fbe145c715485990b248ba6d0c5ff08be156a23ac69708e90c369b1830c8b4318543ba85a09afb0c0c1d24d7b8e322caa402c1a1100935a6a1e95e08bcf19d4a6a45838bce160a6afc5e90bce16626a6c615292d34fea238fd69a77580c82d4cb78a3e34e465b809c9a730114020855a996f01ac037927c99370a5c645d0ff13cd31be86a92410749279e14b89e7051d317614b9231051d311eb0b855c9877420c0ff4ae195c2186c28b4ae9899a0b5a570c9e5063a144c7154ad9a42e165a566c98d14a52a5e0db8c9b194a073465645f18bce17c42704a93a88e165a29acdad1d0614d47294a8f8476503c82d40d781ae036c552468185b21a041694a89a1f62632540ca6f14fe11145314773a5961dca4f8c9f11d2129de30b819b0d1129aea4d886d270d0e1e3b083870ed129760808d7113df29744f78b3e94bb036406d8b1694a70fe48294a4d8bd24e524f2c61b13c327947ef89e094770ffc2008a52945310bc3c04a058eea28124b5c72712d5285628f859700f24592508d241265528361ff84011769282634e859c940b278c2174a018c421c7c2ef952a93f7465c2dd88b093ef29942808a6692cb147c4b249f38b862d1a4f8c4871cd927be06b8bbe92cb17344b291ca93db36ec29a8eee92cb066c30b896522a5279e33d86b4935716144d549e58a26186c4f0c5172ba901fe4478899108e01fa1b0c1f706c1277e022804d03d525a64b480c9004d1f5e3eb8a27029629a24eec6070c0a28da045c2a50115276e20193de93b30ed481849d18e9a39224e7d501144127261df94ec937b0b9470d468b8d2a19cc34549aba77e46a48494657937a195c4d549c7a6c61e1a4dec657077e0eec56649ab95b20ef45ed49a98e361c645f549a58bd247ea4cec6c303c926462dd8a38931b1b4c36881e492d325a40134939854a24e24c5d64d0c4914ee38c853a930b3e2450795cd1eed1a2620c868892fb3cf467484891e9525ae22f8fd692d33dcc4604957a1aa46a484d495387a20c4411d809325f5252e0cf894a92a30fa48908f72929f141c51b494d8dae1cd4b02494b832a009a4a2c5df256d250e920916482db005c005816c925f0eec983929f21060f5c97f4925877e24769f8938691e7096c3ce880c91af16ec5ce4557877e155a3cac1030f29216eacb8c2a8db71f6400442f78dc2451a058c709027e14aa03fd4c9266100ee03f80b105ee00ec18b878b20b11aae32591c2870318cc26e420f8d8a511a058c07f05ee02c401d85fd013e18443c592dd0c72040436d85d106a2083a058c07f05ee02c401d435d87ee0c740fd420f8e5a3682058c40f0c26440ca6d964280ff0bdc01d807f0161072e2e8811588c2157a03fc09f022a083c9c881cb18da0d74201894d00fe2cb21aecc6d20aa41ac213870f0d8a20f441f900f210607fc0fe80b702860d749e293e717f50d769f38b2c841f04545a18c2b01b21834107840718160d745f6905f0e3653cc46288cd28b630bc80787c902861744103941302e601f41e581ee86bb4e445c58c2b041e101c605807f87f20cd403f420f81b2142c7fd80b727222e2c9e287ef210640640fe876f0ee2417c0a1870f0d8a4f9c5f64115a4de0d348e580d506ba04541ff8c190a164e446368ffb17022f8c05b82a507f2091449c4115869a53ac8e580d503ea106c308842720aa41ac41f88430e1e1b1484190190f9207fc05b820f022a22cc1c094ac822b109c41f908303fe02dc83586c524de174431989cb022a137402788d6870301f482a870f24de1844459893b089a11841288114841f25a410788f286bb0d34007800d0c221aac615850b070217f445986b306ba30bc2308161104a157c2f9870f20f61b1436784e101a22e2a1aec6b30e32465c2df835c88931744ad7411586a2415ca4c83b517c502c617b803b0162027c08a8957084e41ac82a883f0d8a1c3c841901903fe07f408086db016e050c6368d69064a4f9c48e8924822b027c30893910bfa49bc20e91cb11d60354213906b20aa20fc42186c50e1e420c80c87c9115607f4a2293d9028602cc26f84ff022a24ec224885b27ce2d9a224c70f013e4e4449793e712d211245c9492f86a223cc2e88ff1116624ae24a84a91cc52476479826f1659244e1da879e8163027c5e180b120e62e2a3e6d0670d9e4b121c0c5a30ba230bc61291970e321444359835d919623343cc88ab0ec2514c37c40b185ee184401d8bc301622fb4a79905f185e23342e895af115622cc27f86b31fe230aa058c09f178602c45a18381185502c604f82f70c2200ec20e91752396035405885d103b6272c6178c250e321444359907b1ff61b1405b823b291902c61fc82f70bfa2f0c89b84ff185651149ec86e101620d7480e438187f2102437083810a1625ac80e829b1239))) (q (ReplayFast.packedGroup 6 0xc3687884b90619442e30186052ada2e62816d56d172d400e200900320aa520c88385332ada2ada801c40114d6441c2e2956d172121ee1e1887a941b0c7c36d46cb854e2302135c6cb04d6294430c8a0d157a429c81f910a941b09ac36589ada05a18145d4426b95c209ac36588f1947e179452c437d8a263ff2135c6cb15c209aa136c8f1111d09ae4d68619141a2d8c28486051fee223c44c884713f62d940b190190ede1c3c3b886c5210607fc05b92bf08be17fca1181f522120ffc5ae842b066a0f148ac875b0eba09941be948f222e09b471a826b1e35283698993072006420c506888f11ca47b24d6d20716c626b45555207a62658cc1df8ac4a3fb2b8452051fb8e7a59aa365c6cb23f6299c302840113ee44228fdd1fb1132211c88651fb8d9647ecab390a7007547ee7fb8ad30e671ccc5f851edaace00ea8f5c5070dc21cf4ae550ab8a0e217a02bc0572155479e2d7803a94230ed455749ad8a1257ea365ca1115c210042139055108a20ec6c487112ace00ec8f3819b2126239406a8401084e20fc841883d20aa41ac335948303fe00cc3578a4b14ea0a7436580bb25c220cc09a89aca3cf559c01d861703ea10748e593d9016643c4a7c96091519470e2b68e6c94232b848e18401084e20fc422908310763fdc6c48a1122cf4c1c5cb4a118802109c422883b2ace00ec357c19b0c2e17348b38a110d5d478630d88b523bb176c74351c395c2470a8e9c603080216bc88351c38802109c802883f108221148418595107607fc7fb917502e62ad4afd85c7077e51028decb5b0bca2ea28ced56d16e1442e01d8ba9174614248854e9f8a123a7a850c6d7228d1cce2e29656808f1ccc023804102490e5e20781f5072e0e6421983f306024efa1a1c409068541462d187689fd707d420e911522f2472c8e1917493671024944482587e20c1a1dcc5ff10490d1619183448693460432390a0868b0c7c1a48345171a0ee407a8c2d178a1b848268503184d0ee68e58349863e0c641a28b45178a10245c68bef0d9e0a741a4881d077230b21a2c31f1366574c1a28b7713662ebc20091cb17fa035446348d58806443441e883f201e082c46a820893670c641a2919c877303a417b4345863e0d144d98319077250645b443b987724144200910d1fd620fa828d2af28862b2a4d9d68323790d1618f831920a10d0e14e86cf068a0d0c4d99220a0a350ac213883d201e41445b494e516214146a159050a2931b14a3350f98412082c40ac0df00ba14e21a2c815068a452415c48dd89ba43e422f88dca39f003c00581b8a38b047c8e551c386024dca87ac07121ea4dc2686cd0d1f86124467e51bfa28a0a528decc6d171946a6006935aa33b2ff45d78bef04de2cba8cac13710a9462e14093710249460e06593c0a2ff05940094117822e472a8b9ce0b0e6545be00581668ba7174c0f6436d83e20db40f5515b864247927edc6e71fb5454e1f0966ca2830d9c88b51298136410a893c5b324a1449604d8126a23f0c8ca7a50fb82f20edca93492d87fe24b21b2c365045643ea88dc5032cb120ae3e2882b28f1446680f824121fe453ca9647e7a3ea1f9a88bc4dd09be1184882c4bb004d43f61e583a4a1f7477415a4c458c16183462250ef816e37ba875d2f9054e057a185c3ed06720c2a4a9c0ed0136057c0f44693a1ba435a0acc3d112a6056434950dd842603d40c88197018a37ba867c09b063e433a86bc78d2191433e9c483cb04be279a865c08f004d432630c841d29b94316a2f8953862a0a944a9471f82aa1c7a6f7c09b0632049249ec3bb0f3d057e0ac815f004d1c7e38f893c85eb05cc17a495392a637ba85dc2b525d534ee18f823b07a234ea858c5cd237942168429330a1571e4c3d9962484bb0ed412e48fd8a3616a447e4e379c6e055a111c223044a20ca06bc0d7158a036454d453b8a3614ea171c51b05c542a61228026a13f0ed482b509b8c124bda547c7870f0a47d435093630e9615f499342278c2e089a36dc23b20b62a3ca54960281fb03f4ac4418d8db60632848c22b0f1141f618c923c8ea700b483e8e830ea63a32840d0df22ae546283dd54f0a624d5a83acadd076a2b9a6f3cde7158108160d98204a0e70f0c93d50598266225a829d44d111941261ff8980a0731cf46a15035878e001a330c5090cc111be236846f109940b62e383bf275d409618e871ca03b25641f69416a0274cfc849501182fe05ec598500b88022382803c3f9055d400630c841d287d3fb61e091de800f104418b8929000d3f6e87593be9f134e0c3c693ce9d73105c75c4f758d4225620e3c2ab038d0f8e1f683e306ed39ae39a8e6a9ee71024b2a41c18a1a18920dfc607080607043108981037e54a27b7d3492c013d2eaaa8ff89e8f0ffc1d993b4916f0f3400341cd84be0a520e3c413116d07060e681c126621f840e3963e839b07f40e081cd26610b5637082d49e6348fc82f4ee5880a231a75cc3f706424ab2755c2a702093a8e2e1861c9d3f181430f4e9d8a26578a74dc513116322c48334e93a1de20da747c5c70b762ada742ca15236e165a4decd73137a3a02124c72702ca09223ffc32320151fde2e385c30b762bba0dfc1bf2bed097620387f680c7018c12e406580ca1ffa73cc5131fbd26ae2c389aa8d270fe495541cb82c2072a2f2c6050bc9) (q (ReplayFast.packedGroup 6 0x20ec30e850d14ad0c3652a830d15c22d7a186d313177d06de08981af036e0c3455e8ba51752141c302861b0b8e55ec44790832032419c8e490c32aee07fc0fe8b5b17561b1438780b702860c8414991f1078e12d2186d2d71582186c3c691c9178207d420e8619222a0c3446e465987ee40922ebcae116b506de08981b714364e445708aaa84db09b4b244331a692559a0dbcae10b8e23c42898625111e224c841901910c24c1c2de81ff03fa1dc43b78b65016e050c362870f257e264c5b04113822645d48e5817301aa510c85381b7035e0cc41ae90a722ea472c0b980d528861c04370850705aa2dd45b58b6f0b5e1cf48298ade86632fb45ed8be90c0616bc8f541138662044c2eb83f7223e06dc19881130bae0c84149861b0f2a24fa149c321239603b430c841d2642089ca4e9087012e08f4369895d0525175e08991cb01da03548ba81b70c36199432c85d70bfe1e540d480cd08c2219c30285070e66430c259936e90cf2dc45fd87c9a0ce42bcb2447958bfe45d430c841d22e6268c25a84b91fb61cde32994748baf196430d816b0bae3adc5b982d517f119960db8113066218648e580d50cc9196632c8ad28ccb07d433290f109661c04399c6050dc2141c7fc886709f51c065b88bf10def419c367850d0d6641da332c61b06461fdc2ee8e2c8cb30b5455644b58c3210742ff897b13450cc608981b7035e186c567900917d23fe44478331063e18640fa878d23920b049e1911522f22fac11e86bf0cb217fc2fc856f0a461f0c4b443318c3210740fa878d239244541868bea82272b8439941038c06144c311889311560e242d787c9111a42d441d80db0dc2044c75186f90dee13ec88d80b9017a040c04487950cca178c25a87b3113a1c4439b83310e01094e12982ea8e6706dc3998a7314811cce39981b7035e418c9c59443239645d401d80d502e6180c2898ffd0c462dc45b5888d0dc216bc39e921aa0c72db4289947f1ff940265b682d517d11cce5708732a003203c3224733836e1ccc484ca410bca299a399c1b7121206dc39985c716e22dbc0408ea28e674c4c9839083111e1cca706d31317d12426556890915a529ce16a8a6694a70a5c03992028c3f4cfcac4450f93ee143c2848bf0836f06dc4fd861e8cbf197c8e693be93f70f444a9841d239652748ba80ed05ba186404a947b022e44623a0d1cb0c3210749e383011fea4efa30fc41d0c3e53143a0474d8d8a294a3a0c61f036e429c800461f836e429c706803b083a40248ba81732396510c1e7861903ea4f64059861f0b5e186c28b8e791cde1504a47827f2a71187e2d786030c3e29cc39e92230c3a141c3a08a8c8c3f180c289861f112622ac4fd86e120c61be43a6957693f727ec90f4e0d836e06bc19290a70076180c30d878d1c1a45e432f85af22123c2c98a8469170938368fd8a7c888f383461441b7883a06bc0db87ff088d1d068569196888f111c3a0900187f2186c3c692069d1f033c4db4741883a1ffc3a0437b80060dea223c447083a1ffc8858ae6888f10743ff84470c361e348f04447a5ae21ec30d8e8f0f1a111a3a0c61b0f1a1d02223c619083a07d488a9179061a111a747ce8f0c0a0b545358b889d1f472461449d18c06548c310898ba4f6223a321c2432a75083e0ff8771016e083a1b1c51313f506de9078ae107ea186420e81f5239645d480093d9065e4cfc32183f3016652749ea90f102d206dc91483f5083a07d480083f3064e190c8b3829d23960354539840524421b841ee41b7836e4d1c91241b7a39603548ba85131d3a3a3c4c5862500fa224c45583cd036e16249df802d0dae1be435682950eaa0d8c4e8522994320b54512522593f62bd44848ab69333266427d5221a3922a328b3d1c91495418e446888f10ea420c831922122cd29ce52182d514e5488e446888f10ea4064831906714954886284921aa43f4c545cb521b81b6513290cc50d2b29483e30d8ae12735481e20e81f5222a45e49b186a1055225628fdc2d51489442e16a8ab0a21329f4855c1c5170d3a8e28480db2c9a3a7a56fc6050a023a8a4d6d19715bd22f66d389a2835f06bc45e89ad214e510c5d68ba31752180c80ec50707fe44224d6c1af117a26b455e48bd883e186c86b81af1bce100456988bd200714345f84feb876a47ea6f3c6052155165e1fd8fea84d71b9c3518596835f09ac801901d035d185e30d90d6835f185c20f81f50c361e3488a91790d422374a9191f526c6481c3a586c1111e420c80c81fd221606bc8cb920e91bb44548bc86a10c3207d42ff85c523ea4d8c8c092070d7e4c9c447908303fe02dc46e84e1238a14fc792461790f6107430b841f03ea186c3c6911522f21d041868735243247242dd87191bce490a90cd20f179d48462f28aaaa41f17945b252078c424e043028bd08b8b171456485ad158517162d885c51795466e19b815d027e469a885d3551589400e1359003203b186c20f90d6a007107420f81f50c361e3488a91790d42400c1fc901d0e83033c8bc91150d421d044c689b6a007107c30d878d0802400c889910b116a441a801c41f0c361e348bc91150d42466c20f861b0f1a445430c841d080207d418692070c0a400a903d2070f9640b2904c097025d481e20f83bf20e9254e98f83c5033215bc4a945b98b7207028acc5c50381) (ReplayFast.packedGroup 6 0xfd46d6443784d609b40db81131ee61044b248437066a0fd4380888e886f15940d994c50f922c140bf83b71baa371c21b8dc484db09ac0db8113096209b48e98aa110ba2b9a258c26b0c0606dc08984b10ebe1004213883d107e403c80c8817275a08242008427108a20ec2d2883f210627f4186475f8c062ac490c8ae489633dccb24888f11324064423910d20ce2c1a135c1b702260374135875f15c20c848b084b110ba2b8408388b51406242a3afc113036e037413584b10ebe21745cc83cf07ea27a23afc113036e037413584b10ebe22d43ca49e9853a102483388c5119a233c41988191ffe0c9c9d489e903f91d7e42e8b988abb1bcc83c8760896300ec2588b0f019e283401d44b185aa2d42135c0dd264609aa217c30d041109ae06e84b1085e06dc30a83cf0c3627cc28f85ff0b9a058c2ae896b04d6431c73c85170ca212e42a986b5190631dc3af8c8493e736d44fa885d151910be25880dd264627ca135c51f0c2a25ac217826b2c092d6e90c8aec8f2b181c3ca49f3836e2b844fa885d144a3dbc52444b181ba06dc08989f309612c5604a90ca93e74c8c5ad85a315c239e44f98605162a188c28f85ff16bb4194447493fa72224fa1b1c36316192d6e5708e7916b6189458a888f0a3e17fc2e6906496b728dc74d8b0a962b181416a88bb16192b7e05b87cc896303740899323096128361e68a0c957b179455244b195c22af454c8a2d0b8e47242898b0d2af617fc44788931612420c80c88610d6602040fe876f0962050c387845521712af69c88a1720ce233c41d9159146929ce2dd8b9693ff181c99995290c4221b6436830c93b3443c61449d5917629fa4c9d58d11ca2cd24bfc5bb1495256e45d8c28927f16ec58648f1825649d409748dd9c4222ea40bd06715310bd646288cf201e3ffc10482f503f91f4671081c481bb06dc90788dd11e224fc2048607020e452c213883d107e403c841881704163fcc06e80e3037e520c0ff8133006616ec0ab87cf0fa21e3c85b821f2752030a49fc85d1855242e20486072a524ccc310805d01ba223c80c890a91e306dc46e920f127e102430382c9229606fca418427107a20fc807908304163fcc0ff80dd01c604cc019883f0b4616ec478851f129f17fc832493f836e24fc42e85c3184124fe0db84090c0e041c47095292666188402e80dd111e40644ea890ba0ce14e2478c9ff1c6d23868878507261d237608981b7241e238446e8de713e523762008427108a20ec46e48e19c422cfc3d182d521862c1c3628e8e91bb189444bc5070a1a2d1a3d1c507167d175e289894e836f044c0128b130c0e25fc0db85d7020e2374158889707ee456c5d188bb17561e8c5d685af0b89225e01281131626181c4bf81b703762e94201882f1176403c7f9820b00ba23845d695670306225c44748e180ba2eac4bf81bb14162e8cac68181107e225e841889691bb00948de47a38bfe044c0128b130c0e06dc2e6851f174e41942e187a28baf009452885d7004a044c5898607262a170c5d3483781364a922e2c4070c0e1884a949333111e0614841837d8a7202840ff408fa0ce14349394025811e4c8c5708113036e023c1be8607079e0fd40dd85c50a5a20dc4ad8a3f0a26188c446888f201e420c93d833516ba101c012830d041520de2f281c514b11e569a486208b8b17145b28363147d171645d81c514b50df62e2837d16020c848b045c5945e4e445708b00861b017482c81fc811f044c0db920f0f2a181c18685a30b5e170c2dd883707f22ef4201942f0412082c0b980d50b8a058c19b88dd078a477c0f78245011e25a246ecbcb0a3e058c8d38bb30e1e27622e2c5c5179d20de5de84032ada2d82186c1070c0e18844479083106e181c310888f2032419c841830d12b64c2caff81ff00ba028429c4795962e1e542e18b188f2b0df458083f90f2a2c5419a88e5078a2c7c93d95608f2b0ed41ff879490cf057c0f9483783fa07fc0a187a7816e34ea2e2c5070b7656645e041b7836e2af40898b131ede17145ad473381be1cca2e2c1b7157a1e9c1fb811316261714a7b8ba28f4f06dc55e8113162606fc5d247959c962602186c7a720ce2d7a0dbc113061a06da399c14502921ac63c79204861b4c8c18646658d6220da1bec5e516350c36a6183f5061a181c33285c72c0255e4447837d066a1c061e0927a8ccb286c0e28aaa8b8b171cabc437d9ede2d72186ca9b145e3a7458041b78226483c30d878d020e06dc15880cf061a353c1be8a9b1216181c201942f1fe6082c02e80a10a7220fc447958d0c422afc88985c486fb06fc1df8e4d1c9623841ff83c316290c360db83f9162e2b042e396012af2223c5d8833520e506de0db8b1715823dbc5af41b7836e100c0df956d155506de54d88f9160106be4f78a54822706dc1869175035e044c1be8ba527162eb4a218ba30e7a05cc2d78ba90c0a141c30e888d10ea449c5d3437da5ae185a186c113035e06dc1868ba506ba06bc08981b7061a2e949c58bad14a22d6c9839083111e16bc74f8ba8861b0c34207938b00760f3c1fa944306ba45d40c891cb01aa527430c91210c0607d43a093eb06fa28fc5ae85130b5e1cf498688bb1ff600b4861957700fa2d9405b874b27d21a6c362870f1d16407c0b185ff257e38d488b437d8c060df42d79067119e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ac2d78341000e09ac3018621111e420c01284092a522234120852d08120d0418581bb026509061a0800704d6180c2b28113004a090caa393811132211c88686a926460902134c5f704d1090e1a0800704d616bc1a08007004a102413586030aca0c2c30d9333270254a4074888f113205cc841884703fa44340a1895b079e174a120c341000e09ac301856502260904aa38243262a22ec51c42438682001c0898c7684830d04003826b0c061594012830b0812090419a83c504860c348f393812a52223c44c81732106211c0fe910d028627541fa8d68861b1a34a2742438aca03ac9c0950d111e4ba452542418812159407991e7270254a444781892032465c53a40f38b5e5432003c30b061a098c079830d0486107c00382410c361e3418583d1063214a42f28b348a530ed477440f384860c2c079830d000e058c12082632a162c1429490310b9a147c41a4529961e542c58285af0c064122186c243083e2792121c0070616090412192c3060f23745834243860e00ec198830700760c2c1e8800701e60904583956707ea103418b888f2032090a183c30b01e6001c120830706c507be46288cf201e3ffc0f74247a10604ca0f7c2090267403c10582230619001e18580f3000e4b0c303816307a2026c0998263048e100c44a86210b4607bc0b9886f1fe5098e18c83d1066a097c9e9826728f6009c07782ab20f9091e3038247269218842d181ef02e6419c462900f0412101cab38c0a848f2de44d68b8a82670c2c00392c301e6186c3c6851f0b9a058c8d387270e4a185485d4007800e0c2c07982410c36262c3c6830723d9001e30d8007083e2782003d349111a403c18583d10c0e04cc19a8247226a00ec0b98007148a1984855400787ea001a099c0f3061604cc20d888f20320f441fa831704871dbc93d87710e1e0ce4362948f2746090c0f2826312210c1e18b81630b9a147c30a8307218e0fb662d84c2860f17341e8816307ea28341f68307291e0ddc2f5824306720ad44ce4307862e106c3938725056a079418392530d86098487143ed87da1c941f14363960e1f4451941338a522912075c5af11ad017649384030c0e109c1d49483107a20fc80790831fe6082c0ff805d0266030405d815701d61f043e7424788261fb2079c24106c603cc5868241118103ce1b1824701e60df4201860706820c2c0dd8a731b6a25bca178ff91fe621b4105437d8806181c310930b2a52223c02e908313fa0df2079c363048e0c2c357897f258603ca357c60706c6091c1858621111e420c80c81fd0ede050c38788df25861aba46fc8df148a17146d38a4291bb179459f4363861609041238363150e4b0c46e893f0616465c45d88d10c06241c30288471325225644a889886c71e541b1824114ed2a1e2f28a3694ef16ec49fc5e5169d0d8e1238362902f179453e436386160d8c8f392c3120a54721b1c30b11ca2a1c9618b51080e1794303895b0b7640b2123c363102e041c185893f0b5e29dc01d840d0fda091a49fcba3102f090449f83639d360d8a3f6c25f18c50d8e1a0830b0fda0d8c3038621111a403c447901907ea0f440dd8817080e27fe3038621111e22ec4fe89fe902f181c003881698ef2c34460c8c111751fb61b186070c42223c44c9019108e54f43f64ba38c0e071253bc92701e522de2f28a8c848f22dc203824714e522de2dd8b7e902f465c5bf47eda62a1abe8cb8b888d5322ec5a0436384823a6c1b14681a32e2d02294cb790fda2e1a284c53f0985091e28480d92a1d057e19a826702be071e0fc81c68483472c1858241048e026440b424784824f3418580f702be186cb27945504a2186420c94b1048e02649f482dd045a1a0429490b30e960de41f1827d0d5109460ef917484830c2c1e8830b0482472c07b80f910cd090618594430c36593ca2a861908320c2c4e591cb04820d3412887030e9643fc45b42418d5e205c12082512166594486c9392902f47e453b4681a8460b740138093265503ce2dd8b888117106ca2f83f9062a03cc62d808a81e70fe41528315019e02d440b82d90d0203cc0134b65876a38fa46ec8dd16812d4683385e511a2225460348c18c0a2c2a298cff9169d0c2e460834104da0c6429840b5855603bc25d80c7016903ce079830a957b01649e88254941b1b943a2960494074fa436a49f587de5302460c8c1131514c64608e3888a72af454c42db89a60b6a227d54f20f614c4229844e93e756fc2b049e9891e3eca4e8c5e92539262e30d85171cf239ea1f8c0f5083250040d581a504360d9c3af43ed87da190c1f845498a920792460c61b11821e32491ce0b22e924461f68339056a0c1a481c735248523061a0964f04d922de131901e916b0fd445b4817862a0a941fc93428f9301e432f475f85562302380c51f27e910de06b923284db09ac48881b704d609b421b870102261d7c3e488b50a5a10248878923102d22d61e0833507ea15944e8475f87820cd41fa898b11691c06380843704da09ac0db81130f9210243af852d120626b69cc8911a01e2234ab349039222205e2d789fe8ebf1594a91875f2a52223c0c4901913591f26ab3888f210640640ff8817016e2832380c43704d606dc08987c90e02403c44688b5a68e49aa3e4c903142e040c552475f8c061594a9186208e034e64a318a1e8963) (ReplayFast.packedGroup 6 0x65c98980f8843b015410e89271fbe566210ec029000e066410e8a37049e2ca210ed3130ba628c20cbc1c514f9017602e8bbd2996443a02ec607032e140402e95c883ef571c311419b86520ec494b405d8b862ef202ac19b00aa01742e18b8480bb01743038055027a56520cdc05d0c0e1884447901900aa001c0cd905f16d9066e3ca805c827b14342838c2081d703940c3930880bb0154014830680ab015409e805d0b8603aa0c6c1f9031903ae5b08de7171d0176482819a80ab066c09e80eb0376168c16f80550bfe16bc03f85c300b901fe0038b7116ea3fe428f8b5c80bb2e3c03f8ff880ab100c303852d020e0ea402e953d2b32520c41e883f0a1a05440a3900f21063fcc10581ff13d601520cdc0eb027a066c2e180290ba62d1a0ccc029033207da0cdc029000e066c1ff8b23141616bc596419b884e211441d8ff9165104f68a58029112e04f20ccc88f203200a4003905f160504f63128899108e10ac1dd813c832f102407485012a1d03ae0cc8197005203ac10e8b4081d716ec00380eb033608765e0885d1851066e3038621111e420c00394ab036e21745f44199832e54240cd8197832e54f441f9599210613fc0ff80b72249065e0cb8029033226e4330853083ef3fe45854199800e16ec59541978052065c0fb8029033107de00381f7036e379c59441f7800e2ca43028f4b220e0eac1ff8b2306320bfc7924197832e168c014800701d6181c310888d111e403c84181f7295608744ec8bc0843b168c0cb819b800e00a40cd80ea83ef168c3038621111a403c00381f7036e443c5f441f78b46066e3038621111e420c87781fe81d72c940759083111e38843d1861c832f168c0cb819b0806181c1dd89808337065c01485a3033326e431286610a1a2d220cbc5a3229600a40038b2b027a16e4593413d911e2264841884703fe443405b8def036d03aea558b40811f05bc0fb9142805300a48ba81910c32107489091cb28864e2c04780eb03ea001c30d813d031a17cc0cb834d227e1ef41a493bf1fea280a0cbc5f302c211842af867d0a2e136209ed175011e17fc20e861901d607d430d81db027a4934a2285f90a8214fc28b9096827b00a48ba81db0c3210744e5808f04a24e2c07591cb288617fc003861b069a145c230813d1fea4fa489e86d513e504f69df830305f63172014c08f12ca03ac73c8028822b511c86340f9902e2912014c0f90052001c1fd80eb22ea10740fa813d292503e6014800707f6023c20e80f922ea07d40cc8197027a4fa41f9913d0556087408a82dc81f3001c075803b0052180c04785a32396187407b80f9111a087443a91750e6a17fc0b9819905ba15cc9f484610a3244f42b04029805245e20c6c5ff0bf212ec1dc40eb81d6574ca21808f12ca06345dc8c1905aa2e020c6d5d30226023c8ba91cb01da0b7404a841d0c32448410e819106ce1184028822f07621c6c31f905e81d7180c8ba91cb01da0b7404a841d0c324484ae981130322186c1b390d7064604bc27f95de811f001c04782bf033603ac2d2818d2716111c5e0418d811e066c19f811281d7066c08982bf011e06ec075818d09ee26e47fb8b9689ef044c127c3bb2c6506368e580d50aca044c1018a4b11ea296c1dd8401221a0a74aaf9483107a030405d8147204e0bb417386d7277e353439a8a750ffa093c0c6419b857e023c003819b0a7a2e2427b8b728a7b001c04782bf033616942f5803b271614f22f5c007011e0afc0cd89170b4b29a453f84f7a7160cfe282803a83370afc047800701d6066c27b85a5172e3fdc44c88472b1a0cfc5bf45a5a62658cc1dd8bf889ef001c53485d3151903ae15f808f000e00ec27b891716e603ac37144f7800e29a48f389b927010afe04785a5057e198427b42bf8bd60afa330d4ab2106223c2dd8a008bd716940cd808f239617ac33094ab2106223c7fb892f14e62802346c3ff17bd198606a85131ffa001c5b886050b76582caab83ff075635f45b545eb833617aca5587e5210620a441f83bb084a0f5ca3c45eb800e299c30285bb0c422264423958d0bd6298219fc749067d17ae21583ab1af9174e4dc8ff88b4b023c01d85a525d2223a29ed313185113de003938b14c638345b6433f87964bd2047d5d3214e0cfc27b808f173a310416a8bd489ef574c19f90a709ee31045ea8de7185d13de19f91cb22ea05cc06a95d30226429ca21853d09ee2f0229ec6032ba6510c29e885f1bce143461a453d979e40745db433faba60afea798112842716bc2e9408f8b5e180c15f94430426044c2e98b7f011e304215fd175239603b416e80950322510c109811302aa16ec207861922420d9c8e5811303ea001c391905f256e232c2ef82d12b9214f427f8455025e137435582bf06920cfc8d991148ba70ec481c42138136084c07a831b032e06441b381248a534efc8fa922689ef13dc30187a089ef547429484f7185247ac6044529981630ac202850724e2208417b8b8a89ef13dc3e282d1112221a460344f786520ec44154331aba6044a186c70329ad090628985071491001e1a0800704d60cc41a0800704d6559c44790190ede1c3c12042438bc613da120c2430682001c089826b2ace223c80c87710d8a420c0ff80b7112621842d7830b0482058c95f8b0908aa143435984ab08d22c2a121c341000e)) (q (ReplayFast.packedGroup 6 0xc4e02a8007155a28745d18a9c85970ee4165831287732b84189805520be1c6c467942110763fe455a4313a77a2b8418942bda7120af21b4c317078e4b24a7a41f783ee181c1b4431380aa28642f28a24857b0a9418983f7109e316c54441ef83de06ec13582bd0772044c0db81070b8e114c59489a11215114e7fc86e110ba224c45587c7164d0ee69de81ee857b0af40f793bd02250af615e81b703de06ec13583b91232171c74d8ae116050ee65188f6f23f90af60f782bd0597144caeb42bd8b8e417c467883b2c02582451b41ef83de0b2c08982bd06fa091c1498af700322bc21becae103dd0b2e15e837d036e417c46782cb15890df615e826b06fa114c54e437da0be233c41d8ff9154a3fe430386230a1a2bb215ed0c103df0df402a81ef02260af41dc8ab500322aca1dcc24720ce0a742f288c502222bdc9908adc857b07bc0898055077253cc55b80551432144c30d8ab50c0a3fdc06d86e1057a22347fd86c5216a26621dcc5e500aa0cfe9c88a2483df0da41be81ef00aa001c22941ef86d20df402a83b90c0e07bc19f8d4d0dae4b345ad445390ba2b4a1dcc05510ba2ad21bec05524222b121b4c05508a50cfe02a885d156a2b7484e829d022223120f7c05503de141455c8aa72b2e2bda198c4370d4d0be634f83a4836301ac0d842ddab2e301a0cbd1cf032d091e2828330841f0c542ed812883df1414564413384d6044c54e405d911e420c0fe888d201e3fcc80c84030c0e01743b7837d0a6604ca094c5ff016a420c80c908b05824194291820f251e43ca06ec0b709fe04ba02ec88f29de2262014c2dd26e10096012805d00aa5794014407f8eea166a014c07f00aa0c5406e802918422f9c7fc83f9124100a630380290376041c20188bb06fa20bc0f7900f0ede3fcc3ae90850265037603f80dd1046308206ec055062a100c1dd809b025101fe02a90dd062a2d1c7fc888f2032417c84583f9164d017603f802500aa041c860802900ba06dc12389cd17ce242c2d780dc848f06dc303914b0b5e084c4cd88d480bb51b402e41c1848e20fa02ec05d184101fe02a90c1004a01540e0807f036e2c9c59e840105f203720e0c0250c36435c59e83b91631009601280552bca0da42e18025083601540148107067e070430b90c5132e17145ed46178052041c1be41c18382009219fc33f06d3015401295e50b86015401290dd062a0da4867850d0c4a223c44c908b108e0fe4592958d16450da602a802521ba070400c871b167e245459a41c1a19e0152012c055218206ec2e181c1068203740128369111e22648419019108e185c20489fe8c2f01541a0807f221a1a040ff81630f4d07062e181070c2e07048a5833f036e265c485433f8b860cfa0e0c5c30382223c80c861d20be2c9230ec899108e571c88681b68bd7031404a85d7863e04ba1dcc401293106360c683b882bf0f140af45d3805e2af22ddc41b122116e62ff91168b5b17fc8a045a58c12446a29ec3d1106d14c63fb87de8a03181c62244f7836e2eba014c2b1005109b60dd830a84d70d041364213868209aa064c0c90d9500961a08024838b106c4944199820e297203fd0dd022501de2828b0280ab084c2ff802900ee01545c78b931ff2147c2e68b5c80ab01dc02a86070a1a188c447901920be084c2ff8029000e01fc2e68b7480ef001c01480770a0a2dba03bc0550c0e084c01480070a1a16b41b490c32aee0c1c44788930d8a1c3c0a1908310c207fc05b92bf08aa577c5b88469126501560cc802980aa00a430381c50c0e3f7caca405580aa00a4303832307a6026c03b84ff025e04b405b80d503fe1f84841900f111e081c3108173103d01de3038623111e420c0fe81ff028602dc0f487ad024900a603b80290dee056e9c88a3480ef0154109802906460f4c04d84f705320a3c34f86b50cea3524b398c3b111e14040f981f102b601dc1b345018b46173431086250c0614345a544f780aa026c1e98213000e13dc0f9816106e2092c33d888489ef084c01480070b9a13dc5938505169513de2d1850d116113663ba8f5d1d29084e109800709b22dcc82f88cf10763fe45cb44d99b6a00a446082138052084c26c84f71746084c26c88b689ef28e49898b4e89b336d41098029000e4e44518899102aa175c4a295c8857f0afc59343a99d523c72109c05504260ea42d1871b28b6050c223c3d325410ea610980070b7617945fc421380aa084c01484d920be233c41d83a920be233445588cb0f321c6c3678447057d1366109805507a61044191843907c24b640dd800709b2181c4ff88bb080e2f8226cc029000e419c467883b2c122ca2223c6b30a1a1d844a686f08753181c3104363a5b20f8488f43078c0e57dc3104213800e0154014830704260cfe30395c70c41084e3308b550e36180c1099577166e491c191911f07a6026c27f92c9025e2b7c58e43078f2a2cb4595860312020b562838b28857f53cc5a4424f8342410a0e6c3cb039908764ee9594827b368489e91a680ab01540148e21000e087409e81f6843b2db42f28be8832f04dc0b7405580aa08740cb42418a0e2dc210ec4030c0e035480a41978052001c0cb8b030ba62c2a0cbc029000e03e44cf80070052368c07cc5e516510156014861b00aa08741b180f9148a2e1c12080d90a2e35c207cc0291c42) (q (ReplayFast.packedGroup 6 0x256165809505620b54636890516590b2e04a82cb057a31b40038905165d0b2e04a82b105960b56937924b22ea1d040c883fb239610740fa83f30e1614a2165c09518da184443585fd0a2a18dc2d1890516562c9c12091970d661b3c7f588cb119a2c8c3cc88ab082e157204ac007012a0eec16582d520be0af44688b59108e4cc216ac09505960b54925926f11d6526216ac3bb20be23444239331161e184416a876516a90b561dd88d1108e4cc449e8b1f119620a438f90cf1671091e28a8246859b56d4afe802c8597025416582bd000e1c6c1dd905f119623443cc884702064cc45a642cb812a1c6c1dd905f118a232c468882d05a21e6442387c5127a040c165926f249645d40b9887317650b2e1dd905f11a2211c99886111692174445942c98a2a45d40c88015239617ac3e142bdaba6435a133d1750e7a1f8a04ac007012a300c3088267165a49bc925917523962f8c47581910f860ed482b870f03960d42133c0071806100c6c4876517fd0256003809516ee099c3498b2e84cf001c5bb89b1020e182c12e88d517ca433c27b409584ce1454309926f002a11248ba91cb03221f0c04a82bd16e63fac5b542bd818a175a133c51504cd09b638c85a91d4218cc74142678c2211241338b0316e609ae2018d88838b403c0e242678c2211241358b2b0482146c2d49197118a232c168853708aa2ca484d84b304cd09ae201860b04ba36240838be1134e23548678baa84cf17f4aec41c188064cc410a81c11079093e28a8d36848f026c69b42418e3635ea11ec1a11a9a1d244b842139c5a1d6471742118b9e093a107c6cf160907de0e38db711023da43ab8fe8838f1c3c43888811fba1d747b541bf8152001c53683bb150501fe30a807e836f1d6c3ac8ede8337184c3df417781b2066a0afc32907624b8c44d41338c160b8a094c5a906be14ea056c0070159044e2008d888153001c05441038b66522207cc60b28ed03ce00380a9150503ae0038c2c80ef20fc7f7402594ea036460b40198e1e12d2003c019000e0c2c0128ae080bb4fac02ac3f904764e244c690a280370fe41e281c702be0cd48ef82672151006600d801900aa009402e845300ee03ac7fc85e511323d1c5b540eb8d1a467203bc0f30036006402a805d004a114c03b80f5212602d42b78395034606a407583672c92223c84190190ee21dbc83386c50e1e09042de81fd16e6050c108407781f2100cab6810280bb015407980190036017403b8507200501de00c841b01ea01dc1528315060a097c08986030c0a2f7c5fd83b307e208f4628411381ea0c54152841b060a006403b825f0b7a009430d86232186223c44c86c5108e421c7f783f1041e2f8203bc315004a091c5698ad50c0a141c1f889c32185017602a80f3062a0ac401281070032006c03b861b00ba06fc59482d51ff216f444788991656211c0948fef164626242ed405d953a2b4c02e8ff880ab006c5708054820706fc556405580aa0064081851302264c4cafd8aac820701540814113abf62b4a081c019143a27dcafd401b81e6006403b8113164a186400d801900ee2fa42f281028227006403b80f30c36181c0898025159e2fa428385e51ff22db4446888f019e0c548079083203258545ed8a6b21861dbc0fe908b17d61b14387814307c204a495f845f0862176a089c01900ee298c5d1810395c22db2072c17701ca081a079c01901e6040c012826b022606dc09982d52bf506de00c81b701e6040c012826b03ee181c80541f7804a0b24569410381e60064089837d04da040c4a38a308207181c1be80f3003206dc2ab837d01e6006413681b70592299a079c019036e044c03b80f3004a09ac5928acf0b8e23845f440f3803206dc089807701e609b4592891914c503ce1098019036e044c03b80f3128228cc0818b3e81e7084c00c81b701e601dc0fb4213803201dc1098ae100aa2b3a10ec90511a907de52a885d14f9006600c80770c36258439a94550032171c82f88cf1076188430283bd11a2211c47f807708562cfa00cc019004a0ee200cc07718da00620f7c5ff2c2d0066573801915c901de0f7821d004a0c6cae9807707ee033c152808b05b21b140fb82bd0596422c3f7888f1ff22ca4b0a8bde85972a741668ad2857b0af403b81ef043a0c6c06782a507ee0b6436293fb24c90af610e802503de01dc18d95d3019e0a941fb82d90d8a07dc62d841107e60c9c169822f057a0ec438d8772857b2b741668a9e83ef104415e40eb800e2dd42f28bfa80ef001c10e81f703de574c012845300ee0b547b7824080ef087401281ef03ee114cae9810700ee16f400381ef043a574c08385c72af6223c841901903fe07f483387710ede02dc0a1895f16062dcc5ba86c50e1e4afc2e28a0d2746117c5b581e5067a10c203bc0070c0616c4b249595111a223c03b8b7112be403c841830701d64cbc39981fe83ef087401281f7277a14342838aec83ef575c10e81ef2ba607da10ecae1043a015400382cb03de186c18985050a1e4e445b8957b0b7a171c302888f21862dccabb90830d8a1c3c0ff81fd274602dc0a192bf0f7a118422f84bb089625ea282c05508a7001c55685e515a50c4e00382cb121103e607c8b02843b0b2c189800703de08742298b030b8e55e45b583691315114e5d180f8843b001c287821d1481) (ReplayFast.packedGroup 6 0x2ea45b1814307f21f4487f90450d6a0c7c11d867524c51f4630995af083a44848ba87c909ca07d47388e651c86120c24791d11caa32bc1f9854d0502547a3e7d0ff0d6a0c7c2f347c78d66172430991cb083a18cc08e844d123e39f23dfc7bf0aff1a9c925861303ea10748ba9671179e17f428a82cb0afe16245e484b9277e140c35986e721fe39c2353c4e50d4e14b43b246a78d4e139492593210f8e2afc56185bf076a465c38c86b3247d1f1e353917502e659123e0d1970e32232c16888c88f7f13943b246a78d4e14b427287bda6421d962ec82ca8d4f492c5d884e515820edc2e086b31779139692584e50d4e184c3b28bc88d4f492c864878b0d4e13949378793977a3fac5d946a789ca429c9258bca89cb429c937924b0c261a9c2fe851523421124272879317862ee43ddc3ff11c51e4e2348bbf1fd62ed2353d65d249645d485387c924de1e2c35387930a062efc5da8bd11fd62f3a3c9c5151cc11a9e309876489cb2f542348bce86af1e2c0ce42fd83ea0bcc17e822c862f41dc3b84257862e0c7419182570d5e1b3c9fe86c284af0c5c18e825706461e2c881841124564d8c35f864906920d5cb0986a686af17f4308841103ea23bca22933f234218e471a84e084af1e2c191831d062e0d5c12b81010d9e17f488184112456184436b834926c631a46cf93270a324e443678a59145e18343b8904d118a1394814425783ea562c30988ef081e4f64059938f0d5617f412b863886af17ec47b42e988fa08c632393f683931b3c83b906682bf1c6c1d7832906ae057c413803b105a1854977899481cf391465881c91b610386370832b07b64ea417b86cf0462038407382e90f264ca49a2473386fa171407484f68e471a4c074870a85731edc2d883bb0aba03cc39183ab06661bdc15c89050e150ae619986f70d9e419cab69301119a0f64200814310320ae4349822f01ea580c83e4333863e033c36d40f38f6e03cc3dd85b0837f1f5419940f381e61ccc3de81bf015a16f43df86c304de114a3dfd3d30036241428647bda8861cce39987bd015a1a323dec733076a02b436547bb88960eec056855c8f6f06ec39183bf0f1a444c2f585b7222606ec8ee41238c7e4b1c18a40cb87f20fcca02812301960f846b047ad819e137434383908f4f183410447a39cfa15a473247a1897e15fa3cac7352c8516b628a85ac833b18440ce4007800e50aa1a2c0070689175600385d48f1f001ca044745800e4e82399c007280d1c8e00388ae8e43001c9f7471f800e307a38ac00713891c2e0038aa88e0b001c4bb46f7800e2aea371c00711f51b2e0038a788d87001c52f46af800e2da2354c00716411a4e0038aca8d1b001c5414681800e2eea330c00717c918fe0038c148c4b001c61e4623800e2a52310c00716ad18760038afc8c37001c60e4617800e30c2303c00717ad18160038ba08c07001c61f45eb800e30ca2f2c00712a9175e0038b4c8b8f001c59d45c5800e2cba2e1c007168916f60038a3c8b63001c57545af800e309a2d4c00716ed16960038a6c8abb001c56b4557800e300229dc007180514ce0038bee8a53001c57f4513800e2b8a287c00715e514360038a4e8a0f001c5c14505800e2c42274c0071735135e0038b8c8993001c5cf44b5800e310a238c0071835114e0038a908897001c5154431800e2f621fdc00717a50fc60038bc487bb001c57c43b9800e2d4a1bec00717f90d7e0038c3886a3001c4fc433d800e2a2a18ac00717ed0c4e0038bcc8617001c5ca4307aa26411207bc0f70b550b8e0d4905c803f184431e801f0c7509d61888c0c84a70c7c904410f9b96567c73040db9f4a48e46fa40898e8a522a043c41b2455019611d83f920b643ac8ef405b87be47ba000cca51c0200bc70982950d2e019471d8001011235ac043805b0e0902267008ca504a6035434b802f091e31cc382889f115a215c087840521da34f426a8e450cda0b3c11b829d06521bac1ee4001994a3804709828f052a019471d8697005e016c00080871ad6022406d82fb1c7e13a472340879116042471f84cd1a79016e14a8ca51c02384c0328e3b091e094a000c697194a016c700802f010e1ecc3d890ed207609648bd82df080a000406d8e3f09d2391c8eb8e450cda0b3c11b91470652463c40e40018d2e3294700802f1112222c7238e3f23ae0002044c107194a04040448d3d021e094e71f80db89960002044d08f2309019634b805b005e122406d8d6b2426212c429903b04ea1edc12c917b117221e404482df06fe159408381bb00ca0cbc8d58dc681b71224339802f09ae122434b805b1096214c81d82750f6e096423880db10f100067008e450cda087c2668d3d2a6208d43fc80011c9219e435a93350d36391c01686b70dfa1a3a000c4cd1a7a329400084931c8241142a69512800340ac652805b0d2e08d43fc903b04b20b7c400847f04ea19b49af837f00021f6c45c91af03762a5c6d281070aca35ac8b891b4828f025415e814682a303a44634147800e2f145a2800718662fbc61680e90dc2417c46290b50b4a309a071d3312abe415c836883d107e1c5439086c7204e088c84181fd028e05441a588330146030c3dd878f102226d407186df04a50b5640a8208859717f42644095800e0b2c04a8c030776417c468884726621e7c5ac95d317b1)))) (q (q (ReplayFast.packedGroup 6 0xe5eae983970d02419c3b288cb10521c6c43f80150d250e5e1cb86e1209a140c0624765a5ae472c06a95d3072e198477284f6872f1d941cb84708ecb103cae983fb28d20a7408887ff06f90e5e158832328860f748e59175240257041be8397077a389239dc31f03ea0fec2008ee9293241b41be86c507f2033c02d93bb27fe4f0a373c3f920aa41ac3878e0e8d4b44c43528f6d0dde3d9a352d1310d4a1bb47b246a58dd644c2334cae515862a8c1378aec89bf4da435286e70d7e137a320c617091a346230bc4db0bd2128c2458d008bd3129c25289e88aff08ac1d0453d87e214f41fd454787721b84354453d8d521a04306892c89b734347e184a909263e9a217c5e923ed0f3e2a79194876719047a443ad882e42421a8c51522710c861ef947085930b244c28a0f2bb506f66e781bd1b5d0bde201948285e32f045e188fd17490bae37c92e911510b264c282c90936120c68042c999e2123c7bd42bda2a24704af942a981d2436c4d942539846309447e8be6848f269497242138c220fa415282a9138e48aa0e9c23b2a3e401a0c8c78b22250466305842e805300a408c8efd1e1a1244787411f829e185a08cc11d239503861fd86af0a061b3c2a8906680a308c4452401580a2005430c841d2ba6510ca4e8251139603841a28c9a81c3574c4fd4051802a186420e91cb22ea44840768191162a0af402883cf10cd01468ba8191239603b458a870d2ba6510ca4e834500a207cc025828e80a30f4c15e4029a52600a477f84a91e0100a624984951e35005600a926f2496184c123841d239645d4a4e80ed032200a458a85fd0a2a0b2c1b384491396076c07084dd09b6014425c93f881c31a1c231895d0529031607081190592038435380c5184204641bd926f180a101437091cb01aa2e148a388a310390466070837b0d4e031461086e1239603b406a8613083a44848ba924b02321d9408f8b850d9e419c46388c5119a101481388191156301417593a90de6068c0d4824d045e1ab42d68349012e4e7c14a411f81c21a9c06291cb02321d9428a82cb15ca03b4309841d224245d4067811f04a606a208fcc250b46301411c95a50e7a490c6a1870f0fa22f9a08cc0c501c21a9c28a8c21239603b406a8613083a44848ba837b264206941138c0506ce1014463825317090316062811901c20dec20086a7023e074cad387cb15dd074e0708515023e492c062949d06f645d48e580ed01aa1a9c8538191162a02540e9840105e2084c38c909f18250bc620088c71a6e2e42109c4011fd6231c29e8b7a83a7303c61b8feb1869047e062811901c20dec200917502e6472c06a86a70c261454165844922aa168c56d95a715e22bb4489873d0dc220f4420906d289a1e643778766818b0464070837b0802472c06a926f15da03144638ab28233038408c837b0802047c1df80c503a5047e070811922ea068c1bd840123960354309841d22421b840628427107a20fc81390832032451c9c38b910afe1dc208cc0e106f610048e580d5023e303c37083bf0f3e20f4813914702322dea08fc0e106f6244c1d980e106f610048e580d50232047c0e9d06f171d047e1d98401236220f44169027107e1b8417b82ed17220f6c3da85471725046608c831f01c20dec7158401221a41ac41f86ef0dd60b0471792311c650466070837b0802184c08f8119083a415471c86330f9e084a062c0e10ade184c20a82170346031445080ed0352145412940e181c2574c18940e181c2074c190835e83a7038431f84050b5e074cab6830a83a716bc070863f05be52740e983b3075a143c29e831483a716bc070863f05be52740e9850f214e14f404a41d3880a41b436280cf29e226dc18a40e186fe0d443db83150e36417c46288cb119a409c2ca88290f322064455932106be180c3709443239645d428780d502e60ef40a5937b1a860d6c0e982e10ed21cec33483db07ae03849af82f08f6f10544a9850f0f6e1efc20a84010f8d1ede3ff87b68f7f0cd420a83c30f7e1f1e3ff85ae8f7f1e7c837883f24f60fe41854321a2ea05cc8e580d5081e18fc20288c706160fdc190843907561efc3ff83148f7f0ca482f82e1253e23140a58625105a143c4b283930e7a180a353c78b2cb915fe36285ac86f70decb2e44e5a20645b4b21437b8f1615fc353924b22ea1f24272837b17822efc5e18bbd0d66140c234861322ea472c20e81f50a2a1efa272c57f22ea1f248e5841d0d4e1394925861303ea2b245638ac50a2a2b0c359850308d21efe7d390ff229e411435a867509ba293423982ee86f70b2c92587c70f7e15fc5e5965d0b6e0efc309917502e61074890863306f64efc39a8d43174e490cb4181d10e1e2d840a187d183ea033c84b853f09864f9a1bdc5b7077e45d40b98775277a5a0c0e8802d174e2d840a1873d07f2033c5d981a3066a08ec1bd85b88f8f15fc3df83bf0c2617ec8ba87c92396107492581f50f8e1e1c8bc93c30c7618e48fa86a10e964c9c08e83990a7e25f23e3c515249615fc3e38bd10a061acc2e483bf0c2645d40b991cb01da107489081f5277a5a0c0e88e71175a2d9c0a190ff208a08eca8f831f01951f1e2bf87bf0d660efc30991750f9210743e387d10a0611a479f8fa721fe453c144828d2ab91f4630986b30b920efc8ba8173083a492c9de968303a2) (q (ReplayFast.packedGroup 6 0x6143b788d1108e0fc404a9331214e1aa2070c1c50d264304357834101c2190412b871b07a607020e2c0e10d021c6c2f440e184ae4ef434980e12509061605486c281c30d040c280e083830ac436794de81c3430435786cf01c24ff407940e1882243043579067119620a4462882d00321ffc35484f70e360384340864111360ca494c94790862050c30381938b9a111a070c4110ffe13dc38d825707a610e41f092d908624304357906711961e6420883130b661acc3b0907901c1061627b82570822180430a877707f610c41e393bd0d26430435786cf213a4ff446286c3216a21d404d91e507c20e8c1898173032616cc2348503024a15c406a824283030fcc2e2415f8b524ef437b413da21e11c207ac4110ec903ce079811129c603d408880f3030206142de86cb0b4a057c09e844a82bf052c208815e827b1b2c2d284450c46147c2e684110c2a1e142d2871b088a188c1d89299028604f20c2c1810222444a0c0c09f01ea16f40e085a503021b2c9cc87ef210640640c241c1813e03cc08880f50b7a3e5436593bd20be112c462900f0792114c88786c0830303cc08884b081e7044407a85bd0d1a03cc0c0809f1c9a574412e844b07961b2a0c0c11122261b2c34680f50b7a100c07994990f96114c306892d038104463c680f50b7a044436581810d86095c0fd85a50d7e07120fdc18104ae044490086ca838b16f49de905f089623141e481c4830303d42de81810b4a417c39088c483030444365833507820fd407a85bd24f61fbc30b4111830207ec2d2871b20be231446588cf022220a47ff829b053a4b1c0ff850d045e02dc1fb87aa83f703d42de81810e5603d42de818103fa050c0ff80b707ea101c0c288cd11a22064133850d053a4ea441c822f064e07ea133c3cd063a1b6a0c2c1fd028607fc05b90670ede1dc4473850c830303d42de86c3030a0f4c0c0930128b61b3c38d850d1aa216920c2c44b2c9e0b820c0c6c3080e0f4c13381810b4a0ca41d8871b20be231446588cf106620a47ff835503fe08bc05b82b3127214320c0c6c3080e0d04326850d20ce1b3c46288cb211a403c3cc80bb0182060435f8208830306ec3718181030a002419e87d30d66055c38c85bf070d099e1fb83f5086a14342d286cf07621c6ca6f40f581ea099c079949e84cf03d4176826707a2112c19e85c912761a34079917502e61b2cac688410b2a1e640ea8877005a1d9c773892a84cf03d417683d5214e1a3436585a52b1a20f44168267013d0bb61e583c308960b869de85a4835b0fd47f640f581ea593c07a83cd01ea0fd40fa81ad292a1b2a0d6c0f507ea103c21c91cb01aa1b0c202831d0a1a231c22940f586ba112c2d2814b077a417c38d82e1118a4a641ed83d7204e45d48e586cb035a035407a809f0d8616dc9218735277e1b5c176435d8c3240fc365938b013e103c39d85a507ea4fb412b840506ba0b7c0fa850d0e820a74a3290668e771cf41d8871b248616cc19e472b8fc21c8680786168d83095c22040cb98b6032a35fc60d08a501c68ba80712395190634083b109ed185e88784528bd3429443f4415880e20cc14d93e4872b106c15a882486d306b46be839481eb03d416f841504ae4c84a21803b06d202a48f191790896169439a83bd0b6e350a20ac0a901ea4c84a219175089600ec0799455073216dc2ed8e408347105415782170346254226dc4db0c2e17a43208cfe86cf02d498183672412009a35dc6cf0b510c6e1e3831b29ea4b24220456f9e4e1bac7944557a77a2c9a1f9d3bd0e150e5e209929086e71c948ed432d87aa047a149c691233107ee1e68372829f53348f94001800238f208fc72d02d61f5c3fd8dbc81e33cd479f848919c5021638d831480e705342ab402980e6006407580192ba601cc1f886e10052135c82685030b5d01ce00c801500e60ae4b4140738052574c357910d108622ac062832d09d100a600c93830c32107401480192ba6472c07880ed002a16c47c4831f03ea1afc36086bb0196421c2998027044e274c2f585ff023d00a600a95d300e60314042814f03f60c7c06786c500b6031400a95d3003218642b793830f1a0ae43e7873b236e444c28185db005107ee39094f1084e13dc42188ab065a0df20a7d5d3019e00540398931010b1dc4980808511a2050c423910d1fde1a04081c3c3254d02163b8930111a2052c423910d09ed01ce06795d30d26100483586c5136e52642ae4019881e07d430c95d322ea472c00c949d073a4c84a2187e7223e0f1c3c487ff06460fdca0d8851010a1cac35f80730b52181437b871b0b6e053c1de814b1ebe13242a18dbc80e71b3c74a8ee30ea23cb200cc073072e103c3ff81fb0c3244848ba95d303ea1e7c1fb90bf0eca0a4c8e883ab22e60fcc14d81030aba14ec33085b70e7a514492180190aad040e82f871b118a232c08887990e3e040c062479f881e1ffc28385a920be1c6c465882910fe005437b40738646472c07691750c32103c0d483c7012e322c03945518aa21dc23b2c31f211107ee3b286ad2ba6103c3ff84f703f64c84a21911f08621a4c1fb85b71cb21aba3b2d5d304ae472c07691750c32103c3ff84f70e3607eca2187e703520f1c34980970532052c1de94cf009636f20fdd5d3072e1abc207825707ee10e41d5868106520b840a581fb0d25) (ReplayFast.packedGroup 6 0x46209cc70f24ee4f9c5c841198d8e1b14335870f0e22469c4e884ff04320e2488a86450dae439437c82cf0eb21d6c7598f6304f63c9207cc41d03ea17f430885d9257e387c93340c982b2032448640e381f2032a064c0cb0802109c4208799107a20b481381590b9e174401d80e3019203e630580f911da0872071c5a302b2184420e926f139601741da873d137e00b43b386330eea374a065c0a314ae032c1798b188197028c20f815901962b0c20e926f263224342e883f28197028c9bf883f2032420c83381ff03fa49943b7877116c202dc0a188e7174d03266c48b48817b109c41e822318da20fc841900f285a0464a4340a3817a241405140bd814602f406481592ada0ffc28a805d02720bb40658aa28193028c0ad80bd82b2028c92593910179030e0fa86110b9643c40d281ab0e02441205ec1592ada5a0c1ff83bf00ba49bc51140a381460d9c20d82a5014602f41aa83f90622015462d93ea817b02f408380a3018600eca9e883d201e4e6410440c382b254f441f87b5107a20fc80790190a96465c61a40bd814602f441f906901460324584808b01860afc214805d0412032c5058aa281934cc415180c38116412c0458159083e02542e792f3047a34d205ec0a3017a420c0ff80b706ce022c06180e308060322071c0a3210607fc05b90190ee21b141b3808b01860c7c0ac85150f5a0e5c3da83fb15a10326a6480e28187420c0ac8b270a2a49941cb8aa2817b23b451a8403150a50bc05cc60d08060b549d540a385be05640fa924b0172291c05e8a6520c2315c02e832707fe563441e883f1066420c80c81ff03fa1dc401980a30d8e52dc06140bd82b21fa441f958d00ba49bc9de8a228173056430981f5082631b405c906124de2b449bf8925107e2fcc841901903fe07f43b8876f016e050c362870f257e4e8c22f83648173056420c924b0c2601741ff83b52b1a20f441f882d203202e498c819b042e00ec0b9873d072600b419393e918ae44f40e592770edd02e6636805d07fe0ed4ac6883f2032420c41e8875105a056420c924b0c2602e401d80890672517c05e822d0192086a05ec0bd0673420c0ac87b5048502f61528c5706722b3205cc2a50e7a02e4218874d0ee102e639e8bf115a2266c0ff81fd0ee21dbc304817f028a16dc05e80b90d8e1b34388846f0aed10c620c945f18ae4f2c344441382b22e3c28584190c26104c559926f121a0174a75863313962d92209cb8f12ce4dfc41f841321064e1c5c844138a160564925883f210640643da81ff03fa1dc43b7803b017a02e40a286c70d9a1c442378159127653ac10c8e6086eb0f0c1ba43c58d8a1ba4b104159879e03142eb84032ada0c2c20983c5062643742eb84032932056418a43c588260d7c18f840108620fe41e2805d076a557c3e5935920da02dc31285d70d8a186416c942323062542218c40129320c521e2c41306be0f141fc8953066a49ec2eb87ef221d104e28780c50bae104c2189337222510c6287805d018a175c49684258c1a0d7a209d42d0c050f3e054833c871717f4ac5840f0716076c1e7884f249a1382202c57d0bb10feea168bf487e72f243c98bca872f03144bc831f06cf0a8c58442fd818a29ea039c0730aba055430e4073829601ca179d033178d0abe17e82f3055e382a1aec78b24910d2e3439514834718441fc841d00e245d40d193d5036a517c9ec413980ba0314104813885db17f497242a38806109c1518107120a259c201883d107e403c5c7860d21f10a8e4828403148e109c41e900f0a962e3a09cc37f02720a8c4828008854724145c9420980ba03bc20f8209012a0f141ba805c841301741588139007600263058403290e109ca41906b20aa20f441f86c7201e088c841820903fe061c0c180a10066002429c879d0f2e03e406c82a3096e1ee440986ff06961e6a09cc13901de0bb41aacc6d164d0bb61e28374827303bc584813905da3b1458c42ed96124e441318a34827303bc20f9391012a28d2077c1391546032c51a937f107e420c0779307161103be551937f05da20fa065c8f916120c7c1aa883f221a2c6420982a50c9e0e5c07780cb0aad0d5647c8b0905db420c93281fd164e050c081429b86320d9a09cc1390076182ca168a23202e03645764139880655b4083813912362bc4559860b063e316c10e8ac320c251b45684139880653c4ab683bf2ba22e4c5fa831f18b641845e5826f186d017602e8139180a0bb4599829b15b60d54609955b2c1a24143f78bdd16f60c7c11d82c086ab18fc09c8c0500ba0bb4599829b15b6100c11c93310f9620fc3da8c1085db031402e41398c7e0d5c02ec35500ba301431f878b05da29c45d9813916650d5602e8c0514e218fc9c8925d16f50bb602e8c0514e218fc30988b327222dec1fb82b3881e184c0fa85fd0f16457c547405d94e20acc1fe8403208e2ccc0fa939118da2dec5ee82a507f20172159ca7105da0acc59942ed8c7e184c45982ed1b12174460842ed883e569c212883f210629c4a4c963320ae557c83681fd17ba23a45bd42e18b9622ca159d53d107a403c2a58c0e853718fc20185150c2211246c48c1084cf4724611424388f607f20fdc41b2571071628d88c511964a8c84d41c184ae0c7c1f886af005224143544185830a4ef4349418581c20fc41dd871b0682))) (q (ReplayFast.packedGroup 6 0x1762ff9083203241940ff87710be6452200dc0850146006c612805d019616ba02ec085014601741338ae480bb0214051805d14f6006c61285af0c22173c954405d810a028c00d8c25184202fc02e80c91846099ca798ae511ca2f9a064c0a3010a16bc00d80cb184902fe04280a30036309408384d1017e032498c8b3d274e1fbc80c92e7010a028c00d8c250f6a16ba064c085014616bc00d8c250c222b949c382e1184502fe04280a3020e134400d8c250b5e18443f087eb201e23449d38b3d03ea4c64572905f0ede099c5f3870f0b9643c438080c3233624d200dc085014616bc3088c210c12032405f81ff0fc21fac807887511a2006c02e9399167a22cc8ba85d102e64aec611401b810a028c2d7841724de2cf48878bbd20be419c5f38b8528be006a05fc0a3010a16bc30888b3014602142d780c901be105c2b285d104a60cd404280a318461c642d180b7184216bc2fe8611232e071428a863304da29ec3c38c712a2602fca0b8b8481bf03240518085184215942d7861100ba1cf406f85d11846316459e841d139600b417e93e9213242cc285826d2a71037e0518085121a16ba064c0c90fde028c0428ae5010a028c84181ff016e07f40a190190ee21b143b7870f24ca2f9c83393e717090326051808515ca16bc064817302fe05ec02e8b3d082e59da064c0a3010a2b9461085650b5e032408394e7167a4ef49c88be7170a068c1fc80d1048a0dd449c8e0b2025032604280a314f616dc6108609139a0bf459e93bd28224984997939901ca2f9c5de83d901be01740458b8520ce1b3c46288cd211a4c044558033028a1e7473588750c1215dc2b984f308da13ac278851d0de21ae433240c58a7e2932042c0c901c6032c06480e30bf603bc477958b0c26103c07c8085116607f40a18123018a0fd4088924d055e1e2c21f4111881e07d42a088bc818b031409180f914ca4c1c5b783f701de103c08880c8818b03e40fe80c901de103c042814b018a288c9c88ab302330fdc088c31d24b5038e07183f5019203bc30980851166176499082b281c70214396847b02d6038a077c11101f2499407780c902320d5c532411981921e2c07780f90192021412181390b46172c5fa8bf1022204640bd860b01de03e40ff80bf16de0fdc06480d929ce1fcc3f887a90b2a590c20891030e6a1b5c880831d0bc610ec27d83ab288104e607780f9020e07f40a180850486044408c80c917e20364b2181390a3e07bc810413997ea05ec2db8d9b13ea37ea088c085019204640778ad101f2048c511930715660fdc3c5905f118a403c18e871d0221048e1ab80c881df03243c580ef0246046407c81fd02860fd4064813900ba0cd41e0943d2c8504e6042813915de288c57693a725d21fba09cc40701f207f40a183f501924e1c0bc83b72c861cd409c91110fe220c41c98327079a50f209cc60d1869048e09184b10f160322091c0c906ae1e2c02e8119010a4914102803a823303240428aa301f24994593878b29c503e6064878b0192048c922811901f21fac46894d1164e0fd4064964322061a8420890671612084c638895881f3032430881230bf618ec3f588d10ede04e438b87110ee20324b2187352206048c29680f90fc221d480781590c1a444402e874302b6067415a803b08be16dc0bd94e7131e15dc476845708da1b1c749415b81f21f84807860d2222017488794d109622e9a0acd4d10fc2403c5f88c37273212c402e413981924914091d4d12562538c5f94119a9a21f8406491030dae590c39a878b11de0354ac581730c2617f445983572342168c2c484ff007651345f883f509620aca07cd4d10fd62344064808515a20fd407c861311660314833876f0ee22acc38786c50716369c15940f981921e2c0428aa3010a1f8480780ef1446534456880c901f22bc40c8811180ba4e9c57640f9810a03bc51183f52732182ca27805d206a2b0a077c19d0191038e93b8db28193021428780c9067a03142eb80e300ba03bc3f78425222103be042850f01920cf49de8315210640640ff90670ee202dc498830a81c7032419e80c50bae0c6c18980850a1e4ef418a83f507820cd493d87ef221e0d7a064c0850a1e041c9de85d4810b032496e80c9010a0d7439692771d4103261e79247010b02143c5938b0192017407180c50c061b3c8338111118a233405f882d10324b0415d825707b20f6c9f69175062a05cc4ba4085819201743c585d701c6101c36790672722423446288cb067a20a420887ff00ba0c540428123065251f2071d0c1061503263c590c10616419c9c886cf28862314466833d2602175c40c831b02860c4c204829d275220cc1178347035a0c52051c1590192145406280a3083e038c2008427107e420c80c956d03fe1dc41b380b70d8a0c7c1c883970f5a19a43da80ef047204bc1408e2481c7032406280a316320a8c4c38107178e02e499889db07560ccc5d340b9880655b441e883f201e02e2065c61105c103260658401084e20fc80c908302b2419c0ff81fd0ede1dc46c480b702861b1409c87b501961004213883f20321dc4362876f0e1e420c0fe814303fe02dc82f90670076038c0648b0927ce2c9a064c0a3019610042138843115620fc80c90670ede362484181ff016e07f40a187710d8a056409c870f006620f411180c901f2) (q (ReplayFast.packedGroup 6 0x4e8c20d80110afa139c260827480ab18442fe863b0c72444caf8914d0bb21d0c02a8e1f08be316c15a8809086e315202ad14d0e861844af89113238200ec02a82b50cb210dc08083f3094501568a687430e8e1844af89113238200ec1bf866328360b7c92a80550c9e097c11f80d507de128c18890872b12059c07c847b208a1282251caa5290e2b9a250cda9195239a470b8e0306a6174a24fc4bd0aa9127656e81891549126e66882fd1ddd0f6619982ed19950f3e1ec83cf05e60e2477f449987be463224bc36706f6289224ac6b71139017602e87ee89270e24653449199520bb4653448f903639243ab8e82891b00b4b2f87570eaa39f2245ccf905c2341a244cf911f5e0bf468a44879ce20e2c728447b88ae11ea242cd0505c2344a11ec3cb04be4cb44f3869b0d32196a03dc297053201ec11e44839ade0ce46ba447b994e32bc1798ca8861b021c18681ce88df146c221446d85560a94069446b883a184c12889cb193511a607c826c81c3038427b445b835603e4732445788ae395417e8e6488af0ce41c58e4e88a7350419c8d468897112c1aa827b1995112e66783911dd908d66ff821f08960a3413b844f08a6115c19983911e123af47758695099a4cd46ab8f0509963c0c32a866d046a1adc9af87f90e7226d222bc44f06d632fc6668cdb08b6332c2669335191a335c22b84cb19a9115e34b8067043e19b411a86b70ff240ec347873904b5114e34d8453199a0bb48a78cca88a71a6c1998391229e3baa227c44f199e0ccc77e444f86160d54666444b8d3a37fc1468277089632fc8cf8ccb007a19cc9058c930d6a19d433b8cd519b21d3c66d8cdd089a1dd466b444d843e1a4414986b7100e203c38991e8889709dc1c8844b233e3aea225c44d07220d5434e80851bfe087c8cf8eed241635fc35a90450cea3bdc3a78ef9089e35543ba844a889f1a748228ef70e9e3be435a86751de6482c63a827706d602141a2844f08a614c457d84c10b1600da229cd7f07a21dd477a83090d220a4c17286b7101e1c4c5d5444f8b220814ab5444d8722467c77d444bac5e1ecc3d890ed207608d41498f2a887f183c878443b8016119221ac8d32c6204b2213c1ab06f63fc21d9c1ab0de5094e12985788387391c65981c31ba1093e6938fcd062a3ee2120cdd71bc60b946b1423b898e08ec7a0856d1ec108ee2b483b284171cd40d58760833b1fec3eb872d1b65029e0ce8b41014e2c349438620833b054c51c819d163a082c8028b0c8417067458e84012862067458e840103fa07fc0a180b729322cac11d86e6833b054c51c9391161a0c44152819d03fe02dc82d8c6d165506760a98a3927222c3418890830fd620fc468842b0ee21dbc1d586c50e1e377c120415382a62cac310819d0f1631b45a0419d833a18820a9c6210a2a029c586831f0116033c127905b0256024475540a78d9e06ac18b837b169d01863058403232e04a409988c5119e054c80782231ffe4e5c10581ff014e0184902424586f603e40d58fa6825304a48cb41c18632070418f8323048a00a421385c320ce2314813857901d5109e0148319000e0c7c191956d048b00a4083870509ae14140038245084d10c69bd83450a5108ae11585488853173c04a4425ab6614d2209cf750f0d0fee1fd8e651cfa0bb472a43fb87f60c741c48e4e87f7398c1798e5287f335cc6b782ed1ad90fce07c8d6e87b70f6c1f98f8f05da3f1a1f9c30b05c23e6a1edcfb51f0209ec7d642478c1e10bcb0c824687b33bc478082ed1e350f3e777831d1dd50f063d18dce872f430482f85a8803712bc00d43938956006a1c8c49f00350e2e250801a8713127400d437b8a06006a1b5c5bf00350d9e288801a86cb126c00d435f8932006a1aac4a500350d1e2da801a868b16cc00d433d8b4e006a19cc49500350cce249801a863b124400d4315891e006a189c48d00350c2e245801a85fb122400d42f3890e006a176c48500350b86241801a85ab11ac00d42cf8952006a166c4a700350b26251801a831b17340c642478b9e091a161c4170afd0aa630682a880cb0f440324095883e025207bc0f72cb50a4e02f8292857f0c7c1c840b18b1e02c215dc679058d0abe353802885470dec01440898c2a0222140c01722dd09ee24b801a84db13f42f084f884cf1714a78870a830b061427b42538fea26ca122d56d017213a20d2c2c320cd05a68d481a502d1090e29e8692847b1a1c0654239a2ca147c56c421da80644320caccaf1ce204346ba418d8a3e28548b281950319086e05480f281471c2c282939101e6419c4658829119e3ffc05187ff0b89028e1a0871b077a052c0ff834506b621fc05b822f0b8e0f1c1b580a2843319bc2b485671bc9084e16687a48413376c337856b1e110206040801a840b130487841cb9e26072c2b741ef8b1a164c26141cb9e261bb43778f2a838b025c0488026835b113400d41ab8d66006a072c0e50035069600e80170209066e1f1940482b738c471786ef1c55056629185608273023c0f64123803627c472f411183661e3c6f040f988d2006a039c5310bba1cb40b5874500e636fa078cc6b004d03be705912a81cb03c49828cdf091e3cca071c9c9139d037e26d801a81970b2400d40c9889e006a056c0ad01e502fe2bb85df0ae9028e28285c5077a354a042c5c90035) (ReplayFast.packedGroup 6 0x840e0893b0c2610740a3891f01be013c0e08613083a247c00a9175004201c419195d3063e11842ec87bd0b12221c3c482950dae0eac0ab86cf17122ac40d585c082af1dc446688ab0765004e0268012828f070449d8117083a008430980cb1376137209ec4130f0904d60d58e9081ef121c65540eb995a0c7465440ad815a3e747e483651a4502b60568f9306aa33ea056c27b0722345a04accaf092632b2032c0f700ca39541708e6480cb0d7c1898e4e80670cd4321822a800f086c0568009000e26241318094800f00240e080ad000e033c4c480650129001e0049443015a06ec1bf8007006613a413786ae80672414056400798da001c3548505221a0a74019883e815b086c05680091312051c0e0809b047902b60048263001202b40754033a10640643dc81fd03fe1dbc8cb8033026a055c38881be815b510c2e183f1081203a405688c709ad02b60e080cf00c90026004821a805306ac1a2876680130ae40148009020e574c0c0878d0186097c7118221015a16c49de8532815b02e4998402985721e341e18e4c80130ae40b38029131200242e1800704cd00261bf80ad2d06002417b8529029614ea056c5b107e214ccab985ea805302b44c48029027a16c41f885eb0b8650443f7901920ce0dd426b413dad060dd428286f72ba2181205fc0f9068e02fa08dc08103a903d607a80f281a34724053408b805203441dc85c702fa05d42f281bb03020edc0d5808506f6022c28286cf260242343b58551029202ec38b87110db21b74426408b8052022ca6182430a8e08742e140d182f203440a586610382158c0e094a081a305e406893bd0cc1034698086cf0a0e070436280cf03fa1f84807902f027a1a02061c3dd277a0df203ac7c900ea197a001c0db0186059c2fe8619083a44848ba91cb000626ec87f909512ba117c2ac801100aa034426e92bf09c218cc8c995a5249a45e4a70825f0736279a068d1752396015430c841d224217f40fa847301560bbc0ac8027018a0344319859680ab34fc239855e8007059c2fe80030c3218dc0fa8055097a154c442861902ce17f4001863700aa12f420e81f5087e154c4d1917507321d4a08cc34503563c6a02ac93b07f6000e0b391cb22ea036c06185cb0022000c3199179222a01541cd82fb0606294a041cefb1e160bf466e400382ce172c00880db0c32125c49d91cb22ea030c2fe81f50006032c230853f0bf212ec171865707aa06ac7a740038c32059c2fe863b0b96472c8ba841d2242533486991930c3e020c00784610b72425c33e800329f9036e06181670c321074b3b82cb2b3e448406d8119239603b416595d306ae145430c81f50196118429f84d30b5604bca4e83d5063e46fa08cd1cb023606ac71740db8bfa26ec87f9095229e16b409b81588187059c2fe8619083a030c890917f01b626ec87f914f0b5a41140ac40db8356030c0b391cb01da0b2c20e96772b3e0a8c28a80db1c5e008418f80cb08c216ac738837b15ce2ad483a840120dd03de7308e5105e639c2061c11903ea18640b385fd01ee17e429180c301b610748ba91cb1276268c0b28461123e154c2aa90d306de074c19283c3052e0e740fb416587f626ec4ae84e1078611cca35411983ea18640b385fd01ee17e42918521018610742a085430a7e44848ba91cb1276268c08c863322f2445402a8399056a09241164119a12e04648e340f782ce17f420e85f30976059407b845f0e4e0e7c2b041a39a2e0bf47d840f782ce06a40618165034612e436a84bb1d4e107430c895d01a607d407b8421036a4afc70f8497035639c20dac54d07020c320b2c4b9097617cc06185fd08c205942b087270e4a3a9c15a89af124506a62f993f50be625ac25d80c30bfa186420e91750f9206a40da815d130612f4869895d01bd06d603881b4818718640fa85cb21e2030c1658701066e24d206dc0112642036a0bbc51f0bfe1c6c82f83b12532232c0a187990ab606ac82841678052086a08cc9bb299a032a06dc78b02ce0fd415940118222036cac5811902ee2ad43c58357002105de088811906ae0cfa08cc1110bfa046427f91a08233046408891030dae413208cc11106ae044406d958b0f16440c01d801114322a6406c93e32b16004450c8a9901b2046445a89d7155a05dc557411982023612088c3dd02321bdc12b823f0232036c8ba878f0dee1b3c289852902221aac118874b2a6908fe1ee81190dee09d4349823f00321c2c39182a0847f1a4c1ee823f0ded09d618d821a84af070412b823f92da03ca08cc21b07ba14a4014870b1d72144c3c781191f2a157208cc0290e16033c045869313661fbc80c89310ee1036e08c852901b60f7208cc11906ae00ea08cc0db06ae289411f8275081e046213ac0db06ae28943c58011047f4e4455a40db868a036a0b3c5fd2b71036e07c817302ce08fc06d878b0bb5036e157837b01b508fe0b380f9247206cc11f831b21ea1e2c39185db1b1d08fe0b380f924720dec4fa878b0e16145c6c680f281b7036c3c5851682cf03e491c8e6c80ab18442fe81f5083a597488a91790d4221242fc87090afa0cbc8c0852b0a7e511427040118bfa184431d8011097e1b4c36883310c22073c04386e5058a0c4462d4011866217f43088639010e454402a863b1cda31c4008803b036603e424e8dd48023))))) (q (q (q (ReplayFast.packedGroup 6 0x1b248004083810619ec14482351c59020e33c86770c8e020cab590df22a216040d2941b035218cc27141a98cee19e4041864721be0694a0d91510f0255aa0d2d56b0b0215ec8a881a508361e143c683d3079a177414095c281070a241468679035218cc04141b5807a117442588532076439412a82371d860d4c6dc41a98cf60a246ff8277051a19e433a86770c96198c28b8083057e1e341e983cd078e10b421985db0bba185428f852d2b8648b414081a9098209a416f8e27007a37fc22e884b10a640ec872936d0caa0bf49178cbe835317fc33c867521e21384066934e834f126c77f41a58c664544043418f918649a20c1c499031d05f666782fd1df905a6323908082cb3ea417e8d0e82b332ac17e8e6082a71c6c7984131abe6021ca0d4071994e0c54727403989fe19ec33c867500e2137415f80b7007242341bd86cf09d100e633d80710002191c33a867906f60afc0b284ff02d237fc3678b870c9242040a9958528362c2c14d815908060bdc09890551b1200e20b4c4ff2b8a13720b2c35700e1054e3758152826755643ff407186ce03cc1bd84ff0cf219d433b86470b06293426e85fd238e12cc2fb816514fa04cc24b83bf00e228dc201942d0f9600ec2ac8a8c80e301c48e5893b22ea5334239801305de1c64546413381e618dc22492e526ba2a3401d87190266004c1288a3682cb0d9c27f88db01e505661df8e251c4e0a341b28ca282a73bd41708f048253000428a88f0824f019431983fa800b2d0c0bc8c0a8003049c0a99683024e054c18f8127000204a40028b0f266225cc08380b91731049e094831f00020c8c5c58c2b000a2d0cacb83191785044e0d58e7c800307043078001255101f6653835f195d00060ac807d0512044c13f8273051606ac000919f02ea32941b28e3a822707043198e4c80fb07042e5831902fa060c03e81ab0c1e044c0dd8165034a21549a981270a4e134a093c113037600140b48126834b39c40de83150b0e39920c3c3651ca9060e0e08633026905f60d581591c860a1c0d58cae82eb38fc1448e7082b3044c0028323063e0efc1de831902b22c945b68ba52b2e2fa20acc31902260efc094800506460c7c0ac8b431716216c5e141598632056408983b706460efc5d8831f16f2001416e8b3082b3105c0ac41659caa0d942434159866a0c6408983bf07560014191831f0e9235341d0920d04e209941398173034e05645838b5f02ca231480789b3170d0596191831f0382465c5c483490b59056618f83ab0d9e056445490190eda1d443ad81c71d2a34a42c3912d08ad056636b86f30eaa0d2474a4153877e044a094c12902a60014191831f160e1b3c0d5831706f62cfa0a9c129063e044c1df85b7000a24942158153107e210c4209083203221843cc81ab0ed21c3cb4181fd03fe1dc45858143016e1b141bd80f9257e11541c94129822650b418c811306460c7c0948b5f28221fcc3d48b8701d21b840a8c37b08d104a619181ab02261b3c8338317118a403ca08837b177d044e0a88319038200140ac85d10252029c18f817502ca044c58d416586f6059458091972036109a0bac00506460c7c5838b3f162e0dec431412982b207040a8817508520d04094837b0ba214540d5826f1ce20a2c144827f04e60c1c6558e3f1c0a386473b83b50ce2174a0bac1c102b20544094837b0ba20c8c18f8175081203a437088c7171206ac175417582520dec191831f06322d7c0b2c1ab039104a618f8165080605440e0851502520f4404d85fd25ca05d417b953d028620f40f4900f02e64e5c5cc4175920a05960e0851502a217f4972832318560c8c18c8bbf038205440d583230136145418f8b870812182c367829d20ce06943e688c5119a089405b80c10176403c81388ab024e1bcc06a86df29d208341738183030e23ca094c15101360c640e081590ba217f428a92e506460c7c21482f10b4617f497285d1135205d439681ab02522e245f586cf02c904a60d585a30a36465c0998129119612cc0a182d10f3214dc3b484550756471c00981e90462552a0bacb8b17da1b3c0d5816586861daa0a8c319064600140b28aa1063e2ac4560840902a22b9a0b2c31902ea24140b2417582ca0c7c555826f1569059618f800515320c8c550906711a2211c8868319153505661a881c082af319462f83910129004e0098fad1a260bf47c741479f960d94692413f86be0e2c68741179f323dfc1998cf481db4704934878881cf32c472b82fd1ccd036e65c8e5f009f0bf473640218042346c67983891a4900860108f97059e3e7a010c38b07223f6200ace052ac600f4676401380263e0418a8cf680270d9424240058042004c0d581c12ba647148ba893b02e6045c20e82a30802184c0838015077e0214835937f03a222fc362884102921cd426e85950bfa1e2448f81d509be39c470e80051cc9005600981c1002a0a8c200831f00062adc3de8a110f9500860d58013038200548e580d5083a0a8c3098323009e000c3de8020809f10041df8085084622fc41e8735204e42843c44021880241bc46390748027471419181c1063e472c0769175083a0084151861303ea005449d81470026247c06f804f0f86089c09f85d901b6130c07386cf171609145c340e78ee2055c07388cb0dae1b841d58799277e30ac39a8028809f) (ReplayFast.packedGroup 6 0x20c33d86790cea19dc30881d1026200fc0a791cb0486173c88980e31dd100fe01a8025006203cc3089582806b009401880f30bfa191c017847d04f20a2c33c86750c6600d4260803f008e01a4524804f239628b402a8a3f01d2074a034c6770cea19e433d8083004a00bc1458279006203cc3198069006a00fc260862b0bfa191c23e877f009e060ca0d80ab0f12034c01b8fd70ff6083a069c73501a63b0452a963914a1034e079836b010a0d1401d85590b1e04e451340ab87be497a034c78b01e5011e3678046806b009401880f30c66011c017828b010619ec33a8677006a354c6ad875d075100d6018802501e617f433c867509c212ec31986771a7e00bc14585e70c56292c01a806921c603fc20c82172c22109201ac28b0bce19e407986330cee19d469f8a4b06d6191c23e867b0cc637fc01a81d28063191c017847d04f20a2c041867b0cf219d433b811d0242026c0558515006100d601a8d5880631e34a238030815700bc04d828b010655fc28a82b91dd1011e33b86750cf219ec0418025005e0a2c13c864708fa011c79786331de63c0c1768f1c80ab106c2368304809f00fc055806901e1011e079809b008e1e3415c8f70808f0484a23809b023a55fc018c13300e634fc95f84110bb6011c21c85a109323844070402f8cf219d401790d501ce009401880f30cea19ec15f802f04e6020c33c8677009e3b6477b80830cf619dc32486470d9e1c6c38c84c90b52523c37b82b9076e0fd40198506809f19dc33d8083006200bc86a802501e619d415f8273009e1e3409986bb1bfe01541a78cc905fa3b6a02acf0705fa3362018c02f0cf200c42d18633131e013e86a804f197100c601790d500a900be01280830cf619e433a86770c8e279c0008517006218cc08b920b2ad6437c90b855900a607c40da81a501a6035c7038dcd031600ba0dac1f1034a325466181c11a3d0696042836b144d045e323808313ce000428b80310c66015633c8116805f00bc99e92148063191c04189e70002145c2fe867b0cf219d433b803122ae02ac083805519f634246748cbd198e00f490a87f92076220c91781c3193d0156113822a8063191c04189e70002145c33d86790cee00c402a8107849234ca02ac227045633ec6848ce9197a3264663803d242a06941224031810619dc33c803100aa041c1c8875d19d1041e3ae8f3c80ab34cc1c88fa2806319dc323808313ce000428b8679242e009433d803122a204c2018cf9d1a463d8c7f18eb31bf600c490a87912c49009633c802500aa06d408385171c464354113822c836b015401282791c45015601281070a2e19e4323863300aa09e423e8e1b1c2e0bb470a40558c66015470d8ca10722385202ac63321aa045a012c1070a2e020c33c86770c8e08f43198257004a455c02a805f05163c8478382ed1ded015633a8679020e145c2fe80ab0c8e455c3158633049a19ec33b8663038e0a2c6ff806903aa072407f82df0832085cb08805506f226a43ae83b51dde3bfc4f680670369071e33c81070a2e18cc3239157022d070e16f93d6822f045c656898f05fa398a08bc49107220ccc7274025847a041c28b86330cf2191c01281171ada32441c88d72822f0a2c23e81d2804b08f408385170bfa020c33c8677004a045a0e0c66319ca33bc65d8d1b0ea200f4690844d0eea347208bc633091e034c01680d70eba32b44c78c6502120bf46a28e630982230cab540d79cb632d41c88e8281a7390465283911c75017e112821e804b19dc33a81070a2e08f48e5805f04ae18ac319824d010619ec33c8647051611f418481d503061dd43be82ff060a503c15586570132034c69f8a930076041c28b87750c66071c1a28025070a3c8a02fc05f04ae041c28b823d0c66020c33d86790cee191c331941b13de045c149880721da035c0e0828b1bfe07541dd8237007a4bc20e0c293100e0b94348824d0442041c041867b0cf219d433b86470cc6279c19282b1038608940e087110929070e876821f0e221c6c44e82330d6e3ac206bc47d2ad6437c90b855903e2035c0a08a96822f045c23e921703e2070a08bc2510516045c7408225010a167c1768d0284af041c28b878b047909467828ef505da3c7a0e1c1c301ad02ae05980ab09c109267d182fd1f8109166748d311a6633ec65e8293007a40f211ec23d051638e20a7c5170bfa56b431c80690392464c23590d306f2053a121c08327d257c4a0d93b9047f077c8ae9202847b041c28b81310cf2041c28b85fd2b5a18e48a885a3045b32e4115c04f131d089e113833307223e12113cd0905da33ea112c22519ee0bb4682422586660e447c0421f9f363ed417e8d1e841f31ec64082ed19110096083820f01b200945be8bdf125e301a0eaced91db60bb476f41d39b0635fc1768d8083a3020c88194d92835053e0a7859683933f8487184e081e303c47f041c78c6613620e0c1c11f420bb47df41c183823df479d8ead245e0d3c9e441c185da14bc7578f45069e11420d2c7f9207606920dfc06708e906f60de8f8719da0ccc7bb41bd837a0e4417e8fa4837b33f41768d0a82cb05947c541a99d920bf476541a5a45e0b7ca0d408384ee0a2414680390cf619e433a86770cc637fc0418eed1e2a112c7868ebf199e05f48738ddd1e223bb410f91511e2e1bf434a868b03b2)) (q (ReplayFast.packedGroup 6 0x34dc265817681bb0154356805b015203cc00086cf0f9a037418b405b879a049202ac3cd0309009600680250506015485183f701990156006805b00aa1e34b27812587a6057a02dc0250d9e3a5c3678015001a00943c683d30d6a02a4079831b02ce28342ed878f086206cc6fc40258cea00949c486b4804b08c405480f300021aac1ca400d819a02a40798001001a03d411889e6801b02a40798001051e02a407980010cf60034067805b004a1ad406986990f05009605480f30002033c012400d801a048602580cd8f1a015605480f3000238e2025c0a9264603ca006c67b02ce02a40798001228a092c025800d0016033409290e9020a17c4090878d212a4afc02a4121881a023207ac0a901e904760d383d90722333208bc44f19a20c5477f410f999e3c34167844f2ad63c3a083d54900ef000404b807681af0b3c78040ad877a0edc330404b851e0a5c02592ec811f0b3c1648cce80ff334c78783551e35010691b844104e2454a00cc04122260064083878d06c6145a020d1130032068430785cf0c6208441e58c6f26ca49f432e804111ca17cc0474019a226035c2e781070032026c05680d70b9e1734083801903c61e346d3807f0e8a39da083c3c90f19006606b85cf0f1a035c2e790c1020e17340d0801914260a541d291450b0a032a00cc01921aa097c065868705320004079810103560652083c0391a9903fe06982f90d6903c61aa830b04f633aa073c36706f645da06bc805034243543a490fc81a7005484c40ad94162394396407f86ce03ca03bc049025d01860a09192809f013c04f8061148a01dc50c807f1496465ca7988d11482211c472958d148501fe0308a4500ee2864027809f01e6282c52187b511b101de0568061148a013c04f83bf01a6147c07985cb00ee28b4998883d201e2924a1c860d148608546a6817300fd01de07987310f6a01dc52140d3877e292c8cb88d1108e413c33393311486290443d8a2c815b013c04f80f3015a491452540ad80c22914027809f232e234442380ad1432444c52183b52662429c51640ad877e514439a80f3222648ac52183fd11c50186027809f00c2292c0568a2d01e6034c0c88a4281a703cc87d8a1925ba111452040ad81e64c849c58a4314320edc3ca945080c303cc027877b013d013e0308a45009e292c0568a4101e64b743e08a18809f018452280ad14820fd42b280f30c2210443c59103009e07d447783010279013e0308a4501e602b452092dd143217ec1fa8a2d02f6013a046c01512b9013eb21878b0f5e013c8c48dd480c30234516840300c202f2046c08d143216dc2b2917502e624ec52480f906f6398c7368d77021d0236079926f14860ed439e808d11961e64014408d81e649bc5218feb149618440468a4102c6174420e876f0e1e157c48f8345035624ec0298a48811b03cc30880ad148a023482f8a43118a09744168a2d10e61074a5940ad81e602b450c905f11960b443e2835d149502b61de85b70e3603cc4819642811b02349de8a18811b03cc937946d1459020e20393a480d310543f0406781aa52d201ec06b0079018e0bc82a880b30a944ab830480ab1cb43a281068033001c00c821a80a703e47d9404f8f164962023c219041100fe25e804d0aaa552201ec5fb013a382c2e58cb680731a6401ac0150d6900c6000812e804b47c43c640158072009433c801521aa09e41398068805f05647284015805e19ec01c80251c0a020c33c86750cee191c00a8f511f163f44767803d242a1fe481d803108fa455c6878d911c12018c3ba8e948063020c01c80250cea00547a886771fa219ec70286791f1600f490a87f92076059414580e6802b00bc0128083007219ec33c8677006a506c3ba82df002a00c401f804e80633b7479a8f3f051600c201fc04700a60a2c01f84890ff20e1434a941480a71d4478b40479e2a0a2c0094015806a506c16f802f0eea19ec01c80251c0a020c33c86770c8e198c23e956b21be485c00a856500a6034c02a8807101643b44328237008e3d546f48f570d2a1bf41c6873e80ab095412c86951eae0e0c6fb40358cf600e40128e05010619e433b86470cc600d423e9157242e005402a805900ce018c6c38d930bda3592033cec71da233041c88ecd22a202b2031c2931a223d4c70483911fa645447e240599d923e341498d8a80ab201c876823700aa201c8768237008e3d547638ce31ea6361c6f483910d6e0b940318f4d22a23d5a023c34f1ced00d633d80391c0a020c33c8677006a201c876803f0516011c7764035810600e433c80e70516019c02c803480cf06a46604059837a019c67e8fab00b23824348825b091247fc1bf80d71be5019e0de8067110645ec046837f09124fa42c48c9d05fa37c2073cedd1dda3afc77e82ed00ce220c8bd8f0d011a37741bf8f1701af16249f440d39d8e3b44056c7511da50156ac38f34805f00e4012802f00023c62017c039004a19e410d802f04f2435402a406982fa3bb202ac1a31f2500be0128083007200ba027cebf03520a2c6604047807a3b7490a8f14807f381400a8013242a00d679a8f3f00630bf4671402f8cf6381433c86770c8e198c7c98ed51eb200f411b87f9207604c4017941b05be48bc7d8847d22a202b2017c1cf222a3f5408082931b290096012802f04f200c407980350516) (q (ReplayFast.packedGroup 6 0x69c1148131057619fc232864708fa01cc09c84cd097a0d840da8101016a1a1c0d487750606577414841b5804e25a43af8325283606a2098c1250262147c01bc4bd006d06a67828f010dd23c0a0d1c1a31e85069e0d381a9248203740da847d091a1d4c1e8872e836b0374088851f218e075c4a141b1819a11020d4c1a701ba0fea0d3c0150d6a1a7406980dd051a0a2c77f802d0eae38f20d1cf3307123d020cdcf37063a3cca0cac69d0069064e03981f909dd0646088803501a636ea0c5c51f218d06160888524830700d40698a08807b015c0764007807a001a094c129000d049e093800683035684003417d887e001a0bdc7af000d05e6123800682ef0af400341678322001a0b2c42f000d057e89c800682b749e4003415989ca001a011c023000d007e00f8006810f021c0034037806e001a0aac98f000d054eaf98006829f18d4003414bacc6001a0a4d643000d0516503800682831564003413da6ba001a09cd2e5000d04ce8d0800682634914003412fa26e001a092d155000d048685e8006823b440c00341118c1e001a07fc629000d03d6313800681e7172c00340e18ba2001a06ec5cf000d03562fd8006819b1e2c00340c38a2a001a060c63d000d02ee31d8006816b18e400340ad8c6e001a054c633000d02963188006814718bc003408b8c5a001a041c62b000d01ce2fe800680db39841648e6480d30c2c18e8e7080c7018c777838b19a1018e16783891995016e000815a80af1844003405583f6001a025c0070c22011e20d808c8067142433f402586a2001a008c31306723452004ce411b8e15a471e4007802206ec0128009000e0fdc05480f3000253d4012c121002206ec056802507aa527a012c007015203cc2088765000e004405480f30116009401986c5019e001c1fb8167015203cc000884f05b20b5c153918a8067048400881bb02ce06043b89301118a052c8078661222218340614025815203cc0008dc4800f011c01980a901e6033418d840d0002009462d801103761dc498091c9118a050c8078007018611c425a83f5076e105488883cd064e140415b8377141a0dca003c0cd006602a4079831b004a1dc4462900f119a22ac980814300224ef4023808b000e00043069111040e198406a83cd03560dec37886d709e6494c18482ad07c64354a248fb6808f00cc05480f3019a0c6c008808b0002009462d81bb000e059c2e38181077247241db80a70bfe0f340d5808506f637b47b28f5b1e9e1e840d940258d9e00440b38505219a00cc05480f3008e135c18d85071382132488887ef20321dbc387808b080e55d40a186c5210607fc05b92bf08c2117c000840d00d216a41fa86cd0d8e02d400383b70356016c63c819b04c20092019c1ab00ae0334025801100aa02a48e486070d9e03841fa800701e600047938ee104620edc34080830065015e025926d045e012c83388cd11561b3c06680110376001c05480f3000206ac0428f1b1e4e0c5c37985db04620dec36b8d4d01860f34036404b8d5e13a4382804709ae059c28280a90022443c07486e10fde1fcc84190190f5249940ff876f03fa16a43878143028a05246d3850706f6018c13680a505aa1ac2023c41f019900460238011019a012c2ae81670e1602a407983ab076203d428986f706360d0c07040478022033408886150822012c2ae905f11961e6438d80730a3e06ac0a987630b461cd47428ea4802302a40798001019a45840b380cd015203cc86080110636011c28285070b520e5c38d83290762231494c929f105a050c264889b03261812023c0cd008e430435d837d0356419c46688ab06f61bea023c0cd002202a4079831b02ce43040038001008e171c38a90670d9e1c6c46288cb119e403c4148fff01360f4c14c822f08e21834051820106b60d6405b80c101760f5c1958def01aa06ac106817300ae07a41b88d26814702a40798001000e0f4c04d82990e3643040b3814302aa111c0f4861b0b9a473c0d592fd28b23f92023c0cd000e02a4079800106520ec4367871b0ee608bc04d83d30531004606680a901e6001c00080e10022026c1e98299045e49b486085070b520e5c194871b07624b2a008c0cd015203cc00091e507c2102c1e480e102ce430400885050b520e5c38d88c51196403c3cc804702e626cc2744047815203cc89483a30b46082a008c0cd015203cc00080070792026c14c822f24d900360d3811d07b23baa003c0070d3e00d2003c015015203cc00686b50d321944069809b051a001c0b380ff0bb610c400880a301ba0b0a008c1670f1e06cc6f580f50571001e0068011000e005414686b501a6194434c869d008e03fe51496050f19011e0b381b30bb6011a003c00d000e028e00a828d01fd001e006801102ce001c3c68417002a0a3489180d32c0a0492008c0a9013603ca003c173000e059c05480f300020c6c20591e3250a061488980a30022030c280840904a639742d44047815203cc0008dd9008e1c7a092c3a101bb0cec0d84069875e0ca4034926481071af462d91d4804b101c1db80a901e6000488895750fde1fc40a48145203249ec418876f064e16ec38887b9071e0a7c357400d819a003401280dd21820f1c1e680730506059c05480f3000204940c082c1277a1fbc33087330105049686080a901e60444289855d057e) (ReplayFast.packedGroup 6 0x2ee05d80fb80ae075205dc1810076070404c80e101f64fa405d40fb809a026407a80e12be2048ca0d82c681770b1c091409981a600e40a9404d80e6015c05d40418082081c0668441009a0a2c091804d23720472026c1b70082033404c804d02ee11ea026c041019a00d434e80da8083081c0668441009a08040db80e103f6022c07a804101f600d401c9549234609cc32981fd097a07a499f8803121e17e207dc099040208240db80e103f6081c06681f302b21cb40268041099a1a1c10080fb07ca00ac0f4959f0202042207dc1b701c207ec10380cd03e60564396804d008213343438201013210f491b83eb005607a407d959f021105661fa834a821332e40ff957d08a6120c08487fa808306dc0668207040202640ef804102b100be017819500f90826a218158840f08041e4809902b101361e9804c84030b7c0db81fb015207f20ffce8d1cd20ce465c41fd87a61b020fdc073026501a6469806883f301cc05641f387c21bd20dcc3451e3d06de039817a826f04dc01a41878126119c06e811101aa04e428f90b12bde075c623416381ba04440c5846101d504e60dc8037030e0384012816303f206a41e8803b03da01ac11481f3010612f42a9948f04fa0d1478d81b71e4103ae09c818c818303ac06041b987a20354070815b006e3a2c4698e871d220c74736403781c203541e8803700ae02d201bc18702c6038406a8e8b03da0a1403583790452151401b812e830f058c07090c70abe061c0c585ef0e4e07e41e881ed00d607ec01c86b501a619449df83ad037107ee0fc816301c2062c46980d5218e17bc09380b483f3038474c41f381aa038409741f1944a58ec54641c78a4e071a0b2c0f302c9075603980b482af147c0c88156839f176401240bd8806362405e411785ae0752036c1cf005901a60368069022d01b60368e6283b304442cc91bb0b3507561d4804e836b06d404a407183160094af79611019100be038802e83830704016413f81ba04f4ab5807c81ef148438191a680fb03dc09f807c839f57a46e241c1a38637520d8cdc91b9e0c4c6e5415d864a018a0abc0f30129009e0a087250a3e03cc06a815d02c625ac3808111018632dc0c880c9004e055c2fc4027897212ec0f28477004d061e06a815d1305043608681871e7e0b347a1418786720c547a7416d835639c47328315195d00460088fcf1a520c547dd41478356093a065d59f019504fe07b82cd030d04ee0e0813b062a34aa09dc313038104366718ce10626339a085c0c3000238ac71482e11c4d0316079843480e301c417083651951007e061801e80f7030c000807a8143030c03b8464809b00040d840218042028465883151ce500860108e6680930124aa480c509a500c607f81071ace00c2015c08b01ea01342a784bd1c6a17e4325802b0276037429540a1996200840508e67066639fa050c0a91d2d00ae0269552804300ac22a8195004202840548d2f071602a47f340a1832a00ac09f8146805706ac050810b03aa435476b8c6903e204f4acf91511bfa3a541c681d9100e202c87687d9021a1594088857b01e6461c26986871b82357475a917d0056198c323823721be0d040b6410d83e2454474a90d51dae567c6fe81d9101a11fc63481cf1f96074cb18854f1b3a3704086933a83e3435476b807318d200947ec83551f9612f40c78e9503e248e401d856b1bf907c66348565022217e42c68dfd071a076440587d9230e1d3c6e0902b1fc907560858c692ad643a400581312a91042e0d581951f3d02860d58cf31a4a1a7433c8c692ad643a486a91570016331464b846502fa12f42628d0f191e042c99a80a109da34b20c7c073097a063a0e9d0e103a611e209ec0dd01c204f487081d38c8e10ea0e7c08b01ea12f40e785f90af6438423c80172a3500460088d07059a3eba00fc0ff003d0746244848b06ca0c547c141c19f7a0b3468441179cfa0c4c737410f822e043a06bc0d70381073e06a80f508b1016686a805881af073c19980d6839f333418e8cd2832f319418e8c60812b02540cb838b059e394a0a7ce9119720e2c72f40c1995e39f41998e64803f0304070814f003d07267448e730626399a0e3c5230bb1070e5178a5514b6100cb1d41c19e36334419c8efe837b45748954197832e02520d1c325079d066e0cd81a2836b11f41fd406380c63bc478d839119a5065e73e83911ca903ae07582cf0672398a0b2c11101aa32da078c1bd01e206f40da8cef05c233fa09bc6990d361944323800102ca0a2c144827f038204dc01d8145038606b209bc1f103e604dc2b2815301064efc04683ad07d655648e7816f093e06b20b2c69b02ca57b40cb41c3aa920aec02681f2832f1a6434d86510c8e04bc144828b04fe015c9df808d075a03540f881f3038255640cb41c1a12a3a2ca8941b5837a0c541b28f788353024c23380dd00e6069c28f8d392bde04e40a2419b83363d6c1768f388337119c179819a834f069c049846701ba06a414680d3051600b40ea87571c5906a606e81a70126119c1fd41a78126119c08880dd008a0aec33f8073016a069caee82870eea1c1a0d3c0dd008a410415d8884827304444a5858f0325026603980dd02f5024e08880dd00e602d40668093034e08a404c80dd02620aec8208139050e221209cc11101ba026c85380990126)))) (q (q (ReplayFast.packedGroup 6 0x3cc04f801903ea107403a808d010601945338461013202846b3803327cd01de00080070116013c03b80110122289ca2e87bb0286040c50f40778002004403b40918002022c0278007077e4724000837514ea0ffc7f7903120da557c41f870f0d8a02dc841942927cd022e00080070022006404582b10b46107c47c841d0006289cb4191970756038c1dd88c5015e097c50e887506d254fc87b809f02e61cd4838408b800223e4512405d8002241451b40198002001c00c841b0116024451b80d100020172048c08b000e000420183bf002250b4998803b107a03cc111809703e1022e00080070032106c0088a17144a100c6c48a2700bb03cc041809e803300040088019142e28941378a1a80330004008841f077e06ac00c8403285a00ec07981c3095a07c200cc001146e28bc370837b0439001e000800700ba022c53e837b00ae000400c8a21010a105c04681ab222639f40548e708117000404f800700ba022c20b8a7d00a7015c0d5808d068a03b4029408b8002027c003805d082e00445108a7d01061f0453f408380ae06ac04680ed01f20dec0328c7f1c3e3e9a02ec05702921d1c0b380cd081601cc0bd813308f20234806806507ca022a003c029000d016e064808f243900a606680ca800f0004003809f14de1cf402e8a21076e05fc53e80bf10fa00a2003c00100ba28840718007000206ac0798082800f000402e8a210356038c02d81f522ea001c041c5c114fd016e02b8001144202140d5805b0836023473e405b800206ac53e8a550202016c3708d990072365a02ec05700020174519841d214e408c04f9631011a116c53e405d800229bc203805d14fa02440d5808314fe1c641b5876f118a232c8078799070e1e9a041c057035606a40088083030602cc633849f012902460008a7d013e03e4061809114fd030e19e846e812300442038189272e1fbc4a78519068a110a02ec00114de101c0088091013e31640c4939700ba29fa048c00114de101c0d4812514fe2a048cb8a7d0c1a0f44048400780ae000400380f30262055a05cc16502ad02be00080af143206ac00086cf092e0c5a057c001083e0c940008057003200ec0088417011a0462020c04122e9009e01380ae80e303cc038404d809a0db2059c04d03d502be079818a8147004409040a18022469204cc0112359025e81980b88123004417a402381aa008a03ec00100de533202dc00100b628ca03bc16b0339016e00080e9035d012600081008063132c574402583d6277c0b7401f80020a3c11a8116803b000428f80f30376020404281ab02ca064468c401390b206fa000c013019600940518091012e012400f80c3000210d4840857b22d617e400e81c5016600c200ec0c3000200940098049086a02448db83a7003a016c06789ab00aa04a202dc00101860124840865100b6191c36a405b8026024402491b70002030c87481ca8027004c061807d00920004061920b02590126009810a806302bc0954013803e009400980c300ee012401885f5038e00cc4e880c7038900c6000801f07da00c4061805a8093030c024803102d9007e01280130222007c0e74049804a030c00080c5018600040b480a08063030c0838025003e00c41f5808c8063009400f853f0326036c06180490132009401c80d301860004018812b01224efc025810481b700041f6408b897a022c07a80111c3e10142fc40cb81961ab409a40cb81323a4205dc04521a502960128065037a039c01d409b804a0572049d11d0d0617e42a98170811f024c047831d06723132049cc87189e0ccc63f408f98fa0b3c625406587f601940548122810f4cc4201943680ff015ca994005a022001203dc1ef247101a6034807e80db021408d4069811e33441668f0c80834efc8e59115016202cc0529036805f0774026402b802600ac0d4803a805700441a28e2c802b075c0264013804a004600a80e101ba004400980930072034caa493bf239d004e00a802b0152021c0f080e1005e034c0ca830703a203943a88012805f005401580a9010e032a008c02b015203fc0438417011a01f402080e1002a078406e802b01fe105c0468087015201ec0ed86872b3e073414a8299021a0e74192801102061d443968146805700ac043809900d100aeacf80158126065400a80d3010e0384017802b00da0a240f4402f818602840174093810e024c054809b027a053a04dc0930152021c034c0691971024e04380e101ba05b40e9807c810f077c043408382c6058408880ea80d33a4419c8e6c8057037401580a9005e04fc8d1816c8057168c6388cb900d200ac0aa80db071655ac7484069805e39ec09f91a30275013602684670126234a026c04d010e026c0348083014a06a401d81090782084c09387750996065c05d81ed023b0a1c3834109813606a401d808701cf034c10940bb897a17e424f92d280d3021c0bc80bb01a601a205dc09b010e05e4109803a810f026c06e88d3009a02a4043806501a60a2c036c0dd00da00ea043c0dd11a6026c02680a903ce078c07082bb22c613d40d888d30576010401d81c90d0e0de4043802d0eea1a941e280e71ce9021e2b69622809b013405d8109010e03ec07080f502a60b1c08e93e882a7042406988d30245047649b93d325a2064a043c0870177026c05d810981ba024c0ad84671abd) (q (ReplayFast.packedGroup 6 0xd141b58757006605142ce8c2915ea05cc0cf81a1001e04dc3948059010d004e0148e631c36080c02a807f009235cc4de8041176a09740094003803a000a02bc0570125018e03680028003000405d4061800208fa02fc00103790176000806080b700040b2405980ce000a028c0570119013e02b8204808f0d9c00140458102000a021c00101f9010600081ae807f0664001403b80ae0d8201bc9ef000500ce000803a806352ec001402ba722000a013d3790005008e000936a803344bc001401781b2000a006c05709fe07e2005c05700e602b406080950b1a4872004c057083a004449d808d0181001e00b81ac8007001c20f80030012002c00c8033001a147c0a08191004e1cdc0da400d806e0032010c0010171006602b80730032000c056401980ae000400584610012000c003841f00e612f400c801f026217e42918021083a24ec1b7808d064a035c01590d28043000404f80070012013c20f800300ba008420d877d064a06e437080bd145d0086000800700060024027805d00a6027a00fc05707d602340d58c668033015c00181d4801b0064ab5804b0019006602b80c90136106c076400b8002007c0048019009e000c00581830046032406f84cb0d9e0082011c0010046007c004804f0d9e008433f823126e9008e00f80190006002c0c18094803f000400c800b0012000c0d3801f00de252403e81d905d2511a00fc001001600640d3801f0012001c20f83250006060c0d184f5008a1194a0d81a52979007e0008019034e000c0058007083e106c044847d0b3a1d2401180e30d0e56dc022809d2b1209840658775061e0c24143940f023d006600080090006001c20f8073013e007c01b804508ca00c400c804f00ba106c02940198002001c20f80030012007c01b804508ca13d415d809f064a506c0158019297900de02b88d300ca0234000841b083a0c9401580a4803f015c0048003000e107c00f803701da106c0e9809a806f001c20f80030012030400fc0572ad600fa005c0570012000c003841f001648e400f8037007f00fc0208047001b0004192800c8083000402b80730cf2012c0b8832518b64874087403f8ca600d201bc003001648e4060801f801648e4001801f016200dc0698064806f015c0358073045217e425e80ac803f0004035800b2472000c00f80652b6e0114047809c803f000401c828b00fe00ac077400b8002015c0048003000e107c005801f034e01ac04e94cd008a008c54980510012000c1e7828722d207da011c001000e000c20f80d30e920f3c07182870335007e02b8007083e000c004800b00e6007c069858f00b6037a00fc003003e00e4060401f80ae000400380090006107c6e1832501ae003401a86872a9a1a7c118801e8017000402b8073090201e490b858d21be46dc0448d4d0f124efc19283eb001e01a42fc84bd00c5002602b80030012008c0ca80370016120491c80790b1a1e2403f93bf07be0fa41f5800f012a1a1c03d82da801f00040d387dc8017015c000803700460024003841f001e3534005847d00de49040d395130f1202748c880e3008654bc196400b8016000c0118017832a0252007c023032a022a005c0230012074c00480370006008c07d81951a9a0614a908017001e002c23181d900ee020a00bc0230012001c00190d5032a00dc33f84650c8e11f486f801722660214343829500ea0f4401240378006008c07d80090efa46dc005803708ca506c1888058806f008c3518003032a06d2011c057000200240018023006e023418383e707be0fa494087fb007e0f6c02f828b050a352c055403f80ae01cc343954d0642132c0564037800603040048065000656dc0118884806300040fa90d301461c341a6941b0081008e00480030046019400180090046057c3438031050e0302011c057011a0a34141828907be0fa416980ab2a9a133c078400980ae000c0048071047255ac04683df07d2008c146828305120b4c05584cf09aa03c2011c05700e202341f583e907be002401c93bf00fe00d400182392ad601cc04880ad006e04dc39b8023007e00540d6402380ae01cc056855f00464d42048c001013e000c003841f01c606cc11d4071801201c4041408f805e07da045c001013e000c0d583451cf9020e001875280e30004001800900e2027c02b807100e602b404188d300ca12f42a9822900d6084a041c05700e602b404583fb011e020a045c05700e602b4076809507d6020e2a2921c80e3015c0008145031a28540b291b702ae1e241f581308013015c00080090e92001c04180d30e1e1cd40018073016a1de43ba8a0508be1a1403890d512c6490414a81ab21a20eac3b18a3b2515002602b808301a6000c039926900ca44ec05a80ad02721dd425e89e30aa6002404740838116034c041408ba4d20504065845f1409020e02b8033000601cc05a877513c6020c060800980ae00040018007083e059404f806508be132c05d83ad037a038c08e80088107015c000800300e602d43ba89e30ef2001c39a81390106061c00a809f00ca03dc22f81e527120eb451d808b0002001c20f917703560d1445f408b8002027c00180528107000c0604075800201d203bca0525a101d651387bb143d00ce02b800303f1006600085b723b1000e00c801100ee000c000808b009e01dc9de800100ae) (ReplayFast.packedGroup 4 0x2c01a869f01a600e402280850376032c00a804b277e01fc1458049162e017c0028240801f0efc21588410f321654421886103560114031800300361d9c2b680328017032c005837b001e06ec00b8203010a011400e8020801f002c00b860d202e032c00781ab00e60044005837b040604bc01380490836009402881a90112455c06040278022002c00b8d750042314c0ca8137068a0fe42668031006604c415d400f8016032c0148017040606ac00780a9004e01245608d750dc200e46bc40278356080c00580170836009402880891aea455c02180c0801f002c1bd8203001e012c01f402580a600ca011c051007a0192010cd73015235c200ec043002b32ac0548cac802706ac74881ab1cfa02a4007c1ab008e39c2005c0cb0052002c00880a9001e00cc0798013008a00546148047029a32ac02e8daa802b0efc02381ab02ea38aa009c01115ce09ac57a400f8196002c0548029017a1594008820315ce011c02295cf00c232aa005c00f0016044a003c073025e013c0be8131097e045400380150041002e039812f010a0d141b580330026001c06084cd097a002c0be8023004e3122005c073025e004c00384bd0076030457a81ab18ce063c0058753009a0092009c1a900b62bd2007c029040600e40698195006a00b434f8013010a))) (q (ReplayFast.packedGroup 3 0x319c1b58006801b000c014800b001e2c5c5508011001a06ac59f80370dc21be445388a9216a40640a8905f0ede465c0198b250e1e052c0534007800e029a007c00b001e004400a841b00a206ac0098c6706d60d14053800700650056005800f002e029c09c80470356002c6368b13002a2ca200bc36b1b12004c1fe8050801f000c0058aa506f606ac0158c6d15322a740078a9b002b1b8410e400fa0fe00160af80050b46004a002c00300160044069803900964efc552804900322a6a001c0290016000c1df891d008e0214009800f0072034c00a4003801647240238085002600e40698005000600569df80a6800b) (q (ReplayFast.packedGroup 1 0x12f402b80510022002401788848003000c002841d1276032c02881270152000406040038052000c005800f167e003420d8aa1002206ac02880251cfa) (ReplayFast.packedGroup 0 0x400f8003000a1074853802300e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37003 : (runProg 6 (evenMask 217) (s37003,get4 s37003 0) p37003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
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
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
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
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h56 h60 h62 h64 h80 h84 h100 h102 h103 h120 h124 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37003 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R Z4623 u103 103),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R u29 Z1555 29),Z5633,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,(R (R Z7400 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z159,Z3735,Z159,Z159⟩,⟨(R u84 Z1029 84),Z4853,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1817 u103 103),Z6590,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2555 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4032,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1190,Z5208,Z1190,Z1190⟩,⟨Z2035,Z6850,Z2035,Z2035⟩,⟨(R Z2916 u61 61),(R Z7654 u24 24),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z524,Z4370,Z524,Z524⟩,⟨Z1362,Z5448,Z1362,Z1362⟩,⟨Z2220,(R Z7109 u24 24),Z2220,Z2220⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7738,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3542,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4740,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R Z5709 u100 100) u103 103),(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z7421 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3774,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1057 29),Z4926,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1834,(R (R Z6780 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u113 Z2612 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z392,(R Z4084 u100 100),Z392,Z392⟩,⟨Z1241,Z5230,Z1241,Z1241⟩,⟨(R u109 Z2115 109),Z6867,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u62 Z2964 62),(R Z7670 u24 24),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z548,(R Z4437 u103 103),Z548,Z548⟩,⟨Z1408,Z5494,Z1408,Z1408⟩,⟨Z2241,(R Z7171 u64 64),Z2241,Z2241⟩,⟨Z3327,Z7760,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z923 84),Z4800,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1657 u80 80),(R Z5817 u103 103),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2490 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3866,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1127,Z4968,Z1127,Z1127⟩,⟨(R u102 Z1954 102),Z6810,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2720 113),(R Z7571 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z455,Z4209,Z455,Z455⟩,⟨Z1307,Z5261,Z1307,Z1307⟩,⟨Z2165,(R (R Z6937 u16 16) u80 80),Z2165,Z2165⟩,⟨(R u127 Z3037 127),Z7698,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z569,Z4487,Z569,Z569⟩,⟨Z1440,Z5535,Z1440,Z1440⟩,⟨(R u60 Z2258 60),Z7278,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3382,(R Z7795 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3656,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z968 84),Z4826,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u102 Z1756 102),(R (R Z6314 u16 16) u80 80),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2521 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z316,Z3990,Z316,Z316⟩,⟨Z1160,Z4996,Z1160,Z1160⟩,⟨(R u102 Z1975 102),Z6830,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u56 Z2797 56),(R Z7637 u24 24),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z500,Z4318,Z500,Z500⟩,⟨Z1341,(R Z5421 u100 100),Z1341,Z1341⟩,⟨Z2187,(R (R Z7053 u16 16) u80 80),Z2187,Z2187⟩,⟨(R (R u60 Z3073 60) u64 64),Z7716,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z601,Z4531,Z601,Z601⟩,⟨(R u93 Z1485 93),Z5591,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),(R Z7338 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3451,Z7830,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z747 u13 13) u16 16),(R Z4631 u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),Z5656,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2393 45),(R (R Z7405 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3741,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1033 84),(R Z4862 u100 100),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1822,Z6642,Z1822,Z1822⟩,⟨(R u49 Z2576 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z354,Z4062,Z354,Z354⟩,⟨Z1197,(R Z5212 u100 100),Z1197,Z1197⟩,⟨Z2039,(R Z6855 u64 64),Z2039,Z2039⟩,⟨(R u113 Z2933 113),(R Z7658 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z531,(R Z4390 u103 103),Z531,Z531⟩,⟨Z1374,Z5457,Z1374,Z1374⟩,⟨Z2225,(R Z7127 u64 64),Z2225,Z2225⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7742,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3566,Z35,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z4745,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5725 u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2467,(R (R (R Z7425 u16 16) u24 24) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R Z218 u13 13),Z3827,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u93 Z1077 93),Z4932,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,(R (R Z6784 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u113 Z2616 113),(R Z7505 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z402,Z4095,Z402,Z402⟩,⟨(R u29 Z1255 29),(R Z5239 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),Z6872,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7674 u24 24),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z555,Z4442,Z555,Z555⟩,⟨Z1412,(R Z5513 u103 103),Z1412,Z1412⟩,⟨(R u60 Z2245 60),(R (R Z7193 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3335,Z7771,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z929,(R Z4805 u103 103),Z929,Z929⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5970 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3875,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1135,Z4973,Z1135,Z1135⟩,⟨(R u102 Z1961 102),(R Z6818 u24 24),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u56 Z2738 56),Z7589,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u14 Z470 14),(R Z4216 u100 100),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1316,(R Z5270 u100 100),Z1316,Z1316⟩,⟨Z2174,(R (R Z6941 u16 16) u80 80),Z2174,Z2174⟩,⟨(R u127 Z3044 127),Z7703,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z579,Z4495,Z579,Z579⟩,⟨Z1445,(R Z5544 u100 100),Z1445,Z1445⟩,⟨(R u60 Z2262 60),(R (R Z7298 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3395,(R Z7802 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3682,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z988,Z4831,Z988,Z988⟩,⟨Z1770,(R (R Z6330 u16 16) u80 80),Z1770,Z1770⟩,⟨(R u49 Z2526 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z320,Z4006,Z320,Z320⟩,⟨(R Z1170 u24 24),Z5006,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1983,(R Z6838 u64 64),Z1983,Z1983⟩,⟨(R u56 Z2841 56),(R (R Z7642 u24 24) u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4330 u100 100),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1346,Z5426,Z1346,Z1346⟩,⟨Z2198,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2198,Z2198⟩,⟨(R (R u60 Z3078 60) u64 64),Z7720,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4536,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1490 93),(R Z5600 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z7345,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3456,Z7840,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z768,Z4655,Z768,Z768⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5665 u100 100),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u84 Z173 84),Z3760,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1037 84),(R Z4878 u103 103),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1826,(R (R Z6733 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u49 Z2588 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4073,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u84 Z1228 84),Z5217,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u56 Z2049 56),Z6859,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z7662 u24 24),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z539,Z4402,Z539,Z539⟩,⟨Z1382,(R Z5466 u100 100),Z1382,Z1382⟩,⟨Z2232,Z7147,Z2232,Z2232⟩,⟨Z3318,Z7746,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z900,Z4771,Z900,Z900⟩,⟨Z1643,Z5733,Z1643,Z1643⟩,⟨Z2475,(R (R (R Z7429 u16 16) u24 24) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u65 Z232 65),Z3840,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,Z4955,Z1095,Z1095⟩,⟨Z1844,(R (R Z6788 u16 16) u80 80),Z1844,Z1844⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7547,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z406,Z4104,Z406,Z406⟩,⟨(R u29 Z1273 29),Z5247,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2151,(R Z6880 u64 64),Z2151,Z2151⟩,⟨(R Z2997 u126 126),(R (R Z7686 u24 24) u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z560,Z4449,Z560,Z560⟩,⟨(R u60 Z1417 60),Z5521,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2249,(R (R Z7197 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3351,(R Z7775 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z87,Z3639,Z87,Z87⟩,⟨Z954,Z4813,Z954,Z954⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6042 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3879,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1141,(R Z4981 u100 100),Z1141,Z1141⟩,⟨(R u102 Z1967 102),(R Z6822 u24 24),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2770 102),Z7609,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u14 Z476 14),Z4227,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1323,(R Z5286 u103 103),Z1323,Z1323⟩,⟨Z2178,(R Z6947 u24 24),Z2178,Z2178⟩,⟨(R u60 Z3056 60),Z7707,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4515 u100 100),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u84 Z1453 84),(R Z5560 u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2281,(R (R Z7303 u16 16) u80 80),Z2281,Z2281⟩,⟨Z3415,Z7809,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1021 84),(R Z4839 u100 100),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1788,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1788,Z1788⟩,⟨(R u49 Z2531 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z331,(R Z4018 u103 103),Z331,Z331⟩,⟨Z1174,(R Z5015 u100 100),Z1174,Z1174⟩,⟨Z1990,Z6842,Z1990,Z1990⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7646 u24 24),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z511 u78 78),Z4342,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1353,(R Z5435 u103 103),Z1353,Z1353⟩,⟨Z2211,(R (R Z7074 u16 16) u80 80),Z2211,Z2211⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R Z7726 u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4560 u100 100) u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5609 u100 100) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),Z7354,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z774 u80 80),Z4736,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1593 93),(R Z5681 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7415 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u84 Z181 84),Z3764,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1041 84),Z4922,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1830,(R Z6747 u64 64),Z1830,Z1830⟩,⟨(R u113 Z2602 113),(R (R Z7483 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z383,Z4079,Z383,Z383⟩,⟨(R u84 Z1233 84),(R Z5225 u100 100),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2083,Z6863,Z2083,Z2083⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R Z7666 u24 24) u64 64),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z544,Z4426,Z544,Z544⟩,⟨Z1396,(R Z5482 u103 103),Z1396,Z1396⟩,⟨Z2237,Z7154,Z2237,Z2237⟩,⟨Z3322,Z7750,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,Z4777,Z908,Z908⟩,⟨(R Z1653 u80 80),(R (R Z5763 u100 100) u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2484 u80 80),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u14 Z249 14),Z3860,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R (R Z1117 u24 24) u30 30),Z4960,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R Z2705 u61 61),(R Z7567 u24 24),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u65 Z440 65),Z4202,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1287 93),Z5252,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2158 u46 46),(R (R Z6933 u16 16) u80 80),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u60 Z3003 60),Z7691,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z564,Z4470,Z564,Z564⟩,⟨Z1425,Z5526,Z1425,Z1425⟩,⟨Z2253,(R Z7215 u24 24),Z2253,Z2253⟩,⟨Z3361,Z7784,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z959 u20 20),(R Z4818 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1735 u38 38),(R (R Z6298 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2515 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z309,Z3975,Z309,Z309⟩,⟨Z1145,Z4991,Z1145,Z1145⟩,⟨(R u102 Z1971 102),(R Z6826 u24 24),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u56 Z2790 56),(R Z7633 u24 24),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z488,Z4235,Z488,Z488⟩,⟨(R Z1332 u30 30),Z5298,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨Z2183,(R Z6975 u24 24),Z2183,Z2183⟩,⟨(R u60 Z3066 60),(R Z7711 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z594,(R Z4523 u103 103),Z594,Z594⟩,⟨(R u29 Z1474 29),Z5572,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z7332 u24 24),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3427,Z7818,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1025 84),Z4844,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6510,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2551 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z343,Z4027,Z343,Z343⟩,⟨Z1183,(R Z5031 u103 103),Z1183,Z1183⟩,⟨Z2000,Z6846,Z2000,Z2000⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z7650 u24 24),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z518,Z4350,Z518,Z518⟩,⟨Z1357,Z5443,Z1357,Z1357⟩,⟨Z2215,(R (R Z7078 u16 16) u80 80),Z2215,Z2215⟩,⟨(R u127 Z3244 127),Z7734,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4569 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5625 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7378,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z724,(R Z4625 u103 103),Z724,Z724⟩,⟨(R u29 Z1556 29),Z5638,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3737,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1030 84),Z4854,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1819,Z6602,Z1819,Z1819⟩,⟨(R u113 Z2556 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4053,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1193,Z5209,Z1193,Z1193⟩,⟨(R u56 Z2036 56),Z6852,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u113 Z2921 113),(R Z7655 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z525,Z4374,Z525,Z525⟩,⟨Z1368,Z5449,Z1368,Z1368⟩,⟨Z2222,(R Z7111 u24 24),Z2222,Z2222⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7739,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3559,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4741 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),(R Z5710 u100 100),(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z3801,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1065,(R Z4927 u100 100),Z1065,Z1065⟩,⟨Z1835,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1835,Z1835⟩,⟨(R u113 Z2613 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z398,(R Z4089 u103 103),Z398,Z398⟩,⟨(R u84 Z1244 84),Z5235,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u109 Z2116 109),(R Z6868 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 Z2965 62),(R Z7671 u24 24),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z550,(R Z4438 u103 103),Z550,Z550⟩,⟨Z1409,Z5509,Z1409,Z1409⟩,⟨Z2242,(R (R (R Z7190 u16 16) u24 24) u80 80),Z2242,Z2242⟩,⟨Z3328,(R Z7767 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z924 84),Z4801,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1658 u80 80),(R Z5818 u103 103),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2497 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3868,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1128,(R Z4969 u100 100),Z1128,Z1128⟩,⟨(R u102 Z1956 102),Z6811,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2731 u125 125),(R Z7575 u24 24),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z459,Z4210,Z459,Z459⟩,⟨Z1309,Z5262,Z1309,Z1309⟩,⟨Z2166,(R (R Z6938 u16 16) u80 80),Z2166,Z2166⟩,⟨(R u127 Z3038 127),Z7699,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z573,Z4490,Z573,Z573⟩,⟨(R u84 Z1441 84),Z5536,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 Z2259 60),(R (R Z7294 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3385,Z7797,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3660,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z969 84),Z4827,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u102 Z1757 102),(R (R Z6318 u16 16) u80 80),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2522,(R (R Z7454 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z317,Z3994,Z317,Z317⟩,⟨Z1161,Z4997,Z1161,Z1161⟩,⟨(R u102 Z1976 102),Z6831,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u127 Z2828 127),(R Z7638 u24 24),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z501,Z4322,Z501,Z501⟩,⟨Z1342,(R Z5423 u103 103),Z1342,Z1342⟩,⟨Z2188,(R Z7056 u24 24),Z2188,Z2188⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7717 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z606,Z4533,Z606,Z606⟩,⟨(R u93 Z1486 93),Z5592,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),(R Z7339 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3452,(R Z7831 u64 64),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z4650,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1580 93),Z5657,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2395 45),(R (R Z7407 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3756,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1034 84),(R Z4863 u100 100),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1823,(R (R Z6716 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u49 Z2578 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z357,Z4065,Z357,Z357⟩,⟨Z1198,(R Z5214 u103 103),Z1198,Z1198⟩,⟨(R u56 Z2040 56),Z6856,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u113 Z2934 113),(R (R Z7659 u24 24) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z533,Z4394,Z533,Z533⟩,⟨Z1375,Z5458,Z1375,Z1375⟩,⟨Z2229,Z7129,Z2229,Z2229⟩,⟨(R u127 Z3300 127),Z7743,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4746,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R Z5726 u103 103),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2469,(R (R (R Z7426 u16 16) u24 24) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u65 Z221 65),Z3829,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),Z4952,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1839,(R (R Z6785 u16 16) u80 80),Z1839,Z1839⟩,⟨(R u113 Z2617 113),(R Z7509 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4097,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u29 Z1260 29),Z5240,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2133,(R Z6873 u64 64),Z2133,Z2133⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7678 u24 24),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z556,Z4443,Z556,Z556⟩,⟨Z1413,Z5514,Z1413,Z1413⟩,⟨Z2246,(R (R Z7194 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3337,Z7772,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z934,Z4806,Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5994,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z285,Z3876,Z285,Z285⟩,⟨Z1136,Z4974,Z1136,Z1136⟩,⟨(R u102 Z1962 102),(R Z6819 u24 24),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u62 Z2743 62),Z7597,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4222 u103 103),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1317,(R Z5271 u100 100),Z1317,Z1317⟩,⟨Z2175,(R (R Z6943 u16 16) u80 80),Z2175,Z2175⟩,⟨(R Z3049 u124 124),(R Z7704 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z580,Z4496,Z580,Z580⟩,⟨(R u84 Z1447 84),(R Z5545 u100 100),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2269,(R (R Z7299 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3397,Z7803,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3683,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1016 84),Z4832,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1772,(R (R Z6334 u16 16) u80 80),Z1772,Z1772⟩,⟨(R u49 Z2527 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z323,Z4007,Z323,Z323⟩,⟨(R Z1171 u24 24),Z5007,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1984,Z6839,Z1984,Z1984⟩,⟨(R u56 Z2843 56),(R Z7643 u24 24),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4332 u100 100),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1348,Z5431,Z1348,Z1348⟩,⟨Z2199,(R (R Z7071 u16 16) u80 80),Z2199,Z2199⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z7721,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4557 u100 100) u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1491 93),Z5601,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z7346,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3458,(R Z7841 u64 64),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z771 u80 80),Z4656,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5666 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2412 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3761,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1038 84),Z4883,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1827,(R Z6736 u24 24),Z1827,Z1827⟩,⟨(R u49 Z2589 49),(R (R Z7479 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4074,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1229,Z5222,Z1229,Z1229⟩,⟨(R u56 Z2050 56),Z6860,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u60 Z2950 60),(R Z7663 u24 24),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z541,Z4403,Z541,Z541⟩,⟨Z1383,(R Z5467 u100 100),Z1383,Z1383⟩,⟨Z2233,Z7148,Z2233,Z2233⟩,⟨Z3319,(R Z7747 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z905 u20 20),Z4773,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1645,Z5738,Z1645,Z1645⟩,⟨Z2478,(R (R (R Z7430 u16 16) u24 24) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1101,(R Z4956 u100 100),Z1101,Z1101⟩,⟨Z1871,(R (R Z6789 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7551 u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4194,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1278,(R Z5248 u100 100),Z1278,Z1278⟩,⟨Z2152,(R Z6882 u64 64),Z2152,Z2152⟩,⟨(R (R Z2998 u124 124) u126 126),Z7688,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z561,Z4450,Z561,Z561⟩,⟨Z1419,(R Z5522 u100 100),Z1419,Z1419⟩,⟨(R u60 Z2250 60),(R (R Z7199 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3352,Z7776,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨Z955,Z4814,Z955,Z955⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6110 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3881,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1142,(R Z4983 u103 103),Z1142,Z1142⟩,⟨(R u102 Z1968 102),(R Z6823 u24 24),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2779 102),Z7610,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u14 Z477 14),Z4231,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1327,(R Z5287 u103 103),Z1327,Z1327⟩,⟨Z2179,(R Z6971 u24 24),Z2179,Z2179⟩,⟨(R u60 Z3060 60),Z7708,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z589,(R Z4516 u100 100),Z589,Z589⟩,⟨(R u84 Z1456 84),(R Z5561 u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z7305 u16 16) u80 80),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3417,Z7813,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1022 84),(R Z4841 u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1789,(R Z6450 u24 24),Z1789,Z1789⟩,⟨(R u49 Z2532 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z332,(R Z4019 u103 103),Z332,Z332⟩,⟨Z1177,(R Z5016 u100 100),Z1177,Z1177⟩,⟨Z1996,Z6843,Z1996,Z1996⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7647 u24 24),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z512,Z4345,Z512,Z512⟩,⟨Z1354,Z5436,Z1354,Z1354⟩,⟨Z2212,(R (R Z7075 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),Z7730,(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4563 u100 100),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5610 u100 100),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2322 109),Z7362,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z776,Z4737,Z776,Z776⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5682 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2435,(R (R Z7416 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u84 Z184 84),Z3765,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1042,Z4923,Z1042,Z1042⟩,⟨Z1831,(R (R Z6749 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u113 Z2603 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z385,(R Z4081 u100 100),Z385,Z385⟩,⟨Z1235,(R Z5227 u103 103),Z1235,Z1235⟩,⟨(R u45 Z2084 45),Z6864,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z7667 u24 24),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z545,(R Z4429 u100 100),Z545,Z545⟩,⟨Z1402,(R Z5483 u103 103),Z1402,Z1402⟩,⟨Z2238,(R Z7157 u64 64),Z2238,Z2238⟩,⟨Z3323,Z7751,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z920 84),Z4778,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1654,(R Z5768 u100 100),Z1654,Z1654⟩,⟨(R Z2485 u80 80),(R (R Z7434 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u14 Z255 14),Z3861,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R (R Z1119 u24 24) u30 30),Z4961,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6799,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u113 Z2708 113),(R Z7568 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4203,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1292 93),Z5253,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2159 u46 46),(R (R (R Z6934 u16 16) u24 24) u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u60 Z3007 60),Z7692,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z565,Z4471,Z565,Z565⟩,⟨(R u60 Z1426 60),Z5527,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2254 60),(R Z7231 u24 24),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3372,Z7785,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z960 u20 20),Z4819,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1736,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1736,Z1736⟩,⟨(R u113 Z2517 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z310,Z3982,Z310,Z310⟩,⟨Z1146,(R Z4992 u100 100),Z1146,Z1146⟩,⟨(R u102 Z1972 102),(R Z6827 u24 24),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u56 Z2791 56),(R Z7634 u24 24),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z489,Z4313,Z489,Z489⟩,⟨(R Z1333 u30 30),Z5418,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2184,(R Z6979 u24 24),Z2184,Z2184⟩,⟨(R u60 Z3067 60),Z7712,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z595,Z4526,Z595,Z595⟩,⟨(R u29 Z1477 29),Z5587,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z7334 u24 24),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3433,Z7820,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3721,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1026 84),(R Z4849 u100 100),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6558,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2552 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z347,Z4029,Z347,Z347⟩,⟨Z1184,Z5036,Z1184,Z1184⟩,⟨Z2001,(R Z6847 u64 64),Z2001,Z2001⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7651 u24 24) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z519,Z4351,Z519,Z519⟩,⟨Z1358,(R Z5444 u100 100),Z1358,Z1358⟩,⟨Z2217,(R (R Z7080 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u127 Z3245 127),Z7735,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R Z4571 u100 100),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Z1552 u78 78) u126 126),(R Z5626 u103 103),(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R u109 Z2356 109),(R Z7382 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3498,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z745 u13 13) u16 16),(R Z4627 u103 103),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),(R Z5653 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2384 45),(R (R Z7403 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z163,Z3738,Z163,Z163⟩,⟨(R u84 Z1031 84),(R (R Z4860 u100 100) u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1820,Z6606,Z1820,Z1820⟩,⟨(R u113 Z2557 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4054,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1195,Z5210,Z1195,Z1195⟩,⟨Z2037,Z6853,Z2037,Z2037⟩,⟨(R u113 Z2927 113),(R Z7656 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z529,Z4378,Z529,Z529⟩,⟨Z1369,(R Z5454 u100 100),Z1369,Z1369⟩,⟨Z2223,(R (R Z7117 u24 24) u64 64),Z2223,Z2223⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7740 u64 64),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3560,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4743 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R Z5711 u100 100),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z7423 u16 16) u24 24) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z201 1),Z3823,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1070 93),(R Z4929 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,(R (R Z6782 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u113 Z2614 113),(R Z7501 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4091 u103 103),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1251 u120 120),Z5236,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2121 109),Z6869,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2982,(R (R Z7672 u24 24) u64 64),Z2982,Z2982⟩⟩,⟨⟨Z551,(R Z4439 u103 103),Z551,Z551⟩,⟨Z1410,Z5510,Z1410,Z1410⟩,⟨Z2243,(R (R Z7191 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3331,Z7769,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,Z4802,Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5823 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z276,Z3873,Z276,Z276⟩,⟨Z1131,(R Z4971 u103 103),Z1131,Z1131⟩,⟨(R u102 Z1957 102),Z6813,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2734,(R Z7576 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R u14 Z460 14),Z4211,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1311,Z5263,Z1311,Z1311⟩,⟨Z2170,(R (R Z6939 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u127 Z3042 127),Z7700,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z574,Z4493,Z574,Z574⟩,⟨Z1442,Z5537,Z1442,Z1442⟩,⟨Z2260,(R (R (R Z7295 u16 16) u24 24) u80 80),Z2260,Z2260⟩,⟨Z3392,Z7799,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z970 84),(R Z4828 u100 100),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1762 u100 100),(R (R Z6322 u16 16) u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2523 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z318,Z3998,Z318,Z318⟩,⟨Z1167,(R Z5002 u100 100),Z1167,Z1167⟩,⟨Z1981,Z6832,Z1981,Z1981⟩,⟨(R u127 Z2831 127),(R Z7640 u24 24),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z505,Z4326,Z505,Z505⟩,⟨Z1343,Z5424,Z1343,Z1343⟩,⟨Z2189,Z7060,Z2189,Z2189⟩,⟨(R (R u60 Z3075 60) u64 64),Z7718,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z607,Z4534,Z607,Z607⟩,⟨(R u93 Z1487 93),Z5593,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R Z7341 u24 24),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3454,Z7834,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z750 u13 13),Z4651,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1581 93),Z5658,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2397 45),(R (R Z7409 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3758,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1035 84),(R Z4876 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1824,(R Z6719 u24 24),Z1824,Z1824⟩,⟨(R u49 Z2579 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z360,Z4066,Z360,Z360⟩,⟨Z1199,Z5215,Z1199,Z1199⟩,⟨(R u56 Z2047 56),Z6857,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2942 u125 125),(R Z7660 u24 24),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z534,Z4397,Z534,Z534⟩,⟨Z1380,Z5459,Z1380,Z1380⟩,⟨Z2230,Z7137,Z2230,Z2230⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7744,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4769,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1639,(R Z5727 u103 103),Z1639,Z1639⟩,⟨Z2472,(R (R (R Z7427 u16 16) u24 24) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),Z4953,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1840,(R (R Z6786 u16 16) u80 80),Z1840,Z1840⟩,⟨Z2628,Z7526,Z2628,Z2628⟩⟩,⟨⟨(R Z404 u80 80),Z4099,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1266 29),Z5241,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2136,Z6874,Z2136,Z2136⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7679 u24 24),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z557,Z4446,Z557,Z557⟩,⟨Z1414,Z5515,Z1414,Z1414⟩,⟨Z2247,(R (R Z7195 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3339,Z7773,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z936,Z4807,Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6002,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3877,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1137,Z4979,Z1137,Z1137⟩,⟨(R u102 Z1963 102),(R Z6820 u24 24),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u62 (R u56 Z2745 56) 62),Z7605,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u14 Z472 14),(R Z4223 u103 103),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1321,(R Z5272 u100 100),Z1321,Z1321⟩,⟨Z2176,(R (R Z6944 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u60 Z3054 60),Z7705,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z581,(R Z4513 u100 100),Z581,Z581⟩,⟨(R u84 Z1450 84),(R Z5546 u100 100),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2272,(R (R Z7300 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3399,Z7805,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1019 84),Z4833,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1782,(R (R Z6338 u16 16) u80 80),Z1782,Z1782⟩,⟨(R u49 Z2529 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z328,(R Z4009 u100 100),Z328,Z328⟩,⟨(R Z1172 u24 24),(R (R Z5013 u100 100) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1987,Z6840,Z1987,Z1987⟩,⟨(R u56 Z2846 56),(R Z7644 u24 24),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z509,(R Z4338 u103 103),Z509,Z509⟩,⟨Z1349,Z5432,Z1349,Z1349⟩,⟨Z2209,(R (R Z7072 u16 16) u80 80),Z2209,Z2209⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),Z7723,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4558 u100 100) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1493 93),Z5602,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z7347,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3460,(R Z7847 u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z772 u80 80),Z4675,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5667 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7413 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z178,Z3762,Z178,Z178⟩,⟨(R u84 Z1039 84),Z4884,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1828,Z6741,Z1828,Z1828⟩,⟨(R u49 Z2590 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4075,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1230,Z5223,Z1230,Z1230⟩,⟨(R u102 Z2071 102),Z6861,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u62 Z2953 62),(R Z7664 u24 24),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z542,Z4422,Z542,Z542⟩,⟨Z1386,(R Z5468 u100 100),Z1386,Z1386⟩,⟨Z2235,(R Z7151 u64 64),Z2235,Z2235⟩,⟨Z3320,Z7748,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z906 u20 20),(R Z4774 u100 100),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1647,(R (R Z5761 u100 100) u103 103),Z1647,Z1647⟩,⟨Z2482,(R (R (R Z7431 u16 16) u24 24) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z244,Z3855,Z244,Z244⟩,⟨Z1114,(R Z4958 u103 103),Z1114,Z1114⟩,⟨(R u45 Z1885 45),(R (R Z6790 u16 16) u80 80),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7552,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4195,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1281 93),(R Z5250 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,(R (R Z6902 u16 16) u80 80),Z2156,Z2156⟩,⟨Z2999,Z7689,Z2999,Z2999⟩⟩,⟨⟨Z562,Z4451,Z562,Z562⟩,⟨(R u60 Z1420 60),(R Z5524 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2251,(R (R Z7200 u16 16) u80 80),Z2251,Z2251⟩,⟨Z3357,Z7779,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z957 u20 20),Z4815,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1712,(R Z6166 u64 64),Z1712,Z1712⟩,⟨(R u113 Z2513 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z300,Z3923,Z300,Z300⟩,⟨Z1143,Z4985,Z1143,Z1143⟩,⟨(R u102 Z1969 102),(R Z6824 u24 24),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7611 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u14 Z478 14),Z4233,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1329 u30 30),Z5292,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2180,(R Z6972 u24 24),Z2180,Z2180⟩,⟨(R u60 Z3061 60),Z7709,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4521 u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1462 u124 124),Z5566,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2290 u100 100),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3418,(R Z7814 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1023 84),Z4842,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1791,(R Z6454 u24 24),Z1791,Z1791⟩,⟨(R u113 Z2549 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z334,Z4021,Z334,Z334⟩,⟨Z1180,(R Z5029 u103 103),Z1180,Z1180⟩,⟨Z1998,Z6844,Z1998,Z1998⟩,⟨(R u56 (R Z2863 u24 24) 56),(R Z7648 u24 24),(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨Z515,Z4346,Z515,Z515⟩,⟨Z1355,Z5437,Z1355,Z1355⟩,⟨Z2213,(R (R Z7076 u16 16) u80 80),Z2213,Z2213⟩,⟨(R u127 Z3242 127),(R Z7731 u64 64),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4564 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5611 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2324 109),Z7370,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3538,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z830,Z4738,Z830,Z830⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5688,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z7417 u16 16) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨(R Z189 u100 100),Z3767,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u29 Z1044 29),Z4924,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,Z6771,Z1832,Z1832⟩,⟨(R u113 Z2604 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z386,(R Z4082 u100 100),Z386,Z386⟩,⟨(R u84 Z1238 84),Z5228,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u45 Z2095 45),Z6865,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u60 Z2961 60),(R Z7668 u24 24),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z546,(R Z4430 u100 100),Z546,Z546⟩,⟨Z1406,Z5488,Z1406,Z1406⟩,⟨Z2239,Z7158,Z2239,Z2239⟩,⟨Z3325,(R Z7753 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z921 84),Z4779,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1655 u80 80),(R Z5769 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2486 u80 80),(R (R Z7435 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u14 Z258 14),Z3863,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1124,Z4966,Z1124,Z1124⟩,⟨(R u102 Z1951 102),(R Z6805 u64 64),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2714 113),(R Z7569 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4206,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1293 93),(R Z5258 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2162 u46 46),(R (R Z6935 u16 16) u80 80),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u60 Z3009 60),(R Z7696 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z567,(R Z4483 u103 103),Z567,Z567⟩,⟨(R u60 Z1429 60),(R Z5532 u100 100),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2255,Z7245,Z2255,Z2255⟩,⟨Z3375,(R Z7786 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3652,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z962,Z4820,Z962,Z962⟩,⟨(R Z1737 u38 38),(R (R Z6306 u16 16) u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2518 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z314,Z3983,Z314,Z314⟩,⟨Z1147,(R Z4994 u103 103),Z1147,Z1147⟩,⟨(R u102 Z1973 102),(R (R Z6828 u24 24) u64 64),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u56 Z2793 56),(R Z7635 u24 24),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z495,Z4314,Z495,Z495⟩,⟨Z1335,Z5419,Z1335,Z1335⟩,⟨Z2185,Z7022,Z2185,Z2185⟩,⟨(R u60 Z3068 60),Z7713,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z599,Z4527,Z599,Z599⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R Z5588 u100 100),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z7335 u24 24),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3434,Z7821,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3722,Z141,Z141⟩,⟨(R u84 Z1027 84),(R Z4851 u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6574,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2553 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4030,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1186,Z5037,Z1186,Z1186⟩,⟨Z2002,Z6848,Z2002,Z2002⟩,⟨(R u49 Z2895 49),(R Z7652 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z520,Z4352,Z520,Z520⟩,⟨Z1359,(R Z5446 u103 103),Z1359,Z1359⟩,⟨Z2218,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2218,Z2218⟩,⟨(R u127 Z3246 127),Z7736,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R Z4572 u100 100),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1553,(R Z5627 u103 103),Z1553,Z1553⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7383,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3500,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z746 u13 13) u16 16),(R Z4630 u103 103),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),(R Z5655 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),(R (R Z7404 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3739,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1032 84),(R Z4861 u100 100),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1821,Z6630,Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z353,Z4055,Z353,Z353⟩,⟨Z1196,Z5211,Z1196,Z1196⟩,⟨(R u56 Z2038 56),Z6854,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u113 Z2928 113),(R Z7657 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z530,(R Z4381 u100 100),Z530,Z530⟩,⟨Z1370,(R Z5456 u103 103),Z1370,Z1370⟩,⟨Z2224,Z7120,Z2224,Z2224⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7741,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4744,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R Z5712 u100 100),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2466,(R (R (R Z7424 u16 16) u24 24) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u1 Z207 1),Z3826,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1076 93),Z4931,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,(R (R Z6783 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2615 113),(R Z7503 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4094,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1254,(R Z5237 u100 100),Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z6871,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2992,(R Z7673 u24 24),Z2992,Z2992⟩⟩,⟨⟨Z554,Z4441,Z554,Z554⟩,⟨Z1411,(R Z5511 u100 100),Z1411,Z1411⟩,⟨Z2244,(R (R Z7192 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3333,Z7770,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z927,(R Z4803 u100 100),Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5838,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3874,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1134,Z4972,Z1134,Z1134⟩,⟨(R u102 Z1960 102),(R Z6817 u64 64),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z7580,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4215 u100 100),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1315,(R (R Z5269 u100 100) u103 103),Z1315,Z1315⟩,⟨Z2171,(R (R Z6940 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u127 Z3043 127),Z7702,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z575,Z4494,Z575,Z575⟩,⟨(R u84 Z1444 84),(R (R Z5543 u100 100) u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u60 Z2261 60),(R (R Z7296 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3393,Z7800,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z979,(R Z4830 u103 103),Z979,Z979⟩,⟨Z1765,(R (R Z6326 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u49 Z2525 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z319,Z4002,Z319,Z319⟩,⟨(R Z1169 u24 24),(R Z5004 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1982,Z6833,Z1982,Z1982⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7641 u24 24),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4329 u100 100),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1345,Z5425,Z1345,Z1345⟩,⟨Z2197,(R (R Z7068 u16 16) u80 80),Z2197,Z2197⟩,⟨(R (R u60 Z3077 60) u64 64),Z7719,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z611,Z4535,Z611,Z611⟩,⟨(R u93 Z1489 93),(R Z5598 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z7344,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3455,(R Z7836 u64 64),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z767,Z4654,Z767,Z767⟩,⟨(R u93 Z1582 93),(R (R Z5664 u100 100) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z172,Z3759,Z172,Z172⟩,⟨(R u84 Z1036 84),(R Z4877 u103 103),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1825,Z6726,Z1825,Z1825⟩,⟨(R u49 Z2587 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z366,Z4070,Z366,Z366⟩,⟨Z1200,Z5216,Z1200,Z1200⟩,⟨Z2048,Z6858,Z2048,Z2048⟩,⟨Z2946,(R Z7661 u24 24),Z2946,Z2946⟩⟩,⟨⟨Z536,Z4398,Z536,Z536⟩,⟨Z1381,(R (R Z5465 u100 100) u103 103),Z1381,Z1381⟩,⟨Z2231,Z7138,Z2231,Z2231⟩,⟨Z3317,Z7745,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,Z4770,Z883,Z883⟩,⟨Z1641,Z5732,Z1641,Z1641⟩,⟨Z2473,(R (R (R Z7428 u16 16) u24 24) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R u65 Z227 65),Z3832,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1091,Z4954,Z1091,Z1091⟩,⟨Z1843,(R (R Z6787 u16 16) u80 80),Z1843,Z1843⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7534,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z405 u80 80),Z4103,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1267 29),Z5242,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2150,(R Z6877 u64 64),Z2150,Z2150⟩,⟨(R Z2996 u124 124),(R (R Z7681 u24 24) u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z559,Z4447,Z559,Z559⟩,⟨Z1416,Z5516,Z1416,Z1416⟩,⟨(R u60 Z2248 60),(R (R Z7196 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3341,Z7774,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z953,Z4808,Z953,Z953⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6006,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3878,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1139,Z4980,Z1139,Z1139⟩,⟨(R u102 Z1966 102),(R Z6821 u24 24),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7607,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z475,Z4226,Z475,Z475⟩,⟨Z1322,(R Z5285 u103 103),Z1322,Z1322⟩,⟨Z2177,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2177,Z2177⟩,⟨(R u60 Z3055 60),Z7706,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z585,(R Z4514 u100 100),Z585,Z585⟩,⟨Z1451,(R Z5559 u103 103),Z1451,Z1451⟩,⟨Z2275,(R (R Z7301 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3412,Z7806,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1020 84),Z4838,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1783,(R (R Z6342 u16 16) u80 80),Z1783,Z1783⟩,⟨(R u49 Z2530 49),(R (R Z7461 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z329,(R Z4012 u100 100),Z329,Z329⟩,⟨(R Z1173 u24 24),(R Z5014 u100 100),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1989,Z6841,Z1989,Z1989⟩,⟨(R u56 Z2852 56),(R Z7645 u24 24),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z510 u78 78),Z4341,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1352,(R Z5433 u100 100),Z1352,Z1352⟩,⟨Z2210,(R (R Z7073 u16 16) u80 80),Z2210,Z2210⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),Z7724,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z615,(R (R Z4559 u100 100) u103 103),Z615,Z615⟩,⟨(R u93 Z1494 93),Z5603,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),Z7351,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z773 u80 80),Z4734,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5680 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2421 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3763,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1040 84),Z4889,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1829,Z6743,Z1829,Z1829⟩,⟨(R u49 Z2591 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z382,Z4078,Z382,Z382⟩,⟨(R u84 Z1232 84),Z5224,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z6862 u64 64),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u62 (R u60 Z2957 60) 62),(R Z7665 u24 24),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z543,Z4425,Z543,Z543⟩,⟨Z1389,(R Z5481 u103 103),Z1389,Z1389⟩,⟨Z2236,Z7152,Z2236,Z2236⟩,⟨Z3321,Z7749,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3594,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z907 u20 20),(R Z4776 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1650,(R (R Z5762 u100 100) u103 103),Z1650,Z1650⟩,⟨(R Z2483 u80 80),(R (R (R Z7432 u16 16) u24 24) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨(R (R Z1116 u24 24) u30 30),Z4959,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨(R Z1894 u38 38),(R (R Z6791 u16 16) u80 80),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2682 49),(R Z7565 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4198,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1286 93),Z5251,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2157 u46 46),(R (R Z6932 u16 16) u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u60 Z3002 60),Z7690,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z563,Z4452,Z563,Z563⟩,⟨(R u60 Z1423 60),Z5525,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2252 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3359,Z7782,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z958 u20 20),(R Z4816 u100 100),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1733 u38 38),(R (R Z6234 u16 16) u80 80),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2514 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z308,Z3974,Z308,Z308⟩,⟨Z1144,Z4986,Z1144,Z1144⟩,⟨(R u102 Z1970 102),(R Z6825 u24 24),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2787,Z7618,Z2787,Z2787⟩⟩,⟨⟨Z483,Z4234,Z483,Z483⟩,⟨(R Z1330 u30 30),Z5293,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2182,(R Z6973 u24 24),Z2182,Z2182⟩,⟨(R u60 Z3062 60),Z7710,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z593,(R Z4522 u103 103),Z593,Z593⟩,⟨(R u29 Z1473 29),Z5567,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2291 u124 124),(R Z7320 u24 24),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3422,(R Z7816 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1024 84),Z4843,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1811,Z6502,Z1811,Z1811⟩,⟨(R u113 Z2550 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z340,Z4025,Z340,Z340⟩,⟨Z1181,(R Z5030 u103 103),Z1181,Z1181⟩,⟨Z1999,Z6845,Z1999,Z1999⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7649 u24 24),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z517,Z4349,Z517,Z517⟩,⟨Z1356,Z5438,Z1356,Z1356⟩,⟨Z2214,(R (R Z7077 u16 16) u80 80),Z2214,Z2214⟩,⟨(R u127 Z3243 127),Z7733,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4567 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),(R Z5612 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),Z7375,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3540,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4739,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z5693,Z1606,Z1606⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z7419 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z194,Z3773,Z194,Z194⟩,⟨(R u29 Z1056 29),Z4925,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1833,(R Z6778 u64 64),Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z389,(R Z4083 u100 100),Z389,Z389⟩,⟨(R u84 Z1239 84),Z5229,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u109 Z2110 109),Z6866,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2962 60),(R Z7669 u24 24),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z547,(R Z4432 u100 100),Z547,Z547⟩,⟨Z1407,Z5489,Z1407,Z1407⟩,⟨Z2240,(R Z7166 u64 64),Z2240,Z2240⟩,⟨Z3326,Z7754,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z922 84),Z4799,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1656 u80 80),(R Z5774 u100 100),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2487 u80 80),(R (R Z7436 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u14 Z261 14),Z3864,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1125,Z4967,Z1125,Z1125⟩,⟨(R u102 Z1953 102),(R Z6806 u24 24),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2719 113),(R Z7570 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4207,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1304,(R Z5260 u103 103),Z1304,Z1304⟩,⟨Z2164,(R (R Z6936 u16 16) u80 80),Z2164,Z2164⟩,⟨(R Z3025 u63 63),Z7697,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z568,Z4486,Z568,Z568⟩,⟨(R u60 Z1432 60),(R Z5534 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2256 60),Z7275,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3378,Z7788,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3653,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z967 84),Z4821,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u102 Z1755 102),(R (R Z6310 u16 16) u80 80),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2519 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z315,Z3989,Z315,Z315⟩,⟨Z1148,Z4995,Z1148,Z1148⟩,⟨(R u102 Z1974 102),Z6829,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u56 Z2794 56),(R Z7636 u24 24),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z499,Z4317,Z499,Z499⟩,⟨Z1337,Z5420,Z1337,Z1337⟩,⟨Z2186,(R Z7030 u64 64),Z2186,Z2186⟩,⟨(R u60 Z3072 60),Z7715,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z600,Z4530,Z600,Z600⟩,⟨(R u93 Z1484 93),(R Z5590 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),(R Z7336 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3437,Z7824,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z152,Z3733,Z152,Z152⟩,⟨(R u84 Z1028 84),Z4852,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1815 u100 100),Z6578,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2554 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4031,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1187,Z5042,Z1187,Z1187⟩,⟨Z2030,Z6849,Z2030,Z2030⟩,⟨(R u49 Z2913 49),(R Z7653 u24 24),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z522,Z4369,Z522,Z522⟩,⟨Z1360,Z5447,Z1360,Z1360⟩,⟨Z2219,(R Z7108 u24 24),Z2219,Z2219⟩,⟨(R u127 Z3255 127),Z7737,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R Z4621 u103 103),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u29 Z1554 29),Z5632,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3493⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37003 ok37003)
