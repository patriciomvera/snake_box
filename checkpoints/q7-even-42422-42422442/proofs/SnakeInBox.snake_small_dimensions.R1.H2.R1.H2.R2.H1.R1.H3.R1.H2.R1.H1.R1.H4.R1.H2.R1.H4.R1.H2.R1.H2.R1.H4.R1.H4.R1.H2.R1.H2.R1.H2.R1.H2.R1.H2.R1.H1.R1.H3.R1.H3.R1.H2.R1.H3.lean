import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s39999 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 1108004263508508752) (lf 57349)) (node (lf 1269907) (lf 5829855753602429288464) (lf 1269907) (lf 1269907)) (node (lf 2056347) (lf 8855401021365870575662) (lf 2056347) (lf 2056347)) (node (lf 1990891) (lf 118757658394704) (lf 1990891) (lf 1990891))) (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 5829873772398985314328) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 828747552983023628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110232232) (lf 91268860657676) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1171471) (lf 1080971123154092056) (lf 1171471) (lf 1171471)) (node (lf 7449468943) (lf 7084306414808068325404) (lf 7449468943) (lf 7449468943)) (node (lf 130856783495310) (lf 747682760361295894) (lf 130856783495310) (lf 130856783495310)) (node (lf 7852564533) (lf 7305649325995941199894) (lf 7852564533) (lf 7852564533))) (node (node (lf 12147957909) (lf 783720904101576748) (lf 12147957909) (lf 12147957909)) (node (lf 134702859460757) (lf 8855337962174994251806) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288969) (lf 891803996086911014) (lf 6510288969) (lf 6510288969)) (node (lf 3326217) (lf 135255500439656) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 10551960982613777399822) (lf 7379400270195359711248) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058221) (lf 8855401031261475225664) (lf 12685058221) (lf 12685058221)) (node (lf 6778560549) (lf 1130538760896692312) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187370119) (lf 878294295977984016) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112224777) (lf 7895918115857467949080) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852103) (lf 1130537656284774412) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177957) (lf 6051207674188580175886) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745222795) (lf 900809546141335580) (lf 11745222795) (lf 11745222795)) (node (lf 3154485265) (lf 8855220867485170778140) (lf 3154485265) (lf 3154485265)) (node (lf 14564352197) (lf 16845832248) (lf 14564352197) (lf 14564352197)) (node (lf 7986683961) (lf 130852890460196) (lf 7986683961) (lf 7986683961))) (node (node (lf 118207768879251) (lf 1080958479508570156) (lf 118207768879251) (lf 118207768879251)) (node (lf 855785096216887446) (lf 7084360464600666636328) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1827027) (lf 140754334040102) (lf 1827027) (lf 1827027)) (node (lf 3408153) (lf 1153012775078117412) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3260771) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 7379454313390888255504) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 747682759421771784) (lf 1581121) (lf 1581121)) (node (lf 7986864231) (lf 76974940848136) (lf 7986864231) (lf 7986864231))) (node (node (lf 7379454317793767399558) (lf 1008885487811190800) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1044936279962468516) (lf 6641611576436974796824) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 99135164195684672269221896) (lf 1130522263255973902) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911023) (lf 7305649321597894688782) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957257) (lf 783715955963707422) (lf 5435957257) (lf 5435957257)) (node (lf 7583637521) (lf 6346436652957855711262) (lf 7583637521) (lf 7583637521)) (node (lf 48934106587159) (lf 16846274670) (lf 48934106587159) (lf 48934106587159)) (node (lf 1711431637323710524) (lf 118759604551736) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 13745439023113) (lf 864790088998453300) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825541145) (lf 7379481350381815316524) (lf 3825541145) (lf 3825541145)) (node (lf 15101321431) (lf 140749837656120) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 8707908128071660404772) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543626759) (lf 3408241) (lf 1543626759) (lf 1543626759)) (node (lf 8412526037914533249156) (lf 8855220860888101011472) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 1098963530357309448) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1153011673687425032) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743115) (lf 878297595049787416) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119232770189) (lf 8265042148516679974936) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296258696) (lf 747682760227078164) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 141303419363561) (lf 135249863294996) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 15944596496403) (lf 774711505823563816) (lf 15944596496403) (lf 15944596496403)) (node (lf 64324987412501) (lf 7084333437505344225310) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 1130522264732368932) (lf 118211661586583) (lf 118211661586583)) (node (lf 3219847) (lf 134153707094086) (lf 3219847) (lf 3219847))) (node (node (lf 119307280507017) (lf 1008911876090232867) (lf 119307280507017) (lf 119307280507017)) (node (lf 516123) (lf 8265105209906579554348) (lf 516123) (lf 516123)) (node (lf 17181712606) (lf 1130538759554515012) (lf 17181712606) (lf 17181712606)) (node (lf 3359035) (lf 7969885260326791331908) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10478164998020038606868) (lf 6641512492847125954576) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 8265006135112823734324) (lf 4362575917) (lf 4362575917)) (node (lf 1990819) (lf 138004547862608) (lf 1990819) (lf 1990819))) (node (node (lf 40134926016521) (lf 3506559) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241189) (lf 6641530511643681980440) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512007) (lf 891797947766325260) (lf 13490512007) (lf 13490512007)) (node (lf 16040960235) (lf 9395896332) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448974183116652550) (lf 756694358065217564) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384971431) (lf 6420241642551826022428) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192721) (lf 85222218137622) (lf 62128917192721) (lf 62128917192721)) (node (lf 974963) (lf 8560117995003019984918) (lf 974963) (lf 974963))) (node (node (lf 12147925125) (lf 864785697394393132) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424759956) (lf 6420241649148895789096) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272279) (lf 972868789379727398) (lf 15101272279) (lf 15101272279)) (node (lf 3326221) (lf 17181802604) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3539291) (lf 1089541) (lf 1089541)) (node (lf 999903581552459926) (lf 6198817656675055681552) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 8855446071655795523656) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 1099005862830047336) (lf 15638241445) (lf 15638241445))) (node (node (lf 110510650499205) (lf 783715955024183312) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728185999369) (lf 7084306412609045069848) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964745) (lf 698140415144149006) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080994218402152620) (lf 108861181181966) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11745353871) (lf 963859940924637212) (lf 11745353871) (lf 11745353871)) (node (lf 7583686697) (lf 8264952078723155656732) (lf 7583686697) (lf 7583686697)) (node (lf 14161584277) (lf 13288824902) (lf 14161584277) (lf 14161584277)) (node (lf 7047159865) (lf 101166210285606) (lf 7047159865) (lf 7047159865))) (node (node (lf 10268893319) (lf 864786796906020910) (lf 10268893319) (lf 10268893319)) (node (lf 1107989974287171734) (lf 7379562412976084877352) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1728667) (lf 101165472284728) (lf 1728667) (lf 1728667)) (node (lf 3391773) (lf 9002839860469435924516) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 6420241635954756255760) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 882790748243132424) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798631) (lf 91268592222216) (lf 7986798631) (lf 7986798631))) (node (node (lf 5033287691) (lf 1080971122617221136) (lf 5033287691) (lf 5033287691)) (node (lf 1044936279962452104) (lf 8264925054926368129048) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595147973) (lf 1071941932995690510) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129856946257) (lf 9076536752677232869390) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 79724123619464) (lf 864780749256523806) (lf 79724123619464) (lf 79724123619464)) (node (lf 11216124835160998084624) (lf 7379454321087469649950) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 65426781003799) (lf 16846340214) (lf 65426781003799) (lf 65426781003799)) (node (lf 210014103650366) (lf 134152767569976) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 48929945346057) (lf 963869282075697204) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416622745) (lf 7084360466799689891884) (lf 12416622745) (lf 12416622745)) (node (lf 14967038111) (lf 107762542051396) (lf 14967038111) (lf 14967038111)) (node (lf 3227943) (lf 1153022670817132582) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764917767) (lf 3408249) (lf 4764917767) (lf 4764917767)) (node (lf 10846892702916925472774) (lf 8264952072126085890064) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 11953940559313576148996) (lf 140747891343368) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584161833) (lf 7305793433487435923464) (lf 7584161833) (lf 7584161833))) (node (node (lf 11610988683) (lf 864780748853870616) (lf 11610988683) (lf 11610988683)) (node (lf 130304812884133) (lf 8855446045267516456984) (lf 130304812884133) (lf 130304812884133)) (node (lf 1933508) (lf 882790749048438804) (lf 1933508) (lf 1933508)) (node (lf 140753663541480) (lf 1153055654958497812) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10182836929063844724740) (lf 810740302842593320) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64324987297813) (lf 8855220868584682405918) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191327264458147414166) (lf 1071946881670430756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326211) (lf 15570108496) (lf 3326211) (lf 3326211))) (node (node (lf 119309428007061) (lf 1080969474624847936) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548459) (lf 7379508373079091216430) (lf 1548459) (lf 1548459)) (node (lf 843843) (lf 972886381565771846) (lf 843843) (lf 843843)) (node (lf 3375425) (lf 1044942872669454404) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 1335429) (lf 1335429)) (node (lf 86321998758028) (lf 8264825971336519286800) (lf 86321998758028) (lf 86321998758028)) (node (lf 4094074909) (lf 8855337974269622157364) (lf 4094074909) (lf 4094074909)) (node (lf 7852597349) (lf 138005084799056) (lf 7852597349) (lf 7852597349))) (node (node (lf 79791760605864921497911300) (lf 878285499884830736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 8264843990133075312664) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503777927) (lf 972862741059141644) (lf 15503777927) (lf 15503777927)) (node (lf 7315742765) (lf 134149814779916) (lf 7315742765) (lf 7315742765))) (node (node (lf 87420906365063) (lf 783712101566103580) (lf 87420906365063) (lf 87420906365063)) (node (lf 855780147877691534) (lf 7895981168451274506268) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396716473473078722576) (lf 1130537656955863062) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7986798679) (lf 91270471270436) (lf 7986798679) (lf 7986798679))) (node (node (lf 47830433718291) (lf 963864884028997667) (lf 47830433718291) (lf 47830433718291)) (node (lf 12416606375) (lf 7895981175048344272936) (lf 12416606375) (lf 12416606375)) (node (lf 119311441666201) (lf 1130533259983028262) (lf 119311441666201) (lf 119311441666201)) (node (lf 3293455) (lf 17181868148) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 303139) (lf 7084261372214724771856) (lf 303139) (lf 303139)) (node (lf 516143) (lf 698136016694919176) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 1130534364192292972) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001391241) (lf 864780748316999696) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168335497) (lf 8855193843688383250456) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120437257) (lf 1130493675953225742) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927727) (lf 129751902421006) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973581) (lf 1008892084880957468) (lf 1140973581) (lf 1140973581)) (node (lf 4362444841) (lf 8265006121918684200988) (lf 4362444841) (lf 4362444841)) (node (lf 16443449493) (lf 14496235547) (lf 16443449493) (lf 16443449493)) (node (lf 1693418338057388088) (lf 129753513033766) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 118208171532435) (lf 963877534318641198) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953542169) (lf 7896107275837910876200) (lf 35737953542169) (lf 35737953542169)) (node (lf 761885) (lf 1044936279022436408) (lf 761885) (lf 761885)) (node (lf 3359007) (lf 7969885242734605287460) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3244397) (lf 13221666949) (lf 13221666949)) (node (lf 95119098552453) (lf 7895981161854204739600) (lf 95119098552453) (lf 95119098552453)) (node (lf 140750441906360) (lf 85221278613512) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577798375) (lf 9127460872) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 734173610880778264) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 7896017195049270280216) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 1107970730014720014) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211025) (lf 101165002326036) (lf 7584211025) (lf 7584211025))) (node (node (lf 9731932296) (lf 900827138461597726) (lf 9731932296) (lf 9731932296)) (node (lf 12148170899) (lf 6420241643651337650206) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 1130494776941264932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248944320) (lf 13153992772) (lf 17248944320) (lf 17248944320))) (node (node (lf 48932092846101) (lf 1080962877555081268) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288703145) (lf 8855247897879028072492) (lf 106115288703145) (lf 106115288703145)) (node (lf 12986944728738600517712) (lf 1044942876092203076) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 972878680488017976) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 10847144907794593103878) (lf 8265006115321614434320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495621) (lf 1130484879725854732) (lf 13490495621) (lf 13490495621)) (node (lf 132506789404873) (lf 7969885227341442498568) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95118293082253) (lf 963853888912646168) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 6641539521041959993372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15839297676) (lf 972862741596012564) (lf 15839297676) (lf 15839297676)) (node (lf 16443662547) (lf 10066984982) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339626131) (lf 963862690173468712) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740197) (lf 8264952079822667284510) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 1107975678689460260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 16509747280) (lf 3449251) (lf 3449251))) (node (node (lf 972878684850667668) (lf 1008916274136809507) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564843) (lf 7379562416274619760686) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 1130533262130511942) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 8781623064364780814404) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 1302559) (lf 6346382602065745772560) (lf 1302559) (lf 1302559)) (node (lf 499741) (lf 7896107289032050409536) (lf 499741) (lf 499741)) (node (lf 7315693637) (lf 1130533263338471512) (lf 7315693637) (lf 7315693637))) (node (node (lf 84122371432583) (lf 734173610343907344) (lf 84122371432583) (lf 84122371432583)) (node (lf 2751766537) (lf 6420178589958019465240) (lf 2751766537) (lf 2751766537)) (node (lf 44535120453701) (lf 1130533258238197772) (lf 44535120453701) (lf 44535120453701)) (node (lf 13429734148749317144620) (lf 9002749775282748817420) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10671497359) (lf 878300893853155356) (lf 10671497359) (lf 10671497359)) (node (lf 1071961176664227982) (lf 7084333436405832597532) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728659) (lf 16845668388) (lf 1728659) (lf 1728659)) (node (lf 7986913369) (lf 11006509092) (lf 7986913369) (lf 7986913369))) (node (node (lf 47830836371463) (lf 1008900880973791267) (lf 47830836371463) (lf 47830836371463)) (node (lf 16577405095) (lf 7379481348182792060968) (lf 16577405095) (lf 16577405095)) (node (lf 1008925627905540248) (lf 1130537658029604902) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162391) (lf 7305658340891777351716) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 8855148803294062952464) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 10402988040) (lf 12953575583) (lf 12953575583)) (node (lf 7449944167) (lf 1130538762373087342) (lf 7449944167) (lf 7449944167))) (node (node (lf 6198790635083801870468) (lf 963849490866397200) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160357) (lf 7379472332187444281368) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333810761) (lf 891797947900542990) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175194343) (lf 17181032462) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957263) (lf 756694358199435294) (lf 5435957263) (lf 5435957263)) (node (lf 7583834157) (lf 8855337961075482624028) (lf 7583834157) (lf 7583834157)) (node (lf 134154915823764) (lf 16846225512) (lf 134154915823764) (lf 134154915823764)) (node (lf 208914994790492) (lf 17181229094) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 14429708439) (lf 1008913530592428078) (lf 14429708439) (lf 14429708439)) (node (lf 3825639449) (lf 8855401018067335692328) (lf 3825639449) (lf 3825639449)) (node (lf 6510338079) (lf 1130534360702631992) (lf 6510338079) (lf 6510338079)) (node (lf 3522847) (lf 9076689887159191650340) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3244399) (lf 1006706695) (lf 1006706695)) (node (lf 125906229502117) (lf 7084333429808762830864) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 1130531058946473992) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 135249057988616) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887652990688889487364) (lf 878294296514854936) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3020201997) (lf 7896071238244798824472) (lf 3020201997) (lf 3020201997)) (node (lf 128107668906121) (lf 1130485979774369812) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584161873) (lf 127553281785876) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161191059) (lf 1008893184392585246) (lf 14161191059) (lf 14161191059)) (node (lf 16308920467) (lf 7895981169550786134046) (lf 16308920467) (lf 16308920467)) (node (lf 122610110881991) (lf 1130511269615927332) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303352131776) (lf 17181474884) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10330573028832560988168) (lf 900825483422752832) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 864792845361676440) (lf 8855301941074556616748) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1585320401323098192) (lf 1130534361507938372) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375413) (lf 8560262128882793775160) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 15503532199) (lf 8855337954478412857360) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 738675560435449868) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461640) (lf 81373255860236) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10537246853) (lf 1008895936929988632) (lf 10537246853) (lf 10537246853)) (node (lf 1433647) (lf 8264852999531353325596) (lf 1433647) (lf 1433647)) (node (lf 15973728454) (lf 1130537656821645332) (lf 15973728454) (lf 15973728454)) (node (lf 958579) (lf 17181098006) (lf 958579) (lf 958579))) (node (node (lf 99516339658901) (lf 1008898686447255592) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859493557) (lf 8265006123018195828766) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287348761) (lf 828753601303609382) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 135254426697816) (lf 3178761) (lf 3178761))) (node (node (lf 237595) (lf 1080981565829988387) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 7896107279136445759534) (lf 1466523) (lf 1466523)) (node (lf 1925351) (lf 1130537660177088582) (lf 1925351) (lf 1925351)) (node (lf 3293509) (lf 1153040265150922822) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 140751984590928) (lf 90117)) (node (lf 1269899) (lf 6198790635077291409424) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 8855446057362144362542) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925315) (lf 138003205521488) (lf 1925315) (lf 1925315))) (node (node (lf 40133315338247) (lf 3383707) (lf 40133315338247) (lf 40133315338247)) (node (lf 2751782949) (lf 6198808653873847435288) (lf 2751782949) (lf 2751782949)) (node (lf 12027736550504384708614) (lf 1130504670935449612) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1080992018976014504) (lf 101164465455116) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 25840603766799) (lf 734173611149213724) (lf 25840603766799) (lf 25840603766799)) (node (lf 25841409253391) (lf 7379454319987958022172) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192777) (lf 882790749182656534) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662517) (lf 7969732112650693017622) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516339626117) (lf 878297596391964716) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322458773) (lf 8265105202209998159902) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287234073) (lf 1130512369261789222) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178765) (lf 17181769832) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 86441664369572064459407374) (lf 7895909104260166680592) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058205) (lf 8855446067257749012544) (lf 12685058205) (lf 12685058205)) (node (lf 15906709733) (lf 1130533264412213352) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261111943) (lf 774708755769425936) (lf 110512261111943) (lf 110512261111943)) (node (lf 3825541129) (lf 8264852997332330070040) (lf 3825541129) (lf 3825541129)) (node (lf 57729796874311) (lf 1107970729880502284) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057823917) (lf 90169483231246) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96217938911367) (lf 900805692213452828) (lf 96217938911367) (lf 96217938911367)) (node (lf 7583686701) (lf 7084360458003596869660) (lf 7583686701) (lf 7583686701)) (node (lf 16443449555) (lf 13153894427) (lf 16443449555) (lf 16443449555)) (node (lf 7852597337) (lf 134151425392676) (lf 7852597337) (lf 7852597337))) (node (node (lf 87421443301511) (lf 1080971124496269356) (lf 87421443301511) (lf 87421443301511)) (node (lf 1107989974287270054) (lf 7379508369780556333096) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 2056415) (lf 882806692436803640) (lf 2056415) (lf 2056415)) (node (lf 3424537) (lf 7305739405685070168100) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 29140078370853) (lf 7895963147455695224848) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 1130494775062216712) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927751) (lf 78074452492296) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379454317793767399556) (lf 1008913528579162128) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1044928033423917192) (lf 7084333434206809341976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527523827993837576) (lf 1044920335231418382) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1080995317913796782) (lf 7969732108252646506510) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10035389073414974177288) (lf 878297595452440606) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7583834129) (lf 6420223629252828135454) (lf 7583834129) (lf 7583834129)) (node (lf 65426915254343) (lf 16375832692) (lf 65426915254343) (lf 65426915254343)) (node (lf 210014640652382) (lf 127555697705016) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 31337759301653) (lf 878307492533633076) (lf 31337759301653) (lf 31337759301653)) (node (lf 11511056563710483300376) (lf 7895990184446622285868) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1843423) (lf 140754334187576) (lf 1843423) (lf 1843423)) (node (lf 3326245) (lf 9003056033251550101540) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 7084360451406527102992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1459221259681833026) (lf 1130537656016338952) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1908841) (lf 7969741112153366380552) (lf 1908841) (lf 1908841))) (node (node (lf 9731940491) (lf 810737553325326360) (lf 9731940491) (lf 9731940491)) (node (lf 130303739125925) (lf 8855337958876459368472) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874296242312) (lf 1130494775867523092) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 141303419347177) (lf 17181081620) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15944596496389) (lf 878296496611885096) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339638464533) (lf 7379481342685233922078) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068439) (lf 1044925283906158628) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227907) (lf 135253218738246) (lf 3227907) (lf 3227907))) (node (node (lf 119309428007063) (lf 1008911880586788928) (lf 119309428007063) (lf 119309428007063)) (node (lf 11584834534455200006170) (lf 8855401020266358947884) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 843877) (lf 140754334285892) (lf 843877) (lf 843877)) (node (lf 3391803) (lf 8560181070686570725444) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3490121) (lf 1106053) (lf 1106053)) (node (lf 10478164998020038606860) (lf 7084234350616960499728) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 8855301945472603127860) (lf 4362575901) (lf 4362575901)) (node (lf 1597603) (lf 130852286480464) (lf 1597603) (lf 1597603))) (node (node (lf 40134926082057) (lf 3539327) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825541159) (lf 7084252369413516525592) (lf 3825541159) (lf 3825541159)) (node (lf 127008023060679) (lf 1130512367516958732) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726059) (lf 118756651761676) (lf 15906726059) (lf 15906726059))) (node (node (lf 87420906365067) (lf 774708756574732316) (lf 87420906365067) (lf 87420906365067)) (node (lf 131404458746023) (lf 6641602571436743295004) (lf 131404458746023) (lf 131404458746023)) (node (lf 1513271053890756680) (lf 972862741730230294) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 974951) (lf 8560172038198548529174) (lf 974951) (lf 974951))) (node (node (lf 6641530511650192507012) (lf 878307491996762156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002839869819446395028) (lf 6641602578033813061672) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384969) (lf 1130522264866586662) (lf 14564384969) (lf 14564384969)) (node (lf 3162383) (lf 135255903092846) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 999903581552459918) (lf 6346391609265000529936) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592287) (lf 8855446079352376918102) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 1130537662458789992) (lf 16443613413) (lf 16443613413))) (node (node (lf 92919001325701) (lf 878297594512916496) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716168335525) (lf 7379454317788934766616) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 10403037198) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 9530114062) (lf 1957999) (lf 1957999))) (node (node (lf 6420178585566483398790) (lf 963856087936163868) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362461201) (lf 8855247889082935050268) (lf 4362461201) (lf 4362461201)) (node (lf 16443400341) (lf 16845946950) (lf 16443400341) (lf 16443400341)) (node (lf 1693418338862825560) (lf 11140726822) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 118207768879239) (lf 878307492130979886) (lf 118207768879239) (lf 118207768879239)) (node (lf 1107989973884518550) (lf 7896071247040891846696) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 137453853360282) (lf 138001057972280) (lf 137453853360282) (lf 137453853360282)) (node (lf 3440925) (lf 9076626836764408348708) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414891845003001860) (lf 6641602564839673528336) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231151800) (lf 1130511267736879112) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 101164197019656) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 734172511369134104) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 8855220865286147522584) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 1130534357884059662) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211053) (lf 8559964871516177481748) (lf 7584211053) (lf 7584211053))) (node (node (lf 79724123619464) (lf 864777994370547742) (lf 79724123619464) (lf 79724123619464)) (node (lf 1466419) (lf 7895963155152276619294) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 2097307) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720439936224313406) (lf 135252279214136) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 48932092846103) (lf 1008905279020367907) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953526441) (lf 7379508371979579588652) (lf 12953526441) (lf 12953526441)) (node (lf 1826975) (lf 138001863278660) (lf 1826975) (lf 1826975)) (node (lf 3260711) (lf 7969876236634862157862) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 4765048839) (lf 4765048839)) (node (lf 10847144907794660253730) (lf 8855247882485865283600) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1459221259480481796) (lf 140754333794312) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129453998121) (lf 882780299124572168) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 86321394720901) (lf 864774695835664408) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739076749) (lf 6198817663272125448220) (lf 130303739076749) (lf 130303739076749)) (node (lf 1605772) (lf 1130511268542185492) (lf 1605772) (lf 1605772)) (node (lf 140753663525096) (lf 90170020102166) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 86321931657363) (lf 810740296400142376) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593337380) (lf 7084360459103108497438) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 1130534359360454692) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3350935) (lf 15838576720) (lf 3350935) (lf 3350935))) (node (node (lf 119309428007049) (lf 963880277192015907) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548443) (lf 7896017207143898185774) (lf 1548443) (lf 1548443)) (node (lf 876611) (lf 1130522267014070342) (lf 876611) (lf 876611)) (node (lf 3408193) (lf 140750642348100) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (node (lf 103364630364308) (lf 8855121781696298680336) (lf 103364630364308) (lf 103364630364308)) (node (lf 499765) (lf 8265105214304626065460) (lf 499765) (lf 499765)) (node (lf 7047258181) (lf 138005219033168) (lf 7047258181) (lf 7047258181))) (node (node (lf 79791760605869319544422404) (lf 734172510832263184) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999399) (lf 8855139800492854706200) (lf 57728185999399) (lf 57728185999399)) (node (lf 127008023044231) (lf 1130522263121756172) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584194661) (lf 135249326424076) (lf 7584194661) (lf 7584194661))) (node (node (lf 96216999387271) (lf 878297595318222876) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176664260774) (lf 8264916049926136627228) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 1107970730551590934) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 101166076067876) (lf 16577880279) (lf 16577880279))) (node (node (lf 17044108140551) (lf 963864889196724268) (lf 17044108140551) (lf 17044108140551)) (node (lf 12416606359) (lf 8264916056523206393896) (lf 12416606359) (lf 12416606359)) (node (lf 15101272265) (lf 1071947981182058534) (lf 15101272265) (lf 15101272265)) (node (lf 3457297) (lf 17181884534) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 319523) (lf 7379409277394614468624) (lf 319523) (lf 319523)) (node (lf 516127) (lf 698139315229851656) (lf 516127) (lf 516127)) (node (lf 16443547813) (lf 1130537662727225452) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 864770297789153296) (lf 110511187435657) (lf 110511187435657)) (node (lf 128105521160359) (lf 6420241640352802766872) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745221) (lf 747682759824424974) (lf 57730333745221) (lf 57730333745221)) (node (lf 13503521126143666995246) (lf 130851414065166) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 44531361898509) (lf 1008913529384468508) (lf 44531361898509) (lf 44531361898509)) (node (lf 3020234769) (lf 8855301932278463594524) (lf 3020234769) (lf 3020234769)) (node (lf 16443285653) (lf 14496784472) (lf 16443285653) (lf 16443285653)) (node (lf 1693417238545760312) (lf 130853024677926) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 14429642899) (lf 1008901980485435427) (lf 14429642899) (lf 14429642899)) (node (lf 4362543157) (lf 8265042157312772997160) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 1130531062167699512) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 8560181053094384680996) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (node (lf 125905692598437) (lf 8264916043329066860560) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 137997836746760) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 118756383326216) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957888523) (lf 711652308504789016) (lf 24740957888523) (lf 24740957888523)) (node (lf 15772000427) (lf 8264952076524132401176) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 1130538755930636302) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722695761) (lf 107762072190996) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675923) (lf 963857187447791646) (lf 1543675923) (lf 1543675923)) (node (lf 16308936883) (lf 6641602572536254922782) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215052822) (lf 828752501791981604) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248813248) (lf 118760409858116) (lf 17248813248) (lf 17248813248))) (node (node (lf 48932092846089) (lf 1080971125033140276) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288703129) (lf 7379562415175108132908) (lf 106115288703129) (lf 106115288703129)) (node (lf 1585320401457348696) (lf 1130531062973005892) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211569) (lf 1044936275599687736) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 11745435815) (lf 8855301925681393827856) (lf 11745435815) (lf 11745435815)) (node (lf 13490495621) (lf 698140415009931276) (lf 13490495621) (lf 13490495621)) (node (lf 132506789404841) (lf 972852292208951304) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10537279629) (lf 963853888912908312) (lf 10537279629) (lf 10537279629)) (node (lf 1062952877763674252) (lf 7084261378811794538524) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14966907023) (lf 1044920335634071572) (lf 14966907023) (lf 14966907023)) (node (lf 16577880275) (lf 118757322850326) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312403) (lf 963862685005930536) (lf 10537312403) (lf 10537312403)) (node (lf 134702591025331) (lf 8855247890182446678046) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777753) (lf 1130538757407031332) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 2097232) (lf 3514795) (lf 3514795))) (node (node (lf 7969822186296669536392) (lf 1008916274136809539) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564827) (lf 7896071250339426730030) (lf 1564827) (lf 1564827)) (node (lf 1990885) (lf 1071965573368102982) (lf 1990885) (lf 1990885)) (node (lf 3178821) (lf 1153040265016705092) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (node (lf 10551816850382935736334) (lf 6420169578360718196752) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559221) (lf 8265042170506912530496) (lf 12953559221) (lf 12953559221)) (node (lf 7315693605) (lf 1071975468972752984) (lf 7315693605) (lf 7315693605))) (node (node (lf 92918464454791) (lf 711647910458277904) (lf 92918464454791) (lf 92918464454791)) (node (lf 7046766629) (lf 6641539518842936737816) (lf 7046766629) (lf 7046766629)) (node (lf 48933166964805) (lf 1071941932861472780) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177963) (lf 81373390077966) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745239183) (lf 864780749122306076) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 7379481341585722294300) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 11141341222) (lf 16309215443) (lf 16309215443)) (node (lf 7986913337) (lf 118758262374436) (lf 7986913337) (lf 7986913337))) (node (node (lf 10256777027746147745798) (lf 1008900885470511148) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577405079) (lf 7895990182247599030312) (lf 16577405079) (lf 16577405079)) (node (lf 778333) (lf 1107976778201088038) (lf 778333) (lf 778333)) (node (lf 3211543) (lf 7969741127546529169444) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 6346436645261274316816) (lf 1368227) (lf 1368227)) (node (lf 1564847) (lf 16845438984) (lf 1564847) (lf 1564847)) (node (lf 7986815079) (lf 140753461534830) (lf 7986815079) (lf 7986815079))) (node (node (lf 7379382255801213173892) (lf 963877532305375248) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 7895981166252251250712) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852041) (lf 85221681266702) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192058031) (lf 6125057700878335901710) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1140957193) (lf 756691603313459230) (lf 1140957193) (lf 1140957193)) (node (lf 7583670289) (lf 8265105201110486532124) (lf 7583670289) (lf 7583670289)) (node (lf 134154513055892) (lf 15838961772) (lf 134154513055892) (lf 134154513055892)) (node (lf 208914994790460) (lf 107764488110136) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 14429642887) (lf 1080959575597105187) (lf 14429642887) (lf 14429642887)) (node (lf 35737953443865) (lf 8855446054063609479208) (lf 35737953443865) (lf 35737953443865)) (node (lf 778327) (lf 1098979474550980664) (lf 778327) (lf 778327)) (node (lf 3178789) (lf 1153030367264423972) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (node (lf 6641602578041397330052) (lf 7379481334988652527632) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 1130533257969762312) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 17180983304) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887652997286160605194) (lf 774708756306296856) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7315234853) (lf 8265006119719660945432) (lf 7315234853) (lf 7315234853)) (node (lf 1044953874296258756) (lf 16845537300) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13577312605488510992464) (lf 129752305074196) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161207443) (lf 1080950779503992862) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 8264916051025648255006) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 891802896575283236) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162371) (lf 13288210502) (lf 3162371) (lf 3162371))) (node (node (lf 10330573028832560971784) (lf 963875879145439267) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 516157) (lf 7896107278036934131756) (lf 516157) (lf 516157)) (node (lf 141302345490649) (lf 1098986071620747332) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391797) (lf 1153052358839484472) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (node (lf 11745419399) (lf 8265105194513416765456) (lf 11745419399) (lf 11745419399)) (node (lf 12027736550504451858498) (lf 1130493675819008012) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1080992019110461608) (lf 7231790286609372577804) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11610988677) (lf 1008889885857701912) (lf 11610988677) (lf 11610988677)) (node (lf 3154468879) (lf 8855148809891132719132) (lf 3154468879) (lf 3154468879)) (node (lf 14899789966) (lf 1130538756333289492) (lf 14899789966) (lf 14899789966)) (node (lf 7852679221) (lf 6125057705276382412822) (lf 7852679221) (lf 7852679221))) (node (node (lf 10537345173) (lf 1008898681950724136) (lf 10537345173) (lf 10537345173)) (node (lf 101716973625493) (lf 8855301933377975222302) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401673) (lf 1130504672680280102) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 17181638744) (lf 3211529) (lf 3211529))) (node (node (lf 253979) (lf 1080981571400237142) (lf 253979) (lf 253979)) (node (lf 2056371) (lf 8265042160611307880494) (lf 2056371) (lf 2056371)) (node (lf 1990887) (lf 1107994370387132486) (lf 1990887) (lf 1990887)) (node (lf 3342661) (lf 1044953867785797712) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 1108013059601662032) (lf 90119)) (node (lf 1286173) (lf 6346364587667236257808) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 7379562419573154644020) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 127553751547984) (lf 1925283) (lf 1925283))) (node (node (lf 22541666230281) (lf 3408255) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174565) (lf 6346382606463792283672) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430052551) (lf 882790748511567884) (lf 14430052551) (lf 14430052551)) (node (lf 7449976939) (lf 107761535320076) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750411) (lf 711654507528044572) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026049777679) (lf 7895963154052764991516) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750363153) (lf 891797948437413910) (lf 53331750363153) (lf 53331750363153)) (node (lf 134706416615604) (lf 8560027923010472411158) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10537312389) (lf 810742501865848876) (lf 10537312389) (lf 10537312389)) (node (lf 6936804533563976614036) (lf 8855401012569777553438) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288921) (lf 91269867634726) (lf 6510288921) (lf 6510288921)) (node (lf 3195149) (lf 134156257230956) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 855771350710796430) (lf 8264843985735028801552) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12684992669) (lf 8265105225299742343240) (lf 12684992669) (lf 12684992669)) (node (lf 16443580645) (lf 1071984265065775208) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122371432581) (lf 774698305241579536) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046897705) (lf 8855148807692109463576) (lf 7046897705) (lf 7046897705)) (node (lf 44535120453641) (lf 1130538755796418572) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177901) (lf 91268994875406) (lf 16175177901) (lf 16175177901))) (node (node (lf 10671480967) (lf 900827138327379996) (lf 10671480967) (lf 10671480967)) (node (lf 4362461225) (lf 7379508363183486566428) (lf 4362461225) (lf 4362461225)) (node (lf 14564352149) (lf 13154607172) (lf 14564352149) (lf 14564352149)) (node (lf 7852597305) (lf 135250937036836) (lf 7852597305) (lf 7852597305))) (node (node (lf 10671562903) (lf 810743601377476654) (lf 10671562903) (lf 10671562903)) (node (lf 1107989974287270038) (lf 7896017203845363302440) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1826971) (lf 1130511270958104632) (lf 1826971) (lf 1826971)) (node (lf 3490073) (lf 7969822192339821985828) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074084997) (lf 3424615) (lf 11074084997) (lf 11074084997)) (node (lf 88253503491431971867082756) (lf 8264898028930557345808) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197728441) (lf 828747552714588168) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927719) (lf 81372987424776) (lf 7449927719) (lf 7449927719))) (node (node (lf 1138699) (lf 1080943082922598416) (lf 1138699) (lf 1138699)) (node (lf 8560118005452542083208) (lf 7379481339386699038744) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485861384) (lf 1130531059349127182) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1974385) (lf 8560027918612425900046) (lf 1974385) (lf 1974385))) (node (node (lf 79724190736521) (lf 810737553727979550) (lf 79724190736521) (lf 79724190736521)) (node (lf 11216124825265393434640) (lf 6641584558137745408030) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 48934106488855) (lf 16846323828) (lf 48934106488855) (lf 48934106488855)) (node (lf 210014640652350) (lf 129754720993336) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 48929945346069) (lf 900818892459933748) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526453) (lf 8264925065921484406828) (lf 12953526453) (lf 12953526453)) (node (lf 15101321375) (lf 891820488761327684) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 1153055656032239652) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764852231) (lf 3252619) (lf 4764852231) (lf 4764852231)) (node (lf 1368103) (lf 7379508356586416799760) (lf 1368103) (lf 1368103)) (node (lf 1459205866317692932) (lf 1107970729612066824) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7584161895) (lf 8560036922513145774088) (lf 7584161895) (lf 7584161895))) (node (node (lf 95118293049483) (lf 810731500307120152) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739125901) (lf 8265105198911463276568) (lf 130303739125901) (lf 130303739125901)) (node (lf 1486246156182241290) (lf 828747553519894548) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 132507124990184) (lf 7969732111551181389844) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 29139004497941) (lf 783718705078321192) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864357) (lf 7895990176750040891422) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 1130531060825522212) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260675) (lf 17181491270) (lf 3260675) (lf 3260675))) (node (node (lf 101715094446217) (lf 1008911876090257472) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564861) (lf 8855446056262632734764) (lf 1564861) (lf 1564861)) (node (lf 876645) (lf 108862053679174) (lf 876645) (lf 876645)) (node (lf 3506491) (lf 1153030369411907652) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 1138821) (lf 1138821)) (node (lf 85837127663780156267462668) (lf 7379382255796850196496) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532541) (lf 7896107282434980642868) (lf 532541) (lf 532541)) (node (lf 8929278100447367282850) (lf 138004682096720) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79790579942186610048679940) (lf 98966985793588) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751782921) (lf 7379400274593406222360) (lf 2751782921) (lf 2751782921)) (node (lf 15503909063) (lf 85221547048972) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 127552744914956) (lf 1941613) (lf 1941613))) (node (node (lf 96216999387275) (lf 878296495806578716) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384938639) (lf 7084324429206577840156) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271052884049936) (lf 1044920335768289302) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 974935) (lf 8707908120375079010326) (lf 974935) (lf 974935))) (node (node (lf 1237015) (lf 900814494413422636) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 7084324435803647606824) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384921) (lf 1044926383417786406) (lf 14564384921) (lf 14564384921)) (node (lf 3211535) (lf 17181818990) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 6420178585559972954128) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 532543) (lf 698134917183275016) (lf 532543) (lf 532543)) (node (lf 15906676933) (lf 1130538761970434152) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370117) (lf 810737552788455440) (lf 110511187370117) (lf 110511187370117)) (node (lf 92919941079177) (lf 7895963151853741735960) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933703852101) (lf 16845488142) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584210991) (lf 118756785979406) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 963877533110681628) (lf 1187857) (lf 1187857)) (node (lf 7583834159) (lf 7379562406379015110684) (lf 7583834159) (lf 7583834159)) (node (lf 16443449541) (lf 1269840) (lf 16443449541) (lf 16443449541)) (node (lf 1693418338862825528) (lf 118758396592166) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 14429659287) (lf 900815593925050414) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 8265006128515753967656) (lf 1515577) (lf 1515577)) (node (lf 794717) (lf 972878684984377400) (lf 794717) (lf 794717)) (node (lf 3490077) (lf 7305793448880598712356) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3342697) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 7084324422609508073488) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441922748) (lf 891797947497889800) (lf 140750441922748) (lf 140750441922748)) (node (lf 108203214782563847118569510) (lf 107761266884616) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 11476787339) (lf 702645109250031640) (lf 11476787339) (lf 11476787339)) (node (lf 3154485291) (lf 7084360455804573614104) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906183) (lf 1098963530759962638) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129856913489) (lf 90169885884436) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731948684) (lf 900806791724818462) (lf 9731948684) (lf 9731948684)) (node (lf 11289920812058490978322) (lf 8264898036627138740254) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 103367511432038939215151174) (lf 2097403) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419248833) (lf 17181376568) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 31337759285257) (lf 1008905283517022260) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526425) (lf 7896017206044386557996) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 972885282054144068) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 972868784883367974) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 7379562399781945344016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646789) (lf 698136016963354636) (lf 1646789) (lf 1646789)) (node (lf 7047028777) (lf 7969876220142187741192) (lf 7047028777) (lf 7047028777))) (node (node (lf 95117487743109) (lf 900803493190197272) (lf 95117487743109) (lf 95117487743109)) (node (lf 846771849111306380) (lf 6346391615862070296604) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1933452) (lf 1130512368053829652) (lf 1933452) (lf 1933452)) (node (lf 7986913395) (lf 101165136543766) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516071190675) (lf 878300894658461736) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 7379508364282998194206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 1098968479434702884) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3375365) (lf 15972810832) (lf 3375365) (lf 3375365))) (node (node (lf 828746454143238280) (lf 963880277192015939) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056381) (lf 8264952088618760306734) (lf 2056381) (lf 2056381)) (node (lf 106994141370981130044981282) (lf 1044943975603830854) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506497) (lf 8560262135479863541828) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 1138823) (lf 1138823)) (node (lf 103364630364300) (lf 5829873768000938803216) (lf 103364630364300) (lf 103364630364300)) (node (lf 4094009373) (lf 8855401024664405458996) (lf 4094009373) (lf 4094009373)) (node (lf 7047258149) (lf 1044953871208480856) (lf 7047258149) (lf 7047258149))) (node (node (lf 79791760605869320014209030) (lf 702640711203520528) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241161) (lf 6198817661073102192664) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466154191170060422) (lf 1044920335097200652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194605) (lf 17181016076) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956871) (lf 810733698323603484) (lf 9731956871) (lf 9731956871)) (node (lf 1071952929991475342) (lf 8855211860285916020764) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761491) (lf 1130538756467507222) (lf 1761491) (lf 1761491)) (node (lf 135805928259798) (lf 107763145932836) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47830836387863) (lf 963864884029186092) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819308711) (lf 6641611585233067819048) (lf 12819308711) (lf 12819308711)) (node (lf 15101272217) (lf 1130534359494672422) (lf 15101272217) (lf 15101272217)) (node (lf 3195157) (lf 6789149506826970382372) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 352291) (lf 7895918111459421437968) (lf 352291) (lf 352291)) (node (lf 1581247) (lf 1130484879457419272) (lf 1581247) (lf 1581247)) (node (lf 15369543845) (lf 1130537662861443182) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261177481) (lf 900799095143424016) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447402121) (lf 6641602569237720039448) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166948361) (lf 882790748645785614) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194347) (lf 134149948997646) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973577) (lf 1080953531236483100) (lf 1140973577) (lf 1140973577)) (node (lf 7583670313) (lf 7896107269240841109532) (lf 7583670313) (lf 7583670313)) (node (lf 134154915823812) (lf 16846094424) (lf 134154915823812) (lf 134154915823812)) (node (lf 2056435) (lf 134151559610406) (lf 2056435) (lf 2056435))) (node (node (lf 10671546503) (lf 1008901984982138926) (lf 10671546503) (lf 10671546503)) (node (lf 31339638497305) (lf 8855337967672552390696) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510338135) (lf 1130533261190987832) (lf 6510338135) (lf 6510338135)) (node (lf 3440927) (lf 8707755005684329529380) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7231862348606289805445) (lf 3162479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517145063557) (lf 8855211853688846254096) (lf 99517145063557) (lf 99517145063557)) (node (lf 581699) (lf 1130522262853320712) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 127552476479496) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957921293) (lf 878288798956634136) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745452171) (lf 8855247886883911794712) (lf 11745452171) (lf 11745452171)) (node (lf 119310502109321) (lf 140747891392526) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584194665) (lf 9932767252) (lf 7584194665) (lf 7584194665))) (node (node (lf 3422740499) (lf 963877533244899358) (lf 3422740499) (lf 3422740499)) (node (lf 1466515) (lf 7084324430306089467934) (lf 1466515) (lf 1466515)) (node (lf 103367511432038389123694614) (lf 1130504672546062372) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303352131776) (lf 127556503011396) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10330428896601853558792) (lf 900825483422728227) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101716973658265) (lf 7896071249239915102252) (lf 101716973658265) (lf 101716973658265)) (node (lf 1585320401457348688) (lf 1130533261996294212) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244337) (lf 1071957873766563896) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134610055) (lf 3375485) (lf 10134610055) (lf 10134610055)) (node (lf 127005338443943) (lf 7896107262643771342864) (lf 127005338443943) (lf 127005338443943)) (node (lf 1876165) (lf 10403020812) (lf 1876165) (lf 1876165)) (node (lf 132506789388457) (lf 8560262102494514708488) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11611021453) (lf 963877532842246168) (lf 11611021453) (lf 11611021453)) (node (lf 8707709974640019669132) (lf 7379409283991684235292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040648847) (lf 1130533258775068692) (lf 16040648847) (lf 16040648847)) (node (lf 9224480056519836713138) (lf 127553416003606) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12147925139) (lf 963877533915988008) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447589) (lf 7379562407478526738462) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348809) (lf 140748495478820) (lf 53332287348809) (lf 53332287348809)) (node (lf 3547567) (lf 127557845188696) (lf 3547567) (lf 3547567))) (node (node (lf 972878684850667656) (lf 1080973872671359048) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056383) (lf 8265006131814288850990) (lf 2056383) (lf 2056383)) (node (lf 1876163) (lf 1130534361642156102) (lf 1876163) (lf 1876163)) (node (lf 3195205) (lf 972886377069412422) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 10551960965571011592206) (lf 6641530507245635469328) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559213) (lf 8855337980866691924032) (lf 12953559213) (lf 12953559213)) (node (lf 7852564549) (lf 1130534362850115672) (lf 7852564549) (lf 7852564549))) (node (node (lf 110510650499207) (lf 878288798419763216) (lf 110510650499207) (lf 110510650499207)) (node (lf 31338833158153) (lf 7084261376612771282968) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259987013) (lf 1130534357749841932) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057873069) (lf 6051198666989325418510) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 96217938911371) (lf 864776894858919964) (lf 96217938911371) (lf 96217938911371)) (node (lf 3154485289) (lf 7895990175650529263644) (lf 3154485289) (lf 3154485289)) (node (lf 14430134419) (lf 16845684774) (lf 14430134419) (lf 14430134419)) (node (lf 7986815065) (lf 127554355527716) (lf 7986815065) (lf 7986815065))) (node (node (lf 87421443301523) (lf 1008900880973979692) (lf 87421443301523) (lf 87421443301523)) (node (lf 12013854871) (lf 8264925063722461151272) (lf 12013854871) (lf 12013854871)) (node (lf 761939) (lf 1130538757541249062) (lf 761939) (lf 761939)) (node (lf 3277079) (lf 8560036937906308562980) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 1400995) (lf 6420223621556246741008) (lf 1400995) (lf 1400995)) (node (lf 1564831) (lf 738675560167014408) (lf 1564831) (lf 1564831)) (node (lf 7047274567) (lf 1130538762775740532) (lf 7047274567) (lf 7047274567))) (node (node (lf 7379454313395251101828) (lf 1008885487810928656) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160329) (lf 8264916047727113371672) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 137998239399950) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194287) (lf 6789140487533087719438) (lf 16175194287) (lf 16175194287))) (node (node (lf 44531361882121) (lf 774708756708950046) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362412049) (lf 8855401011470265925660) (lf 4362412049) (lf 4362412049)) (node (lf 134154915709076) (lf 16846258284) (lf 134154915709076) (lf 134154915709076)) (node (lf 208914994659388) (lf 108863999754296) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 7895918115861830975622) (lf 1080959579020197934) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543145) (lf 6641611587432091074604) (lf 4362543145) (lf 4362543145)) (node (lf 6376054815) (lf 1130537659237564472) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 8560262117887677497380) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3309935) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113757855906) (lf 7895990169053459496976) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 1071941932593037320) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 7969732104954111623176) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887652997286160605188) (lf 878296495538143256) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7315234829) (lf 8855301930079440338968) (lf 7315234829) (lf 7315234829)) (node (lf 972888033719779464) (lf 738675560972320788) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507192107241) (lf 130851816718356) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 1080953531370700830) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 8855211861385427648542) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 1130512369127571492) (lf 119311441649815) (lf 119311441649815)) (node (lf 3187075) (lf 118760544075846) (lf 3187075) (lf 3187075))) (node (node (lf 84122774184073) (lf 963875884313002048) (lf 84122774184073) (lf 84122774184073)) (node (lf 499739) (lf 8265042159511796252716) (lf 499739) (lf 499739)) (node (lf 15101313240) (lf 1130537660042870852) (lf 15101313240) (lf 15101313240)) (node (lf 3424565) (lf 1153055657374416952) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (node (lf 15503581351) (lf 8855401004873196158992) (lf 15503581351) (lf 15503581351)) (node (lf 12027664485213765386246) (lf 747682759690207244) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8855486620552901755048) (lf 6051207673089068548108) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11611119757) (lf 1008913529116033048) (lf 11611119757) (lf 11611119757)) (node (lf 3154436111) (lf 6420223628153316507676) (lf 3154436111) (lf 3154436111)) (node (lf 15973531790) (lf 16845553686) (lf 15973531790) (lf 15973531790)) (node (lf 958565) (lf 6789140491931134230550) (lf 958565) (lf 958565))) (node (node (lf 99516071190661) (lf 1008913530189774888) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025317) (lf 7896107270340352737310) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106505241) (lf 882796796832153638) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227913) (lf 130857453863016) (lf 3227913) (lf 3227913))) (node (node (lf 1286299) (lf 1080987063388209187) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 8855337970971087274030) (lf 1400987) (lf 1400987)) (node (lf 1892547) (lf 1130538759688732742) (lf 1892547) (lf 1892547)) (node (lf 3162439) (lf 1062968266563715152) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 10478020865789331144716) (lf 6420151563962208682000) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 7896071253637961613364) (lf 4362575925) (lf 4362575925)) (node (lf 1990851) (lf 138004279394384) (lf 1990851) (lf 1990851))) (node (node (lf 40133852274697) (lf 3441023) (lf 40133852274697) (lf 40133852274697)) (node (lf 22542605918217) (lf 6420169582758764707864) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503794375) (lf 1130511268005314572) (lf 15503794375) (lf 15503794375)) (node (lf 7449960523) (lf 108861046964236) (lf 7449960523) (lf 7449960523))) (node (node (lf 9961376916589078724614) (lf 878288799225069596) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 96218744414351) (lf 8264898035527627112476) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843385361) (lf 1130512368188047382) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023543) (lf 8781388851895389683734) (lf 2023543) (lf 2023543))) (node (node (lf 12147990677) (lf 878300894926897196) (lf 12147990677) (lf 12147990677)) (node (lf 9002857885867424759972) (lf 8855446048566051340318) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973286937) (lf 137999850012710) (lf 5973286937) (lf 5973286937)) (node (lf 3244301) (lf 135255768875116) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 999886538786652302) (lf 8855139796094808195088) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564735) (lf 8855401035659521736776) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 1130534363923857512) (lf 15638241477) (lf 15638241477))) (node (node (lf 92918464454789) (lf 878296495001272336) (lf 92918464454789) (lf 92918464454789)) (node (lf 7046766601) (lf 6641584554839210524696) (lf 7046766601) (lf 7046766601)) (node (lf 57730333745223) (lf 140747891376140) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676909) (lf 101164599672846) (lf 15906676909) (lf 15906676909))) (node (node (lf 11745222791) (lf 963856087935901724) (lf 11745222791) (lf 11745222791)) (node (lf 3154452497) (lf 7896017197248293535772) (lf 3154452497) (lf 3154452497)) (node (lf 16443400389) (lf 16845930564) (lf 16443400389) (lf 16443400389)) (node (lf 7852466233) (lf 17181212708) (lf 7852466233) (lf 7852466233))) (node (node (lf 118208171548823) (lf 878300895061114926) (lf 118208171548823) (lf 118208171548823)) (node (lf 1107986675349635222) (lf 8264952085320225423400) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2056403) (lf 1130512370469748792) (lf 2056403) (lf 2056403)) (node (lf 3375389) (lf 8560118002699601379364) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044227608610) (lf 8855193839290336739344) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115624304824) (lf 1130504670667014152) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986798663) (lf 90169080578056) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 1080953530431176720) (lf 1006739467) (lf 1006739467)) (node (lf 1044936279962468488) (lf 7895990173451506008088) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119310502125765) (lf 1130533258372415502) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129856946281) (lf 9002749776382260445198) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724123619464) (lf 810734798842003486) (lf 79724123619464) (lf 79724123619464)) (node (lf 11216124835161132302352) (lf 7084306415907579953182) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 65426915254295) (lf 16510050422) (lf 65426915254295) (lf 65426915254295)) (node (lf 210014640521278) (lf 130854232637496) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 31337759301641) (lf 963869287243235380) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416622761) (lf 8855220876281263800364) (lf 12416622761) (lf 12416622761)) (node (lf 1827031) (lf 1130512371275055172) (lf 1827031) (lf 1827031)) (node (lf 3211559) (lf 8560118003799113007142) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617434119) (lf 3375481) (lf 2617434119) (lf 2617434119)) (node (lf 56628003282983) (lf 7896017190651223769104) (lf 56628003282983) (lf 56628003282983)) (node (lf 11953940559313576148996) (lf 1130538755527983112) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584161865) (lf 9002758780282980319240) (lf 7584161865) (lf 7584161865))) (node (node (lf 10537246859) (lf 878300893584719896) (lf 10537246859) (lf 10537246859)) (node (lf 103915460010125) (lf 8855401009271242670104) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906414733) (lf 1130504671472320532) (lf 15906414733) (lf 15906414733)) (node (lf 140753663541484) (lf 9002839851673342902292) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 29139004465157) (lf 810740295393411107) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325255864341) (lf 8264925058224903012382) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571270) (lf 1130533259848810532) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293443) (lf 14496235600) (lf 3293443) (lf 3293443))) (node (node (lf 119307280490633) (lf 1008913531800387648) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548467) (lf 7084360467899201519662) (lf 1548467) (lf 1548467)) (node (lf 827459) (lf 138001997496390) (lf 827459) (lf 827459)) (node (lf 3350935) (lf 972885277557784644) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (node (lf 103914386137229) (lf 7895891089861657165840) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 8265042163909842763828) (lf 4094074925) (lf 4094074925)) (node (lf 7315726437) (lf 134150821412944) (lf 7315726437) (lf 7315726437))) (node (node (lf 79791760533807327459983364) (lf 734170311808974864) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7046766631) (lf 7895909108658213191704) (lf 7046766631) (lf 7046766631)) (node (lf 14430036103) (lf 137998105182220) (lf 14430036103) (lf 14430036103)) (node (lf 7584194667) (lf 129751768203276) (lf 7584194667) (lf 7584194667))) (node (node (lf 9731956875) (lf 783715955829489692) (lf 9731956875) (lf 9731956875)) (node (lf 131404458745999) (lf 7379472334386467536924) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513271053890756624) (lf 1071941933532561430) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7986896983) (lf 1153056754604359702) (lf 7986896983) (lf 7986896983))) (node (node (lf 17044108140563) (lf 900827139401121836) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424645268) (lf 7379472340983537303592) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509721) (lf 1130531060959739942) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244303) (lf 135256305746036) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 1335331) (lf 6641539514444890226704) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 1130480481410842632) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 140754334580840) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261111941) (lf 878300893047848976) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447402149) (lf 8264898033328603856920) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 738675560569667598) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960495) (lf 127552879132686) (lf 7449960495) (lf 7449960495))) (node (node (lf 9346855575561) (lf 1008895937198424092) (lf 9346855575561) (lf 9346855575561)) (node (lf 7583686673) (lf 7896071240443822080028) (lf 7583686673) (lf 7583686673)) (node (lf 14564237461) (lf 2056272) (lf 14564237461) (lf 14564237461)) (node (lf 1693418338862694456) (lf 127554489745446) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10671546515) (lf 963865983540641827) (lf 10671546515) (lf 10671546515)) (node (lf 35737953542185) (lf 8855301938875533361192) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321693) (lf 1130522266074546232) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 7969876235535350530084) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3178861) (lf 11074183301) (lf 11074183301)) (node (lf 99517413531813) (lf 7379472327789397770256) (lf 99517413531813) (lf 99517413531813)) (node (lf 140750441922744) (lf 1130512367248523272) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040927463) (lf 108860778528776) (lf 16040927463) (lf 16040927463))) (node (node (lf 765696608578928779) (lf 878287699444989976) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 11745468587) (lf 7379508360984463310872) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 1130537656418992142) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584211049) (lf 91269397528596) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731948680) (lf 900806791725080606) (lf 9731948680) (lf 9731948680)) (node (lf 1482931) (lf 8855193846986918133790) (lf 1482931) (lf 1482931)) (node (lf 103366625961301253300994070) (lf 747687708499165220) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17248944352) (lf 108864805060676) (lf 17248944352) (lf 17248944352))) (node (node (lf 48929945329673) (lf 1008905279020490804) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416524441) (lf 8264952087519248678956) (lf 12416524441) (lf 12416524441)) (node (lf 12986944728738600517712) (lf 1130522266879852612) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326247) (lf 1153055656166457382) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134560903) (lf 3506553) (lf 10134560903) (lf 10134560903)) (node (lf 10847144904496058220550) (lf 7896071233846752313360) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15369576645) (lf 698139315498287116) (lf 15369576645) (lf 15369576645)) (node (lf 108807456308923179341512744) (lf 891787498379329544) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731940485) (lf 900827138058944536) (lf 9731940485) (lf 9731940485)) (node (lf 1062952877763674276) (lf 6420178592157042720796) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15839297676) (lf 85222083919892) (lf 15839297676) (lf 15839297676)) (node (lf 16577896691) (lf 108861718052886) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268876947) (lf 864783498371137576) (lf 10268876947) (lf 10268876947)) (node (lf 93091568025198314593222676) (lf 7896017198347805163550) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061472918) (lf 1130537657895387172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3416479) (lf 16375513168) (lf 3416479) (lf 3416479))) (node (node (lf 972861642219094152) (lf 963880284506996808) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564851) (lf 8855247898978539700270) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 1130531063107223622) (lf 1892581) (lf 1892581)) (node (lf 3522881) (lf 8707836088069808390212) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (node (lf 846763051944411276) (lf 6198808649475800924176) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499757) (lf 8855446060660679245876) (lf 499757) (lf 499757)) (node (lf 7852630117) (lf 1130531064315183192) (lf 7852630117) (lf 7852630117))) (node (node (lf 79791760605869320014209028) (lf 878287698908119056) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 3825541157) (lf 6346391613663047041048) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 1130531059214909452) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 738667310071709708) (lf 7315693613) (lf 7315693613))) (node (node (lf 96217938927759) (lf 810737553593761820) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071961176664260750) (lf 6641611578635998052380) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1990867) (lf 11007123492) (lf 1990867) (lf 1990867)) (node (lf 7986913385) (lf 108862657576996) (lf 7986913385) (lf 7986913385))) (node (node (lf 47830836371475) (lf 963877534184423468) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416508055) (lf 7084333443002902364200) (lf 12416508055) (lf 12416508055)) (node (lf 14564270233) (lf 1098969578946330662) (lf 14564270233) (lf 14564270233)) (node (lf 3277077) (lf 7231871364596804927524) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 8264852992934283558928) (lf 417827) (lf 417827)) (node (lf 12953575599) (lf 1130485978969063432) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 1108016360619688046) (lf 1892455) (lf 1892455))) (node (node (lf 110512261243017) (lf 963849490866135056) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168319113) (lf 7084324427007554584600) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 1130511268139532302) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192090799) (lf 135249460641806) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 44531361898505) (lf 1080971123422527516) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362444817) (lf 8265042150715703230492) (lf 4362444817) (lf 4362444817)) (node (lf 118761350267028) (lf 15570526312) (lf 118761350267028) (lf 118761350267028)) (node (lf 2056427) (lf 135251071254566) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532423) (lf 1008901980485607470) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825639465) (lf 8265105207707556298792) (lf 3825639465) (lf 3825639465)) (node (lf 794719) (lf 1071957876786708536) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 9002902910864219226148) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 6641611572038928285712) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 1044920334828765192) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 134149546344456) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957888517) (lf 756694357796782104) (lf 24740957888517) (lf 24740957888517)) (node (lf 1417261) (lf 7379562404179991855128) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 698140415546802196) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584194641) (lf 118757188632596) (lf 7584194641) (lf 7584194641))) (node (node (lf 10134659219) (lf 1008895937332641822) (lf 10134659219) (lf 10134659219)) (node (lf 1990835) (lf 7379472335485979164702) (lf 1990835) (lf 1990835)) (node (lf 119311441748167) (lf 882795697320525860) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303352131776) (lf 135253084520516) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10330573028832560988180) (lf 900825489529700416) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288604825) (lf 8265006130714777223212) (lf 106115288604825) (lf 106115288604825)) (node (lf 1585320401457315920) (lf 1071964473856475204) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277107) (lf 1107986671322398776) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 11342766215) (lf 8265042144118633463824) (lf 11342766215) (lf 11342766215)) (node (lf 1613957) (lf 16845471756) (lf 1613957) (lf 1613957)) (node (lf 132506789159081) (lf 78074720927756) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 95118293049477) (lf 1008889885857439768) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763625100) (lf 7895918118056491204636) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040845455) (lf 1071941933398343700) (lf 16040845455) (lf 16040845455)) (node (lf 2007157) (lf 135249997512726) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657349) (lf 1008898681950502947) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447573) (lf 7896071241543333707806) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288983) (lf 140754334023716) (lf 6510288983) (lf 6510288983)) (node (lf 3383707) (lf 134154915053656) (lf 3383707) (lf 3383707))) (node (node (lf 972878684850651272) (lf 1008923970718318659) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466539) (lf 8855301942174068244526) (lf 1466539) (lf 1466539)) (node (lf 1876131) (lf 1098987171132375110) (lf 1876131) (lf 1876131)) (node (lf 3227973) (lf 140750776565830) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335435) (lf 3490135) (lf 1335435) (lf 1335435)) (node (lf 10551960982613777399830) (lf 7084252365015470014480) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559197) (lf 8265105220901695832128) (lf 12953559197) (lf 12953559197)) (node (lf 7852564517) (lf 1130537661385048152) (lf 7852564517) (lf 7852564517))) (node (node (lf 92919001325703) (lf 756694357259911184) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728185999397) (lf 7379409281792660979736) (lf 57728185999397) (lf 57728185999397)) (node (lf 40136939708425) (lf 1098963530625744908) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726061) (lf 82472901722126) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671480971) (lf 878307490923020316) (lf 10671480971) (lf 10671480971)) (node (lf 4362461229) (lf 8264925057125391384604) (lf 4362461229) (lf 4362461229)) (node (lf 16309182611) (lf 12349300792) (lf 16309182611) (lf 16309182611)) (node (lf 7986815033) (lf 129753378816036) (lf 7986815033) (lf 7986815033))) (node (node (lf 10268893331) (lf 1008913530458210348) (lf 10268893331) (lf 10268893331)) (node (lf 16577257623) (lf 8855220874082240544808) (lf 16577257623) (lf 16577257623)) (node (lf 12765570287955020955674) (lf 140748629696550) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3375385) (lf 9002758795676143108132) (lf 3375385) (lf 3375385)))) (node (node (node (lf 78582687194285503361908741) (lf 3228003) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1466531) (lf 7084306408210998558736) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 1130493675550572552) (lf 12819226783) (lf 12819226783)) (node (lf 7047274535) (lf 140754334679156) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454317793297612932) (lf 1008895936393117712) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 828755251310133384) (lf 8855211858086892765208) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745161) (lf 972862741193359374) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943791) (lf 7231862345302922264590) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957261) (lf 878296495940796446) (lf 5435957261) (lf 5435957261)) (node (lf 7583834153) (lf 8855446047466539712540) (lf 7583834153) (lf 7583834153)) (node (lf 1761367) (lf 15973179502) (lf 1761367) (lf 1761367)) (node (lf 208914457788476) (lf 12348686392) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 1253401) (lf 864790095440904244) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 7084333445201925619756) (lf 4362543129) (lf 4362543129)) (node (lf 778271) (lf 1130538758749208632) (lf 778271) (lf 778271)) (node (lf 3227941) (lf 9076770951952484466724) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3342703) (lf 4764803079) (lf 4764803079)) (node (lf 8412490009117514285188) (lf 8264925050528321617936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 1130534357481406472) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 9002749773083725561864) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720907) (lf 783715955561054232) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403915789) (lf 7896107267041817853976) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044945627757707400) (lf 1130493676355878932) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 141303419363565) (lf 134150351650836) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1220629) (lf 1080971123556745246) (lf 1220629) (lf 1220629)) (node (lf 64324987412517) (lf 6641611579735509680158) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415255) (lf 972867689868099620) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195139) (lf 127556637229126) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462601) (lf 963875879145463872) (lf 101715094462601) (lf 101715094462601)) (node (lf 516147) (lf 8855337969871575646252) (lf 516147) (lf 516147)) (node (lf 140752589668568) (lf 1107993270875504708) (lf 140752589668568) (lf 140752589668568)) (node (lf 3277113) (lf 891820483728162884) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 8855446040869469945872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736542807803314182) (lf 1130494775330652172) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1049465172316979368) (lf 90169349013516) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6346382602072256233604) (lf 1080953530968047640) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 6641584557038233780252) (lf 7449468967) (lf 7449468967)) (node (lf 15973728398) (lf 738675561106538518) (lf 15973728398) (lf 15973728398)) (node (lf 958517) (lf 7231862349700968775702) (lf 958517) (lf 958517))) (node (node (lf 10268876933) (lf 1080956280485314600) (lf 10268876933) (lf 10268876933)) (node (lf 134702591025301) (lf 8265042151815214858270) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401625) (lf 1130511269750145062) (lf 5973401625) (lf 5973401625)) (node (lf 3293449) (lf 134155988795496) (lf 3293449) (lf 3293449))) (node (node (lf 1302683) (lf 5756068777307456864272) (lf 1302683) (lf 1302683)) (node (lf 2056363) (lf 8265105211006091182126) (lf 2056363) (lf 2056363)) (node (lf 1892515) (lf 140750777180230) (lf 1892515) (lf 1892515)) (node (lf 3211591) (lf 1071975465952673872) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p39999 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x66a74bc02f00563a5a8b9c79d100545c6323854b090145be425916d81261dfe415877ea2d7078403780be875319740398494874f0e9c1f783a8a2d3189433f50bf846242fa8b1c23322c51e3e432878ea2cf157424a5165801606f28b1c63f00ce09ba8b0c19b0f961e7642d879c871f0af426c80c0831309540c4838b871e0f9c1c5515f83f616dc21987472036087a8aec5c7090a159a8adc5c10bb945660d385c90ad5455e0bd8538a2ab170c2f05153881a105c5e45151a2a23b440e78f40a2a307340e98ed69dc73e4479383691dc5453e7228e5706d2391a8a6c2390096096a8a5c157031545262c985dca28f18d413151458a5216aa8a1c6890d85450606580fea27f1bbc382513d8dde18c4382422b87d60f942e2822aa277047c013513988760e8289bc609004d44d60ab81bc8be317bc2f886c2a267168c27d484d8fce213216fc75d108d0926118803505be0922898c187071144be065812aa25b171c2d5504983fe41242d5512b82e6402a894c437213108a62e58228a12710fc84951278e2a0e7c2b4421583fa0852892c5c50bb9448e11e82d1004d43de02f90f6a24340541eb818aa23f10dc223511d822a053a3fec7790ebb1d743fe847ea237145c37a51198032183288bc64b08ff115423f511588aa01ac2405113869e100a7ecc71b0e323f62888c3eb07fa0bb2887c23b0cb61832886c26f221740a43bc50c3894a430a884c4d70cf1441e2e184faa20b0ac432d807104fd440e04887bd8f7a4406439877a8fab21943ea50ff8cde09b487ed029108d43ee43887d0a1e314842d550c3a18643c404850f9a1b2204a87bc45508fe43d604890f38ffa43c64388778a1df3844876c7171c2543ae25e84a3189d43a6167831099f336f41b18cf8a1cf145c2d550e580da13ea871c60d0e6a1bcc2d550c384661f1413743738dbe430c1b950e189a619e2861c52d2185437e327867a90ef00243dd88710eb50936118908104991dbe43b876f21bb20bc2e950db8816110a435c87b0e5e1dc63b8886a8e7316b439c446788a6119a73dc035007a39ea23dc45508f5436643887fca1af435c79782831e39435e14d828f1e2143561188248a1a701bc05d45238a4616aa868c06d219f01cc27d50cd88261cea865c64f0cf10dce86586df0c561aa43a8874f083a176c1b9820104060fcc1fe84eb01f6111c86683c50e0943362fd86070c121b0c0138127062201fc27d43738dbe1d3c2ed875109d6107431580f505ca1bc438285230b560fd41b984468de31cd4378437386e6405482f84030b2603043408d2f1a4e30ec69c86d9095e050453c50cb8dbe430a864cd471a661c7469b50c788a6184c2578466a18b1e1c3df50c38e9e43062e185dc8de31bc42d550bf86c6185401c824a819b0b3c066812aa17742ec85ec13f02623aaa85dce7702723a22816c43d205942e623684eaa16f1c343a150b5906a20dc3f650b383fe08a23b0c55108a342143da444f84720114319837d056e0982061c45107ca113a060c0c3001603023afc0090ec21d7a858c5d5215f1d24856c88110591e8e43687a2a157185412450a98a2a15aa802c55b0929400629385aa9faf0d5c2014fd3869e0e8a7e8d0011fa23f4c38e8fd6a00340047fd872120094006394871f20011f7e42d87dea14f116c11c8053004d421e28a85aa99970b3c176479590e61e5242ac87110a933266658cc90b551fe641587f88f8721cc3de476b8ed61f0a067c203019d1ec684387b08eeb1ee42ea87751071427e84f87b0a14b1aac18b50a382520c5a850c4250425427e441882ca13b06140b9802682ff05bc0bf8026a13704a484cc2cf062d425e84485d4a12b0f5c83150938b9607fc094822aa123107c226508f8fee1e1e4328786a10707f4841479790b61e5a428c86510a1423643987f49033220c40c508b8f5220ba844d021105d421e4418874903f20dc40f50858ee22072841c41f042942063fc882b0f8141fe20e9054a0fb1fd44398848a0f70d0c1968a5aa0f310b42188bf0a0ef1bfc209873ca0eb1a243545073859e0c4a838c6510cf11a0e34187230e4a3d02341cf430e4e3dd2340c6810bde1a0a7bfcf491eee1ca47bf506f84863c4a836c77310f941ae068868d20a9410620a9040a0d3220443a5067910a41968109052a0c7107422350538822414a830c3d7088d417e1e99012a0bb1464013505b87560fdc18d505981f2085282bc23d047e100a82ac2cf05e540e681c8a79066e2f7a829c5b10dfe1cf2828d0370885413e3f587a990f21ea2826c24f20971084176504982b608a23edc8790fb5411e22f85aaa08b11dc013504382be1bdc29c50418b621a5439f503f869e40f61678421080540ee0fc85b1041140e619c8343149d40de81087eaa06b0efc1d98acea067108c818c17920151dde3bb88190aa140be2d8873ca05b07fc0d28228a0571eec814c8710f891fbe3ba87ee90771d7441d85eca04f055c013502583fe08aa811c5150a71408643c8876a03f1fa480ec8830f61406e44487b7906e1eda440c8831101406606882f2a02f111c1f383a2a02b0f44809c41b088d404621082eea01f220444187e8a01b07f407e87ad884a08523b9c7730f59084e0fe817b0425402e0fe8212a01307e42d7840b0411401e0fd85b90856087a2ecc0b703ed175e2ec859b0bad) (q (ReplayFast.packedGroup 6 0x487678d87291e3942de037921d03c242dc0ab8fd8a16f01bc912921d03c242da914c5a109f5489e21d83a2a16f21cc27e864f21563f640ad90b6a44b3c6403783ad0582488e43c92219e3a128c78b521d875a01bc78c921d10e6487e78d84a11e2d48761608879110547de06f8026a3d3445c32582fd230d47863a680c2a3af1714812488391063ec42518fbca397116c0718026a363445c32582fd0516461e40387cf04d945c6152828b1f39458632d827ea24f449c7d884991f5d449e25684a11f59443623f8801102e43fe28885cd0b31438636c8fb2a1871b5c1b38ad4a16f19e43f886250a7542ae37091550b3100263cb80089fb306f421e8f7f8b964092441c4b909423eca43cc661092921ce329849490e307148d8486d8c92430a432c65f224d2166031885890c70a348e5485b85224432422c63f21fd210e30791e09083195c8fb483f80d645821b9c68906e51a0e3418f7e906f01648f448358d96475a415c05d230d20a622a9170904f1c5c7ec4823846242aa410c5bb216d1fc631390e0841307e4104421b83f6086a110c1fb0441091e1188246848b08c4122424b8462092a105c1f9041508360fc820c840f07e4103446388a6118a232c45308c911ae229846a844707ec111421f83f6087a10ec1fb043909c6119827084d308cc134448188aa1202136c23304d909ae119826a8907115424147b98fe21ee23d7c7f10f5d1f9641b87e4901720dc41a47e7906e202a3d2c8370f491da63f387688f131f9c3c447818fce1e023b6c82b0ed91d9e4158766900b20ac402479190561e42404c86310111e4e43187928c9b21b432647dd90da1f723f1c8790fc51d9643c8764901b220c406434d90b60d323ebc8650fad205e43288168f0b21cc3c2475b90e21d6a326c8450c9917b642185ec902321042f6480f907e17b22cfc8290b3d2036410859e8fcb209c2cf47e39046167a272c81109c91f5e40684e48edb203c27243e38fca0f8a3b2c7e307c50d363eb834c807f1db401f40098eca00223b1c76300111d6e3ad80088ecf1d9c00447698ed200228d4c0652351486e2c4915a871f07ac1c7518980d646221d4c45d0751469e25491a6a28f08e48a351058476441288dc7352235092630d8248a22f01ac88b4e7b807239ea85fc29f217d486621b90628f5b07f43d6415d8402057237ac7350de909fe11d827e842307f4108421783fa085a131c23904c5098611c826084bb08e412e425f8472097a24ac45d0929096e11c825a844f07fc113422d83fe08b2112c1ff044940be20c902e90af197442b521780ca01ac75d521587ee0fc41d15213804e17f413f5211833a009a2f2c10b004d0bde2f286b285e30bc41f482f6a41f1af4372520d8316482e00e80fea1ff0a3c87f520982360532903c4cf08ba156c1d4503f887640fa185c23b220a0c24185920486ef11141bb47cf8fce1f3a8f0c2a523c148161c88402a407195c38a50ff84660bfc36790fea1fb43f43375201808e13548b5456f8c7a15ba8b9c15322e542c62db90b0a3ff45ec33751fd8b9613e28fdd13d23f30d6c0b451eb88aa47aa8fbc6010e29462e2298613231509be119826e8ffb18f43fe51f5825e02428f9c63d08fd47c62f2866ea3df00b40e78092a3db048401351eb8a8a12028bcc23322f111a6229861308d120962a6881d8b3e20744368824a3d318fc8c351e78c2618e4367866ea3cb04ec048484d8f02213433751e3909a1e028f0c6d50cdd477e0a981c5033547460f291d0a3bb442c046516780fa459a292c5250b55476e27985aa90af117403e8565092920f635985ed10ae21cc41e485985fa192c11991db10b221943e48270a3b71a1436586b28f1721c43c551d990ca21628ebc2dd0c3246ba8eac7c5068945862a591612311217e325806b04660bfc42f434784660d1a8e9c1e723a3010c05f485f8d0a09b435987cf0fce217a8e7c0c50211473608d80c08fc3220c3f083e2a32f194c8cb51cb846604d417e8095221609a28c3c233051a461a8e4c6ef0e29471e2f1847ea38b1e043f3880708fb115423e51c383ce470602180baa30701ac8c19188a37f077405f51bd86ce282204bc06b012d460e8c187cea377107417651b982121e3c400519b8ca219ea87dc3f706211fd63fa887300d6466a1a3c26d068e1f1687d87c4a36f192c035856ea36b10d41d083e7088d46ce32a82b5233f135c8cf51b18076054c234819b0fe61e66438879886ef0ddc1ec4097a30245f404b5185a30a024a04bc233012d46be3428698845308a489751678ca611742669166a35b17f42ff8026a2fb45f440251978c4e465a802c45d0ca2133480251ab8d0a1b2c32186b2a353190c23f51a780be46028d2c5e321ed468e439883d0bd9468632984c9233f189c33f519d800604228cdc7ff222d4666119805d012f19241374095812a000404b5197899219e28cac64b21ed464e229918aa323046c0a7518f8f521eca8c6c4f5029d440688087f4a31700c423451898466192c137510d8466071c8868094a30f0bf413651858f02460e3f38807222d460622a86470a8612028bfd08d0ffd15be2b787cea2fb20ac3e6475d8eba1fca300c6010d8545ee86c8846a2f30bfc136517788a61874234456f8fce201c23f456d8ada16842b751758b1a42a28b9c45300d212742a5917122e6) (ReplayFast.packedGroup 6 0x125431b82810fe2216478880611e3a3c8478a86131089216678c867d03ce152c91a807324a2125431b82810fe221640a680a70bfe1174297924e90b301cc05d8041247a283453a8195236120fe17e826c8fe33c1477d8f0700c60c14366826d0f9240a48ec884723e21aca2a5c1e71e3221642a58ebb00e221e475f9249008e0ad405f454b8cfa21647508ec303ce3c640338ec524ba3b0475f864b0c4e1fc4060812d1dfa16643408ec90b9a1b142a5848321f2143a3f8c67d10b23a8478c81e71d863b1492e8ebf0a5e3a740a98ec105020af475e81c3107e3b2432884fd21561fc2762d2491d8a48ec1d4852d1d921c5c763485983ce21647cb807122e70ad4861c0bf008205340604f9790b201c49118f188ec71d8c084485983ce430c8e591731e3246f424c885924c23e5a42cc0c1029a3c64920919f09ce193c78f88591e4146f68b98f16a187472c15e8f131e3219f48b991cb057a079c7618139237a053477592410a5a14bc27384fd21563c8c1c58ecd1e3e070c86151bd9dd60af4920852d0a5e0e2c7898ecd1e46070c8de51cb9e3248848b9c07324a23b0c0f392449dfb194433f4ec39e32487c03988732455079e7518ec303d648940f39247008245cc8e580b101323bf47898f11051648c28e5c1eb1f4e3c5c7898f110516460a8d8d21d146545ce78b80651e323c7431e81390db245c623f88011f7f205c2864f9d883e402a7ccc43904493b0e7618ea29dcb00ec8bb4ec39dca48940f3867d24b202c404c8ec31dfb195413f8eff09f93b0e33e81e7244a49640588ee51d8607948b84ec39e2e3bf47d28f9b05163b0a77ecf171dfa15145d88f1105163c4a77ec0651dfa46c477d4ee59dca3a8a781cf031dfa1ca47824ee59f3219f40f3922500e2496405892471f3a0e640f2823b008206fc27e9229220a1af41c883cd1dd605748e58f1724de3b947de8fbf22e63eba7cecf131dd63c5c78d854517620a9478e4f999d4648940f392470cfa3c6492c80b11f3a3e628f4d1e91df53e7678891e91f3a3ef41478ec29f3b151486b8bb09f333e647ce51e980c63c04782828f23d1496678c84fd2182487493492590206499c5fc8c250d7a14246135259a4ce2df2912c073075221cc92c81eb244a3c4a931c35102b9493e78c84e70dca038c27f80270b4205741f783191e3a493c788525980e621cc91a4eff8d7a1a020f3cf1903ce3bfc9208f18a49b1b8433c41e783ce3a8a7d3c2b500e202f2441c6512391079e78c8fa71106079c90f4883a49a220c31391b303d614b41c58fa71e3213f4327919f0cf202c435e8ecd1e263c44791836702720bf452b524d9f4e492a441cfa70cfa3c640f88883057a45c627e92290c9e45a429c4fa79e3201cc439927324553e568b88fa7051e3e52923d24709d5253692690c6820f041c4a68762a4833c5c24c8f149dff01cc43992408ec71e3c3b14e7da2fe12023aece7d1e0a3c0477f863d00ca00dc3ae90c6a48f496493181e703d614b478c9247029a49c2931d26324b23c64923925d24d5498e931927383d614b478e8f130e4a3c8a938c38b14ca3c4c76683671e4549be2a28bb118320cfc613526d80c608cc7668e7f1dd6054c019875f818e1d7a931cf19248e498c92c926b829a19f4934ca7524cf3c5c78d85451dd5499678e87291e25498e33e8073075221e491a81eb074d48d61d49234a49f493c790525d80e621ca92cd25d00e6027c92c926189fa497e327919ea4bb4964439862709fa193c33c86dd09d9496678c925900e6488292ccf1924b2488292dcd5b1aba16aa92cc67d1e320ea443c83a703d648aa82dc43b20b549561fb83aaa43b172c11351c7a11a11927d5d1c708cd19f633e806f1f5621cc90e4ebf9d82126475f524d8eb61fca7d5cfab0cfb01bc33e800f1fb13e667d9828f1f313eae7d5921d8cfa011c02181e12439491e751923d826639fa90ed2290a6d3eae33e800f00de3f6442b81df03c248747d55239a0fa494a91bd2530c2600ec870c8491f6b42342334f9d9f663b047cc90e10c7e495c81488470cde494c3078fad09ce3ed233ec67d00de48e40378f9d10e619f478c8281056a0af47ca8ebd1f46018c8f484a11f4a078427d92178b861662886c5770b0a2b7a7cec67d00de3c6491b81e122d602ec096924d248e3e741588ebd1f4e44347d14f9d85023c642cc85cd1f3a3b147608ebb0db248f488b4f9da4aa1444409902921b2485c7d991171f39485e92b8f99242e47ca92bc06305fa18fc1365255a1c21b648c18f9ca4a7184c33752518cb21252927c6cd060a2ff2926c06f246e0784923924ba4423c62924cec509463b02923c4950cb249162cc92438b8613fa920cf1d095e3c5291dcec5095e3afa91bc67d00de48dc91d9238a47f18f436c847f247b43e4288523b9e32220c1408f13056248c291cc0bf03be3c4a91bc857246b3c7478d871d1e4948ae78e84b91e353eae7d28fab0e3a3e9a85bd17d231119f603790b7017e45ac0ee921d10e613f4914864f245619f43708f26a457189c29b50b780de0a0485b922b056a21cc9185233870214d2761d2171d8647a47cd52319d463c5c788922f80ca47a28c3d187222d48ae85b806f1e3248740f080bb025a48ac916cea31e3a3c5c886c0650c7a1b64886522b90ae489678e871f1e493f0636c86d71f81))) (q (ReplayFast.packedGroup 6 0x4c1e0c3900aa60b41a439e53038e5e4c063b88886a5ff10dc22652fd886e0c5a97ac5c125e94bee08b91d6a5f316542ef52f787ae030a97ac5890bbd207e40f8888a5e718cc12e52f190f61dc439952ef81e20852809c435078a404a976c04f04b54bae21982230e8e4ba60c692e78e0e0e92972c273062143ce02e84a90c96024c8798480a5c7188493652e183ba44d296fc62925bb011412f52dba4ba13440d680bea4bb134492e52d980b204d404652d7839a49ac3de8094a04f01d481352d582820252969c64b04d94b46936813b22054b3e2f1826ca59b00bc09d910325554b2e09d8094a59318fc30a92c78db219ba962c03124fd3e5e03b8f96a56b00b495a52c38096097a960c36304894afe24b8466a57b0a6430f8369011a4aee3de824aa52b013c94a52b98c423eda95bc5c920494ad625a8466a56718d402991e8a56340fc13f52af809e18cc1c18260a55b184c93d52ab8c2a49b2954c613254f49ec04852a5886a417a951c63d095600bc30a884ca54300c4049523d8c2a18e4367923d24d947d6015805923e94a7e2ae84c710f121364268090a53b15642ab85aaa537074c04a467d8c7219f294cc05323d54a5e30f926ca3d70abc8f551798c8a45e294ac2b90c524a4e1bd8260a523189433c528f86c62e8a946c62108cd4a2e321802b027a43da944c34f07491e5e3cb87caa50f189c942c4d30cfd4a0e0489281a21609b293fd27b012549f632984cd0cfd49ee7da877aa4f3195433f527780f647aa93ac66104fd0b9e1ba82e6a4e701c405f47838db2128c337475b8eb61e0c06c527183c2434a937c06d028a078405d526d806a0b6486a526b807649a61b1824aa4cf136402282bb22d549963198260a4c30d3c21d83a4a4b3108482a524f8c521344926c6530cfd492603781df017d491e15d804500e247aa922c62904bd490621b9014a47b1f0c424866ea25b1454896523b8b42177291cc03d0c42119c1b192358ff61dac1255231807a48b63108fb4a457079c3dd5225860a19ba90fc29b0966487a173c2e704b5488e28c815ca443193c926521f8c4247fe86a91f1a102119a8f5c6550c5247a613f8261207e097a8e5c63504c146f60c7875aa36329d45068195146546ae20e844707e20bca8bfc63504bd45ce03781df017145c67da87fea2c3011412d50ff8b8e13fa87cc5c70acd430e03984d1017942ae2e590b2a11f011c26b80bc9f7b0eb41d34fbb807a18547dcd0e10cdd3ede01e84668f9f18fc3e74fb38c7e0a541364fb18b9a1d5a7d7c64b00d60bfc8c34fad807611927d5c661023609fa7d1c63d094645c22f2c1570bca44d27cbc30d22c13c8691c878c9e2f01a48f54f15879a111a083c1071d4514462c285109e0f10d42244f01806e3c02782c5d30fc620ba780c50d102a204c84690d91f553bae03291a9060246e23aec34f0709191e32f827e86f30c5c1fb82d5004e05741bbc5a109fd08ce0ae8026820f08cc0388107092e0de423c80650eba0ac41cc8d171a323c94323847f1002200c8ec879d1e02136432a83971e3609fc9338eeb0e320be48ef8f231e4e3b3431281e506ee19ec18586e31e4246ac78f4f0180ca125c1cc8f250c8e11fc3ff908d1e3a3c0438b8f1b1e46135478a86130a62119c01d8ecc8ebb0de423c8233020e3c4c78284d91e361c9c390875c9e0b3c4c78e871f0e4a3c947828f229e07169427d4efba2fe46a2750c47909f90de611981071e063a8478384610cc63bec6ad8d5d09b63c5c0f582b107323ee438b8fb71f7613f41858379088a0f6278bcfa30e3e1c947dc8fb71e0b197c8e44f039e063c1478b4f079e0e3ecc26c8fb09e0f133c2688fbc9df73bec0834f019e023c72782c10709a23c72781c2330cc63c06932871d07323c92763c43908993a762c2857715cd08ce7518f111d3a041c24b82329d8b1864063803705ba036484784669d3b3c440838ec7020e3a747624efb899e3c6a74ecf19020e125c74e90d71e3a18fc36c92572052211c9298f149d93193c31186dd0cf53b1e2688f169d8b3c6c2678f169d433b142678ea09d8b3ec42658fae8ebb1d7427e4e9d820e132c7d9871d0e463a747dc4ec38c4619ea760c7a920113afe1f482148ebb3c943ae8f229d7b0dfc29a444b886e112a75dd02922c53a8626a8fac9d3b3edc3ae84fc929b16142bb8a0e8f9f184c36c866f108e40a492b467d88fe1b348ff4305908e079e86c9116820f3a8c083807103ce45cc083807103ce0c14861454b817e01040a643059e3219f40f3854b020e0c14038887905621f3c78b47f182ea05723e7cf1902721f3c9168f1303963c6a3e7c13915be15149168f1a8f1b00dc863475d8dde480a182c07110f20c1405f804700821d72182cf0500e221e4780863d00ca11fc400881705623c0c09c86d921fd041e7518f11020e152c119d117100e1f3c325806505fa09c2083c10724ba3c5a0c8d02904dd041e751867d0a96041c8f481e70466435c0c84233820e152c1409230820f152c0f3867d1e3201cc92887f1018202fc0968029008e010402181068323487442c4107a43a3bac030830504662df44a78191020e031c73f423380c23c74788818f032a39fc78a823313da031c4a6430580c223b47888e7f1e4249b406383050f1a042242ccaab176206545a447f19e3219f42a5807324a2) (q (ReplayFast.packedGroup 6 0x319661c93ef06fe3bac9568d1718ca47ea9f6c30d1a9d4ab615386630b4a16a492d92cd247a017402c805b1be6360465c8d0525473e5c1cb82c8a3f70a9c966923d00b2386c27a8cbe9b8308041018ca3a14e13aa632c2a725564b3491e87c100b2016c3bf92cb037e504c68784f5195121966e08ca318f218540178c650ef61dfc846884b23f619bc64286390c76131c64d88650ab649428fdcc79005e18542334c6598ca02440df805b23f5328e1538dc108ba080410182390c5e429c0138c850052013c6378ca318ca4ff40df91fba82631ca651c77b0efe4234425917723ce494c64f8c9b0c7618fc3448ca318fa1bbc8874dc18402080c6448dc10c7a017c8538c85006241169f692529dd700ac9ff4dc198f232246ddc05f254535b63098fb899ff169427c4cd780d62112653c0c702623baa630c4f50295144614d92aa86ff13b41fe820107d6080c288837f185a312431690a705da30f414d923d18ba1a2463486df0d51199601592cb0122074c0e4805d1aa633fc1cb8d4e86ff0a9c2b984ed07fa08041f582030e521c8c38e837f214e0bb44328665193e36ec6b692cd00ba0e646cb4865854e328c6b892cd247a017c02c8e371bf613d466846658406080485382a70a6619946e08ca71aea335c9fa92aa8ccb14cc37782030402429c31682a707d60fe438283850cca1b1436f886518c2319466bc1c9039e0e6c66b4c65812a4b2c0a08c8c98c318e43bd877f0f2a212c337861518f2337401581cf23f6054c1cd8cfe90cb0a9c64d8d6919ee4aac0e793f48ccb18b422d820104061aa4302904486ff16a46d18ddb06fe377a288c57309da118439487230e3a199415385108ccb16a46228c6118ca0dfe31586ef06fe14da288c71d0e4615cc01892ad23161fcc846902921b221248f3851124a61b64332941710ca017ca0c857f012521964328df68ccb0174136832f01211446956918b211a21248f387f7102e1c7423085730b5218f431f86650a6a1444432c5a50b5237ec6c086ef10c91446a0b81410a220252956c0312559506602f8480a82f323470591f509ea32eaa0ac689221d3af62d48537040207f42d48ebd0315504e10081ff0aba06f2a08c25705d944de10082030c0e44daa06c05f053a5032a07c291281b074c04951ad8402080c8d6540b8b4a5026327865309f1471e04891c70ef5501e31194058dba19e2241c7cd100a120aa01c62709a649e2a00c6330a754ffe15393d0a7fb016c0e0808ca7f7011c0218536a7f3031c09880d8a7ef12f427a8deca7eb1f043bf92ca8f0b1e1406c485390a61fe423353e7a7ce1f029f9c7c30fa54fc69f88053008e30f29f8cc49008a355a9f7c141027632329f6d1e301214eae2dc93aaa7d70c040988344a7d3195413f47c585fe191402e83450f8a09b29f3c7f908d53326664830105fa364a664c5a50b5232cc17f8cc8a7cb35f417e8cb4a7c70cbc4d053dd8402080c9ee53e1816a19dc26f53dfa21602429eec25f047217d401353db8856110a9ecd3d509ae4f5e9eb8283053231029ebcd4f051a30f29ead3d505360a3c6a753d59ac60a0c6c653d3a11a45da9e8c63d21ed4f3e10082031306260401353cd832a08729e5c66100fe4aca350c273079e0b1a34dc69b0d4218329e4c23d04760c429e3c5af261d4f160d881b7004d4f0e23684e8a78314542c58536a77f0b5418b53bd88b613a29ddc43d0b9206e485953b9887a069411242278b92069c11353b78b92069c85953b5887a06d411253b38b5e4e929d8c5af274a422c2e953af8b5e4e9484585d4891719c424584daa75b03e410b53ab8442427e84f85d2a75316349c653a791024074219937504421aac0808500a2bf14542e384850b1645742b48707031a457a9d2c41501aa082a9d1c27306294e8608a848f09f94e7e13b83a6a73b026c0a742238866088a9cdc3e927254e660799394863302c40a8431586320fc418a539781a24e560bd8210a6e3108c9b8539382361af418b539184e60e9a9c7c70707454e360bd8536a717485418953898cc61caa9c3c0f304214e1621b8312a70716b483b53818a3a0572830c43720c14dfe24784faa6fb107c109537b8dfe1cba9bcc85710f20e8a9bbc6ad26eb10cc2df8748a6e7103c12183b706dd4dc60bc8216a657057c995536f886e417a300c5fb0c010dfe1bf8704a6db1c34435902ea6d71cbc98087468447406c11153698202429212ec62f04b94d9e1398312a6cb03cc841436d87be0db29b1c27b22714d86351869d0c194d7e0528150a6bb10b499cc5bb26714d6e3869359885a1d1a78ac4351e294d5e167935582360c429a9c3cb088d4d36076934ca6a3093c1c2534f8d5a1d229a6c0e1004d4d2e08780cea693093c15f5347869e0e229a2c707031a0e9a9a1c0f502a14d063d6900b009203940b58026a5df1094977533f91021d2299ec6bd06254cee13d811306214ce63868746a66f21d483b5335883216c4999c68d0e7d4cc61278386a65f107497f532d8a2a15a2995c6f707114ca62c790c0a64f06041c453258b2a4302991c077004d177e2e185dea64303d4276531f90fa202c2e7531d8d4a03d4179531b8e9a455298cc5c520594c5e218843316c54bee21f92faa62b15dc2eb531388661d1c988d01b04414c3e0b28208a61b408483b530b87ee0bba984c3f105dd) (ReplayFast.packedGroup 6 0x260448782d901a6356c6a78caf00c613ac27f81090f221f346308d4f27aa495c6b150cb811a431671484eaa10329240538b889c530804101845b008e009a63cc963011a08041018c8908ba31e40138dad808e13aa63ccd2d07e60ff41888c7d18da04e417e814d1151258e6d6847907d60ff46e082ed1a5a02342768c7919fe386c27593d5027e08041018047004e38a48408d1705b2258c05a88a2a103263474bc2d91a2d38a61f583f9094612846b18e150a5a14bc16c8e2919e60e341b489849c3713b4046862328161b7488484ea98f311e42d28c7d18f213ac70d8c9509ae33c427c4e1b8506128c707c305259136b622d84ea9b3f0ff41f9820303fe04ac27a831292c70804101896112c6009a6bcc47919fd35c61b28b8a9abf35f4622c28d23290dfe24c80370a1a3c0440a80050f09023604685a509f213b41bf808d188a188c36e864f217219e2678c6230dba432a672c0910ef642348d2846699471694632cec909f1317632a867a98af1b442864c45992a315c7028ded27de08041018c451946358a622c05f094a00ac14c91a525a102361bf808d1a6d30b625890811d2d02362768c65011a13aa332c6651b9a12c47004665896a12ec6e442f78e0e07ce2df9312811b13b4311820304021174046823b004e0ff41f583f9214e132402882ed10f20bdc9f78c2d188a3174862838519e2215c0f98d7919ca0b6478c8d5f0cca35a43be8d538da23efa678c3eb07f20e1443c85a50b5215ac0d68d7919ca0b646af8d530e4235c2672c1fd161e2f2c55c816519e2074c6724d7987d60fe41c28c7918de32040e68363159d343e08d8a4098bb16942d482b3072e313677e856a988b198461982b3250930b6276808d07d60ff41018201214e0bb417b93ef099221e429f845d0476009c0288029185a323463c8c6f09760a64648916718e6016c0a981c127fa31063bc8c3d8f32066a616c5a5099213fc43c82030402117411d802700a2429c01483eb07f230b478c8cef05b2310470081cf187a0e5c1c28da906c606b455a4c3d853234249fe877b0f864b0461e91a098830a6433091671a12016c0e093fd257a1dec70787c322d24b0461ec2b31b5130b626488790406080422e823b004e014485383eb07f212ec616927505660e146198d5f19e236b416c81cd06c62ad40d681f298670fcc1fc900522ce0e92616c11b0992080c10090a70c46198461682d91aea1b8c33c4c2d8c4609cc51d8299250a357a17bc2030402117411d802700a2429c2308c2d18a231749f886d105b2468461983eb07f20acc622838506c62f443718c68811b0804101808d185a3144620813f189a343c62e82ff0c8a1b4427590a7187a00d416c83450fa61f443e1885505ee4352687d41d09d5319663084ea989b02346208c4d09da188c10085a904060a0414593d718ca3112046c4ed189a188c10085a904060234140828d05464f5c6bc8c65a14e4a5493e8536811b13ac632808d18fa01749f782010406429ca0e90f519363216048910b22f131960468c7d191a4fbc6268201040612c425d8c851922429ca0e852f22ce43d464d8c6f18e607048ee408da7de313410082030056367c27590a7011a36146a784bb1b1214bc8b38ce11a02016c0e092bd0a5a365a046d3ef1b3e3134275941d005601746328e0b0976386c6879005011a38dc3bc8649032150766268c6109d9343e70d852f22ce33dc0e08d0e98cb0ff410185a507e607fc355831318ca13faa0dcd85096235f28eec05d23ba45e26cfcd9f09d5505e04a93fd039e34048b38d88a10342049464d9fa7de313432984ed07fa08041f58203214e13241768c61282e01746cf5417840608048538623282e367e6c28d931a9e1b4416c8bdf0dc6367aa0bc02b01221df440b8779205245e433c86c50a1a382a630c6dd232d31361bf83fd04020fac1018c9518ae38146c6813b051a505c7128c4d1ba2429c1768d6305860b646308a3a989b505c712805d051a04ec01584b101221dec3bc908d2052119c2f1882b1899505e02e828d027600ac10082030da20bfc8bc87c90f9a1f543bf834501220b642588d63214e37429ffc14714794fd610081fd009e0dec0f4818a9b630a8c6d853eb98fa364c6c08ca719654ab6015803119094aae2d28500a37b46f48fd8a4d064629ca8fdc31f065a29528deca4914c20ce452c51a78c8643da862c2990546354a06cd0c501b140ae8159178a1eb00bc0158c789d2f0a649714c4d89ea330a618c05f21ea469a452c3110d852196157867a86ff21941bf82010406312485388a5185a30f462882d9006a0a6c95584a30f7e31343c384f527f230c2452c3eb07fa080c100837f1892429c1768865092e07fc25f82a7097a12ac9f78e01191a3a5c78c8de504620b6495584f524a21eec3e0814b197615743bf88a51456031c02c8d09237a4b62432c37f0402080c43290a71893312425b84bd1b91312662884af189121961bf820303fe21946168c5d187a314436782d905364aac09f87bf0faa4fac1a28c3105f231960a8812a90cb080410184bf054e12dc25e84ab27de37247008c8d1d2e382c78c8de508b61b3c16c92ab0f7e1f043ea877f068a0bfc6c2823b253e009c684805127fa33ba1bfcc39054e0dfc27693ef18ca324464686d910c93196101820119463192775d4131a05)))) (q (q (ReplayFast.packedGroup 6 0x494c6cb863b0c56366c377860c99731a743bf884b259132566ab8d4f0c261b6431f866e98db0dec234845d0f221a7469d8201040650842738141192a32e4048877b0ef2423481490c71aae35f411c8837004e01e46364cb98402080c02b805d004e08e46a74c958f220dec0a0846908ba508434e8c951a76139c34e877b0efe423442590c7259235f264ac091191b017468d437b88d211743c880811a7600a4018802f005a50842738d5719d218bc62682eb04c60dec16344698f2234ec67f846918fb00c42738d248ed731cc69d44698d3a34ec0fe8203191a325463e812d01fe11a416b82eb0ff61dac78c4c7d992a31f46f2446988d231ca64ac69d028232543bd809100be34a264ad08d192a431c6924c9589ce34ea646cd3b0d3a002c026804b01de323484684691b8a31cc6ab81410db236ea646cc8d0ffe47cc6944c8d840607fc02f805d00b2360465c830d0255321684684688ed71dac4114c7d8d3a4f42639c4e71b9131b62738cb48f231a74046879118da01dc6398cf3190a31f46c08d9325163612642c69d011a31b403b8c730f2233cc6428c8d255a00ac0168c89193631bc66b86110a66327a646c08d00ae420434e80910ef240a47d982ff0d3a18fc84090f71be532160468057210232546c68e2500563212639c08d18da01dc3c890811a3e31cc6f68c951b1a00ac6224c738f2231b468f808d00ea015c840869d191a1f343bf880501224ab4015802d191231cc637852f0c7a3c5c6484c8d8d3a1e446368d1f011a015c8408d050c7a43dc23f802b1002323440b86d90a19341634e879118da023403a80771b02458c6824d1fa7ba38142558de49a1b1a2436f86c299e733cc25584a51c0933ce6f684bd1bc9330e65791a91ad131b67818791a1020234040869d1a760ff41f9807f00f20c443c891110586052c8ea8a3d23e228ec1918a46989336346c991e71af91e46040808d00fe1e44163807900fa015c8408c6d1892330c25e8cba9893020434e8cf3097a312425f8d09191a3614700802b05fa14bc9fb8cef0ef24ff2679cc951a1a36348658e05005612ec9fb8e150ef24fd49fe8cf298db01e403f80570d3a31b464a8cc31b1a432ca144d0b9976361468582fd284531b603c807d00fe015c34e8d1f196632a4636802b01223aec3bc4d1f80fe1a7468587792052495c68d4d0ba3ea31d2651d0970e7d1e46046807900fe4204040869d0f22432c65180790912052c5204ca3897a31a66c282fd19751e461f9808d00f20ff403f8311210202049ff469d9a760a0434e8d1f250a328c626808d00fe0a0434e8d1f19463134046928500ee347c2d285010d121a7414083f90b524a143c882a70532358c3178c4d011a006c005910f04c20df41cc86f48f230a9c6d8469d8d3a0a043118791189a342c8cd469d8b4a50241fc85a90f220a04626808d001649143118261003608e433d869d0c1a1c0c37a4c4d809631323c8c79105024f5c32a8d7512c631a26bac79127ae0a0414c86551aea258e3118962a193013c29e4ebd8092052268fc7911871328e68b82a11a6d31e60d681f098cb077405c4c4d8c5e0bac12f479198ca346c0388c4d0502023463c879098cb31341458d1e989b0a0475e81eb189a0e6486481eb0b4a077c2d483990ad649746324c4d9d7a077c0f582810b4a16a465193130c461344626925c9947328c989542d828a0232651c281194531e61758c789d7b3af49ecc00b0082023275ed42f1d794f560368f029d7b4f64a168281017e02e4046814528624f5426c8ebca86308042d282030476034a9ecd42d050250bc05f8e2904764f62a17c5a521a150b614085a50c5e097c17590d1011950ae88091eea853508c8fa5427857249f2a12c28d05fa071c96c9423a21609a23fac7f5251950861008203047601fc013541f8c4200f4881d10321a950760fe820301fe0134274540b850e02429fbd02904d14fce2df8220a7bb12949fb5045989241146e44d0b9a1647c49ee53f19c1645e46c253ef8b62106439f53e5a03e110a9eec08d00f233fa93ac07f24e9342e8f891d48afb15f40ca8d0aa47f128c91f53139a6e0a3c68d5285851a0a9c6c651f18dbe352a8eac5a509fd46962889195a7e60d128a1d1e310854426252928aa1e70bfc8ea9178801300240b450c5839215148795081811a31d4098813b195601b461c4e97807a18848f892e29c373a5c70d849d096637a274bcdc51ba2129c6e64e1b9bda126c70a4dc1894612bc6e240d3804e117427d408d811a034c11d90c499ab117427c4c79808a4f724b1c6e30cf51e4668b82971a3d034e04684ed07fa0fac1f9820303fe370417680d318f21e441898cff0256258c14093d50c46502c268867e92c704b44b18e9718e9258e84093ce8f23034c276808d1a5a37041f583fd05da258c70d879098f3034c4b183eb07fa37041768d2d011a13b466a8e1b18f133563c88c799a360bfc69f47918b4a16a427a8c8924b637b416c85110db21f043fc878d1b8a37fc71486df1341034e1fe8dc11a5a023427683f3062231e40698cc90f22356c01a82d9219614443df87c10f0e1fe466a878d27c933569fc8047235a450c36f8cd4a197330c17e8d8c9ab7353c17e8cae8f23169436e84eb232e13ea069cd2d18f204fc1f983fd0622258c1f58dc105da13b40fe85a52196) (q (ReplayFast.packedGroup 6 0x315c637cdc518c235f2636c5a50b52496c6a78c6180d6325262bc03d23fd30f68bb8369246920fe041883f09b230e241fcd3b19e233fa3fdcdc9027232d23facf19027232ba3bec0831871199601e862121a919262d2806d0a010dee0fe82030d4a03fa041cd3b06f6192424b8cf119fe0dec69d85a50106023403c8c6109fd020e3248d3b09ce1174041942106f60fcc1fc877d00f219948b3900507551df632484971a760dec3298623280a4752324c6490fea34a2324c77d01061a7469d845d2842139c63786491b3e04b46468d2508ba50841018201004e08e461e803101221de4814917909ea1fea324c45d01065084324805d00b232ca324c3f308ba020ca1083fd062231b4101820118de009c11c91370efa34ec273869d18ae31cc65a8d7d1aae0bf401789ad012212143bc9029240620fc3248dde98e708e469d84e708ba020ca10869d006202443bd8779211a40a461e928d08ce356c9674c6f8efa0dec69d84e708ba020ca10869d00ae01f403c8c6d18c2315c62682b918de00c48e34c6f9a0635f46eb8da30c8a216a630c6530c461b74244867898af31b43fd8c571b924fc401893de8ff735a43fd8dd698af1b4461e91791f7e1f2261ecd4f1afa1fee0178c408efb1fd4041869d011a1df402b801b1bca508403c8d0a8efb13ac046801b2102020c69d837b01020ff41f98c3d0efa508403c83110296296c6308cc88efb023402b90810fea0dec34e8d3b191233c401580910efa205c3fd4c3d89d6023402b90810fea0dec34e8d3b0992322401580910efa205c3fd864f187a37fa3fdcc571be51fd61bd87fb0fea00ac0168c6f255a14bc64890f5252a32042998727193d1fee69d8c7d0feb35e43fd84791a760dec311869d0b4a1a2436e86a909ce0b5c17580f5193613ec65c8cbb028236143fa8c729977017ca0f8d5e9973080c0ff830d00ee04aa636c14118d9326e02f8f191aae05046724c49803644623fdc4791a760dec0468c490d121b7432787fa9893017c34e908101221de486c90291a760dec3118c491972195487b85e30c86326c9688cc3055e19ec3718e3a997311e49f58cc925a5312602f908101221de4814808d00ee34fc8bc8d1a8ff716943fd86c2987b169468687fb824e13ea3b5c837039a45b43e04083810633fc69d837b0ed619542d287fb061a020c27d476b8ed6020c005808d00960134014869d1afa353c6c0805f093e31246c2476b80ba020c0148d3b06f61a743b58cff0c9e1fec17c8c3d192a37ec6f2864902824a0a64ac64b230d30f669d869d01060dec3b58cff0c9e004431180130d121834005808d009a00a43778c3d028234b261ec05d012231143bd8dc527a637da3b5c00b011a01343b5849f096237923b5cdc5094a3722041c00b011a0dec041876b200a459c1fc83f304ca0eaa3b5c05d0ca6012c024804d0052004400580131a76188c34e86650ed630f466e8cef18930504620c091245a1dea61ec04d0cca0174014869d187a1dec3bc908d205245e4233804b0d3a34ec2f1862104da35a417c87fa987b02448f781411c011fee34487918dba1b0a3b5c66500ba1a7469d8ce91aae37246e6876b028247bc8ee92bd0ef2375c6ed90290d1218343778ddf0c9220ac27a8cb4810734ec1bd80830f221fea619c62125ad20de310926a8ff716a4005808d009a012429b47918016188c3fd8c328107020c1bd800b011a012c024804d00521a746be8ce11a9e18846c2814124f6505a041c37b001602340258049009a1e44041941b06f6002c046804b009201340148d3b0c461a74258866519de3c648b387fb0c4234246d493fd0f7a49aa041c4b11a76188c34e8d8519de020c04384b1092e21cc29f86651e32459c3108d0902a61fec6d4926b187a1eea3fdc2b324f91e46005808d00920134674876b0f2205046e4476b839e1dac6e6479180160234026804919d20dec24b80290d3a1994439853f22ce340c02d93fd02a631021bdcd3b0f220dec69b84bd096e31ca3b5c1bf03823baa234c2390096009a1bdcd370f2234ec1bd8469006231ca234c79106f61dac1bd84690d3a1fec624805700f220dc6c24c498ff60dec2348c491b0a017434e84f5106f32ec09a93df106d31263fd861308c20dec234869d192a332465c80591892334609a809098931de43bf902910963ecc6244cb99966382c02e8844992b02046cf8e0b025a18e43678d8500ba41123fdc37b08d211743c8942100921fec6778c950d3a382c31c86cf246d325627a8c6d826a32ea3fdc69d08d2184c1bd927b0c26438404887fb09ea479c70547fb80b232ea1bdc4690f221a741bd8c6d009a01240258c9502821b643fd84f51972184c87091e724a635a467b863b25ae38dc1cc8db69973355c67486151bae18e4337884910961f0c3bf90bf27fa368c1cb8d028ff71b6402681410096012422e869d1a761fec6ab8ce9196a185402c80910ef61dfc3e1884b049619bc1b4863b0c72376c6ef8cb91bad1fee36c81410d3a431c3fd908d0f022124048925300b2016c31d8ca9073e334265cc6890dde18ac8874c9582821e44636804900160dec234869d192a024404a805d00b606fc6708d012826073c6c44c958f2231b4025804d00220dec234869d0efe212c64a8cb90efe212c3bd908d08ba1a7469d8d7d18921b64344865922ee) (ReplayFast.packedGroup 6 0x12c8a05111866e2e4a886c0cd225e413287ec353080543d622d845d09b54386081822085eb0bd41c650cb8172137a82cc33d06562e72379c6f30c1941162368f58a00b03f459f4fbf86860cdc5f24fb588da165c29e4fb386e2100a6f9c42106560d0c78b8c03049e37ca7d5c0d109d93c860c382169e2f0cf41a18bba9e0309cc05b82c69dd71fbc2214ec58b2e4e3275dc42b044139f621280fd05e538ee1278c7d070938de1df84429c4b108c9834e1b8842093c63e838c9c2b03f410b4e0b8cd23e0a702c2d5191138062d893a49bff0b3c8084dfba08216c483693a485eb0fdc17a46b58d6a1ae43064df7884209646f9c2cf05dd1ade35b86bb0c1937b601c92bc9bd31264780483f893a20fa6f2c28d23b9377e02e94249bb704e491f4dd780ba503a6e8c4a9281930c62548c309b9b0a6c9664dc9807a487a33ec4a30cf91e0e31e87829b8b0abc93b4dc1895e3c823e7c4af0f9d218e02e886290b7017442d4dbb88624d3a6dbcd330c91092e30f824a9b630cac8fd4c2d805e30b26d4c5152751368e089939c9b3f16f49e64d9b805a4ff26c9c1311d893636208930e9b1310849984d8580724b026c0c29b247935f61508dba9af301fc7d54d75806a4a326b4c58122190d3611b834c8faf115c3eb44e588ae13923b6c4570ed933be2df8cee98db10646364d0d8cae34326b1c07d2825357e03792e085cf012c1734d5b80fa4a7a6abc28f24ad20a603488289a9f10e48eb4d3f8d96190c18086850d6534ee0fe905899c3172c67048a18c5e2282699c45d28413496029917e9a3f0aec96f487980fe21e268dc053228d3426219901d11023422685c439276d34262df8cef043e1c1c0c6856a9a0b171497c4d038b5e10442c285d321164f1a680d00b042a032c84e4cff830a085a67bc5bf10ea40744408cf3844233c6180937499df10cc3a34ce9883216c43d4902104124cac8174ce584e644e2670c43f025208b266ec5b70ba533262129340998703c49b84c938b6a16bc2e94c91992632442d54cbf837248723b0c761043d32ee1f88cb987ca0bba65ac0c700660022659c5bd032a087a657c5b90baa42c441686ab203a44a40808220995317143a685e0993f172c64dc119204932562e990ad0e8d322621d92e49903069421e83a098fb0fdc1f3824f05dd31ce189831701964c8a637c42126160e1a636c5b1041531a627688ab915613fa62bc6a509d923263ba8220915744bc03c84f89143012c175826290b318aca0a483f8062184c93f863d0062184c2bf8e7d08cd1fee02e8fb28feb18bc174825e8d3b44b492e4649899201fc2d4d12d10e516962c385850afe3092234c201040611a2125c369049515f601e8fb481a743f413640838106034c61c437b87ae0afa069c37b01a60fe6036942c81a734ec1fc80d30afa01cc781457da7b208042d28203011a139c2ee857d08ba508401384ff1a5a34941f983fd062212bc2568e15197e362436e82fd136a140c4de457d9a4a34cc24d8d2881a70dec9ec83f90d3a08042d282030afa16a40698cab07e608ec9e489ad05fa346a2d4d3d90402169410180b501a60fcc11d93c912ca346c17e8caa8afb0ff42d283f30b5207fc039809d00e201bc04d8099062215a45cc885918e50dee9ec869d1a7608040fe82030afa125c324808d01fe31f427382d706f608ec013845d1192320415a87f511410dee9ec820303fa192404680ff05ae34ec2738c7d0afa125c34e81ff06f644bc6cf82f918da30f4637437b8c9202349ec8d3b18fa15f424b84e7040607f407f82d70d3a0ff410083f306221fd41bd8d5b115222ac013437b8d3a15f424b8d3b27b219240468c7d09ce080c0fe80ff05ae1fd41bd820118ae30f422e84d11ba2372401386d9118d1fd63fd8c3d0fe919262be849727b20fe434e8d3b0b4a16a4039807101460284036806f0ad219248408c7d09ce315c083464987e60ff418881ff147a280c5148a43032a31ca2bec69d07f220fc046908107e601c41fe806d062215f432480730b4a16a4037856903fe432c6348c731482027c8d84c739a020bf46544c6998d2128c25c8de88afb01cc2d285a900de15a40ff8a5b147a2974516809f0afa281a324c83f011a34ec67880730c9120fe9ec83f91a7616942d48c7d09ce20fc8d6807300e201b40378569020e315c70d864f2555315e10181fd01fe0b5c34e8c3d18e520fe69d93d9040607f407f86a709ce31f41fc883f285e44dc05e80bb11921174a1082c107aa1c146a18d370e4634ca464cd3b040607f407f82d718fa0dec1fc869d1c3623246b18dd1187b188462b483fa7b234ec10181fd01fe1a9c644477d8c4200f461e43f98efa20fc03984cf08ba4f64a1091ad092a157490383f907e60eaa646c0bb017a07ac1604c8986f619e241fc083187220fc69d93d927aa02342738c8d1912023434e8d3b0b4a13e427d811b0d7a31f44644c8d83fe169410184fb285a04aa644cdc11bca12746e4483f907e34da640c5a5285a32e427c4c7d83fa080c17580fe98e737146be922f196923260fe820301fe0b5c10085a50b5207fc639802718fa184c62b925b1e3218f43c186d9108e23243fa912f03ce4fb427c4c7d8b4a07fc6e28dc91aae18f436c86150cde232442387fb03ce44bc6be830d09f131ce0ff823b1e0644bc17c8c6d0c2a))) (q (ReplayFast.packedGroup 6 0x1a34276545184ae5144a255457878202140ed545580da02e2a29c4e9009a4502a28c41b289f10d4223544d8b9208b2a25cbf528930c845eb52ada55a300aa23c5bb0aa14ffe9ff8adaa88b40dc81754438b9613faa20c5cb205950fe3b98888a87b50f4218930f27524fd459f543d96b64fd45f2526ba4d63802a1dc43920bd50ce3d79432a7534ea47005437a86e0c841938b92a86f2e741998bc4a09f413c22147618b7a1d8278bcf17175a0d046115431834648728b9d17327aa01c41d5541b80da01c4188536383524d8a8eed1dd175a0f0456d5059a0b2506a7bec6ad1ef90dc62108371286150d632d86c2a81316fc219834f074650bc97cc707031a4be263ec0d10d4a415212bc257087631f2969c0e5019d37de35e831498fb31f46fb8bf525a60cbc61152d38842095ca04824f07e24b4aa04cc7d1bee506a9fed13b2439420638681f29c5f106481d4df7886a095a6bbc6a50dcd09663a780c284af09649fe8c7d286a278c4f38257059e04b41e483c704f62b6ca1b8bad0ea650248404259a7fa31f4a1a89e313ce095c1a7827b04fa09cc840943b175a09646fb8e2f0eaa35da9fecc7d286a095ca1e93fd04ad50f69f88b78a5d310cc2df92e926e950d61e29434a86f10849ea9436a877420439a87370c1950e635e874ea7e310cc9f852c988324b22a1bd411017150d690c8256a85f0d3c1d041d9810e161c0ec425798fa50bc5fa832718fa50bc5d683c704ad50ce43f8740a8630b8c201542f878a095aa16cb9d0682300aa14d0b300ea4092a10c421030603dc10b53d5808202e2960d13b0449443662382a518b138be2108e2e9d5f0cbc1938bba995719cc30646ef819a44bc1794279890a505a12bcc7d084204b422389e713c62fd49ea9421049e0d3c13b82791b120e1475782c90c4a095c5bc910d0206390c6558cad02764b042018e770c1a0124377912302ae0e9212bc34f1b12093c164862508420e1463e844713c6279c0ff93bb04ae4b0460f853115b618342bf86ef0e1a3de2757cc7d284210849ea8277088e2fd409682b528522de488681031d5e3a9c38f81f2a853093c210834f070a362463e844713ce4eec60f825715b614c42bf87531ef5095e0ff834f02da40b42d18256a84b390c0a08eaaa8431084223941ba8362fd29eac421088e2fd44f189e72842093c15f82c1069e0e8c1d08d89070a19449ea806f0dde189402180270c1a080c9605423808202eaa10c421088e506e1938baca82f171c27c4e2f84b218941c34d779b8638bc14f8d76a81f01b4a0780b8a82701b405e940f801a04aa142c285053a0a4478842859c920a14723540d88624ce2a04c08518d5501623b805484ff069464083a50cbe09fc03b8224a7eb10bc9fa53ff810e306a8d6c41923594ff6167812906211d2e383874aa10340fc81e8203210203ec01342578842100c12b817d22454fc6167831120e6040435593f127e531be12c8c6ea7ef406c6dd53f58d5a43849f8d01b26e94fb62dd8dbaa7d70b3c8514df78d4637da851c43f21454f7e0c690b2a7b3215442752cf810e161c0ed4df381fa13b263ece25068631f48e38f171be62cfc167904d0d1a10349674c7d867a31f49ec93dd160e103421692c90fd6477422153dd88760b3c210824f078e09cc17790730dba0b029ecc34f0656108482c8b1f049e0f1c2068387070a1bdc0af926b20754f561a8815707094f4e206873ca7a31d4c6a653cd96b643845e250a38d7a428a9e0c70719dd4eb689d9024a6571aac99553a9a31e43829c6c5c710f14da638386ab0e954d3e12782f0a6831a94178533184aa0e12995c10109fd31f68198c7d075a103421684430fd60f54995840d067a44449648b06a6570f5482c4fab98da1a947d55323973a040c5a641e383c642ca987cb5b170e37ec57c530b9dd6222a983c48509f940c635e86e898fb40c463e842d069e10ec19b911104e633941d18c81031a1c1c5ad85bf25f333bc974d01b043d4b9667792e9043d4b862e586bd025213fa8ffc23f230d40c663e833d206247fa96fc27d20e540c62109030a3ff10b4210840d069e47fc127827319ca0e140ee82bea3ff10ec1678b07259222143d991ff169a4b5e9ba936927e54b4e35282ee834f069c67052d1a0424cca967c5b101a21cfc966d06d18d94b2681087a90b6231b439f80d125571a3492c51ada0421ea421085b119d231b439f83f7255531f68e3914720660d3c206832b163e16c482c8c7d1b12057c37b91aca5831cdc1698402a1c316fc87052118346484263ec24f08420e143528c7ca57b01b405e52ad978a37ec58f52ab81a21a34179529f95f2040c58f42578842100c1c28257224544ee092913aa2af163428a9156a51b3eac636528b8b621cfa942c42f044149fe810873ea3db049c8f6503d84020d4481e527d8b6210648d6d26b0411048e09191aca4ef060c9d6526ba0da40ba92bc181070948fe23693c0a47b01ec13f522d82e2060c013521f87ee0c4a8ffc1a519c147ee21583bf27ca32ca780c6771e0147d623684f0a3e31bdc898c423226147761de83bf155d47569e290b2a38f0cac1a18c02a3630fdc1f48386a35b0474013519b9336267c30647a58f4a1fb28c3c351004d45fe20b85b11c0241b439f5111867a44428b6d41d09d9451e1958337178944de0259244a233) (q (ReplayFast.packedGroup 6 0x4fc2a90c273292b10ec83946f5885a525228fc51f0de9546ea938748a9d716c4a9454e59cb605047b954e3a12631a263ecc690f62546ca72841d18fa4bfaa68d01d11024b5a63ec41d086e095c3a78c7d29c24b34a7454818d561d0a991c74f265d456639a90e698d345646348b4d26464fcc3d9902104ae2e9c8298b06a8db101ca87545fa81a13b4a368c1ea53f10d49a94c69a2b21ec412b8c69163e2fb45b3905329a210cc2df8875203a2204a714c69a53e0cac634529f8862095c5948b71083216c408190e10f6653aca2f4c69886204b4a908af9253e520420986ff21c21c343d987b716764084444873b26ea1a3435585c718d1548621895212a6a2de2a90c4312a4254c4a9ad0e12a6741943d9553184ae53a443e87731f5554be3558d76aa5b12142705477a8ee307c386872ea2b3546c12b9159163e2fb45fa952b881653f28acc32b04ae2cc4604841120a616c443a887d11021dcca06903b1b1a307c0af8adb0a2a163429c8537227a4562a93c4192a4d54a61d8904f1b19549e442888b1dd753347755525847208ec160551baa362c1c2d88257174e10e4a9283cd299e2abaa92d0630f61548e12880fb05e1548620e874f0891547ea4292c0aa3b17bc361551b8f6210e420e9352aa330d541d2551790ea1e9c208903b06c240baa8ac4392a27107422655118b62533aa87c42d29f154363f488812671542e2e491748637407444093f326ea040418d5509a25a307aa83c1011bed54161d983b915b5416e0c687070d56416a18dc6ab0635540e1d98b78aa0310dc9a94449886a0f2c22454e3843e063467787070e1a534c5ff54798ca61832a29c27320b51ec6a2994790f62540458994e329cb4c3c57c54e386422c7aa1ecd4d2813352c896530f887609cc1e5930f0f6e222467793750e0e1aac9c5530f879610cc2df93f3043e04040c692ada61e32223d8d453255a2d6c12b8bcf08321ec421594fa8f63514c9568b5b04ae2f3ca3c8bd7086a0f2c3d894e329c91ec6a2992ad16b62f142178257179e16c43d852ad866e4ab2987c3f719c94ab670087a7203a514ca3c92ad261e2de49f9810102062fd49d4c6bd27454c3ea3c94531c021e9c3d7887f04ae10d41e5930f20a6538c5b8530f9c0216c4a6e93a8a55b50f498792ad28120f2ca64c43b29c551cea3987aaa8a7514ca64950196260cdc59854c984ae532460494ff866e2f3aa64c419299253f621694fba0ca1faca7cc3b308854836024920ca99b1064a6654c786aa3392a29d479298e514ca6c874f06422c7ca7bc273294553661e580c2a8a7531c12b8e010f4e1ebc440887f22fe1a34a6c94c328a64b845f65453825a503460984ed28a632faa6cd05329b1405e1398439202d531e12b8b13179e16c483b887d0ee65104a635479a8f22e4aa7ac2ed29db18bca7654f384f60c42a78c2cf20aa0bbc02594ef8c520982a75c7a70f5e407443f94eaa9db011413054eba7e653a68298b70a9cf4b94a72c87520a5538e80e888125ca0fdc96b54e1859e41ac44287b325ad537e2d894cf15d153763d7887f20ed536e82990692671536612b8b29179e37ec60b54d78d921cfa9e6c46d0d1a13c23d8d3cd0f6241daa6ac1ad29a7171c8ba54d18b622b24a67d4bb20a553363d4902120760d9c81754cb8d7a1b9aa63c5b1298d51e612b8ba70dfe51e2a64d4c317ad41ae20c85b10f52408483552d788664b5aa63cd8d1c022af2a62c0430315530e37f926aa98317bc382506b98da41ac39f54bf80a6472a9d4c25716522fb45b88bcf08624ea2a5ec6250e0952ee43e87731b1950ce0078017017150b62d88419286631b2932c04b24c93abe757942ca973117c22d8534a96f012c0248384a96b3d9c72981371d59518ea3187e8a9670e240278386a963008400980fea86f16fc219821ea7e710cc9f94257a86e424c12b549f884652caa35d46b008a0e12a04d4b117ad095e12b901328120f1ca4f5409a026095ca5a940916b60cdc5bc5409a86e10eca0454b5a026095ca4f540984e65022a59c17925864dc2a58cdfb184552be3a98f4ca95b106c88f54ab8d7a13faa54c59d0aa1529e16a80e7019d529624284fa996b106481d8cb518d9528e0948df6a9433efc5eb833b1845527e888949717ad5276355810106291ed63d187b4a93711b429b54998c561aa2a4bc333175952569858748a9270b540675491847a08ec1895483a3da520aa47c4231e42061c9615311a6ea10cc2df9310a8d70e14a35825ea91b18bc354427584ea0c52a45d43f0e9152262dd87488d7f1afc360860ca90f14542c5846d0a6917e62fc86a8a90b06d40d78026a9070c549df827b004d52060f98af8a1fb1cd487e5451a8a22e4c19d8bbaa8a30ccc1a08be4a86f095ca1b9450a8ff395472482891c8d51f69ea8041002a03faa1bd43707a2451a93bc42324ed51ee33b86e8a8f349ac583547795b615fc60f5475903e1532998c51d0b55060e211818326614eb62e59047275951ce3d181d6a8e341a4a0652c3a8d64b0c1c2546f82021aac87f546d8b8e22aa972c5bf0866407444092e4a8d70e143198388a89710f41d143e387c643828a3d14728950f8e3db83e2a8d31ed43d181d4a8cf040c0f9546591121edc6595463910233baa30c62f20e9514612b914728a1517e810945d98da1cfca2dc0d128b3) (ReplayFast.packedGroup 6 0x49fa909c23b2425413e827820aab6316b42e955af8a5e13a2ad6c52d071154ee081953aab571cfc43e880b19b956a62158cb2ab4f1ea463680d108420bcc1fb8ce8a03333a463683f72031436e21590da992b16e42198c94ab4b21e427e528582064a12ad1d0970cfd56862d184feab3f1b8427e45698b8e15a2acec07d0929566e00a800b01fd5666330860cab2f16e43d387a9203a20bc11081390ba9560687f8494aab35604506857914e95096aac9424ab2b16dc9ac43ef87de0f941c3554584725512ac9c42d216156062c19580ab23168c27c558f8b9a404c3a94f2188463c82ac6c4bd1b01446e2c0911a86a314641a8511b8b0a28321a9c3532235562e2e68752a21b443415182a71b655626916900aab0f33a441755858eea4fca1a3c2ff068d560e2db85d4aaaf102c1055545847a0bbaa9ed53d2a8a0cf4aab5545aa8a28a2ac0c575141d55fe3468082aafb55f4586832b161155f619b957b86422c62abcc6610d3555de3128629070d0d1e3228346aaeb422439e55738ee21cc2ab8c9612adf0cdc4b7556d8b6e32527cdc42323fe0e241c382392459398e7cd8e63050639727cdc299051a3e6aab5c433275555a620693daaacf063484f50978472425aab2c9a906422622ab1d56111520c7c4515561866e0cac4c0555f8b023062aaed25d029d556e07780268fe313a48d084f886a30d443f852dd8c5e4b72aacc13502723942aabca2b066254f288dc703223555563138534aaa70034005812aaaa35544aa9833d064e2fc2aa9ca6d064a296aaa8ca4117320cac5d4554fa202375aaa6c7a90415425e11d82be9d130eb42214e438b72425a097ce432a9a04bc744423383ca077c119412f825e3942aa6c133026e3902755c073008a02f2721ceab1cee04f4721509f8b72427c10f4fb386ea3ecaaa5c17d02da44eaa6fd54129bd5526aa48e8902763942aa4c13f02823902aa3c07500ee50baaa2c3371681547e8469192aa1316b49e94b8d86422fca51eca3d1719461e21181fd20ae461c2014f3386020bf479954df96aa2d841908a30971b5424a6f951f171954265df8b970666296251ed509147937ce3528df29687551caa2832b067a2d0aaa3ca2d14620c94514554596c20c9c5a3554381e60852aa0d54116a20cac5155541863e0cdc516553f8b7210ac464553d968e2d541998a30aa7710bc9d5551f863a0c8451f551d8aee2aeaa82c80b0bad28f6a828a49066228f2a84c33706560cf45c444c18b06021c28284c0aa0f16d42a65505863e0c9451d54df864e0c7452652d791024074167843b25ad089e08c8226a9b302c40a754a9887a327a945d4a920ed40ee21a90912516540c81d8b711652305ca6c8ba729be53841948beca9bf305c19a8bcea07740eca63c3cd018540eea6f94d9298e107481d9504a98f10d4226503ba0760cd4a888abca07710445c98aaf02ca531c81d5505960e0cd458954dfa9be2cfa945d4d90a4e29fc945932f148a0cd4529528b8a4e29fc52f832914891bc620c87a9204231b494580d10de1540e2e584391935531e8369040a6ab09cc9aa54bba0d21cfaa50c5b129764102a3bd14d25da085aa34c62320e9517e31987048ed700c43b547bd81261ef486a4c4998d2312430654519a36098c31784e882ef03dc0bb8216a863077c85953ff803a005c09546f3a08e1bcc2d54c4998920084095530189ea136a8eac23f004600640de83aaa38f0b0415f80b70cf1416e1ea825501560afa802c17720b53c5e0cf94c69d5f4c043984e158b964f7a3dac5c923a9086e2128e1483ab07543da821a99ff109407b8cfe8a4f3abc2938f169d5f4014293932f1d5d468e21c90aaa1c310c487050e39776090c5f2425d84ba453468d84eea00b149ca284fbfa8d2087a293c2810a4d1ec61f382128a4f149c3d88fbf068610941028257182e101ca8786ff0fd6408439d868d200a41548e34fbf9f7e149a82dc0f904212786206873e8e2744eca1880268d47197487145278f62416ca81852704e60be44f289e104ae302420986ff29ee2de4a83953527e607cc79c8bd70f661edc385870920422224135873b26ea1f1c34286972345149e29383cf15b607f43518b7928ca3534a8446a3879e1a8c33b82bd27fe396a351c43d04ae302437f83ad13c6279c2e591470dd61a3435190cd10f61dc4a3b81b9256e1ba435a84f50a361c4c2b8452797ea10c412b8c09025a104c37f852716f243843d987b72042222439d93750d1a1aaca2f452784ae302437f89e313ce149a7eec3f52259149e2e58527205a5412293c5cb087a07f46e18fdd0a4e16ac07c80e70a32547a73ec6a51cf91d062098740a8cb10cca329338a0b71ec4a509503201a308c5eb869516f24fd45fa84330b7e095c604841304e61bfc39d8875203a22049f9821f19de4dd4080905aa5f310ec13984330b7e339497c83a2aa071ec420f8448a9f741d4344951ca9434034a508ec7883e3b1aa74c273079e3202a71c41129f532ae0ad85aa84a7094c1604c7d8cea32aa634c01f003204aa378c68d05e1149e2d586f10a4e1c1431584ee8f63095c63e8ba7160e104463487b129c653a4a7e8baca9d32d3458394e1886e1074a704c7d8f6231a463e94e304ae54d457c8b7116f2540c208842d088640dca74553982624fcaa9bc357074554d613995318876))))) (q (q (q (ReplayFast.packedGroup 6 0x57cc32c8e2705ae017409d90f30da2381a111d6011a720fd41fd9605047218a4a3c96031a4257d413187370e6a57cc30688531b8e00c411184b11bcd088e6c1818d05021cd46d087070e2a157c0dc81ad1bd6074c43188d519de16fc1114da19b0601746fe91990f9a1dfc04881411bcd214e1fa83fb074645f424f82810e6a0fb41fa87150a7e157c0d688531b16074c477867726023682429d0b710a545f614087351afe192cb038de10e2a14fc2af9271231245f4a0c56079afe192c14091990f9a201402f870d090212946e55603ac02098c11c8c590c52581caf996031895581e1fa83fb2c0b19441d15603a8f2313c62182812306313c24c8c52a8f31cdc39a845d28f158061318663058d57f6015802d18e157deaf9863508b61cdc20085a304721a8c32c871f1c721b1c7c34dbd8e2e57dc2968dbcabf757ac6e1413d805604f404855f99bd6373c70e86592be54a8625b92a0abeb0fec1fa83a0abd70fb41fa9301888e1d42938d27118aa37ac24f8dcea4e349c462584a91b8d49c624d84b5189d098e1fa83fb055a0adc13183a09bc7378c6e784af1c0545de2988cea9bc712cc25c8dca84d3378438f8da484c709a424b82b7055a0fd41fd8263196f215c1d14263855a0adc1348cb70502098c8bb8d2a84c7098c2af8de284c70fd41fd82630745388671084a3095e371a710cde7093a372a6f1c3fb07ea0e8a6d7ce211b5d098e1318de322ef129c69a4de3abd6369a131cd2b092e1cd424e84a30e2a0114938812d07da0fec2f786572bf6361c7068dcb0d9e14b429790f307120b5c1314cb7857634e2134c2bb196e378c1348dee9bc732dc15d95f5055a079c6c74269996e0aec14095f520520ab46c78de3198a0bf403182689bc70aec1568cb7050257d48148d8f09ea389c3228d0d85fe09aa65bc2b7055a0fd41fd83a105020ab415b8d0d1092423465b863f2602378a65bc2812bea40a465b826f22ed57ae3948deaa2ef32dc15695f521b245dc23f8d82a2ef0ab415b8d7b05023434424908d22ee57ba980c3fb07ea0ab415b83a322ef117439b84010b4608e432e86a32be618bc3198d7f1b2257ac6cc4cb785020aec15682b72bea3434424908d20521cdc20085a304720004afc95fd08ba197490388570d4657cc3198cb71afe45dc6cc4cb79aae09ac17f9301196e45dc6675301a6023502afec2ad2bf957fe38f8dfcabfb34ac0358d1cabf7361c0358de6abf30fec1fa82ad056e0e8aafbc71f0e3a36baafac847056e0ab415d82811a1a34e2af9c7370e6a08e422d86350c1957ae30b8462abcf1a8c1d14d0d8e6e10042d182391a1a1174af386350d4657aaaf3d5e71af6369431f95f1a4a61b646d555e788ba1cdc39a84010b4608e4af386a30c1a1964af8871f1bc157c68f3871f1c71579e31786332bce18fc3928d98abcf210c3928e329a1b579caf88de31a1a0be4af98d831afe184c3c18d86abe731846e392530db2379a686cde31a1a369c6d286130f0636aa6f1c63d0c7e360a686c737108657cc32b86c30d8a494c6ea8d0d1bc557ce38f8de11bfa184c3c18e12abe31cdc39a823908b618d430686572bd557be38f8d9cabd757acaf6c7290e3a36faaf5d5eb1b5e36fc29687171b7957ae39295e9abd2388638f8e20abd314b438f8e3cabcf579c6d38df523ce1c943948dc71bf214b46f555e7abce36e43928e352bd2376429687291c3957a630987831c19579e31e86cf23ce19bc30895e71f5e35faaf3cfaf1af63664394852d1b15579630986111bb9578e03882b101795786147806b01a5577e16d90d4abbb018c14782fd01a5576e0388045055a02f2788c41f042d034e31f80d2854351fc15082951e213af60218ebcab9b10b42d695cca4cb1ab485851bf882e1a54651516f883a41aa801c5c5087242ca126c62104991ef616d82990f793fe61be9264855300c4154863d22de494a7fbc06f008646fa7f9c6d121e53fae16d8b8a9fcb3fac7fb8fe5095a3fe27f5cfeb1fe612648014feb88f212847f555d98d4a4c82aebd0292311575603680baa3cb00ac14691e4a81700bca05511580ba0a3404848538c96445241ac03710a620d27f5cfeb09363fda871cf131e520a1c725446ba1c6305a126c24d08d5574e84585d0aba316142eb47b588721ed2ae7c58920450bd6210824f05e9463e717918f043d57362068cdd2ada20bc41c90210fde4f4cae5c71b08854c9e1a783c9264d21ae43593d2ab93107478a55c784ba090c78c55c5a6ea42b42eb55c388664ce2a7cc40729f157062da85770ba556fe03b93e8ab7b1c342a95581ab0213f29e3c4312ad9405e1e590169e030f3c780483f80be20fa6edc0651bb537460178dd08f9f0a3c3e74f17879e3c5a125c0390495147e20893c682430484a49435986b2147aaddc3fd01061a341f582f286f34f241bc4caf886632ba975c5bf25d531cea488c72a74f16fc9d34fbd831a3ef22f2c0750bc921c6229887090db01ac4364ca38b5a328a9bcc07d26f156e62398351004d413e205904ea6271234ac84fb3a1ae4c4c1708fb318760a9c69c554d882a55343d94c6f950615e458246258c4a31ba67bc42919ed42be2db90af0ba555e62ae959c9fbb117411d957887e7111c1f98fdcaa3b1614a8e55b7882e1cf2adac415041556cea1f9008a917522c105527f881a) (q (ReplayFast.packedGroup 6 0x131c89980cb0926116c11c8a47012a046408a81bf2b7244d47d951e3908657cc8c5865b22fa131c26982691bde363c1469182a333210c8c5863508b61cd411c86b4a317210c8be84c72b2145f634688432be6088c692826909da03d48be82630cb21b948c5517da2fa56428c5c1410dae29e28bec8430d1a56bcaf982690c9e196c7d9cd391a3a336c307802d0529124e040868d108657cc11194bf1a4a014c22d826907da168c1fa83fb0b4e08e427680f501d245f4ad7852d0712124c8cc864f0cb6462ca128fb31481466642193132be5124e42195f3044652fc249855d06a2429a8c5c6570ae24f1403a86c1025545f62368842a2ef1614ae64295852a18fc0a086d92331458e17f8dea8d931b248d750eb8b46439285bc073099e481c05f916b03d60e9271ec1eb017d38d638b872318ce218c62a4c6580de319270fc2ff0ff537ae146813b00ba4a0a6f0c28f1a39376670887170e46384c4318e029ba701948f94dcf8c9e56426dfc6e12b2136f688795909107388c4418f869b4b00dc2334d119f5e38c266cc05f005a07340494c4b809e4a4a3f8c7f1094a127c6e547f198a61264625426984d2125c11185a310863494af9864f0d021a943f84843844613ac62684e884d334e41348843186b43ac62984ab1bcd210e421806d0b4609a427d4843808a09a424b8223017e336422d85f50bfa098424b83ed07f6210c7108c3522d233ae6f78dd30932381a66cc4970446011405f83ed07f6344466c8ceb297d34461118497008a02f4688801d017e09a41f683fb0472210c8e981eb09d64d34961825a9a23088c022849707f6169c11c80270922336624b8223008a02f413483ff07da210c692931d0d0233646888de7094e381a688c4b9094237ba66ccdeb1c2e128c7014843908633646f584991c053366256849b1bcd210e6e38dcb0942373a248d16b23a60572134c49709223364421883f0446011403980bf1a22378c0f5920704d1344624b849119b2210c41f8223008a01cc05f8eab04c6117423c873707fe10041f685a307ea0fec2d382391a4a18d4a5f95f305521a8c32c8181263a41cc6758539089e3f4425c86d92bf2362c67dc28f05fe2e7a675c52d18693366248826319b2374c429c263047218d41548d8f04463494146885299b3124425e84bf19b233ac38f87171b7a42dc7084ceb8b46117411c8737080218d43518e1299b31cd46e78cd92832378266cc71f0e2e369485b8ddc98d7117439b84010b4608e46ec86350d4630de2968e390e2e38d2421c2390922312c31a85a308ba1cdc20086a318ce098c62c8c530972315429684b38e2e318a248c45d0e6e1cd411c88430c1a1244421883f095e12cc25b849718a608e422e822307fe0fec2d380451d56097c701916b23a60574013934d269530d68e981eb0711210e41f84af096e118424b82230c66314c6f18e11008a01cc05f81eb0e4a36aa41fcd3904c708e431494788447098c11182ab055e08e415486331a7235143928d208707197c6d395ff1bdd098e1318d2a85531cdc39a845d2b31098e15482631086312c41f8223055e316431e82ab188e0a0439a872518c631aca2f83832bd630d436292369087088c23c87370e6a168c22d8635221e13e241fc223055e098c1548c5908f2547a403c52f2b590aa61548223055e34e216fd1c501250aa611182a92be6197c16f87250e5257a216fc223055257cc32f82ab1b7a36fa154c4ab0c7a088c1558281055236948f195f085530b7c11182ab0502201c41f88431c3e0aa40e38d110e3e38f42afc55f186d0aa6255805f05521b14af58e3e9087017c111828110860e0c66c92a10ef6338e846918a99b307340e38cd9073e1c7c67d48438e6a517a403c2df1bba201c0e981cd22ee373a403c2df1bba12ac31e805f050211fc40388050f02212c04992cb108600b46438dd519d60e0c45042df84460aac16f87251b490b7e1408223055612ac31e805f05be338a61bc735186d338e31e92530e4a1b14afd4c378cbe1c52431c735283115be2d1845b047218d439b84010d46367485b839b8e2e3662111c2231a3909be6c390b71b321844255805f0f060504425877f012200b42978ce2844715bc423902904c6088c1378863050242dc631871718ce0e6c8b18c368adf098c111826f10c618fc14087370802168c11c856f1896116c31a917d216e318c30887170cde319c351951fa1d6314a8bec6d918a515be131822304de218c31f856f18c61c8c62a87350e2e319c635917d093a313ca0cc65d0ab61c528bec28124a61b141e587508adf42dc111426f90c609bc8be84ab00ba15ba963c80523e549c631a845b0e6e10042d1823921da18446fc8e1f0d461c7471e518b8c2650628bec26f2052211c3e6877f10c618fc1118281047242dc8c5845b0c6a43b402e860f0c2249c471984bd23ca45f2876d0ed097a4b1a876c7370802168c6f38e110d4643b28c5c223216e09bc81488470f8e423443182812bca462c25e84b71b95462e31f866f23161b646e55419896e464a980cd5722f238346f384f5197949c63088e10a3c7184ca8f8848a16f1cd485b51998cde478c88a426f90c60a0431f805d04dd45f62738ca0a16f0df4a2f4da18d9643ca431c223057234e2429c2d72be6017432c8e2710a6325c1758e231c0e1b2c0a090f290a7) (ReplayFast.packedGroup 6 0x514020800922d60e7c32e40098d4608c432f80b3037e010442d888303d616342488879018a03847af84550932319c0348f431db20d8c01c81530011319e1208ecb1e123c2c14b83630a5a139c1c58feb1e19220e351865f01660514633485b828a1a8c32f80b3094612bc42d888318cf07c4618c3990cbb210c32e48838b1a14b443c8f4e90b7197c05980710476010442d886d81c61246038823b004e14641aa849090b7038c82e85389087535443c483f873e3f42351c65f028a1a8c41f884310a703d46924843808202cc8b5807108d2025c32f81450a7a18cc8f4865b0cc213f241fc65f00e208ec02088430c6a18cc29e81eb107d210e12f826106a24d3241fc041028a01c432f8469016607c42c688790ffb025c27e92290cb647a495994008d47041c2c694d5035a0e640f8465f847601c4071817e8cbb124c2b7c56f1ed2129c7ad456f897212847af44e185360a5c7a144939eba3ab47b384791eea124c251917b1ba5124e7ba8f5d090f185414d878286fb192c252814110b509a61348bbb0cce2eca134c6690cda30a2131c2db052e4352111c053012e34cc9e5409784c6025c70188432be6088ca5f84871b560df470887230e3209a2243c7210e5209a670986511c0d098e1318223108652fc1f683fb100d098e04b88432be6088ca5f837d04c6197c87788432be6098c32a8d3884c7025c42195f304c644d4703426384c6025c11188431c2652fc1be87171c21098e1118843297e0df442195f30cae194432e809704d2379c7088d871c0e38343088cd6812f210c11194bf1a4a014c1f683fb04c6025c26a852d0a5e0e240f580bf018201b407a814c812f210caf980970cba124a1c1d47127dd09be20c905127dd025e04b826f2bda025c6d7826f84c6210c31a82230b4e0e0a04bc2631086088c31a85a704de135404b8383889e3eca04bc263108609bc26b84d51c2e20fc6f795f30c6a116c13487370e6a36cc04b8dbd1b1d09be131883f090e210caf98223297e3494029826907ea0fec1c1826f1bde194432a83a284df168c270818104dd13861f685a307f6169c1c4852d09c2194434085670d4a220c6da87211c3113866d98e17012e363c32f87211c59025e14580971f5e38b432b8e268707210c131883f044618d402985a30b4e113c625853903d609be87280be84c7121c4218635044609bc1c18c4b04c6138442988432be618dc13482231be237bc6768c4d0c9e19540168c8b1bea458c6c144e184c6088c42186350706312ca5f837d04de57cc31b845b04d208e42708df919da18440168141054e0a548768d8310961dfc6cd83971a0d138611c88430c6a0aa41c1856f108657cc32c86d9044652fc13182390c6a0a9c0a085a308b61cdc20086a307060df413784870c6e349416b846104d2017467a80910efe212c93890f318d5098e1118843297e0e0c1be826f189e318c1318e3518b10e0e13788430c6a116c39b84010b460fd41fd82390706313c15495e6870709bc42195f309c21954330838289c3050413782231086349416b95f309c2214c6f78da71b06193c151805d1fe637d2270c14104de121c42195f30c6e09a41118663221a1ff462684e11916369c6c1802b1bd61c7c17f8dfd0cae37d2270c6630282210caf986370446349416b863508b609a439b84010b4608e435186590db21384633886d1b72458c6bd486dabde017438f90f31c711ff611188431a4a0b5caf98df11b6a364432c95f700ba43cc718426f88f21cdc421845b0e6a18d46de826e896717343a7426f84d2210caf9826f09660504243863704461ff432786571c46363c626828d18ce43da3fec14100be210caf9863704d21ff46ca847f1aa620023fec141090e210caf9822304d20a347d78e311c4e313432887fd1c7200ac43644b388f2373c62c426f84d209bc2598c4318be0a3c7d744b3890e088c134805f054e12cc6188141012200ac3fe8c4d1a2130c6aeb87788ffb3ebc64e44b3890e088c6c88d95189a442463f426f8cc6121c42195f30446195c25982a70ffa36446ce8c4d0282319c6188d8b04de1c7c6bd47fd908657cc32b848719ea017c13481410ffa445267ac663108618d4111802d18ce31347c38cf50e3e312c6da47fd84d21ff2633c8430c6a088c01595fd18961382259c8432be6195c11194bf18ce1c7c623837d0965121e42195f30c6e18d413482230b4608e4346848722fa429c62c86d30c1e33ec62784f90cb6310c147922499f731641ff83f50552196462186e518be0c4c67d50a78446210c692868d07fe0fb417991992316210caf98223297e014c22d85a307f6169c11c84fb0d8201b40a280cb025602e4853954b242205728ccc2231086349434683ff07da0bccac8918b8446210c69284cb01ea3aaa8bec8432be644d61318dce8927195cac844878d1a124c24344e1992e329438f8c828927210caf9849304c619643724493908657cc6e788430c6a116c39a82390d6a1b92243c49301021a3442195f3090e214c36b8dcf09c244d26d0c05d02820a346d044878926020434686630da6121c89ac8430c6a09a411185a7176a13b48868ff91f65121e33184930102210caf9848709c13ece6258538892705048f186d3108657cc31b8223297e45f4269918b0cb60a9c134860f0cde212c3bf91991a4a1a341ff83ed05e6))) (q (ReplayFast.packedGroup 6 0x3fb449b845d09f6170c44188c2912317f430186c31fd617d422e88910b864ef427d830f061a1aa47f693f11ed9224644885fd0c061b0c7f58ced0ae61aac46185091a2657144964d138bae20b444093751ed924b67f6833b127d22462fe86030d8633b43558890913b574c10548919fd615cc448892d113a4dd42df8889101656c42ca88c2925b3fac22e845b023613ec27585c70b8603cc46185731a2610cc9ba90af111216bc40585970bae140c49248919fd615cc22e845b1122046c27d84eb0b8e170c07988c31a2610cc49690af0b5e233a689c90712aa20848568c92925b10cca3290af0b5e24b2448c89d26ea22243db889d08ba22442e384fb18d704049f94891912222742fe80250036181c38a88bb037a1c340ca8d131e1e3454635874e9fff257c480946513f53ff604b82ee9ff719ec8654ff58e9e4bfa7f9c41505ba082a7f8c09707fe0fb41774fef81fa0bb27f1c45d08b63f8a7f6c45b01fa13aa7f5c45d0b9604a427d4fdf88be116c7624ced99da180c2fa845b201a36f635484e899db217c6de90c10bfa17d422e845b09ba136c67688c30e9e3dcc6338fdf0a12225a7f4c45b1fcf52c42754fe5883e111a7f1c4dd0bfa17d422e845b09b602dc33d4da5ab52407c9ed4cfb9b4a117422d8f5119f63d6a7f0cc67119d3f7e63389369fa3319c489486b87661bfc383886a9f9f061c29d4fcda16a110a7b6cc67120d269e489851f134d3d9e633891e9deb4c344174e5daa0a21f22e8c5d12116147a70dcfc505063f3a4f3c09723d126e615d867e933f386c33f493384121ea43f58cf491fb116c3528e5c91873db447e89e7133e0cdc4618c67126625f622d80f309d523f663389330c0617f42fa86071f9a3f7c7f0919b1dea25f497788fc92fb319c9be893291fb230c4be8c671266107c0fe801b002623f405c808518760a0c1938e491ece26e277ac5fd0c06181c2fa8fe12336004c77a8fdf04c225f4633893300364df497788fd1fa2230a7f0cfdf12fa319c499833326ca230a7efc3cb1f993f4605c80851c8d3f3663389331f97107ca274ef598ce3bd27d9c0f31e413db6633900d12653dae2fa86070e093d9e167885a9e1b40dc9ed4f0b87a2030a784c5f50c0e3c1e71287049d3f10b474f4ef59c4a24ca778c3c51e0d39ae20d8e6a9d97127c72a4e9f880e5434a8747578eae149a73ac70d1ce7419c6774e5f9f3e0a3472f4e7187a6030a737c0b303ed39b60fe90469cd70d3c1e283889cd310c48574285850a438a72ec0fd09dd380e85685ce9bf30aec1304dcfa01a1aa26decc671249369e21c92b690db10dc874485f90be36f42508da704c621b26dec45b1b4e11747a74db388b6117c29b4d838c36577a436c45d08b621b47f184b91fbd21b625384a11fd1217e436845d08b6373c1408e031b7a0ad46fc8fcb1b063f943628dbd0dc21b8c6d9885f1fdd385e16c942c9bf3116c7018dbd092e17f42fa86791c0612646fc8ffd08b636f422e86e31fc937e6701886d1b9e116c6de82b509323f3415d8df90502385caeb87ba9c2f0b6c3324d839c2e360c7ba4e2d8eaa3dea70bce03093a116c7a94e0388ba3d726e7c45d1eba125c2fe85f50cfe373a6fcc45d08b6449c78c4dcf88b636f66de8fe7093a3fea6dec4a309323fb26d9cfff09323fc2436c86d1b65093601e824c9b6b117422f90f89b67117422d8db31cda39c424c8e729b67117422d8db3094a12c47f04db388ba116c7f3849f1fe936be2c990c099ab170c66a4dab8b8616aa6d3c45d1b4e098c2484cfb893a3da2131c45d1eb63dcc67d849f092e17f42fa867f0cf2488414086e31eda39447b582bd05760ad430c8f3f1e323cac01e806b2056098a6d3c4ad09323d726d2c45d08b636947a784a31ea9369624c84af1ebd360e24b85fd0bea19e2436c86d08ba116c6c18e69094239aa6c1c4ad093639ba436c4b510d9335e66b8e2e9aa70d3c21093509a6708d411b87649a230d3c1e28ce89a0f117422d93e099f7116c7a84c6b8bb6411a441c8830b6231ac417857319b933d6216844299db02d433d4cd7a0da4fba64ec6f702be49f2635c45b08be1ea48108e2f205e057c37b853a98cf116c9de84eb0d1a30c606888efa59a4fba441c45b08be14d427484eb0dee1a34068942c90ef116c22f89ef0af214d4274853711de13ac37b868d02f60344a16892490db117422d84bb09523f7a3dec61b0f79216e1ca920490871a243458316907f01c48e8480380b204dc25e80908d47016c35147fd80be00bc881479d8c2a19ba351c02f038e0a74049449380ba479488084928cbf39d414d8e5c8cbb107c97f456f882e1a542d6873e8a87107c68044938c323692248c56f1eea3d9c2518f5c873f19b43338b4e846308c477785471ec508c62a285431ded002605981450cbe0e7c2488399108600242498f1b10a6113c29e400980120e7c248839903be02cc42181450ada197c02082311ebe1c747b142318462197403480651d3d08c60388ef71a8e3e042a28bb1053608c232ed1810a861c744018ef51db21e748ef4491873e197c0f8807104760104071819f004d0e7e059804110d908c63fe81068013197c059814500821a8c004839f03c207ac2c6849110f203147ad8f6908aa08c476a8ef11e7e00e485f815300d221da1cfcc31107e07c2004c6a30166) (q (ReplayFast.packedGroup 6 0x232007c00f22c9061e0c38e55051a3cba0c3c2a7051e3922009c0130c0e0c3a009c7070026061c22e845f0be90c3e009830f124a061c4a8858d10bd17d60d6889c88b70f249304013861e33544618925002617d422d89508beb17d4303c8af03e517d6187801319aa230c38689ef08b71604ae6430f861e117427e81010c0e4204303830f04f2004c2168cd5118617d422d876b8aee55b2303c45d061e181c27e8279030e204c0098975067a0c9445d811b1361181e0c385971fc5116e66a88c30b5e24940c3845b08be3b1448345f5924a1c344aa453b822e4ee2009c0131c4a061c2fa86070e0a33b20c3c1870a75004e0098f66830f319c3b581870b0a233a0c3c76b0ae652e43b585731ed6061c6d948d98fd24f6a3b5c0132b9a319c48f8f0900265734633891f0b5a1dac417902120ee270c22d845f1f9d1dae187845d0ed523562c283bf10ef16bc66e90b50a011dae2e985b309f1180e760882e8bfb101c1d884428a7733544614501881633d2131c29d0ed5009620c820c8027009413180130a763354461830f08ba13e427e85c702024bbc280895f126e27ec9f985af203a20b4ae0450184c6004c977801308ba0c3c27e811b020213e42d980251eda3f449fb93f2804b540c009c01304c6403443b401380264034131401399aa230c46c8013004a3f842d68f6d0b0a3252012ccd51186004c46c830f08ba172c28081291fc216b47e8801b8b0a4f1a009c5fd0c0625f430385f50026312438388d90a760c3c22e8025003623544c185010b8e06f4453c435114d235648088d527ea2382009c8d911ea23644be80130e0e10e44c18021878a3f4a009c43904c61074012801b002600849a992129307335446189830a125744416882f11021ea44d389878b6e36ea47ac7070e1a23d24c1ccd5118614ec480893713a616dc681497d84c610dc66a853b12db107449fc74f0899246628488fd88624992473c43720e514ee29d88d9ab92098a457c101061e117427e460b81e20bb229dccd5118616b4131841d086a111c1e58cd51186182c43e880b0a7622bc46c453b8a76006c0098263083a10d422383cb0172404c2fa82611ed623f448c48af8b6e3fea305c01b0a76004c131841d086a111c1e580b9202617d41308f6b127e246430588e7010a22ba473d07711cd182e0fe801304c6404c2fa841d086a111c1e582612a26182c22e8025003630ec723829b0506395472493ad2b3e033442d4919804a004c0c588771fc202148a78c67123124fe83b896c915f41dc4574925861e11748fe453b84c64bbc80980250026062c7b5845b08be14ea486c80b2ba123761dc8732914f0f14944489d8b8e15c244bc433196522467ca829705360a0c7e34883a0ee15dc98f43e383f610cc1f1487798ce225a414c11b06291ce62d6931f0add098e22e845b04c61ce441480b30b2e1372414c45b1fce098c7ef87389027117422d8677016e137a39cc2631fd63354461881311ba21dc45387391fd2268c73685090b662274ae8882d1102107c6dd950113051ce643b881304c63354461845b0b5a16dc633890d09d213ac34688290ae6174c417902120ee1ce44c386f7069e0f14898487799aa230c4099365121a16bc46e8263061e117413c91fd09fa265c49f81010af255aa409c45b102613aa414c45d0036116c26d84dd0cee4f52409c0d110ee098c24b8cd511860c3c22e80250036004c22d802109f213f42d98829025a4d940a2811b102613747288f511eb615cc0188891188a341c9098f2a90530c3c22e845b09d21a3427e91fd04c621dc66a88c30036004c01080ff0256107c21b88291e1e15cc2d684172b5520a6187845d23fa098c13c8ffe9027117418784fd020209e4012801b23fa06f422d84e901a2125c66a88c3025a4d940a2850d09be204c86c8fe1105227ec4af89371b3e16bcaa64829892e11743718f6d1df23d9441481f290ef1b144414263a77a098c3468cd5118616b4492887d101621dc041885f0ae63fac82385b30ba5249639f93ef082e2432131cfeb1cda16cc22d84e90d1a25f443b885f0ae6335446189250a0a098c67d4925914e105c2d6876f0e7d21de66a88c31fd6116c4c785b70b5a105c633892509d239b4346873f10fa202c2d6845d08be174c2b988771b6a158c2b44ffb8b0a174a41ac61910693fb6183885a9fd70c3c22e95909e1f43d4371844c9de3025c16d8f189d8f0ffc7fe4cd5861e3352489c5c5087a42ca187c91311860c3c9de86df22a9399614c8283053639926dec117197d345620d8ef091eb117422f88f50b9206e42b84d13a612544a676c45b08be05ec29d49ab85b630f24c5c613007a0a6c7dc491388b6244c274494382024c42489c91318ce0c3c352868d0d56262c4be894311121edc4429021061e16b439f8417127e229c87086bd1305250e2db830f0d564dd43a484310d7a250a4c5c90d120e16b420b892da9764dd2489c30f0d1a1a9463389130dbe3b1c4c585ad125a1cfa4c5c30f0d1a1a9463389130dbe3b1c43a8881061e1aac2db8749085a10c435e89aa925b103420b898a92270c3c355890d0b6e16b420b86bd0e7e244c43a8431267d22762fe85f508ba006c009845b1ff5224649b84150b5e2272187c30f1107180c2fa845b1b790c3e2fe86030d863fac448895f11060c3c18693f09107) (ReplayFast.packedGroup 6 0x40427a88a50a1e0b6c7118df11b22185436c95e086931fc4119802b12be1244411839b008e15f439b83490f8a56843e886ab0cb2185436186c50ff60b6c66395dd1b211fee30a8b5726ea22243db93f32bba34721a4c39b104608cc01580470afa168c27c84fb0d5604041a487fb114b4c445ab482392c600aa248c29b0506363a1cdc02b0b4643446a687f1046600ac1cd8823056212440238097191a168c27d814509d912461cd84909047011c05f81eb09210e6e02383ed0b460e6c05f81eb0bba3c543a9439b92be15f41ff83f505020ac41cd8e071c46363c16d86d70fa213d43728e270626241a3e8ce071c461b5c30d82db1b1e331417e806302720d143e987d10f861e2c8ce90d487370ac44118d870972362c431852d07363672411c95f05620a04023857d0e6e0ffc1fa88230622568432c86c30d8a229447a82fd197a12e466088630a5a334c38b8cce91eb004c39b87351302183431888f5197a333c25c8cc110c61c5c66948f59aae1f243ea834502723762452c2db1a79208e1ff83f509ea0c4c3e2c4ed0693168c1fa8145123d0aa6431852d1ae61c5c6b7402b846615f43f88d4d012e00ac1a487c510463c647e08d65187e35740a082a89047025c4528c3505362e3c16188f51092211c3e190d91046000401791f3189d23d614d88f51c12379c36a863d0f3923d614d86d9090e1e7438583991bf922967038e2318b237bc0a0861b05321ff625287fc8f8b15f439b862d0d521b7cac843498afa025c39b83490c5a139c35486c50dbe1f1478c8d65187e357463d8d6b054e44223e2c2d9192e323c6178c8b028235f21a4c0970a1e183c0a083491ace388c6f886d91af90d263078141012e0b6c36b8d651aba0aa602f8fa2805708cc3f88d4d012e00ac1a4860f0552359416d8e228c1f025c61f82db18b50aa66a687f1046600ac1a48d3d0a1e12f415386d9012e183c16d82a9058635445da95dd0dca13d465842a9812e08ec15486311ade1c5c1cc8d728a1f3bc4704434988f2025c1a4850f1e32314c14d802f0f8a208a287c349005615f461d86d9097a05045ef8a4f231a1b921a4c02b012e35947038e2318b21b5c30d8141053200bc86a87bf0faa205c1a484412b16143a3fdc0970ff622946b347fb85b60b6464c47c58f7640a43e28d8704760aa431889248f8b0174980402b8afa025c39b87350c5a139c35486c50dbe3f7416187c500563c646298c8f1c1a361c09d82ff0be900ae1ff83f506261fec147802a8ff7025c6218d511b2a563463f402b812e18fc3fd88f5187e35ac63d84bd05fe00ac6f548f58c2a0b644a88c2e8ff72e3c5c484bd05fe317a3e2c0971aca381c62c8c971c4e363c732814105b21f122bec09707fe0fb417684e71d8d0a5636f94fa84671fc469c84e91a9a025c14a8f191b96188414d82331c1a15f404b8f19053608cc6e58e211bc612dc629807303d61fec2888c8f008202ec0a295a08ff7025c78c8621007a4f9a119cdcb012e3c6439b86df0466314c25b895505ae53eca4c82f91c224ae43f990290ff623d24aac4b7012e30f478c49259c2223d638b88f4846713ac1fa8925046617dc9e4907509ea0b5c7108c3c852b13a46a686d91a4e12bc14a89550dbe27d4275823392c60ffc2d183f507f6169c0208925046644cc188887905620e641cb90b70ad508ce009804107f6169c0a280cb046602ea492c92529f5258e03990ea92ab35044af8639095e1b644c54295802635343f884e91a4e12bc39b87350b460a544aa896318be1b7c42c943518c60c3471a84fa92c7025c61f829b0c2615f24aac4e91a4e25544afc0971a3125560a08d4d0fe20a5425786d90e6e255453c895f286a0c340a7495f8476168c27c84ff0552040408c862b1702351438b81f292ab0a9c25786130dbe35042bec57d23cd0a5604b82c31a3a12bc30986d9012e0ffc1fa828f176a1b7c1898b9905fe35ac62f803d0529254625e802f0529249602087370b460fd4361865909f603d4036891f817650c489748f59c260e646c3457d8afa21223f8c0131a9a1cdc39a87f104761954159860d12c625f2452c2dd18f51fc66a6873707fe0fd43f888f50ca613d437088a491eb194c2d3895f11ea257c04b83ff07da168c1fa82bd123e0c4c177895118be38747068e31124a12ec36b898d12aa2f7a4a8c097130625d46b08d8b18aa254470c4983812e3c646c38e0905b60bfc365898292eb025c3688975188630fc62d82ff05b6260e5e3898112a925d61408097097605044ba8d911ace0bfc322805d2502502a4bac97528f225f631384e892eb025c4c689ad05b60bfc6a8495f90c60fec1fa91670755255633a947892a30b6c6d047f19a9a24dc6df82bd050234ac39b85a309f2488432786270d861fc417c8c611a3924de6df8680924b025c6b582db1c61247e37185dd0e9d241e17f8bc6920304c42fa48f5a34245a429a48e18bde1c52467c3f507f64e3a0acc15920920f9480548c38856102c2d79597041522ee1d88da4915f4514275489d859e322421d840319ca020c03a868d061e0bba42fc01308760b3c1a7903f207a080cadd94b7004e551ca79481387ee0fa41c2460780a6349492c91ca8beb0a6c16c91a488d3004c071955a81d7004c07591f688bf004c75e802701be062a22ec0130c5e5052187c01308d2)))) (q (q (ReplayFast.packedGroup 6 0x323e205888511121ea43db95390415322e2ba85050bad321e0ca8579213d320e08c921c98ff10fc08b822498fb1414ae84c7b8d564ba2639c0bb1c9531c62bc81950866427a633c5c72949318e2bc85d298bf107c10a8c3f2015316e2e58c59a04a50a438f4c538af2324a627c42d077e312699c900f0a01311e2d78cdc9887166c1104c3fa00626c46a74c378b724a1261ac4850ad11176167845c985f0b3c84c845d8622415422e82ec9267102c49947a583b61e942214bb5a03a401a5d4c42d1717101ca7540138b8a475c00990b297130eb42804a79877e10346d249fb8f52408471790430e7927d6216956c93df12c409e40ad85c60ba420140a1815a028401349d3851a45e24e1c0310962017495349b18196012400949ad896a4a6a4d3d02507ca08524d1c2cf197241ca4cbc05919a10a4e0e08292931f188414991011f6d260e6ab910b25b125f634486590b4525d67b88eb7026e39624afc88511121ea43db895e92c721d443e901d0ee6257e65a8220924b16fc49249558f4e21d449b49518b62413ca2d826e926f31b4a2d93ee924b10cc80e888127e61d2408086ab2485247e0cf81a908d1241e25292d48027004c81347b580261ed247ac0132b11233e0098f9a914b004c8ff48638026461a42cc0132459208e00994848e27004c38947fb802648423f8c01327f91f4e00994828d7f004c35f46b580261ad23e8c01325811f1600991ec8f0b004c89d41238026048a38fc0131a011c5e0098c728d8f004c42c46b78026332234dc01326c119f600986b68c8f004c9e2417f802605fa31dc0130d3518c6009909c8c5b004c9a6437980260de22f2c0130bc918ae00991228c1b004c88745a380261832013c013004d157e25892b88a1f0afc33f43ff8c7e1e721fdc74f0a4d0fd603984cb225a12521b4c13721ed0d2602791ea81a701146fc4009a8564ad2002c00507fe143c1a480d307ea0fec0048cb72be9002604b83fb186a198c00483f5058248041d042898b5a16dcab685d307b655d2069c34907fe198c00280970582034c00283ff06920a242d183f507f640941b48b49111210cc2df87b7043e06341d04369800a0ffc1a4828901a6168c1fa9025119e33bc5a440d3800a0ffc1a482890a1e15cc331809706d20b142af8bb30b5a16dc2e9882d1102347461d8d1900ba1854467956d278e1d0c1ed80d30d8e156a2afc00507fe0d241448663012e0da416281010a1e30ec69088cf03e62d2498c8aab0e4a07346a2853119b5156e2d695aa86d300141ff83490512143c33180970e6a0fb41fd806d0582474c1c28ba306d214b4382862b09d1150e0098542869318c432380710c6218ec6a6800507fe143c2ad83f507f60d2414f82810abe025c6958d191a8234bc67e861500d219f22afc3f50b4601c431d80050a1e156c20084fb0abe0514114455f9a9a1cdc31d94350dbe13b21a4c55b0e6e168c1a494350dbe13ec3e284ec8693157c2ad834905021e14316871f0d9e1c5c424895f0f861f146c08c83217e31c4918852f190d1f16020926e8e3f38e438f8db88f0b18b46a086cf0e2e1e146954717812e1e7438b4785908e43648d48cac8693198c8b5804106911c5e6aa871f1ae518c600283ff0c62143a31dc00507fe143c2ad863b186a18ec323c3ff0cc6001404b82c9221a353428783ed07ea111c3a98ba90b2a2aac1df8d208c773534002850f07fe57ac362855b07da0fd422387530c76165413980c08c77173417c8097025a34ac68c8d2f0bea376c63b8145195918c62ad8d2b094634ba2adc3fb10f2156c1fa86612af20e92316c63b0c7238e214fc64707490a4e017805b0125042609c81088513025c14982891aa90a4e04b829f05263542287c3ff000a143a307c7350b4e1c1431885368a1f34d43948d2085130a7c1448d7a87ff34e40028d4d012e1cdc1ff873507da18b43c294bd0e2e57ac37182ef0fa21f14307850f2b5e0da2287c09707fe0fb41778ba31716143c25884a50fa60b6c6ac91a11ab91f4e6ea91a11be11f46009909718f9183e3e28097188e30fc3078d7118c51f1604b87c5188e0a5c61f47c5812e0a641518d548e2f353400285a70e6a1e14a5e95550026025c39b87350e2d1e1600980970e6e1cd41f683fb2aee1c5e38b94790c1a19543c282bf0d011e1633989368e2f17fcad1462d9a72353400283f507da111c3a887531b7e486c92e4369812e0da46aa8d6f06ce337a1b4ccf906ca0da4673457d8c460aa21cdc071056a474a154c6e30d5104f66ba9101027908ce02e940a80570ac471e40099c4233aa002c7f11a9a1cdc39a85a307ea169c119857d0056011c004862d09ce1aa436286df073600141588071107e02fc0f585dd0a721c1482f8752800b168c2d38005192e323c3e284b91922218c2968ca50e2e3282002c0970b46169c3e880051e32359425c84a31ac20aa492d4005892200d416c87fb1c0e363c09f82ff21e60d1400287850fa51fee68e85110f7640a431c8d0c8fa3389c70684b9094638746fa8863186d1f1664b8c8f0946322a1cdc7f1046600242738d4d0e6e15f431686a90dbe0d264af8d411a72360463b4009802608cc01580470fe2208c1cd83490562578c05f800909d90e6e02385a307ea50c464d80ba86930e6c3f8823312be15f41ff83f506920be418983110d56) (q (ReplayFast.packedGroup 6 0x1b7436283471db91d0620f841b080a227c48489690b6233443d7887f0dfe1d02668c5b104163326068815087ff020c82b83ff083e3306008801f025a32e607f954886f708ec11c837a87ff33241ff4c778c0a31da1ffc41f08363304008801f025a03fc65c83fe9993107c008801f025a03fc6649525088a3a5409f8f729993107c008801f025a03fc20d8605057a31de061857d0c1208e47478f451e3e0f8ca5e898506ca3e1263ac0110032007c0fe80ff011931a611e823f083a5514abf840292bb1bfc4e849418dfe2732467c6ff1159218e14c82831ccd20de20e86a52a891f7e11d8019004608fca2581bc85430a84a3f8f2f050e3c723e5d3db06862572361c337068626821f7c23b047e489a1e1c69512150e06058909686371ea48108936858b1044a944245825a18142fb823b0022006411f8239003e091418d8cd1058a1bdc1c083ef07420f0c1c388cf0716106c07f81dd1cfe3a0c05d86c30d523a3c16d8cc88d8719dc3928e8c87870f0c4c286c3063633441e18985212608fc4a292f90d870c844d243ef87860b1437b8cd1047210d41f789408a1f17fc11d86090e2a0e9a233ce7f06ca3a0a1e1c6ff05890e0618d8cd1212d0b16668831b048a0e0421a843d087604b463483e5058a425ca928497050204b430285ff04760f0a162c12d0bfe17dc11d823908ce143c16244678476004400c801f0176084c07f8e8119a639da1e1c67709a21b0c1e18cd31d663ebc75443c39d4a04e4795438190c6334418d8281048a04b411d8011047e08e400f83a30742335407f8e7f1d023a0c1c085310a5a39e47428e7b0c4220dc3dd87c120521fe48c484671d0e125c42b4381848a04b4008801f10c6335407f8c75047a31dc18d8cd1047e08ec1d183a108063a0c74082391cfe0a0474583811cf20d8c0e88cdd035a17640fb83a91d0e46243e387cb0f861f7c6c2833707853376465926b11b50e061c0853322963a140ee803d0c42390425a954f232533562fb86091e0d218e6688245025a004411e8019047e08e400f8e911a863d246a28f2301fe218c4678cd50806083c76f8363128325044c24cd584763cd421e843b19a9336e34a89d099a30c6c1e58cd1025a424cab1956499a30c6c2fb8609078e1c1466883cb047608f466d843b06261af43a88f9099b708ec79a812d19ab31a475a8cd3aac60bf44d44cd186360f1c1e58cbd0dfe2502662c5ad2b8132f637f898498771bfc4714941866e26fa46cc98511b60594485431b863632f44b0431b848a08f411f8333063631dc63a833712de10d4201841b07fd218e0fe8cc4863704b4008801f01fe0ccc18d8fcb2add0c6e199832112ca10ec122831b18ee0eb446c83c510c625ba46cc24506360ffe4b485f70c121c1437f8e9086bb1c147da431b825a004400f80ff066604b4ab781fd0bee08ec008823d0032182411f8239086a107c1e683c5080602e468c8d1d18761c141438d4505531bfc4b4424599820914154831b0642259218dc2a9025a0c6c10c8c6921790c6e154824506ba08e418d81ff0b960ffc1e582d91e250ffe12280d501a223641ff891a91b30cdc12243ff842208541f688ae86370c844a042a9848a035466080d10bfe08ec304843b21260c6c15483ff120607f410a83ed272a44b438a91d4855308e41e582a907c50ffe19b891b042a0fb40fe823f25f20f3c474912d28ca277218dc0d11972420cab742499d3e245a122c35d1982258412283c7079626144c4840704920ffc849893d11b208ec11e831a87ff33044b08245079655844c44249825a10ecab1424586ba04b41248981048a10f449e8c6902063a9a122c249130208ec1ae8f2904723c4c66089610bee08fc1d183a1048a1eec3e190291092462479e885727c6125c362867707fe3d0a122c035048a43541ad861f227e3d22124c23906ba3c4c11d8f291982258430285f7047e0be421d8ce50746334c3e387c3049233447a24cd3a31209ac79e863f0276215c7a184d11c953346354823b047a549436e8312855318142fb95250552030a667c5ff0c121c521aec35d075a04b411d823f199e0e8c21a843b2ac62622667c35d075a333c2ff86090e2a1c1c11d823f190224f40d6913928ce2602667c35d11b60eb4068823f047233241dc898508360e141c3815f0dee085493e890a9993236c1df898886bb0d7411c83e2998f1a5447f43e385ba0b6478f435d86ba0f8c09d823905b2391a1f1c12d0c0a17dc0088019017602e435483ad0cee54921aec3ad272e0d7411f823924ae035420d833712350d766609397197203541d6823b047e320411c8917198e02dc490835d03ba06b40f089290af63c6c1b18ed686bb103c48183ad025a08ec11f8239227231a44878103059a3a8c1ae83e2998f33049cb8cb9075a425a662c435083e415a660c333197b08ec11e833d064e0d044c48981134210dc99e4cb992c203544844863803e0064008823d10c604b407f823b04723a0c73f8e81078e0f2405c8e41050e0cdc4b0445d88760b3c18b81fd084a100c1aa835708ba039407b8026996f02ac12882be996345bc4174cad84ae29da652d3f11205326e18b949102453266160889112c11b1e1a7885f0e6a025c76386c7070d325e9f2821e8ba316e42d785830ba132561a783c907111c767a58f410e3a3d0a648c5c50bc1) (ReplayFast.packedGroup 6 0x22462d8840b0472110c448826f209e1fac16e86f11979223e37887b28fbf25a44b0838788420e1a1c6c343111d0e1e11f8239070b0e1c64e83848543232c21686090bfe1c5411d823f05420eb41d983a7074606343ef83e5087a0e344a289c72672406ca1b438d847e08e492b42a1885a18242ff8715081617dc11d8011047e08e42d888dd112224cc82786f70dfe057c06889c707160e341e383e512e20eac85c92490cfe0a8246ec42d1891232e206824911960efc21688dd1252237e985933891bb237428a85c10492232c2c4840d085a0efc22187e91a12240c2c4912491bb09244659177125d21ae3f4901d1102218a1f1c6bd134509261248929035a0f8c48188dd122e21ac994892e91bb08ec11f8239079250bc1f2925690d716b420683b31e1a41da1f1c249277624a2124c23b047e09244818c812632069421e83c9125e0eac48b85ad0aee21aa124c3e307920922287d0892b810f8e29f850f031a16f4215840d07c6245c1d98c9687c708fc11c8181070a0f94210890b06720c7c49a83e3121d236616e82db1cfd22b616c8dc8912351142214863a7e652749ba46c393360c7c4da45a78b721614ad8453582be573a1ffc23b047a10fc1ff4491880e10244c244678b6e1d22222c8df0a3e243a1f1c23b047a4cf21e1d0972a4a007c4c680b50cee0dee1bd86c311460ce4463437b916227a419d8988803f10d400f43478b5a56da154c6ff1289007e00f90130bee182438282a907da11341a3874f0d8a0f0c37f844706f616b420b80050b4e4f0c85c823b047a1a3436f873f09ce0c4c43a8535134a22042c5940d138d0f0e00284970c0a08ec11c8d6f1b320b6416d8ca11c6615f42738e2b1bba18fc4c5437b8bee18243828239139a25046b78243079625e21a3c01f07da11342fb801f0c0a1d3400286a927850aa680985f70c12007c3828605197a38fc154874d0d52268471986d71c210aa611c90130bee182400f8705197a35bc11d8d990506258471f80050e9e19dc1e59524850b08ec11c8de10922359200fc5f70c120d1c142846710c622b420d841f088a007c382889106f60aa434686eb198e3ba466d8165078624d21bdc8910d1a1a544ae86eb055317fc2fb82bd0cfe467c26c853c803f0a1423388ad083e106c448844510c60d1c2ff85f70476182411c81eb07ae1c1400f82a90a7a467c86b401f8bee1824382868d0bfe004411c801f06f603fc059867f0dd61a544bf89d104860f8a456c863068e08f411f840304720b6c68b4863a026119c14285f70476004411e80190c1208fc4318403011a31d4382814506224f3c65e8d9705fa3332431c5f70c12107c2228705197a2244431896107ae31da448c011004607940c54863847608e470d4467850a0d1c34685ff0bee004400f8447083e119c45688910cf2218c33d48918836261420f890b112222b611d82391931224611d823d047e030c8f086e11336414c18988750b6e2604440843111b1119e223841b047608f4304823908ce224406194bd115a1b8418988dd063a269246ec24304720edc37f8fa8915b08e411d8891050217fc2fb867a88cf0a141a385f70c1208e4202841b083e030c233890912d216c438282a920a622b41bd44678d2a1824a9294bd08ce17fc2fb80110472007c4ae867906f602d407f44678c125494a5e86630476004411e8239003e19dc8f086e10626119c48b892f12421bfc2c085ad06f656dc07f887b01621dc446e88ca88cf16c423389cd138a16042db82dd0ba6422c6364467802208e400f88f9070203fc1bd88cf01aa119a47cc0110046062c660894111f20ee40b28ee6998308e466485b7047608fc61d88df205e10c443a888111b34e3c3a34863816a135c07f84f086f70b7416d8e98850b0d1c1428cc10186107c20d837b11b2218a664c1651991218e2fb823b0c1208e4382886312c20b6c7e248d9847608e465e82a905b639841468fa086f717dc00880230c1208e41bd91210e0a236465e82db1e4d236611c8fc511b23ba2664c2db1d993306142844c91b30b6c46c4285868e08f411f828508060a14223823904764f5c0fe85f70022008c3048d1705b6258480a837b224232f43828c7791b23b7a142c41f1982111463b823904760a1263bc445212e107c20d8405121225a444f85b102a2414c456c0d110fa1dcc105486390c6397a1ffc11706210d1e041905707fe0d1a1f1c23b04720f8a3a0c4af1f710f8e7e1828f1f3d0d1e20d8347050217fc2fb823b047a08e486b867b07c626143a08f1f0dba0c7418989a48e83261411c823b21ae004411e802305060b6418e8f311d02269436e871687c717dc30487050dfe08ec11c8f3505063c8a1a3c41f083617dc3048239068e0f8c484896912c21c1437f8cc887c7107c20d85f70022008c3048741088a44841f1870519a11d06302823b002208f43048239003e54940618c77297a15f407f81451e8a3c7c7988f8506223ac41b282fd13490f8e20f841b0022008c22282bd22421d044568985016a271447786050bee08e406883e30d52053437484f505b2492a664ce171e451d062fb86090e0a08e47714347883e106c22085f704760044011860904721d0415f82c306f61114890870519a223bc66488ad068e223a668c2391dc6245a1a3c6050bee08ec11c914f02ca3b3c76d805d0d52))) (q (ReplayFast.packedGroup 6 0x2a9c4948aae927b2c04583842d0b5a31bc85749338b6224cc5d08ba7174a10b42bc90ae926716c45d48d8d175a24cc5d549358a3e24ce8458c52925310b42db951a880b10ec9e482cf062209ec48b860d01ea56ec201840508ba42643638c89125224cc57594fd168924ce21d93c9059e0c4413d89170c1a03d4add8403080a117484c86c70d563224215893312ce25ac57f85bf0e924ba497285b111121e9c3f482090f6e14040a993f3038601844af493387660fbc9ed492fa97e13c2494c43b27920b3c188827b122e183407a95bb0806107422e90990d8e32245a38ba129ce2c02306cff10e6e10ec84c82cf06221cd4353860c9243208c670491788760f9c1aa83570c5a30ba363c4210d8d243e05981f4838b102c3f487eb203a1ea480381c50411240e2dd95bc8fa710ec3e940ad812e02b245dc407117523fe2db935a8693025c1a448f9812e4f2a47ac0972531236e04b8dc491af025c8f548d180ba274a463c6dd28d122a60218c64804310d4010439b89b20e6a41fc2b1107d228e2518dd2843b16fc10e4899812e491a069c62901a5224e0209172912307fc9d647d3a9221f4a447c2651f79218621188f486e3025c1b84837853a30ca312c6230c491f7e8968f03040608042478469004e1f2e23b84ea8db714542c58c348ac707f489644458b8e52aa1f7d4c90fd10f8e2849315078720b41c6c8812b850e1e1678e7c86bb3f342e9428586aa067c89c424981ea4d0211fd149191908be1e1823f045e107411e823905da03f411e8239083a0bb406895450d1a23bc4878941112620dc1978934845f0f0c11e8239049255141789011084a0344117835d050a246a1aec22f01a2232c142c5b129ba31b2124c23f0786092434686a5050a0d744de892111510d76195832d118d0a1611c823d0c1625044658405084208bc1428429065a0c942d8952907c623fa142c239047a182c15088cb137a26d419f93ef12ca21f43b98445079e24ba124c68d07860e341e1823d04720bb41e1842512361a3411f8421137e4fbc43e87731c5e057c2d88d8d11d226a42ff85f70476182411c86a513d2248419488b112de02c4161835d0cf108fe1e1823f04920a141c3823b047a08e41f789a32a8a0bc41f2842501a20c4448d8c6d0f4e04a427b84f5274e25221f7c8b10d4a1a3411d823d047227a41a0896f071a0bb41f284250626246c35586f127de218443e877318da04fc36d8663058602dc499438d81a203f4477891a850b0be414283c2870f08e411e860b07fe246c4a4823b04721bc444287b310c5092611f83c3047a08e4124838711d20e343d7887f27de1a348089511137d0e362d8823d047231b46c680d1209626fa1c3c2f9050b08ec11e823911ce24a420e886d1fe20014176849709ce13d4142823b04720e1c6308d51187a35fa1c3cd5d187a371a124c3c3047608f411c8249086e107443682ed047604a407e8ca4849308fc1e1823d04720fbc48d423f878608f411c82490ac608fc1d68387112108fe3e5823f07ca109caa2868d04dd08fe3e58205047e110411d823d04720c4c35e85b10fbe1a349f7887d0ee631b406882ed084208bc6c6838d11fd1f7e11e820508820a84008802304720bc480880d1031608bc63687af10fe40bc37b87551dc51f2e11e82390ac7232c1f7c4251fdd0e0693f87ea847f08f411c860b119608fc2058239085a228a11fc3ff047e0e0424883bb11a108fe1d6823d07fe08ec00c8023047e425c05a800519120fbc89c83f9037a14542b185aa87030efc46b4249878608ec11c889904920ffc3e5842d11b60eb41c089390fbe223ca93886291b7102c11c88a388861bc43f547cb847208f430583ff04762424481838107aa0eb448b840710d50f8e4bf83cf1145092644c823f047242841f1824908161bc43f588db075a23e41a187cb29d225fa47cc3cf113d236e2ff85f7047608e44518343238e227a451c5ff0bee08ec11c91c712fd0f8e11d82390d4a0f8a44cc23d067e0cf445188c70922428c44c48a3847a08e430588a308160922451c239047a182c1ff8491120623e421686f112ae22143f585b726b2110c38383ad07dd182e212860a892310ec24843c3803e26241e1896111c60c944518981003e26244b083ff081a24f411d83bd10d721ac9ed4491847608f418983110d56250a1e1c8db0bee08ec11e84911e9a549479483c3092e48847a382ff130210ec1894491847a0914451849112bb10ec9aa4491878e261400f89890922236c4c0842908861fa480e88811d3e264c9dd893d128b33c49f948db875a251446d82450702228a4a2c3bf003e26224a0c23d047203d417640d9806a036486a49338cce275a497c5ff0bee549484b80b50cf124a621b8c6892430d0c19789a89217563c12b48e3aae20cf4199898891230efc1d988e2845f08bc4df4285883a0a0411d88e7086e55146348ec9050922362ba8c92845f232c15089cd045e08ec11f888d087a224461d81a507561c1c667890b0fd22204aca4891854245dc4e6488d91960a844e6822f0b5e223415089cd119608bc154842b1121223638d872713e908be2d7888d045e49f4a84887510fa21fc80e880b0fde57044e3890b128a10ac2dc85a70442401c030815312c5242e11d823f087a06e45c483a08543486c15045358dee14d247cd3290541) (q (ReplayFast.packedGroup 6 0x2e7c1a8862b06ea4c72069c0571f023b8415380d3039a07047a58ef7072e3cdc6ab87cd0efe200c7b840d3854e351c4c18f3701a60d8c7b188f9098e0aac1b4c2631ef10d8e0698497054e4b643bc90d900b247ca069c2a725b21de486c89831e6e351c6a480d305173d8c0e7c8a31ee1034e896887880af3b846a38d4900ae3adc0698f630d3a39640168135039e3cdc01a828d1e4a014c250807d1dee07040a98ddf1b363d2c3bd82b90f2a47e4a7741cf9a92351c32440d39ee2015c75b80650c4e3b8409c83630c9e0df406981cf1e6e00d44dc8f24839f189c14540d39dc2015c75b806502720df41b1864f1cb2053c01684a5188a3cdc0e784bb1e960a8c2ab8cd901a628343bd85e303da1f0c1b444bb85664a1a1b4cd4706d1073e02b814f1cb23adc09c8ee11a8e3de40e784bb141a3c940f7805311b50df623c8d47092e135c2698e591ef200b462281cf1e6e023c3bd87790f86436423f847d0bc608c41b4c07b072e23d47a58f25052e49a21b1c0571d410a2e15a927881a712941b440579dc2034c03a806d00f201dc77b8e591ec63cdc01a8f25005a054c0e0805700160a348628f7905163d2c15c928729de193c1ad8f8b02d21e5c8bc428b86fa3dc2069c6271dc2351c1b18f2511ea3cdc0698f7909a60a2c15d82b91cb23d2c01685571ee205046f28f8b24423e4a145c3631e4a014c0698f7909a614846a388f51a9212847b1924529de17647b88f3705163e2c16b8d471a9236ac2fa428b85160a342d445f58da201ac7d790f30a0a095a2ecc64f250d16a672c84c99c7a3d2a069cd491a8e12840698f62894313242d440d386c63c940698e591a8e23d479b828d1dc2073c016805d09524612069cd4711ea3cdc0298d490576347c34e84d701a64af47b184211ee212842ec924906a21a04315931c8bb335246a3869d1ec63d2c1458faf24be3e2a1b1cf71006a3cdc2fa85d91ef246cc72c814128060acc7a585570a5a3b847a583631cb209047c7838b1bda282402f81ed22ce3d8a2eccee1006a3cdc2fa85d90976396415a8047017912ee2b980810532050425d81cf1482283415981f68bb315cc77085f50072125c26b84c91cb23d8c14c8141039e017c48391a70f7a1dec7c58f870f863e5c18686dd056617647a58a0714260c8c6c245f5825a35248d98e5902a20a6402684e71b6e3e1c7b1861b05b61ff22abc1d3039a3de42978ee084cb3d2c39482339ef214b4033c7251f1d018e29091da806b351c6a480351ec608cc72c869d1f023dc436c85571d6e13d47c582ff00c604b40a285f51d25018e0318f570466396401a8f630aae3adc27a8f8b1ee235246a3869d1f02011c265807304820994646806709723de22abc2331cb2352401a8f631a8e018c7ab869d1f023dc436c828305fa355c48081390f923a4c3ea84e7068a0b6c7c340639ee2018c75b80351ec60d640318eb70466396401a8f630506191436885571d2e3a4c02081451f763e0426888548aaf018c75b80351ec608cc72c8d471a9212bc2568f811ef249742ab91da8ccb13d47b1435989ea3e2a031c06302723dc2031c2331cb2257c749804100c60bf401a8f6300e60a0c7b887cf1f02194c268896312ce19943dd87bf0f161f540848345018a1b1436b8f87045e188c948897d06b2009a4b3c0351ec608cc72c84d10ca60b6ca038f8692c700d47b182331cb213440398653020256024afc62105061f1e16c8131018e0362119c2331eae18841418f710282270a119c05d006a3d8c14182331f021f1c8bc8d571f16255e27a8eb68f8f00bc3e387c3128714446c1826d9d26139c7c34233805e0174141894304663adc17e89970ef61de43e190291b0609b47c385e309ce49b47494233806a3d8c27a8f7104663e2a4a1c0351ec61324329805d0506250c75b84f51ee23e2c0a084bb22f23de43e6852f2af21dfc7708d9b1ded250e4a18f7909763dc24a1c135006a3d8c2648653005e0a0c29795791dc23bdc6cd81c10ef637943e18f8b232e360c36e8f86832312c47b84035806a0644125cf5709323dc20c8c0350c9601ac1418f7109423de4296852f1f1e3b8412581910f7500d64a180351cb1250e7b8802f0fe705046224035806a3dc2182d2b91ead00d614180351c1e3e02123c3050f0500d6141922f1d6e01b401a8e9303ce05143dd87f325723d5c273908f1f0e0af430d8d8305b63d2c01c82471dc20d9449ec5331f1d00d61418faf1f163a5c7ab84d7245600d43278d83252e3e1c7c786dd25211fe63e087f92571215642a893d1ec525062b68231176124f6141918290ab0a0c1328073218602ec15e8f4b074e077491c8ee080cf01cc12082651a8e352434e84cb1f0202f405d8615108a0b040ef80671ded08ce0a08233109b442c46848178d9e18e40a084bd109a016c3a0c3971ded1b3631c86cd050212bc9298849211a184c3a092b9000200c47928e59055a211479b450b8e4a3d2a23dc6cd0c7212bc30984630d0a1fcc3fb90d910aa205c23d86b30a1610c42d6876a84c71ca47a5413d827a098c74989b11dc124ce26984d91eae396430c803100be1b1e0a092a6800f00c400392310ef6024a306c04524e51176100862d2b75101621d93c9059e0c4413d860d08ba426436389170d56322407a95bb0806107420292fb197e4ee449e89331552) (ReplayFast.packedGroup 6 0xb542d08403019e48cc22f405f9ee200b47ab8d47010200c4258805f1dee016c0328f25252a0d249578f4b00ee3e3c0e389750c3a49ec047406585323dc402f8ef700ca3d2c02d802d1eae12c40188d471a9227bc749804900f63adc7cb95bf060e3e2c42d8141234e083ca0f8f6305ae35e48a0407b805a3d5c2588031026e02443bd908d0abd01960168f570962071c14e898e80bf3dc432a823b005a3d5c6a38157072e01ec91e8f4b06920be41518f2500be3d8c8b38f7903a6019475b89b1185a3a4a032c02d1eae12c40188059026e27bc0498e930ef201243c591cf004d017e6a3807b06923c941cb8f4b054600b47ab8f71096200c4040823b00be04f44ba8c40805f48c43bd4007805a3d5c00392951e4a188401e83971dee00bc72c883f092e13447b1806922e211f2017cf71005a3d5c00392951e4a188401e83971dee016c25882990d8d001e0168f571e9600bc72c800700ca3dc44ba84b10546053c5204065800e00bc72c8f4b2b7e0a8c7b88039805a3d5c25881411a1d001e0178e591e9608ec0168f571a8e125c01c8f63099a01fc7bc8f7106920a8c0e98f2500ca3a5c0a08e93135a26c43bc8ef70f32016c003819a80cb00b47ab86211cb2074c75b8059258900e60178e5900be125c0168f571a8e00e403b8f9706923e2c7928643090248c43ff40399e9600bc72c82a3092e396402f802d1eae00c44ba91c5012100be11d807100864fa417c802f1fee055c454849709a2009c096810d1ec6031475b8065237211f2017c07127d20be421d8d4711323c940218f4b047600b47ab8ef724c20e941aa8027018a00bc24b84d11ee23d8c03480391d6e032c74982971d2d00e623e88010f1e0422017c043047601c41aa802727d2351c44c8f2507363de40168f571f4e02fc0868917005e3d8ca6a925c805f11e424d856d176230341218bda805b00bc72c80391f0200b48d98f36805b00b401c8f81005e396426b81351fee3bdc01a8f25252a223c7a5413580723e040178e5900cf0aec02bc0351e4900be01680391f0214bc0178f25252a3de47a5853300a31c9c7c7402f805a014401c8f811a9200bc7b18db700c500be14c802d0a5e3de4254805f08f200bc02b8ef70462072416f4057806a3cdc016852f1ef20e5c7a580571279018e01a8f3680af187c0178dd106ca0a7495d4039805a14cc7c7803900a71c8c7bc40398a5e00b60318f6300ae3e047b886d90946015c7c080391e4a014c01680671d6e01b411984d502d214b47c7861100c63d8c31e81350cdd05a614082a5099104d601c8f250c6a00b411984d500ce3adc03680531dc221244238795026a098405f80bd24020d6c0df81451dee3a4c0a9803302d104d601680391e4a018c09a8f628467015c7c0802d1ef200e47928233089e034a119c3691f0104d615681e71e6d018e0338eb700ae3e046a38d4900c63de4279900101a71c8c7c740639a92351c031402d80ce3adc02b8f811dc2351c6a48e59005a034c09a8f63046612fc0318f788467396479b805d1f020a9c7b8814101221de48148e1f06b104d672c80d31e6e015c7c08ee1005a12ac3f98f7081a7015c7c0813501a63e2a09ac1351f0e015c7c080391e4a019c75b8ee11f2e0aac7a58665054e12ac31e914319b104d601c8f2500ce3adc02b8f81026a3e2c7cb82ab1e961c940e7cf9306e63e3a09ac0571f02034e1538ee1005a00e47928d470c721b3c069877f10963dc425e8141234e19bc7b1861111f23e3c1558f4b0e5214b47bc40d380ae3e047708f71054e12f40a08d9b012a3bdc0e683971e9500e60338eb700ae3e04770803901a609047c3813510921f0c28884e71d2504d67c082331cb23e0414d813509ea073a120ce59006a3cdc7c0829b0072090436a8d830f821f0c3bf8849026a1e7414986391dee4a8c7c54135897a3dc2069cf8101a61f0c424813484673d8c2438f70826b00d479b829b0c2a351c6a48f710f063d8c33083f481a70a6c4a1406780ae3e040698f250c2a0a6c03381351cb2132c7b18f71114645ec3c1413580ce125c0698f2500ae3e0402c81351b9a0d1413641cf9f1618e4367879c80cf034c79280351e6e015c7c0829b1dc200e40e782f906023e2c1328f870daa360c3e1884900ce396409a834480cf015c7c08d471a9244147a582331ec64e348008066846718f43ce84a704650d1602b8f8101a63c9414d8ee10072360c3e0877f0daa00d479b89971b3635f425f8ef71ec6356c7bc426581a63c9402b8f810536185427387c71d25073e0e78e59026a09947c384e71d262404145c6d91ee1099614d86d51b060b6c8ca41cf806a3cdc14d8d471a92011c1328e9309ce073c7c38f630daa360c16d938d0f7e40043ea8f8f068a04b4af1850a84cb0a6c30a87c6839f0a6c2738f871b061eec86c81ce81a7040402b8f811dc2034c0008033005a3a4c72c82650c6a014c0808d47055a01c41118c4d13ce3d8c7c3865b1f1634fc1b1885d092e4b1a069c63500a6040402b8f811a8e034c72c828b055a01c411189e71ec6196c0328f8b06c6125c8f98ca710023a4c8ec8c4d1a7e3e1a1b1c2ad2bb6214c0a6428b81a6396408080571f02099679b82fd1aae1f34402828b00ae3e0479b828f0c6a014c6a38d4907ea132c32c8f8b062a1b3c1328073056e492412f82611d56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2401b863d1ec6133c7bc86391f16001c7c08723039d00de0038f81051600b47ab8053000e3e046b680071f0200b47ab8037007600f47498ee11e4a0ab49578c4d1f1e3e1c01c850a80a701740298e5880bb001c1538f8080a7001c7c0805d00a63e1c02f8f370502001c7c08d471a92011496e87f505c60a9442d8f4a80bf001c1478f8080a70a040038f81005a3d5c153828f05360a9472c8f371e4a3d2c01c8e931b2620d475b8f971f1500e62278f8f0012001c7c08d471a920b9c1858f8b00723d8c267805280733dc40038f81005a11ec7ab402b839a3b82004c0091cb200b47ab80071f02338c424877b005a3d5c0048e590062001c7c08613054e479c4cb8f8b1d6e13d402f8f62801300b47ab80071f02184c0158f6300720024424805f8f063dc2004c02d1eae017c0178f3700e200248e98ee10076001c6428f808013017c0178f37000e3e041568f2505623d2c3928f8f001214c4770405f800e3e040178f371ef2017c158826280bf3de402b8039000e3e0401589412492098a01cc0071f0200e402ec29b1e4900e60178f3700e2001c7c0802d008a0a940b48f4b089e20fc29e402b805e3cdc03880071f020174015829b02d20114792402b805e3cdc43c805d0aba01c401c927500be3c9402295db0c1a00ac08d840508b6096a02fc05d005e3cdc038803923a63b8493a88790aba017c749804100563d2c930928e807300bc79b80071f020ab47928f710db2018c7c584f51d6e04e401c88150a19018e0038f81005a1b347ab405f805a3a5c7ab405d9ef201740178f3705623d2c00387291f0101767bc8057005e3cdc43c807129aa02fa02bc0071f0200b47ab8041008a3a4c4568f2480a30d549c0402f800e3e04147802f1ec63dc4025c0071f0200b47ab8613048d00be025802f1d6d012e0168f57000e3e043e78f70805f001c7c0863f005a3d5c30984f51f16211436780011f7100260038f81005a3d5c3fc90be800f001c79b8057005e012c0048e59005a3d5c3148045249e3d8c0288f7909b20174770805f03d6113c05f867f1f1e01b43278ee51d6e3bec7c5405f801239640288f7924ce001c1d3405d801239640288f7924ce001c94a83a680a30174770929500a101760048e590096493c7b1802f000e3cdc0168f57222e1ffc8468fac80a33d2c02592af00a100be017804b8012396400380671e6d00be24b802f1e4a18a4025924d1ec5012e016824a8013001c79b802d1eae012c7a58009093e12d47b18f79006a3c9431494268013001c79b828d00963d2c0168f57000e3cdc02f80691dc201ec79282b900c60174004861900c901ee02e8621050e0022034c04b1e96001c79b929500ad01967648f8680c7001c79b828d1f16017c0258f4b000e3cdc02e802f1e4a4a54770884d23dd017e0038f3700ae017c77b804b1e96001c79b805d005a3d5c018929505723b840e0828d01261dec3bc908d20523b944688f8f1f163fe47648e9309263e1a02fc04b1e963de40038f3722ce3d8c02f802f1e4a18a415c828d11a23e2c3278ec90cfe3e1c4998f7080bf3de48b38f63000e46dc79b404b800e3cdc02e802d1eae00c4148806300be1f343bf88051bae024c7bc81c71dee459c0254063805a06447ab405f800e3cdc0168f570062018c75b805f1bbe3bda02fc0071e6e0174148802d1eae00c4031808100be3d8c4ba80910ef21e2c7b88eb7005e3c948b3807d1ef2019477080090bc620aa032c239000e3cdc0278157004e031417e810880c7017c7b180071e6e13d44688f8a80bf001c79b8291231100e684680388097445c7b14039805a0c12017c063000f00b47ab8007056a39640c8802d1eae001c1578f25005e00e4770802d1eae001c15a8e5900620acc7a582af1e4a0a0411d89970d463adc77b89b11d2e3a4a01cc02d1eae001c15a8e5905663d2c1578f251ee201ec2588836800f019402f8e59005a3d5c0038ee10076351c7b884b100f601a47a588371e4a0a8c03f80771f2e56fc46b8f8b0072012c8d381511ec6280c26681f680ff3dc402f807b00d23d2c72c82a3000e3b840168f57096220dc792862900ca351c75b814f00b2290450181f703da133446d8f6318ba012c3628de91d2501ee7b881411cb101a602f8e59072e3bdc02d802d1eae12c403280071dc200ec047877b211a00b42328f5680cb017c72c80071dc207340e087411e95017e0168f57000e3b8401d8d4711323c9402f80651d6e3a4c7b88133005a3d5c063862105b24fe40a680d90f0e0a5c3fb8f4b1aea0e3c2568f7880cb017c7498d4711323c9403893e91f2e3e2c7b882d9005a3d5c09f86d106fe3d8c92e84d129aa473202fc02d1eae351c44c8f250c4201c49f4843b000e3b84020805f1f2e0c1c0a2871721863e9c05c8f63092e13640cf8f791dee01a403d405f9d6e010403893e90876001c7b8806500be3d8c2688eff06f1017e77b8061005a3d5c6a388991e4a188403880071dc211e424c807b1ef21364015805f017d01ee118887080bf351c44c8f25000e3b8432a8f4b03e2017c26c91691f1d0196020802d1eae351c44c8f2500e2001c77083971e964b6c7b18499052e48e202fc02d1eae126414b877c800f08ec0168d471a92001c29f805f1cb20e6c038804324ba3de49f4843b0462055c0ee88a91abe0e7401385e5204a) (q (ReplayFast.packedGroup 6 0x24ac86082a704320dd447983ff877e2542153d21b054610b41be895306c6486c151842d06fa0a9c495429b88b2115414d43f588821d448aa4363a64a0d8c1df83b31c4a23921b1c2a306c610b490d837d11e50d8e90d8363201a26541fa815f270e0cdc45c43f586c610b41518587081a0fd445c80f30f4a02040a843f5810e1e921d3c10b00fe4e1a1b4c31b0f410a8e6d782a3129e17142ee857306920da2151cdaf21820a8c2ca88ec873b40843d48e2f0a6a40ba01bc5c1006d0e6e8968515040608041cd81ab091e4cb21cdc091004e11dc29b42a78b7e16c4153438f8a8e33ba1bfc1ff0b863384094924309f61b04ace8561000a16aa153c45708b207ec3f2887d085a22243a387ed054d0df62bd834486f715ec2c388f286f316fc40643758ae6163c98c834912a50dce023807301750a8e2b98daf05460da62c489ec854716f415184512b5107760b581dc86cb15cc1a443638afe0d221acc24120150d26216834588b2115438693390b7651d2185d3c30d1a0c1e61890b8860b10b420683bf11bd0a6e14d881b0a9d0b9e155873e85bf116422a870d0aa90b6e1df8500855f07ec22c84570b3e1ee410f42ad81ce03e4039802685571a349e1414981660522154c48512550a9e20693d30e364f6a152c297210a221cae142a388b211540ca854e83b702141da81da854310ec139831310d60fdc1d692f8853b407444089448537115c22c87e2852f16742cd870d0a990a4e20c8ca2814311b42cb8ec5278613ac28c8517011e039c050867109c50a4603c8872851f03ac75f80ce807b17140f090b2803f00f400f428b886a33949c8827307ee1c1ca408312850f10b420695cd0b5a110c3908727260a56520acc1fd02b216aa136c6a520fd09962d68d690ba5098e6568c0e84c3170c27c425f8a124eba008c01118b5092e008845c848f0044490424580221f7a120c0111361028600880a0847f004448f423d802225f2009c011002508ee0088c3e8473004462c42338022317a118c01110bd03ae00880ea845f004423441e98022150a0f3c0110f69078e008885883c3004441141dd80221c4a0e9c0110ff5073e00887f08323004435f417f80221ad20b4c0110fa104f60088890826b00443e2413380221e12091c01102450426008871e81a7004434d40c5802219f2056c0111c51024e0088646812300440bf408f802218ea03fc0110c61018e008862c80a7004435b403b8022168a013c011004d008e056825e803f4ae4310923480330044344865709ee1bca008c0c5002208bc1988333063a22c44d483ff09222522008c0632952014c00c8063003e08ec11782d706f600444588321294626a2008c01f045e0b5c008823d0046034cab1808f087e16dc64d86ab0e922214810803b068d00660318053003e00644f1807f01a622fa03fc23d0472182c1ff80908033018c03f80930032036608c94d88033006401181191906486c7ec409380fe014c031801f224a08bc16b837b0212024c1f2900b03d20362084d21b00fe014c00f80630b8a178411782d706f608ec008823d0032008c11c81090cc619dc37080bb057e0eb421e8c9b2ac623a44d489dd086200ba084c07f00c61714892823b0022006411c823f0585036611d801904720b0415f867723864492049c5c5047608e4859912503c6078415f40918d86278a031c0531c4a01fc029801f0bfe17dc304870500c602441548093000e10b4206871522ae30ec677888b0fde38da048c05300fe007c2fb86090e0a018c1548093085a034c04888ce81271bfc4df4091845e105cae582390fd21fac80e902101e623640a689e10202310a031c01f0c0a08e47c88f23045e0b6416d82d7082e3a447c2873b048a15f443f808f01e654943f78e891161007e806801e80a703140318091054217fc304921b00a62772048c2390ea63c9c11782d905b623ba047c42d116210cc218894907fe26a203fc07f0126024404740d3866e08ba049c939012625bc062c091003d024e0488961063e12444b2409185ae08ba03fc23d0472007c03f841d201a0bbc06889090d1a23ba047c96112de238c18f889f07fe259203fc23d047246ec00f407b84860dba034c0f30b96019e08c89a680cb03cc27640639196246a02fc5b700ad0176440898680b740744aa40598d564cfa02bc509237d014e38a870d000d012e98295c2807738944674039a03a2204a1b934519dd00de28a85890ad500d669290c88063396c1468f38805f1c3499c857f1d5d00b63358089098900ae16380450581002603080c70ec5001e0038f81005a3d5c00484af1ee1002602980351cb200b47ab8031006e212c3bf89971d6e2124846802f1e6e08ec00480071f02184c7b884df02821e3427a8091012a3a4c7c5805b102e3bdc7a589b1005500de0038f810516014c0038f81005a3d5c8f38f8b006a396401886130cde18f47b18f7102824aa402c8956806b3dc401c8f87006e3cdc01a8f25008a08e40038f810c7e014c0168f570db2370402587cf1d263d8c75b814501962284175807310c2450201cc0071f0200dc79b863f00a600b47ab86130daa19bcaee8849108e3adc84681e71ec63dc48638001108a0d6201bc0530012001c7c0802d1eae351c03880370c6e18f47b184cf1ef2015c01c8f8713563c9415689e70c66034a01cc0071f02) (ReplayFast.packedGroup 6 0x20343d38257139e104410580d1274a26742cf87b921c226dc13683fa841f019c1518257041d06e615180670b6616fc2dd895913ee342c47d8257139e36340b287ab0f460ee496789f30b1612140dc932c86f30a8c1bc950312b10f7637b8c94870316341cd420f9b1a273a0f4c7190e79019e0f482a31262019c47d838113ca42849cc899d066e2302033c1e90546019c2c389f3041e114c822420f83d20a8c3a983811262107c15181e91262019c47d8455042a402c10782a303d2019c47d858713e615fc63389f6870307a4151937d12610de60fd845908ae0de204fc0ab1e2e027c013420f841e0904084807900da3bbc0e48e4e845b1724049822c85530e042fe41e983d20f7403385730b0215dc491892b055214540d6856888bb1454633949b048242e21eec1e900ce1614466434581ce03e401342df891e15a20f4c06703d215dc2db85ad08ae116416f895303f620343f1888519de21d480689950e3256da16fc2df06c6277a16fc2df0b0a22e49cc88f285bf0b7c1a288f321420cdc4ca434588a6348c2c1846d13d90b7e206842d0b6e16b41a184590bd2179c2f58457101a1f8c43a888506561cfc3a483370d664f648d741e983d207f410983ed225907a60338585277616dc2d6845908ae234c0fd87e303cf22143d981db89424dd2033c1db03d20b7c2d6845d00ce079c9dd834511a5079e2db85ad08b2115c782858d1a61019e22e85ad0b6e116422b834500ce3c149b285ad07ba174c41790210e7a1bdc419880908a6115425481e7113613044a78515092112a62298d230a5e34c2033c5ad068a11742db845308b2115422b8f050ba60f7441788332042202439e86f72b9a252c2e4948713b2130445980f300cd11762d685b708b9129e77a85d288bb174c417902120ee117224dc6f71cd50b7e0f481db054627dc16f849b11f60a8c9be858d1c59126e24d82a30e9e0efc1e083b913ca25ec78589ce85bf0a8c4fb849b05be4df447d83b92026273a16fc2a313ca0a8c4fb849b05be230419b8df313390b7e151939901e623ec79082de89370a8c9dd89590b7e126c4f29569081a1fa437a901d09431aac9f9810121fd126e7ce82a302e6126c460908301d606ec22984550b8e128224dc1fd09351286247932d0a5e3d3a24dc2a307f6124e8968735000a4f0c047858b08da122a0f3c5c908a611546d384391e22032c85981e7009a3d4c2ae8f4e8923162c29c445d9c4a27221f0c1b9035a234a1a2c45908ae07ec2dc8f0485bf0ec44e742a78b9208e20b8c51d036205c493141e9854624c42d681e88537046c12241e9854624c42db845908ae07a416f82a705362412153c219054d0b7e0f4891d054624c42db81db1256114c22c845508ae3c142e983e103f620cc857890510121aac68588cd0982248c15491fc83d30a8c49885b708ba24140ed892b03d20b7c1df88cc85bf172481641db868a0b7c482944103b50b7e1a2849104320b7a248c345054616b449844878766273a0d4c19f035203aa1a4d3b90222042c013434583b60d14151937d06922792240c43f024608920edc1db054623ec1a2c5ad06890a3e088843d044a06bc075828f06f5044608893b488bb116422b829b83f63c120edc45d032a076c482843d1c2907a622c84570ba607a441683dd1019076e22e81950536076c1a4818d129611f621e90aa88f716b4287907688bf117c2d541e988b2115c1ae83e11e09076e20f900b030a4d940af818d032a107c2da81e91f32226c712912b2106251c07380272b62116422a882d106220643d1950703b61c1c49d83cb273d07a60f4807908a611547a7852f1eb9117622e829a88d31c3423d445f8a3204ca22ec45508b216d42a79085106256c214dc2a3053624c21bdc07f04210a6e2dd82a308aa0dec4ac81fb032a0a9414d43a7887a00421bdc2a3087a0dec4609387030a05cc1d38225276a0a3c0f043a782220e9a1bdc2a306c62794806833713390d8e20f8439002108e620f843904710d1620283e106890b7e48281fb08090a8e90d8daf054611a416f89ed26fa3894479837b13920ee437f843506c625cc1bec3cb1fc90d8e2298455011619b426183630e650b7e151846905be117422f8daf26fa389423e857b08b21154386837d0a9a10cc40c88d3128e219c1dc937a88fb253ca3288ec88d30b7c22e921b1b5e248c495890508660df216fc45d0546117c90d90030466063449582df210a221c849940d12210a8e22e921b054636bc22c845513b2277c48e857b0b761c342a6881910ce11a44a58e2513824c6437f88eb08f70ee43974469a4360a8c4ef85bb08b211546d789d90af61c342a69085110e33ba22fd21b0b7616fc495823312a511760fc845f0b62117222fcdaf08d211ec2dd81f908b2115c2d884050fc615ec442845e88f711a40fc9003031a16c42284469a64a36bc90d82a313be11a44a9800511e610e42e294291a9e07fca8889c90836047c8609049004e148c1e2834f296511a6860921b0546277c2ca88f30b6210cc2df81f908b2115c3f1859f055e22143d7818d1b1a2724232d3c1114d117eae1894e88bb486c1518daf13b2277c2bd840488a3116422b85bb103a0b7a202c45908aa115c2dd870d10490dd64928954806f1c1c01b43638fce21ba153c895123a540c48242a386c60a8c90d842d06fa))) (q (ReplayFast.packedGroup 6 0x2faa202c2ab184d0e162db84170b5a20b443a82e704c90df61be85a7078a532441642af855e4c3c1c283c508b10e161be8333068e2e921becbcd068f16b477a85a6855f16dc5ac8239055e16142d683d10ba620bc810834f22621bdc1a342af96b20ccc5a5423996de16142d684a6842b20b42d341b983722f0c1998b9a83730c841938b9081972d641908b64807b08548058049087a00f406591d6823f10d41be40138026288c08f85b714f606e41578a6e82e71084127834f0709004e08f85b714f605cc51a823914a210943d6900b01ee039421e8012847305cc51a909314ba134c0dcc173146a06e42688173146a06e41198a232a2210120dcc11f0b6e29ea08fc173146a06e453d82391446171421e9025216650a408f81af068a0dea11cc23909ee29ba287c43f213513de0dc8a7b055f05cc51a82af09a34c645074239837229ec0b98a3521260c6c6548a5d110a36ec53e41b9837229bc0b98a352b9a51044a641b982e628d42e58239037110168098a668373288c26885cd0ea605cc51a8405105e1ea481094410371139e3f5828689a305cc51a84d114fa13dc273450d8526142e365959289ef288c4c384bb910a220481093ef0d1a12ea27ad0b5050d134627a8a6f085a13445118955110254bc3a444f589a205cca8a8a3489a3134452844f3869e0f14ac344d182e628d42688a7d0ade21d44408dbb09cf424c52e44d182e628d42e58a2325c2297426884d3863e29ba268c173146a101441787a9204240b40dcce2f205e283c37b81b889930c2caac44c380c2041417dc7a905f512ee3d3928c890f1fa441688750886112ead887272a110bee03384190b6238bc105815300661d6a0cdc41b069e33a42294173833629742df829d0896299c0b98a5106460c7c53e8a6f081e21d4416849114464c6c9be84ba82e7112c533819b14ba0a743f4817328da29ba0b9c44b14ce066c52e829d10ea10cc0fd8413090e29f419493770d5a290c442888925d21edc0c693f302020bec3b2834b2a2e288c21a83cb19fe03f410d83a102e609dc260c0270c56033a243d053090d112e0cd8a5d053a16fc2258a5106460c7c53e8a6f10ea20b420b849114464c6c81984bb94f616b42e9873f05565562225c19b14ba112c53e832d202629ba225c44b090f37cc511444b8842066c52e829d10ea1e9c6368e2f27de40bc068815f0d1a1bdc179934f07ee290c1c48325078a29ba18bc3b310d5066e25d8a51033629f419c833514de4c3c521419b94a2112c5338417062e066c537833114860ecc139886a8337299c2438a7b0b5a066a01ac25b25e600d2225c44b14fa0ce422a8a6e8897112c53783311486115e1a783c725f1112e2258a7b0b5a115a25dc3170976299c20984c101fa420a260ca6f059e10cc21d953529a2290c3f483af088512ee18b842503fa11545379535095a290c19f8a7c895b0b3c21d903f27e243f47f8827d01a50c5e51184ad14de16fc21984c114a20b3c25d8a672a4e1d24355831720d653341f2850129a21fa218bc7b327e6040421d83168983288c2568a6f0662124452184bfa03a220413988628977102c2df8433084241ac44287b30fd61d1ca1b84430e0e06341d69260895b288c45b94e114a21154533849109534074a1b816727e512462d887a710ea123e7f993ee890f1d3432e419ba0ee40849be819b141d1196a68933688b30d3ca474457886e417c4a684508897106c3a683c508951146219909f08a255b222ac3c52959066e5339511144622143d987eb105e4fcca3685a7020229bc53d841f086a4dd4355844d088e1d341e58a7d14864ddc19a8a5d225229420b3c0670dfe0184a88905324fa21f40a981670ee6066c636875f0f35114e3d9888519de50dc228c707031a229a202c5b10b6e174c2c0830b14e906e60af81651cd6299a0d3c0b10295019e0d385b700ce16bc22c845703f21f9443e81b90f5e0f8620c945c86f31c6481743658d4a4f0a151c41b264d06e603381a70b5e07e422c84570b6e167a0d3c2a30372279403381a711f60abe21683fe841f172c08c84fe834f0a8c0dc89e5041e16fc2dd895913ee089c0d388c1065626da107c2a303722794033842d041e0eb428087e911024d6499c870729aa27da107c2a303722794033820f12f60ef415783650fd214021b2c2a312b206e44f281bf085a22049ac93390e0e27dc1f0950a855f0a8c0dc89e5041e25ec1de8067081610b464b8501031a1fa4440935926721c1ca6989f6841f0a8c033820f136e0abc46080b106ca25642d88067054606e44f2842d03f2116422b87e50b3e22243dc8cf286cb0a8c0dc89e5034a10f49db81f506ca27da157c2a303720cac4f2420f854606e44f28067081610ec13982af1182095c4e7820f0766256437a94e90d56487a157c2a3041e14ec4ac420f84e60a8c0dc89e500ce102c97c886b069e121a0dcc0670b62019c15182af11f6083c0dc837910ea16341e68c790302414c4e7420f8372083c15189f7055e23ec03381f9080a11442b9857b031a27cc05983cd03e90abe03385b100ce0a8c0dc950312b210cc2df81f908b2115c1bc87e5055e1e9c444818d1b1a11944e741b9854606e4460420f8b62019a0dcc0670b620a8c22b845900ce07e40dc880d0f4e083c47d845328822562229c45708b20a8c03381f90372) (q (ReplayFast.packedGroup 6 0x6464aa89252a222dba026c0110ad201340098955124a2d941978b84809b353c2e290c10b660344477868d09d201340c891408b6743042e281ff09d643c42d4d1490009167e35e94ab0dd20a441304569802215a4654874d0b86177c26386bd29561ba413084cd0521131e57b85bf0866170c0098b1d21c21edc44487490d5613fc13088ab2aa64ffc03c84eb004e131c2908203000a476a2bec33b162115a659e856900262bdc9fa8b1d261e0d04582456980262cf4849832f163906468a485c503fe00142d5845f0a4203ec275412f86fa00440978013165e06445bb805b17e615a45ea8e01124a1e9a2b4c5b10d4a0b3c2a787a71b1a31b460380d124b106460098b2f0b8a07fc2378bd522fe1a3427684e9278601340c8446f8b8a07fc35284ed09d24f0c07d819188ea001422f90e702fe490a097c37d165e0044097837516ed04be008801306fa2cbc61085690b8a07fc1bf812919c2490c27d84891bf62f5409780d101f603a447780270d1a056c27485ab08de1cd40c8412f89d6132c0974569802630841978bf286fb0df400885439f3a07f46d78529800a145e2e1852521810df600885170a52170c8a485c329561af409381fd000a16ac28c837d068a1f2a294c57d0a2f00440098c210b8645242e181fd000a16ac28b833b17a9145e07e821b0a5213aa1bec3770a3204d203fc42300790046009807f00220df428b92e10ead145e1be8011183e004c1958bfe898b16c46c6437d86fa01fc262851700260cdc97080131be615a228bc4c500260df42a185090a0a309c28b833717c5150e2628543066e004a2a1c4c5002601fc2a1843f0252167c2d1c34317c5167e2d682cf214a564a2a1c54300251316009837d002201fc26292e1184240342c7c05f17a9131600880130b5a1314008837d0afb004c1578df317a915ae09194a68a2f03f485c44e78d561bd21bec01100fe004c1be90930b5a145c262832b180216dc284850c898b2fcc48c8c2086fb0044009807f06fa2b641959093158d0df6008801300fe131428b909306fa0cac19e8b9b17522fac12786f109cd0df620c85b71f5616b43d487af105e21fc2e9858306f9145e597832b21262c72262c517212613140b3456986562f0a28bcb2f066e2c42008c07f00220d8c5728013167616c412b94cf18250046008909300fd134e8418d3b2256039c0f08480898b16dc269449b810e199c2624385aa223052132c5090a0a2f8c61382ab22fd004603f8013070a01fc21c826500222a3a132c5b70b5a099441787a9204238bc83b902f02be126c56843858872145c3a780110b5a16dc1c285091d3a2cf42b0c5d30abf0c6c41743859a2a0e122aecd111679145e1b185168aab41dc5e645178b6e145c282855509a21574352928d0f5220bc132c30b04c915762d684590b0a1dba2abc30b1ad115562ab85b70aaa45fc9d8868d278635a22aac4192a3a15545ed455796222cd42c284170aab0aac2ad45178b6e16b42ea882f0f524084268893708b113d6717902f02be126a268d58f1a290e162d685b70baa20bc3d484d111fa0e12268cc150a3e2cf21c2cb1d0a3e2faa008c41f0021050e180814280ff004c03f838515ca2e0c60f825718260ec4206842b0b7e0cac37a85fd17fe1aac3f4901d27e604049d1833d176d0e1603f8013070a16dc26885170686155427a8ae68aab145c03f8013070a155c35e83370aaa2aea2abc01300fe0e1426885170b6e13d22aac7531aed13d600984f50aaa169a27ac5ad09ea17522aac82d203a04e49f94517802601fc1c284d10b6e16b428b8c210a12015c2ea8bd525ae20b228bc5ad05f2145c5ea82cf0a9e20b42ea8505201a30641858b2e8a9f10eca6845178d8a2b644ed85ad0b4e019c20b882d105e2204810851726e915360338417086616b42ea90b1105a20bc44090210a2f33bcadb873f0dda190430b8691107913465bb8aa106862e142688517067a2d2a28bc42d0b5a145c8068af68a2f0b1427bd3dd16dd134619b8b58870b004c27b83850a2e13422a1c32b0a6b0d0c6004517a01a16b428b8bf3163a14ce461851d826204fca9f4517886616b461b810306561ecc9d58b2f0f5240842c1841904164fbc60c80d1279913de5bb832b16c913460098405855e059a1c2cad906562b1a1bec73f05563062157c3371719059e5e1832b17a901fe009807f02ce2e0c15794e1201a2cea157cbe117064c3c1998bb68473095ca618c1282cf004c5ff8b8304ae304c9fa90e118561ecc810832117c237cc8298b3a80ff08e42dc801302ce01fc1578ae70b5a142402b8caf15750abe0098167047201fc157841f1fe90abe99185b900260df402b8b3d275e45fc282840480ff10dc15784d1151e107c03f900d157501fe1c2901d1102534443182d504f601fc80544d18b72538455d93af22fe141434693c315bd0abe2688387055e134626884f68a2320bc2d344d1a9c2134227bc5b909a20df4269c585276113462d685a7105e404c8108459a0ee2c9a10ad06b105d059e00981670472085456390e1203a40341c28aba842b004c22c823883370f140cd41678472059c5478ac700b7016c87041678472404c10a90e1286e4fcc4d78b1d02ce2faa11cc5b71542404c11c4215a03a085222cc5ad0b4e20b4417901d11024084870943719de41dc0c68707114e) (ReplayFast.packedGroup 6 0x393a1eecf4f1eaa12ac726421b8266086a18bc2012661086e26080e9004d03f607e821a862716e446440fd83fa03f445742af86560d0c5654265890a13e211cc1bb0366009a084c4250211073e1a783aa83431a9c34f803a81cb06ac0d0405b81ca016a0d0c1a1004d06e60d0816b03e1024e0b89421039e04cc0db80930c564b4a0bbc707202d03de2db93ae8197216c23780c50625019e972882c80b703dc0134059a2963b42029c06700260164029805b01960f348f040cb8026019c02c805300b6032c21b851d07ae41847f283e707d23c5c1398c8907460c4c32b9203026a17cc05595492232471a065c1b907ba0f5c8f0405b880a032c02d817726320f3c1398239081a0cdc5ac845710d60ecc5e6423997aa2cbc5bb8e0129921e9a0bbd0330196016c202931904e605dc2068337179a0c5c5ac4177879e2ddc3d892f8826310ec9b340cb867a0ccc5ea405b97220cdc5d5405380ce572402c801300b6032c0298177067a04c411c826506ea2d2a132c3750aba1faca3684f684732c14a9a8af682ef014c02d82cf165e04c45bb854f0f4e21d4636905327de03449558c068263424c02d405380b6032c02980668197016c00980cb212604c41a19535170904c684980cb2a6a2dda065c4c717560d04610405b802604c42cf80cb00b2016c195837516c9016e02d8bf28263016498c806681972cbc1958b1c80b3019c009805902ee032c21b813117c20ccc5db83d71fca08e459d41318026019c02c8177019609949be909308b20abc28283330a6a04c42ec453595ee4c3c58242af962204c45ac426580b2004c0338177019610dc28e83d71fca0abc132858e8a3b14745c8833b177114761a0833317c5032e0658be106422ffa065d37d0a3a510409880ca8a3b2c441908b1c87bb0f74600833b17850f76197832117c50abe2be8b3c82ef0164ae48066826316e42d684332b2e31b409f81312b090166009805902ee0f74157833716222d6428b8be0855f2f5415785350bed0ffe20694cd27b50f7602c817707fe004c1ee8343067a14746158bb70a671af4a90451d867a16b429986bd085a168cacb851d18da548458245a38d7a54845a5453386862cf42998b8487bb01640bb8013183e2cbc5bb85ad07ba10ccacb8faa87ff004c1ff832b163a2ffc5b285178b6214ca1ffcc1f17e62cbc1bc8b7682ef016400981770a2e0ffc35e8535081a0cdc19e8b5905422e4229ac2f90d8a307c4ed8bd516ee16dc2d68417066615342198bab0a0a04e460c82210cee1ecc968920e87ff145c1c3817780b2004c0bb85f70a6a0ffc1ee40598026168c970805882cf185c2f64059855e059c302832b0d4a2ffc2db842d081a1d4c3738059090d18160ff8bf3064e2eac2e586a51fe21d4c37386eb0cea439c0bf45ff82d6402a28bc06700260abc28b832b21422f0a28bc013055e145c03345f7866e0cec61045a38026424c0bb45358b462f520bbc1770a6a2fca0bbc32b065e3082029c05302ee005c2fac6bd0fa50776208820a802b05dc2128053201600540ee405b80b62dda04fc675013e1a820bbc42502ed17b61fa91ae8bd70d14841459fa142019a2aac30b17b511662d686c5086e0be484985b70baa20b441787a92042116420d83d30aaa38046748b5907ee53422aacaf71622249c2a644598b5a116470085548b1f004c849858f0b722e145ac8dfb15ed163e2d685d50b1e20bc20c93af0f52408439e90771c5e1bdc5e6815f1cd511662d68af71c8611621bec37d0b3d163e59e805716210f7660f8067002630842c78c1f0026308428485ad201a2cbc1ee8c0720a621f4405958287bb16b421081810b6e1754417902107ba40ba1bcc4310b5a040c1bc8c368bd31ea480c45e78a0a4eba2f2c669076e1cca2ecc30b16f9157681086f120a6093c5b7437983e61ecc9d5902106f1145e8508bd482b316e43ba8c3680cf019c009804d06562b1c8498aa1067a2ab4a9a83371575019e009804d0022019c28b8159066e15742ec87e88abb10b42fe8337067a2f345ac84571721145e0098011009a019c2f285170d7a0ffa28bc42d201a548428b895512a20eec2ae45e5859e4b840948c89098d145e19e8b04898f0d0c19e8bb888df1cd47eb43ff86860cf45c29535177105668498067809a004c0338159066e2f0a0acc32b002504be2e281ff000a145c0ac900b04220d14092822a80cf0134008812f00cd0fd642885c8825f37cc237812f21820ffc263406780220fd4026400980ce00222f1c0671969177e03387688b93019c407459f80ce17b22b4c06710211336033883a86fb019c3b341918fd60b6a097c42b08522d92026c0110026013456c812f06fa1d34266819086fb2b9c1be8a8f0ad237ec55d456995ce0df4547909329c22a821bed00d06762aea097c04d15b200440098ac7065e4c6c573404d86fa013409744cd8d7a177c13084cd0dd114b690581bc8323170c2cf404d802201342b4830b19521d340c880050026170c2ef89550bb245fc346916d070b43c4274419199521d3435286e70dd6193c35285df032213a423a852f0a5a267a026c0110ad20e14026455d924a2d2a1c2d093070a0c2c2e44385970a0e1420d855d08a5172684980131bf6001421b801312aa06442ec903d0b9117664928b588b9352b41e880c1284a55242d9c0fb0269)))) (q (q (ReplayFast.packedGroup 6 0x51aa3bac6bd105105be1aa816f24451a76a3185008cfb0cc418f8b9c839710cc80e888127e650dc080818d27464da40e541d782ca075c34e867c8ca345348b0814680430f141a795770cf6317432880208edf02d40a747698afe1ca234ec69d0f3d11c605a814a848f04642e584ed09fe01dc27d4121822e32fc2e58ce109fe06d40d784fb045e494409084eb08e2091a112c43d0232172c11284ff036a06bc27d822f00ee13b23b3c24316991d8e0878115004e08bc3e54237876608da3afc22f09d91d6e2e380f303fa22ba0e5c43b03951d2e87d83aa8e8304540a547298e1a4c0ca0647278e0e53521f7c3ef088505b608580b102da07b2392c43d04fd1c6e1e4871a80c7018c08c80ed014a051a391c1a903d91c861a7925680c7327c64183f1033a068c0e98063269505f61398f170c1a0f3c0be471f8132009a38dc34f293d05f6089810d196e009a0b6c16d02fa009a38cc33f065a2e72168c2d1269508de1de8ba6846b08d411b87e08c0310cc30047158dfe104c0254713a672221481090771c4a2b32382c6ad12591bce0dd83aa8de304040a746ef822a4e72376c3cb23c11b763868a8e895b108425646d5883227ea2d1c24f209a168c64e88128d9b0a743d346c7853a1fa2361d43f26711afe98593588d770ce41a18a04806f063401b46b7831a00dc02946b58cce2aaa353cf830db23dca351c4e30ca61372350c6a1055f2b0c1578a068d430cb41978a0a8bc7054c2f1469f875a55a233ec67d1b191a762ce87768d3716b464346898b6e1e9c3d487af110220bc43f937529ae175233fc585094d19f60b294728ceb16d46314671847a46f2335c3c7268d19966818af68cc30b54322465b824618320f1c0f1078e093c826881305a2078c04d827726910e261fb83e90711195e1a68568874f10941d346498dee4d1c6c4815f28ae2bf2147c117051d17a638693c6850f0f142f441e9881a10b42db95cd050e121c3f58881204207a4aca42658a06175a0e2c40b0b5e16e421581c50ba60d74132909e8953414c25488748c8f10242038a4a80f70ee4207807a85170f2c14542758d7609d2322c43b2225167e21282cf01e2167a237c2cf0c15034e21d81fd084a0b3c07890550b3e11bc06980c525bd190e0868113004d072e1399255191107162058643038a4f6c3d381cb1769190e804840b038a07449ed463782361af40a7814d0c6e4e8c9d0863b808202fa31cc11b275118de08d93068c6b107c841912b01d518ce20f9083225603ac13d81131bed18c635588288c5f16e4681457d82361af49d1857c81970b3c66595bb0b3e025c065462d8b6e380c3a1462b831a463a310c5091cba15ba30fd2751e65187624286028c3716042c28a9e85fb0bf47564619814e052a308c5850b022b122f8c5f12441180e2e393a68c0310c454c42658386180a016c5070059008e3178022838b16bc0e2423d84ca04b411e40778c0201da02dc42500b5132e00d805286e7132c1b9460d859e3222304c42b192d08c621082308c0b1ab416045718b5a10341ae42c7886612142e3901d1102088410f8101031a4c1c91486ab0e9615c2160c585215d09961328bf706762efa132c32f06422f6211ec3431b620cdc5e3413b8276392a03bc5f10479011616082c7008a02ea00dc4c700364cbc26382650037131cae484c7003601dc68a45e9a04217a203bd58f003701dc9dd85ad0c0a162c28a915d22be1c1c516801b1401181603b84c722364eec21a85b70a2a10742e9882d105e220481086090d56183421993ab0c22111c79983cb0c0918469c18a568c1b4e0c5174609a15e4dd42188a2c8c0b171c93a8399072e15c22f4d3350bd117de3568e68819b107494f4077898e01dc99780cc880b0b3c13e85f710b503363028077098e10743049515080a01b4a0780cd0dde39c4a76460980ee5392302c4c7083a01dc224440598ce01dc202457d8dd21b9c27e8623090a123433f43f381ca15f21bcc6890c9e1e42066c0cd225e0bb2146c41d1a2501de263807704cb17341328ff1225a099483f80fb059e10dc10094390e2d0996352874e830f09ec43640bd835a1b6a03bc07707e6131c0c384b304ca01b405e80b92776554a132c18700ee55249dd8604830f319c03b40bd8b8e107468582650dbe1bba03bc5c7098e0fcc05e86090b9a1d3c485828d2a924eec897955300ee061c2828df306f1061e0c386e30dc253bc45582f086f32e645a4837916050a362e684c707e602f4304890b2a9239449dd860d225e0a3403b8f2a817b0fcca1285c72176010486780bc8c1b16dc2d685d5105e40849c18b9502b22d12304d4131a16030202dd12b00b5181689780750db50fce2638605083a0fca1c0c51527f602ec0378073265906ce2e3838080a306cc02846058796131a2fbc73503423fc22f6d3ef0e7e104c59545d9a2a2391472581d11ca50c4e21983128b47093c8d8904c8b3f0bcc31782ec8b1f09e400242538cea094a2bec5911869159e0c0923e8abb108471d454f82ea526a03ec5150ace01f4854453586860cac19e8b9e8a3b11dc07d84f0898f131c22ec58b0a2a117461a44f78ea6352a263c5cd000a1d4ca0443ff905e20e43f783fe8983407444093f326564dd222ccfb128790e6e2c685c7000a0e6a202c00528110f761ee8405093a3b2a202cf5f096e) (q (ReplayFast.packedGroup 6 0x4eac2e98061020a20bc81085e287e714542e384850166137423983f3021e13ea2f1d04105f5175e008817108b22e141968b768acf171c9bf44a18f7a014a0b8c22500222d7c2508b170b5e05c41608bea82e316bc008822516be16e40b8830b0b1a14545f486d509e7160486e44a182e24e64112801116be295c2798bbd0996159c5f384a1162e169e2d782c08acf089452b84f3177a1e5426544f3844a00445af817109e62c5c2d793b30f4e1ea4440882f2b822fac3938cee89e7089419b8be709434df40b8448b9cde02cc0af862b03e90abe0af82ae890f1b4436b892c88970d3c211817926e20f860d4877685830f0cae04225a02616b40f481710582160411242c1802205c416085b90b5a174c41787a9204240cc1f08b188893121c80e900704420b8c3d487af0fd620bc43f844b2ad10b8e03085e304110896112856717e10b862658670858316b40f48b60849f093c39042af87a6106c10f8221031a04040f68777013202941fb80cf114908962bb8bf282e305c4560801116be0894a328bea844b05c4560801116be169c416901d0b5a10cc25082c082e3404c0b841a383fa1ef20b8c01102e21e5c5b08ac30b4e20bc7d9831b163105c600881a302e21a9400d87c882e308942b9861102e2014c126c46d290e122c381808f09d108962e68e250ea63dec6a587bd29be28f402985b70b321f0ca3d819518f5068e2e6801127a219c4265842100360b5c3ac87911a960abc2368f59049a3c9c1278b43069e068c20184270d35068e17182e109e105c629f87a08023510400841338f5220bcae0401180220894008817103462fbc2db8a570a1204cc2e68341172a1d3c8df8bbd083a11220d1c133002205c40d142899642017c58441a38836068c5038acb0b6e14241b18a870b5e13cc2ea41a388364eec3d08289201a132c2fd87a10bae20bc20d8d110346132a144c2892776106c00983630bf7286c2798c5285134eec20d8e250bae20bc68882888baf175c2848b2118a63002144cb210c422c22099c01102e21e5c5f38a5917ee142456185b70b0a57444178341172e0f1c7128b19276246b45df40118022540c00881710f2e2f9c9dd8ac31f662c642d7813317e500460b885fb00222b042d68363162e1ec45f581338abe19d2008c5cd277600442da81330f420d8c54387c30d4a324c144882e826716b42e693bb0022389433a882f02661a940d18289878a569a0d1c5ad0cea20c43d185790836286c3868289069e0f1432441338b5a19d441790210f5213d42d68675105e4084416888108362c24adb88210dee1aac1a783c5034652cc09947c3940e2a1c9d88ab28bf705c43cb8a5917ce2b0c3e185fb177e1a943e4c5cd0ea64f0c3c845fb8b0a16dc2fd47c38b0a16dc52c801b177e17ee9d88e251631091e2fd94c082e31f0ca8181710f2e1f246058987110a408421885b70f8616b42b78bc9201a091c59142498f1e092415b93428f931ed43e147398b6a2c2c59585770a121ce23e1d4410f851f1e58580571655181621886048f8707fc2e687b90f851f062d685e88f7315dc38685ad278d117e0ff845e8ed7140c8df47138aee557a0b8d44102e11b7602985af0bd31c343b541718f2e17a40b895030dba389454546dd9f6616dc2d685850f6a2ccc4c3888511124084405856f0b9e2c3428180f50aa742e459641718bd21e5c2a986dd151616b421881710e26014a36ec5531c4a1b72099c13328851b7650f85ad12322ccc2c287c727762cba2a9c1ff0f821ef421c8e2500a610c42db81ff13fe1b7499c84670b5a221c44490851016173c2848a930b9642cc0c6855302fe1ee23e3c1ff0e1a50349e388870b3a4214a8384790b961f160bf84f88f8307fc2e687c10f871ef400847c18b6e15e4a068889101656c23dfc5cb0dc917a62f487970f7e10c42db85af2a06083c20c86ab0e922214810873f0d1a4c843da8ab70ade2b72123c20f048e1aac068841929151efe2f484310b5e083c35582c08f6b07fc2e5817f041d059e2db85af0ba620bc81090af03f210642ad873d1a66059a2f4c7b5277616bc02985e900a616bc2bc85750f7e246426447bf86162b8a3ded12d0f77117400247b988f213e23dac7b10f691b960bf93c309fe13e414886e48f6b014c2bb85af0bd11ec62e581ff0f5b44b40bf858e8f5715dc2f447a581a242e23d0c5850aee2b1a35cc5af03d111d6440849082ff1ae48ac817f011e11d427444678b0a15dc547427f849e0922132c0a702a105b621e834f27720f240d2827f022205b2113c58304c9068e0d78350834307fc08c85cb0341052611381190b96320c0ce81a309f608bc27f814924a107462d785b7215e1bd423381d12b651e7e2bb80528f3701048a04799905e22323cbc5ad03d105c693b81710266319c00285628f2b15dcae647918b9a35a42cc8f7a8f1f03d4352892f04911e3675e914a8f1703cc0a647878dfe1cbc4338869103240849454723a72a05ec3914785847e05bc11747838b1a31e232cc74f2075068627d84ff0cb24c848ac81a08eff067ca8c4767a66a4c821d0c3e702b902a65ad876716e10276054809d004d0a7e14f83a08e331dfc38c8c03064a2eea3bfcbf518460ca45d6477d8016062a363c42b0d8e17f20ddc1bb0a620b7a3bdc3f107ee0f3c1d04779816605423bbc1ed0162) (ReplayFast.packedGroup 6 0x139c382834316291c0e9e887028e0b0cdc27347038366191e74f805289cf510411a8a150b72019c3238a1d033a014c1d984e721fd1bf65ba84dd06361e645bb46a399ee1cfa20ad44115da0c7c5774235829e053404c878482a716e42d785d30bee035a03bc37700ee48a206bc82d203a50dc41787a90b5e105431095b501ae054c80e81fb001310cc11a80088d372d545bd85b7237e140c1858b748d2f17dc5b046918aee16040d98c2687e716341f944898b2e526c2448090858f30141638c068cc32cb46338b2e8caf4074440838f871e50da2b5cb0d0ad62c8a2ffd2f907ee32222d0c0b3029d15aeae38b0080ab11cc29e92f300a912065928a6527662f2a1d0d2e10021074e3688928833b287474f8a1e8223019c39c8a1c82174ee408881a501b2042c3c2816f04ba009c04880a5280905ae802816b033a15ac0e9416b887e1204859816b0bfe16841d04649a776014a322c5830aea2b62320c11b028d175e3a792f68aaf033c2fd811309e708bc9af802680cf0d6c157879700ce007c849936f20662bcc2d784f316ee153e2af95c089e716bc00f81810b1a14542db923f0daa13cc5ba44f795f6015c50a44d195da4df45aa40678f2e019a245c7a92042082c16e873e88a321d443e901d0ee6122a033c485003e4dbc2dc834f079210ec2d684d100ce174c389845125ca21d2033c01f069e0f2421d806689a316b4166448b843e0f5680e81fb044208d4171410d87aa0d3c1398f1726c6416c013810d1c09114620b82e68897570c029418388460f540c180970eb90d4e6628052849b0cdc19c8a3883070f54211834f1e2e09349b18183004d07b60fb81ed0ae6559a170c3c908950b361608bd4859716e42e9882f03f6106469982cc801350dc00493f2853706cc029424d840619820e7c35b055e173426893d109ee40fa00fc01f08420d6c15782cf0b9a09343528ff108aa1d4c0e7424d8b9a0d6c157801f0e9e4cbc21082cf27a2073e6a5864482cf2a842ba8a9e811f07ec2e9882d203a20bc21990af2ada4fcca1b8d330d0a190438785490b923c1406487d6803f059c712801f0aae119a00fc01f02ce15cc126808f09a216b42c081e915ad059e0b385cd011e073c3a993d106b638942dc85ad0ba620b44408d4b055e10ec1a795c325ca0eb48968696839f059c2d6845082cf122c0478a97082e16b42db82cb0ba6106c417834f078a408417091f10e79023e2c28e250a9e10cc2d6956d0e121c2c383909f031a42bc80985cd0ea6573400f86c506b60abc1a9843b039e09f40478f890d0a0a6c0b38b0c85370d6c14d82ae8a9f404c165c5ad0b6e174c41787a9091657345aa84170ab638947f98af2853716b42dc85d3105a22046778709105e408420b95b70ab61bf43488881203a07ec21994d1286e4dd467782cb031e190469986570fc10a6635e8278813b16b420c85d6803f0d6c15784b3013a1e446a6829b003d027600f835b055e033c04e82990ae614642a742998966007c7b984971ef60a6405a84d9099e13547c18f651eb21b6431e898b1e4e4b74274429986b60abc8c8801e845b1a8c27181d18cf6188c9e140cf85aa043407180ce813b02740a78151022608ba0dbc11b18cd007e259943d0f2211b47ac84971c4a0d6c15781b70502007c7938255087642e49e191410c9106de1ad84b3287a1e442368f59092e389485c93c328fa313472d8f270532007a0d8c42d03a1045e08b843f289a06dc0d8822d045e524a34bca8f10ee2b62324c843291918ae03880b88c4310542d782088aab16b40f48b2e891f0b3c210941089170d6c84982ae85c333a454042af82aa1ee40b8428786162b5a13fc0f52171055603081552bb2132a0aac27f254a00442428e25055e05542dc85ad050d05560b884850022389415785ad151e2c44493858502a90abe2d68af70b6e0a1e2ab856080c305c4008827f090a1734030828707a60962143c2e1055e155459e85570b5a16e420d85d3050e20ba157c4cb0aaa03d42d682af0b5a155c2fb42af951e17dc2c1862080c300440b8827f090a0b8424783d3085e16e42aa80530b5a01845f18b3d055e174c2b9848b0b02309a030c053025a15541e9842f0b720c8c4c88b1100c215cc245858117b5123e008817104fe121424782e08aab4d94029448f8c56014c096848f17c6264455d80610b061552247c5570b5e16e42e9882f0f524084247462b80a64d9459e83231621188685c8b3485c32e14029936506462d6407a8af705c22e141948b4a8c2340840f345fb829e053404c822e855f20bc3d4882d203a1054ada820901a20aba2f1c2e3043d175e34482088ad3023c2764155882e0552263c0a50e3d090612081f4890b563ca1e434daafe45b2170c3d10b450b3620c85b92756427c2e9908b05c509fe3cb84c704fe0b840b889db085e1b142eb8b2f0b5e1064242956d215e055438587090d5e059a0aac2cd085e16e40fd85d3213e55b4857855b105a1c2c38486af0d2e1f842b481550699175e7d9805289bb171c3d68401036509fe17081710022131c0298b77064a0c7c5a5827f16b1116634a84170e09112607a82f085c30b840b88e250bae16e4217845909ba178c59e89f90b5e071420584488bc705c41708e250bae116419684dd825a30844ed8b2f00c21216185871280c316bc21785b9213e))) (q (ReplayFast.packedGroup 6 0x510405e80550b5e00d403395c1105a20bc44087a92b862d4c5ab87a503b902f602e8497000a0a6c0338035288203dc23d8b5280bb01542d7803500ba02f400281b302220b045ed411180ce02f400281b300ba015401a8111179a2644254411180ba03de02a83c311190176a20803500ce2d4c05e8005036611ec5ac4055806a01749be84412882019c2688b0b0b7216b423d9383162221f440585d30b021174587403581ee00d42d7805508ba42e402980d1026656d201ac055006a105c2d682e710fa202c07b95c10e0903de02a80bd8812168201ac05d26fa00d405e85ad00aa11740298715022102f62e6874f00aa165c02e80b325ee11b411640b78ade139c0a94055806a16e4002825b00aa02dc12f93b327621e9c05e8690816f16bc00284330bd202da05ec4dd071d02de0d9801280ab096c02e937d00ce015405b8b2508f61c1205bc5ad00aa096c01a85b900ba4df4a20806709ee20bc81090770829015612d80350b7201749be80b70b5a017412d80350b724df4033876b00aa090205bcb3900ae288202aca270a0a169a01ac0f70b2e015402e8067006a0f5c33b80b70592346c271403584b603dc2eb840f288216b401a86ff20ee21d443d887d11021f743b993b314520edc121937306d6057c1ef9339247e014a01ac06701ee165c01a85d700ba4df4a208aeb017a155a2ebc05d26fa5104033868681ef096c02a805d26fa510407b8af5146616dc26e879f276103de033944100ba4df412d80f700aa16b483b887d0b5a202c2db84f78ba615d438240f795e22db407b8a2e84b704dc32b405584b60c2c02a805d26fa510427b455795ee15dc1e685fe84b7015402e937d2882096c1cf85b70ed512ce516825f15dd0e7e57d8a3901ef141407b425b8aae28ca02ac05d26fa510402a8afb061601742e685d700aa51045c0806716e601745a78681073e0edc1e68f4280ab015402e84b325ed015602e937d2882019c2e686710166165c3a7868700aa3c9c121830b15d5015612d914d25da0152338d4410b9a1a043a78e0b0ce11a1e1858af08ce316dc3b58b488caf1d8c2fd45ff84860edc7d245a79dea1752244c489223d0bde08082f689ef16dc27b456b80ae304202fc05f1701155e57a8b810b6e097a29bca6b0ed6299220aca1d164a24545788505082909063e38a1c83ef09040fb448987d21222273c65710e90d2e2078243076e4dcc1b5815f06964e02244c11b25f9112e21993ab0a8e07ca20ac5b900ae05642a6435381621c8a126c0eb272902ae2db824c80bb01740fe87bd00ce510402e80ab0f2e0d4c4168881082a068c22544878d0e1acc3b6885c882b20bc810938316d50e3e80e8881071e014a1c6c34317a10d761c687e8862716b424342d983fa1ef42dc8053078615dcad8424d885a0d720cfc59103dd02ae9cc805d833e510402e80ab05b2093408082cd86361ecc9f9424d86161bf20cfc2d901560174a20824d17b22dec2dc819f14e64ebc282830b1839093616c85af0156017408084150b720b34189833b0ed6093220ad44101561a6c16c4313949a14241894409821e04543b1809108da165c28c853687ff3c5c2ab43778b2e07d216cd44101562bcc0338b2300ba04049f987b320424e0a055c37701560b642dc805d020210ac110901d0fd2145c166806729f2292a1bbc2d9015616e402e81010856088480e849085b30b34a2094df05b251041bb8b5d059a28ac1ff850516ae3c0419e8b4087ff02ac2db85af0abe17521bbd441059a0b641a18a2a85b30b3405585af28820b643f587ed0f52202caab93a501a242e40028a330366223402942d9a8820b34033946d066e28ba166c05d033f04dc3b1416f8aae04de0cf816e81af2dcc4c381708157017408080670156035c2dc842b044240743f4813708120cdc9ed83b31439035ea20806715e202ac2e687028157017405585b9020210ac110901d0fd2019c08d80d7026f53e458540d7863e51b40b840ab80ba046c20a405d826e02aca20805d01ae2d5426e85af059908d644287b3105e0e3c2e940d7a88208d4055813700ba035c2d38704849b0c2c53640d78b6e28c49d893af0a0a035c5ba405d826e16bc0559441046a019c02e8b55149a2f245ec85b9082214242ea882f0f52082c06890b9000a06cca2082cd16a9017609b80ab046a09342dc805d2762097c9d78505183a035e633879e80bb29cc2dc843305b220b402e80d685b316bc2ea850314da319c13ac5e90025093609b80ab288208d45bd8dfb146104de0558067161a08d450f824d2af62c345918a1f0d7a11149d18b0104ba15ac1218ea3020e04dc723424da88202ac5798b0d046a2ccc50f81ed8b72015a055c4e70156145ca20823503da5504a9e90bb284a1af413a959b016e56020f6c51728820cdc1a18b5c8157093427385af046a019c2ff80ab14961224aab84dd01a2004c85c8a4f07fe2232055c42b0b5e019c1bb8a3d079e1224804955702be0b640f687830156514408344898b721e9c3d4901d110220bc0f390072b2a19c42e94377a9561af427e8315271a0ddc244843b277d19c62a380128bff093411a867114aa0cb4524833f0bfe28ea338c67106620ce452385ff879e17fa126c235288228ac0338a2f049a3a7c382c4dd00a5139e273823500ce1c243828b0b06562c2422286468e13) (q (ReplayFast.packedGroup 6 0x40849998064848b0184544854d26ca2b3211ac31b0a21089e3de820108021d8c1224111865a305202ec32d15cd00d601a805d02e204440a1c05f1531044601a817101ef137402a403580ba00d407b8143026616b41138441046a16dc21882670f72132c026830b058204446c693b316a504462db87a711021d2435581108583138c2f38a9e84cf16dc2d68a01145e147c3d4882f0616174c2c18a32846b2a0402f8af0844f01743dc84cb29bd056654e893516d504ae3e084ca81ef07f403ec7b90941017e2d685b70cfd017601a805f00ba01f407b80530996124c0888d4b052a45b207bc5ad012a31c418d8a8680fb03dc2dc8035085e30dc3db88890e921aac03e80530223124c87f9417040601e4095407d80fa03de02f85ad00ba03dc18585b92236158207bc133143a0d1c4ff405d80aa132c02e847b02e102562dc823480bb16b402e405f83fa017c28584a10a7e05c4a32824a80bf07f4250900d00aa019c03e94650851017621780f6806b00d404a805d16d2044457d814302662a945b9893509962e145ae845d073e017a0a1c5ad086203da088c5ad16d210c44ad81fd0a161ef40998aa5170a2dcc33a8579082620bc4198e692ada156c81087930d621abc387868d0e7a4f0c3808b81099a1414043884f02860b7434c40f780aa17a4265405d8b6e01742658095006a03dc08884b316a1044602a85091232261c2d78889121a2a0207bc10500bb0254284832f00ba05c204ac0350b6e28e45168dbb1112202c04a8a2f198a044204ac5b7006a28e45168dbb110a1ea423d801309960154500851f0346285201ac03501ee10bc3e08110806b025401a81591376089c2658c01178e0374282845d17f9089e16085af1642142ca328aca82b305642658095006a089c2d7826705f5089e0ac84cb012a142401a85b90baa20bc3d4826705f60154113817085f70cec584426782b20412113c51f04be2aca0acc3e3012900d62d6803480fb30dc3db8889085e4ce201ac095186e1edc44493750d56040c0f9870727ea1ecca9d8159006a15cc74e85c70f7a43fc03e8199840604aa0cbc56300a500d635786b1006a015428584cb0e1e1054810842f03f6104c39e85ed1a660fd2082c1fd0941025604a8a61020a132c02a8a07002605c43de915f03fa296c50d85030ba104162d682c0812b16e4217809514d636ec44487b71016088408087c10026132c633805514ca089c504409588f6132c02a809508ca284a04ac5b9085e36ec44487b704420404265801321fe1ef4a7d916c807f1ef400940038b5a31c4209842f0b7207ec6dd86ad08b223f42fb8885110e222444092e9125a140c2a385450a8240846998199032e112c349868f0da61f9439e810509ca1f5c37d82fb0f021e242ef87f70b92000c231864d0606099c3b2809506c20d7c01f43f58e020fd4364454d80c20cb456a4415882a29aa286c75b270d005600a80548a17403402a44f78d76284c19b8abe89cf117430d44e380aa2a5a26ec47b099501762d6805c83db01540338ab514122b540f68a9a89a316b42d3448f86163032242c34715ed11961a38a3888bf2a3c1858ade885311ec50444158aee54ea207c01f1411102603781bc87bf4534976821087a7046c22243c38d7a1dd408d95a4871f0ec4214857086d70dac23d838f07864d940a9879507a50f0e1b5847b071e15e42da85ad0ba620bc0a9831b07850f4ea328b6a87875194578438f88f60e821b5c06106d64d942d6847b003e153c544436b80c2007c23d82f38f2e2b32165c061003e05c46f9831f156909fe185816684fb24a4543424981ea1a9412491aa849711ec563419f83e207d404c80908293057c0cf40d7882220bc775883880c3018413f805480c301542e6838f01ae4c8c03080d700aa052429d82cb059e00142d7843b02fa4fc413e827b04964ac423283d2859716bc1e140d780aa57240309079029216bc06b85e902221ae44ea84a91809035e03081490b5e52a41e1406180aa01841c785cd264616dc030853b071e05242d781bf0b02035c28185cf105e408417982cb0b5e0dac02a40d78b0216dc29d81490b5e06fc2e9882f20420bcc06b82cb88660b2a06bc1e916f5018603080bdab920152030c38f0b6e05242d785810ba620b406b80bd02e20a7403040d78b0216bc2db85d320ca20ba030c5b70ba620e43f7882d11020f7ca3688ff00c2035a1efc69716f50f4e0f48c04878707a45ba438fabb201521b5c1e925922daa179d05302910b86a7c90372705052602a95d9029108c61e48230829301540a485cd083a1d3c97b80c3089a03d41e983f102a253d4179414980aa4284170879702922bcc2dc8b3300aa10cc2d6841301ea0e3c58c89870bee23f4444836b0a061edc6358660871f046c0a580b3165a140c85886cb19450dae2ba855285c31e5c2d682e0862710342d685b90626142c65142e180aa403459980f524122c64591848521721c4c2fb42d188764e2a010c41b00410abe36286a08537172c22f418382f2060a12dc78f04b908b666182e0844b03b424741dd822a159a0b6c53b02d905560b88bec806b0b5c01a4153837e007a099c35b055d04461ad815481ef0d6c11240e181c20b4206ec5bf0a99036e2d7850c8007037400180da817b14ec008405d8b6a220a02ac05d00aa014c3dd81b280ab) (ReplayFast.packedGroup 6 0x287459583431645017602f88e70d560d04316817715fd00d602e8127006a000c1e9830b0786000a01ac12700ba02ac01a85790b060c2c113851f082216bc6138ba90d123064a818b7c806b049c02e80ab0616089c03080030b6e00d42ba8ae70a061dac14980db15761a3407b8644806b0184096800315c62b7ca548167006a02dc56b94e1157104662ba85790b5e16dc001830b15c60d0c2848ad71962175202ec0ab00ba04642c285770b02132c18586ff223649ac55c4119803615dc02985850231049e00d80ab00ba119c2c2801b0233160422e8a8c8013407400440f781ea41fa074c0030996107410a8c92815716b42db84a680bf1074202921880bb11ec008405783fe10ec167841d20fe100c07d80e906aa048c0c380268037006c2c2805726ca017c00d815301e640348a994590ab5015e02e805f0036054c0018057070e03dc0558b5302320cdc5b5411980be006c0a980ab00ae000c1c38b5301ee047c1998b448157000c00d80570b5a31c4055405780be006c0a980f70b6e0b6402b40f78b5a017c00d815303fa28bc63884a080af2dcc02b900d16a502ae029801583fa1af400a405f80be006a03ec0510245007ea328a308037142c00f807d0b5a006c0f48acc8037142c00f807d000616b400d812d03fa03dc54d84330bd2128204ac1fd092501f63cb85b70a16006c09685ad08f6014c03e82a7270621f440585d309ce006c096847b00a618449c1407d8a16006c096847b00a601f400180ab0a0a0a6456b407d8a16006c096807d201a13da03ec01b025a000c806807d0036142c2db900d012a000c0558509157e424c552930f06662ac207bc41f09a502ae2db84d0812b2b7402b8ab680fb424c0f6405da126000a01fc3cb255900d61898ae28037006c0309365003e0bcc23d8035085a0b8201ad36500c207f4095401b83fa142c00f8429007d00562e390ff024e0462008c05500c2132a001c0ab0022000c0ff87b50926014a008c00300fa07fc2db801b00ba540c01a87bd0022132c6008b1d04be2f0a008c0030b9616dc00a801b00ba00d421c807d002207fc49a8b210a120a242098ca30d1a4f0c00285ab0a320d0457e952302d206d410d403580060174a81801b002a01f400881ff006a286a02ec01b002a01f4001801103fe1ef402e8935012a2c841a18b1880bb2fcc58e842d00b9025600889352952286a00dc00306c6006c11e83a70005006e001801506c601a42db807d002207fc52c842d07621ef400985790ae100562db800300fa004400a80952a0604cc0b8801b01ee092a0b8d44115662b2c12f8a868267000ca81807d2882281a04ac133002a16dc03e80030022025450d8a6114b2074c06d4095802201841078ac30d5609f200ac07d0006005456583630006005403482ae80fb000c04a817100fa04b40ff87bd00a616b433a4171800601f4416888102e1050e27493c308ee050a0b8c12d03fe1ef4a068052823313e42c78317091a16ac1a2851b0ad1035e1dc876880fb000c0ff807d2a0602ac01f407d81ae000c3da807d012a16dc001801103fe128449a8579071e287a03ec00303fe01a403e40d7812a16dc00180111a06025400180d706c6540c2d68605144d035e00181ff0f7a035c2aa80d70006172c04a843100220d6c2bc940d033a17a44438119210a13ec088c479052d035e00180690221025607b80d7025a02542188003002207fc3de86dd08f62a3a07bd4410005035e06b8431000607fca8185ad0f7a09d206bc0d70656025406b80f7000607fc545812b063620bc645828681ef035c0018011025a03da06bc0032952035a095c7bd15b1035e0018011012a04ac21881ff13fe282c06b8c470f7a13220a1c005053504ae21880610256015204ac095026704b4001811183fe1284055c00308f6004204ac09506c6000a04ac0030b5a01a400a81e9141501762d782c4806b24d401f4003806a0184001805d028605c202ec003006a04cc04a85ad00ba02ac1b585790bee2dca02ec0350b5a089c02e80950b6e000c3d5866480bb000c01a813326ca01745b5832d16e60dac055c22716dd017601a80950862104c032805d0d1a15e42ad4095800600d403080951502089c2d6806115420dac552827f0bed025601a8061000616b49b281e91539000e01a8003012a16b40b8862f015502560308245150e16b4096822702222b1c56580b7012a2acc8108766848b01849b28ac306262b2c088c06106d6089c56340ab844e10cc0b88c87163a4d940798bf32172101c1d88bf90b0602aa001c0350266000c08885ad18e216e4113862f063620bc2e98583091d04460308133044e04441b588f109522b42088c5ad085e17a410285ad00c22b9c47e850308bd000e01a8133000604442d68c71048a089c59385ad18e21212122c5ad18e210bc0fe936500ca01746f987bd0d1a454c3518c06822300d400181330b5a31c41a3811116562c9c47e845d0a062c92088c1fd26ca1ef40888c0680bb104c2d681fd26ca03cc03287bd21721a342ad82a90b063062001c0610266000c1b58245082601741138a8e848b01840998a8926ca0b2c566405d8b5a01849b280650d1a1cfc8108cf703ce2b62001c5ad00c20914001805d15262a3c47e845d0a062a3202ec06103fa4d943de805d15b1000e20985ad00c204b400180951526))))) (q (q (q (ReplayFast.packedGroup 6 0x2ca20ebc0031449074e0018b06839f000c5dd41c5800629120dcc003176506de0018a108363000c58f41ab80062ffa0d4c003180506760018bf4830f000c59f4183800630a20bdc00313e105de0018a7682e3000c607416b80062fea0b4c00317b9059e001816315aa305ca32816681bf4e540bd81370b2a037c0d484c703dd059e90d8c14806f10cc2df839d110a1ecc6778037043d058e0018c170b2a000c8608c1682c304740f04159a06603920a9c7511921052e1dc81d681f343c429284eb201603e414d822a80771cd439b803a82770ca41928a72826718a4432412b82763a0a093c00300c62cc46048c1f29522de45fa842f29b503262dd81f90b62124480e8881286e4fcc67793750e22152440680c9090d045e32782d080c7000c0318117264a304c59d83b320a621fc3f790db063e2e0c29d8bfe822f4c940318117024e05bc08c4127885a536a08cc003063e2c7a08bc003085a2ca423a933881ef02cc3404063a64a018c001842d1d3e538c59d4063800610b40df8c1313962f3c594870d0b764ce444288890f521edc07b806316e103de20c85b1085a178c0f940e781624d0a072c03500a603dc07281df03d607948ab8213272a36a41f3913d27020ab42b640e5806a014c0bd858d200a07bc10880e701c903de01a805302f64e542c681b903e206ac1a240e980064442055c0ab01bb000c8a340a9800602a206dc00317ae525c53840b7800608dc60483b7175902ae0018a7114a60c7c52f40a1800629a41d98a70813b000c32c408f9ede050472b405583061c6a01ace25264a000c01a937d1812000c01a8a6929fe01541c3937d000600d43ab8a68806b4df401a407d8e1a10cc9b540359d3e00d2030d52104e60f3c12980c4806b000c02a86ff006a1d4c386816b16f233bc44387710142306c2bd872b0cc640c201ac75900690156992805500c238940aa4061a6fa015403040678006095a030ce2500063024001832b14d10176001875680ab3a7c992937d00062fd453890a128910136001903a806b000c2938a70803711a4433886911021f6c1b687468023046c8c881b703ba152a001c003039e019a004c4ad080208c2001c00300220484001801100120f4c01a801b009a0044004836b046a2dba026c01100120dac030803500060f4c5684009801252a400840098036004401a8003009a16dc0048b7300aa0a4c281830b16d90156346869501ee2d4a004c055009a006c2d78011006a000c63894e10012089c60a4009803616dc20c85af03f20044096803500060be404e868902c60584636800901a220b443a85d30ade160c85c8bca80ab16dc026801b0b5e0044030803500062b5454d843308325384228856f1569013600d80350b6e106402a804d16e62dac06d86d10361015601a801100c22b3456a83131535013600d85af002200d40e28c71044e301a00dc0350036000c02a804d0021015e07a826c80ab006c01a80111656015459180572a062bc202bc01b006a16b40088061151231c41138b2680ab006c01a801100060c4c19c8af1067e2c2c08d820f0b9610fc57f80f5059e1b0427d861908e2052ca0d8117092901361b583d3164d0046001801125c201f404785b700ae179c02e844100aa02dc0268011006a000c055829916d902ae03e808f00ae4ecc3d4805d0882015405b81e70099015e04780ab00fa015c01a830b1796157c63e40b7811e16dc055807d0b5e015c008803518e215e49d881268157023c03e85b700ae015401a8ab50bce45fc1558ace80fb023c20c85af03f216dc02b805d0882015401a800305f2103c52580ab009a0c2c53285830ba6156c416882f0d1a1ea4636862101a200cc0af816109de002423b826700fa32fa055c035011e015420785af0022000c63892e104cd023e02b801100061b1401a801b05f2245458580ab01ba023a055c035003602ac5938a1d0022000c28286bd04f22c92055c0350036004402a8a890b5a000c638808fa5c22bc202bc05d00aa00d4265805701d2023c2ba830b159d015e00d803500ba004400185ad099601545448c710d4a2bc47f8805680bb015400880350b6e02ac02e80b7023204ac01a800317924ec49d985e725c215e43d382c716d504ae28b8337024f0e845a94119959a02f619b8ab4816f02ac02a80b6815700d400d87971645015602a95c900aa017600886a500061734016c7532995004601a85b700ba02ac008802d17a2179c185856a805b004402e80ab0b6e00b42d68035003614246fd85d505262ad441788330d1a1ea44048c6d01a213bc230846d0902160c24d401180ba02ac01680110996046407440ab80ba16dc0168011006a103c535808f14961a54183853680bb16dc01680110b5a00d400d8003143a2cac1208a890a12132c657857915e207fc02e408f899615e4074402d817a00462d68035000600442db80ab083202dc0958127099604642e9855b105e40848178617011e424c0ac834316e500462d68035002207a46054011815604cc20c80110b6a01542d68035000614241a18ca30baa1a34349882f10661ea481088091c5e31b4817815f01a21bdc09b8fb509de301423084770aea00b40478ba10cb62daa099c0ab002216d401a8a6314d6036c281830b14c904ae2db833704be302a093c38d179102de01a840f11aa298a055c0350036) (q (ReplayFast.packedGroup 6 0x88621686be83b30b7418392f50026076451c8d0514260e3c0b1822114e60ecc2e2843d21660634105438f85ba0884539830703b228e47128d0525ea289c5098c4f00250b763a88221a026058c37f822114260ee40ec8a3906c6289c9dd80130afe4db2110c30703b24c6451c41d985ba284c1c781d926fa289a0ecc22103b239d400941d9860e076497a438f85ba284c110830714e6101c2df838f144e0ecc74f86090d3a004c0c687070b8245d21c7c2dd142608841ad80e485bb0b74009819504420d5e1dc820a85bb0c1c2c4915b060d08860b1822114e6066c16e422182c60d5c1108a2686af058c8198a13060e519400985c105eb0efcab487e90a2a162468442dd9c4a289a110c221033629ca110c221054710aca7142218b6210640b182210f5240846368e2f205e1cfc06882dd02be1bdc3468a5524b20bd45308325148d08863d987eb03b20c1c11085bd0545088686d83ad03b20c1c11082a3a5ea014a110c42b043e08842d88419118a56a417187a7053a532453041d98b6210641838751006e004c025871528ca1bdc0ec82a314250ca61f1833f066a0902142c28504820cb41a3430f862e0c8c1b5428586460ce40ce424f86520c8c1074153849e540c3628152849f093c849816a849f540c19682a6841716ec386857f0f0d07a612781e904164494576424f83d215cc142820b15da171490d8b110b76093c386843d216606343c34285850a082c5769093061e55f450c430f84162bb48498b09050a2c3419687b516290a168098b0a849f082c57681e907724c64542420b84162a1499281e883ef05140fb420b84165194588420b841616240f4420b83d251948ad8b1083c74c6c0f44199866a061a0bed093055505e67688e4b286653120a1d51100ce0552091c5c322924304274800521e104762e1914904c256740a185ef0bf104360ff819881a708040698113045e0232069c201069a16ccadd40a1811a0c3c04fc3fd07d6020c34682ef283901560db828906be1bfc06b4039869e4dc40bc8cc308460f82001c0c500c201541de83b30a7610ec1d68003021a0d3c10581f925ca0024248820e800714ec1d68003014207740be82730072124404f4055818a01841d680d300aa0d4c00140c580c2070c15483b3050e3ecc0e182a907660a1c030838f075a095c062836b0672097c08e8639062d04761c7806103860aa41d683b3050e095c062831f06d5031607a85a281430ecc160409f87660a4a030c0610386027c0db83b300ce0a1a04fc061075a0314050800300ba0ecc19b829306560554139843b013e4fc416040c580c2019c1de81c5075a5104155845706be031418f824a818b108412740618606018403380b680c30c0c02e81c305520eb40f18061013f10ec13981a529d24ab43bd8357023a4d9c04f80c480c305640f3830300c2090406a8f01054e10ec139806704fa104415785bf0866072c3d395b5040e16740af878305a21c342bd80070ec20634672877b06ae480c9b3406184e60a1421d80610c1a32dca9b810102461c1c0f982ae83c7070c154830302b2019c13e81e30386510415441e3833a079c18182af2a6643820e1c3bf077209f40e180670605070ea548753077e078c0e182af28ca4ba416886ab0dce1a3404187bc838706fc1c783bf055e0ee413e834f075a06340ca81c319ca0b440ce829d0f4e38bc0d181e683c70efc1578753077209f40df838f05320fec22b81c3033a4ddc35688850f523e3471781e703c653ec03243fb877e0ee4157829904fa115c97486ad03390fd6115819503f10f8e0f6820f0672073a13ac2ad030e0c2c254816284d31d4c37542378d0209a47c1419f8b1a067a119c0e1268604dc263420b877a04340e9416782aa067418b88bb0675058e0b18ad504ea059c5b9820b165608cc60583bf081a08dc60a8369885a237a105c3e31816076613a816716e6353c80180750b6210640b18ad5046e30542bf85c5229200140d781d9075a0da440d87a920424fbc346875f14d64e941058bd101a246aa1b4c27502ce2dcc2e2870d200606340ff85ab0a26511a0ecc27502ce2dcc2e291491822400c0c6816315aa0da43d1950303b229aa1b4c27502ce2dcc80181af0b8a45246088d4f00ea06340b18ad510f64fbc346875f14d60da40ec43e382c62b5411b8c4f182908de0b393bb16e5000e001823687a7000c38c43c3800619f21d3c00307f5098e001826284d3000c13443a1800611aa1cfc00320b10e3e00191dc871b000c551436d800626621b5c00315790d8600188bc86bf000c52f434780062f1219dc00316cd0c5e0018ac88627000c4d9430b800627f2183c00314fd0c0e0018a7085f7000c5f042f380063092170c00317050b660018b3a85a3000c60f42cb800630aa163c00316fd0b160018af88583000c5b842af80062de2156c003170d0aae0018a368553000c56d42a78006306a14cc00318450a4e0018bce8513000c534428780062b4a13fc003182509f60018c0884eb000c60b426d800623da133c00315c9097e0018ae884af000c548425380062b82125c00314a509160018b5a8483000c5eb423d80062f9211ac00312ed08ae0018aae8437000c5db421580062e9a109c0031739083e0018b9283f3000c5a641ed80062eb20f4c0031625079e0018b3083c3000c59b41dd8006) (ReplayFast.packedGroup 6 0x4bbc5ed40d98ea6370a04ac0950362414c43e877301b2131418b40d982ce050c04a81b120a621d44408435079a3c541f380d9067639d4677820d0355036678a83e7079a0364392416784ea02560a180952952059a0a1c143047a02540b3423d828608f419d414386be050ca20831684eb06c40ce842329c5050e0a181b1012a067474f93bb035502561b1833b26fa0c5c13a835f28ca06ac04a83a684eb08649b2816783fa0d6c13a81670f7a06aa13ac35b27320392135c0390682085212fc2932a220daa0aec41d29e23b24311815c84b753840ee4247874e03a211ec1b106260e3a11bc06701d1075e2c685150366183c29c40e9846e08f407482ab03ae004c0cd8e75051108f607482ab03ae08dc009806106061c3434e4237a87a1d4c0eb80e9055608dc1448361071d08de07482ab0336075a106c1ad25cd03a60eb80590606102c03080e904421c343244059a0260a240eb85b120ee21d444083fd281a0162026d0130099073e2d8845907c5070e36282f9092e0a0433b82731d1a3a0431f826b2052211c3ce92531cfe346c74241a9881a105c120418783a60c9c0d84183830609f420581dc8307101c20881e682f30914190833a81d316ec02c40db84fa0cdc149406581d2036a02cd3bb0025013e160836303b900e611b803902c6019414c8407009e0ab40bc805904bd05e60bc9399030d05e602782ad00ca0a64215803929c6058a032c0390139013e027944104bd013e03294a903b24eec0274065a95207641b1805c8073019c0ec806502f2061c01c81ce82f3404c14c834f00ca0834156842b0386060c0bc825f0b7e50dc9f98cef0e920634383845b060206a2106c06703b205b40e7c1c304bd05e6442888102f1060e3d9901d02f333a424884210479016614c842b076201941f786c70351013e0df818700ca019c0b1816502f2073c123804f03060834033805883070ee40b1404f848e05e40c3806702c601941dc80870306019c0b1816508e63b4402780491e763c4c74180d51879083602e80870306019c0b181650596096c44287a90419096e2dd940d051606a2123c06702c60ee40c3806702c605940df82cb00ca3b44725804322963bb40ca847d055908360b184110f4a081a0bcc18700ce058c0b2812d037e019414083b5010a05e2032c065087a083402e8c9f03b10196106829906160ab412381d900ca097c1e481632732018c0c3853f095101961068299048e076420682ad075a3694ab487eb2042070c0328274848f0174106c3cd041a097a11bc3a703b101960b186ff219a1a3403241c3841a0a64206805d0eb2070c7a683c7046e091c1568da527b60b2c30e87e8848f4eec1658c4f05b9083610681630e9e3452106c74f086a4244a88818683c709cc1e5843b01864a7c1f4933d0e9d057662e88e6823743042c9921b2322046c039887924a220a208dc11b220d04860678da3045e099401341078be62382054c2472391004605480110236170c8c890c1240e13ea054c0a904ba404c0ee80110e0e04841608cef110a40849f7868d110e1dc40ae8215020e4f0c0b8866d0e62161c0b782868153048412e820d02ba041c80984130f1e078c16280a90dfe414c43d87dd06de05940b7838c83c7404c106815d0f1e096c209825d020e00443838cef110a221c81087710506078c0e982430dfe3c6439d872f0e5a12e434693c303c10a0e00887071ce50976319820da02602720aec3cb086e111c1f4895c820f10dc1d6844707d225740b7901300af015c1dc83b70455015e10a83c1050d0046008805681df199c3348ba280af046c02b40bf9e720a0c7934057820e0f2c02b825d061210fc1c8830d079a16c420c814d029e0344077822f017e14640ae815f041a1ebc43f82e6861308141e583cd202610ec1cb831110da0c541f4865125fe1b8486b846484bb404c1e683cb0e9e4c8c102844b08ce097479383a12a220cd4149428f866a0daa02bc0570023041c1e683cb02360044860910723220ecc921420b801e02fa0ccc24722d1015e02b819908764e6c2264199820e015c32e83cb03a6066499781e880af015c362874e80af015c9b2818680af041c02b818d18fe0f341058257058a0654184420b831a0e8a02bc107051e015c080820b06960e8e18686348697053c03786348417041c1e683ad2026095c0ee820b061318dc16c428f879a0eb48098dbd051e0b6412b820b03b9015e08383cb079a0eb48098309061a18d412b81d303ba0b1437f820b043a0b643d987db2042433434680570ebe0d2c0f4430d84f6044c21f4309872e1dd2083c48901860c24228843b1fca404c88f83e707d60fb420e83a3074a09cc1868651019e117c230878d08ca041c233842905260cd40b14429876a3c4c76882430851119e1b5833504bd041e32886e1029e0534020823909c2041a232c1d3042a54441154461847e1dfc263814688bf0534117815b1b55114621d933a86130c2490a444b841e08ac0e982152942073a21fc43b0e9510a60b281e8884710b4218819c882b094c0b883b1054d103e37f817088030554195827c87fb424c1af41a1aa06424c0d0828487f70f1c6a943af850e0ebc11543e38d5a4ddc9749311098622121f0c15315c50ece03984cf24a106461ce8190871f39d42544307903e240a16ec1d908821d448aa8069030d))) (q (ReplayFast.packedGroup 6 0x42e02c8a9f01be024c05484c516da10d41e2906306462d5a06fc10b0f5e21fc3d3888101f2037c0978121012602a49f7868d205e00143a68b6d170241045ab851d09d213b409a9321028504d620d8437059e40f4a56813505de0f441888223220d050e2e1874d17022d8c98b88ab281a1ab42f88b7d0e8a16241e28826825f037c08581211a2a2db2090c12102161e9c80e87a901f2024c0548897006e114c60640df81f217142f080f9243603e43d381210e9a037c3869003031a15fc40c85bb0aa2144c00285c503fe16aa090c10b0f5e21fc07c8059012602a456781210b8a177481793ef0dee1a340a18e6a824301643d380f9124a2a7a085c7af10fe024c82980a881f301641298093015254440b880f90f52408427a40f980b2094c04980a92a22098c0b884532a060b1a02cc059298d037e0298153184d016606f805927760b1c0bd80930152066c1c7817080b3037c17980df01f20b1ca1d95c902d2024c054840f24d6042c02c40f9812602a40cd8e7502e1037e04980a90e9a4c6499480df025a004407c8bf913d62df40e78c2681f34c5c99c80e7910a024c18d80a881bf4ca498c874d079a10d404980a900a61c34003810720e2031c5198b811bf62d5c84a8b490cd248645c08b6310823df2063c1670127024c0638f9d03fa14a2063c09326ca05dc06f803906c60b1c9fa816b261e031a06fc09326ca05dc06f816b064237cc0b440df8126037c1b1930f058d037e049937d01264d940bb81b904a60214060806704c640341ef8e47048605a2063c177068206e2049c009018e2dd404980df183251949cc8ad681bf024caa183ed0a19031e034809380120a9c002812f16ea056456b9465032d00ce06080851ca900260198009066e024c1958bc08127024c0048033066e424c5ab4093812600cc1958009066e2f02049c0930012039c5ef86bd0066103419e82a1171d024e19b8033818e05bc0498a3306ea00cc0544093818e0024527816f06fe0c7c52d4033818e28cc0c780c7081a05bc1ad80e501f22832004c009201a02a2004c0c7085a05bc06f803301260014004833d06560b6c5558231173100ce06f803300120cf45d140df807a00cc004816f01be1404195903517d24c64a9a8b6c81bf031c216816f01271fa43f5888101bd00f61e381728067031c216803d02b200ca01ec03d2a5602a404980e7024237cc5c04121880e031c07c816e812700240738ae3070e0cac562403d818e191c00280fd02dd0026063816f081a00240498a0d175202a421280f9007a28ca07cc42d0bfa1fa444083b10b7e22ec67786b70c11024e004842d214200cea7180a8801305bc0638a65006640cc05480e703b2110498c83c9146605cc00495508067031c53288b5141a03e40498a331c4a0efc01980a8812705bc0498191015103e6063840d047a014a073c33f018e039c1a18a4081cf03e407340fd8b8a07fc84340e78152039c063816f068641ec1bf8a3281cf031c07e87a70fd221d41a1833921b6293c1d68c6d1c5e40bc068836701cd03f6492816e81f30014063816f068603f407c8a3281fb0814002816f0b86249407e87e90241039e2d18a64818f031c90d816e818f039c063819303022ec4a328aaa8327064ca548b7c832710340c9823d153d06062df80e702de10340c095690dea08843f4870d203a072c75d830117f1039e0b780e72652031c98c8b4929b20c641e7859503ed039e0b7921b018e07845d880e707fe2f6c18f8bf883c3031c2df842d26723a7c386888903e61edc080821f29b206345d183510bf505be0b7826303e23a7c0f041f182de098c220817700ce07c40728253085a17f43f48881203a105416390e1286e4fcc9ba8cef02d6063408086ab0e0e514c0dc80c1010a0f6472541f1885a02a40b794e304c505be0f8820902de05aa104c209063e05a2104c23303e352a4129840d058e089c8fd82f283c34eec1794193881a10b4220933911161fbc0c98443018a01fc81a4193885a4ce444587ef110a40843d488810a7e031c05482db27de536c555868d159e02a42d8840d085a110c2488209075a2ae40af855c831f389453240f9a24a170c0fe80f8828708ec29784ee81bf0e7499c8052818f0ef4140844103c2014c17989eb29522df401980a902864bbc71280df181a0f7c1ec906e8067103421684430fd222049ba85bf203a3aec30487eb20421ea471785b127de40bca718c6d0c2e1be4019869d07aa064c0c780c70e161a141be41e18e1a16ec1de840d0441060681a8fb302cf0dd4054415782ae0eec1da827c82af07b41d882148153055c59680a920262c92054c1e101522bd40b393191519059e0ab8b2d03c202a457a9003031a059c1ab8b348153059c59a8157165a0784ae194650e1a222454687b7079a50dc003818d0b2a07d40f883a903022c9405486ff1eee15147b0416783c2162486081e082af055c510820d02ce2bd41958b1b2a6a0cf4581416782ce2ce4106815714424fac1958b1a82cf055c0b3420d82ae288419b81e882af083459a8157060a2a3211ec5bb0e1a0efc110420d83c24eec57a85c102ae0bd4546415783c24ca40f0931915ea16fc2068b350e1a07cc1108101077a536458141218d8a0cb4ab4833f06722f045c78b0f20720eb4aa1938702420f9c0ab8ce482cf0d0c5104143966a) (q (ReplayFast.packedGroup 6 0x424c1cf812d147a03943528ff1041203f40294209873e17140968a3d01ca14fc35281ff0dc905e611293f282df0824190806502f205bc98782090642019421a905f01290826032843520be51049be95c906da091411181e882df0194096807b02de4df40bc95c90412090c19994c30429090e03d836d04470e3c149420983d20ccc0e94179825a01ec03295c92882091419d82c1066610dc0fc83d71fca530c162416f80ca5724a2082f902f20c8487087b304460c8403290212b9204b403d90530525019602e812d00c201941e794ae80cb04b403d816f2882090c032812d00f605bc1044035806a014a0f8cf6903e23d42123ce4b02823cfa121c33d03f2085415181d281cb04b429a80e4841304b403d827d03ce414c43e87730d4a31b4068892f05e1000695f80010411082e30987ff211a082a11dd2ef00a908963d9901d235a1fa434f4023869e1084add82cf044a496421d802305d907267258f4103923bb2118c00f2b3614b2114c089010e08aa0f5c0db009d01de86091551b561d3403b80de83cb4ce416841df818a3d320ebc20f067207b20bbc419082e07a20b4c5c300a9052e99c83db0e7904ee0b981d8814b02940f590c081cb03940a58a3f027629620a5c14b065e2e5a072cbaf02960762052d441075a077c1e483cd014a02cc0bb805501ca0cf413e40e587920f3405280b301ca05a40f382af03ae39d402941d783be1b6a0b4c3c9079a029405980e5075a077c0c1816882ef03940c181ed02d31b6c1b48052814b0f2405281e503ad02961e680a500a60f2407281eb036e05a40f681770e1a3dd40038199820e3bf20b4c183075a0da2052c3cd03d607941d68099033202940f68051277607e40b4822903a506661e683c903d60794052875302ee3e0c0cc902282d3436c3f5851502d102961e48099014a0f340f28137069208a4031827d05a20abc73a81e6845303ac1084223a6fa07a2106c4970cdd082e24b84628413125c23f4009896a00220f8c4b700110226044800883c3161c00441cb8a0e00220e2c4b1001106e62578008836f15ec004419b895600220c9c4a5001106462518008831f127c0044181893a00220bec499001105ee25e800882ef19b400441738cce0022064c339019101ae325806a80cb04b403240ed81da099209dc327027505c60a2879a82671954099416f825a03920b5c41905c505a62d886d4819710ec065410d821a08a2035c06b090609c20b3c5932476526a0acc0170ef9055e007914a82ab0b041c68b8b0589025604a815482a70f0c1a38325041d021e043800882970cf41a0832717ed029e053809b004d050e037820a825f135c09741359e861b643678fd4825f0aec340412181324472085c23300a90416a8880da81df1a94074c1ff27761efa06dc06701d203bc06d810b02aa10cc082410b886203a206dc0e901b610c4033815503c609aa077c067052603a40778dfb007103be219843105824b840aa40e981b6019c07482c1087210642d880ef02aa042c01c93bb0b9609fc9f688850f524084636873f01a21a349e184ef000a11dc14d90248217019c085829301d20b049dd827f0d863eaa085c06701d20b0470087a711024eec99c827e81df019c07482c101b603bc20e906b110a4eec287827f0d565222082d3eb058103be03382931bf600e407492e1058103a606d8067040a03a4077815504b60a4c70087a7203a32cc9f9827f02021112077c5bf00ce4a143d987a918da38040688c57052503a6102812d048d036e033827d067a085406d80e90a6603ba07cc7bd04fd03be033840081d3019c13e83430071004e38680128117022c00440e782ae0ebc15440c78dea079a054c1dd1d3e079a04ec2931d3e0902049c4df07ba002203dc06700ab015471280e880b316ec386857f26d5015602c8303051203a407281b70762101c02a807b002636940be407b834603a202ac0e901ca015202cc0e9023e01641af807b04960c740e2407b80b203a4ae4805580aa041202cc059007203a403d8387049501ee074811f038a10d414486ff08264df40db83630556107c8418f9d0092057c00d807b00a61f644408cef26ea1c1c355912b0e2e17ac1fb827b0de501f62de807c80b31b1404e4033823e07e412280330676097419982aa8067091418e81f88013002401982a7218200cc00480c717a60a9c2c48c190b2a2b5c049805914da02a48bf800528ca1a345ba916d0b8a0e1206fc52109d1031e0198009054e162460c859515ae031c602800528ca2dd40ff80e7267240fc83c40c7801200cc15380930152031c2b985950b122b5c60c85bb0e1a052c0c6819512262dd200dc3b90afe1c342dd801a80b300cc00482a700b22b5c2ca80c7801200cc86082a680b300cc00494a916ea089ca328c18806703e406385c501be024c05485dd1c5e057c019800503fe148c73540338242042c06380f91952037c02c809301522b3c0b18a651c022f2c0668681174603bc0194121812602a406f8e2f01f2031c2e285dd0ae632a402c81650dfe2b8c1f09053141a37ec43d8ab90ee210742f2929f1555042ea8180c78216031c07c410b80b22a7c06f8093015213145b680f902162e043a68d148217016454f80df012602a42628b6d083631b406880f902162d8c21b811b146637ec5ab94ad059e41fcadd837105d9) (ReplayFast.packedGroup 6 0x108c3a9813d00d204d401581a1007200bc01582d11716034c13f402f818a4ce401788850cc640849f7868d0dd504f6a818069026a031401582a911ba099a09ad09302da049a094c42727bd048e07d9220823b015406082291c95017e02f802a82370ca401c411182223d4208cc559242d0446728818f1eb5041e72681931e9d03ee313862309d103b672681b91ca903860e28f5481b710ec43c93792271035e0cd8e50819307c472840099eb23dec0048e5a80df01bc0648f5502fa3d7a064c1b903223d3a01ecd15005600f4142405182a60674120831d03d9008e03d8441040a008c028802705f218e406b833103f2032410d40d7885a1034220824505f60d740018442804f00ac01180d300a210b420580d7048a0d1c3668cf71c5e31b4817815f01a21bdc1a3807b053a054c3f483c70cd6110c1c5838907ca009c06281a705ee1dfa06bc02b063e06ac064833a80a301ec069842d005601442058339092200e406b87eb08860eb419880db0c7253240fc405180f600ac2d880d30046102c12280e10f4e1fa443a8e2f18da1404817873f02be03441d686f70d1a01441c4838b268e0f940138039050a13c422b8606804f4d2c9c98153014e09543a0802681c3091480e888103b5036e2e38491063e130419d40d78b62122a011c02d0045034ea54807a805b52a402a80ef00b9008e01180d3005a015407a814d02020b34015402d80460174352832b005a0252069c42d02aa08cc0328054804700ac069807b007a035c07a80230675035e015803d064a07e2069c02b00f603d40a6810102f1031e19d831f048902a69f7868d026e1d7a02fc16501b500ae02f81e9015200ac0f380c707ca0fc421d81b1065a4c7401c40c78152017c0f482330056035c06386ef01c203b401382c503ce103407d80a900be07a406981dd02ea0fea07dc3550472014406285bf27b608843f48707203a187497283ab27e620fc37840c780be07a405482330056035c162825703ce10340e983bb0b7e55a46d280c70fd20b64355901d25ae180c9f9861f0361035ea5480a98056015403380d7058a4eec05482d881af00ac02a805f03d2079c19581b12a6a0cf40e9405f8056079c02f90930231017e015805f03ba079c162831f066206c422b81d280bf035c02f80390f6a035c16b82c501be034a06bc02b03ce0cdc02a40d386b600ac0f382d900c622ec12b405f80560ce40f3402b8056017c06981b10022024a069c0d701a607a206bc41d0056017c21a893e81a700ac02f8323007100ae01581d3013e00449dd901303620b640ee83b70dfe034c39482570ae606dc1e681a5121d034e37f8768813f015401581d30682061c97080388057510412b93bb05b20f2c04f81b1025233841399017248232240da81af062a1c1c0ee82d5004e1aac01585bb0cc61d0c443857f077255ca04fc3cb013e540c049409fa882095c9dd82d9086a15fc83193bb05b210c499c8887210a221481085cb03fe05dc372817f0d1a47f4088873e80bf10d4162805f002206c406981e902ee404c0ee809f07964a7c1f386ef01ae21d480e8881281a4dd4975946f05b1035e37f873b0d1a089c27682d90f0a035c12b40d3819a017c809878e81970784399405f858a0154069841d2b92095c94f81d3010a061c20e929f086a111cae493f101960e641c888931872017a069c1e900aa034c19081b081a7034c1a687bd05b1037e113834d0f79034e38682c50866004411b81dd08261bfc99c8885110e40843b880d2813f0c740e9407581b60772037cf5b1ea206047b4403786d60c741998037062d00fe03a806f00ea00fc133807b050e027c1c680df1be639d412b40df80ea024a04fc07500aa00fc0ff85cb074e1a94372403f80ea00fc037d36504ae540c1c682671cea404c143403f80ea0dac133803f0e1a105c037838d2b86221444390210ee2027c18b80d30dfe01ec14340d38e761a349e1920f036e4e2204fc07500aa01de190836a80df0d8c97080e904ae0c5c3468382807f01d4133806f234601541c6801921024fd40808317007e082203ad15500ea170c8a4800500ee080404187630d1a053c88380730ebd01de08d85c30b5601dc28c876280eb014c3a6806f0032150c386807503e633bc0808885063627fc9fa8a87007e0d0454140758b76400c3a680190a862a0450089551bf6220454b93391042107430086ab0516115492188e702ba2a5454d80d3080a0edc09a406f803201bc04f807500220c3a04fc06f01270e9c02a4075883a068407a8151253e42e40a1406f80de170c2d4406f8b8601bc03a85432292037c86085c3012613b4275868d010643c2049d013086a08c420e929f088e1a041c9809321e252fc04f409389d2024c1728d630805037e21a91550b8643040ff8d4f035e424c09e8dab21e2037c27580fb052a0472037c07500de041c0508dab02b606f421a9125027a135402084ea820f01bc05d94231b5901d6a818107000a01d4091840880eb053c0a88075045e048e2e182011955041e2a195032026055c0b340378022015200cc0190ea2088a00cc0390a86062401b8ae700721c340ff85c51a9e400c8a4800710ae001408381230032098201bc03727762a9201bc0390a8600dc5494223a2aa00e20c4caa506ea2a4a0b0c18902c10826147822a81fb0cec19381f881cb)))) (q (q (ReplayFast.packedGroup 6 0x53c0808113015221d443e901d11021dcc10e81e5004a06340a48008803b00b4157843300020154059809907360072013c0012412015200ec0a920d20792006c00100aa009c006801d02a100360118003005a0abc21980010352015401585b1001a0b4409381e500960f2444286f720424c9c09b80290151009e0118003005a0abc00081a900aa009c01585b1001a0b44093804b07921bdc99381370f0a00a61f295470bf50036000800d00a9009e00080f300a9008e0058003005a008c15782a90ea651949e88d4b225a0b42011d0130002008c12480548047002c00182a90006000413e9511047600aa001c4410ea6000c37486eb0d561a3401180c5081a10b422186f50fd6166c93f40238046005600e80148047009c0008055005a00ac0118062804f000402a800300121644059952c803b000402a8099026e093200ac00100aa05440a78137022a03aa001c01d002a1104206802d004e0b8474f836926ba0b041d680030066221401591ad018d009e00e80150882000402a8029000600cc013806280670eb40008055045a0d4c05b40298b7e110420680010ea610b402a84430dea1fa4355901d0dce4fcc346810104de1e2c015401d802a11042068001085a015406284430fd24074440801d27e64dd408086ab2aba13f200ec40d005a0e3411e82e0802f403408d40158002089c02a400d87e60022005c10b000305bc0338001002a01d4a88802a800300049be80151c4a0e9c000841f003604b4006811f00ae002c02985bf032a44ac7ce815f030a3efc2fa842f0129002e06f8015001a38941d38001003604b408f838700ae02540818431002e3e740af852b03aa002c0ca8052802f00340008e25074e0e1c04a8103023e006c1b1812d003a503c00b8e56803b3ad400bc3270dfe0852006c3a700020d8c019811f070e03f2005d08300b606ec7ce4001805200740058001001a01041bd4001874e04b400e8035000200a4024800b057a09a400b804f0dbe3ae408480aa809f0e9c01a800100520af43a986e8809317d435e912b07d204c200bc3a7006a002c00e81012176016c9d480dc8017012401a802900020ac40328067002a0e9c00b800b014601b42fa85a50b323cb417e80948093068c00e40438b8e0e02000c12d00c2036400e8065002a00040f08f410b3214fc0cb4001806a0a04014812d00ca005403083a70d8a19dc7a1804300a615fc7a084cf09aa3cf479d863d0416184c106907d0001010e1d380350cee04b403380610b161a0c38e86db0aca44f426d4035805a04b40308065002a00a403383d9023a00d4157833d03f100d60969433008600d40294043825a14fc28a858b27f602e4a2a862b00e63a9c7948f3d020601aa014c12d00ca019c030802907b2091a014c065002a00a404387531cb500a6a12812d00ce0e9c33b95490052228413483a680530b24161839504e609dc1cb810c803b0124a12804900ca019c01483a7002a00b4096805f009e0f64021818b003a4ffc35e952119710126032806700520e9c00a802d025a017c02783d90086062c00e914b02b200ac8e0804927fe1b6c35e952100a603fc04e80d5038501261d38065002a00b4096805f009e019c1ec8029008605648e090bb06ca4832021c12d0086021c72295d51d3604e476a4043825a19dc76a81411c8a028c09f81391cf23a6c0b8912f0d4a483a014c06500ce013c1ec801500be010c01480af1daa05047224029825a019400a8067009e0f64021802900160a0402f80871c8a0adc15e9423008e3b3476c8e791da618549f392e28087010c0249548809f019400a805f025a0184768804f0092010c095404f80ca019c096802d00c2005402f8ed102b2060c8a58eed009e1b6c0298195047a0aba027c12d010e31ca01ac409032a3bb200ac015071a01a41548035066e0daa01ac3a7002a03bc1c64015806a00fc1368067050e0e3c01583a7002a37cc03b8316806b0aa41958317025a01ec3a9806100fa55a41ec84bf0fd1006e00d841f01220d64841401b825a068c01a803f00a6013c00d857f1de5013e00d8543025a068c01a803f010a014c0408363031a071c1fa83cb0391006e2a1812d034600d401f805306c608140478093038206540338245009e105c00d40938a8604b40d18035007e0214029811f1c4a0d5c10a408f819a04b42a181a3006a00fc0428e25042a1bfc040841f201614c404740918102509202ecb450826006e37f801a80130024049805d0122027c06780d2813f002404980a500ba02440588099035a0a7c1f8809f01a701740d6819e814b017404883f706aa131c04fc0e32695024e21a800900ba111c1f681b281230184a5740098b1a024c0d680050a2a0b7c2e381ef0122080c8a28008812706b40fa83cd0ea501f60308f4c80bb0f3c052405981f641c201bc3b90dfe15fc0b4807d00b20d5c0948a3080670d8c019402f81e21094237859f1896085a016c09301d200bc0168363013e0154346805d01a6510408280370455041602f8cd681a700bc0168363013e015416b95c9020a034a02ec02f00aa0174a2080d3005a0d8c04f821900f6544409a4093805e024a09ac1eb05265724069c36b0d4a0e9a034d3bb007d01760178055064201ec01681e3012900b6034802f00aa017401694f701b901a601780e500a900be9dd90932a06) (q (ReplayFast.packedGroup 6 0x1dc02540178022000404d801680ff0004008404b8402023411780a0806b012c01a404180b60034020407d83fe451203dc003008501de08a803280eb16c420c85bd03f61c342198e752b8607cc44288890f5234cc3db816b043d01ae013802c80cb00a4008405780ca015a02dc05b022101a6004812300690196032819302f63d7a020c0c9008203b202bcf5b01ae3da200ec01d00ad017e039805500af508c2754045818201cc92e8879008900c602b8e5080270d3c43c9379285d000602f80290006002c0188001000e004c04380890e1a2ab2000c031000200a4005805f0182000c0cc8041819205ec0704031801600a402f80c10002393401886811caa06e406440318052002c02f80c1000200ae61c8e4d0052000c0058e5100b606e472a8291006204640bf40018016002400285210052017c060800300a601a4012802b00a2010461c800080830104035808915062aa42d8935d191e039454a406b940627fc505840b077a0da2020c08b010e0102034c05f0052002c034806b0276021c04486b5003101ae290800b000a1a0469b800080d30024015805f0016001401480c100cf30e487840659caa0644727405f809e017c27d800b000a0182031c70d15b101863b1804d8402013202fc00b000a00a402f87630402012202fc14f029a01cc31d405b820e05f40e28e4e80b301cc94e925080af3b540e68f3e80ab01cc00b405183fa16aa027c02b0011013628c8000801b194c006404b8c9e0032024c51923b500de01b8a628083285c6278a3e807f1494108400f801e434a000cdab000100f603f800080731bb4000403584c20002019d107000100c69218000805f486c000402da2920002015c5db000100a62ca8000804f170c00040258e9a0002011c5e1000100862ee8000802f000400290c1002e13ac00e814524a2490a00ec00109d6051488340178002170c00a910707f243c200ac0010b8601cc05690f080234304000400b8b260002004d1550001000e2c480018002000c01c874f0d4d0006005800900020acc00a400b80120004159800b00390006001874f001219540018ec30266005c1468017000600e41278021000201540088094802f002c00180170046039c3ac8f4c8047005c0048655000619ec312811a802f008c00b8003001219540998ec31bfe046a011c00307a5005e1ec800b80121954001800d001609cc0e8400d81f619e2005c0250012195400583cd001a48f41bb400d8002015400583cd0ede1de42cb81f68017000c01c800b05090026004800d002e008c0018681002a04bc26c844f252a14f200bc00300460034314801721be52541e9400d8046005c806802700061d5405f800c804f005c001843512d9008e00482bb0002015405a80b1057a03ec00b8003007219e402c864f0e9e009c90a860b007a025401980c30189005e001874f0046005c013c0090006000402a80fb057a02d433c8059022d005e00b800302350096001800100aa02c407b40238052005e001804c801b00ac0018039005a075c006953103f100360018039005a00040fc8235039e084a004c00100aa00949b28025001a008c00480170056009c0018039049e0c8c1e883d704bd009e10983d101290096004800300720a1400bc00126860152004c023001a000402a802700120ae400b8cbb26ad005e0118017075a000402a8011005a09140d4886b0481005e011800d004e000c01c8695005e3e22004c02d001a07e40118027000600c49ba8885204200bc00493ef0056197400b4009800201540048024805f000c3a74027800600b400080550d1a188c01381f900624dd4442902127de00ac0178dcf002e231c3459384806300043188054804f188c0018027118e00d43544027859e00044ae80548047000402a8023004e0afc04b8031007e0bac1748251028e190c1aa889c807f000ca30948d006b1a2c0984031802a008c1bc800300021d5402a802700624d2404a803304660312019cfdb05fe3f22018c0150053000c1428038804f008c0008055004e31340a840278046188c0068003007200540eb80010d1a000c02a8027005623bc068864107a5009e001800100aa373c169860a804b0004001803900aa1a54224820e8047000c00a8759000600e47c486d71ee50076001875903bd00560018258801b000c3a780308013054407a91368007000c8098003000201549b2802b00121a34041802d27de21d480e801d001a0a1c160889701f1003600e80090d1a000c000805526ca00ac9f7887d0ee6020c3de84c5007d0026004802b001a10440018015003a00fc0b284ed01a2081c3d7887f20a5007600184350002015400883cd0242111c1f3801d021e04dc279401da9b2053411f829e802b008c06f400d8002000c02a800d0dde00b4160800100aa13b4113878504fe519401f400d8002000c02a8011012a008c149831d04290026000800326ca0152001c003000201543a98009018a0aa4006801510ce21d40798fb304fa1bfc866868d0dd647d433180ca802b1d4c001802d055e22049ba86ab0dce1ba4331868d0866079400680090552031413c81e1002a389413e40158dfe4bc4866400d8006002415480c5004600043a9802d055e015401595111e9a519413e83c705a215f402840098006003400a802b003a00042d8802d055e10cc02a802701a2) (ReplayFast.packedGroup 5 0x91c00a404380924832020c0492ba900fe0e58014807b021c00a403b8092010a01cc04900a500de0248372806b52d400a402faa920052016c049017500ae0428014804b001c0b14021800e1d4200ac0110016001c0138049000a0764011800d002a008487840158006005400b4023800e00d401d402182e634da00fc2b30095005e0038040802b00a402f4013809201cca114007804e007c0038013005a021c01b4013804e01240168005004600540328007004215cc0018e25005e014c00b8acd153a0a9438a4007804e012400a802300ca004c0168a8b0042000c029801700c601d40128007153a215c23e4013804e012400a802300260084016800300a6005c3869465000e00ac5794013804e008402480272a22000c029802d002e007c043801500461c34a32800700262dac015c47d10ae0092009c027000600b4009802a805f009c0fe843d285211f40d78345007d004e013834f00fe0f1c01680210006005c40383e50026009200ac027005a00bc0108003002900de013802d0042000c002802b004e1484028402f8092009c010800300a600bc00f8065006e00e48068e9f017900e674f8a88806f009c01680210006005c0328025005e007c03f83c71c4a0d3c06d832b150d00be017804900a612ec9ae4015804e005c0128005003e021c015801500cd00ae00b802500ca017c0154025804e34a43e24023804e008a00fc02700920094032807f007200dc010800300a6007c18289ff00ea280200fc049003e282a01bc027009201fc01c8065004200f450580031c4a00dc029403d804e01240328025004210b42b9802f00a64ce44428887204242140168e25002e0a5c83b8a0914f228ba012c027009201fc01c93bb087a42cc0c680531efe01940128a0b006e15fc1e3803d143e16c401680171206206c8429021110e052ca0686f702c22962012c02700924eec029843d21660634010802d0ae6005c183935c80470094011404980d60122025cfed2b7d012603f8049000a012c02680a6809701240028011009e009c101810f00b213fa024c04f029e01e40a8800500960124117404f80aa00d4027806e80ab013c037804f00121b8c278800900aa013c02d4055828a567a027c027000a013c02a80770b5501562908010809f0044001805500c2053a01dc06f009e001429085ab1a5234dc0c88d2c802f00ec00b847900ca009c27d806d2baa0076023801c807711e4034847900ad005e23c803b002e015a01dc083010200ec0c78f508077020c00b8c510022000407d86730076013c00486e30709020e0408017032605f472640818022000407d86730076013c23c90f100ef))) (q (ReplayFast.packedGroup 3 0x17401580011ca5003e0df800f00860034017400f800e00240028435007215fc0af800d03fa005420f811f28ee111c02e80011cc6197c62a801f006900160358005001e005c006c06b037e004c022800d00fe00241e5801b236a06fc03f8071056a00b4023806e802706fc0358012801300840044007806601ac01f817300223da40038022806700cc03280188067000ca328038800706fc22e81e1007a000c01d8e52804f05cc01f8f68803b001c0344013803a00dc009401d8066049400e80408027004c275400f804e01f2006c049001d001e003800c808b012403d401b8092011200ac01b0029006600380188097) (q (ReplayFast.packedGroup 1 0x60049013001200041e5807e8003000400685d9001600c401f80250772012a000c00120260022000c003000e00e42bf8009000a057c006800f019a) (ReplayFast.packedGroup 0 0x3580110002007401480270031)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39999 : (runProg 6 (evenMask 217) (s39999,get4 s39999 0) p39999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s39999 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R Z7801 u104 104),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4734,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),Z5573,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2515 113),(R Z6602 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z141,Z3880,Z141,Z141⟩,⟨Z989,Z4904,Z989,Z989⟩,⟨Z1789,Z6058,Z1789,Z1789⟩,⟨(R Z2679 u124 124),(R (R Z6933 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z300,Z4108,Z300,Z300⟩,⟨(R u24 Z1158 24),Z5077,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6242,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u62 Z2964 62),Z7311,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u106 Z501 106),Z4314,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1352,Z5273,Z1352,Z1352⟩,⟨(R u60 Z2259 60),Z6414,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3359,(R (R Z7477 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z748 u16 16),Z4758,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1531 93),Z5739,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2532 49),Z6648,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z176,Z3988,Z176,Z176⟩,⟨Z1005,Z4931,Z1005,Z1005⟩,⟨Z1823,Z6092,Z1823,Z1823⟩,⟨(R u102 Z2772 102),Z7054,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u103 Z342 103),Z4150,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1204 24),Z5111,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u106 Z2164 106),(R (R Z6308 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z3062 60),(R (R Z7407 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z542,Z4354,Z542,Z542⟩,⟨(R u91 Z1407 91),Z5341,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2318 109),(R Z6448 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3433,(R Z7500 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3771,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z883,Z4789,Z883,Z883⟩,⟨Z1606,Z5978,Z1606,Z1606⟩,⟨(R u49 Z2586 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z192,Z4031,Z192,Z192⟩,⟨(R Z1037 u88 88),Z4966,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1840,Z6144,Z1840,Z1840⟩,⟨(R u103 Z2832 103),Z7086,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u24 Z372 24),Z4198,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1220 24),Z5193,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2193,(R (R Z6336 u16 16) u80 80),Z2193,Z2193⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7437 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z567,Z4427,Z567,Z567⟩,⟨(R u60 Z1433 60),Z5421,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2409 109),(R Z6530 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3495,Z7552,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3827,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z933,Z4822,Z933,Z933⟩,⟨Z1712,Z6018,Z1712,Z1712⟩,⟨(R u113 Z2617 113),(R Z6805 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z276,Z4068,Z276,Z276⟩,⟨Z1127,Z5016,Z1127,Z1127⟩,⟨(R Z1869 u104 104),Z6182,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2871,(R (R Z7200 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z460,Z4254,Z460,Z460⟩,⟨Z1317,Z5224,Z1317,Z1317⟩,⟨Z2230,Z6376,Z2230,Z2230⟩,⟨Z3320,(R (R Z7458 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z600,Z4533,Z600,Z600⟩,⟨(R u29 Z1475 29),Z5494,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),Z6564,(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,⟨Z3589,Z7734,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3656,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z694 u16 16),Z4738,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1502 29),Z5603,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2519 113),(R Z6612 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z160,Z3885,Z160,Z160⟩,⟨Z993,Z4908,Z993,Z993⟩,⟨(R u103 Z1798 103),Z6066,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2708 113),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4126,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1187,Z5088,Z1187,Z1187⟩,⟨Z2050,(R Z6262 u104 104),Z2050,Z2050⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7347,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4326,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1356,Z5313,Z1356,Z1356⟩,⟨(R u106 Z2269 106),Z6422,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3380,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3741,Z35,Z35⟩,⟨(R Z773 u80 80),Z4768,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1555 29),Z5779,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2552 113),Z6662,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z180,Z3994,Z180,Z180⟩,⟨Z1009,Z4941,Z1009,Z1009⟩,⟨Z1827,Z6106,Z1827,Z1827⟩,⟨(R Z2782 u126 126),(R (R Z7073 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u103 Z346 103),Z4166,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 Z1208 24),Z5122,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u106 Z2171 106),(R (R Z6314 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z3072 60),(R (R Z7412 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u91 Z546 91),Z4378,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1411 91),Z5363,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2324 109),(R Z6502 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3452,Z7519,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z906,Z4799,Z906,Z906⟩,⟨(R Z1654 u88 88),Z5990,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2590 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4036,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1041 u88 88),Z4974,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1847,Z6154,Z1847,Z1847⟩,⟨Z2843,Z7093,Z2843,Z2843⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4210,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u24 Z1227 24),Z5198,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2205,(R (R Z6344 u16 16) u80 80),Z2205,Z2205⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7441 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z574,Z4447,Z574,Z574⟩,⟨(R u91 Z1442 91),Z5432,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2421 109),(R Z6538 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3501,(R Z7587 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3859,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z957 u27 27),Z4833,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R Z1736 u42 42),(R Z6026 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u60 Z2646 60),Z6839,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u102 Z283 102),Z4078,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1139,Z5047,Z1139,Z1139⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),Z6194,(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7291 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z483 u42 42),Z4262,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1327,Z5231,Z1327,Z1327⟩,⟨Z2237,Z6386,Z2237,Z2237⟩,⟨Z3327,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z607,Z4538,Z607,Z607⟩,⟨(R u93 Z1486 93),Z5511,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2497 49),Z6574,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3614,(R Z7742 u104 104),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z719 u80 80) u110 110),Z4746,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u29 Z1506 29),Z5613,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2524 49),(R Z6620 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z164,Z3976,Z164,Z164⟩,⟨Z997,Z4916,Z997,Z997⟩,⟨(R u103 Z1810 103),Z6074,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u62 Z2743 62),(R (R Z6943 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z331,Z4135,Z331,Z331⟩,⟨(R Z1195 u88 88),Z5096,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2055 u39 39),Z6284,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u63 Z3016 63),(R (R Z7398 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z516,Z4345,Z516,Z516⟩,⟨(R u91 Z1388 91),Z5321,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2277,Z6432,Z2277,Z2277⟩,⟨Z3388,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4773,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5958,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2556 113),Z6676,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z184,Z4006,Z184,Z184⟩,⟨Z1023,Z4948,Z1023,Z1023⟩,⟨Z1831,Z6116,Z1831,Z1831⟩,⟨(R u63 Z2805 63),(R (R Z7077 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u24 Z356 24),Z4171,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1212 24),Z5143,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u106 Z2178 106),(R (R Z6321 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7418 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z551,Z4400,Z551,Z551⟩,⟨Z1425,Z5376,Z1425,Z1425⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6510,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3460,Z7532,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z921,Z4807,Z921,Z921⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5998 u104 104),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2603 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z4054,Z247,Z247⟩,⟨(R u93 Z1076 93),Z4985,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,Z6162,Z1854,Z1854⟩,⟨(R u24 Z2850 24),(R (R Z7191 u16 16) u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4216,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1286 93),Z5208,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2212,Z6352,Z2212,Z2212⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z7445 u16 16) u80 80) u104 104),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z581,Z4454,Z581,Z581⟩,⟨Z1450,Z5439,Z1450,Z1450⟩,⟨(R Z2457 u16 16),Z6546,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3545,(R Z7705 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z962 u27 27),Z4854,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u102 Z1751 102),Z6036,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2660,Z6849,Z2660,Z2660⟩⟩,⟨⟨Z287,Z4097,Z287,Z287⟩,⟨(R Z1144 u88 88),Z5060,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z6206,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u113 Z2927 113),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z491,Z4290,Z491,Z491⟩,⟨Z1335,Z5242,Z1335,Z1335⟩,⟨Z2241,Z6394,Z2241,Z2241⟩,⟨Z3333,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R Z614 u80 80),Z4569,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1490 93),Z5532,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),Z6584,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3620,Z7750,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z724,Z4753,Z724,Z724⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5711,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2528 49),Z6636,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z172,Z3982,Z172,Z172⟩,⟨(R u24 Z1001 24),Z4923,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1819,Z6084,Z1819,Z1819⟩,⟨(R Z2757 u38 38),Z6956,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u103 Z335 103),Z4140,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1199 u88 88),Z5104,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6296 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z3055 60),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z530,Z4349,Z530,Z530⟩,⟨(R u91 Z1395 91),Z5330,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R Z2293 u124 124),Z6440,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3422,Z7492,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4780,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2576 49),Z6696,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z188,Z4027,Z188,Z188⟩,⟨Z1030,Z4956,Z1030,Z1030⟩,⟨Z1835,Z6134,Z1835,Z1835⟩,⟨(R u103 Z2819 103),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u24 Z363 24),Z4190,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 Z1216 24),Z5153,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z6328 u16 16) u80 80),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u91 Z557 91),Z4404,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u60 Z1429 60),Z5404,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2386 45),Z6520,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3467,Z7537,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3821,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z927,Z4815,Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6008,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2613 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4060,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1107 24),Z5006,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1864,Z6172,Z1864,Z1864⟩,⟨(R u24 Z2859 24),(R (R Z7196 u16 16) u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u65 Z441 65),Z4235,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1299 93),Z5216,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2220,Z6364,Z2220,Z2220⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4515,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1465 u124 124),Z5460,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6556,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3563,Z7712,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z971 91),Z4864,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1765,Z6046,Z1765,Z1765⟩,⟨(R Z2675 u124 124),(R (R Z6902 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u102 Z291 102),Z4102,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1148,Z5068,Z1148,Z1148⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z6224,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z497,Z4294,Z497,Z497⟩,⟨Z1346,Z5263,Z1346,Z1346⟩,⟨Z2249,Z6406,Z2249,Z2249⟩,⟨Z3351,(R (R Z7472 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4677,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),Z5545,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2511 113),Z6592,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3639,(R Z7781 u64 64),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R (R Z7802 u64 64) u104 104),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4735,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),Z5577,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2516 113),(R Z6604 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z148,Z3881,Z148,Z148⟩,⟨(R u24 Z990 24),Z4905,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1791 u39 39),Z6060,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2680 u124 124),(R (R Z6935 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z308,Z4122,Z308,Z308⟩,⟨Z1160,Z5078,Z1160,Z1160⟩,⟨Z2047,Z6254,Z2047,Z2047⟩,⟨(R u106 Z2982 106),Z7313,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z502,Z4316,Z502,Z502⟩,⟨Z1353,Z5298,Z1353,Z1353⟩,⟨Z2260,Z6416,Z2260,Z2260⟩,⟨Z3372,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z750,Z4762,Z750,Z750⟩,⟨(R u93 Z1532 93),Z5743,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2549 113),Z6656,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z177,Z3990,Z177,Z177⟩,⟨(R u24 Z1006 24),Z4932,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1824,Z6094,Z1824,Z1824⟩,⟨Z2773,(R (R Z7068 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z343,Z4151,Z343,Z343⟩,⟨(R u24 Z1205 24),Z5116,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u106 Z2165 106),(R (R Z6309 u16 16) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u60 Z3066 60),(R (R Z7408 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z543,Z4356,Z543,Z543⟩,⟨(R u91 Z1408 91),Z5342,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2320 109),Z6494,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3434,Z7513,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z894,Z4793,Z894,Z894⟩,⟨(R (R Z1629 u16 16) u64 64),Z5980,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2587 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z193,Z4032,Z193,Z193⟩,⟨(R Z1038 u88 88),Z4968,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1842,Z6146,Z1842,Z1842⟩,⟨(R Z2835 u127 127),Z7088,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z375 u16 16),Z4200,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u24 Z1221 24),Z5194,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2197,(R (R Z6338 u16 16) u80 80),Z2197,Z2197⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7438 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z568,Z4428,Z568,Z568⟩,⟨(R Z1434 u27 27),Z5425,(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6532 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3496,Z7554,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z934,Z4827,Z934,Z934⟩,⟨(R (R Z1733 u38 38) u42 42),Z6020,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2628,Z6811,Z2628,Z2628⟩⟩,⟨⟨(R u102 Z277 102),Z4070,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1128,Z5017,Z1128,Z1128⟩,⟨(R Z1870 u104 104),Z6184,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2877,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z470,Z4256,Z470,Z470⟩,⟨Z1321,Z5225,Z1321,Z1321⟩,⟨Z2234,Z6378,Z2234,Z2234⟩,⟨Z3321,(R (R Z7459 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z601,Z4534,Z601,Z601⟩,⟨(R (R u29 Z1483 29) u61 61),Z5495,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2490 49),(R Z6568 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3591,Z7735,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3658,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z695 u16 16),Z4740,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),Z5604,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2520 113),(R Z6614 u104 104),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z161,Z3886,Z161,Z161⟩,⟨(R u24 Z994 24),Z4910,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1799,Z6068,Z1799,Z1799⟩,⟨(R u113 Z2714 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z328,Z4130,Z328,Z328⟩,⟨Z1192,Z5089,Z1192,Z1192⟩,⟨(R (R Z2051 u38 38) u39 39),Z6266,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7356,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z506,Z4328,Z506,Z506⟩,⟨Z1357,Z5314,Z1357,Z1357⟩,⟨(R u106 Z2270 106),Z6424,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3382,(R (R Z7484 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z774 u80 80),Z4769,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1556 29),Z5853,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2553 113),Z6664,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z181,Z3996,Z181,Z181⟩,⟨Z1017,Z4942,Z1017,Z1017⟩,⟨Z1828,(R (R Z6110 u16 16) u80 80),Z1828,Z1828⟩,⟨Z2787,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z347,Z4167,Z347,Z347⟩,⟨(R u24 Z1209 24),Z5123,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u106 Z2172 106),(R (R Z6316 u16 16) u80 80),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R Z7415 u16 16) u80 80) u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z547,Z4380,Z547,Z547⟩,⟨(R u91 Z1412 91),Z5367,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u110 110),(R Z6504 u104 104),(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R u109 (R Z2328 u101 101) 109) u110 110)⟩,⟨Z3454,Z7520,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,Z4800,Z907,Z907⟩,⟨(R Z1655 u80 80),Z5992,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2591 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4050,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1042,Z4975,Z1042,Z1042⟩,⟨Z1848,Z6156,Z1848,Z1848⟩,⟨(R u24 Z2844 24),Z7182,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4211,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1254,Z5202,Z1254,Z1254⟩,⟨Z2209,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2209,Z2209⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7442 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z575,Z4449,Z575,Z575⟩,⟨(R u91 Z1444 91),Z5433,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6540 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3503,Z7590,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z958 u27 27),Z4834,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6028 u64 64),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2647,(R Z6840 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z284,Z4079,Z284,Z284⟩,⟨Z1140,Z5057,Z1140,Z1140⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),Z6196,(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7293 u16 16) u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z486,Z4263,Z486,Z486⟩,⟨Z1329,Z5236,Z1329,Z1329⟩,⟨Z2238,Z6388,Z2238,Z2238⟩,⟨Z3328,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z611,Z4565,Z611,Z611⟩,⟨(R u93 Z1487 93),Z5515,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2500 49),Z6576,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3615,(R (R Z7747 u64 64) u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4747,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5638,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2525 49),(R Z6624 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z165,Z3978,Z165,Z165⟩,⟨Z998,Z4917,Z998,Z998⟩,⟨Z1811,Z6076,Z1811,Z1811⟩,⟨(R u62 Z2745 62),(R (R Z6944 u16 16) u80 80),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z332,Z4136,Z332,Z332⟩,⟨(R Z1196 u88 88),Z5097,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2083,Z6286,Z2083,Z2083⟩,⟨(R u91 Z3041 91),(R (R Z7400 u16 16) u80 80),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z517,Z4346,Z517,Z517⟩,⟨(R u91 Z1389 91),Z5322,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u106 Z2279 106),Z6434,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3395,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4774,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5962,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2557 113),Z6680,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z185,Z4007,Z185,Z185⟩,⟨Z1024,Z4952,Z1024,Z1024⟩,⟨Z1832,Z6118,Z1832,Z1832⟩,⟨(R Z2810 u39 39),(R (R Z7078 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z357,Z4172,Z357,Z357⟩,⟨(R u24 Z1213 24),Z5144,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u106 Z2182 106),(R (R Z6322 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7419 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u91 Z554 91),Z4401,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u60 Z1426 60),Z5377,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2382,Z6512,Z2382,Z2382⟩,⟨Z3462,Z7533,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z922,Z4808,Z922,Z922⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6000 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z255,Z4055,Z255,Z255⟩,⟨(R u93 Z1077 93),Z4986,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1858,Z6164,Z1858,Z1858⟩,⟨Z2852,(R (R Z7192 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z408 1),Z4231,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1287 93),Z5209,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2214,Z6358,Z2214,Z2214⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7446 u16 16) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z585,Z4456,Z585,Z585⟩,⟨Z1451,Z5454,Z1451,Z1451⟩,⟨(R (R Z2458 u16 16) u64 64),Z6548,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3546,(R Z7706 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z967 91),Z4855,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u106 Z1753 106),Z6038,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2661,(R Z6856 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u102 Z288 102),Z4099,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1145 u88 88),Z5062,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2021 103),Z6210,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2933 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4291,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1337,Z5243,Z1337,Z1337⟩,⟨Z2242,Z6396,Z2242,Z2242⟩,⟨Z3337,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z615,Z4571,Z615,Z615⟩,⟨(R u93 Z1491 93),Z5536,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2508 113),Z6586,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3632,(R Z7753 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z745 u16 16),Z4754,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1527 93),Z5712,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2529 49),Z6638,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z173,Z3983,Z173,Z173⟩,⟨(R u24 Z1002 24),Z4924,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1820,Z6086,Z1820,Z1820⟩,⟨(R u102 Z2763 102),(R (R Z7038 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u103 Z336 103),Z4146,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1200,Z5105,Z1200,Z1200⟩,⟨(R u109 Z2121 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3056 60),(R (R Z7404 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z536 u27 27),Z4350,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u91 Z1396 91),Z5334,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u45 Z2297 45),Z6442,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3424,Z7494,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4784,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z5972 u16 16) u80 80),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2577 49),(R Z6698 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z189,Z4028,Z189,Z189⟩,⟨Z1031,Z4960,Z1031,Z1031⟩,⟨Z1836,(R Z6138 u104 104),Z1836,Z1836⟩,⟨Z2820,Z7082,Z2820,Z2820⟩⟩,⟨⟨(R u24 Z365 24),Z4191,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1217 24),Z5178,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6330 u16 16) u80 80),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7434 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u91 Z558 91),Z4405,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1430,Z5408,Z1430,Z1430⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6522,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3488,(R Z7538 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z930,Z4816,Z930,Z930⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6012,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2614 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z271 u38 38),Z4062,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1108 24),Z5007,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1865 u104 104),(R (R Z6176 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2861 u64 64),(R (R Z7197 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4237,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,Z5217,Z1307,Z1307⟩,⟨Z2223,Z6366,Z2223,Z2223⟩,⟨Z3317,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z591 u16 16),Z4529,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1468 29),Z5467,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2467,Z6558,Z2467,Z2467⟩,⟨Z3564,(R Z7729 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u91 Z979 91),Z4889,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1786 u39 39),Z6048,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2676 u124 124),Z6907,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u102 Z292 102),Z4103,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1151 24),Z5069,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z6228,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨(R u62 Z2953 62),Z7307,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u106 Z498 106),Z4295,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1347,Z5264,Z1347,Z1347⟩,⟨(R u60 Z2250 60),Z6408,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3352,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4680,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),Z5546,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2512 113),Z6594,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3641,(R Z7797 u104 104),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R Z7806 u104 104),(R u1 Z8 1)⟩,⟨Z671,Z4736,Z671,Z671⟩,⟨Z1500,Z5598,Z1500,Z1500⟩,⟨(R u113 Z2517 113),(R Z6606 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z158,Z3882,Z158,Z158⟩,⟨Z991,Z4906,Z991,Z991⟩,⟨(R u103 Z1796 103),Z6062,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2682 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z314,Z4123,Z314,Z314⟩,⟨Z1167,Z5082,Z1167,Z1167⟩,⟨Z2048,Z6258,Z2048,Z2048⟩,⟨(R (R Z2994 u124 124) u126 126),Z7314,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u106 Z503 106),Z4318,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1354,Z5299,Z1354,Z1354⟩,⟨(R u60 Z2261 60),(R Z6418 u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3373,(R (R Z7480 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z771 u80 80),Z4763,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1534 93),Z5774,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2550 113),Z6658,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z178,Z3991,Z178,Z178⟩,⟨(R u24 Z1007 24),Z4933,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1825,Z6096,Z1825,Z1825⟩,⟨(R u102 Z2776 102),(R (R Z7069 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u103 Z344 103),Z4152,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1206 24),Z5117,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u106 Z2166 106),(R (R Z6310 u16 16) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u60 Z3067 60),(R (R Z7409 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u91 Z544 91),Z4370,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1409 91),Z5346,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2321 109),Z6496,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3437,Z7515,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z904,Z4794,Z904,Z904⟩,⟨Z1645,Z5986,Z1645,Z1645⟩,⟨(R u49 Z2588 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z194,Z4033,Z194,Z194⟩,⟨Z1039,Z4969,Z1039,Z1039⟩,⟨Z1844,Z6148,Z1844,Z1844⟩,⟨Z2840,Z7089,Z2840,Z2840⟩⟩,⟨⟨Z380,Z4202,Z380,Z380⟩,⟨(R u24 Z1224 24),Z5195,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2198,(R (R Z6340 u16 16) u80 80),Z2198,Z2198⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7439 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z569,Z4430,Z569,Z569⟩,⟨(R u91 Z1440 91),Z5426,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2412 109),Z6534,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3498,(R Z7565 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z936,Z4828,Z936,Z936⟩,⟨(R (R Z1734 u38 38) u42 42),Z6022,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u60 Z2633 60),Z6812,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z281,Z4071,Z281,Z281⟩,⟨Z1131,Z5042,Z1131,Z1131⟩,⟨(R (R Z1894 u38 38) u39 39),Z6190,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7208,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z471,Z4258,Z471,Z471⟩,⟨Z1322,Z5229,Z1322,Z1322⟩,⟨Z2235,Z6380,Z2235,Z2235⟩,⟨Z3323,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z605,Z4535,Z605,Z605⟩,⟨(R u93 Z1484 93),Z5499,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2491 49),(R Z6570 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3595,(R Z7740 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z696,Z4741,Z696,Z696⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5611,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2521 113),(R Z6616 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z162,Z3923,Z162,Z162⟩,⟨(R u24 Z995 24),Z4911,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u103 Z1808 103),(R Z6070 u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2734,(R (R Z6940 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z329,Z4132,Z329,Z329⟩,⟨Z1193,Z5091,Z1193,Z1193⟩,⟨(R (R Z2053 u38 38) u39 39),Z6270,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7383,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z512,Z4330,Z512,Z512⟩,⟨Z1358,Z5316,Z1358,Z1358⟩,⟨(R u106 Z2272 106),Z6426,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3384,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z776,Z4770,Z776,Z776⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5954,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2554 113),Z6668,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z182,Z3998,Z182,Z182⟩,⟨Z1018,Z4946,Z1018,Z1018⟩,⟨Z1829,(R (R Z6112 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u63 Z2796 63),(R (R Z7075 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z353,Z4168,Z353,Z353⟩,⟨(R u24 Z1210 24),Z5138,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u106 Z2176 106),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7416 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u91 Z548 91),Z4382,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1413,Z5368,Z1413,Z1413⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6506,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3456,Z7522,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,Z4802,Z908,Z908⟩,⟨(R (R Z1656 u80 80) u88 88),Z5994,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2600,(R (R Z6783 u16 16) u80 80),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z232 65),Z4051,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1044 29),Z4980,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1852,Z6158,Z1852,Z1852⟩,⟨Z2846,(R (R Z7188 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4213,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R Z1278 u27 27),Z5203,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2210,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2210,Z2210⟩,⟨Z3310,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z579,Z4450,Z579,Z579⟩,⟨(R u91 Z1445 91),Z5437,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2435,Z6542,Z2435,Z2435⟩,⟨Z3505,(R Z7605 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z959,Z4849,Z959,Z959⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6030,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u60 Z2648 60),Z6841,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z285,Z4083,Z285,Z285⟩,⟨(R Z1142 u88 88),Z5058,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),Z6200,(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,⟨(R u49 Z2895 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z488,Z4264,Z488,Z488⟩,⟨Z1330,Z5237,Z1330,Z1330⟩,⟨Z2239,Z6390,Z2239,Z2239⟩,⟨Z3329,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3329,Z3329⟩⟩,⟨⟨(R Z612 u80 80),Z4567,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1488 93),Z5516,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2505 49),Z6578,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3618,Z7748,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z4751,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u29 Z1508 29),Z5639,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2526 49),Z6630,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z166,Z3979,Z166,Z166⟩,⟨Z999,Z4921,Z999,Z999⟩,⟨Z1815,Z6078,Z1815,Z1815⟩,⟨(R u62 Z2749 62),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u103 Z333 103),Z4137,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1197 u88 88),Z5098,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6288,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7401 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z519,Z4347,Z519,Z519⟩,⟨(R u91 Z1391 91),Z5327,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 Z2281 106),Z6436,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3413,Z7490,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4778,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5964,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2558 113),Z6692,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z186,Z4009,Z186,Z186⟩,⟨Z1025,Z4953,Z1025,Z1025⟩,⟨Z1833,Z6130,Z1833,Z1833⟩,⟨(R u103 Z2816 103),(R (R Z7079 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u24 Z359 24),Z4174,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1214 24),Z5151,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z6324 u16 16) u80 80),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7420 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u91 Z555 91),Z4402,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1427,Z5378,Z1427,Z1427⟩,⟨(R u45 Z2383 45),Z6516,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3463,Z7534,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z87,Z3818,Z87,Z87⟩,⟨Z923,Z4809,Z923,Z923⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6004,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z261,Z4056,Z261,Z261⟩,⟨(R u93 Z1082 93),Z4987,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1859,(R Z6166 u64 64),Z1859,Z1859⟩,⟨(R u24 Z2853 24),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u1 Z420 1),Z4232,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5211,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2215,Z6360,Z2215,Z2215⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7447 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R Z586 u16 16),Z4513,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1453,Z5458,Z1453,Z1453⟩,⟨(R (R Z2459 u16 16) u64 64),Z6552,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3547,(R Z7708 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z969,Z4862,Z969,Z969⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z6042 u16 16) u80 80),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2667,Z6863,Z2667,Z2667⟩⟩,⟨⟨(R u102 Z289 102),Z4100,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1146,Z5063,Z1146,Z1146⟩,⟨(R u103 Z2022 103),Z6216,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2942,(R (R Z7301 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u106 Z495 106),Z4292,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1344,Z5258,Z1344,Z1344⟩,⟨Z2247,(R Z6398 u64 64),Z2247,Z2247⟩,⟨Z3339,(R (R Z7468 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z616 u80 80),Z4574,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1492 93),Z5537,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2509 113),Z6588,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3633,(R Z7769 u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z746 u16 16),Z4755,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1528 93),Z5713,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2530 49),Z6640,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z174,Z3984,Z174,Z174⟩,⟨Z1003,Z4926,Z1003,Z1003⟩,⟨Z1821,Z6088,Z1821,Z1821⟩,⟨Z2764,Z7039,Z2764,Z2764⟩⟩,⟨⟨Z340,Z4147,Z340,Z340⟩,⟨(R u24 Z1202 24),Z5109,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2122 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3060 60),(R (R Z7405 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z539,Z4351,Z539,Z539⟩,⟨(R u91 Z1400 91),Z5335,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u45 Z2298 45),Z6444,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3427,Z7495,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4785,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5974,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2578 49),Z6704,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z190,Z4029,Z190,Z190⟩,⟨Z1035,Z4961,Z1035,Z1035⟩,⟨Z1837,(R Z6140 u104 104),Z1837,Z1837⟩,⟨(R u103 Z2823 103),Z7084,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z366,Z4194,Z366,Z366⟩,⟨(R u24 Z1218 24),Z5179,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R Z6332 u16 16) u80 80),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7435 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z560,Z4406,Z560,Z560⟩,⟨(R u60 Z1431 60),Z5418,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2395 45),Z6524,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3489,Z7546,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3824,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z931,Z4820,Z931,Z931⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6014,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2615 113),Z6799,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z273 u38 38),Z4064,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1111 24),Z5008,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1866 u104 104),Z6178,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2867,(R (R Z7198 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z455,Z4238,Z455,Z455⟩,⟨Z1309,Z5218,Z1309,Z1309⟩,⟨Z2224,Z6368,Z2224,Z2224⟩,⟨Z3318,(R (R Z7454 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z593,Z4530,Z593,Z593⟩,⟨(R u29 Z1471 29),Z5468,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),Z6560,(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,⟨Z3566,(R Z7731 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z980 91),Z4890,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1787 u39 39),Z6050,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2677,Z6918,Z2677,Z2677⟩⟩,⟨⟨(R u102 Z293 102),Z4104,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1154 24),Z5074,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R Z6236 u16 16) u80 80),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R u62 (R u60 Z2957 60) 62),Z7309,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z499,Z4296,Z499,Z499⟩,⟨Z1348,Z5271,Z1348,Z1348⟩,⟨Z2251,Z6410,Z2251,Z2251⟩,⟨Z3353,(R (R Z7475 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4693,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),Z5547,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2513 113),Z6596,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3642,(R Z7798 u104 104),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z692 u16 16),Z4737,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1501 29),Z5602,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2518 113),(R Z6608 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z159,Z3883,Z159,Z159⟩,⟨Z992,Z4907,Z992,Z992⟩,⟨(R u103 Z1797 103),Z6064,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2693 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z322 u39 39),Z4124,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1186,Z5083,Z1186,Z1186⟩,⟨Z2049,Z6260,Z2049,Z2049⟩,⟨Z2999,Z7316,Z2999,Z2999⟩⟩,⟨⟨(R u106 Z504 106),Z4320,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1355,Z5303,Z1355,Z1355⟩,⟨(R u60 Z2262 60),(R Z6420 u104 104),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3375,(R (R Z7481 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z772 u80 80),Z4764,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1553,Z5775,Z1553,Z1553⟩,⟨(R u113 Z2551 113),Z6660,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z179,Z3992,Z179,Z179⟩,⟨(R u24 Z1008 24),Z4939,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1826,(R Z6098 u64 64),Z1826,Z1826⟩,⟨(R u102 Z2779 102),(R (R Z7071 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u103 Z345 103),Z4165,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1207 24),Z5121,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u106 Z2170 106),(R (R Z6312 u16 16) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z3068 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z545,Z4372,Z545,Z545⟩,⟨(R u91 Z1410 91),Z5347,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2323 109),Z6500,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3451,Z7516,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z905,Z4795,Z905,Z905⟩,⟨(R (R Z1653 u80 80) u88 88),Z5988,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4034,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1040 u88 88),Z4973,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1846,Z6152,Z1846,Z1846⟩,⟨Z2841,Z7092,Z2841,Z2841⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4203,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1226 24),Z5197,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2199,(R (R Z6342 u16 16) u80 80),Z2199,Z2199⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7440 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z573,Z4446,Z573,Z573⟩,⟨(R u91 Z1441 91),Z5427,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6536,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3500,Z7582,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3858,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z943,Z4832,Z943,Z943⟩,⟨(R Z1735 u38 38),Z6024,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u60 Z2645 60),Z6815,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u102 Z282 102),Z4072,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1138,Z5043,Z1138,Z1138⟩,⟨(R u102 Z1969 102),Z6192,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2890 u88 88) u104 104),Z7245,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z476,Z4261,Z476,Z476⟩,⟨Z1323,Z5230,Z1323,Z1323⟩,⟨Z2236,Z6384,Z2236,Z2236⟩,⟨Z3325,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z606,Z4536,Z606,Z606⟩,⟨(R u93 Z1485 93),Z5510,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2493 49),(R Z6572 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3613,(R Z7741 u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z714,Z4745,Z714,Z714⟩,⟨(R u29 Z1505 29),Z5612,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2523 49),(R Z6618 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z163,Z3974,Z163,Z163⟩,⟨(R u24 Z996 24),Z4915,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u103 Z1809 103),(R Z6072 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u62 Z2736 62),(R (R Z6941 u16 16) u80 80),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u103 Z330 103),Z4134,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1194,Z5092,Z1194,Z1194⟩,⟨(R (R Z2054 u38 38) u39 39),Z6278,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R u63 Z3011 63),(R Z7397 u64 64),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z513,Z4332,Z513,Z513⟩,⟨Z1359,Z5317,Z1359,Z1359⟩,⟨Z2275,Z6428,Z2275,Z2275⟩,⟨Z3385,(R (R Z7486 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z830,Z4771,Z830,Z830⟩,⟨(R u29 Z1567 29),Z5956,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2555 113),(R Z6672 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z183,Z4000,Z183,Z183⟩,⟨Z1019,Z4947,Z1019,Z1019⟩,⟨Z1830,Z6114,Z1830,Z1830⟩,⟨(R u63 Z2802 63),(R (R Z7076 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z354,Z4170,Z354,Z354⟩,⟨(R u24 Z1211 24),Z5142,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u106 Z2177 106),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7417 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u91 Z550 91),Z4397,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1424,Z5369,Z1424,Z1424⟩,⟨(R u45 Z2333 45),Z6508,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3458,Z7524,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z920,Z4803,Z920,Z920⟩,⟨(R (R Z1657 u80 80) u88 88),Z5996,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z244 u101 101),Z4052,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u93 Z1070 93),Z4981,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1853,Z6160,Z1853,Z1853⟩,⟨(R u24 Z2847 24),(R (R Z7189 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4215,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5204,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2211,Z6350,Z2211,Z2211⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7444 u16 16) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z580,Z4451,Z580,Z580⟩,⟨(R u91 Z1447 91),Z5438,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R Z2456 u64 64),Z6544,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3506,(R Z7631 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3863,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z960 u27 27),Z4853,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u102 Z1750 102),Z6034,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2651,(R Z6848 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u102 Z286 102),Z4084,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1143 u88 88),Z5059,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R Z6202 u104 104),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R u113 Z2921 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u106 Z489 106),Z4270,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1333,Z5241,Z1333,Z1333⟩,⟨Z2240,Z6392,Z2240,Z2240⟩,⟨Z3331,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R Z613 u80 80),Z4568,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1489 93),Z5517,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),Z6580,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3619,Z7749,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z722 u110 110),Z4752,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5643,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2527 49),Z6632,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z167,Z3980,Z167,Z167⟩,⟨(R u24 Z1000 24),Z4922,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1818,Z6080,Z1818,Z1818⟩,⟨(R u62 Z2752 62),(R Z6951 u104 104),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z334,Z4138,Z334,Z334⟩,⟨(R Z1198 u88 88),Z5102,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6294 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u60 Z3054 60),(R (R Z7402 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z525,Z4348,Z525,Z525⟩,⟨(R u91 Z1394 91),Z5329,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u106 Z2283 106),Z6438,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3417,Z7491,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4779,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),Z5968,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2575,Z6694,Z2575,Z2575⟩⟩,⟨⟨Z187,Z4025,Z187,Z187⟩,⟨Z1029,Z4955,Z1029,Z1029⟩,⟨Z1834,Z6132,Z1834,Z1834⟩,⟨Z2817,(R (R Z7080 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z360,Z4176,Z360,Z360⟩,⟨(R u24 Z1215 24),Z5152,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z6326 u16 16) u80 80),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7421 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z556,Z4403,Z556,Z556⟩,⟨(R u60 Z1428 60),Z5403,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6518,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3465,Z7536,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,⟨Z926,Z4813,Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6006,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2612 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z264,Z4058,Z264,Z264⟩,⟨Z1095,Z5002,Z1095,Z1095⟩,⟨Z1860,Z6170,Z1860,Z1860⟩,⟨(R u24 Z2856 24),(R (R Z7195 u16 16) u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u65 Z434 65),Z4234,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5212,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2217,Z6362,Z2217,Z2217⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7451 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z588 u16 16),Z4514,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1456,Z5459,Z1456,Z1456⟩,⟨(R (R Z2460 u16 16) u64 64),Z6554,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3559,(R Z7710 u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z970 91),Z4863,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z6044 u16 16) u80 80),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2673,(R (R Z6886 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z290,Z4101,Z290,Z290⟩,⟨(R Z1147 u88 88),Z5067,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2023 103),Z6218,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2946,(R (R Z7305 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z496,Z4293,Z496,Z496⟩,⟨Z1345,Z5262,Z1345,Z1345⟩,⟨(R u60 Z2248 60),(R Z6400 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3341,(R (R Z7471 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R Z617 u80 80),Z4675,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1493 93),Z5538,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),Z6590,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3635,(R (R Z7775 u64 64) u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z747 u16 16),Z4757,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1529 93),Z5738,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2531 49),Z6644,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z175,Z3986,Z175,Z175⟩,⟨Z1004,Z4927,Z1004,Z1004⟩,⟨Z1822,Z6090,Z1822,Z1822⟩,⟨(R u102 Z2770 102),(R (R Z7053 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u103 Z341 103),Z4148,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1203 24),Z5110,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2128 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3061 60),(R (R Z7406 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u91 Z541 91),Z4352,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1406 91),Z5336,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6446 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3432,Z7498,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z61,Z3769,Z61,Z61⟩,⟨(R u113 (R u65 Z876 65) 113),Z4788,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),Z5976,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2579 49),(R Z6708 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z191,Z4030,Z191,Z191⟩,⟨(R Z1036 u88 88),Z4962,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1838,Z6142,Z1838,Z1838⟩,⟨(R u103 Z2829 103),Z7085,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u24 Z369 24),Z4196,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1219 24),Z5183,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2189,(R (R Z6334 u16 16) u80 80),Z2189,Z2189⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R (R Z7436 u16 16) u80 80) u104 104),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z565,Z4426,Z565,Z565⟩,⟨(R u60 Z1432 60),Z5420,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6528,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3491,Z7550,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z932,Z4821,Z932,Z932⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6016,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2616 113),Z6803,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z275,Z4066,Z275,Z275⟩,⟨Z1114,Z5015,Z1114,Z1114⟩,⟨(R Z1867 u104 104),Z6180,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2868,(R (R Z7199 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z459,Z4240,Z459,Z459⟩,⟨Z1316,Z5222,Z1316,Z1316⟩,⟨Z2225,Z6374,Z2225,Z2225⟩,⟨Z3319,(R (R Z7455 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z599,Z4531,Z599,Z599⟩,⟨(R u29 Z1473 29),Z5469,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6562,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3585,(R Z7733 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z985,Z4894,Z985,Z985⟩,⟨(R Z1788 u39 39),Z6052,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2678 u124 124),(R (R Z6932 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z294,Z4106,Z294,Z294⟩,⟨(R u24 Z1155 24),Z5075,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z6238,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7310,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R u106 Z500 106),Z4298,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1349,Z5272,Z1349,Z1349⟩,⟨(R u60 Z2252 60),Z6412,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3357,(R (R Z7476 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4733,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),Z5572,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2514 113),(R Z6598 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3644,(R Z7799 u104 104),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39999 ok39999)
