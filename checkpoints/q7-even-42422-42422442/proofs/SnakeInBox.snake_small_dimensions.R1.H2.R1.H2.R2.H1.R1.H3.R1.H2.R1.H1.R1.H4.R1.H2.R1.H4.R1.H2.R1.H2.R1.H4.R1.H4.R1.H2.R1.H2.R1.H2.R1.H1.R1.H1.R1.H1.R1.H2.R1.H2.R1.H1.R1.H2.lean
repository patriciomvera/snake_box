import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s31665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 130855037943876) (lf 57349)) (node (lf 88859811120685952352403462) (lf 8855247886883911794712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663115) (lf 954862082686631988) (lf 1663115) (lf 1663115)) (node (lf 15906726059) (lf 1044942876092203076) (lf 15906726059) (lf 15906726059))) (node (node (lf 9740205152082650513412) (lf 954848888547205148) (lf 1108013059601661988) (lf 9740205152082650513412)) (node (lf 25841409253391) (lf 9371729701549977747484) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426915254343) (lf 131948912148552) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913395) (lf 9445480638052814864392) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004497941) (lf 1080959579020197934) (lf 7969885260326791331908) (lf 29139004497941)) (node (lf 35737953443865) (lf 10603642910) (lf 35737953443865) (lf 35737953443865)) (node (lf 1663131) (lf 1044920335097200652) (lf 1663131) (lf 1663131)) (node (lf 141304358904001) (lf 1044913185855143950) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10330573028832560988168) (lf 14362894422) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 70922862534705) (lf 864790096044884020) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925315) (lf 14496784472) (lf 1925315) (lf 1925315)) (node (lf 3522869) (lf 1098960780235407382) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3162487) (lf 140751984918616) (lf 1335443)) (node (lf 31338833174537) (lf 9371810764144247308312) (lf 31338833174537) (lf 31338833174537)) (node (lf 130856783528134) (lf 116560312827956) (lf 130856783528134) (lf 130856783528134)) (node (lf 1957999) (lf 1130534361642156102) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 878307491057238046) (lf 9076680881059448520742) (lf 7453250302387237781643)) (node (lf 1369155863667154984) (lf 954848888547278876) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 135804116066455) (lf 117661971955796) (lf 135804116066455) (lf 135804116066455)) (node (lf 1103514964915290292) (lf 8560181037701221892104) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108525703317) (lf 131952334995510) (lf 8707836089169320017990) (lf 117108525703317)) (node (lf 11584834534455200006170) (lf 9371909846634584522782) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123160135106716) (lf 1130494775464869902) (lf 123160135106716) (lf 123160135106716)) (node (lf 3449251) (lf 107762072190996) (lf 3449251) (lf 3449251))) (node (node (lf 972878684850651272) (lf 5829873772398985314328) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 581699) (lf 12886310976) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 107762541953060) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 8707836062781040951318) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 891803990382395428) (lf 10000375941)) (node (lf 128105521160359) (lf 8855446045267516456984) (lf 128105521160359) (lf 128105521160359)) (node (lf 14295916691) (lf 622646) (lf 14295916691) (lf 14295916691)) (node (lf 16175194287) (lf 1099009161364930670) (lf 16175194287) (lf 16175194287))) (node (node (lf 1215997189164187654) (lf 94569275613224) (lf 1044942872669356080) (lf 1215997189164187654)) (node (lf 134702322573461) (lf 6420223629252828135454) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972287513) (lf 10402988040) (lf 48933972287513) (lf 48933972287513)) (node (lf 2089211) (lf 9445840926023005159432) (lf 2089211) (lf 2089211))) (node (node (lf 47830836387863) (lf 13086851144) (lf 9445795942803289505896) (lf 47830836387863)) (node (lf 1548349) (lf 95668786282536) (lf 1548349) (lf 1548349)) (node (lf 1826975) (lf 137998641790996) (lf 1826975) (lf 1826975)) (node (lf 3277077) (lf 8707691946493453205524) (lf 3277077) (lf 3277077))) (node (node (lf 990895282651873428) (lf 711652308840333336) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1026937276495052932) (lf 15033794656) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798631) (lf 891803996086911014) (lf 7986798631) (lf 7986798631)) (node (lf 3293521) (lf 17180917796) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9597689991) (lf 10200834072) (lf 882806686598234148) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 774711505353768988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311307530389) (lf 1008911876090331200) (lf 119311307530389) (lf 119311307530389)) (node (lf 8657969261) (lf 130851011411976) (lf 8657969261) (lf 8657969261))) (node (node (lf 9597722761) (lf 11544059976) (lf 1153051255569743920) (lf 9597722761)) (node (lf 93694038668630720082395158) (lf 7895990176750040891422) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778323) (lf 698140415009931276) (lf 778323) (lf 778323)) (node (lf 9445881521099734106302) (lf 675618011847245838) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 963857191877664902) (lf 1335372) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4362592287) (lf 963862685005971496) (lf 4362592287) (lf 4362592287)) (node (lf 876647) (lf 294939) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 107762206408726) (lf 3227941) (lf 3227941))) (node (node (lf 352291) (lf 954857689203769368) (lf 352291) (lf 352291)) (node (lf 4899528713) (lf 105564793733166) (lf 4899528713) (lf 4899528713)) (node (lf 108807456308923179341512744) (lf 138004279394352) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440987) (lf 15972810800) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 118760544075846) (lf 77978150488493595035746308)) (node (lf 1035923583082487970) (lf 954846689523843096) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 6241755205) (lf 864790089602433076) (lf 6241755205) (lf 6241755205)) (node (lf 7315742797) (lf 1130534361507938372) (lf 7315742797) (lf 7315742797))) (node (node (lf 10268778631) (lf 1080971123422527516) (lf 972868784883105830) (lf 10268778631)) (node (lf 131403384938639) (lf 8264952078723155656732) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151174) (lf 14362001480) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880275) (lf 1071931485487235080) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 954862087988478004) (lf 9076689904751377694788) (lf 46732801187861)) (node (lf 101716973658265) (lf 105563719991326) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321741) (lf 1071941932861472780) (lf 6510321741) (lf 6510321741)) (node (lf 141304291786944) (lf 9445480641351349747726) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 101715094462601) (lf 15033172003) (lf 101715094462601) (lf 101715094462601)) (node (lf 11806492703664705601584) (lf 1008905284121002036) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 8929278100447367282850) (lf 15838961772) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506487) (lf 882787994900496406) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 135255500439656) (lf 1409359877)) (node (lf 26940786647049) (lf 963853888912982040) (lf 26940786647049) (lf 26940786647049)) (node (lf 130856783495310) (lf 123157382692916) (lf 130856783495310) (lf 130856783495310)) (node (lf 13503584177088541573222) (lf 1044953871208480856) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1207006482449645572) (lf 86866519416862) (lf 8707908129171172032550) (lf 1207006482449645572)) (node (lf 16308936883) (lf 1144000075715411996) (lf 16308936883) (lf 16308936883)) (node (lf 9076770979996205891734) (lf 131955623329876) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975260759) (lf 9445624753240890982408) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 99516339626117) (lf 139648916504630) (lf 8707908146763358076998) (lf 99516339626117)) (node (lf 1548443) (lf 139648580960286) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 972862741193359374) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 129752305074196) (lf 3178761) (lf 3178761))) (node (node (lf 1302683) (lf 702645108377616408) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 131952938975304) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 118757658394660) (lf 15906676933) (lf 15906676933)) (node (lf 3260741) (lf 9445777883324803252246) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 783709901133471768) (lf 1071947978161569828) (lf 1105927)) (node (lf 127555698237606) (lf 9372026936926361485336) (lf 127555698237606) (lf 127555698237606)) (node (lf 8929188018558074372242) (lf 14362001462) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114718383) (lf 7305577260705321746440) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171595) (lf 107213658587176) (lf 1107993268392067120) (lf 1171595)) (node (lf 846777897163571348) (lf 92369580261406) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 123709622509781) (lf 137997836484616) (lf 123709622509781) (lf 123709622509781)) (node (lf 1711438234930479196) (lf 107761535320076) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 47832447049751) (lf 131954482479176) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 8264952085320225423400) (lf 4094074909) (lf 4094074909)) (node (lf 8657838169) (lf 1130533258775068692) (lf 8657838169) (lf 8657838169)) (node (lf 3391773) (lf 9002893894868871446548) (lf 3391773) (lf 3391773))) (node (node (lf 10551816850382935736334) (lf 8855148807692109463576) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12027736542807803314182) (lf 98967723868206) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257863) (lf 1044926383417786406) (lf 15638257863) (lf 15638257863)) (node (lf 3424597) (lf 118758396592166) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10134610055) (lf 734173611149213724) (lf 1098979471933243428) (lf 10134610055)) (node (lf 129754989961386) (lf 92369446043676) (lf 129754989961386) (lf 129754989961386)) (node (lf 134704738771141) (lf 116561118134336) (lf 134704738771141) (lf 134704738771141)) (node (lf 70926084153393) (lf 74770012209160) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1163404) (lf 116559775957059) (lf 7305793459875714990136) (lf 1163404)) (node (lf 93696104730989123407757334) (lf 9371729702649489375262) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810643) (lf 137998104821772) (lf 1810643) (lf 1810643)) (node (lf 2105473) (lf 101164599672846) (lf 2105473) (lf 2105473))) (node (node (lf 31337759301653) (lf 139651063988300) (lf 31337759301653) (lf 31337759301653)) (node (lf 8523341879) (lf 1008898681950797864) (lf 8523341879) (lf 8523341879)) (node (lf 942147) (lf 16845684774) (lf 942147) (lf 942147)) (node (lf 3162407) (lf 129752439291926) (lf 3162407) (lf 3162407))) (node (node (lf 1466531) (lf 1144008873553674264) (lf 1466531) (lf 1466531)) (node (lf 5973286981) (lf 954858784151928878) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404841) (lf 138005219033136) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375457) (lf 108863999754296) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597573) (lf 3211631) (lf 134153707094086) (lf 1597573)) (node (lf 1384489) (lf 10200989720) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 105565196386356) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 1107993270875504708) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11342651529) (lf 1144003926019784732) (lf 1153012772662280230) (lf 11342651529)) (node (lf 1071961176664260750) (lf 10469425180) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441748167) (lf 14227767372) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 7305793433487435923464) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657363) (lf 12080144436) (lf 8781623064364780814404) (lf 86321931657363)) (node (lf 101716906541208) (lf 1144001175227007006) (lf 101716906541208) (lf 101716906541208)) (node (lf 761941) (lf 1107970729880502284) (lf 761941) (lf 761941)) (node (lf 3162371) (lf 82473304375316) (lf 3162371) (lf 3162371))) (node (node (lf 119307280490633) (lf 1144037463741677664) (lf 119307280490633) (lf 119307280490633)) (node (lf 141300197728441) (lf 105564659515446) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258181) (lf 16510050422) (lf 7047258181) (lf 7047258181)) (node (lf 3506491) (lf 7969822184643240591382) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 134156391448686) (lf 2483134469)) (node (lf 57727112224777) (lf 1143997876692156440) (lf 57727112224777) (lf 57727112224777)) (node (lf 7584096333) (lf 963875879145439286) (lf 7584096333) (lf 7584096333)) (node (lf 140203907735787) (lf 1130534362850115672) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10537246853) (lf 1008895937332641822) (lf 9445804913718660546598) (lf 10537246853)) (node (lf 31339638579221) (lf 8855401011470265925660) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348821) (lf 9372026971011221946454) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798700558169410289718) (lf 9445705818034183798792) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 6641530511650192507012) (lf 1080971125838446656) (lf 8781695132953935151192) (lf 6641530511650192507012)) (node (lf 1564827) (lf 94569274867752) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 1130534357884059662) (lf 15101321431) (lf 15101321431)) (node (lf 3178765) (lf 140747421515796) (lf 3178765) (lf 3178765))) (node (node (lf 10478164980977407000588) (lf 8855139800492854706200) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734412161093) (lf 123156845822028) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 138004547862564) (lf 7449944167) (lf 7449944167)) (node (lf 3211591) (lf 13153894436) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764803079) (lf 864774695634100248) (lf 107756703318052) (lf 4764803079)) (node (lf 127555698237576) (lf 6641539521041959993372) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327403610133) (lf 1144037459110920246) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584211053) (lf 91268592222216) (lf 7584211053) (lf 7584211053))) (node (node (lf 11745353871) (lf 107214062059566) (lf 1071965570347876400) (lf 11745353871)) (node (lf 1098981675319574676) (lf 94568603631646) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 123159866687700) (lf 1130512367248523272) (lf 123159866687700) (lf 123159866687700)) (node (lf 2089087) (lf 7231952416195958210572) (lf 2089087) (lf 2089087))) (node (node (lf 118208171548823) (lf 1597512) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559213) (lf 1008898681950617640) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 10403102742) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522845) (lf 9003056024455457079316) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572064459407374) (lf 7822176175558769311768) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14430036103) (lf 963865983540707374) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 1130534359494672422) (lf 16040911015) (lf 16040911015)) (node (lf 3359063) (lf 135251071254566) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355901063) (lf 810733698323603484) (lf 1098986069003108388) (lf 13355901063)) (node (lf 129754989961356) (lf 11544002588) (lf 129754989961356) (lf 129754989961356)) (node (lf 134704470204565) (lf 117660629778496) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363565) (lf 1098953083654012936) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10134659219) (lf 131952938975299) (lf 9002893914660080746552) (lf 10134659219)) (node (lf 31339772813353) (lf 7896017198347805163550) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827027) (lf 137998104920076) (lf 1827027) (lf 1827027)) (node (lf 70927023743073) (lf 135249460641806) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 48932092846103) (lf 14227767331) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953575599) (lf 8855446054063609479208) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 16845832248) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 140747555733526) (lf 3326247) (lf 3326247))) (node (node (lf 10773348921001831055364) (lf 7895990173451506008088) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 48933166948361) (lf 8855392014166615818286) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110461608) (lf 1130533261190987832) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3514795) (lf 130854232637496) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 129756868477016) (lf 1597575)) (node (lf 57727112241189) (lf 7896071238244798824472) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040681615) (lf 954862082686812212) (lf 16040681615) (lf 16040681615)) (node (lf 1080994218402152620) (lf 1044943975603830854) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9597722763) (lf 810734798842003486) (lf 9002839861568947552294) (lf 9597722763)) (node (lf 62126769446959) (lf 8855301932278463594524) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441649815) (lf 1144037459110920268) (lf 119311441649815) (lf 119311441649815)) (node (lf 134705544077493) (lf 9002893888271801679880) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117108525670547) (lf 10939334710) (lf 9076843027138708570180) (lf 117108525670547)) (node (lf 499763) (lf 116558836432926) (lf 499763) (lf 499763)) (node (lf 761885) (lf 10403037198) (lf 761885) (lf 761885)) (node (lf 3293443) (lf 8559964871516177481748) (lf 3293443) (lf 3293443))) (node (node (lf 972861642219094152) (lf 1144046259834699888) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140750441922748) (lf 105564659613760) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693605) (lf 91269867290660) (lf 7315693605) (lf 7315693605)) (node (lf 3440961) (lf 9076680872263355498518) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 140753863966836) (lf 4630814725)) (node (lf 57728185999369) (lf 8265105198911463276568) (lf 57728185999369) (lf 57728185999369)) (node (lf 5839167571) (lf 1144019866924613686) (lf 5839167571) (lf 5839167571)) (node (lf 16175194343) (lf 1130534363923857512) (lf 16175194343) (lf 16175194343))) (node (node (lf 774704907278172292) (lf 10940039198) (lf 1107986671322202160) (lf 774704907278172292)) (node (lf 64325255864341) (lf 123155772080156) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348761) (lf 139653010145376) (lf 53332287348761) (lf 53332287348761)) (node (lf 139654554599654) (lf 9445777875628221857800) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 7822230220957683957892) (lf 1144019869408149568) (lf 8781713147352444665944) (lf 7822230220957683957892)) (node (lf 2056371) (lf 1144008874627416104) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 10403086356) (lf 1827031) (lf 1827031)) (node (lf 3326223) (lf 9002758786880050085908) (lf 3326223) (lf 3326223))) (node (node (lf 103914386137229) (lf 6420178589958019465240) (lf 103914386137229) (lf 103914386137229)) (node (lf 125358554259650) (lf 14228488276) (lf 125358554259650) (lf 125358554259650)) (node (lf 7986864231) (lf 137999849750566) (lf 7986864231) (lf 7986864231)) (node (lf 3457357) (lf 15838576676) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617434119) (lf 89620398833688) (lf 129749620228132) (lf 2617434119)) (node (lf 15772000427) (lf 7895918118056491204636) (lf 15772000427) (lf 15772000427)) (node (lf 102762974726248130400632852) (lf 963875879145504832) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584210993) (lf 108860778528776) (lf 7584210993) (lf 7584210993))) (node (node (lf 11745222795) (lf 105564660326464) (lf 1071984262045827120) (lf 11745222795)) (node (lf 65424767508503) (lf 11544018974) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159866687640) (lf 1130534357481406472) (lf 123159866687640) (lf 123159866687640)) (node (lf 14093884494345342271550) (lf 8560172032700990390284) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 711652314142883974) (lf 123156241842252) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12684992669) (lf 8265006128515753967656) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668568) (lf 85222217875478) (lf 140752589668568) (lf 140752589668568)) (node (lf 3490079) (lf 10066624534) (lf 3490079) (lf 3490079))) (node (node (lf 999903581552459918) (lf 94568200978456) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729259987013) (lf 1144009971319881774) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 138001997414448) (lf 1908841) (lf 1908841)) (node (lf 3178841) (lf 13288128560) (lf 3178841) (lf 3178841)))) (node (node (node (lf 40133852209157) (lf 85766739353628) (lf 1044953867785797668) (lf 40133852209157)) (node (lf 61026184060971) (lf 7895990175650529263644) (lf 61026184060971) (lf 61026184060971)) (node (lf 9002984002601856041108) (lf 9371954901322555981888) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507124990184) (lf 7969741112153366380552) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7748434236364146507923) (lf 864786796906020910) (lf 9003056044246666379320) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 86866250874910) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728715) (lf 1130511268005314572) (lf 1728715) (lf 1728715)) (node (lf 8657969217) (lf 828740400520134670) (lf 8657969217) (lf 8657969217))) (node (node (lf 48932092846089) (lf 1144030862041055299) (lf 48932092846089) (lf 48932092846089)) (node (lf 17114325167) (lf 1008901985586118702) (lf 17114325167) (lf 17114325167)) (node (lf 1990887) (lf 13288128539) (lf 1990887) (lf 1990887)) (node (lf 3244337) (lf 882787994900398102) (lf 3244337) (lf 3244337))) (node (node (lf 30239724216359) (lf 9371729699350954491928) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047028745) (lf 123156980039726) (lf 7047028745) (lf 7047028745)) (node (lf 1925227) (lf 1130538758749208632) (lf 1925227) (lf 1925227)) (node (lf 3260771) (lf 108864805060676) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 90117) (lf 3228009) (lf 134153572876356) (lf 90117)) (node (lf 96218610196615) (lf 98966247473176) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772246155) (lf 1008905279020384308) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 1062957274601717828) (lf 16040943787) (lf 16040943787))) (node (node (lf 79791760605869319544422404) (lf 954870333855924252) (lf 1071986461069115428) (lf 79791760605869319544422404)) (node (lf 61026049810447) (lf 810733698457960476) (lf 61026049810447) (lf 61026049810447)) (node (lf 48934106488855) (lf 622664) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986896947) (lf 882780298319101960) (lf 7986896947) (lf 7986896947))) (node (node (lf 46731190542357) (lf 11678277678) (lf 8560181070686570725444) (lf 46731190542357)) (node (lf 11511025036863824265240) (lf 1144001175226859550) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956932425629850) (lf 1130531059214909452) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358772929) (lf 1071934784022020110) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10330573028832560971784) (lf 1144031961552699459) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11806208975238779568176) (lf 98967589814324) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 16846094424) (lf 1925283) (lf 1925283)) (node (lf 3359031) (lf 1107967979624366102) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 129757942218856) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 963853888912949272) (lf 57728185999399) (lf 57728185999399)) (node (lf 122059348295822) (lf 8855401024664405458996) (lf 122059348295822) (lf 122059348295822)) (node (lf 69826572574767) (lf 1130537660177088582) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1155085) (lf 89620801454110) (lf 8560181054193896308774) (lf 1155085)) (node (lf 3691421747) (lf 963856087936237596) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 9371909876321398472788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1103514964915290292) (lf 8707754990291166740488) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516071190661) (lf 1335350) (lf 8781623065464292442182) (lf 99516071190661)) (node (lf 1564861) (lf 123155906297886) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 137998239137806) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 108861583835156) (lf 3514795) (lf 3514795))) (node (node (lf 237595) (lf 774704908015468568) (lf 237595) (lf 237595)) (node (lf 614467) (lf 1144019870012129344) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 138001863180324) (lf 16443580645) (lf 16443580645)) (node (lf 3178821) (lf 8781623039076013375510) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 972868784883023908) (lf 13221601413)) (node (lf 128104447402121) (lf 123155503644696) (lf 128104447402121) (lf 128104447402121)) (node (lf 16309215443) (lf 14227767350) (lf 16309215443) (lf 16309215443)) (node (lf 16040943791) (lf 1108016360619688046) (lf 16040943791) (lf 16040943791))) (node (node (lf 1215997190170861574) (lf 810740302842593320) (lf 1062957271447273520) (lf 1215997190170861574)) (node (lf 134702859493557) (lf 7084306415907579953182) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287234073) (lf 16845438984) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056435) (lf 675616912335618060) (lf 2056435) (lf 2056435))) (node (node (lf 47832447000599) (lf 116553870278723) (lf 9445831971600308535400) (lf 47832447000599)) (node (lf 4362575925) (lf 9371729708147047514152) (lf 4362575925) (lf 4362575925)) (node (lf 17114587295) (lf 1130504671472320532) (lf 17114587295) (lf 17114587295)) (node (lf 3408153) (lf 9002839851673342902292) (lf 3408153) (lf 3408153))) (node (node (lf 990895282651873420) (lf 711652309108768792) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1630279) (lf 16107536496) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1130512369261789222) (lf 6912794663) (lf 6912794663)) (node (lf 3342673) (lf 11140464678) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10134560903) (lf 10939990040) (lf 891813885987192868) (lf 10134560903)) (node (lf 130303739125901) (lf 6641584557038233780252) (lf 130303739125901) (lf 130303739125901)) (node (lf 117112149942421) (lf 12885524544) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926084186161) (lf 134149546344456) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 9530605704) (lf 11543314499) (lf 1153052355081388080) (lf 9530605704)) (node (lf 93696104730989123407855654) (lf 8264925058224903012382) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778315) (lf 10403020812) (lf 778315) (lf 778315)) (node (lf 9445881521099733975230) (lf 9529753614) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 963857191810515078) (lf 622659) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523358271) (lf 1008898681950765096) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 1269796) (lf 942183) (lf 942183)) (node (lf 3260709) (lf 108861718052886) (lf 3260709) (lf 3260709))) (node (node (lf 417827) (lf 1008900884732313624) (lf 417827) (lf 417827)) (node (lf 57730333745223) (lf 9371810776238875213870) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282128667113555558440) (lf 138004547862576) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490139) (lf 16509747248) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 127556637229126) (lf 1106053)) (node (lf 8486285992611741450374) (lf 963853888912801816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315497029) (lf 7896071253637961613364) (lf 7315497029) (lf 7315497029)) (node (lf 7584194637) (lf 1098986071620747332) (lf 7584194637) (lf 7584194637))) (node (node (lf 11342520455) (lf 10940022812) (lf 1044926379994775590) (lf 11342520455)) (node (lf 855780147877691534) (lf 98966515908636) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103366625961301253300994070) (lf 15033172040) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880243) (lf 1098953083654111240) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840616371656237074) (lf 1008905279020490804) (lf 9445624786226239815748) (lf 83418980840616371656237074)) (node (lf 106115288604825) (lf 954849988058873886) (lf 106115288604825) (lf 106115288604825)) (node (lf 794717) (lf 1130534357749841932) (lf 794717) (lf 794717)) (node (lf 141304291655872) (lf 1152999578522746894) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 119307280507017) (lf 15033720928) (lf 119307280507017) (lf 119307280507017)) (node (lf 11806492703664705568816) (lf 1080962878159061044) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1876069) (lf 15973179502) (lf 1876069) (lf 1876069)) (node (lf 3178809) (lf 972859988790083606) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 140753058660456) (lf 2483101701)) (node (lf 57727649128485) (lf 1008889885857775640) (lf 57727649128485) (lf 57727649128485)) (node (lf 1071978770662473870) (lf 9371954894725486215220) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13503521126143666995246) (lf 1130531064315183192) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10537246859) (lf 107212987531294) (lf 9003056034351061729318) (lf 10537246859)) (node (lf 16308920467) (lf 8855392004271011168284) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061472918) (lf 139652204838996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975162423) (lf 8560262102494514708488) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 117108525670533) (lf 954868679756505152) (lf 9076843028238220197958) (lf 117108525670533)) (node (lf 2056381) (lf 783720904437121064) (lf 2056381) (lf 2056381)) (node (lf 8523604055) (lf 1130522263255973902) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 130851816718356) (lf 3211529) (lf 3211529))) (node (node (lf 1269907) (lf 7084252369413516525592) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 1409096) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 138003205521444) (lf 16443547845) (lf 16443547845)) (node (lf 3293509) (lf 11140382756) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1006706695) (lf 810737553325326360) (lf 1098969576328445988) (lf 1006706695)) (node (lf 127554691580040) (lf 139648178307096) (lf 127554691580040) (lf 127554691580040)) (node (lf 1744981) (lf 1144031961552699446) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017710) (lf 8707529810309797806088) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671480967) (lf 11275624488) (lf 972886377069330480) (lf 10671480967)) (node (lf 1098981675520925874) (lf 9371702681051725103134) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 119311441764505) (lf 1130504670667014152) (lf 119311441764505) (lf 119311441764505)) (node (lf 1711438234930348092) (lf 118756651761676) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 87421443301523) (lf 589859) (lf 87421443301523) (lf 87421443301523)) (node (lf 499765) (lf 98967321215016) (lf 499765) (lf 499765)) (node (lf 12987084341976450695256) (lf 1071941933398343700) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3440925) (lf 8560181044298291658772) (lf 3440925) (lf 3440925))) (node (node (lf 10551960965571011592206) (lf 86871619387416) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 98531217821732469624815622) (lf 864786790262161454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 1130531060959739942) (lf 15638257831) (lf 15638257831)) (node (lf 3473749) (lf 127554489745446) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11208351879) (lf 711654507528044572) (lf 891820483057057828) (lf 11208351879)) (node (lf 129753983303820) (lf 9371702679952213475356) (lf 129753983303820) (lf 129753983303820)) (node (lf 119311307415701) (lf 9371900858127027437632) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584161841) (lf 882780298319003656) (lf 7584161841) (lf 7584161841))) (node (node (lf 1163400) (lf 123156846370912) (lf 7969876246530466807864) (lf 1163400)) (node (lf 93696104730988573316399126) (lf 7084360459103108497438) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810635) (lf 747682759690207244) (lf 1810635) (lf 1810635)) (node (lf 8658083953) (lf 107761669537806) (lf 8658083953) (lf 8658083953))) (node (node (lf 48929945346069) (lf 963886881576763476) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228243487) (lf 11274911784) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 1269808) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 130851950936086) (lf 3211559) (lf 3211559))) (node (node (lf 55528894308389) (lf 6641611576436974796824) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047028805) (lf 1008901980485681198) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388457) (lf 1130511270958104632) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408225) (lf 118759604551736) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138823) (lf 3244399) (lf 135253218738246) (lf 1138823)) (node (lf 26940786663461) (lf 1143997876691976216) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939107644646129676) (lf 9371810779537410097204) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823917) (lf 1153059506470518852) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 756688309476966532) (lf 1144021518205829148) (lf 7231952430489609371686) (lf 756688309476966532)) (node (lf 1071961176664227982) (lf 1144000075715231772) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748119) (lf 1080981565829988428) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852433461) (lf 7969876220142187741192) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190675) (lf 13087703092) (lf 9002983993249698086980) (lf 99516071190675)) (node (lf 105565532782744) (lf 954849988058906654) (lf 105565532782744) (lf 105565532782744)) (node (lf 6241820701) (lf 1130538755796418572) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 675621310382129172) (lf 3187075) (lf 3187075))) (node (node (lf 119309428007061) (lf 16107462768) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115624304824) (lf 131952938975286) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258149) (lf 16846340214) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 7305793441184017317910) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 135255903092846) (lf 4630618117)) (node (lf 31339370061833) (lf 8855392002071987912728) (lf 31339370061833) (lf 31339370061833)) (node (lf 7584096329) (lf 1008911876090232886) (lf 7584096329) (lf 7584096329)) (node (lf 16175194347) (lf 1130537661385048152) (lf 16175194347) (lf 16175194347))) (node (node (lf 11610988677) (lf 1008893184392585246) (lf 882806686598234160) (lf 11610988677)) (node (lf 64325255864371) (lf 117658213859356) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106603593) (lf 139652339056726) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310421719) (lf 8707908112678497615880) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7822122132367603810436) (lf 12886237248) (lf 9003056061838852423768) (lf 7822122132367603810436)) (node (lf 2056383) (lf 94569274900520) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 1130538755930636302) (lf 1843423) (lf 1843423)) (node (lf 3244301) (lf 81367081975828) (lf 3244301) (lf 3244301))) (node (node (lf 10478164998020038606868) (lf 85772107743256) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 97926681079912863791333380) (lf 131952938975308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 130852286480420) (lf 7986815079) (lf 7986815079)) (node (lf 3227975) (lf 13288128548) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1543626759) (lf 864780748853870616) (lf 108856349163556) (lf 1543626759)) (node (lf 1400875) (lf 7084261378811794538524) (lf 1400875) (lf 1400875)) (node (lf 64327135043605) (lf 16107044918) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 9127198728) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1302671) (lf 98967590559796) (lf 1044953867785797680) (lf 1302671)) (node (lf 1098981675520925844) (lf 864785697058848798) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1008925627905638552) (lf 1130522262853320712) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 70927023792239) (lf 8707691942095406694412) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 118207768879239) (lf 139646433034307) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953559197) (lf 11274731560) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095064) (lf 16845553686) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359007) (lf 9445777882225291624468) (lf 3359007) (lf 3359007))) (node (node (lf 855771350710796430) (lf 92369177608216) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1035945575395639430) (lf 1008901980485500974) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 138001057775664) (lf 16577781959) (lf 16577781959)) (node (lf 3408215) (lf 140748629475366) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13356032135) (lf 810737553593761820) (lf 972886377069330468) (lf 13356032135)) (node (lf 1433647) (lf 783712100693688348) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406084) (lf 9371909865326282195008) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363561) (lf 747672308155727880) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161191059) (lf 1409187) (lf 9445615772429915291704) (lf 14161191059)) (node (lf 31339772813337) (lf 8855247890182446678046) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 828747552983023628) (lf 1827019) (lf 1827019)) (node (lf 70927023743041) (lf 140747018862606) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 31337759285257) (lf 14228414548) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575583) (lf 123156577386536) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 13153894427) (lf 1876163) (lf 1876163)) (node (lf 3457321) (lf 747680004066017302) (lf 3457321) (lf 3457321))) (node (node (lf 88255274414891845003001860) (lf 8264925054926368129048) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259970569) (lf 116559910174766) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542568) (lf 1071957876786708536) (lf 128108541542568) (lf 128108541542568)) (node (lf 3539297) (lf 134152767569976) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 130856380121176) (lf 1204363)) (node (lf 31339370061863) (lf 8265006119719660945432) (lf 31339370061863) (lf 31339370061863)) (node (lf 14966907023) (lf 963869282075770932) (lf 14966907023) (lf 14966907023)) (node (lf 131957302050988) (lf 1130531063107223622) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 11476770955) (lf 89620801306654) (lf 9076626837863919976486) (lf 11476770955)) (node (lf 62126769446953) (lf 105563585773596) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804250415255) (lf 16107044940) (lf 135804250415255) (lf 135804250415255)) (node (lf 134706416615636) (lf 9076680864566774104072) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 117110136283283) (lf 116553870237750) (lf 9445777908613570691140) (lf 117110136283283)) (node (lf 499739) (lf 8265105202209998159902) (lf 499739) (lf 499739)) (node (lf 15101305045) (lf 16845488142) (lf 15101305045) (lf 15101305045)) (node (lf 3326211) (lf 9932406804) (lf 3326211) (lf 3326211))) (node (node (lf 972878684850667668) (lf 17046986878) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 140750441922744) (lf 963875884916981824) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564549) (lf 10402267172) (lf 7852564549) (lf 7852564549)) (node (lf 3473729) (lf 8560181045397803286550) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 91262686642212) (lf 9463472261)) (node (lf 89462576903014139050622984) (lf 8855401009271242670104) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 7718232147) (lf 117653516124214) (lf 7718232147) (lf 7718232147)) (node (lf 132507192058031) (lf 1099005862830047336) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1171471) (lf 10603749406) (lf 1153022668266995760) (lf 1171471)) (node (lf 64324987297813) (lf 131951865233436) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106505241) (lf 139654083887216) (lf 48934106505241) (lf 48934106505241)) (node (lf 139654554599638) (lf 8781713103371979554824) (lf 139654554599638) (lf 139654554599638))) (node (node (lf 7822230220957885309060) (lf 1144019866924638272) (lf 9076897081329353392216) (lf 7822230220957885309060)) (node (lf 1400987) (lf 7084333443002902364200) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 85222083559444) (lf 17114587351) (lf 17114587351)) (node (lf 3178773) (lf 1098959680723877908) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 6641539518842936737816) (lf 121506572181645) (lf 121506572181645)) (node (lf 116561454579844) (lf 1080981569856733270) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449927751) (lf 1130504672680280102) (lf 7449927751) (lf 7449927751)) (node (lf 3178833) (lf 15972810788) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4764917767) (lf 83567984533528) (lf 130849266073636) (lf 4764917767)) (node (lf 11745452171) (lf 8855148809891132719132) (lf 11745452171) (lf 11745452171)) (node (lf 102762974726248130400518164) (lf 1008911876090298432) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 70926084186217) (lf 118756383326216) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10671480967) (lf 105564659540032) (lf 1108013059601662000) (lf 10671480967)) (node (lf 65424633258007) (lf 1144008873956327454) (lf 65424633258007) (lf 65424633258007)) (node (lf 123159866671256) (lf 1130537656016338952) (lf 123159866671256) (lf 123159866671256)) (node (lf 141304358953199) (lf 8560181039900245147660) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 7895918115861830975622) (lf 123158389325900) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564735) (lf 105564391079976) (lf 1564735) (lf 1564735)) (node (lf 140752589652184) (lf 1130504671606538262) (lf 140752589652184) (lf 140752589652184)) (node (lf 3522847) (lf 91269531746326) (lf 3522847) (lf 3522847))) (node (node (lf 8191210140077751713934) (lf 864785696656195608) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 40136939708425) (lf 864786790799114286) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731139051561) (lf 118757658394672) (lf 57731139051561) (lf 57731139051561)) (node (lf 3277145) (lf 14496235568) (lf 3277145) (lf 3277145)))) (node (node (node (lf 40134926082057) (lf 107212853280796) (lf 1062977062656868388) (lf 40134926082057)) (node (lf 26941189316623) (lf 8264925057125391384604) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002017000365523092) (lf 131954281152576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753663541484) (lf 8560036922513145774088) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1220629) (lf 95668450951214) (lf 9445777902016500924472) (lf 1220629)) (node (lf 35737953542185) (lf 86866519310366) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056403) (lf 891797947766325260) (lf 2056403) (lf 2056403)) (node (lf 8657838145) (lf 882783596853886990) (lf 8657838145) (lf 8657838145))) (node (node (lf 10330428896601853558792) (lf 1080981565829988419) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114325151) (lf 1080959579624177710) (lf 17114325151) (lf 17114325151)) (node (lf 1892547) (lf 13288824902) (lf 1892547) (lf 1892547)) (node (lf 3162419) (lf 891795194289356822) (lf 3162419) (lf 3162419))) (node (node (lf 56628003266567) (lf 810731499434704920) (lf 56628003266567) (lf 56628003266567)) (node (lf 57730333745161) (lf 131953073193006) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 891820488761327684) (lf 7449976939) (lf 7449976939)) (node (lf 3309923) (lf 118760409858116) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 135253084520516) (lf 155653)) (node (lf 127005338427527) (lf 9371756720948718764056) (lf 127005338427527) (lf 127005338427527)) (node (lf 42336231399437) (lf 12080037940) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 1130533261996294212) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9740205152083657170950) (lf 963856087936163868) (lf 828753594659766310) (lf 9740205152083657170950)) (node (lf 61026049777679) (lf 810733699934355484) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426915254295) (lf 963886874261880904) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896691) (lf 972852292208689160) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801155093) (lf 98966985687092) (lf 8707755023276515573828) (lf 46732801155093)) (node (lf 106115288703145) (lf 7896071241543333707806) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810525) (lf 1062934733606715404) (lf 1810525) (lf 1810525)) (node (lf 141303419248833) (lf 1098956382188896270) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 84122774184073) (lf 1080987066810892384) (lf 84122774184073) (lf 84122774184073)) (node (lf 96718788228421268288241712) (lf 98967589847092) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990851) (lf 15570526312) (lf 1990851) (lf 1990851)) (node (lf 3408183) (lf 747680004737122326) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3342711) (lf 130857453863016) (lf 1089541)) (node (lf 57727112241161) (lf 10201137176) (lf 57727112241161) (lf 57727112241161)) (node (lf 130855441318030) (lf 117659824472116) (lf 130855441318030) (lf 130855441318030)) (node (lf 69826438324271) (lf 1130538759688732742) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 42333143932939) (lf 86866250981406) (lf 9076689888258703278118) (lf 42333143932939)) (node (lf 92487031301390908245950482) (lf 1008892084881031196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8191327264458147414166) (lf 8855446078252865290324) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134705476960436) (lf 9002902895471056437256) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 117108257235077) (lf 548918) (lf 9002983994349209714758) (lf 117108257235077)) (node (lf 1548467) (lf 9371954882630858309662) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 1130504671069667342) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 118757188632596) (lf 3547567) (lf 3547567))) (node (node (lf 253979) (lf 6420169582758764707864) (lf 253979) (lf 253979)) (node (lf 680003) (lf 11543347272) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 108862053597220) (lf 15638241477) (lf 15638241477)) (node (lf 3195205) (lf 8707908120375079010326) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 1044926379994693668) (lf 13221666949)) (node (lf 128105521160329) (lf 9371954879332323426328) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430134419) (lf 1008923970718318646) (lf 14430134419) (lf 14430134419)) (node (lf 17114718439) (lf 8707502788712033533960) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671480971) (lf 864783498371137576) (lf 1071964470836232240) (lf 10671480971)) (node (lf 134702591025301) (lf 756691603649003550) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691792317210438565960) (lf 137997836386312) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056427) (lf 9395634188) (lf 2056427) (lf 2056427))) (node (node (lf 30238650327059) (lf 116561319460936) (lf 9445840978799563292776) (lf 30238650327059)) (node (lf 4362575901) (lf 7084360464600666636328) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 882790749048438804) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 7305793440084505690132) (lf 3424537) (lf 3424537))) (node (node (lf 8117414155484147122316) (lf 7822131139562495524888) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630687883271) (lf 17047060606) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040927463) (lf 972868789379727398) (lf 16040927463) (lf 16040927463)) (node (lf 3375445) (lf 101166210285606) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11208302727) (lf 10201096216) (lf 972878680487821348) (lf 11208302727)) (node (lf 130304812884109) (lf 7084306414808068325404) (lf 130304812884109) (lf 130304812884109)) (node (lf 134705007239381) (lf 7896161332227578953792) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584194609) (lf 135249057988616) (lf 7584194609) (lf 7584194609))) (node (node (lf 9530605704) (lf 11544059980) (lf 1153055653616320560) (lf 9530605704)) (node (lf 93696104730989123407855638) (lf 8855220868584682405918) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765570287955020955674) (lf 16845471756) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9445881521099197104318) (lf 91268994875406) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1253401) (lf 1597516) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 1080956277062434856) (lf 4228309039) (lf 4228309039)) (node (lf 843843) (lf 2056228) (lf 843843) (lf 843843)) (node (lf 3309861) (lf 118757322850326) (lf 3309861) (lf 3309861))) (node (node (lf 1368227) (lf 1080958478770372632) (lf 1368227) (lf 1368227)) (node (lf 48933166964745) (lf 1080959575597318190) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282160193960348811304) (lf 138004682096688) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3539291) (lf 17180917808) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 129755660517446) (lf 1204357)) (node (lf 1035920284480454790) (lf 1008889885857595416) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5167947789) (lf 8265006135112823734324) (lf 5167947789) (lf 5167947789)) (node (lf 7315693645) (lf 1130537660042870852) (lf 7315693645) (lf 7315693645))) (node (node (lf 10268778629) (lf 10469531676) (lf 1098969576328527910) (lf 10268778629)) (node (lf 1071961176664260774) (lf 9371756723147742019612) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215151126) (lf 16107044936) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16309182643) (lf 1152996279987863560) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840614172431630340) (lf 12080021539) (lf 8560262135479863541828) (lf 83418980840614172431630340)) (node (lf 105565532881064) (lf 963857187447832606) (lf 105565532881064) (lf 105565532881064)) (node (lf 6510321693) (lf 1098963530625744908) (lf 6510321693) (lf 6510321693)) (node (lf 1157564758318907584) (lf 8707908115977032499214) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 119309428007063) (lf 15033172035) (lf 119309428007063) (lf 119309428007063)) (node (lf 11806492703664571351088) (lf 12081004596) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7315726437) (lf 16846274670) (lf 7315726437) (lf 7315726437)) (node (lf 3359035) (lf 1107967979624464406) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 135255768875116) (lf 4630585349)) (node (lf 31338833158153) (lf 1080947480969445400) (lf 31338833158153) (lf 31338833158153)) (node (lf 6510190665) (lf 131953475846196) (lf 6510190665) (lf 6510190665)) (node (lf 13503584177088541573166) (lf 1130533263338471512) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 11610988683) (lf 954849988058832926) (lf 9445777892120896274470) (lf 11610988683)) (node (lf 1089970077883973778) (lf 116558702215196) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9076798001593970114710) (lf 123159664394326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975031351) (lf 8707836055084459556872) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117110136348821) (lf 1008911880586788928) (lf 9445840960107865620550) (lf 117110136348821)) (node (lf 1564851) (lf 810742502201393192) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 1130531059349127182) (lf 6376054815) (lf 6376054815)) (node (lf 3293449) (lf 134150351650836) (lf 3293449) (lf 3293449))) (node (node (lf 1269899) (lf 702645109854011416) (lf 1269899) (lf 1269899)) (node (lf 1728707) (lf 139649520484424) (lf 1728707) (lf 1728707)) (node (lf 1099008067021611204) (lf 127553751547940) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3342661) (lf 393252) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1543577607) (lf 83566507876376) (lf 1153012772662198308) (lf 1543577607)) (node (lf 1044936279962468488) (lf 6198817663272125448220) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327403610181) (lf 1080987063388209206) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974385) (lf 82472499068936) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 1144006675268616232) (lf 1044943972181000240) (lf 11745222791)) (node (lf 9002857885867424759956) (lf 783720903766032414) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509721) (lf 882790748243132424) (lf 123709622509721) (lf 123709622509721)) (node (lf 1711438234393477180) (lf 129751768203276) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 118207768879251) (lf 1335368) (lf 118207768879251) (lf 118207768879251)) (node (lf 499741) (lf 864783491727278120) (lf 499741) (lf 499741)) (node (lf 141302345490649) (lf 1130537656821645332) (lf 141302345490649) (lf 141302345490649)) (node (lf 3473693) (lf 9445624759837960749076) (lf 3473693) (lf 3473693))) (node (node (lf 10551960982613777399830) (lf 9371657641756916432920) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12027736550504384708614) (lf 95662343897134) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577847527) (lf 1130533259983028262) (lf 16577847527) (lf 16577847527)) (node (lf 3490133) (lf 130853024677926) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13355835527) (lf 878288799225069596) (lf 972885277557686308) (lf 13355835527)) (node (lf 1062952877763674252) (lf 94568469413916) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134704738771093) (lf 8265105220901695832128) (lf 134704738771093) (lf 134704738771093)) (node (lf 8657969201) (lf 972852292208590856) (lf 8657969201) (lf 8657969201))) (node (node (lf 1147016) (lf 123156845822019) (lf 8707746009480191049784) (lf 1147016)) (node (lf 1515577) (lf 810734799177547806) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 1130494775330652172) (lf 2056413) (lf 2056413)) (node (lf 8658083937) (lf 118756785979406) (lf 8658083937) (lf 8658083937))) (node (node (lf 31337759301641) (lf 1008922871206674499) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523341871) (lf 116559507521576) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 2056240) (lf 1892581) (lf 1892581)) (node (lf 3227943) (lf 134150485868566) (lf 3227943) (lf 3227943))) (node (node (lf 10773132748219717271556) (lf 783709901670432792) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 4899512329) (lf 11677564974) (lf 4899512329) (lf 4899512329)) (node (lf 131957033582820) (lf 1130522266074546232) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440993) (lf 127555697705016) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 140750776959046) (lf 1204359)) (node (lf 31338833174565) (lf 864774696439644184) (lf 31338833174565) (lf 31338833174565)) (node (lf 16040681671) (lf 954862082686779444) (lf 16040681671) (lf 16040681671)) (node (lf 131957302051044) (lf 972886381565771846) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1138699) (lf 756694358199435294) (lf 7305739406784581795878) (lf 1138699)) (node (lf 35737416622121) (lf 7896071240443822080028) (lf 35737416622121) (lf 35737416622121)) (node (lf 122610110881991) (lf 14362001484) (lf 122610110881991) (lf 122610110881991)) (node (lf 13724904574675183108148) (lf 8560172030501967134728) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108257235091) (lf 105564055535670) (lf 9445705851019532632132) (lf 117108257235091)) (node (lf 864792845361676440) (lf 963857187447865374) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 761933) (lf 698140415144149006) (lf 761933) (lf 761933)) (node (lf 3227907) (lf 6124994653782087483412) (lf 3227907) (lf 3227907))) (node (node (lf 119309428007049) (lf 16107044931) (lf 119309428007049) (lf 119309428007049)) (node (lf 1153027620231151800) (lf 1409078) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 17181139072) (lf 7852630117) (lf 7852630117)) (node (lf 3375425) (lf 8560172038198548529174) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 140753461313646) (lf 2483200005)) (node (lf 57728186064937) (lf 116558433779736) (lf 57728186064937) (lf 57728186064937)) (node (lf 184725470281800) (lf 1080969471201902646) (lf 184725470281800) (lf 184725470281800)) (node (lf 132507192090799) (lf 1130533264412213352) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11611119757) (lf 1080953531370700830) (lf 891813885987192880) (lf 11611119757)) (node (lf 31339638464533) (lf 9371909845535072895004) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106603545) (lf 131956428636256) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310323415) (lf 9003056017858387312648) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7822230220957885309074) (lf 12885450816) (lf 9076843038133824847960) (lf 7822230220957885309074)) (node (lf 1466539) (lf 1080958479844114472) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 698140415546802196) (lf 17114603743) (lf 17114603743)) (node (lf 3162383) (lf 1062930883167944724) (lf 3162383) (lf 3162383))) (node (node (lf 10478164998020038606860) (lf 9371648634557661675544) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926681115941660810297348) (lf 1409100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 138004682096676) (lf 7047274567) (lf 7047274567)) (node (lf 3293511) (lf 14496235556) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617368583) (lf 89620398800920) (lf 118753161773092) (lf 2617368583)) (node (lf 11745468587) (lf 711654507863588892) (lf 11745468587) (lf 11745468587)) (node (lf 102762974726248130400632900) (lf 1144046255204073526) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211049) (lf 101164197019656) (lf 7584211049) (lf 7584211049))) (node (node (lf 1433743) (lf 98967589773364) (lf 1108004263508508720) (lf 1433743)) (node (lf 31339772698647) (lf 94568603779102) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008925627905638552) (lf 1130531058946473992) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 14093889002893308837950) (lf 7305793435686459179020) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 118208171532435) (lf 116553870311491) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058221) (lf 7822284270745919422504) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942040) (lf 85222217777174) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408159) (lf 8781713109969049321492) (lf 3408159) (lf 3408159))) (node (node (lf 999886538786652302) (lf 783720903363379224) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4899528773) (lf 1080959575597170734) (lf 4899528773) (lf 4899528773)) (node (lf 16577781927) (lf 138001863180336) (lf 16577781927) (lf 16577781927)) (node (lf 3424599) (lf 12348489776) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7305658333200028598407) (lf 85766403702812) (lf 1044943972181000228) (lf 7305658333200028598407)) (node (lf 26941189349415) (lf 7084333436405832597532) (lf 26941189349415) (lf 26941189349415)) (node (lf 8117540287063797563540) (lf 8855446067257749012544) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347177) (lf 6789149491433807593480) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013723795) (lf 1409091) (lf 9002902921859335503928) (lf 12013723795)) (node (lf 35737953558569) (lf 98966650126366) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056415) (lf 1130504670935449612) (lf 2056415) (lf 2056415)) (node (lf 70927023611969) (lf 747675606019506190) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 48929945329673) (lf 14227767363) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114341567) (lf 131952670539816) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 13154607172) (lf 1876131) (lf 1876131)) (node (lf 3178801) (lf 82466593603606) (lf 3178801) (lf 3178801))) (node (node (lf 10773348927598900822020) (lf 8855220865286147522584) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047159881) (lf 117659421818926) (lf 7047159881) (lf 7047159881)) (node (lf 131957033582760) (lf 1130534360702631992) (lf 131957033582760) (lf 131957033582760)) (node (lf 3162467) (lf 135252279214136) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335435) (lf 3178869) (lf 134154915053656) (lf 1335435)) (node (lf 26940786663433) (lf 8855301930079440338968) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040648847) (lf 1008905279020564532) (lf 16040648847) (lf 16040648847)) (node (lf 130307833233580) (lf 1130533262130511942) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 13624254603) (lf 864780749256523806) (lf 7969876236634862157862) (lf 13624254603)) (node (lf 1369155862660497448) (lf 9371810766343270563868) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 135804116164807) (lf 17046683724) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706416615604) (lf 9445615746041636225032) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 86321931657349) (lf 123156241842230) (lf 9076870048736472842308) (lf 86321931657349)) (node (lf 516147) (lf 8855401012569777553438) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 85221680906254) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 9932505108) (lf 3350935) (lf 3350935))) (node (node (lf 7969822186296669536392) (lf 17046683715) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140750441906360) (lf 1008911881190768704) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852564517) (lf 16844718116) (lf 7852564517) (lf 7852564517)) (node (lf 3506497) (lf 8707754997987748134934) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 828753594659684388) (lf 10000343173)) (node (lf 89464347826477860678582308) (lf 117657945423896) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14430150867) (lf 589878) (lf 14430150867) (lf 14430150867)) (node (lf 17114734831) (lf 1130534364192292972) (lf 17114734831) (lf 17114734831))) (node (node (lf 25840603750411) (lf 13087522846) (lf 891820483057057840) (lf 25840603750411)) (node (lf 93091568025198314593337364) (lf 139648446742556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287332425) (lf 698134917183275016) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805928259798) (lf 9003074032256896827400) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1237015) (lf 1144021520621748288) (lf 8781713156148537688168) (lf 1237015)) (node (lf 2056363) (lf 783718698971414568) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 137998641692692) (lf 14967038111) (lf 14967038111)) (node (lf 3195157) (lf 1153002877057630228) (lf 3195157) (lf 3195157))) (node (node (lf 846763051944411276) (lf 711652307632373784) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125357547602052) (lf 14362706006) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449927719) (lf 882796796832153638) (lf 7449927719) (lf 7449927719)) (node (lf 3211601) (lf 16375513124) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4765048839) (lf 954852741401444376) (lf 134148203610148) (lf 4765048839)) (node (lf 15772016811) (lf 86871887822876) (lf 15772016811) (lf 15772016811)) (node (lf 119311307530437) (lf 12885491776) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584194665) (lf 127552476479496) (lf 7584194665) (lf 7584194665))) (node (node (lf 11745222791) (lf 107215270019136) (lf 1153049056546455600) (lf 11745222791)) (node (lf 65425170161703) (lf 783713200205316126) (lf 65425170161703) (lf 65425170161703)) (node (lf 778333) (lf 698139315498287116) (lf 778333) (lf 778333)) (node (lf 141304358953151) (lf 8707836057283482812428) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 963857191877664914) (lf 131954482479180) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4362592311) (lf 92364077596712) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 882790749182656534) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 10066722838) (lf 3178789) (lf 3178789))) (node (node (lf 303139) (lf 94568201125912) (lf 303139) (lf 303139)) (node (lf 5973286983) (lf 8265006131814288850990) (lf 5973286983) (lf 5973286983)) (node (lf 62129453998121) (lf 138003205521456) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359067) (lf 15570108464) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740061028098481635332) (lf 107212853313564) (lf 1071984262045827108) (lf 9740061028098481635332)) (node (lf 61026184060967) (lf 8855220867485170778140) (lf 61026184060967) (lf 61026184060967)) (node (lf 9003002018649834291348) (lf 9372026958916594040896) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140753663541480) (lf 8707610875103090622472) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 15944596496403) (lf 95668450983982) (lf 8781713129760258621496) (lf 15944596496403)) (node (lf 35737953542169) (lf 1008893184392478750) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728667) (lf 1130512367516958732) (lf 1728667) (lf 1728667)) (node (lf 70926084087873) (lf 891790796242845710) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 10330573028832560988180) (lf 14362632278) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1144019871287591070) (lf 11678351406) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1892515) (lf 16845946950) (lf 1892515) (lf 1892515)) (node (lf 3277107) (lf 1044917583901655062) (lf 3277107) (lf 3277107))) (node (node (lf 88859811084653856798556166) (lf 7084360455804573614104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 139649654702126) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 972885282054144068) (lf 16040960235) (lf 16040960235)) (node (lf 3342691) (lf 127556503011396) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 548869) (lf 3342697) (lf 140750642741316) (lf 548869)) (node (lf 783718705347707014) (lf 864774695634255896) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 59928551710733) (lf 1144013269854765108) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 1071964473856475204) (lf 1941613) (lf 1941613))) (node (node (lf 9740205152083657170948) (lf 1008892084880957468) (lf 882796790993518630) (lf 9740205152083657170948)) (node (lf 131403384971407) (lf 7896017197248293535772) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426780905495) (lf 14227767368) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 1044909887320358920) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004465157) (lf 864790095440904244) (lf 9002902928456405270596) (lf 29139004465157)) (node (lf 106115288703129) (lf 8265006123018195828766) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321749) (lf 1130533258238197772) (lf 6510321749) (lf 6510321749)) (node (lf 141304291786976) (lf 1107963581577854990) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 101715094462613) (lf 1080987068958376032) (lf 101715094462613) (lf 101715094462613)) (node (lf 11806492703664705601592) (lf 954862088592457780) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990819) (lf 16846225512) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 828744798566744086) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3449251) (lf 134155988795496) (lf 872488965)) (node (lf 31339370061861) (lf 954846689524023320) (lf 31339370061861) (lf 31339370061861)) (node (lf 130856783528078) (lf 9371909858729212428340) (lf 130856783528078) (lf 130856783528078)) (node (lf 69826438291503) (lf 1153059506604736582) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 42333143932933) (lf 89620801486878) (lf 8560262118987189125158) (lf 42333143932933)) (node (lf 12148170899) (lf 10469605404) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 123159530176596) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 9076689871766028861448) (lf 2023543) (lf 2023543))) (node (node (lf 117110136316053) (lf 1597494) (lf 9445705852119044259910) (lf 117110136316053)) (node (lf 1548459) (lf 131951999451166) (lf 1548459) (lf 1548459)) (node (lf 8523620447) (lf 882790748645785614) (lf 8523620447) (lf 8523620447)) (node (lf 3358983) (lf 127553281785876) (lf 3358983) (lf 3358983))) (node (node (lf 1286299) (lf 6641530511643681980440) (lf 1286299) (lf 1286299)) (node (lf 1614019) (lf 116559775957064) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 138001997414436) (lf 16443613413) (lf 16443613413)) (node (lf 3227973) (lf 9076843001849941131286) (lf 3227973) (lf 3227973)))) (node (node (node (lf 882786900221427845) (lf 734172511369134104) (lf 1062940778772611108) (lf 882786900221427845)) (node (lf 101166412513416) (lf 131951596797976) (lf 101166412513416) (lf 101166412513416)) (node (lf 16309182611) (lf 1080981565829988406) (lf 16309182611) (lf 16309182611)) (node (lf 16040911023) (lf 81372987424776) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 92369916067880) (lf 1098986069003108400) (lf 11745222795)) (node (lf 134702859460757) (lf 8264898036627138740254) (lf 134702859460757) (lf 134702859460757)) (node (lf 12691760790363645214744) (lf 1130494775062216712) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8658002029) (lf 101164465455116) (lf 8658002029) (lf 8658002029))) (node (node (lf 47830836371475) (lf 117660831105096) (lf 9003083094431732973676) (lf 47830836371475)) (node (lf 532541) (lf 810740296735686696) (lf 532541) (lf 532541)) (node (lf 6510338137) (lf 1044920335634071572) (lf 6510338137) (lf 6510338137)) (node (lf 3375389) (lf 8560172037099036901396) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 8264852997332330070040) (lf 1302559) (lf 1302559)) (node (lf 12027736550504451858498) (lf 8855247898978539700270) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577798375) (lf 1130522264866586662) (lf 16577798375) (lf 16577798375)) (node (lf 3391829) (lf 107763280150566) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355786375) (lf 13087473688) (lf 1044936275599491108) (lf 13355786375)) (node (lf 103365704237196) (lf 7822176177757792567324) (lf 103365704237196) (lf 103365704237196)) (node (lf 121510599237781) (lf 8855392024062220468288) (lf 121510599237781) (lf 121510599237781)) (node (lf 8657969257) (lf 140746616209416) (lf 8657969257) (lf 8657969257))) (node (node (lf 9530605704) (lf 13087637580) (lf 1153056753127964720) (lf 9530605704)) (node (lf 93696104703966975552176150) (lf 95668115193886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827037) (lf 85221546688524) (lf 1827037) (lf 1827037)) (node (lf 9408965512754617893054) (lf 9529851918) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 13745439023113) (lf 139646433067075) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309023) (lf 11274879016) (lf 4228309023) (lf 4228309023)) (node (lf 942187) (lf 11141341222) (lf 942187) (lf 942187)) (node (lf 3326245) (lf 127553416003606) (lf 3326245) (lf 3326245))) (node (node (lf 1400995) (lf 11543969816) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 11677532206) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960214593576) (lf 138005084799024) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3318163) (lf 107764488110136) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 130855172161606) (lf 1335429)) (node (lf 1035923583015338118) (lf 1080947480969265176) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315496973) (lf 8855301945472603127860) (lf 7315496973) (lf 7315496973)) (node (lf 13429734148749317144652) (lf 1107993268392067099) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11342520453) (lf 13087506460) (lf 1107976775717486630) (lf 11342520453)) (node (lf 1071952929991475342) (lf 85767007682588) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103367511432038389123694614) (lf 17046683720) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9224480056519836713138) (lf 7231952413996934955016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840616371656237060) (lf 12080930868) (lf 8707836088069808390212) (lf 83418980840616371656237060)) (node (lf 105565532881048) (lf 10603790366) (lf 105565532881048) (lf 105565532881048)) (node (lf 6241820749) (lf 1130537656284774412) (lf 6241820749) (lf 6241820749)) (node (lf 141303352131776) (lf 9445804900524521013262) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 101715094446217) (lf 15033983072) (lf 101715094446217) (lf 101715094446217)) (node (lf 141300197744825) (lf 1144013272942362676) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852597349) (lf 16846323828) (lf 7852597349) (lf 7852597349)) (node (lf 3391803) (lf 7231952421693516349462) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 140753327095916) (lf 1409392645)) (node (lf 57728185999397) (lf 10201169944) (lf 57728185999397) (lf 57728185999397)) (node (lf 7583932489) (lf 139650057355316) (lf 7583932489) (lf 7583932489)) (node (lf 13503584177088541540398) (lf 1071975468972752984) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 95118293049483) (lf 963857187447791646) (lf 8781713119864653971494) (lf 95118293049483)) (node (lf 1482805) (lf 9371900838335818137628) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 131955757547606) (lf 1777753) (lf 1777753)) (node (lf 13798732086116386390102) (lf 8781623031379431981064) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 117110136283269) (lf 1008911876090257472) (lf 8707908156658962727000) (lf 117110136283269)) (node (lf 1564843) (lf 94569274720296) (lf 1564843) (lf 1564843)) (node (lf 8523603999) (lf 1071941932995690510) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 135249863294996) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 8264843990133075312664) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 117659287601228) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 138004279394340) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 12348489764) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 89620398653464) (lf 101158828245028) (lf 2617319431)) (node (lf 1044936279962468488) (lf 774706007795548188) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933972254741) (lf 15033172022) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946281) (lf 9127100424) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171591) (lf 95669055676462) (lf 1062958370958917680) (lf 1171591)) (node (lf 1098979476296319124) (lf 810742501530304542) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709622493337) (lf 1130511267736879112) (lf 123709622493337) (lf 123709622493337)) (node (lf 1711431637323710524) (lf 135249326424076) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 87421443301511) (lf 589891) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953559221) (lf 92363809013800) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474265) (lf 1130538756333289492) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490077) (lf 8707908119275567382548) (lf 3490077) (lf 3490077))) (node (node (lf 10551960982613777399822) (lf 756688305114120216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503909063) (lf 95662612332590) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 1071947981182058534) (lf 16040911047) (lf 16040911047)) (node (lf 3539285) (lf 134151559610406) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11208417415) (lf 783715955829489692) (lf 1044942872669356068) (lf 11208417415)) (node (lf 1062952877763674252) (lf 963864888726962204) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121510330671253) (lf 8855401031261475225664) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107241) (lf 1062924286098178056) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1543675923) (lf 131952939393136) (lf 8781532985775163473976) (lf 1543675923)) (node (lf 35737953558581) (lf 810734799445983262) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 85221546786828) (lf 1810587) (lf 1810587)) (node (lf 8658083905) (lf 130851414065166) (lf 8658083905) (lf 8658083905))) (node (node (lf 48929945346057) (lf 1080980466318344259) (lf 48929945346057) (lf 48929945346057)) (node (lf 8523341855) (lf 117659019165736) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 12349300792) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 135249997512726) (lf 3309863) (lf 3309863))) (node (node (lf 10773348927599102173218) (lf 783709903146827800) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 57730333745221) (lf 1144009971320061998) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992019110461608) (lf 1130531062167699512) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490145) (lf 129754720993336) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335431) (lf 3309935) (lf 127557845188696) (lf 1335431)) (node (lf 22542605918217) (lf 7822284261949826400280) (lf 22542605918217) (lf 22542605918217)) (node (lf 13624729743) (lf 12080185396) (lf 13624729743) (lf 13624729743)) (node (lf 1080994218402152620) (lf 1130522267014070342) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1006739467) (lf 94568603738142) (lf 8560118003799113007142) (lf 1006739467)) (node (lf 62125695688745) (lf 8265006121918684200988) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804250415303) (lf 15033172044) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706483601589) (lf 8707745983091911983112) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516339626131) (lf 105557613084726) (lf 8707908145663846449220) (lf 99516339626131)) (node (lf 516157) (lf 10603823134) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 1130485979371716622) (lf 6241755165) (lf 6241755165)) (node (lf 3260675) (lf 675621311187435540) (lf 3260675) (lf 3260675))) (node (node (lf 828746454143238280) (lf 16107724912) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231151800) (lf 139649520484406) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 17181925504) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 8707745990788493377558) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 135256305746036) (lf 4630683653)) (node (lf 57727649128457) (lf 9371900836136794882072) (lf 57727649128457) (lf 57727649128457)) (node (lf 184725470445640) (lf 12885426230) (lf 184725470445640) (lf 184725470445640)) (node (lf 140203907735783) (lf 1071984265065775208) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 95118293049477) (lf 1080950779504255006) (lf 1044936275599491120) (lf 95118293049477)) (node (lf 64325255864357) (lf 8855446047466539712540) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348809) (lf 9372026976508780085344) (lf 53332287348809) (lf 53332287348809)) (node (lf 1144050111280365782) (lf 9076842994153359736840) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 7822230218758660702340) (lf 13087801408) (lf 9445777919608686968920) (lf 7822230218758660702340)) (node (lf 1466523) (lf 11544100904) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 9932333076) (lf 15101321375) (lf 15101321375)) (node (lf 3244303) (lf 8707610881700160389140) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663780156267462668) (lf 774706007527112728) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681115943859833552900) (lf 139649520484428) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 138005084799012) (lf 7047274535) (lf 7047274535)) (node (lf 3342663) (lf 15570108452) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764852231) (lf 83567716098072) (lf 127550328537124) (lf 4764852231)) (node (lf 11611234443) (lf 711654508132024348) (lf 11611234443) (lf 11611234443)) (node (lf 102762089264516544363790356) (lf 17046683702) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 107761266884616) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671480971) (lf 11543273526) (lf 1062977062656868400) (lf 10671480971)) (node (lf 65424767508519) (lf 1080958479173025822) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311374647448) (lf 1130533257969762312) (lf 119311374647448) (lf 119311374647448)) (node (lf 14093889002892771967038) (lf 7969876222341210996748) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 118208171532423) (lf 117653516156995) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685058205) (lf 7896071247040891846696) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668572) (lf 747682760361295894) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440927) (lf 9003074038853966594068) (lf 3440927) (lf 3440927))) (node (node (lf 999903581552459926) (lf 810742501127651352) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933166964805) (lf 11677384750) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 108862053597232) (lf 15503777959) (lf 15503777959)) (node (lf 3539287) (lf 13153894448) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1122313) (lf 864776894858919964) (lf 1062958370958917668) (lf 1122313)) (node (lf 26941189349391) (lf 783712102170083356) (lf 26941189349391) (lf 26941189349391)) (node (lf 9003002018649834406036) (lf 123158187999296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153054011731837160) (lf 7231871349203642138632) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161207443) (lf 95668450803758) (lf 9076689898154307928120) (lf 14161207443)) (node (lf 35737953558553) (lf 864777994169139230) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826971) (lf 882790748511567884) (lf 1826971) (lf 1826971)) (node (lf 8657969249) (lf 78068547092494) (lf 8657969249) (lf 8657969249))) (node (node (lf 48932092846101) (lf 14228676692) (lf 48932092846101) (lf 48932092846101)) (node (lf 12819226783) (lf 139649252048936) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 16845930564) (lf 1925351) (lf 1925351)) (node (lf 3211569) (lf 828744798566645782) (lf 3211569) (lf 3211569))) (node (node (lf 1368103) (lf 95667712540696) (lf 1368103) (lf 1368103)) (node (lf 5973286921) (lf 8855446057362144362542) (lf 5973286921) (lf 5973286921)) (node (lf 131957033566376) (lf 1130537659237564472) (lf 131957033566376) (lf 131957033566376)) (node (lf 3195235) (lf 140749837434936) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597579) (lf 3277173) (lf 135254426697816) (lf 1597579)) (node (lf 57727649128487) (lf 105563317338136) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040845455) (lf 12080218164) (lf 16040845455) (lf 16040845455)) (node (lf 131957302001836) (lf 1071965573368102982) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 11476787339) (lf 864777994370547742) (lf 8560172046994641551398) (lf 11476787339)) (node (lf 11216124835161333678120) (lf 10469572636) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 118211661586583) (lf 8855401042256591503444) (lf 118211661586583) (lf 118211661586583)) (node (lf 134706416484532) (lf 7969885227341442498568) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 99516339658901) (lf 123151745310774) (lf 8560262136579375169606) (lf 99516339658901)) (node (lf 516123) (lf 117658348077086) (lf 516123) (lf 516123)) (node (lf 14832803997) (lf 747682759824424974) (lf 14832803997) (lf 14832803997)) (node (lf 3416479) (lf 101165002326036) (lf 3416479) (lf 3416479))) (node (node (lf 972878684850667656) (lf 17047249022) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 565315) (lf 1080969475228827712) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 138001057775652) (lf 6778560549) (lf 6778560549)) (node (lf 3522881) (lf 8560262110191096102934) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 882796790993436708) (lf 13221568645)) (node (lf 101716168335497) (lf 9371909843336049639448) (lf 101716168335497) (lf 101716168335497)) (node (lf 16309199059) (lf 117653516156982) (lf 16309199059) (lf 16309199059)) (node (lf 140203907735727) (lf 1130537662727225452) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 25840603750407) (lf 1144003926154002462) (lf 972885277557686320) (lf 25840603750407)) (node (lf 101716973740181) (lf 774711505487986718) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287332377) (lf 1130480481410842632) (lf 53332287332377) (lf 53332287332377)) (node (lf 139654554501334) (lf 9445795890026731372552) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 30238650343447) (lf 5100863523) (lf 9003074085033454960744) (lf 30238650343447)) (node (lf 9224227824150015983770) (lf 8264925063722461151272) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2089183) (lf 747682760227078164) (lf 2089183) (lf 2089183)) (node (lf 3227925) (lf 7305739396888977145876) (lf 3227925) (lf 3227925))) (node (node (lf 990878240020267148) (lf 7084261376612771282968) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276495052932) (lf 1080987067414872160) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798663) (lf 1130511269750145062) (lf 7986798663) (lf 7986798663)) (node (lf 3244369) (lf 16509747236) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79187223900077411688054791) (lf 954846689523949592) (lf 140746078683172) (lf 79187223900077411688054791)) (node (lf 15771984011) (lf 9371657643955939688476) (lf 15771984011) (lf 15771984011)) (node (lf 134704738771155) (lf 954868679756578880) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129722695729) (lf 129751499767816) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745353871) (lf 11543314467) (lf 1099008059235991600) (lf 11745353871)) (node (lf 65424633159703) (lf 783713201681711134) (lf 65424633159703) (lf 65424633159703)) (node (lf 761883) (lf 1130484879725854732) (lf 761883) (lf 761883)) (node (lf 9445881521099734106334) (lf 5534689832924518449166) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 963853893275631750) (lf 622627) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362592303) (lf 954855485617012776) (lf 4362592303) (lf 4362592303)) (node (lf 827459) (lf 1130534358420930582) (lf 827459) (lf 827459)) (node (lf 3195173) (lf 101165136543766) (lf 3195173) (lf 3195173))) (node (node (lf 319523) (lf 94568201158680) (lf 319523) (lf 319523)) (node (lf 7047028807) (lf 8855301942174068244526) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960349040680) (lf 127553751547952) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391835) (lf 15838576688) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205143286557491204) (lf 954852741669879836) (lf 1099005860212703268) (lf 9740205143286557491204)) (node (lf 61026184060943) (lf 95667980976156) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761367) (lf 139650862661696) (lf 1761367) (lf 1761367)) (node (lf 140753663525096) (lf 9002758780282980319240) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 29139004465171) (lf 1008901984982138926) (lf 9445831945212029468728) (lf 29139004465171)) (node (lf 31339638497305) (lf 1080950779504148510) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056395) (lf 1130522263121756172) (lf 2056395) (lf 2056395)) (node (lf 141304358904033) (lf 972855590743474190) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 84628054252196339615170568) (lf 14362001475) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1581121) (lf 98967589666868) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 14496235547) (lf 1990891) (lf 1990891)) (node (lf 3424565) (lf 1071939182068531222) (lf 3424565) (lf 3424565))) (node (node (lf 88859811120682653817520134) (lf 8264952076524132401176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1925323) (lf 98961147215924) (lf 1925323) (lf 1925323)) (node (lf 15906726091) (lf 1130522266879852612) (lf 15906726091) (lf 15906726091)) (node (lf 3178857) (lf 129755526299716) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p31665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a9e3a48754a54b107407552a3837204e20ffc1df0b820b7c0ff52a1808a0efa94fc1df0b8607fa917c1df02da0b549178084a53b11ac8fd529b84f607f294cc7930f6e48d22dfc3a10b7e12041e5529786f6150c0eb4807900e1dc2181c2d505720c0c93547a38fce1dba389c7130f454a562f19293a4161ffa948c27d03f94a3e2bf869a89570e7c2cd844d076912a625484f109554a361288b66a51710f42535289889e0ed2943c5ab08d220ba8b6c3a722d9201e3c988070bbd4a162df848707954a0e92f8051100a020c396c7e70e594a060c58063012549fe2e9806707a549f62d185f28f1707743c5527b8d360aa430f526b83be49aa93cc37522a549de0ef82d7044607fc91185e4a4eb1db439bc8230e6d49ce2c2857924e312641e9526f801a002c0ac526d8016056a935c5b700b207fa169c12f059f0b4c19282cea4d3146c2988552a35f01cc8d752678242147c23b52658a66155a931c53f0c7a1b7a8dcc379237105e61a38b8082c3058478f81751fd505860b981791e4905760b0801502b949861b0852923e93c46501830118211a963528f251fd605a47b246a58d4a3c7c0b88f108d4b05dc0b58f5e8d3f1a4c556461f8d4a15c434f461b8c3e15bc30d525f8b6a178a231c4630a054976342869ca4b71a142d5869c81af035c01149bb937e26ec17789bca4b303c40ad525789ea108a92ac793100d494e2db805d0bc61c4c3ff46db8d0a1b6a928c0f1026d493e29c85028d7f1b0438546bb8d7615e435f524d82324912107c1e50baa083a925c371237d156e273855aa49314cc2a9855b89d610822acc55b09ce1562923c2e5104f21043c3c8270f0d1b6e2e686db0d710f061d385ab0782147c238838ca48b147c1c652438c7a1c2a0ecc37703b1070e0d381c2a48314dc2a9443f887e1a3a91fc1e704ae008a90dc5bf00a20f2490d8084a43b014490e523da2aa0c2c098523b85ae07fa91cc371072548de06780ea8e271c4c3d783c8a46b170c1e4c3a1079148ce3b1881f902a207a918c3290676099a851c1e50ba2162273dd0a31d42017473d50a3809e0144851522f83fe48b68b48728892703dc2498448a45714cc211522981021d7e3af882b0e551de64118778a44f1784912c1fd244745a43ff47c18fce1f02910c8290ee9487e90587baa43b0e841e4808124371ebc4148728a4330fe41ef8cd0a42f09541454df79bee0ad46a6521580c2108a909c455242320cc3e4c8270f9120be1d3803f077d1c7e417871f0fd6152a907c345070d0ece1cf83b2a41b0e841e3520b90521eba904d20924163f2c1098fb6a41708ac10f8faaa4133eb47ee82191f8507c60ee81f0a40f0184902c0670845480e2e285eca4030e7c2c883eb076547fe3998760a3fb14cc2a9478b856a164c01a81f286070c0c3b488290f1547ee0788132a3f3150c1bd86e4a3eb47d42a551f7834a0d9c09f81cca3b30d7c8ec51f5871247ce3f787f10f39075e0d481d6891b12343908756a3e332d465bc6eb19710e761ce8c790dd631d21cec6f90dde32da09dc1a30a9611440d94135826a003409d439b873a0c8c1cd51ef808a0eea8f6c6d723d720ec3f44745904e1d128f4c3790dcd479e2d283b8a3cb195c2d885e4a3c7164c0f851e188da13528efc49707a547762e5820ca3b7168c2f751d9868e0e228ebc0f102bd1b9e36086e6a3ab16a41dc4d31a3aa178a39ec82b0e79203e414880e9a5f34c46978502a3ab474c40047ab8fce1eaa8e9c82b0ebd1f6e34286bc8ecf0abc187471d8e3a1d9a050c1ad01411f5640a87da8ea71f543a951c3a3861d4a8e8c6210521473e360820f0ba2175437351cd8baa08328e5c1e5041d03d607a8158a39303c40ac51c781be0a428e2c3590381470e41e87e8825704ac08c8022824b04540928022a383037c8dfc2550521070628f81c0a37b1ad42c451bb8616464a0ecc5410352037c0ec51b98d8214fc32486e4a36f07942eb820ea36b0d4c1cc473390461cca8d9ca4b06162dda8d6c1a7235946c63d48741902a1d02405c82310151e06342869a8e4b1c943c047a590561e928d7c5d704191f4641e87d08fab20f441647218e421f528d6c353038546ae3d587e70ec91dfe3bf88270e9546a60a8819ea34f09548c346e18d821b828d2c7a5105620025edc36306da2f6a8d1c77f104e20ca8d0c2550519467e2e385eca33b168c34e85790bd917de2b686b88beb17d42b685f6a3371c8c41b51998146181c8c751978b9a1ae28cac83b1059464e1a88392a2a70c1c8a9519183ce07a419f518f84aa09b215fc199057e067a8c6d179070d462e3cb874990621d228c4d1790709461e1aa8266a30b0eac1d68502a30710e4246518181f61a4423b517f84aa0d5419f517d834614640d9517b81f605f28bcd15f0f2d45de1ab9175823e0e328b9c1f91f8545c628c86caa2df049c0d0516d8b560efa8b5c75d22d320a43b45167908a0e143cfc7250f3d1fd638987f50ad545960788022a2c706a40ec5161887a11da8afc831105d45763ca915b907a1d4a8acc8430eb31fc43ac483b907a20ea8abc0a304d945561829153869e0e4a8a8c35504d11d3e1c4883b107a1e52391c7230e9d07060d3812103810e360d381c087170e3418b838aa29f068c2868345036545360d2852906c207328a5c6050676140a8a4c3ff0841) (ReplayFast.packedGroup 6 0x3bfc2408f06a68f3ed40af80f11e3605dc512533f80c64a6e1e988091062173c77191e39f6e3eac7df91e31f75475e031933f0316475c0319347267e062c94d534989e213e4211529b905210942e2928902be03dc94d534780c60bb4124934590624d0e7db83df1f654cfe1768063267e20a49a0cfb507ba3eca99fc249106220f299ec0ab00454cee91a85c304f64c4299cc70507354cde29b9162a66b14740df5073818249d40fe483d907a41cc1ef9078a63b48d42e1827b04364c463db877103f94bde33985f4a5ab4b5482b821b20894b561118235207541668fe8533265141462e8820a8f670f243d987bf086e3cce2a284d88f6341547998ef720ae015c32e85b5079241643d8931b0f4a41442c8803725aa0ed2976d0530cd641d295fc6650572280294dc5ed09ae136495f85a30a3611ea944c6732507135c26c92778a364992917c1c702b9489e2a0837b22c547963a08008a3c7015440ac6551029473e2a09162a29716842f6483d87ea0f7483a48318bae0f4a414c5c907a5208e8fe8533263904ee286813a8edb0e9c3b6481b8baa1ae2315c0550c5520562db92768ffb0f9c94147fb844248ba3fcc5b7244d1fc62db91e48fdf16dc98847e783ca473a3f2c6c522951f8e02592f68fc3194c97647a3809e4a6a1dbc05d0f4507760ee91e28367068c0d941c9834a07220e7c1a5039d07be0ee81ee83eb07740fa41ed83ba07b20f9c1dd03e506d60d181b4836f068c0db41b1834606c2100c39f076d07460d281d0839b06940e641cb834a072a0efc1df04010f2e1d083ca83fb077c0fe43cd87420f323d0c3ef25111d6e3d0875a8ea31e843a8477d8fe21df23e6c7f10fdd1e4e3f887cc8e371e4c38d472f8f261cba38cc7e70e311ed63f387b48f73206c3dc477390361dca3bdc8310ef51c9e41887268f1f20f43c7405f907a017a3c1c83d0f051c5e40a87168f7f208c3df42a590520a92388c8290e2115ae3fe856a8fbf1fec2b547dd8ff215aa272c7e509c91e463f084e48f1f1f74272477d8fc613923bdc7df09c90c863c883208e4f1e3c19042a58ef60a9238bc77d0549017e393805e80131c5c00447158e2a0022388c71100111c6638c80088e371c6c00452cd834e4b3295ec05725794cce28e9240a6631324934527380e249ca94fc05d253d49fe1d4927e887f1b0c21f4493875a124a931c6c124c548d602e92348f1708bc3c551ef874e47ba997c371232547561d391d4a3cf0e9c8f340f9835603e2347c6c30d1d09860f382608dbf1b0436f46e38d821b8a372c6c10dc9082e0f2820a8413079410441bd834e06f20dfc1a7037d07160d381c4840f079410343bb874e0eea302c6c50c090f4e1d483d2855b07a41564449875a11220eac1a903a9076e0d481da83a706a40e95171869a45c21dec3a707790ee61d383b8a65b01bc8e651e98a7e47a2404c5d3101147e636091f8a36f01cc8db532b80ae017477a43c78b6a0e8494a83c68583052c011427185820cfa135c26b064e09c2994c4eb084d4c9e01f83a90b560ef2992c0fb03354a2601b9288a44f087c913532381aa03a2990c3a9092e49fa98fc4e7263b13ac211531b8b524b0298cc23f262f0194106c1e50ba2083298ac2af026d4896032823f23991dc63c98770a3cb087c0ef91e504fa4892913c1df04fa195c9135313a4461782181c22306054c4611180872446178a987d2930bc14c3627c84aca61707942ea8208a39b07948e647c790621f1a944c39f0b224a22984d18b07054be61d092f8a60f17543ed446f81e6140a231c46f08c54c160ef828503f90ed61cf83b4a607163c2f1530180de083a97fc5a70f014bf62da83c8a5f700a40ba808281b3036401152f989060f2a948c1df25214bde2db929aa5eb027428152f38b2216c432b85e0a5631a142d592b0a5e317f430a52558e5e49542f052efa4aa1cba8f4c64923d14b9e0c792e6a4e348b403e482b80e249c240cc4610a05204e20d850290130ea403884a107a51db602283bc8e7312f451a462b84f6170c0ef83a10c56204c40c88230f261ecc3b68739079a08040a480c28c5717ec329862a885320ac4044425884a13cc214473590521cd2976c59708224b22975c76905394b962e1805d03be09f4972522183be4882974c19125cf00f404952e58bf607f4971c62b0ee21e4c40c52e18b4a4a8296fc6ff25bb14d42ab52a188d64a823c6c83d0f1a0c8296dc5c9257d4b661ba870107314b5e1aa82d0a537077c10e929a8aa314cc2a852d58896135a969c5a10bfa19bc30c52d18572114c08647d98aba0f223d7c37522a9131e3d788290fb2131a94cc05d25324a7a8d7c1e5235d47760c2809288fb07948ee447988f213a423e5299a5321dc2967c35104cd0efe1d383bea59b147c0df522183fa0a7c3b4d2210ed14b2e2e5824325694b061d392c0810f077c04352c98bf6183a963c2c502694b163698628a4e317241d49270a50b15ec2be80228f470e8416f9285253e1e8c3da52c387521684960c04307794afe2d285eca3bf0ea42e391dea57b16ec1e447f790561fdc2b552bb83ca083295cc6b1103a20864148820a56f172495ac5a50be54ace00180c0a56311c416286a0a477006c05c40878b8248ea042c0850002021a957c18723ad4a861d392a0a55b170c90e52aba51e1852954c0d501d5)) (q (ReplayFast.packedGroup 6 0x1a2435e43038b6a0f242c89294841b150c8b140c39dc61edc032820d1ef21edc032820d1eea030c10683030f6e15240328831047e1fc47d94823823603e23f8c7f1269a3ebc0b88fb48fe3288c241934d1f691c4e01988228a9301944188549012600fc01d87128a9301944188f7b00ae08442a447b79dc63eac3f8820d01860c0c7ac92350f6e1dc42e1805713823e0c57c4b0d8b360ed24e0ca23138205240ef827b1f591fc63f8906b1f652be657c8b0d027e30ea57cc14302822be23f8cee301860c0c3f88ef9041a3bd49048ee09deb1fc41818ef4907b20f42f04ef584224d424e0cf8313812d864e78b6102822b12770c9cf16c2050c5a747f181860c0c03393570fe118ae13d81fc8607083431583031dea01944188efb26aa00fc403c24301250c0e061862b1dc20c0c106880720d6414c77d4807a6aa3c04906806724fe4d5c2db803f250e3c1c78180931e0a0b7c32a82110b1e201c935462b841a18ac77f80651ef3090c7bac0931e3700ec0744eff8c5601949a247158e2a0302315cf1b1eea3bfc0618f7d07aa3de43159061207d18ae07492231f5a4ad498d85c51f7218ac7dd4f79a0a63de27beceff1f653c6e7ba82451f5e030c77f8f75048a083418180e91eb2488c7d6928725c24c6c21292891f7a0b3c78d8fb902d24afa7bbc4f30aad3dd677f93429ee709ec8394eff80ce20a41e9856d265a205601f83bc8e6f171c2f94303a682019c414907c841b08340ca88150606030c77f809101121cdc7d78fab1ee64d4277fc1951dfe01940488faf084a17447db820b1f5a19048d24eff832a410277bc353071932161b981d2841b3b8c10688150122022464287378b96082c39b8424990b030c18188150122083477f818f1f663d647da8483084a4c7c77b85c5190a49f478d84511f793bfe7d98eff20ca410c82a821b26a53bfe7d98eff09062d847d58faf1ee7086c7d64eff80ae3ddc7b9931d1ee920f62c583bc8a933df47ba85b50cd60f2494985e4841b152440a80650122083421245499dc6205418180e90186024441e85489df33be47b9483d9f563be441e907920aa087c9a9483d890648245b04549907a152277cc0551ef63df47ba821f2675205618180c300ce49fc414883126ae3bfc0ca8f811dc23be47838f011dea3c0c02c88149f03478c7d74f7f854e03e277fc0c306063bfc0339357106220a43f8cf7f00a63edc7d58fbb0fe23eb27bfcf7d1ee63dfc8eb8f749dff3e0477f47378c8217d2181c3030e6d40f633985ec860740f418184250b8a024495a503d86064d0a77bc4252692171493e84768607030c033927f105220c4181819120f90c0e0b2907d032a4a1c1818ef69e274b54833903d043e413a77bc2cf1eee3dcc7898ef718091cde39b92239f660f547d84f799ef60f547bc473780ce20a499647158e6e1c52761c4f30aa51c4e7618f7d1ef63de42da805700661c4c4114f819dc249fc783848519113c4e7898f7705723e02181cfb71e363ebc7de83031f55487e1de83bb0b5611da2f3c7ff0bcb179c2ae85e4a34b08d43358b64a2db14dc0ea50419f563ebc8b6904125323eca8b6c2d51eb111c6238916ca0ef15b41de50759912052461e506b80ce20a2830c4250b8a4ad2829c03f0f6141162a181da9b4b36946d38502a083088c7db4f838a82075277bc2d505ae3e0a3ecc7d90765030e0618ef68be3168433785f09dfb018c0af40c3811a030a77dcefd07aa3bea77bc0630186316e006815e907b41d4820821f20a51f068d2905a8f67488c82d4549a0ea3bf4820905325da16dc3e191690ffe178482d858d20d64c6c83b40c38a92018c93a8063018620a42a482110486091481e8ef9209e418c02a933b07aa41843d8c5a50779030e2a48063107a062c940815f01e24cfc07487c1018608fc77c9067209e1ecc83140c3842212bc26c85450f62030c7808efd1dea19ac90f92348187030c21b87bb22d2482c62d9075246a411262dc7c320824cac97e47c380aa09ec2db81fc81874bb433590450b8648bc06147b1a076414c91a87b1243d1f0610883d310624d5c2d7856d09b215141de87c31dee3c0477d8c5b20b610dc3e088048f87151410887c318b610dc3df88031f623edc82dc5910bc11f0e82b903b20b6015432a8285086e07f43b887c2a6af173c1e9533f80c64cfc9a153559e020f7c77e533f87a615b41de932d9f6e0fac7d8520d9e020fac77d483d8a92018c906883d24e94a6e2da866b0792487e90f8436907b20f41088faf047e4d4293ac09303123eba906c06307a620c42e7907d1f5a3b8c7db8fab1f76475e02a87f0a0fb3edc1fa8fb48187015413d81fd24ea030a62dc66b0cb241f2411c40d24011526176806323ae024c94081851f6a48344148425263e4d049a488230b8a4a6c2f88fad0ce63f041cd85490702316a94dcf1b1f6a0bb42d285a31f6211d41678fbd089e0ae460a520d9f6a3edc1fa929b1f664cfc9968fad046a483299fc3f51f56088c5b3529b9f6e0fd494d51d780c608448eb933f048620a49a85353a6563bfc82a933b20854d467718fb31f563eb49a3c05726754c469889234a67f475c9a3818b267e4d329a7c5a907794d367718fb71f663eb43d9c0570b6a19ac3d95347a3ae018c0489346a69719ac332907aa41b16d433585e50ffe482c1e4920d00ae) (ReplayFast.packedGroup 6 0x7f2a2cc3a9085534be13e8d2e9a0b0ea421148e59a0a0ca419d826d11c9515e675821319cd23960d581ad11ca513c1d394570045514e1ea894091cf0d841c348e5835606b447288e70045380e701822b043e3662701cdad04263722682c1ab035a514c0118d051c06515e2ba83bc9a0b0ca419d826d1a0a1034472545386520cec13694531a0951562da921ca8a70e9c701840d11cd514611591cf03b9513e207840b19ed23460d581ad11a2233c01145bf8282072a263c481098e16fa0cec12706120672a26c5a90b4e11caa25c6fb0a164634366544983ce079414554478a1a4e42a22c15502ae008aa21c4a9095a10f426d544184b60a42a1fc5250a4e31ca350c5790ada1a82a1ec53d02a20752a1dc53d02a2075a279c4f909e6129aa1cc1cf2387470c2a554379076456c1b7940f039e188405d842aa61b14e4986842aa86b033c1e88424a867187433c5431814602ec074542f811603aa823ce6f20f60894823542d812203b2149c649051f0a4c197828ea59b0484966540b86ae502aa15c0d50c820a42a14c6ff284f18fca0f5425982e0bbc61e54238c3e4392a10c79f09c9507e1bc86e4a83b210436a541b8e0a1562a0cc6930579505e22280f8a82b0d3c1838396a82701ac10353f1a35e1092419d3f110655046311940f86de14bc36b540d88020282a05c11f03794ebe07d93aea813145436654078a3a47f2a02c2030621500e03791c8a8030d3c9bf51d18176474218cc31905c14ffe03782068f0b1c9c3c282e0a7fb1474932536f8a364dba922c35324894fee4048424a7f31a4c9e653f78c82035421353f581220c240d053f38a62155a9f8c7c908b14f6620093d8a7df184c3088588a7db0d8c36a53eb86961a4c36553e9854e0b229f3c359016a06f4088811d011248fc9dc53e58c7a19ea9f1c071033d4f6e05993daa7c3095406a864906f20a429efc6e90ab14f7631186d6a7b702b401153d9819202829ebc5590aa614d438453d58b520efa9e9c38527a345e436653cf8dfe15629e6c34b23461b2a9e5c7870ead4f262d583bca78f08248db864508494f162e88208a78718fc1bc828d00d60a429ddc35927754f0622080f8a77f085c84553bd8ea21f3a9ddc51d26d54ee605a8266a76f0d3428c86070d994ed61a8937ea76710f425253b1879e16229d7c69105990b8e0fc82e2a75b02d40de53ab8a6213342aa53a9899a47f29d3c0fb05994e9628d93a3899e47f29d0c27505c54e7e28e939aa73b0b1430f539b8e0a49929bbc37726ed4e661b786d5272f45640e753958146181c13653938d5a32ba9c8c1010365468e8d182bca71f0b449c6c33504d14e2e1c99389865e09a29c3c3750e060e629c2c12d07194e0e64684c119514e063e48454a6ff0dc41cc445f88be140a9bec51d1ded4dee35686d4a6df14c49b75379821206da9bbc0d1266d4dd626793738a3615529b8c30b07354dbe2648554a6db172c104417b8e8605ea9b5c0b503851d0e3a48742a6d3099c9b3c2590c294d96022934ea6c7169c34e857f0c294d86236861ea6bf14748d6535d8a3a070a9adc59f24d54d6611384aaa4b305cc92c875f010912ae01c92bf235612aa8b2c06922c94d5607884a6851301ac1445353805648a499553518b6e164c33585e0a69b14d43714b0d88a62c323ecc06b0fb1414601483f120a14d16114859d057601f43af81f29f73167c7dc53438a7a458a951c04125454d0603792baa67f19ac2f2533b8fa61222996c04307754cae2c9926aa0fb0204396907ca63b16d41f3802b0b264952301c60304c14c562c985b10cae473c935530f893220c292ad2550101125624a84910a051d063a081f2a5f311ac8f747f18b621fc2238c04508e14bb62ce926a9027105c40952918b7a4a4295fc2b7257d18be2d185ec8c5b18b42b0862ea5ab167c1d952bf8b3a07ca95ac5bb004e48723a0c74102194a6691681fca52b175c10552938cd60f7c2f052898e221cc639880a8a4eb10345ae526b806207c292cc037056a07ca927c2bb1695469601c83d9234a07ca7ddcfbb100148be27384a6a41b0d548c752018b9217ca8f1c14d01f1475e0318189012511f6032847ca39f474c40085e0a34b474c400925ea0fb20142f25073887a493a833c4f10aa5419601c859f20a20ad43d6871d03e541861228092a0a3113c1da46898d121d72820c22b07de4102827c05504f616dc910503d8b8a40f2820c59f03e246ac1da503f86a20e4c197826c9a631e2c2c98d309f77474c0f947418e821d8a7dcc039076a07cc22593148f6716dc3d947c18f8246da7d9c5b7044a07f27c0c70f0e0e0e3c373483d8b86017413e9310879316d41ef83c924161ffc41e428985123df62e891ca903303c406b92588fb30a2482847c181be05723dec7c10e25119e23388188c03016c97c409b84c6180404d44358066103421a47bb8a961dec3f54435886a1ef43dd87a524161f627bdc5d504153de627884f9084d3d6607c80229e0f13dc28084229e0b15dc30a409b81360982781c7b720b53c061ba83989dff0dcc1cc4efb948e12e46574ef986e6473a77ac51b23f917c62e285f08bcf087c2f34ee388164802770c5a10bdd30ee3a4914e94470b1423949c18a3611d23d9c7c30cd61eca2f3c7c30cd645a42f347f18792195498747b78ffe1a2690592348a93))) (q (q (ReplayFast.packedGroup 6 0x1dc0754ce1820a07ca3fdc3b70e26010400585e70ff2131c3fd8081010a013c02681651a7e355c0ad81751b891fee1db87130086179c263872d100a1fec263872b19bb474c0ee47fb9b42366c6cc85910cd616dc2f047138ff20ea4a4385e7098e1c4c0ee87650e5a02043f1c04f1acd1c4e1d49487098e366c6cc866b009e38540408db30e5245a43f187fa8bcf1fe41d484c7000200940158713290e19ac6cc8e151b66179c3fdc41d1a391fe61db8d890ff200b4015931b1b411fe626387f90e5651f23fcc4c70a0213dc27784fd23a607746d284c728a91c4e0158d9a876f131c19b871319ce01ac6718d63076e33ac6e092b51b9d0ede263833719ce01ac67187131ac6340403480490b6e3444a428027005233bc67d8ce1076e342466e87f90ff6163c67992b11a1934462db83370092131c040872922d23ecc688827d243a375a688c4c70b6e487470f4d01866e01246ef8d011b9238dc013948c99c70cdc673806b0e26514c6718ddf1c3234046e480272559338e2638ce719c6514c6c485fd1a2216d490e94850b521852688c4c70e260cdc0248dd70cd641f21dbcd0119c233ac68883e7076d338e701802719c5380e263833700921c4c673806b0c9a41f47018ddf07c24ab46e4507d9c3233ec01383f920f9380e2da83e7098e48726b1c3e107f23862673cf070e270cdc03b806d01cd131e6c48ce70e26131a67bc5a10be5339e1088ce691a3168467b44c7898e3302389cd6304623612263c4c711a235aa263c21109ee13f4a538165031e06540c494ab1c0607948e688d3094e524441887131aa235ec6c08d391aea364402d84c6a923065427b818909fa4734253850120d6525a701d4a70312065410884f709fa526470185a1292241aaa4cd4991c0552b60708336a9570844030806500ce380c27b85010be210aaa53d4a72953002c01d8336a40316849004dad835606b46d654a78422024c28084f7240d529628084f7240e0cda3a0c59d05761d02a43c1ab035a07940398022a8e3167c01c9229a45207c2a35c2170101515e29781cea8a70f84a3553518b1a08942f052d38a320d34366529ba2ba0e1a94ac073252949d61ef929aa40b140427b92049c07380c6b551e58a0213dc21351cfa6563dcea32829c9c77103c5da4e1584fa4bac9484e01a3ca0432202c4050f1d37ee01c859f1c764d6a389cdfb0e260f641f78e149bf737ec70083e31bf91c4e3898e189b5b15cc2ba802291cb01547b9471387ae38a219bc0ed066e07944698d6b035606b467188e50422090c96987131c0236b470c840d0066167c0f883d51c7746ac1d947138a0213dc27784fd0cd638ec8e787130f7a1eb42da871d265636928e7cdfb1b4216d49958593239d38ee1ef83eb1bf523966b5935111ca0cdc07681e511a649d42e885f10416338c19d832904ce514c71d87130f5a1c749958d629c7738ec59854538cd60fac3208e3b16694d46472833701da079446992750be2338c19d83291c0210341338bb49a0b3414011527581da0cdc93a850109ee10840f281ab035a4b4e1d4808f004549d619b833b066251ec94a8f0381aa0a4271dce01045636826b7c3a9084133de33a85ee91a3358c1138d6e866f03b46b588e506760ca419882671c760cdc14688d10422380c673c5a128e217ca468cce711a10cde074833719ed38ee0748d6b066e33dc6a3cd6704fa362a67bc41d1af5339e0478b2a91a706ac0d683a7007e008a30cd2d3084d0cde30c83c306520cec13380ed1ad62394673947b290e0cdc46983df07aa3802469ce0311a6023c93a8d7491a706ac0d688e100450cde0d581ad007e008c4708329066e0f7c1ee93d51b5a38a4234846b1c76351c16882bb11a5339e6758ce7042633da3dbc7b726a133de7818cf7102b16a440a4f038b860f5441e8d0925a634043358f028c330ca419d82671ad623941d385730b021864326945319ee33aca2b83d50b8620f468492d31e063402a29c3a71aea1034a2954a3878651eaa50c2b716594ab610e92aca93f1684901947aa93b0c24123549b8b42480e3379202a933084428084f7292f17c4210549587ee0fb46fe549384ce186aa48c737094d523e21380d5236d5236040922d2521522e157861ea9130fb46de5271809e49c4948548791ca168419d83290bfa19bc1338618a90b009c0168cf6898f113c26354838b764872a40c5770bd947fe8ff80a8999b0fe41f58ccc9c5f38bc9798dfc9abb056c6ae547f90021e94389531d80a24c72a3ec08100a235eaa3dc50109ee10823fcc05d0ff151e620e80e6a65708ac9955307892e4c1aa3bc22b267d0f2e02883caa8eb200499f54738bfa428a0adc1ab035212640ad45e38b66178a942c1ab035a4a12a38c50109ee17142e48420a8df15dc30e54698dde30ba94fc5a10f6b19bc2f6476fa53e0f363b787b50799193e32785dea8cf1d7c03e48e591ca362265ec04d02ce01f2472c329067609b44729469197a3302a27c46905a132f665e803f28ce35d265eccbd007e513aa36c0510cbe163411b83e70b6a4952a35c3f9083a3862a34c07701d9519e2088bb4a89f513c5da480d901a1eac1d95465a3a61dda40bc7b5102d518e9378d5ca8c30fb47034d55835606a40b2816702b23552a2fc529287151762e591caa8b7172c105476984fa16f4027829d0ed2) (ReplayFast.packedGroup 6 0xeaca2c5311941a31140a08afc930f0aa43474985930a261c2c4530f8a2a146455251c186f24702983c3ff0c094bee1538022a5ab1a4416852c389f2108295ac28d25460a42958c36106ba2bf2949c35f25254aae03591cca54701ac95d529fa3160e2a949c35d17a54a161bc91bea4e30aa419f52598292072291dc5710ada1af2902c26f05a1202e4058760a4070cfc8c882590b1135be1d58d6ea3d74a6c8fb51e58ffe482c95e51aba2ba0e0a8d2c01b02bd41f629f86dea0a3182c817504f80ca081a822c6e92371410637c8cb49f73150c1bd86e69f6704b40e24f07901e18b269dc51f1a75390e3cf83869c8314b40e74e3786c2073a717c13f039138a648c82c89c3f0d5c6ac4e19829214b40e64e1186aa4e3a705c60b281109be19a826e8c6718cc31c85889c0f0d5c1c64e038a72109a31dc35504aa09a231ac6350c76162221ac3d508690ba61ec82e88f6b00d43da44f787be13da700c21d24e137f62db93509be70d1ca254ddb84564d4a6ebc03920811fc61ef87f09b9f167c8d24dc9843e413a6e2c5b525251ef61f587bc8f670fac3d9430387b20c0a6e0c5ab077136f61b693dc8c33167430c4db3819a50ba2dfc52d0b7d32f60148cbc9b5314bc9cc4da586924e426d0c3550595366e11593149b3308c498e462b80aa18aa152c1e305491c5e0f187169a5314bc6944d1d86d23472463c34d118d361601c92d482b701c40ad4d818a224faa6b1c187280535761ac936a9ab3147c9c24d5780e24c3a3e1c21f0f8535561b993369a970d4c0e041db8a82076a418c073106135161b7915b107635126a3c373287535162978d29039a1a9c09e84a68aab14dc26785549a7f4c6c1334d3b871a070c04c812a9a6b14bc416883922b620ec3cf81cf281e09fc8ec4d2986de1b52693c34d0a321d248af81b3275e45c268fc51102060d340d94d1d8a564dea68cc52f22b620ec0e682d90da9076e1bb80df03b534562e9849d07a5344637a85270a95343605a940a9a1314fc1bd80d30dce4fec3f14d058e1e46e2680c5250a1a152a246c48d039933ee1978cf3864609a2677c097005e3802675c52d02820732673c0d301c933862a08ccd81a6458a5e6c54b23d61b525b0c54306f61b8a586c63d23f1246619a8901864a09a247fc355271a0b2a463c51903691ff6035820e8ff7181c33d47f986f218fc37047e386f641121e5c5a728e50ba601685910ffa16d42c8925f005a20043ff87a524160ed425a83ca85cf0ba418e82e68f6b114415d810c837301040dc923b25451eb63d291d31f711e9e01c859f07691e8e03180f1030a057a3d0c14102862c023b3c5a72555186615d81f289ef01743f843b7a62607f2013c02719820edc263c06129590ede6c483b7098e4814a548501035613dc27781ad066e4c6c2a986190752521c01184271aea0cc419d828b07d60fa47148ddb1a523714337827b11fe10cc48046199aea36041eb8d7a898f52a41db84c70a0206ac27b81ad0c3234146b58d1906620794a2488fb04f6359a30cc33b09ee0cc427e81a900ce0194031808b01120a2c2528b3d16c235646ab827b1a29179e2cf8618876f131c1db85e700ce0ea4a5481ad0356008c19b8d8926364a141e984990ece140427b80e1084e526c6c247679aea06a43b3809107d6228c48c8855027e35423b3c3eb118d179e1db85e729491c4e02e87128c3300e43d045e78a0213dc0708422876f009c66040498072167c0f840279b120edca4d947b076e362428084f7004e0cdc03687a7084d009e0138d8926360ea42f394871ad60cec0d58331035a0124036841d29125184011828d04fa240a024cd89076e17242d087b523c9009e3b380271ad6179c1db84c71b120ea4a4392c30c321f8c6ba83a9290e012401680810e5245a4948841d0f4518661d485e7290e1864027804b1a3d18661d485e7290e35ac01383b71b124b0c26386190cde0edc6c485c922951e9e2e4929e8c3318643d1cdb328e2381a30cc6591c2a01266cc94711b79009e6c483b70a0213dc19b802700da48c430c4027898e35ac3d18337009236241db85a119f6009c040872922d23c1c0358dc12522480c70f47a3a9463624a4d83b68f430ecc8d581f08bcf35ac2f387679b12527c1db47138b864c422f3c00b066e010c1db8d8906760cc42e4871303ee179c8ef882b253e0a343b383ed1ae91d9e0fb8d471b22354416f8bcc8bcf013c2e4804100860094007800b002236242d084c7292a179c3b394711a751d9e0219495009e009426380810e561ca43d2916925221d9c82894711b511d9e6c4859f293636ca2f3d495009e131c6c48d451b4237f42f392fb24e24d143948e071c1645a42fe85890d0a38442e087a3083a349a389cd89076e1c4c6b3472f8b3e496238ec7ad0e5e0212389c5c90a0213dc94f948e8bcf05d43898dfc876f01dc6c483b70bce4c6c6668d848e2705940b38d5c8bcf36143fc83b7098e179c389800b008601043fd8d6b0cd6338c20e8ce70b223384979905b1b66352c2d992591c8637cc10782730f421e9c3d687790e5e1c7414f808503e60dfc0b287668f434bcc58687a11c824c1c7174ce1801606a440088050f4a474c39683b501020214026816519c249bc69a4ce199c23552673c1a91b4235142c98e070b621784402872d010a32f40b2946299c7)) (q (ReplayFast.packedGroup 6 0xb8e1b486ad0db2209c17153798692144c9bc53cb840e413c0378196a2cf459c68e471b82921c6a0e8c2a305e214bc1b686ad02920b8c9e581d0a6a314f49a85575865a0b22aa4c35106e25522ab9c4f31c0555c63498ca69e63040c7985539854654e2ab7c28521210af61a182bcaadb14e46a2407587a201d2ab5c3470d99558e2058c80a347468cab1556984ea0b8281dc0d72076008aab3c44501f20ce428155658eae1e1ca5b4c5186ce0dbc62854b785460bcca5b556386961b3aa81c56d2a053bfe1a98efe977f186c8178bb1977e182c5d8529f85fa4a7c6d2556185de46aaaafc5eb29a5557631e8fb8aa730d24a9c9544a8330dd4aa7477f8c0e09aa346c3492a8a1dfca0c42ad8d1a1114156554d98ee5534627552786de549a994c4e72651043e1b1810e888f111c3475531aa62313a8e8d15b107647429e6c6930a2204149e646d98a561b62aadc34b1c155566aa2919b1b0121161a688449c870bf43a18da4908b20fc42286031c85555e0f28248aa730424a9c55558ada192aaa9c1430e3555461b9954f86a20e62aa6c2ef1851552e1ae836318a105f60a0817ca7631a1435c52478b9216228bed3b10e95180e1a6917c850f0a1c301471b86d21ab49238d1c81ff03fc083871aaa9309548cc883f0eaa47428bec74922be45f415c9170a8330424a0c55478b964a8aaa2c3490a2604240d953f98a3204249fc55438f2e55061ae8386a3330d3428c874922be46628e8c36f23a138661b38e18a333231c8cc86ccaa7f1d240d9553d8b461a72a9dc2530f1930cea9d8c0305f630caa9dc2f105ea3032a9cc77f0579537e28c834d29be231aa9bc04105a154d602082c8aa67313c65c95318d5a32b2a97c5f1241134661b48d190e8d54b6297836f039954ae1b78d18a8af0dbca2b5529823e0b22a59d4b314854e169c28c76aa4f0e1c8ae94b0aa4b168c16753498a724d2258dc143027e2c6aa91c62101760a3a9f8d3f1051d54862bf85770d79547e2ea86bc821f043c36b551d888a0562a8dc53b0dcd04b61ab812d059154669e582e0a72f503c1b7852f272d1b6635686d88c8f190c3238588aa2f15dc30b551590765454310940eaa2b0d9c0d2915b1076515c16d80bb0f1a094c14855139ce601bc14542db86d214bc69482db039949c63619270aa2301041674e739ce60a42820d04118ed180e04f8602aa1f32e43778c76aa1b1a142fb869aaa17111428155098eae4ec63a2817c92b7109c21283ff276125664ac895b0045541e30d8fdeaa0b456c2df448d8a5a12d424655038492094403291caaa03188433d54ff807a04caa7ac37529e953f61ba8701282953ee8bc8388a9f345e48b854f788163612845c22f2115537e3a894dea987530c7f693eb044a3952a7ac701289153c6a618e551f8a08947f654d1827a05f29dfc5c529a11d0e8c5838683071d0c0c150578a2653c281dc14f1f0539a67349057277e3a1a734ce69044a08c481d54f38a260d14a78c103036539ce32392bb051539a673482191ce553061aa94c0a9df0dcc1cb54ed8ba2192aa75c21b1ced53a61a6917ca9cf092433a839aa9cb4fbca71d3070b115386374839a891b10e4246547386de14bca39940ea41b0d3490654df90721b3aa6ec1d700d2458aa6dc355025202dc0de54d9905a20ec68e4ee79f863b9c1428fe0846b08e4665823519a908e66648dd304723782a6bc69b05955356a53806302b1534e2f48588a9a3171c37354cf83f20be484254cd8592532e19a8266a9931a6c168548f8a72523aa63c5c70d715316296836f1a3a0524a3954c3a986088c1108e5ca9873f2c11c8e5082f70d340bd917c9ceb07e417c8e74a72b0d349ca54c18076099a98bc291262e0a2aa5fc06525750bae9e582eaa97b01941074f7d80ca3df2a5dc0fb05a152062d094810c2952e62958dbca38f09548e3463b8c2618ea8e3c377238d460e25a9182a96f04fc17254b58c7a19f2a59cc8b0982329a7d9c51f1f6552ae9e294aaa96314bc8fb54af8a2a103c36654ada6164f148db8207282601bc9865349a6921292a55d1b728261092a54c35d05ee0e1a96ac0fb25a948ce9198694841b150c1bd820ca94f0a9c07882c8a94b0cd416854a3868e1b2aa4fc63d0dcd471e32091c6a93314e44185497824e0b3a137c35504de0b2212ec25d260d524627c84a4a91f4b0c252548d814606d2a24c63d2891522609182c8a90f010c23a5485831a075aa3ec335256951ee3878fe4821f390c422410b8e1619f2002c10f000a042aa39d1590399518e1b0937aa8c31e5c1c4545983d24beaa29c36328a54746a0791d128ad51568cd88c6a41b457c3a48519118e1b3405186072419470632491c0a72b457c3a483550a32349c46386cd066a4e52a29c82d1072346472142c1829e0b0206dc7530d9d035e06d80d6a897181c34888fea89314fc3725327a64e11d2933c4cb087a499aa04c5190d9903768af86cc81b3037406c517f83560a9c8bf54038a320d349ee81b2a7f7048c16753c7a8264f1a9f5cee928263f129eed19b22e14ebe34886caa73301bc1055391896a329a9c7c1170252008a9c6c69b059d4e1662782f714854dee8c58388a6d745740e7535386be0d845715351a88a075a106c7e700d608329a2c1f921094cde51c8149138d4c7619a832705954c560898022a627) (q (ReplayFast.packedGroup 6 0x9c3608813235e475429f8d6f07a656fc24f86e7057e067c1ad82ed0ace37cc4624ac58626571c7f594c92b45205e35986b527dd159e28583d308864fbc34d82cb05da159cad2958b159a0d1c294959c8acf532440b90d321123a142b382251589535ead18df28c53032406780d501a602ec29f863d1ade001438086d10dd2193433a91e72bae18a4070826b29ae15e42be856d277e1a6c91a959f865a0c8c16854d78a8a082c2f98575246a549417694d7086a065426d54d7ab4a576456683472b3d48d601e9315012518a629f863d01a6479caeb80d50176142c368864d2ba615e42be856d277e172c34d8323065e18a4a6b82692469574e31e80ed0a7e35bc06980cf0192479caeb80d50176142c368864d0a8a082c2f985750b465754a6b84af09b6064c314958906aa4f6cad7c2a705a118a63148fd707da394aa6bc0c901da575417680cf01aa034c05d853f0c7a35bc2f395a52ba60c4c014835527b60a9c08982d0a43b05342564b5789464874ad28b572b1e044c0d082ed2b5e1e548ad81cf29ad57667ec83dd0c5148767ed8fc920123fec72d83ed2439575e31e91e7019e1514290853f1ade1b0420b91af0b9220a42f985750b465764aeb91df092a0cc437355d98192033c29f86c101c2131cae188130dce11141968323004600f416855d78aea032406780d501a602ec2a2852101da179cad295d32baa0bb4189802901664f6c6d68445102500a605c8acd00820d840cc813d00515756a8888ff0171574e7ef8fc31f5a3f5c72983e90816085c5ae5235895e5622314cfdf1fc23f647e185fb0b7a18a491a521d805a087490e55a39612568c56455d19fbe3f5c2058b16886b3fec7e490091d96017421a5589a9925622ae7cacd15a5205ea2f95888c53205c31455cd8a52470c0e6536b86c24daaae5c309026557260c480f8ab17562cad255c793a6130c5b3520586aa010c02292048f7b405c7fd87bd1d95571619a832705a13b167e18fd724123b147ee85b70f7911261e985790891570e03685d3066e56fc1e955c19f863f847ec84f71fb90366089812301b156e615395b8ab7f127440955bd897e130c64355b9822603e2ac6d58d1ff60fac80b558d9fb63b2c80d90171b363ed26acc5a90c3900161ab8d59000a14fc31e9313084a109c27584012b1a0d5c05a81c5230e079cadc558d8c7a00142a284250a7e109c275917709b610041ff93131e020d5c0d386c12b1a56e400b85752322472430e86dd0cf213cc414558d8c7a14fc002958d084d56ee1ab81a725f7464497d833eab734e3c03380eaab4f0a3cad38309235d3f3613f827b1f99569e1bc95a7052156de1b095aeab3354d4a88927b0b4e5662adac5790ada1a6a8bac1e922e9001600294db06ae18f429f80b5019e35bc0de8117247e099aa7dc34729f6528aad6c9cb097e2c62ad4c7e70495569e19a82c8a9935324a2f54d7963e12c458c4add86c20d7c56e54c9ab0e0dac1b38bca800b3c04380863d0a7e1b4437495a7065a0d6c1bc86dd000945d62c3857529ad1abe2c385752991159e74283ed217d00162858d6f0192033c05d8357035e193415795ad02ca047ca05917501c202c427484eb084246dcadb95292b6a0bb425795a9027a0014ad28029959a56c40e440059fc63f8478e8fc31ca616e401483f7009e01fc39587290e7a203c41080050c5212c42b386aeab6b1514a2f95b52b13562456955b786120684127882b032d56d67ed8e53077613447eb849907da03e44518022ab5b35bc06480cf01760d5cada95a12b5a4e3c2c3857511721a6c29482cb039e0bb4ad8d15b2b6156b628583572b5956d628595b3a8be2b62ad8c7952b5f0d1c1c355ad95b214a40e7875522b6457c3ca8347070e0bb49d782ccab5714a40e755a786ae069c31e853f0d824644ad386e6ab53047ca0580e10331569e1ab80cf019235bc9c78e07037a13a427580b10842008c4048f7eab4b31a425e8c5cab170e2c3ca915b2b162b62ad1c2f51601568650f84bf18d1567e29483612b3b4a6c0e7559b86d6517a56ec35d15b92d5e2948525163d2d365a68b57158614b41b39438ab33168c33c5597816a03b22f3cfc91cb63fec80c8fdb1f6a08741f6840b0bcd565631e853f00c235bc0115593838a008cac8c4e901f1563eac19584ab1b13ac703558b8a5238daac4d587159b2afc14a8accab0f14a41b09438885713e42155585947a12dc5125583897212fc65055818a4a1222abfc4b918e1469600991a4aafb147c6ae557b81a650f2140c36b034a0a02ab2c09101d52c961b1836116493c060699226977f3c046148bbf19715456188839a977f32d45df951517820e6c9da8bf9189e0a8c1768623052e07e41718cad295a3f0aa8acbbf16e550261a6874922be231ca0491f181461dfa5dfcbbf1e033c041a88bc0977f2efc61451959b7a46547054bbf99720e6c65a951506a60e6419791f127722efaa8ac2e10616313c8f88b230a5e55ec6de8ab917f20d2c28c8a4306e25454ab2557b90861d64a588a4285c315041b98ccc8503456c3c1878d03920a0417055658e8e3692988c3531e012c6e58d9310a66f0d9cab2475f81061d7c0f84c338a3e070a5a8cfc505be3d7a58dcb1b266d2d266198b5116920bbc5ac5579816e55de08e81bca83f0c3c7fb48278bda092236cc53b283d) (ReplayFast.packedGroup 6 0x561c1b58b3a8fcf517c55f44658c7a14fc8e184210a1600a427c84eb08ca03549e380d301761c0437486790fce2b14093808d269e11d23f3c6790a1602ec38086e901da2b1498d87e6a387119406a93c701a602ec01487010dd2470c07092090c7a19e4303853f0a162b14093819922de202417686e706b637cc5ad51c38c7a119433c80cf01aa4f1c06480d3017614fc6b780290e021ba428591c306aa03b45628267024e023419a81e700460b2422095c8a38703549e380c9019e034c05d853f1ade142c77683d3087a03b47f58ac5011a008c91a8f58958b48245624feb8aea160c30e4f7b8a52073c06e87549eb30a9c8f14eed8ada51ba232c63d0192033c29f8d6f0052001433a8ec5084213e427584650be615f49df8323065e09a477680ed017204bca434eeda0a648d423a4ec58b924adc2f985750d3211e40978acc9b4314a48e181ca9b170cb41918d67832a0b225abd32708ed29562e48a54966f049c189443f8d2e10fa57cd5850972130c6444acd8236008a52ac5f308cb13ac27c86990b4a11ca22fc46508bd246629f8fb906f620240eb47e7824e11d23dec355240518a615380f910121b9c19182cd0d22528a24fd0170f7a16c480d40738342067c0898162805314fc31e8d6f000a1c0436086e90a8a00a421384250a021004684849f042201cc26d80eb01d2022c04783bb01720d549f091b70c5219e4124826305da4bec1ad86dd0d5e5694ac795ad09e614a409e95b103991abe7ed8fc9202e3bb43d98ffa8c530d5433a85eb048a41ac48c8da129aa1e0427940738c7a14fc2138401084a35bc04880e7293a079403980f5236e0de4a1583272b4d179e19186e68acf12f42168c90893f18f429f8029084e100427c84251ade0014380849f00ce179c33c8f75011a159c1aa8629065a1abc8ba923505911abe0c492e70d5e3d623f2c023065a03e22f3c0670cea17242f985750b4648d41678e110626159e04680b901d1127e01480ea893b2a7c2168aa681eb010498a4029805203240678545000a148429f863d1ade1b0407a86e7065a0c8c198849d09b613442b38309291210848ba84f9243a008a24ec63d0a7e03d4373835b065e00a406980bb0a161ba424f809101c2461c24e842109f2128cac795b2893b0014064863d0a7e03d4373849f0052024404785e70776038419880cf0a8a14846b786c11026127422286752b1e56322f3c323065a565409986ae893f18f429f80f50dce00a410880cf01aa034c6b780050d82151424f842109f2128c2f3867523aa1f9418482508fcb563c0ae90091ff6405c7b2901f1cb60f6457c921a8bcf19e48f385e92396179a24fc331019e03542908813236e127433a824a893b0cbc191832d0cf24c1c2f485eb105211142218589001e1abcae5917481eb00a406780d50a7e151436e80f509b6024418487e7048d03d636e8029019e035406980bb0a8a0014290853f0c7a1c04374849d0c0e19d48ea92ff004e127c21084f92b52024407094bd2b1a0924ad2958f2b5a0bb4252852906c2073c8e480f522b60b443ca8341070d12762a285210c7a14fc360864d0cf2479c2f58781093a02440708243048a023cae18435059e1084ac791fb2921127631e86790bd617a48f380cf01aa034c2a285210a7e35bc3f3849d0842452427c87e50d6612942c48021048e0c240ac47e58a7e035406787e70bcf091c184958f0bcd127631e8679019e035429f8d6f082e20a424f849d0d66362c6b38cc10fca35ac13e949511f61622462c1e5048d229e52a842d14ad228e451842d114d159e20b85668c53181c01386c106aa18a407680b304c64bea314c08d1189127e360849e857f168c2ba95252baa48d407640298a7e18f400287010dd215143148679057e108427c8029159a136c26881950316064425692ff059d2b3601480e10c7a14fc3748701000a18a415f91490cf2475430380c9019e03540698d6f0c9a2cdc19183550dce18747bd92ff0aea10d476292352b4a0b3c56682ed06c237ca59bc02901c218f429f86e90e02001431482bf0cf2475406480cf01aa35bc32693c70c0e009c21a92092b8e0234462832f04ce2cda462c6c10dce464497d92ff246a5292014c62901aa034c05d850b0e021ba401484af278e53249048ac8805318f4314867901da14fc3748701000a0afc8a480c9019e035406980bb0a16231419183550dce02e430e8f7b25fe54442c5920905da57040148312918b18f4314867901da14fc3748701000a0afc8a480c901aa034c05d850b118a02e430e95990b160bb418993c724125704014c0292b4a5622462c63d0c5219e4076853f0dd21c0400282bf084213e48ea8607004e032406780d501a602ec2858d6f0d8202cc13193c724122b1497d835b0dba231446593da918b044c5ab81a105da23146f995a4918b405c2da9008857f18f433c91d50c0e009c06980bb0a8a1484285853f0d82105c24f86e706b6159c15f80e12b1a5694a6b8529039e1d542a4d15f2ad50afe2a286c10a4218f433c8607004e105c2b3853f019e127c37383230192035406980ed0a920afa2b3c49509a11526191832d0c26169ca9b80b8893f204c2e995bf0a910afe8d792090a8a148431e86790c0e009c3608813057e15e41e7869b08920a9c07982d0857f142c05d8ac50a8a148431e86790c0e))))) (q (q (q (ReplayFast.packedGroup 6 0xd5413683351a4d455e69388c7066a455a22fc45f05992b0e1b0920e95832b048ec8ac2a40b20c42125203918a17ca8f1c4f509fe109a8e1c673084946f629c84a4885713c4215501b80e20f4a80cc5d70b110aa60f482a89f77292c2618c8e8c0b380c1e942a9866a0aa4a71425f84be18127d9d20507753dee2c4825929c92d0e5628e9316863aaa451c56d07a51f961968323059508e626d88a30fc908d611a82389eeb142c5f3959b161d3d6627a84ff08410a9e29c8d6e82370a9c08d82c89cf30d5c7d94e298be61cdc2e4944291472be4ae388a3241137f622088229bdf0c1c385443f855210fa11ac235046608dc6f74d8b875a16142bd86b9094534269c7838c98cb0d547144bcd875a16142bd86b909592d5e1a281b4958b2b1488683db223d2d360f3826896870f6474f4ac587ce0fcc88047e5855e396c80b8fc907f208943f24abf86ae4e3ca2c959294d7181c0134a5580a20c0a526c4451eb1288e5359457149923f696184ac91f7169c947861c914f168c16548a38a7201ac95594ad094612a406f951c90df3f6c72d901b1f92013c13e821d10b316f491048558a020eea40bc6ad18e11f9e3f38a17097231923f3c4bf096228623f2d0171cb640647e48fb50b1a37f40158fba8f271e4c3ce476d86e246da36ecb432b362b2a352d45f117918a6002870a8a8f149c5e6450186ae04a402181bc893f415484482171d0911e600285450e1509be1ab94590595072e0e58e79042639b20e5c229043a410a014c52928be152c1b783670fd2312ca828a12800b1ba42a286c10a7e18f43808005005209bc0e593130a16109c21284f909d6140420080eb0122022c0478d0901d202e41aa93e1236e11e433c82490c0e4c6c13182ed25f60d6c24f84af09b2126441180230a8e18a46f9889c8c5314a4a64854b1f9a1faca04886e8a8f3b9c47e842d11f5127e5118b5688f319d43f28547105110d698084a2808f04bca278046839714fc31e8d6f0192033c06a80bb04de00a438086e90a8a142c0e584af08f20244070808f09b210f421a94c90842452427586290cf24d3c55f835504ce0cbc24f462981a609bc047853f0c7a35bc06480290bd217ac829862908f6046c45195948c531a5c451858888f30014014826f039614fc31e8d6f0192033c06a84790612132c46286290842452427c86a50046208c07680b906aa529a352c309118a4fec12886990d2e534a314d1b71052093a23cc5450e020014014826f039612bc285853f0c7a35bc06480cf01aa034c05d86e909b203b4a6480a3086a10848a484eb08f202e41aa85470c0e19d412595a903ca0cb49ed811b05a21a44a6f88a68a8f0d5421e826919f6127e91f86e70936208a23cc43d001e04bc021926f08f612b434c8697237910d629f86c1082e125c373832d06460cc4233845f05a1072e29f863d1ade032406780d504de084432684790122038404781cb06aa09ac1338675269e0cbc0f3849f0dce205c57c41cb81a609bc06a80cf019211e4048808f01c200a429f863d1ade072c210914909f213ac21a8679269e2afa21ac63d0a7e108427584f90c9a090c829843508ea2be408d81592765072e380800501a609bc05d80d5019e032423c808f01c200a429f863d1ade0844374864d0d4a19e43038eed269e3fac1e9849f004610f408d8823027a2024373832306b60a9c2858547093a0d3436e82ed0c522c240e58d270ea918a61768ad9229a1d548af86288dbb142c6f98f7b16111a9606a80cf0e020014014826f01a6032405d84790122023c263850b0c7a14fc3608245105210f43b684a710461b74aca91910d4a0d0407d88a30a5212740d9874722b6073c1b0836712291a9606486a48edb20242f394d48d4b208c352959510aa10b442c4479805209bc29f863d1ade11e407680b30eda108427c84eb0fca19e4125934f03ca11d408d93da8fcb0d5433a85eb04d20ef491f811b08e91db61aa853f0c7a35bc8db824b0cea20a41348cfb087a48fc37384a1104511e600280290dd203b405180b9025e010c23c8691093a4f74463476984aa099a357c3270591011e097804688cb54d405c426f8c7a14fc137842508ca03ac03393211eea4ba46c586e688cb18f429f826f084e13ac27c8425005246bc52a8679289a1194093876d2412571c357446596ae11d498d80e684df18f4137867908ca12bc06a80cf01a602ec29f80290e021ba42858769024e132c3f380e1011a06549a782bf0fc91f9e01484650dd218f438080bb01a60354257826f0a16033c06493c70ed2132c076863d0cf2181c01392090fcd1f9677683d30842452427c84eb0c3a1a6423d476986265324ad18fed1fe24fac7ea827d043e2b0215fc355299909be23284af0c7a035406480cf01a602ec29f8d6f0052001438086e90cea142c3b480e120a64ba4137808d0316132c0ca8829057e108439b85f309f21b9c2be87e484df0c4c1378ac48ed312bc31e80d50192033c06980bb0a7e35bc326850b01da2d3405991c3099620a421084f90ed2049c1aa818d04d20cd407c923ea3870c4c3b4d4c92b4639547f893eb1faa08743b44b4d8a1612bc05c8043158b5324ac495d090470a9c4114abf9fd618740118699023611ea3f3c6070a7e18f46b786c10fce0d54059826329922d3497d95a306b637ca3f3c7e7157e) (ReplayFast.packedGroup 6 0x30f417b8c5ca22b1b0c36086b88c9f1b1436183a9248d16362c6864ea2171bbc62b501b86560ccc3608feb87261c227bac6c30d82531a236c46d0d35360e1fa8d829d8b0bdc63d4eab87ea0fac6ff4e7584fa2f5a714c5530d7d37be32a8de4876f015410f827b076d36862d589449b1716441ec925e9a6b0d4c0de4c338b8a174412543b78b6e0eda5e6c36106860a8c1c182810f292d7e37a8d1123e6550259dc10322fa415a59cc7970f3a1d248af87cd027645c257cc53706e6075a574c13f23ee0bcca84475f84521d7a566c063007a47722b1c5630d292036406910b07d2449a42cc05d04fa2162406c3dd07aa44523f0c02b28d51046027821d010100ce2088033101a1f82565c433085e2da2560c03903e9288e9bd914e93a3019c04949cf86a630ca4b5c37326a1251e09f83672b99251628d84c922c123f6a7492a7039920ce6d292a719d5206615195528fb30c1c8a987b387360dd438346e186f21b8236ecd810d2620ca352c34903651816035945a88f318142124029805211e202bc05724e9190e10f87b28c530d9c92c461986124fea2b3c35329dd1556285930e888f146c2aa42d3806a1862154c349288d097615584468473190c12e412f86b24ee2039c069103100a6097802900e6193418280ed01d6565c70f80ab01620354067941305a60aa4339841d1c3e151411c42a981da565c70f80ab016203ac06782d30cf20aa422fc5750afa17ca154c2a909ce156c6b785c924fa117a154c3571c0e3424154849f8ae617ca169cfeb11f60b4c22fc357271e5164168441b86d22f2a136c345251d04be2a2862900520d3c18280ed01d6033c20d812f08be01cc00286730cea2d34257826d15f215c42b9856d0b4614e435c93db1c2211149aa445f81d60354a0980732412571a097c0290a160c1407580d5282602ec1708073000a1ba4097845f139648243398f7500f6394c7308e51085a09f456f441b8ace00a418280ed083619cc07580c9019e02ec05182e100e6001405c801124de12bc57c8fbb291e3b14ad694570eaa1d24463849c8397072c24f456781d6035405d82e1000a1ba42858ad908bf517c1b5836706de2f6220dc029060a03ac06a941301760b8403980050dd248243524029805211e2023c0d301d500a601486730c7219040398005246e0b84128820b29e2571c128820b29e2142c37480eb017604ba014c0472b2e00142a2870b01d60354067841b005217a48e582468053106c03980eb008e19d412780cf01da0d545a6802904db12bc2f98af90af617242e38539291e4f6c07b84a28053011c20d867501d6142c06780d528b602ec1708073000a1ba412785f3025e3dd41368da1005204f447e426d94ba272c03d826d160639d4574426d8a4e152c13687ea883703ac06a80bb05c201cc00286e904a2142ca0994f10acd093e2d188fe808f011c339841b049e0a24075441f86be34d220dc0470c8219cc3108073000a1ba436e80ed01d6028c05d80d30832107420f87d929e2251470f850b0836117a4a2c9471672251436b883f10861d243ac88c7144525161b1836d167521be29391ed0a95208e24c901a8dbb011c320867300e6001437482e101d602ec3ec94c30d4b142c2b3d5c7025d046e08d80b888cb0d8c1af835d17b1106e20d84c3097e2d7a20dc9d1097a273a023c04708f10b4e2b985810c390aa62bd857d271d0a9e74983eb1d55011e15380eb01920d3c1bf80470c9a03b41c9832d0eda119470f886f0ace2eaa153c55b01d6032406780bb05c20d3c0238073000a1ba40768393065a0d6ca9a84651c0e387c08b91c922ea142c011948f128a487208dc01b0265011e23c80470c0e009c07580c9019e01cc2a2834f0236105c20d84db069e0e4c153833308cd0a9e1a79575072504be4a386dd15920dbca1c411b89b6046c15384d88237046c26c853922923fac30e80230d320b4a023c0050a8a1c2c33c80eb0192033c0398545069e04bc2f488c50bd6136c26c8539087a35bc15486a51056208c0119535008d1a966b791490b121a5c16782d3159904be1a7867901d6032406780730a8a1a941d4841b1056136c26c8e29023615d4a92812f00451a961a780eb0192033c0698073000a15142ad80ed07260cb416582c92a6a478423691c90a7245d45e68d09017101ce00285451bde01ca22fc9470dba152c3f487f3286e1e7c4b540738d4a117c075841d083e032406780d3000a1514076916f03421c2c1a7917500e6362c07a496bab9e2b024a3c5270a522b2a22fc0050a8a37bc07586a5083e106406480cf0ce200142a289470e160d545a68d0d22a640fc19683310666117c29091852441117e1998331065a049c22f494781d6032400285450e160d3c8a980ed065a54a4232494592d6251c25889448027004c00580b892d712dc25e896a8d4b00142a286a50e154aae61e86ad19114a3e3a181b4949b044c526521da43650e445e48fd8a7217242e388fc8d4b0d3c18382e101da03ac04c80cf0d4a45bc0d0807322ea0a9c07a50878a16152a352c4af069e03b41838393065a03ac067835b05c21ba4285921d0d493a3e8439093043a3a3a843c23329d508867419087044242ca352d17501760264352922181ea0b2290ec34f060e0e4c19681270591486e29385290a4a2c82907c36119d509b63a488c70146)) (q (ReplayFast.packedGroup 6 0x1616444898f0032487491188891ade263a2bdc8890a66263a00cc0df1112263c2c287050af600644a093b52396202c6bd80e1132e092ca6388c8932f25042c28889131e037c382866f132d35ee06f8889131e1c14aa7832f259d25062c285810ae6004400f80b90c3a037c444898f0e0a15ec2b980ed073635ec33f45858b0a24da405c3a9075648aa2c2c9411112263c2c292231016440c93249418c7a037a464d209119122ae8428219216d22860d1832091131f2445088890c4246ac4a088ab101a0dbc25790caa35710b44a850cb8a1621ba766d1ab241d11b623682c89aeb139c256499786a24e24aa7496981764e5a4a4c0d11ae92286376888981be4ef44cf487d814603a243dd3bd0dda267a2ddc40d08163b3206fc0df0b7625944c745bb81be48742dd888910fa10bc43d45bb929222842dd866112bb19b47ef49498af615cc4a485ed298d22862c085730c29224e37b899690db02ec05180e68b0b1ba4447452386a24e1a06fc0df132e432c6b740df931e142c2c2857b0b02192c06f90eb095e18841d483ab01aa108c291870711420dc48da886d11260dbc43748a1931e142c4504931886610b44ae48a19262152c3f4883b12d221bca0788a0a6333a8498c932e90db16ec43648a186c62282a69c70726fd224e2dd889293330cf4195826881bf0ea41d5854101be108a4b4c999086225a2a66c353072553260689226a2bb483c8ae88e696770d1459d518f86b2463a441c50d0a0e220a82bd0570206060aa61c6fb2945510e1bc9442a97b47cc1c3544d800a5122447c5bb111d20ce1b58832a77b0ea41d5853f2899463e05a918e82ff04f40bf4459aa8a4ef422c548f87623c82792d3551e49510e31f8290a6870c141cd52e586f650ea87bc2df21ed4b8e1ed8e5ca5934174825821d1ce14aee183839aa3130d2c8c48d80a317462c0d94e27868e52a26cac941086225221d3c3a71b2a4612709c23f25750e9e4a883a91c4e0e9c1ea8e12a4471bbc4cf521d834e1474a2152179b6238d471e8d071b36378a881c51d0b7621ea865c6eb133d429e1158213214d183e30790caa20314c425250eb901a2542807c98f0986219a7ecc37326853a861b892169af709142f949859fce0e047eb493d8b3207c2406c80d07d20ea41d3880d07ba3fe2406c98507520e9c7ec8211220235ec1218245201e43ac881909d1d4224f44068381243924f63268d7b0ce619d449e92e5221d487649b8fd9130a0e9c8808d7b048a0e6a881c3d5220143ae1ea90ea9d433a84a5e90169d4344041d38ea08b1b16c42c65101875240227ecc3a91fb24022807c3d5217d3f662bd85730be63f62800c35125b13f661d38d7a9d430f647fd4d7b87be0f54886449f8af6127a49ec3d5222124c649e89310dea266249ec6fd12792b1656283e507f60fc4881499187ae0f8c74a4985a59235ea2c2c5810af615cc2c28ea1130a1bac4c84ea18dda1bdc4cc493d8de224f274fc3ef1d4135ee1d483a71af63a4c1ea8e9e9af70ea41d383e107da44026bac37722c535be40589509a6714cc6b7480b875234cc6ba880b07aa35ea6bac3a92439202ea618d3307560eb4405854d0a9e140a405c3a9101534ce1d483a71aee401c7fc8d7507ba523c7fd45bb92a215ec2b994c70b7617ca405c3e907aa40222ddc951298e530c1d483a7297a193433986750b760fb4a2783d5201a39647ec900f0b2e09147f492230072202c69945bb8422531c1d483a71ff23f5c8008fff07c216ec2fd8e5704863f1c02e827d25c64a42a63c3a9074e531c7fc83df1ff9531e1ea83eb2015530e1d483a7200e0f5480a54bd8af615cc2f652c987ee0ea41d394bc9017202c96454bd87d20f74748519ba33653a2a52c1e103c61c9aa4ac29923b1524607d94e8a91f153c2a691848f930ea41d58541291d1d2e3a587c908ad523e0698422a9130d3c1cc548786c60e1aa37c40f1ffd25961d483ab12ca10c429f944d132d51ae1a6945b8e92457ca2ad4af118d513e206840b1f15466e8cd92d2a89b18f421054478d2203eca0154438d8214d48c254398c0e43560518f8ba8aa4b4a747c6910c0e028ca6f42219d1e0882100c45304011d7e32b8e148c5716643af460fa1aa121c7c545618c561584307543780ca4b9aa09c04b07f20202041c04d010548a6028802b245105b62c985e0810700ac0b6822d01054fee1a98d3aa7d7169c92e4dfb881a37ea9eec67904d62ea29e4c59d1ee649aa98ad315202e0f7c80453c7963e12cc58c53b9a7723d8c2429012a773120c2408f6ea6ab4d54790844d1e594d56228844f200511de23a93c908ed4d462cc8d32a16b08ac11790b4a64f1774593531587ea0f7480553138a36154a6e2c59304563712987c5fd2aaa1852983cb73196a1774645530180720ed2699c22703e134861a6918d25a52fc613e8bf09a2f348468b82df1a6545be027821d22dd104611285b70cd6104290ac4ff09ea4852977c2df1b252d762058b5ca5871134648525789fe495a947c6731eb149d65b78b770d5a2d4a92ccd69044635c2923c6c30d82206a910ccc307b635da90ec3d51af947b670b83df1c55406636286c3075240626f7c66b1bdd175624d86c30d82175435b517d8d861b048be51e1900217928eec3f519a545f62e984970d6d10462f092ef082145be3298e14a2c3) (q (ReplayFast.packedGroup 6 0x107433c8e39051a2602470ce350cca16646e58d2d04f6015414e87770eea474c39a92b303e11c4e11f8d69047e0e9c19e833307920a2c8f1935716fa09ec1fa8d2b22fa126468b8b948c2f13fc27a84ed09f609ec69743c9867a0ccc20e8679051a07760708def17662dec13e8e3d081e342a028c57b0066365c389861703ba4d2c6d78db1198a369c11b805128da00941e441dd91c24864115947710021ffc8e9920b03ba000401592fd19a1238671a8cd51c36166411483e12451185e1d386c50b52185c3388f588e2715ec0198d9711c21c4c1d38cc30cd60fe45d492a50cf1238647087131b5e38d466a86650b3208a401581f10ec21d943bc872d05420a741bf801100860e9c19583bd077615d459e8d2d00da026469d80b8967b36bc0158229009609ec0408dcb07ee20c471584c90d7d238638983a711c238d46818665081e2ecca3c867891c31c4c1d388e1167a32fa470c66b07f2238259ec66b11c20fe471d8cd691c351e49ee4713874e1b146ac43a7867a0cac133931b074d15ee0198d870af6365c19e832b1aee238459e867129262d0419e83330e26038492b828b0bae384a5a0c06724292cf66c68d650b620fac335822b167a05b24c7c0e123c523860088d97006615ec6bb83eb0b2219ac36188e116be33141158b4119b20f2c66d898f23c12d06662822b16812d7e2bd8d771aca365c1f5866b191a08dc1f586711b1a2d069798b3d90022cbe8e9804891c3092c6b483eb0b2219ac19e8333043e2d94338828d167a09f46da8cd900721042389c6c1261d181611f828a8af735dc019857b067a0cac1348b2e8b6f112c30f45af8cbe165c01c94508af736c471a866b0072167c11583eb0af616bc82d88010f4a474c98081f30896522a2d7c5b30b6e40b49238dcc8af7004471a86c50d8616b471f857b0b5e16dc2c481e51b9915ee6d8859f20b6263c4004033806609042fa857b0e261812468c40b17491c4e27f84f527ed15ee6cb8033048217d433991e28067365c362833d06661b0438980330b921074339828b0c9500ce2e484ed09f634cc47092b711a249f423980331bba378c6ea8de708164b0a019c33d06660a342e485f30b160cac13485f50c9a13fc95b899f00ce11e40708b5f006636d46e88e3d1c12084c2058b32806713ec2768473006609f45a0857b1b62368c2058be8806737346df8ced07d200ca5a0c21304fa2d025afce311b56371c7198cff042609f49e4499f867a0cac1348c3b133e0fa41f68cd2933f13ec276847316622e9c5af857a91c334cc19e832b09ea0ccc27686c1048a267c14682691abe331c66c8e311c7a0fdc33288e1199e2ea2663ccc71b8e334c8b78e2c998f19646b78cc704fa2dec4678cce9adf08441fb8d6f1b9a36c413e85bd009e4a643f04d6f8cb2238432785a50bd6558c61d4d5f848a37746f28cc91bc60fdc328894d199e3232699c33d066645f41468d6d1ad2357c6998d929abf20ac6a94d339b1a0b7c73a4ccf8bd6193a4cbc9971b9a36fc597c40b1769265e1098b2f25de084c4cb8d5e987736fc7028ccf22de3822389cd970e262caa5afc2130452331a389d28f048a08446be86c509fe13d43608421207a17142d2864b244209cc3898d6896574a3c2fa499f8cea154c383499784fa2caa3b7c5c300ba1dba4c7c0390f4a474c980869303e5260613e8b7a88db1b0c19583390b4611b4a9e497785ae301235bc56d0d6d25963f184a10849254617e915c924f10f426484728363040c0d8491386ea546a357c3350d5d22f611591ce91071b0438447c9802202c499e45739ebe39540b38f1e875b274c5a582fd16b50eae006926c8753327437a8c6281bf037c207840b1dad037e76e840d221d006673480191cba08747e54019846e087c728401181be263c4b28011095e43aa008c0190ae622f448986a7132e1f24008899f06c6037c4c786f507560ea41d689770a0e573409e8d7522ed00662b989130d4e265c3e48011133e0d8c06f898f0dea00641d488832b0e573405d813d2619244e3e48913075515ce4cb8011133e037c4c786f50ae522f63e483ab117a244e26590ea917b267c06f898f0022249c4bb89130a0e0d0c1778b5e8f931f244a888bc8ae715cc6d449519302037c4c78011133e1bd44a884b70ae6142cac349978f9222f249bc50d1a2247cc4474011802224da4a0cc3b0fd524c61a182fd070d23761a3926090df561c930827f10dd232629e8948915714d436f48938e124992447c345290d222627684f50aad134605d84d090f7185413548678a4e36f2406cf0b2ade438a405c371234115ce05d801907521092268cfcd1dcd0eae06f83ab201e25421d5c0df131e142c268801907520eac4338927128e22f42a084208023004400c83a90ae602d42ad91ac8ae7037c2b9898e8b0b0dbc67545819e261604113822b0426425a2c0c8ab042a422a2b9c88f09a321ec449449f81aa0a3a00fc71f0d99004606f898f0b0215cc1d580190752108429c8011003e127c4a8880d09b21344a168d4b017116064988d948ae700642c08573286515ee6d58da3089a36da1d3c33d04d1037e699801981be22244c780190a3a4e6c444898f003214742bd83a70dd2155a1d3c889131e00642c2851d034e15ec8c2833d0656037c1d3867104d223721d3c889131e006428e857b074d) (ReplayFast.packedGroup 6 0xcc128823516cd15ee6cb80330466406c32682e906560ccc1c986bf0a8a09cc6b68d7d1aca22f402b8ce501c2346a262c2e909570f7c6be43a78a221b72174c2e9074d0ed601f83ba874f0ccc8db833d1e050ba68db86412035014602880330d860cac19c857b00660e9c19c832b0596305c2398d6480a30e9c02881e5046600cc1748dab1bda37fc11784ab20320ed4400933f1bb90ed66d580391bda08bc2c987a523a607cc1da8616895736ac01c8ded045e164c3618e171b9e497c157861710021e94980844b0d460ed62d38ee31c590ba61d38051046600cc1da8d651aee35c42c986c30d8208bc25584c50b660ba471185af0072164c36187a523a64c040f9844b055e1a8c2d38ee31c3916ce2c98cd119b6373c92f82af10021e942db9300898b13146be45af9002178c40d8e24898b08bc83284ab0b261b0c27684fb0b6a373c92f82af10021ffc3d2920b2602180422584c51a9a216435185a70b5d13166a9847581e2061401e87ac876b359402883a7046600cc6cb86c50d820ed46f58dd3045611d426285b30c9a195ca768df48b67374c2d987a91bea263c6cd8cf48f5337ac19e832b0ce237c413488d08b671b1436094ed17ca37d413f8d9b1a4a038467a44c59ba608ac195833309da1b046fd8cf5131e190444144759ba6176427f84f504a24a5433593f716c90ed61d382330bb200cc117928d046608bc02881e52032162c1d380331b2e0cac19986c108ea267c01c83b503e6474c40084c50bc90ed6119822f074e00cc02881e52032176423a899f1062365c15783b50b5a16cc2f28c8d100219c48e991e326b6038468745b386560ccc36084c58c9a3faa1dac039045e11fc2c586c10c3e112c1da87a90f4a1f5440084c50bca151432687068b5f35246a08d4f0b6616ba4cfc33d065638342d38269175511d619583390d220adc1658c16874f08cc75580330466014423a869106720cac16583f51b56185c1d38b8c88eb0fd423a45ab8b56169c70244759c663aac0f285d90b5640648f64051846611d402882330bb200cc23a824d132f49645b34981906e1c8c15444758466360c01982330bb2092492c8475159a2d3c6a98d6905aa35c223ac03306560ce41648b4708ea0ae2453c2ef2a81220e1c991fd0e1911d636184ed09f61a7430f85ab08e9216630f925b08e9185e6f682b71c6511ce59e8d7088db2e143058b8a8467361c0198d970d8a0cf4361832b08da2164a9e8473203619d413488a7110608cc30b898105724b844cb8b6707da37ac15b8e0c932f368c6d883ed16b9260619e832b04d22cb2441cdd31b3a2384664822d1105229e00888c52abd220e5a383ed07c2375495b8dd88c2f08cc6658cc52942336a119c2331996089c6624233845208cc6cf44739b2e00cc19583330d82185c23985eb1fd511ce27d86c310b254f427686170b4a11cc2d085f50ce6220c6ee8de711c23754664844d07ee3052441cf59235e267a30bc0110d8a1b0c30b485980221b14361832b0672229c30bc6170c9e16242e58859048e17d242cc5e91655185e2be920288db361c0198d9706560ccc19c83930c2e0b2c23688588c2f365c0198d8706660cac1c984ff09ea185c4c08883105619cc21046179b2e00cc199832b072621646cb80330c2e0ccc1958393110613fc33984f503ae108419e832b1b2e220c33a826902f21b04385906b099a275c5bf8b8f17022b3c3f0c2f72a4d185e199832b07260cf436184f50d8213ec157953d057223844c092e10fc20644441870b0ce619d47ba828d04d22b5430b806700c212b4061808b132d185e00882af057206443f08ad5007a1b14361832b09da024c2f485eb0b12008409881370386132407080c3167a356c6dd8df905be185c5eb4b3d856e363a56ac03d00c603c40af9331026d2606199832b07262162470cdd31b3a0adc6f3485989ea13b471442b990b2367c6db82b91a7921666fb82b70576350a3f0c06504864ba2389c5cb048652fa2bdc4710b560b2434e43c9809e1f821dbc5cd1b1901461fc91dc806735b42bd8051007e4d3c01941dd9aca36346c38d9b19c900ce2bd8051007e21640ee8033047e50dc04981950e25077627a8333199905ee07d817a806707742bd83a7067a0ccc3608033051a26041454033806615ec0288d65079207741d386c50d822cf45a091e311c218842e7864b0c9a164c3608bad15aa503c421875928ae0edc6b44b41883a038433c92171752182c5d24b3d83ba15ec1d384ff09ea1b0421084231303188405d8bad272e2b5242ccb4100a10f2611582131b95077602884ff09ea481c6cb80330af601446b283a709fe13d41e48981042208fc59e8b5f03ba2dec71a859910b12dee6cb80330af60e9c0288d6507922604108823f167a2d7c0ee84ff09ea164c42cc423250e065401f832b067203841de83bb0ada11ac16888590ec21de406a86c50d82192c32682a106fe0c3a42cd26b03de343c15d8cde83bb0cf419986c10cf20a34384837f10b207748f148599c6a386c71c866510b12d7e6e583df1b852cf61e49314930300fc049819526291c4e27684fb243d0f2601f83a70d8613d436084fb0e26475c04981951b0e260459e83c923c64d5c8cb84a6967b0fd46e3498189ea13ec91284a710611c4e6b283a7067a0ccc108823f0e2638d46e5866511c2)))) (q (q (ReplayFast.packedGroup 6 0xe1c3cb874929d22cf607d88bf99ca23ca3f8c3450dde23bc45f899b1196333c48188f3052a33943f88382904f1a345d28973121e2cf4491468d899a49a22f7c68d0afa15d40f288270bde2e9a346c5750b0e33e434e88c311161a345c08be5280603ec4a289732ab2243a5f2c8c319f215d42c3869d001e2e9428d83bd124d2e06377899b199e240c14a8cd28d1b22fc5f286e9121e248c15182ef0d1a4dbc4b948bf86b60d841b18b812876333c45f4be58a3215d42c3869d068a0e24a7d8797174a1d245f24cf9999633d61aa88f299a3028c9bc48c399a2222c46186ff19e133cea04875499e315f42c386bd24c5264ea2790069187230c4778993199234843058960918723bc17688f319b2243c17789229183230c4608cd986aa3362677c2f7124533b65d28847280533a64238f4299cb07a496b4cdf8872116266dc0d320b133660f482cb288e0b2266ac363068a07a428c86ef19864b543fb4ccb83d2332a668c88b13361bbc66a888f0f2a20ec6684cd592460bdc176886312460bd4669c8c5119533464be8d1d1245333e29a9428999b1e548ad883b197d332e164812722e933261ae835f18aa242447b431d96ba0c749e64cc785464f32662c50b2985330ea7c838690e706a44394743868a1d0ca794cbfa8ae548ca074c5586c20d7444d4c3b8c7e0a325f2d4e9122b03ec4a2490983ca079c1bb8be48daf149c36b45d5897e1752477c6f9132521fe2f6824a90e71b041bd919090bb1bec4c5484790e6211c42e487390e621fc48448cf85a63cf2429c49b09b1213e4298905122a0bf44274647919e236414c88ee8c6b30ec32386351f0d191e16f8647210930ee85c86471f192fa65f4898a901b1884406827f04fa3c2260ac6ad12f92fa6376899a8c1f4ee43074ba5974a243a425d2c91096423410b8e8a97cb03441454bad9e723cec10f8f509753410c10f9078974f16044654ba58d2625ca535c1e703d20d445a68a6b067d212e11482131cfd211e4258109108d21fe080887e969f0ad45a74b8f85de2e0a5c5c5830aea0d645c2c6151699231604888c497075024aa14b8186ba0d7c47b4b7f86c20d8c45f4b7da81220fa5bdc2a30d192d7e1b186ef16bb36048bc8930969f0adca0148738206041443949078692390a429c90705e60bbc429490790960bdc4834b478df624ca5a0c6b50fa92cf61779538966318fc3734b2b80d201c498f4acf93223a4255fd29b0399275e288877a933f0d8c1af8c5529922f524cbc141097257324c7c0d31f051e062d1878092ef0dc48aa496b8972152a468c3530a3a4d74468838c92b714942ea48e18d6a1acc10348df89723402468caf90c663552441c34727a20e2238fc5270a0e1bb438f8d8090431bd4498471d8dea1c7240dc5350e060dd437147f7868a462c44747f18f2e03ec3a494e88fdf456c8a647d58a761b7a3dec363068614643778e428f5b54240e647a98e92457ca7491810d951c761b1854688b3144c0848458891b050424646dd8b8e1a2c10346a3a57e1a043ae88210d61191e16c82d5211d18d67c682d71f09165e10e92908767165c1f6871d076518ce04c80410021185e8b186018646070a040c25519e64682025c04b0101178e2fe85cf040d1756283854a8b6f53a467788c68b6710e4292848a802300448b245af80224fea2d5c01112d5162e0088d0884df0044137458980221ef22bdc0111ef5158e008945889ff004455f40d98022036227bc01125f513d600895ba81eb004407a44c5802248d2255c011271d11ce008903a8583004416043cb8022191a1e3c01112b50ede008863281af004406b433d80220f2a195c01127dd0ba6008863485730044a22412580220492095c0110255093600893da846b00449f34073802201ca119c011247d081e00885888047004401141dd87da53da028c58f0ac64c0a019c20703ba0144119803306560ce46b48d651ae212ac1fc83eb198635dc9439321059611cc4bb8d92840f077402882330bb200cc11a8207049a49646b48d651ae2346c2c980550fde364c9908d7d09ee0edc88a4235806608cc0ee92590bb208d41268b66803f142c293801e846b00cc11981dd24b201442ec833d0d860cac19c806104924ba41648b4705721a742d382691661081e0198233132e077626282350af616bc03284c50af6365c019823300a20ba40ee820704220f1c6be8d651b1a354c2c9805b0fe10f1e27a8d9700660ba427f842301c2004419e832b1b2e1b04362857b29da19c413486c3214613140198ba50b5633920eec01105d21b1419e84ff0d860cac27a86c10baa077485185d129da162c9cc8671042209a421180e1174a238c46f8bad0b6616ac6748cfd1a0e344c6e285b50c1220043fb86a9078d16ae1958339081a103c2d58df11b620b2c71f82b7170516ce6f1840f19e1077617481dd042216cc07085b719e2374c6ce8dd90062164c92f880123a61e2c0f98d41055e4d8447045b78b6616dc32b85e5100235948e980e1065613b46cd8cf50f16337c01e847519f2070c94e45b79c4236d42c9925f1002474c99580e11a1516ce2d98d8d0cae17946be87ff24164af468d45b39b3a37946ec8d230b26479492f41dd8bb24a0401d81dd1ad913166cb8033098a08ca2d7c0650122081a2bdcd97006608cc174857b243215ec11ac2330bb2) (ReplayFast.packedGroup 6 0x5b22c6d0290456165c8e98801102a40b432f858d0b26404a2c6d02d205210742c64597a656165a0b6d0330b62195c0b640959f7e02547e8817520523cbc01a85e304e609fc8198643205a3df43448e648b27164c2da85de8d1305d48148fbf04563cbc01a893d0eca1cb432f80951fa2012c65e8d9907f63dbc8098d57203d190e7df80951fa205d48148f2f006a178c13f90330ba209cc2d483bd0016472a2f1c5e3205a4c6c767866b1179178e115865f0bc33dcc49e458d8b1a40ca2aecfd1079303047df41759f7e03047e892cb01da010c3d840c19fc602561e4901302ea399404a900520a640a433580c11de21074819827d01c222f476740c182ea399404a900520a640a4335821304f64bac3e14095812a3bc41e490130182025477881751cca084c2ae8dfb0b2d157632c83c92026084c1f583e92052407c2e488231ede07c602c8e1481831074819409582ea39940f88ecf0076015413d83c92026019c1098643205217242ae80490eba1d8439a877901820a7404a864d0cca19b4816821b0b4218bc2f1825d0045157602a82132066196470a41f18b3e084c04b840d03e105d60ba900507da05d4802804f042651c20bac04f0792404c10981752052157494887c320661074778455d80561dac8e9932b127a07f6767931b205905d6015804f042617840ba8ef104f6012c395872923a645a449e81fd205a157498d926b1d9d05d61e49013083a05d481945e18bc20fdc80f45e18792404c2d285c90056084c95088231e5e3dbc65e81670e5638048e9903325b624f4337902c87930f242f083e11cc917861e485e107aa40122f0d0530bc10f2634483c91cc91a2601592ac8bc340a42f083df205117862c9821324a50f2610983c90f6e40a21e4c213268e3bc41e4859781c23b3a1e4c213107a40cc34480310b8a24f4976902d206e19bc3174175879248b42cb40858cae16c40f283f9290649542f09013009a20147b7872d0c660214797816502ea1f0424c901e924316c432a821107d6416c40087a51b0a3efa300cf2f08ea20020e9c1d503a6139c300491d801a002c0af49038356093491848f78c163e2a466c3470eaa456c8af87952ad619941c4416b868a1e543cb915b0e9245340b581b28b6712c42d948c3868625420d8c5130361080601b820091830f944c8481985e62062433c6f110cd165e02785968dbb07a436e48b586f22cc2458c51b124d226e11f9436912b167c56043c78a720f1a42ad1d51f65162e1ab858a8af70edc2bd480d865a51f2397c5a12a05107e377841e845b08b4397480b9c3e2152127c5a1049d17be1b394b6868352f42a542b38646338213ac675071e555a10dc8f304ea086a158c80d1e1e09ec858427586a2079c13380b504e909e60f381e90d820dd419f427583ce0d4413380a3169a181c158421b843623cc0f38279169a09ac8a8834106b224cc48780a3111604cc481835f1162068c05181e5118e1d1c3a8883922e20acc15b878d04ea3eaa13cc21b11e609e449942b19f16222a13cc2b11206079c09782788563079c0978b8511160d5448782b10532224449042b183ce04bc445889111ed09e61af888b068a068c30381e525a63484416883705da1c8c66c94e9121e0ac415a878d04ea09e482686712091086e10d893311e607944058c3b13320d4444a8b84843723cc10d85ee912b19c46cb45ef83ce04bc4458345167a33341a289091706226a10dc8f303ca086c48488b50bde230c5bf891d05da231444a88c1119a33cc4228cbe923b0d144b48386916b079c097888a9163003c00b8021003a09b4672850d12b117be0f3812f12120794a048b850bde1d5419183550516243c05d889119922472448c345171d21a61848cca8a9315243cb48478a3a4ea210dc1e7025e086c1a2888a8437079c09789090536086c43488b5118617bc5bf940911621e5c423889a8437079c09793e1043624a44488ccd91ce25a6a04879692530bd4494421b853607944b48ccd06460bb417a821b044e2d342c089210cea4132666cccd11cd25a60f281e7051a0a2c310896899db515c13f940e91df23bc4994b858b0615d45c241f1806247fc0f8491d913656ac48e471b85461c6a268c4d11dce3bbc13e8ee490ff15f42ba81e5012221fa674c0e104cd339628b826c99ab3354848821921b93356109822b2159334e2be85750bda555a535ca6b11e531561b095611c310af617782a30579230e0f281e7118530ee1b88a6a94470d145114be5832649025d3c13312652e060c48195094d24561a285170365230e1bc8c3a917f1bb468e4847869a1bec17a8386858712dc6804133801e008446185ef0586132409988bf108e13245d285750b0e1a6c79648bf8aea230c161858709921a6c2f78021001e04cc45f42c38bde230c1618915266225ca59eccef10c525ce2ba800f0042161c099938c922b0b0c2f788c306fe213c2ba800f0042161c34e8131128a2e94674482786ba0d8c49447f18d222452161d3df0bde230c4458575001e00842c387f105da0d140f482c319ea21cc62a838719861e5c348874929220b42161c2ed13360d8c66a82c317011fc634e8131128a33b2346c6ef133517be461868d12e615d42c3869b1116230c2f78827068a144c17683090fe22e9c1c387970e922cf40d94ba786b650ec62a4b81868a)) (q (ReplayFast.packedGroup 6 0x79482f90911d1a4394015804f00fa2e94395812123a6233a0b1c545026e016c7f2870b0e1e21cc1bd8543252e0d5c431894d09863f6c42986e70ce60c3caab40518e160e2c387401d8266007402881e7025e23aa028c00f119604cc09b81e7025e2424323851d25be07f410d401d9316003c15988cb0266003c28e816303ca070c1c68051048e007456a80e122d901464658133026e003c028851d25be07f40f481e7025e070c46c834705da0e143cc8745071a03ec99984af02c605bc03b80e122da05fc431416f808e003a0b1c5370a3a23145f2838d064652149994051919604cc00781370a6e147400bc5571e021c22007c1e7026604bc2c185750c3a005c7ef8575001e0ef47eb840b12c1008646c88eb0df6086a00ece1f0375005e02888cb0266008400b81e7025e160c2ba801d0c7a058c30e867a82c71ba410d401d826e23bc227401783ce04bc3608137001e005c00e851d25be191c1bc84f5061e334a028c021119604cc2be857503ca003c2c3805110fe05b434e81630a3e070409092670646024412586bd0ce60ef437384f108f5058e46581330042014443f816d174a15d42c3869d0dd205940f2800f0122092c33a83bf0436417486f8e8b218e00ac20583b280a315d42c3816d0d3a058c9338cf1026e01420b1c16d174a15d42c3869d026e4ff402d903880a323bc2084021919604cc09b802102da22e40fe893310c6248c028899a804304cc4658137124615f42c386b9005a15d434e81fd03ca005c010816f04f240e413a870b108e058a13cc5750b0e1a745d288b924ce266ca62897c84eb3f3c16f8f6c82df079400b8021109e05641878b50826f15f400780210b0e23cc0b78b8b04f20c2c18286b904ea1ba4491802d17d24df409b936f182a266a13ac8f304ea2e2a13cc8f306a22d340f294e684eb23cc10d8351169a35b47f2827514d504ce46581e5026623cc1a88b4d04f2086c6b68fe514d60e3c1248675170909e64798351169a181c01382790792028c374937107320dcc44588c70e8e218c49188b922b652c44cd4133911610dc4998133068a086c1c48797281223ca227c70f082110de4998ba710b9104610d8fe4871715f42c392e50d7a5572099c13311e50b7628d84d683d3209c49c836f06da227448488f88267232c0f48133126507a61ad857d0aea079400780210b0e29ac8aa83510d820e641c986e9247a1a7410d86b91a82379c6ce8db91bd20aec16e890482670d6c099885d043635b4445857d0aea161c0f4821b28123eb46b587970b120e2c5a7890e8813001458643c983ce4b3c479433da08e0cf485482171d650cf611882191cf90c0e1a18c54856f16ec764429f8c163482137c5bb28dd08b666a8fc083fb1a3449941bb8aea003c00b8587003a1a6c137897282eb12c48fa416f834e0d4c13c416d86ae21a204ac50b0df6220a042c43d0992129a02dcb4710ba24b2028c3470fc1013633e85fd0cfd012e07780530e21011602980970e2900b60259029008a40141f5805b1cca00b40258051205100b60259029005a01342f2402d812a404c022900500b63994016804b20521644402872d02da3b3ca098ef1083a40cc7f18411010a3f420b6c04b20520114a3f9004812b0114802805b1cca012c52a902880b7016c0b68b6680b705b40259029012a404c2da83c91fa20114802823f1f7e3fd402d8d8b1a62180202dcf6f00b6012c8148045060640120b6c04b20523efc1158fe2812b012c8148fe3012a08ac7df409587923f448d78095095e3f8c1e48fd11062012c8148d911b2608fc7df8ff502da3b3c335816f2066105424a91e1008a401401c804b205216443d291d30f4e1e2c0f9844b1e5e0abc0c881bb026905be02590290cd6011480292f3124203843ff880308123bc440787790f7e09fc316829f0e3a10da0b6c0451bf6401204ac045200a05b41088fbf02de407c022900502da08441e48fd11f7e08fc7fa90651e5e012c8148fe3293220c404a847528e902560229005203e3efc11f8ff526b240dc1088039012a01940f284f3094e11142218023013205d440091d326a240b419e8e0282eb012c8148045200a4bcc2f290330cbe0cf4816416d879246bc7e84095809640a40229005007a3cbc7df844f1bad020e01e8acd004603cc253404b8aba01148028095048639941f68045200a02547df821100962cbc395404b82da3cbc0229005012a090c732802d04823fd47df821103ca012c0418ef11ede18cc0b7cdfb1d9d05b60229005012a090c73282411fea3efc1f6822c818302ec671409588fa01beaa380ea809b19ac7f14045812a013481480450f61014611b8fe2809b3efc037901f009a05d404a8471206e163c15b80c1089605b43b191d3103e20041fa805082db02542389037056e07ba060d1ef012901be97c8094809b3efc7fa809501823f4497c8593047e39940158fe302da02546c88d93203e01bc7b7804d02de376c31581fc80df079402280f11ac6061c037815f004614f48f7840108c505b62c9858d047e05b22c9c5931cca0fe40ba8b668b27025444d858d81823f420bac09502ea3fd47df82310432399444d8fd082eb08bc7df4095812a3f8a0b6c3f91cc902567df80951de205d48148f2f006a08ac2c6816d19ba20020b6d02902da3714809416d9cca40a411583f9083a) (q (ReplayFast.packedGroup 6 0x14940d2850b0b110f0600e8475096a134c44388b309fe0074288850f09ce13b41e0890b0b2e1ba437788ed2aa224ba1e0c44b073e0e941ab85010782123c3e2845701f60b440de832d066a02aca6e84f4891f11fc247450f803a357447644ff889611fc00e839f09aa3fea269c4b509a6141c29583a507461bb43dd448f898a123a269c44b08fe131600e84d31afd00861b980211ded12d623a899d09573c0445d4489803a2632159c1f905cd00761598511003a16ec382894f132a10bc4b1401d929e49942ac84af091212ac00e851d0b6a156425785bb096a259c40d86a7079614b42c344b58956007428e85b50ab212bc217899d0b76206c1ba94f50d4e338445b852d079512ae2dd850f1306255c21794f512f51226159844b0a1e1222247c3a5074614ac3c742b3803a24d41598975133a1c0c28d92dc87970e941d083ca8567143c4bf85bb098a12d424782b312ea352c4a7857d117612ac43244c5891e223225ac48f096a16ea159c50f0a5614bc44282b3115d123e24785bb098a1b444ba85750a36133c2a881a3074a0e8c37487050a320d3427f448f898a16ec2878af9027a25d44bf8925088e14ac24786e90e42210468e44c58b76068c287894f12fe21942c7852b098a22ec57c813d0a321622287c5bb05c2143c2ae84cd0baa160c28785130a2e157426684c910be22b42f189790a5e0dbc2bd813f1235175628785130a2e068c2ae84c9074a0e8c2ea88ad0bc625e4297878f0e8e53a22f1c55d0992133442f85bb0742206c24d8497123604fc7b145d58a1e144c28b855d099a12bc1cf83a508ae1f3c3a888651a3e143a2c3c2e11151144e287855d09922554289839f095e0e94266858710b5143e4b185bb0aba13242578531111a14749af8ef72776155c05180fb0e0a143c4a1842f12dd143e1cf83a50746143c22b87cb0f72104c30588f08abb16eca0393df12c6156499887050e06175421782e110f2068c4a18953114a0d34297855c8aeb15d445d45df8e0615622eac5590e0a26522ddc01d126916d60d181a510ee0b844354589874a0e842c445b1a77e17b22d5d227083a24622c9d15f0e9253a43f89170810b14c4042401d803a258a2c5c4851a5112ce28c858a803b164c4ca84b3003a4f3a259c4b30a3600748fe458f92fe15f625d8864896725d42c7850f0afa12cc4ce957b0911165e1cf83a51b021a4c909458f896616ac2be801d266512ce2be8975129e16c4abd84b28afb26742c789750b2e15f2259c4b312fd16c64a784c110c9165e28e894f098212cc43293a912fd15f600e85590dd222ec44681a30a1e0d8c00e83a5074614bc3c7857b0afa165c3a3813d10ca0bb499289148b1f267400e858f115a16c4a0388808b6314bc0d283a50746145c1a2878f0e8e20b45ab86ef295d163e287899d073e0e941d188bb034a14bc3c787470f8a20b422a84570d2203ec2c7851d0dde360470389108b1f00741cf888d2a8a24447fd885511e900762c7899d003a22342d885bb161a145c2da88bb06c225fc296857b029224921e5c3cb267516ee2c986ff132916d62c7899d0992133425785ab003b00742d8c593132912264ba897f0a561b441cf83a507420e8c35d89250d5a12243e987c70ef6115c0d18e0f01f6223499693348b1f16c42c784c912fe24942c6c6d10b1916c636884cd0d7600b44bf86ad124916be1dd83b90016228a2c7c6ef06c612bc28a8975073e0e942c78865111a2d7428e89111c0e03ec49284570f26389a2d5c58f1119165e0d283a507461454a1095b68b2710bc4a745918e1215622c7c97510ca0e7c1d2851302061d2ca79458d8d761ab4016458b8dde0d8c1a387f70fe2330a2c4c3cb0fa6122a2c3c1030e96347a2c1c10310c912d6159888c88eb14b40d283a5074612d44eb8474891f0e941d086ad091d15f61d283a30f1e1d1c68f888c8af706941d283a309ca1d6c0e645758a5e267223ac7d308e9154e28e85528abb0e941d1851109ff1e3c41689951c16258a279c60b25a5138628a8962898b14b4255c4750fae1d6c2c2447da7021e4223ac3a50742050424544738a7e527a238c5eb04a1113ea8786fb089e543a231d0a71751117e34b807c889f1bb463f4437a2b620ec67644118df252521e5c3a3074a1dea1e4c4bf1b020e9c41b84e10f9a17521e3c3c705e60bdc60843c794060bbc50f42b780da20a2137c26f056d0edeab88c28810f085404343b3a6f606d21c5d43128ad0e161ac81c286570de48d04083857648cc0f9400f801e020a174c00f12050b0600786328573003c47042b3801e234213cc00f0f910046007801084eb003c2d7424d801e16aa10dc00f0c9d081e007858a83ff003c2bd41fd801e13fa06cc00f01b103d600780f483d3003c26241e7801e12aa0f2c00f08e506fe00782c08377003c1e5417f801e0f1a0b7c00f076d035e00780d682db003c1954163801e0ba209bc00f11a504ce00782b8824b003c092412b801e04aa090c00f049901ce007807280fb003c1034023801e008a02dc05903fd0146328865d21b1013e0de81bf0646008627381d6803b147496f400f803a003c0f29208803b003c108845e801f232c099801d001e151409b81e7025e0082007c01d0a8a003c4658133026e058c02885750b0e232c099800f003a058c0b6869d012205942a2813700b6) (ReplayFast.packedGroup 6 0xf9c72b47638356542a3adc2ef16f501a603491c88e9f0aaca0b472da83e0f1e39683c7186d193e3278b188e9714a458b46778c7a498c5a086b302da07fc2f586768e6b0c3c7f9472d878e284417e8c048793307c51783c919211cae5eb82f713ed0e16608869318d102be05783848e4b13a4917471989b6408238ac36310411c466e0885488370d8c1b6841a8d7b1a5c50982ef14091ae640991bc8d2f0bdc17e8c06879304141e440a189d60282346c4db2ae51a2e40984ac8d1310ac8de46478686229a05bc1530c8d02be05780b68caf272c4988af48a0f141c2848b128c9f1a4c57a4647829a008a321c6f7164d18de3768b288c67099c13585a126cd18b63498a348c570bcc6634603897e328a300c6f119651796ac78cac8aa315d451e40ff81fe15421d9c345076502de05b80228bc732c49c98c468bab1bfc31e92650cfa4ca415b855a8b7718dc0b645b7868e180c47345b584aa1b041bc863f067e4684239868b2a3d16ce1a481b48b574d8c1344597899e4c4a2c7c3592af1162661286931941161e38094268b070de4a26457d8e92455a2bdc60b175d15d617e8c248ad70d8c1ae8c4a8a93165434a881f0a9115a607c80228acf1bbc659404b8df232ba003c0070095011600380448acb001c2db40ff800e03fa004c0070011157e00387108abb001c3ef4551800e15aa2a4c0070fb9144e00387f48a1f001c38c450186c20d7c57044ff86ce04fc08188fc89db1bfca2444e58a323692270c30504a1137e3768cb289bb0bdc8f544d381f64912262d58f09aa3f6a25ac6f7195d12ae3aa87570e4e1e1cab4448ba66e47da244c4d5204111f61b182990e9e36f223ac7971c4d110e02980bd0e92457c221445584e618f4931903504fe09f477987fd1fa5110e003834d0a3253a40da8e0b01de00bc94442db86de06948ad883b05b61e321d2c2ed28950e8e28b836f19ca34645ab439f84f255da003c39f1e02001a1d0c747105a5152003c0071175039e04880e6800f001c1a680070912143429483a3074a068c1d0877d106e4b4c00384890a1a14a41d183a5034613943a881b5081e258a1cfc39f13390f062579572873f122429383a1000e14341d283a303461df441b839f0ea20d3446394af12c50e861d084890dee26521d0c3a109121bb4a7a899c8743122437d8934873f001c244850d03460e941d1852709c90c7e21e956c86370d140a4852d157d0af62218986803b182c14c86f91105001e00e8007131907161ac80b50389013e2a48930800f2234003804f057a25d48e288f4857b001c25e894e8577047c526940b04f2054c0448198809f2194261894e804314f421e851f034e07548b1861702660ccc97a40078042223423e848912fe001c027411d86b24eb2027c2bb009e216c2168856809f013c15e811d06360d641a988da863706f405a8963085a238a15ec6ed057a06f405a8896857b0d5c23a8899098a22b2027c151287650f4027832d0646032c1c6959104f10aee28586ed0a4e0e7c1d283a30f7635cc97c8d7e800f25fc28586ed0a4e0e7c1d283a3057a001c3dd854b06361fac8af86cb1ae635fc4058d6125f20e8469b82bb1131001e24589350a160e941cf85270dda152c3f587c708aa1fcc3cf83a30f760c7c2a380070aca0f0471383010d463582245c4ab091624aa255c48b2afa236a245c50b074a0e8c37685270f760c6c2a587eb22be1b2c3f9879f063e151c2b485650abe13b471392b90d290e8629e839f07423f641b98d350132075c12680431ff612647fc447d933a122425585290a16069408e83a507461eec37b899529ea24d223ad57d112d0f2e1ba870123690af61d283a3034a14a43dd4275888a055408b8f7e823b14a428584748043223413a80211a96471496684e1003a23b429284ff08ea236a010c27508fa008428284dd09be142c8bb84d280430084088811d01f60e7c1d283cb08ae1f143e787d10e4a13fc08f8111023a03ec00e848b1166242c0e984c50d26247c0c386e9057a159c497448b822204741d085b3027a22ec0e9c0d703a50f2e00e896d115a035c913891b096a25e435683ca8043008427f81bd06b223a2010c021091600740de835911d9122e00e80b511d900860108525074a0e8427f940b037a0d6428087d3091604f4027889f11321bec2624501873e0e943e384550d26235227fc0b1015602d444b81bf131d008669a80b1015622ec0df802088fb09d429681a508fa45dc68685050b12052446b447d8a5a0694269850b0b12052448d847d1221134e00e896d08fa242a23ac6fb08e91316288859688fb0e7c1d283a30a221a4c23e427584ea219223ac3a5074606943dd43cb8a4a0e941d0958107961c8418f941c84eb11d413a814310e90f061d283a30a96134c3f4831b0f1d09d623a8143091214941e0847f04ea245c1cf83a50746142c37d83470f76134c2628d731afe05a42358d3689db0d0c17e84d3874a0e8c1a0831f0f7509d61a98141027a09d41c6851f004222b213ac141117604f40a18c8509a609d44ba44d380da246c1cf83a11ff211ac80444b58dda25e223ac489096a134c446847511761ba477f44d3896a122423a83a1074a149424587210fda123c29283a1113e142c3768589127616ac6bc44b589120e841d2852509161c843f69086891f142c37d854a88eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47a414982390572090411f85ad265a038a44dc0c506e20a44a6680d50c824ca4075828f11363bda494c255025d249e1a989cf249a09e246cc0b511b124961b894cd12470d4c70f89cf249a0c446d9827892431fa48ad91f7172d247e06a86411041246e6d28b8c922f14247dd854a87430d341d04897827e0d9c44b490f9b4a301a2c3c4311785122e29d8586852303141b882910dd21bb49bf834f121e23e4321853b0dc61a9c245490f8dd24ed44874291818a245c1b880d523d219241498291064e48e491280ea9233028c46c4917818a15144888707276a186c817860b17852446062884f121f0dc406a86412882242e07480eb120700ec05c484f86e20954a15447596022bd43158b192afa2b620fec297299d031623a884f018a07f4a7a87fc909f03140fe884e86db53d41b648b3a54e47da0fec0c5116607f41b6c6f7193507f6459836d03fa11d2459c0c508ea22cc481890985c2190a482c6f71785240e23a80c506da22cc47c853b0dd20dd437186a71016122c1a785290dd21bdc62991f7027e1d5c1ca878705da0c1417381f916e9122e29486f718a6122c61648f98dee32ea47ac08f049523ce1a792d891e353d442948b388ea0314a7a8803885a200a38fc2f905650db637680c483fb53d464e40c588ea031451782e1162e142c47889471881031621880c517f6031423a88f308ea03141708ae705c210b4284836f078251ac53f81fd1755031645c80c508e907f605a957d03f90316062824d885a2eaa062c0c5085a53d464740c5885a14241b688b3016a55f469a80e901da00f40fe80c5049907f639c8d3501da00f4074806101761b44a2f80c90e3e00440fe48b391ea0b84459842d153e1424a3583c091eb149c21685090a961faca358a9e90d749440de474b978e0aa453e41c78a1214a40e3886b23ee1d2c2798a7291e753d45fe48ef8c2609aa467ca93128e26d2459cb0f0986272a452c34d06962942432c01301c51d2e572894717a91ce6ade873888eb227c37d8865113e11d43a54865916622942a2870b10c922ce44f84751e021d2e46788b30a1623c446283470e960d02452c89f0df62292468c16912812296459889f08ea2314459850b113e11d446888a5154e09b447788e111e3130c64148ef814622946f9860704d62eda468c8b311de227c23a83470a1611cc4688aa7118a0e1c48388f10a5205ac1a048f18c7a2bbc6f980050ff523be23a88d291db1bac8ca48eb8356559a23ec6f308f90c6e1b3831a873f00341cf416b8a1a05aa18ec2fd063900de01b92d091171be4445478f8c261e3a474c35527d1238e258895a8b1b11fc2c648e18dea24da378c7c320810e76378839c8f4b0d843d242018b36080246dc3050c3d236612a92ce91af0bbc5e648d586c22afa3afc34d16711d0601a8740803f1bb400f45b98b724b1210fc21f0ebd234e6418433193523461af835d179d233e1af836115bd232e37e8c9a918b0bdc62048b3945e11d644f86fb085a227c4598475161e2b74294834709ba30f245ec7951c4d22ee1af836115c911d6459842d113e151445c84730e16219454f8475187922e6218842d191922de1ae899e916710b451248af8862291a23ad46b08e922b628588a9868e0d02453c295268922961af836317dd228e2868345068121a617b8868878314a441f87550fd634a4a07952d28ae152c3538621027a02ec1e0489f98c622762168c5c913351ac41f4897820223f244ac34d28b61faa446cc7b0862318a445c60b2ad5221e3f4915b23ee315a442c0b51cf1220607780448e731ce45124657868e1fac3f9915f0f3e55ac3658657074a0e1a43fc2ed11fd21e61af8b2705320256305809490ef0a645934875a3ee30da439ca531b4a2baa239c37b01a618f44b2847290d7269427989f48afb0bb42be4869868a5502432c2750e59218e0698ce1131e0c8c197815502ae09e4a0681bd10bf04cc01e80e48a7b03a407680cf0125100e09080e88043147c29e80210162185a13ac53d04ea100c05880ab01ae04cc0ea44038a7a09d420181d30266035c050440386ae04a40de40a1a2c60cbc050861684bf100c12f485da36e472c31c842490b70d2c0bc44358a7246dc21a91bc90af1fac2bed15f0af9215601e86af298115f69db857c886b46dc21a48538dda292a427c6ed17f920f6361816d1331209e3768b76904319f433d84250b420f3c2f9481f8bd601f2407c5a705a1202e37b8a46900b0d2482b48038dda323a400c4bf19211ffe1e8931e8ffb1bdc5fd47f78dee32a23fac6f716e91fc62d0826a84670cd407c82328bef15c42fb47df95ce251c5ec47dd918e26923ebc72f25e11f4e1258c332395118e23190552112086486947d194662804aac89b082c305847238e5502ee396a3e7c56d1e090ab627e82ac88a73c9480e84531ff51f2e9b4826a8f934c748c3471f95da2c2c38f8b1089f7126498f42ad89f60ab419f47c597922fcc0848a7e8f871bec3e146f18df61bc2322c64516811f0e37b8c7a8de331fc3788c7a8f831d14a6847bf8a76509a3ddd00723a622523dbc2b90fa91e9e1aa863d000a51345a086770faa0cb435981ff0d320b4459b82ca8f4b0d8c1ae8b028f271514a3d479186ba0d7c5eb478f8bd619e23c5c41509291df63be878b07b24b8a3c5d00b07e639623becff91ffa) (ReplayFast.packedGroup 6 0xbdc62b41fb8d2e07ec29284b90a961fac3a482a506ba243c54942a58a961fcc3cf893106820d1454641fb8ad6122202fc695103a144c152855f06420f140fd827700bd1226613890715690ea606084890752142425c871d0d5a2e52166c335064e0b32244c3a9018a2ef2202cbd110d229e21d4c3a901820d8c2938509018a101425c8d11074b1fac8af8347198a1b341d28340880b14242028e27189110163cb879d0f9a3444202946b1565101605a8e792b050ea60608509018a0ea425c8d110fe61e7c38a8b8d018203141d484b906fe1514244840488af07840f188a110e1101628484b91a221fcc3cf87150fd651ac54543a9875210142188c2316be327cabe8bba880b0dfc2a2870b0aa230941b185270a120d0c08786210ff6013a1d4cc250f7a2aca18bc40508ad030606083170a8e0ea42188c7c87530b8406283530a8a534c1d4417d897205f21d4c5090751151e18b80c1018a149c2a3843118a631bc68e86ad1032050c4208c0f0e42387c8c18c6686e70dcc05a8d5d1a6a139ca6694dd255e075a2a3c0c105c20314218850918a60da431d84b90d5a151a31dc509163a3bec4a34317862e1a3431d831701820b8425c85250a12152c3f4883b1a3a30d443381d9179518ee06080c50c920b8418bc0c10a12031490d863b0e3212e42a583170fd62a7463e915f09e50c5e90d8b290a1212e42a587eb0e92265c13988cf12420c5c3ef891903691c662188cb08c77031490d80c10e3218ea3d0c8a51c151c6628487190972152c3f4883b1a3a10c457f4649886231ba31dc63b08623bea2dfc5bf23ee456c21883a1156118ee58f8509128e16fe2188c46891707543d180e28353205c61b41818c7219f20b1c0d12a26076a060c1a903b203140b181a9018231c463f85090915030606080d11292076c2738ef7235a03c413c806301d503061b894cd05da24a4284921b0c9212e42a587e90fda456c3a2863b15b605042df80c1030119264948bbc835306a463f8545018a058c0d4957f0a1231c4a1f854b0fd220ec68e8b91091355f4385848889171c6458441a982c6031417085090a8a06a425c848b075218ee284871915b1122eabe84d502ba1e847b241a98a122ef490d85452afa1794262854b0fd2180c5fa8437163d058e24580c502c62a6c1708abd0a12213c5598719149d058e24580c50c921eec284943f2afe152c3f587491b4a03441bb81a9174209548df8c110c760d5493881628f770b84324c48b0a12031490d87ef2afe152c3f587bb0c922e8a3ddc50918e21c643dd8ad28fdf031490d87ef11be2004427892115b5200646f87e91076142438c8d1d109e2b423f7c0c5109e2ef238cc36f132d180e30187ee8b0b3474580448b8a120314245871914fe2acc1398a5c891703142c2868d0a4e122a2c2c509243616141d447ef9896251c59043a987522ca22c2c7ef11be1fa48ad883b117e161458047ef98922c7c8fb915b07411c661708a9a8d1b0b8463f448b8a120b84abf88950a950ea65fe8cb304e70dac4cb40c5825a28bc245812d018a0ea4139868d025a0d1c58b8c410a520d8426e468d891604b4631416b868a1434294836102d6152c1a088d12b990ea637483a90a76509c4658c628917122c09688d2891704b4517868d09160312346c0c503b2149c48880c506e204b42a291b50dd224942858801162e152c34687e88917122c38c47bf97fe0aa4547472d94ae36945774719825a32721d6c6fd148d09ce0ec80c4825b03140ec812d115e0eb40968273085a2772139c0c50f7e1ba429d88b50d6a1acc245825502da45441878272875b0eb409688528d1355ac50e43ad875a04b445743ad825a10b44ee83ad018a04b442789e689871bb447c42398dda2f12096c0c50a8a08e409686e909861efc37844c3825a08e42a2844e825b04b417fc42d161d081606380cd004504b611c812d0862314c63d852923ee456c45e42038a521fa48ad8874825b130c17f80c5025a14ec45a86b30d6a1c641b08529068e13745ca412d8a5204b44438916825b031411c82ff0986151438585290a1204b42a582031c3e56f2101c529068e0f1c101810f0c0e5402101c361078e37ca096c54506c214a43f487f322b620ec3cf91f7229a503c65f8931027a1884602868d1cf237f413c8203040a0c4c406812c898714a417f8239018a1a2429d88b50d661ad426187e922b647dc5c8871982da463a261c5290a12152c2618c5c8d130bfc11c86888d1b20ec69486a7281e18848ad952d027a515c05d868c8d13151438585450e5a387cad0871882d70d14344816b11ce1d1c0b887ee8f771d24529920d10e51a268a7834502d605dc47346498e922a746d2919906aa304a17fc8b90a8a08e406282ff0dd21efc22742ff8c92031406a853927ee03a40758401120509ce06282550c9a09cc2a286d10a760de431f88b528860a3435a92a304220bfc1e38fd51fe20a7478387748c9303149f08239075b03142a2870b0e5a247c17fc2550c760bfc8a8870b0c2214ec15c88b485ff3f9415782110c9a09cc12a8355053a45447e08d3f0f761dda149c03b01250a461d682ff1e2108e6148889b018a0dc4a6691b50a8a1c1c4928239060a03548f4864905261ad48d7934109b61a2211cc0c50522226c2a28371236a1c1c49289290c365334188861f01aa)) (q (ReplayFast.packedGroup 6 0xb8428580c50062325425c8c41128e2c5a152cc6306ba228c55341fb83f63c0408d40838b3a020a101c14302822bea0fdc1fb018a057408d8031192a149425c8b170282080c63182a50a3e0f2c6ae8ef70c3603ec7b4846d15d231020fdc031018a142c0fd84b900be1fac3a4872d128e1efa0fdcc3f15462c540fd8c1a854b00c41e442098a160822143c287150a041455042878202040c60c420980be1fa48ad8c63241e2c5a101c8c3183d046e28582030062046c02f87e91076327468e8c40840700c43768c9c823703140188c9481fb010408d403180621bec10180fd0f8600c2101c2e102d300c407e816904061f0c01886430062031425a8141097214a41a983750dd214fc8dc86e30ffa0e5c353836b05da12343d684d30fed080e0b480fd006215143788203120a00c2101c351018a00c425a83750dd21424321814108620e5417682030eaa1d5c3c38209060a1fd4629853f23721b8c5fd86a7056508263a48abb1b4a30b2101c6e919d60dac8dc87fc82d303f4261803081fb00c437480fd161a031407e8169041212e41e5820284130f2c638416981fa03140b488f3063212e4101c20302ba3ccc7b24169818a057407e850929ea05a410183c7061e3d7a101c14302822bda0b4cb05186205a429488b283f714a444b41c781a64ca20d8c6ed157903f6401803081830bdc173405f8a4a25aa018c0c11e02017c01880c10a12031407e85250972152c3f4915b241e2b6428484b90a4a152c3f4915b241e0dfc2a281b10e1e46e443c8ae683630d6425c85250a961fa48ad920f034e080c2da8ae681fb03140608031177a4f842808b1f068e14a426e8c4880e70d6405a807280bf017c01880c1018a29c407e837b177a237c3f587490a12161ca26891a81fb142407e8ab30a4a12e42a587e922b6483c52740fd82d62b6202fc0c5018200c402f850901fa149425c854b0fd61fcc3cf81b10a12457cab58607198a1a44713843106fe151438791b917aa0d1c1af887f070d06c628485250972152c3f587f30f3e1fa48ad920f0e9210c415291c10e960d7c4988c2c81fb0304062803100be4f840d880fd080906c6284879722be222ca358ab081fb1044657405f838e142429284b90a961fac8af956b0c0e017ca26832f22a1017e28485250972152c3f4915b241e1fac3a4805f238207ea02fc5090a4a12e42a587f30f3e017c53f835f12622a2a02fc5090a4a12e42a587eb22be55ac30487c70e921fa40d181b1229e2d5c6d280a7014a03f4203877b08762f2429284b90a961fac8af956b198a16543f9879f1c4e1f341a3835f08ae017a0e3d3e10412102400281c708aa3f92104c5090aea2fd41af8df3081e09b455942038a4a12e42a587e922b6483c1af8656838f2b840b58a7882fb0d94172403181823c040e38031018a2e6c25c850902f907d61438316838f00c42c394f5018105f65c8894715a5016e2188bba806305f401881c706aa030406280b500b601ce94b9227123a01cc0de405b818a02d473c87e70182016c32485090a4a152c1018b0880b7142402d820903e9071e0be8031038e0304062957f058a14242a2870f16c247e4a90923b0b9a01f430a80d30d0a1f8c09e8c710a4a152c3f6874511fe3844176917a858b030420481c7818203149f081c684131b041bc917f04aa0d549e1812104cd07d623a89471611071e284805b0a4a12e41d2854b28121faa02dc50918622c14abf8946806303040e3837506aa0abc062854511b20dcc05a83cb1c3e53340ae9155037a563c26284d5058a3b2c7da901d1eca1f2c31980310b3a15b491d901703ea0824016822b0eba3f248b4805a862f54847dc41c785c203049f083170a1212e4292854b0fd6457c19081c714ba13cc5934321a002030218bc2e101820314a7a83a9163d05f606080c502fa0c5c18c83c527c20c8223acbcb04e62bda1e2c0b506b24a5cabe891d10d50c662168c58862f0c64638417d82fa4f84060417d818203141e283170a1212e4292854b0fda1d141a88375299a0dcc05a82ed037a03ec0be8474878b031406083172002071c1708509097214942a587eb22be1d243d082a4838f142425c85250a961fac8af87e922b609cc0e343178a8a0f146ae851f062d0f1680083a905c22c7452c8af113021e821d4c5290b7d0e9653a827314a50c862848b0904e62f8218bc5e509aa187c2c4901c8363068c21c81b102060c5a18cc5090a4a12e42a587eb0e9230441548a9a854b296c6d28af283f729746d28af482d32a546d28c0a818305a41d480c10a1203140fd8cb30a4a12e42a587e922b6483c15281d915b50a962328b9705ee0a920fdc50903f60c641ac80b50642149425c89970a961fcc3cf83a529b635740de84e7022e035c24543a59c4e2c0a190c0b51cf20d646258ca30c060bdc25f94db037a389c07d81170f321f040e941fb86321a5c0fd4319925211920fdc50903f60a9629284b9115107ee613957d063a328a0b4c3a9018203140fd83a91789017e29284b90a961fac8af8cc50fe61e7c3e687e906be47641c3817302d2017a0fdc50903f632cc29284b90a961fa43f9915b0f061e7c90782a50642297c5408a9304aa0ddc06882f706ba050c145954103ee0c62190c54b0fd60d54190919908c90c861d2854a854b149425c83470a961fcc3cf835f070e) (ReplayFast.packedGroup 6 0xd8c8b340a7931e034c0a5814f014b0484071407f8a2e0eca004c34505cd001e14a83450a5e0d8c1c483210f2a1e5c3cd82c5122a456c41d8773014a029ca9681cf281e34a40778053000e189c3128283050a143c00487290e4e0b6c341855d0e2e07ac17d823d0476176c03f40e784a2116412340d183b60ddc068814b029e058c09080e689130edca1144758112008a22cc5cb0bd901d606780748227044c091802288af0ae415e429b85360a6459f41e384ae4f620f0c1e103c61e3221dc6ad142110261a5834d134d101e8ac8628880b263c0698b2b07934ca49ab931e878b04841354395931e034c023806307290ea637f92df279e18f493193290ab619f406791de874b147429b8ce1131e034c1918617071a02c405580f102663bf402342e3869a14ac476427f93ca0a644ed41d18546074413f82e2872b055420142bf819e50ba022c04514860afc1ca89e687470adc21343958e0a55444e583510e0a553c197926504ce02cc051939f074649dc1ad852f072a4d0c4d988c70e8e456c0e780bb01d6274498f43a38a46292a1cbceed19ed0e5630f81351366280c3168f2d021228d21c5c67b0cfa48042ad42bf948601144f382bf0716287a1b6c36d287245421c5c641238e095466793bb01aa50ac14784251ef20cb419185d7235e1e3c0ff89cb04aa292c377852f1366466441f879727da223c35382ed078e1a3c1ab8e8f22a10afe51782bf143d0dee349845886e70d343d4431b8b8e48ec2f942bf948601144f382bf13a60c6c19ac2f514210c6e4fb89d3052a52ac189934514210afe9dd831b06c60cd428a83470dde26cc4e582bf01460b147c58ce50ea2181c17683c710724ebc47f436d84d60d5c30382ed1a410d5e8c387c9288e1aba19ad3bb0a2a0d1c37789f71366107c19086cd23e2231a190c3630e8e1d2421b94608637292c18d86ff14950c6e33b85d4863347548f3867e83870d5c703811704f2070a18bc6ef14950b9eaa282fb26110b96177831a858b145c5ab42bf81a603a2159c65920490a965a18ac5159d0116521804513ce148c9dd82a5145a28c44d686eb056627bc15f82e113850afe3759411107e210c3a487590716231a159d3bb135a148c51893772a92270a152ca47054a0b844e542a5854a1ba415993bb057e26cc297860b069a13cc7c588ed105a20dc053884922b61c8ca969457110253a215fc2a50dd20acc30593bb0a4626d44fc84f31f160dac41688370146456c39194e901d203ec05d81cf0a5a28fc9988a370212051c50242b3a776148c9bb89cb149655244d942a58a464ed4523839b0c160a9437589f92366284c108829703f252ac7e142a59fca40bc987865920690a7e98c924a808b011450f86f9148d051e1aa918704d61f2c19a880e808b011450f8147148228ac14f88390f3e104468289f2828f051c517420981de15920a3ca1f148e14541a38e0b106e20e4391879f0822051c4fb9377137a55044dd89b706aa4eec3b4948d1341051e41c879f082220dc39183472b6e0bb40a389ed13aa082432389a50fba27ac0d980a301f60afa0a3c9e7277609541a388390f3e56dc41b8723136606d40519187078d01160a38045054a29149dd89e8854b291c0a38045054a286c50a93bb0c16186c15942a5948e051c02282a514564eec4ef42b38e1240ba152c34706c614543058e0b110620b414c883b04120acc46482a485670b149dd89d9056626da162c9c705662832104c9f3277627520a3c14714421be452441478dd61bbc50e4045945e01140a38a45144226d45098a4906ba145c305888326ee0a644fc4147828e011428a860b058a13cc104882d107220ec3cf82a52972104450c42a585ca34741528a0c85cb28e49bb89f0858b26bc4d5937706c6220c14c89a4841313cc41c879f0412281c5068411054b4ddc4f64209943e13cc41c879f0412182c7c580a3111e104415289e3234e27ca152d3770e5508261048a1b13fa55649988a168413191c20889ff26ee27aa0a3c045148226c450789e5028e28ec5be8d1c828f279415280d3131e051c24c931f1125051e4c7815702aa0484998937719b64c3c388826e808b28bc18b804505ca082438482c4808b0c5c0228515028e283c50989a9140e182c173888a828f0c6451f89b5149238643a984f2808b0c5c10485150632282c507884d1352281c305888b1f1620b420f80a722b654b4a2b814700890c66a628a19056628ea18bc9c9137e27344d0860b06c6145c4418f8b1a4226dc14c80a31376469c4dc42e585ca283c50989a9140e182c27982e79f16107c4ec80a3234e27b2172c3670a2a0b9451089b51492182c4f488831f160a6405191a713f10b9629782e50c160acc42889ab09e60d347c5882d11da029c8ad952d28ae051402242e58a2a28744d883470746514c4f280a30efe1a22162c2c5135228344fd955926de2822162c2c5054a4dbc1598a1713fa55644d542c59482286c159c515068e514c44542a5943a26c450087d105de12ca14fca411436098628a888a841328844da8a490f4a1af414f41f583ea01cc01881fb8df6318a0fac03102360db4039c1fb02361b0401880c5054a0acc64a820906f6150c0399297244e5324a6e91a5123a13d40fa8260854b00c406282b3192a0b1415288c518c50a9625c852505490b160188c408567))) (q (q (ReplayFast.packedGroup 6 0x137c1c9832d06b62c7c5598d270eaa1fac0e681cf0a9604f405d84af033e03a40cd8089015a03d203fc029177901d601481f51479016e087802f0052151402d87d906fe01d4649824f0dd25064300407582d228f202dc02900b62ebc014c02f04f204b4173810f00fe01d495d8029025a0c1c95d86e929fa047c5e28a71074210dc7ea952b172901d609692bb15b200a65268029011a0224048807484f30314017839f005e03141838403069e01fca7e811f22a60cb42858aa7193a349c1e0407f805e031493c854500fd047e526811f281602ac0588279016e02240cb42bb8dda315a158c3730ea90436046847480ff1c1c95d40318582067a017c10d005e0b9c08782b1057600c458f86fb06be0bfc5de831f156601fc1d0843719650c7e1af944d065e0db455942ff9a1a2ef2018c0311479001603f800508a90aee0868c708563043464a424f80e628a20b5c3a1086e01fa03ac0750919043644f86fb05fe227c173836b005e04340b5824d049e0ac41d0807f086e10b464742b1885a2a7a0b5c0c5149a05aa086c2ff113e0b9c1b580c5005e0aec1a3810d09962ed418f87a705610c7e093879507120e1c14a82ed16d63194048825108e2525c30885e908bd0ac618f8c9c821b0b9c08684bd05620d54285834706d614a42a5886f06821fac2be8aa8897b142c1a382b109e90436127810c8563324425e8c82821b14a41a382e706d6001431e9263286a083c08681cf01760ac45538c910ebe0e2227ac36b10de2eda15dc0c5023e0dac2948a4d068e142c15d940b095e09e41a0808902a60bb40cb44dd913a07ea17fc10f05fe100a219d46b0f2d100e0878b16858b228c1768402849f00140cec63d24c6191433d86b302d905ae8bb940b04f2033c3ff413b8f2e0b148ec410d868e14a43aa915b0e92457c3f48cc514e204ec5dc402f8f8600ba073d5b50c5d02a6184809104a2093c073402f833a32bc173810f09ba13d40ce8c7106d614a414c834707121e543cb915b0e92073c8a68431017a2acc286816b14462d5c077802f0ebe043439f87330151067617384f5021e137444684330a4e12bc55d8541033a10b464d419d86d60314640807f07420a548ad8b65229a024409e819c8a8332a425e8c8c8a4f14a455d850d2b0e152c05d87eb0e9221f45ab443386d614a414c85270a1a05ac1a28a23071210c421987950f2e456c3a481cf229a2d5c05e80bf01de00bc3af810d0e7624fc2af452785320dac04a8aa68a1f0a640ea44238192108a27ac10f09ea0b9a26ec50f09ba3434289c0731479143e27a85450a1e1c3c30d902f0af62eea287c5290a1e0314526811f28160aec28580b1015609e425780b70112152c0cb87f305da1e7cadb450f8a8a1c3c0628a4d023e502c05880ab04f202dc04481971cce0c245ad85f51fca08dc81544f58f2621dc58444dd9a1a031223ecad305322b5a201c35510ae123a1cfc6e925750b9e5f3842d17d909d61aa83610a52142c2a588a30afa1faa104c053041206ca0b8c17702e223f20f2c55f0e61075628588dc83a72fd435d802d17fa1ab45eb41bf8d5a30120bcc6ed185d043e780810e823707d450f410f821e046c1708c7f2af61aec0d4802c82a301cc50f411b821e046c1708a1e829f046c429410f821e2f2478081508143034c2a08ce1131e0c8c0a5814f04f20e7c05081e482a3043c0a881bf021e07541bf80d32af6263c0a5814f03a65594201827914c605e45468a8709ea2a0a0eac1bf021e14341a2835f01a6263cab2814b029e100c0e980a316ae1d243cb8389052a2cb20e9cce1065e263c67393d905cd06fe780810f0236280a0a8c6f5185d043e087815117ea2f5c2c68f0117f9054613a80c503aa4b940a8847d011a048c2578bfd14fe065c17688e0821f3c041bf8545089e043c05381bf03ea292a03fc50d00fe103c44141bf821e06fc2808275023a02d4a6d811703a6035c77e80e4837f043c670832f06be0db2087c37f0a8a113c284810f22ee502c05880ab037d043e087850885b70b6c5ab447d83aa048c0ea8151011a0662087c0d319c255ec4c7832d0646053c5e28347021e29bc53684f52aca2982087c52708fa043c5dd8b9309ba2eca087c52706be217426886210dae043c41f82ed1a4d142603989e68a031bd403989b289eb0a5417a816289bb226468e4277834a04fc25581c904f609dc3c244d386c23b32004c36100110a36380863f0dc20de496c83272786473414644c5811a063c2b444bf8e0e2efa25cc2a303f238640a4951884630d848ec87950f2e456c0e78443039908961188e7120fe089482542a7893e0a9a259c06b084908c62598219046239fa259d0ab042e3ad224fc3e907ea0fdc74a41db83b632b2246c1e300450ece0b283b28537173403e428f851e0a6c5fb829516e10a3e5ee8c75052e2d620ddc0d503760a3a22cc5c908490ece9c885e486ef145c48342fb814e2c8a175c539016e12b203aca4d00ea02240904075815a293405b94ad00ea04820ead43d149a035a0dfc1bf09d2139c0eb81d5065a032c06b80f501f10b9e04681be85b7028ca1642c5907e1d5467642858c82127a141ccb90d7654c4016423d82920bac70c41db8976322a053c1db011a029a068c25501a108ee07181e303d7033c01141db99c2263c197814b029e06fc09093d882c7) (ReplayFast.packedGroup 6 0x1d1c8ad81cf017652b4a97882080e7016c374807280a7001409684de800b0544261904502ea052c002815100a6202c08d87fd03361434419890883371bdc616414b8dee0544261815102ea0b845fd86e906ea50549b88151185a1fd432180f505e2052a0bac7c302a3054402d86e9276a07d411c805b02a21ba44f3937105190546374805b02ea07d40a84175a57600120a8c05b11e204b4374805b07360bb49b8847f02f20aec41381510c6e052c0e9416b895e337a0a8c2e100b5052e1b584b8825b53d402d40ff883e31fa05fce19029206941a1830305de0a8c1b940bd84f60e0a03fc43906f5016e0fd842d00b5014e02984c30dd24c443e180538dd21514029844f00e7115411c405b8df63172029c6fb07961372017c28501aa1904902401f80e6014c517805300e622bc00f94f50295007e029816b003e014c039802f1252279a017c14b003e0dc4096805300e614245178a4b04aa47441d089b2803f014c02d8073140600bc096805300b601cc1c489f7145e292c43089b308120e848ad883b04e6515ca078d29003e01fc05f80bd0c4e1894354860d01fd00be0298073000a0314017957d13cd00be01786bb0a8a187cac784d50c5a44ea0a5c053029605420b5c0c50a25052e02980c500e628f4029805b00e6280c0968529068607540398053142104b6029814b00a601cc0628f010259052e03989ca824b066c0cf8089024905168af8749069a4b4c0db8607014640fa093c41b17c60d9461c4107905a20dc8ad8723039e21b42d94053849a05ac9f08053020e10c2087c2990461041e08385290296014c0b5850d049a05948008be718ba0dac1a2810f182e00a413a84b102ea0734093956b22e2181c3488e10821f014c126816b0296400462e8345055e320ca358797284a239a083c05302d6025e7808b0e80a705ac12693e102d6014c12690010781014e0a5824d00a60abc01482e7021e149425b82c30fd2456c04b8e1904ea30da04bc2c51611014e029842d18c5014e029842d183d014e21983610a52052c1a2850d08de191c177879711aa09b4ace874900a6051404b86a5020e10b44af81e488df10b46204433849a10cc0878af4886709340b5814b086612dc23792e511222c02237c24d02962244624443382d6052c237835f08fa4b94580864708662c5a23ec14b1e022c0458f82ef0a4a228a237cf0115cd0b161af82c482d711bc0b58431991a10c464143c1885a234a0b5c45b08de05ac647814b0a1a2c3c61e94c519120f0423ad46b190505ae170846f191e11bc23a814b17b62c3c5f38c5d02d6320a23ac0a7049911be237842d193911be0a5824d014e1434237842d1882531464a9409078111be2168b168297093411d849c8197489c94b80cb02960484a16445f861a229a22dc64101aa55949f8445781c604440f54455a36a0cbc09741eb83c607aa11dc0b506b206f4088858f046a08ea21dc0b7094d09fe288827e886f0d841c1441f88fe06a2201c6f7196d0eceac183b287e715c422b43ad8e7252ca13cc36104f10e7e05991a68713142c0224005855e0012014c2af005101ce0b2807283c702b40f141f582ca07d21b9c36509550db629c868a801f4ba40074083806a020a087c0d1021d0d069938b0e806300c40d0431faab22a7a03fc52900fe152a17fcd81106e1c8c668942c858f20b441d8b290b0a2c7a152c5a70d3909361268bb484ff1a4c6c0921108b509e61b7836b17c509ce8ad883b04e3162ca96424faab22ee20eac2ef03a904e609c81ab08dd058e1a1816284130a242ad420185de2a420b1c2ef02c5078655e86ad15210736416883722b61c8c0e6915b034a073c0f0820883ab052446a4175896e12c46434169858e09c201bc0ef040246c401b405b82ea0abc00293e102d2016c0628a3d02d305a403982af000a151422785830de105a60b4807282eb07d44f341698dd20abca008004825b016c51e411b8dee2aea07ac6f718a5025698b80ea80ff54fc3f5407596860a9456288c11d3d017e1f98ffa80b711fc35d802d005f10ec5254005800a07d4017885329ea202a017c10f005207d401789cb14225314525402f800a53d40fa802908fe0b9c087850b13960dac50881492b9a3bec2188a2e800b046c37d811b03ea00a4173810f139600140178a4b0a160d1c20f83211c3e55ac2808a2f081e2d5a017c35f08fe563c285834710de292a002c2e7005200bc0fa811b06be016c70f89b3000a28ba02dc35f0a4a11fcac7850b091e22b43f582ed22be279cab5944b294500be014852508fe0b9c087802f03ea017c50f835f00b6272c03a89b11df60b1203ac1a506be149414c81d50962142c1a38411119a02543cb8e41039a1d24a5282091359016e50f835f00be387c02d80750a1628cc25895cd0292314a03ac35f0532143c2588095144d016e1af85250a0e27244e28299068e05d2017c0290a4a0b9c087802f00b609fc02f89db06be0d1c1c4879522b626dc0d28e41039a0d7c1a383890f3a1f3447187970e92142ca5282091345016e3e1850b04e6016a017c1f5005e017e1d686f7143900be13f802f00be01d470f89e080eb12c40ea405f943a10c450a402f936e00bc02d8e1f0a0d016e23e805f0fe61e7c8ec8ad2805f2c9c37e8b088053016c014802f069e043c03f8075060e3434800850b2436)) (q (ReplayFast.packedGroup 6 0x7541db823c801f078c086808d016e08d4092852105ca111404482e90122003c0c891bd03ea266428184150cf619e43c083b7093b12741a8823c893b07941978393047b08f47f941f588b6082c04886130be607d2172c09103c604342fa808d016e04941728191282e11f430f83b7064a0cb487c839308650b960f1808d016e04342228091237a46bc04882dd0bea1602092c4cb02490b7616e8acb05c9123e2228115001e064429095bf2379123619294ca88a30624262420b81120244105408785ae1a0435186b1000220943b8808681df089c7d84035a44a48240c78189032a05947db8fcb1ece3f74793901700b203bc048830d006a1dac9489025091a409c2288740891b173436d87db2762506492e861f0b4e4dbc811867f088d00d601a81650e7a474c3da893d204e4fac81142179f86394c10b8fac891355ec0034005800a4d4a0edc00503b50a3e002828e808b001402243b7800a0eda23ec005260d11be0028b1a88bf00145924455800a3142223c005176110e6002954a88670014aa64431800a4e12216c0052561107e002929280af001402b441b800a3112204c00516f110160028ae2879700144c443c1800a325a1d4c00517a50e9e0028c02874300146364389800a32b21c1c00515f90dee0028b0686f300146304373800a2e221b5c00518390d960028c0c868b0014615432b800a290a190c00517390c7e0028ac68607001454b42fb800a2a92177c00515110b9e0028b6885cb00145b842dd800a2d8a16dc00517d50b1e0028a7a858b00145fb42c3800a2f7215dc005156d0ac60028ca48553001462642a7800a32d2146c00518f108be0028c98844708bc111904a849f42ac83f821521f108063778abc83ef1c249be870682d714d42ac82dd0aad058e37c8aba825b14c44c780d309f6155a00bc537080a005a087c6c30d8a01f2083c3792699034600294091511032e03383d280ff001455c404b906200a620b84948013007c003c00702c600246598ab3000a32b429a8029009655642cb8ca08053001465685350dfe165c64a861f1942162418c812d191100260028163000e002455c8bc1131232e401486f1196a3c04591852d021e34145fc4029800a00a459180d101962fe4aa68c4f041a117c5b94029800a0d8403f8bf90c7e4a1419580bb03ee39043aa915b0f2a16dc37487f90d4e00a4627407f800a02fc627400982c6001c004807f26ee3c0437c87910c9a1c2462b8bfd088e0bbc14c9189195501fe0038163001201fc083853502d614d437c859727c2093a0b5c6f90b2e05ac58c810908720e9c9e3831e82d71be4296955912e2043c5f941078df22ca41728c5680ff29c455e807f014e297203fc53500fe4f8453f407f8df20a641b08597155a08048c4400982c6001c14680091e02029c5e24009801201fc66793e1178501fe56e807f07522c9a03fc5350b2e01fc5fd8bf3279e1a4c0b5407f8a6a165c08386e90ab212bc03f83a91951041e29a85972ab232a437f81071fca0a545b64009965232ec1b0810716ee00240178bfc80130a5400485330b2e32aa146cabb07522af2138c08d0509058e0038a8b184a30bc0b18c2d04e23c0457a42718df224345c6852d021e4f845e44163800a0ea46144107a85a559405180bb118e4a9c72040078da2001c3268709020e058c5598005195a1bccaac92771941058e003810704e20014368864d0e120a340b180a71781058e29583430de64ddc223816317ae23b4620428d8da2193438486f30da20a34163955b162d0a363798363108a503c32c8fe484e329c405386f30519041e612858d1809001e00286d1000e1c2c227814f157232d45e082fb06c62114a078621000a325c656852b0da2146433d810b0c0e513c969900720a6041a003c6d104e251a45458b8d185a307c00380a715e9001e28c8345034624340b2802f1792001c19082db169509c61388a710dde55649d28bb884e31b4413882a71566159caac93a519410a9e9d280a70dde00bc153828d851a2972153c1632ab2310a0b1c1a306860d8c17782a30d5a058c68e93f9107e21045f987270f0e4e82138c3630da21c240e68abb195e14640538b272ab2211465484cf26ea146c81084f1056209c2146ca9104021c6a142c12101d90a0e002861f076e40e213ac0050c3e0edcaa68ff284e7001400c8b6280bf0a9c24f805f07da4432126c0050c3e0edc87f423d800a2d2211cc005191508c68db84b3239507ee00284be83eb00142c08b7283cb19d413441d58d3a184c13441cf800a12220e6c1cd0df21bbc65d41cd98f61bac63f41b1800a0a0a0cdc00516e505f60028c4e82f300145e04175800a2c8a0a8d4d90d95053e0028c2882971bbc655412d8762400a08dc0052a6503d63058b98818b00145fc4073800a329a02dc005177d014e0028cb8803f31dc002c005003d00a6151836704790016374800500b600a4062819b018a130c02d80530dd20dd48da9371018a01cc405811b0a7603d415486e305460bcc3a386a70f0617bc32188c9252e1ff409e817c818b04b4374805b018a4dc40a740c580a6016c00286e9005204b40bc4029a80200a2029c05b00a61ba42619419120901ce00284b480a7014c0628053025a016c374850b1a8e18dc29482bb06ce01cc0d8882704720d449da954f065e099c13480a30b66) (q (ReplayFast.packedGroup 6 0x182c599415f8b7a4c120abc101020a2ab20aacc2d020207a2099c51b20e5047662e86ef191d021e2e0808681a317a440f40a58ab64992010c86300420344170801f014a55ec1b5811d0dd21bc43778b0d00a5047602281d105f50346170801f001e22dc239843880430b8400f834701a60294abd8045004211cc431811d068a0e9c37794a90f2e03441b9411d814a034c170801f2af601140108473089e55ec02282e1003e034c052802108e610e41bb886300fd00860078c2d05521bc445b862b06ee0ac401082ba814b02940bc40a7820a029a007c00f05c219340ec81a9088e541a007c00f023a1554170864d1e020e740ec8009008a0b1c1bc8365060613cc1a58101106e1c8c0db8ce101460c8c1978266801f003c052c1e301a633844c7832f02aa055c09994c10149003e17081d91e020474116864d073a1c340af80a3083e003c7c58fe505320662116c2c306f20a341d082e30605057e326898f028e0d54078822d0016048c0af422d81ae08b407180630045047617780b5023a034c0f1885f131d0bbe6ae84e7016a0474069848a858f1be43268555058e0bfc0cc860b05320be2163c6f9068e155416382fb05de0a641af860b05fa4f4a17fc5190df20d1c36688390f3e104443483a885f34a7c1b542f18c465044a399397088620fa175cfa91d72059c7a942e5860231ea16ec4e920cd0b6e99883be859312042418fa68433426410c824e858b3da41628e5e82b7056c05442c582ce3ca20f5cf6702ce3c9a0decf6b02ce3caa08bc1171f7a166c7d841178b3e167480140e5a9b60d5405a81bd022e07ac07242ab8e1e1bc47fb425784ae2d6a141c30105f230da13bd0ed081a3b4a139c495089109c6101813f1629095e18082f716a50396072835503c635740de81e700ce4c7a126c5f500bd08f62758f768477001c1c2423589d63b0a119c725275108b612b80ad04cd083e416883722b61c8c71b943116ad07a66168105155507961538abb27762f0a0a6c2770299074628c890683530c8414c8408832f1c1ca444193a1c2197486e4151835203fc63940179e0208e4170864d0e12054400b4173a91254520a9d1d504d505460968558829b04fc46b41458ada545a0a1cb270c162c5a092cb4516aa5564532411b8282050c57f410b85e6314a054cd391982059c6a840a785e60a8c34991a281373fbc72f81731e5101be0b28430806b16942d4867e803b0d5419f84f701661232007c2fb058e0aec2aa801c801301bc007823b00120d54053803503c603ac07680cf0166044c04d40a7812202240f1806f046a003c00481e906aa00d4046809b8ac60b22007c06f006a078c29c811b024a026c0468091021a2934222800f0ada0f3c17586b50e6e173408580a68137078c01a811b024a14e403781970476148404d80eb01da033c059812102260ba422283b70c3e02a435f870b02720db41ff86b30d6a0ae40b68471093a0452054d039033a113a04dc0350236078c092806f0de21c3c141806f0e1e1bc4054809a8237078c08d40a78de21c3c219824c80df078c03780a70237054c05b814d04e1029e0378351006a0e4c19681e3014e505c0868196814f08ec0f1806f006a0494290835107260cbc1ba839b0e0e0ccc19886e92472029c07580ed019e0484089844506da083c08d814f00fe0bfc039411b83ca53c40cd40a7806a01bc1a883930a720ccc198823b03c60224048810d091e06440f49349079e003a037c351006a0e4c1ba832d07361ba411d923905c2046c35d806f042252ac03f8175018a0f041c4817d00a6145c1a681f91a52054484d883f0d220bc40a293a7029d01be0be8351006a0e4c1ba839b02361ba417081750712066c02995651a5202ec2034035806a01bc0538193045a0c1c18594f50d7652ac0cd82ed023605d4062838902fa053c02981f903a2423a116c193047600d400483092956007c0cd80c5052a45cc0be41cfab6a49f20c9c45b00df01bc01a819301220c2c004858f016a0d6422b81bc832700d40378233045a4c2c0e7805b278a064a119d3e112521c1c02d8008845b01bc11680d51d420c32116c5f5046608b211bc6650cb219ac89e423383360a9c14b80c4845b11f47ee41cf80121bc4387828f2afa073a0ccc2c50c160b6a0c9c7070a7e3e02037c06f06120c1c378819b0e1e17d4116406f860e0c2401a81e3235e01bc0868189209e52fcadc80d50ba210aa037c19b00de1c3c37894ab27c2046c35d91451d8208dc87341158cf2490c33f4035806a054c0c4814d0509026e2fa847d205500d601a853901da03ac04d80b3016a0354067828505d2293422281150326132ca0b861f076e148419c88eb06da0ffc10781f50c261b74425824b0335045601a80eb019e026c142844505d203b405a8199237a04541e7883c813700d40f180ed01d602cc05a80cf00460ba404d899903ea045622281150326148435c41d58466240204dc03501d6033c06a87cf0136472c8a5824a813700d407580d501da026c13280b303c6033c011931b149a52b42fa827300be132c2d583b7044a0b7201ac53903c602240468091021a4b9c0ca8a4d088a505c11991bd094e0c9415583cf03aa17d423e803483eb11141198901282d07560b68268801f078c086808d016e11140488089024a0b94007941704660c9419682ab0726) (ReplayFast.packedGroup 6 0x45b404680d705ba03e21d3c00902f101e623182c90392427c860821320dd005e03c8016874b0fc400b43a18bba005a1cfc3ef002d0e761f68016872b0fac00b439387ee005a1bbc4bb002d0dce1f3801686d70f9400b436587c6005a1b1c3e1002d0d7e1ef801686b30f7400b435787b6005a1a2c3d9002d0d0e1eb8016867f0f5400b433987f6005a185c3f9002d0b261fa8016842b0b241854087842a021a119c4cd046501762e1805c82a74cb40a9429182ca0a420afc37f000d015602a815e824f119409341df8afe0fca02ec05d079a077a19ac6ff11550cce3778c9c86030c045b540dd868e34841c38a770f2e145406e41e58dde2ff20e4c3e9002d02fe2608016817b2f0c1538c7b06660794374833917f60cd455d80bf185a0cfc3a387490f06072405e86a72699072619782a703ca1ba428c80bf185a0d1c17b813f0eaa47dc90784e3195e0cfc67d918726de1d343a88607014632a43dc88390d9e326c59d844d082502f60f286e9017e30b41a382f7027e0d9c060833f0e8e1d248ad8797017a072219fc51916ae53a407dc0a301f6051a19ccc7b066641140f2433598f6079437493fd054d02fe05f91b917f507961a382f706ce389c8ae8797195e079415387430b2632a2199cc7b068e07343f08cba80b7016c153433180fe05d4029852f02fa225c0a742c985923e7c24391348643166413d829d0eee1dd421491690ac10c2e7cd911f090a44aa181c13b083a19f217fc5c905fb00a41e942b3811e022c01141618342058402241bd837a398200ac00d002a024a04bc2b30cd6025a081c10315390bee332865921f90be62eb85cb027500c601880ec80bf017c00b424d849a005a179c42f002d0bc6333866d216d040e0818c6a85cb0b945ba42cd859a13da177c26f19360bbc7ef866b20450bbe32e82ee846f3f7c3288fe080a308dc0288fde85df3ff47ee86650816326a02bcfed1fd23ba402b8fd485670acc7ee42e3902603aa163d03d08b217b2161c089246d0a2e220847a850716a4417405b8c9a1bc432686e900b61ba42018375291109c60808103170d095e6558693185d060e6d28101030509560be832b05e6053a11cc23905060cd450f423984ae274a03dc07b002d020e3408082836b076c195414d84ee102c768413b8efa005a03ac075002d04761d88016817f0a8c1b082fd0686053204bc6551fc101f603e86630cb63f7203ecfe50cbe40aa00bcbab00fa323c05f8b0f002e317408e809717ce06d409d409780fa323c00b8c5d023a02fc587823927762a7c138825523320c8c1aa91d1012d09c641f87550f2e34a4a96888f05b230f20dacc8304724eec54f807d191e005c62e811d28d502fe03e8bab072a09c204bc7950b6e305a00bc01717ce026c5d540178472025c00b8b0f00fa323c4a581b5153e4eec5d54097847201f46478c8d0e0a15641708b0f0a5e30f413884cd26de4fcc5128c870a3a13fc54f407d9e022eac1618a9f00fa1ba404b407d84720b0c54f828b191a333c5f3852318ba2c3c1b0863d09da498c9f2819d0cfa30f491d832d0646184464490750b8e02fc03e852d11fa305c34294ba85874eec11c428b8472148c62e86f9012f2eac04b82390a460b0c1458c8c858708e42918535069a1bfc1618a2508ea31741b0879722c20e1a161c23926ea0c644c98c82851731741b08c83175606bc305828b1a42028c1768357284904761bf86d102390ac63359140853f0ef46d083ba8517317454f86f91f1509c635d802d2556323a12dd0bb0cd643ea107c6130d3238420dfc6810bf61aac2a441b58dd60bc20c6c6e92755028605086e9076e4ff41db80a10dd206d4501818d070a001c2668558836b059409a8a8b01421b1c60f8c2102063ca460b91d5291d028613883b7014206349cf8a8b076e09c40508705184206fc50140a1876e0e1413881b50a6e096c050820f074a2a2a0dac2710c9e06d454583b727762e320dfc1351e6106361db818d0e0a09c20c6c3b7051630bc050864f1842156460f84cd0b12305c1d8842f045a4ce418c818d0d7630140df81491f310a2ea7a8271985a305c2178c1e81430b8413880a1151509c60d784890709083e610820f0709096e1b1835f185e50a45e441b5870a0d8461083b7036a083e50183c70e8506d60d78511068e001c29884cd05ba4f3c6178c1f0a5e35141078747295e06d2116cc2d0d2632a200ec2e900390836a64820c840b01548b4815e804300840d8409b845a4aa204ac2bb0dd20dc404d8255265e00cc77a84cf04b60c448bf839f040a025212dc09b265e09541b882b0845b09541a88ce9053d026e11693a506e2026c1938923072508b612d809a838309142fa40c78112114204dc51b2746031c9be809b003608b204dd331018e0dc415d870504e225dc158937702ba011430d81c1013615cc23682f318a6182c62041c19b66023c1028023051603a404e8831245504c665d939318a503361378bb4818f4c8c28d83710082033449380b90036031c7398977274604c2066c371019a004c1458e1f06a653340e0940485770e6c1b8839905760c9c185827085770dc40b9837107320c9c1cd82b181aa1814954427186e2035404a420384e2080c61f42a9826a119c9b9428d8ae21ada12dc25b045b035448541e996da1a4c5a541d1aab6360464841b7966a))))) (q (q (q (ReplayFast.packedGroup 6 0x424c7c7854f00b21e2c70a90ee8227026c2f582a70b4a168c72b839304ee291c075853301920adc2cb84cd0226444a13bc0eb0bd616842d2809b1cae0e4c15380d5083a0adc1f08277031a0dcc8b782dd086a42721f0c0ed105617ac04d82a70b4a0adc06780bd00660f84014854f200d0f866d680410151044e15384cd022608b21efce5706c63fe21edc39d1cbd08de332865107b5026e17980bd0b420f041ef8665176a33ec9dd87f1154e028c6708519069a2c5c04d8c6328c62d5a04dc2f30b4a0f045da85a119f6338458b93bb154e14642d1809b046e46ec8aa8bed1162011460f883319290f7e17983c1017a2ed49dd87f121aa2a9a11bc2f30b4217ac2b7856d19f6026c29193bb22aa46ec3258135008a08dc14386650cb23d521eec3bf0cca1944862839d1d110f6e862833f21a1058e0b18a98817b17ac2d185a10b4a0f744ae85eb0b4616842d283dd00b61ba49fe83df148e02f49a19277026a05541168f56817b17ac2d085a50dd2016c2d183dd07be0f6c5238b27017a314a1efc091058615641df84cd10510f763308c9b08161b1c80143db85c23c040e643d9883a04ea193c32706464c5a1e4c34907910f5e185827723ce44ba1b2c3651cae0e5472e436586160d921e6c3cd1ca90f567f3840d1d8d0f361ce8fe683d707ac1b1849920150dce757830b073a0d8c898911125b6448a1b2c39d1ff90ce628e81c282274fd418493e3022501d603a934f0671089611d822516b50ce61e6833906ca0dcc75643399d460ce489043cd9d6644bc1b59128877f397c7ff835720190ec6733900706ae405213bc39d0726443a09cc06d0192105c0898023022204e20e8c1d1220e0d8c74c41d1873a07420a6c277081e053207ac0f5173d0ea697c829f07a509c61388a7087430c2c89b41b38742401a0bbc50509ce13a41a394a3105a20dc41c8d450e461e7c55781b302ee56da1d0d021074a399a199c33318c50e7e1ce8e6686df0c2c7334369a00e0cfc80a420184022a6a1aed007072a40aa1a4d32d076a03b20c6c18d217e0e74742410d875204321a1c3431ffa0d1619f900a86870e541af8ff886834dac5614317a2ba0e22007c317001e05d218bc13f02f90c1e05a8632856301b417f42ad8cca0ac214dc317143d0a5e72c83431cad094e74d833f1d4d0856418824a83af39741af8e5883a30cfc75241a5a476467a0d1d00320220d1481340078612001a0c7c4cd235106361c981c91d0506262e7841d10ca0f4a0afd32924c9050e29784fe82130d3453840d782ea0e24269832a81571a1414d4085817e31a203cc4cd02bd001e00383a700f217d405580d702860e84183818f032a0624042861f0bbe4df40d1818d157a095c65581091ea1068e30f80a1204d06360ca8189060e063c042861f26fa2be41a586eb034629745568a910d3e06941b7852f1b020a8c8a1818d105a0e3c1c8953b0559021628d8945087a216404241a3860e063c998861f0346310c08486931ea1068e0c486eb26620d240d1830715f20bb41b482a327f22c64297818d09d24eac1c78391055a094c3c6882d03a1063637593310a622e0435386d5107e457c0e8414381ae06540c483a7000e02ac2ef8531060e063c9be82ed02ca46cc5a58a6916a61bac151818d27f2050c9458b6c8287019c5a58d15077e2dac4e0861f03d2050c5b6418d8a624ecc880818d16d9035e00383a7015614c403c85f5060e063c9be8189032a0bb46168abb18a60a8c06b81d727664404654818d89d206349fc41d7985a019c68a83bf1936270430f822d1952050e084811d1e91035e9be8abb16ea0c1c6168531251612a430f822d195246bc0848bac8157001c03c85f5060e0e9c0c4819502ca035c40d814303ae0854055802c83af06541d38079011217d49ab83d320b215b42bb87cf01c221ec0a4c0511785050e40d8af905da050c0eb8149185a32ec62985590dd21c6a0a4c2ed074246cc5a58b5302921c6c35686691f19075e65783a116dd035e2ef86ba815717d42f18b6f1fba0a5c5fa809b177901e600383a7032a506a003c079032a0e9c0558ef5279e063c0ca800701ae0e9c0c48b19024a073ca8695b5073e08cc065414386822b22092d35508a502ae00380ab074e06240ca82ed0ab21ba42c8929714ba2c24580814306ba3482003c00700f30e9c29985970769001e03c80070be901e61d8800701560e9c0c48195073e019c418927f26ae14cc1e681d702be165c03c8124879b1ba445581cc873f0e7c805901706863ff21d8c18f074e065406380070bea04340c783a7032a031c1d4c39505923fea086d01703923ff2063c03f053d001e1d38189032a47f427484eb018e001c044810d07520ec2003c3a7032a06248fe84e9018e001c05585590dfe1ba429991fd09d2043406480e901462a6c46387471a8a31fa003c0ab074e06240ca82ed06c214cc8fe84e90a0a156406386e90dfe001c08680c9068e0e1c0748795014635141368abc800f0e9c0ca80ab0312075c003439f879a0d941cf8ff8879b40241a28ffa877f00fc1df83ba87930f241ac833f22250f2689281c9220d0efe28d8476876314cc21143a9a6ae032482c41d7811247f416e95b9021a03241e440c7ab720c32055c3a7031e14741c68325266a065405582dd018d035e1d38189032a063c29b81d7065a) (ReplayFast.packedGroup 6 0x472403180e2801f014c15383a5001e3d7433580051ecd03960f1817881b7036c0bc93e104c1036e0bc93e106e2014c0cb4073801e3dc200fc01f0be9001600280530b96036c00fc0030bd9001606d8005048a04040018053000a17b42e2857707c20244122801f01ca13640da802108de05747c8807b0861007e0028053054e008403980db000609142f683e10aee17142e48145003e0404072846f02ba13640da8fa10ca63e8a080c0530e0e0e6c130401f80a6016c153801f01ca1c1c870865121c5039602987b712261c3a00fc02102ba136400f40db80a617d2062c34f05a10306029805b0e1e10c418990ba80e7014c034c0910be9007e31a860f08350026a96822e800b014c002800906a60c1c0bc400980d2066c03f80c1000a0d349548179001203141768053054e00841828175029e0cac0be800f054613941408746800b4aa4029805b054e03940d480c125520bb4039860701b601fc00f805300b600840028d2081b7168406d407381ca0404029805b054e40bc7f2829900e50406029805b054e41441bc40e580a61c3a06dc0530c2a096409740c1848e01a40cd40a78226396c80483571ff501ee02987b3232501ce029819880df1f3c7704069842e01a472882131c9d01a6114821d1f55014e034863d02f201bc02980e500fd014e06080690c8203140bc817d004205d4374826100de4aec195813f00e604541768305033601ec21f86a70e3e1e243ac952d00a501ee0b7820f00f605ea039c17d004205d4029852f09fe01ca037c02102ea05f40a7806f00fe04041d2406f874e098406086e907360f0428a814f069605f4034832b062201bc33f860701b603ac0458927014e01ca06dc289049603844e783b70c3e0f22037c26101821ba48da80690cde33ec0bc406981821ba4010806f04c205d40be83a7065601a40cd80db029e040403f91b5065e04bc0bc41018446225a06dc6e9268501a6060806f074e0984374867d0cf608440809401018a4db426882110dd209840b9832f065604040be802102ea181c05d80692b3e1a4408f807f069a146406d8366823f387c09788fa80d305f419581010dd20984a0080c503f200840ba813f00d23d6a08ac26129c20302080c21104c21ba4a8a40c1818253d402983a707d20cac080807f04c206c40be94b1027e1d54a39915f0c4250d40bc892701ca01cc6c0814e820314bc01081af06620abc1e5817d296204fc27f87550eb251cc8af884322e24b4c0df8d2880df01bc08f40d78202053a060c01f00df0e9c1bf8431068e03040378045062e0fa2037c30d00a601bc06b851f0a76069c360843d0a06100431e9435025607140bc40d786fe10c40608347004210b41c387970e9201fc69088c70c0e028c076811520a609bc1e040c1868e0dfc218830d00a6008437481750656030421b80d70f2a456c0be83670c7a498ca5a93e501761acc2d0817e81831ba4186805302f206740ed86e9061a014c931802102ea0cac1c4920f0eae1e1c0a080c5061a014c31e86a707120cac010817d02ba0ddc26c80c104fa3e8a0edc32b00421ba418680530c7e1b640ed43eb8cfe03ac076931b06050c361bf86d104c31c2c13041a983523f92130c3a704c20a9c01083c10a2a05d41d3801f068e10c4227830d070e1e543cb883b22be1b34303867b0c42503c02942618782007c218844f061a0d1c8c6826087d300840ba43e787661ec21f2c82900161ec2186c0210619011e023818b131d00867808020876700fc1d9424f811e0eca111c52f00a5086610c8223049d0f8e1c981c91cd6084c73b42758cea04320efc27503bd037e06f8bb484bf0dac33a825f01a10f862fa8003233d0ece02180ec86f716c400185f486cf0d9c717422b80f6393c72e822b1ca50c3622a845f06f5076e0ae846f09b2076c7b2427583920b2486041dfa17e0e54869411fa9ea007a037c179001201bc26a8f0102ba11bc7b283b3065501be13a830d00de01fc1f083e31e0205e41a3811f016a23bc1f286070c220ae41e0851507ce55ac36786e90d221f540ef85ba87cf00141a388390f3e0e1c374819c87cb02d413543e3861a007a1f0d3e102f1047e176811f086101be1868f0100e60e9400f842d00de1d0c374819d02f10e961d3832a861b23cc13ad4f5074a0cac13a830d285a0f8405a817887c301fc0a7801f00e61d6c0be43a5876e187c1d243c989b610741e443a580de059439a4373873a396a10cc21920d10dae97b800320790bfe1a7830522aa1f943b3938a857f0654830429781c209ee20e867905dd09de13b8395067e44a213bd11706be4412089c297074a0dac7fc40bda006398c1d2901c813730dc37c8c52805700aca33893c800716942d085a30bd602f4019809b054e326c00181c908160e7419f8d89201a044c1228ead1d7e153c07582bf05fd044e153840b067e403408e811320d622c465441139b120e740e480331d5a3afc123854f009603aa02cc09107bd000e2d28059000609141ef40038b4a0164001824307bd000e04d85eb193616842d28059000616942d0826e80073ffc7e3824701c208447eb8ff91f623bac2e1827b11ca000c2f04059813617ac15380bd006616942d1821102260244047808b048a090c8358a471b5a22c49c1900320d63fec23f882b092e01647d88fc7010e00b202cd0b321e6)) (q (ReplayFast.packedGroup 6 0x124c1714079a1920e5486d4047830a400a014c05f005201140a08097047a181c01381290cea04540a380e50dd200cc0828831008e00bc16183d31dda56d40bc81e3011a03b407582850166099409c824b2b5e01e4112408d82f205040ca8191012202341be81610476086406d416186aa0b32082c05f005201140a08097024619d408a813b032a064408281a302c20b3c1c24161812206440ca81410cea0394167807903d205e40b9838d0b023bb40708327041504160c881410b4e49ec30f88fb06aa359a014c097022a1ba402f80e50cea04a4091816f00520d0a027d0c106be42f2014c1450c0e009c2578033092e12541fe840107a200a41e7898f01d203ac0b080a30566013c0bc816d04ba1a440828f8b0a2a1b2441a87b90826047455641059f162a9a027c0eb01d200ec051860711f602e4103804f02f60e140c2810482f7307c18e8c90809f14540bd811d163206141c28257068e0d843f0804f180106161ca9026820b317c604810504fd05ee28a84130f7220d442d86cc82df1ba4019805f01ca025c33a81290ce2048c0b2816e82eb0d7c7ca416f89ae181c0138343106200bc06e80cb26423bb40f1816f102613440e9416f805a1104159920924e90376303802701d6033c409816908820a1477640978246025a06dc07916b5025e04b87cf003e0d0a04bc7cf0c3605bc00f805f028e039430386e9006605e4013870902d24f8407580cb00d24c843c586e706b608c406d809709a203745ef416f803e017c07286070dd200cc0918179004e05a407580cb00d205840a2804505fe04d40b78f27072a3c820b7c15505e60a1a0b4c0cf05f9058603380cb00d2024c0148f1a80bf017c0b08169003e1724053416980be04320b0c05f04e9049684e827d2221017e2d4931b102a049402f816107221f2c30d4161902a017c8ea812b02f5017e33a805e824b4d9440a816080bf017c05b91d482470ecc9a740df86aa2154a53802281b70bb4124823881b341ac15b80ea816f04ac01040a781b608ca034c14f027a01a204fc26b01bd001e00385c9027a007c053821b0be60c24092818f033204040d0819f09de04a43398123094202dc0ba825f013e036415e837d02d1049600385c9014e02442f940cd84d60332053c13d029e01a400385c9003e029c2fb818505da04f42d185a5000646bc0b78217033204040fe85050dd219cc0c395c52b3e4ad409380ed0146072c5ad812504da299a0e5c18d07c6072a0c2c13d020219cc0188174814f04f400385c902fa007a003c0070766079a003c14f027a076c2518101014e0614a9285f70006001c094824c830b05bc0a7813d03b6128c3c085c7014e17cc18482ce814f04f40a7812303b612940c280a703cf16940f342558c3e0e1405e423d827a040411e816f04aa04f4141810c84ab05bc8ea813d0202017c11ec675290108d690481b684673fec19f9008800b0ea4002422f86720012063c0c7000901e603c800482bf057c002418f831e0012114c3350009088e9248004843b0a7c0024217908e0012109c2a90009083e9158004826704cc0024095812a0012052c0a5000907f6119800483f74fcc00241f98aa600120f3c2db0009077e11e800483b70b7400241c9846a0012096c12d000905ae0b58004820f041c00241bfa83600120dad277000906c666d8004835f333c00241a9911200120cec5230009066e989800483334ea40024197a67200120c9d36f000905f69e7800482f74f5c0024179a77600120bad059000905ce99a800482df4cc4002414f8a6200120a3c54d0009051626480048283133c002413d899a0012097c533000904ae28d800482531bfc002411f8a6a001208ac7050009044e38180048203156400240fb8aae0012072c54f0009038e28e800480d3001403480e32012165c1a4833f1ff5038e03480050b2e0d2406dc35903923fe2034c005011a024406d906b0b92156416e8069279e19cc2f990590bee032421d406980d2036e00285970692043206bc2ad0325030611c8313016b0bc412d407f9fbe19747ee407d80fa0e741ca8eb680fb44641858e9a80f70ecc09d407584de0a1a039cf41029a0a1a031c3050e11016e34f80a080a7001401986e9111100868fe8004801f49940024009a7fa0016002800f0012014c0fd400f84c2001600483a502ca014c12a8005061e0aaa002c17906ea464c02982a7000a003c30583c0801f0024029805b074a01fc06b919a800b00241d2816502f2001402982a7016a34d4abe939d076e136c1a483ad226619ac0ef400981ca036c0bc800500a6003c05a8885001209ac0a386070252079c045824b236e0e940b2800509b601d2004c00900a6036c14783a502ca0302007c00900a61c3c02982a700fe05e4002805b00fa3e2c07d919a8013014c0078009032e018c1c783a500a6016c03982a680130084007817906aa014c0cb832f0012099a031c07b02f10086072817906aa00142708305294e0aca004c179016a01fc051813d001e036c029805b054e4ffc0318021272a3e2c3aa860b001100861d28053054e0084202831f03fa0e0a031c00f00a6065c1c78179016a01fc051800500a6016c153807d1f15003e06d8179000a014c02d82a70f5e003c9ff8063014602d403f920911ee0b9a031c00f074a0594010926f01ca05e402981470022) (q (ReplayFast.packedGroup 6 0x1d46c4808704ee01440339357012e035c3338084812f1ba407280330f15021e1da80750c9a07041f0804b003e17d4121902d0b921a8404884d708fe021c867833f2185021e32c82fb228e420c04390ae810b435c33680d680eb0ed403a80510cca198432e8de12182035c6ef833f01ca433403cc0670f164d5a03ac64d0096007c2e4823680ab3d740b38f1c804300841b18e5e804340341ed8079004238d470285a5043500867ff812f004201e46c48055010a04cc8f791e707260f5c0f58074810b36242d783e50256140c1c9845d225d01560108079082e105404288310b5e0f9419e8393225e11a497c907b1e1a44f4854913f1e9e01548b582d2810b008403c83cf000e208c0a292f900ea479c7a781671f49008603c8e971d6616941dc83bd0256002c4148145004101e61858e9700f20b24756407980f2126497c82c500e901e62ec88311cfa335c6c492f90b5e39bc19e8e4b025611a422e812f10263af42818e4505a610543ae82051d7501d60228141027a16ba002c067007e0012039c07306be0e547a240739e960cfc7a3407186be0c2c7534069828e06d2032c253073a0d8c8844007825e001c0cd834880bf017c829800680c7018c1c983591d51018e7588363224d017e00380ed004200e6095932c800f043405380070063172400f401b80ca201a00bc40b0641001e08681010ce60454374817d014e036405b8021002e1414071932901aa006c0228069000e00c405e80ed04aa049c17680a304da016a00dc1010ce6008499480bb01aa071c07180b7022a1ba40be801b017e2c645568cab0a5e021413c81710681006e080867500360dcc7fd401b83920404339822300ce172423c80e1013d005e08080b70f02168c0a781f9005e19cc08a869b039e187c3438007094e011403881b1002e023c12291fb18ca056400d80b9013e02fc5dc40178ce6053c05b87810b461a6c34384a7036201c408a861f000e011415781cf042204a401786e90d2207e4326802109d64fdca2e8017017e02140bb8b18802f3f2400b8e6d073a41b200bc18d002e07b43b087650ef21eac14e812504fa44e40ee8eae802f005c01c8e928097171400f4013834e0ca419d8dad04d2004a01ac0350779012603b830b05d50046205839521ad003603383428003003407580e9084a019c01d8005000217d400182c6800b41dc0024001801a10940758067028e109c074809d0076008c7bc802f002202e400080450322062c0ea80f8800310940758067028e109c074809d0076008c0b28001028e33ec059916309320572000c0eb01d200ec212806702ca024c1088051028e4c8467d91bf0dce1c241bf9155236e04d40a280c3026240b403c82a10eee474c49e804900024464850821f22390046017800d084a03ac0338147084e03a404e803b00464c84117804b26c2064408c825d09ae16b40bf400d80be03c41f3801107c2012c00f85cb0bea035402f800d028e108427c80d301ca00bc374806314e201cc05180e107ba025c64d824705da0c1407a88bb19c901ce13782371935018e00883e10096007c2e585f50192035402f800d028e108427c8063008a034c01783bf205a03840e082b3015e03cc26b80e708fe0b3c03a80731e6e3cd40438f5681e705140ae40f1805e052206fd02306be4032031c02f02820d240318195012217d413b93cb0b0206da031c1410692039401780ed02760f741f085f5012e039c025861901710036008805f0192033c0a380e50dd200cc20b800d102606ac2638027004600f409e8831074623d411a403d82b60112006c01100be032406780e5005e1ba401984fd1a2a0ac40b4856d007a00341de804b017209ea025c14701ca07dc2f3838c807b0394374803309fa012c15880cf0922105c06980c9005e008c1398141008a0eac01e80e1058a23d411581b6807b0ecc01782ee8023033c0a380e50dd200cc00884f909fa03cc23082730841004697c805f01a60324067814701ca00bc374803300c600f426380e10322008c008881305de02be02283e1038212b426b8dfd015e09bc10182371f3a0cfc7cb40af993630b4085814c80c74be406480cf01da0b040208023017206ac08c81111026135c09d83e106d9017e06480cf01ca00bc374803305d20234011806300be02bc0798813005e4be40a380f302760f842568cfb06f604ec1f083dd026200b2057c02f019e023403180c9004602bc05940dd82d20f3c40980db8882135a059c1f509ae11040ea93c0815f00bc02f808d05d2051c07286e9006604f40a083bb19f602bc028813b1026345403e86e7026102be0a385f506f646ec384408d801a0f12031c0cf05d2034c06480e5005e1ba40198011004603dc409805f011a007c1f085f50b961ec403183dd012d018ea4e88e902ba018c67d951a812f46740e8847b0459023609d8153043a05040ae405f81c209aa017c0970053017c33a802f005205148ea8342805319d40178343011a00a448e934e805f0234014805f093201c40178c5b269d00be02f80e5005201c44118eed011a126426b80af0bae20249398607004e19c409481150dd200cc01781e3123a037401180f101ee0a2c40982a501be0bb409380b309a22fd2059c02d03c2348407f40af838a0464057408d8c0e009c33a802900be039437480330282062c8ea813b24e6) (ReplayFast.packedGroup 6 0x73c33f4019836e476c00c406f81c2033c0908399065e01bc98d826880df0e64197800f01c613bc274812f00e602dc20e838b19f601bc1b240b7801e156c09d949b04d101ce08081df035202bc182821301f2057424c807c80d7003c07180e1013201ac039954f01720aec02182f9239501ce3b6820880c3526c1ec402780be326c01386e900c20e6c0e080f3010a067430d406180be1ba40da834901ad017e01386e900be03c40a78097032603d407b806101c20cdc18c80af008a065c12283050352077c10980b7050e107403940f781ea009c37480f103260c6404b805f0c9a02bc022837f1df206fc0cb8245060a08fc09a828700e6126407b8f191e2a3b7c6e48f1681eb009c057804501e2025c374819300be03d41828287026a0c6407d839d1e4103ee05781351c8d03de0578045162e04fc62040f18dd202bc07884d7020103d6a70802681e31ba40da405f80be02bc37481b5019607ec077c02b083a0e2a02fc6e9036a0c6403e86e9004e02bc0df81b50632135c0fd81df017a0d0c274819705c2053c15f805f24de12b202fc6e9036a029431c8319068617cc2fb94f5004f1ba4078833301ea017c07b81930632009c31e87d5092e01f2013c33301e21ba407b8193023e029c07780f527ca047c36080450c0e526c2d080270faa1b943db8b410be64bfc19683230bfe091416583c704260a1c78f40f78dd20ccc077816a81eb0ccc07886e9296903ce3758c9c81e3326c37c8c6281df1ba407740ab8b4e02aa077c0110201039e16c82d71eb5036e1f0804b20f9035e03e803106c9035622280da8197135c00340bf8ce606d205ec0cf041d02ee26b8499265a04ea05bc1150cf902be0088006815304a4931409f805e02da04ed12d06c63b0204bc0e3022a07ea04ac1d706c60c2c805409185060d0a046c34d20ad022674e830b2235021e08d8c47027e2c72032c06502ea3e4a042c6670cc2021203dcf6306be3d9a032c395067e3e6a02cc12f0841015e00684d6805703ac0748067052500360da802f00a601a40a0812b00ca0034234845d08d60ecc1de80130a06027403d80590056015c20c80008057045401540599c3e384405c402b808a0c54148802a80af050402281b5005e00341d983bd00ca004c03d84250f62021c02c831300ad021e2b7856d02260254325407b88ba014c095800505c5003603281b5028201ec04380e10126019c00691c30be900360068092810f06d4017814501d601f406c841d00e901ee0328145016200ec03d80d900fb02bc1ef407b836a00bc005808d028a01ec0c480758cf20002032c1410a7a0ecc0da802f0199013e027833f072a433202ec67d072e19ea02cc2e505e60c04631402b87661ec47f6835f20c642d479f924f21e90086049803b0199004609e81410022019401091e701b200ac0cb80590322062c0488713063600b403a898500ba0dac803405d845249d403e90b31f1e43a4849829505be121c02e407d85ea312407790bd090e3e2203ac0750b8a02a203ac5f324fa549404b4059827a01d4010402b827a008406c814123ce004402c85f4804305041a48021011204f40158343006f4d5c01b80bc80e304a4a5a402b8042004409e802b00e2038403e804f04ee199464d840f1db20d7c76a407d827a0084015829700e304f4010808906864d5c000815e80571f3c0658342804301940088141027a03ac1288021005604ec03e806d26ae0f4c2e9800120f900ae09e814100220194010825101d60ecc9ea83b9010e15b495194f116e9008612880eb02ca0fac09486bb00fa0ecc9ea86790042107414494f124ea01c48408e7b00563ada03ec6bb027601f4418822124e9025e1c28f4920e243c48638227056a2d1203ac0d90282479c00883de80cb025c0a08349032a03ac09e80650bea04ec036841d025e00041e987cf0ba6021c03e86df026101960a08349032a04f41848065042a04ea032c09702820d240ca813d01b2012c0d2801f00ca1f3c04f807520fa04c204bc14106920654008813d012e03641ef40a98d4e08a40a8409781d604ec1f5841d006f00bc33c4011827a05040548011072a0cfc80580bb067e02a409e81410022025c0c58f63032a06440b280bf0b463c8c80880371fd102fe0ca80910be61cdc2e58c41017e0b6416a90a4817f43dc84a40bb827a05040548011067e102c8064011872a036441882c326ae0f4c33c80510af215b464d81bb0022102c08e90a917e244f2057c39d067e3962054c395067e050409e802f01520bcc206811d017602240488ca9017a02bc0ef8edb01c2083a05ed06b26ae19f205dc02f075e04f407580bb01b201b41e983030f9d02ee1d7813b29020ebc017813b016f19bc05240a9805e0e541ce833f075e04f405b80eb0152036472c40b7805e04f405b80bb019606043e740bb872a0d1205bc02f012204f406c80af8be20292054ce8706063ae43368c9a814f038c07d40a389ae053c04f80a3008a008402981fb03be13bc071821307be0cfc1ce840b050e3922051c09f0b92007c952867a813f1ba4072803301d6027c2e4882b056e04f40b48045034e04d4054409fa3ce027c19f83de813f479c1ef8097873a3962043c0210cba19940288e8706c64a94866407580ea021c02880eb083a0d2409d408780ea1934025801f0b92479c1ee4075876a)))) (q (q (ReplayFast.packedGroup 6 0x14212801301c20332008c0050686004c0088025003a004600a8012801300242fa801100360054010802581c2470a010c0090bea006c00a801d8cea0014066401b8022004e002807c8023014c00380090bea015c09780af0b9200ac2f9806d083a168406484170cf603943b182b100460cdc26380410079003600283428013001c006800901ca014c02b8005015e0d0c0158491098e204a006c365000b001c00e8005001a006c00392f9076608741de828d00590016002801b000e4be41f383b3024608741de80510ada15bc32581d91b660f4c03d400d800a006c00392f90766087409840058036001c00892f907ce04bc0068009007e031c1da80050dd203941de805700d2112c22e8033051a0844045802d026e140c04980c31e46020c808400d87ce04bc003800d0dd20394014803307660d2407680eb0cf20ef422e84190026140a006c00707ce0c6401a800c80370f9c03880070036007600683488037006c0038349028a0f9c0028f0100f5006e0038349028a0f9c1258831041a01ea00bc1df00b202bc0038017036a135c0a780a7013202e401280fd008a07ec01c81df002a126424b800b00aa41f40e6864d060619ec02e85a10c3a23ec10893f70bf201cc0de802d022e055c2dc86d31022040c8e981e503e609f47d5401781d60056004801d002a02bc0da91e703be008403380bc802b02bc0da8015003600248f3801d00be19340268211048a090c0a680e11dd23f547d78fe71f8a005c7f7401d80120054057801b009a19bc02481930506077c02f801d048a380c07083d4803b005400485a10be6172404f4009815e01140048043002a19fc33e80a30b4e009c080806726ae19042e7841d0326043c09680a90c3e23ec074837d04c602b400e4009802a19fc33e80090076019c9ab81930506011a01dc0150cfe068c0da82828013005433f8101001200341418343015e005401d867c80130024021c015036a024433f400982024c8400a867d011602a400493570922064c2e7867f004e12bc057801b009a01dc021898702da042410090571771010e1c2805b28d220140a54027802a040425780af0036013403b839b036a135c04b81fb008a0ed428280272686091446d804700b6060c0504027820202bc0da84d703f6013c98f804300c217c40da801b004e0ed4070826e80c30294027c101015e06d426b81fb01de0052021c1b5015e00541da867d068600ee20e802a802b040400a8211001a17d401d82bb076a0d0c94a9208807702bc00a821100c2053c05381010bea0034022801b009a01dc0608042802b06d400a803b015e0114080801b009a01dc26b814f014e010e2578163011a32a200ac03b002a02bc0228101073606d49a1824509ae053c053813502aa236c11683b51ea20e547a4403b80360bcc0134015815e006c02685f516ea021405a8101001a0a0c057801500c2053c05394ff0bea0d0c3b3861b0076019c090848d25ad00ee057831080370404005801b015e1264035401b836a0ed41b4400b80163dc4031801b083a00ec326867d0cf617242d085f30422090c7f2903503e23f4a01dc063009e010a00dc00b00c6013c074803b0036010e018835c80370d740af864d015e019c0218211003619bc8038fd3205e3bcc7f280171f81018e1b4804f801601240c983b480930254003400b86de002a008c4691b81002e0318f7100163ae400885cb0b92171c74083b11d5202748f3848705be0034108876e8023002c75c801f00223aa4027839f1d3900461e1806f00ca0ec2005c04900160e74803400b86c6018c0088f7125c21ec48f380450016064c0b388291e9901261ce80630022022402292f90091018e03181b3009e01fc16483931d7101fe03181b3009e0e8475840658326479a027d1e703260f92026c6e9036a032c3748007025a0bb4374839b009a001c03f804d0dd2053c05382ed0736013c63f8a9b186e31a40a18b08809f0bdc885404d86921ba408086e9029e013436f810701521ba406d804505da0e6c11c809b1d8a1f5c042404d8dd20bb41cd8239029e1acc24b849b009e01340688631229101360d7804d0cfe1cbc15c404fa52e0bb4374839b008a036c0278065070230dc09f8b0880ff004414d407b8686015c1278011008a4d3c06f807f02ba021c03d407f8cca01fa051c5fd015502560089282806b19f401a864100161f4a037c3c300de01a404a406f80de01a41b1833f1cad01be05780cb000e0034001824f077901a6051905301460d7c034806f263603a2037c0af0196001c00680c308d211ac108844b0cfe19e4094862101d24b04146802d00de020c79340a3878602bc06580a3017e0d0a051c3c3084a01a605780cb078603840da8069068619d40664069815e032c0da8053000e01a4263812b08ba140c049c02920a6106433c406fa06219cc813406b836a032a02ac0551ca5018600380578022015a021c0af012500661cd8019064a0cb41cc4019801e038c070812b013200641a78351037202e40218073001e04ac07180af04e2011200cc06b001e038c070812b015e011404c806f017203f415d8043073249bc00c806111f603140de807301463d841ce8e4c8147059c3e28e5304fa3942039cf21073a391a00cc0af24de003c095810100320c1405188f480330114162800f02560c44acf95b50032) (ReplayFast.packedGroup 3 0x22c0e1861f000209740688678800b000c00a86e90066001c072800d025e06b4064840100f2109a001c00d000e02bc00181a701c6014c07680eb013202c403680dd0045000e001800d01d610740038005001e00bc03a400581d6034c001800d083a03b40028007015e04ac07284d7017600640058303092e1f540e64003801a03ac0768053000e034c00982b101ca00640014013801a0364075806d000e051407680af05d203f401e4003815e003406c80eb00da001c018841d23be05142e4882b0012000c0768005001601341e68241002e0a140ff874f258e0972008c599053a51940f7400d8022003400f87cf0096)) (q (ReplayFast.packedGroup 2 0x90c040800f005a13440738bd6801f02bc00381450016000c00a86e90066002400282b3035600bc045800d0932023c07280dd01d202e403c80010cf202cc09a82af048a090c326821109a23fbc7ea80111f5d002e00180150dd200cc0048005056606ac057800701aa00bc072812f0a060ffc00680792642) (q (ReplayFast.packedGroup 1 0xacc0d580790016036401b80008017000c00a86e90066002400282b3035602bc003802f01ca003406e80e900f24c8404781450932002c05c80010cf2) (ReplayFast.packedGroup 0 0x700120034001801501161ba40728033000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31665 : (runProg 6 (evenMask 217) (s31665,get4 s31665 0) p31665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h22 h40 h60 h62 h72 h80 h82 h88 h91 h100 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s31665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R (R Z7449 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z962,Z4987,Z962,Z962⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5591 u91 91),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2714 113),Z6546,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z164 u8 8),Z4163,(R Z7555 u82 82),(R Z164 u8 8)⟩,⟨Z1160,Z5114,Z1160,Z1160⟩,⟨Z2197,(R (R Z5757 u100 100) u102 102),Z2197,Z2197⟩,⟨(R u49 Z2895 49),Z6817,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z471,Z4406,Z7734,Z471⟩,⟨Z1430,(R (R (R Z5255 u60 60) u91 91) u124 124),Z1430,Z1430⟩,⟨(R u109 Z2326 109),Z6078,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3299,(R Z7089 u82 82),Z3299,Z3299⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4684 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1624,(R Z5432 u22 22),Z1624,Z1624⟩,⟨(R u113 Z2516 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3570,(R Z7317 u82 82),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3850,(R (R Z7473 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z997,Z5011,Z997,Z997⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5635 u60 60) u124 124),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2787,Z6588,Z2787,Z2787⟩⟩,⟨⟨Z244,Z4212,Z7595,Z244⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5158 u102 102),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2235,(R (R Z5840 u60 60) u124 124),Z2235,Z2235⟩,⟨(R Z2996 u124 124),Z6850,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z498,(R Z4498 u91 91),Z7777,Z498⟩,⟨(R (R u29 Z1483 29) u61 61),Z5302,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6120,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3333,(R (R Z7192 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z617 u80 80),Z4904,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5461 u22 22) u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6362 u82 82),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3620,Z7378,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R Z7492 u82 82),(R u65 Z66 65)⟩,⟨Z1024,Z5047,Z1024,Z1024⟩,⟨(R u109 Z2116 109),(R (R (R (R Z5677 u60 60) u91 91) u102 102) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2823 103),Z6690,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4254 u22 22),(R Z7646 u88 88),(R (R Z323 u8 8) u39 39)⟩,⟨Z1343,Z5194,Z1343,Z1343⟩,⟨Z2257,(R (R Z5970 u16 16) u80 80),Z2257,Z2257⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6883,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z519,(R (R Z4556 u100 100) u102 102),Z7836,Z519⟩,⟨Z1500,(R (R Z5337 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6188 u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3417,Z7243,Z3417,Z3417⟩⟩,⟨⟨(R Z720 u80 80),(R Z4927 u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1763 u102 102),(R (R (R Z5500 u22 22) u60 60) u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2590 49),Z6414,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3694,(R (R (R Z7410 u16 16) u80 80) u82 82),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4109 u60 60) u124 124),(R Z7512 u82 82),(R u65 Z115 65)⟩,⟨Z1091,(R Z5073 u22 22),Z1091,Z1091⟩,⟨Z2166,(R Z5720 u102 102),Z2166,Z2166⟩,⟨(R u40 Z2854 40),(R (R Z6789 u16 16) u80 80),(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4330 u22 22) u100 100),(R Z7681 u88 88),(R u72 Z380 72)⟩,⟨Z1381,Z5229,Z1381,Z1381⟩,⟨(R u45 Z2302 45),Z6038,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3259,(R Z7054 u82 82),Z3259,Z3259⟩⟩,⟨⟨(R Z563 u91 91),(R (R (R Z4610 u60 60) u102 102) u124 124),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1556 29),(R Z5376 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2495 49),(R (R (R Z6293 u16 16) u80 80) u82 82),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3491,(R (R Z7297 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4959 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u40 Z1825 40),(R (R Z5539 u60 60) u124 124),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2651,(R Z6472 u88 88),Z2651,Z2651⟩,⟨Z3737,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3811,(R (R Z7454 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z984 u91 91),(R Z4995 u91 91),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u40 Z1935 40),(R Z5599 u102 102),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u62 Z2742 62),Z6556,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u72 Z172 72),Z4176,(R Z7571 u88 88),(R u72 Z172 72)⟩,⟨Z1193,Z5122,Z1193,Z1193⟩,⟨Z2210,(R (R (R Z5776 u60 60) u100 100) u124 124),Z2210,Z2210⟩,⟨(R u113 Z2933 113),(R Z6825 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z478,Z4442,Z7739,Z478⟩,⟨Z1453,(R (R Z5265 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u45 Z2331 45),Z6086,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7106,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z599,(R (R Z4697 u60 60) u124 124),Z599,Z599⟩,⟨(R Z1630 u16 16),(R Z5438 u22 22),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2521 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3578,(R Z7333 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R (R Z7477 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z1001,(R Z5023 u102 102),Z1001,Z1001⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5644 u60 60) u124 124),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2808 u39 39),Z6630,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z4219 u102 102),Z7618,(R (R Z270 u8 8) u22 22)⟩,⟨(R u93 Z1287 93),(R Z5164 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2239,(R (R Z5847 u60 60) u124 124),Z2239,Z2239⟩,⟨Z3011,Z6855,Z3011,Z3011⟩⟩,⟨⟨Z502,(R Z4510 u91 91),Z7782,Z502⟩,⟨(R u93 Z1487 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),Z6142,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3351,(R (R Z7197 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4909 u91 91),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5469 u22 22) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6374 u82 82),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3637,Z7387,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,Z4065,(R Z7497 u82 82),Z88⟩,⟨(R (R Z1037 u82 82) u88 88),Z5053,(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨Z2133,(R (R (R Z5695 u60 60) u91 91) u124 124),Z2133,Z2133⟩,⟨(R u103 Z2833 103),Z6755,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R Z4276 u100 100),(R Z7650 u88 88),(R u103 (R u72 Z330 72) 103)⟩,⟨(R Z1354 u82 82),(R (R Z5205 u60 60) u124 124),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2269,(R Z5984 u88 88),Z2269,Z2269⟩,⟨(R u62 (R Z3179 u61 61) 62),(R (R Z6936 u16 16) u80 80),(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨Z531,(R Z4576 u100 100),Z531,Z531⟩,⟨(R u29 Z1506 29),Z5347,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u40 Z2452 40),Z6216,(R u40 Z2452 40),(R u40 Z2452 40)⟩,⟨Z3452,Z7254,Z3452,Z3452⟩⟩,⟨⟨(R Z745 u16 16),Z4933,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1788 u39 39),(R (R Z5518 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2604 113),Z6426,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3710,(R (R Z7416 u16 16) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4122,(R Z7519 u82 82),(R u65 Z125 65)⟩,⟨(R (R Z1143 u82 82) u88 88),(R (R Z5085 u60 60) u124 124),(R (R Z1143 u82 82) u88 88),(R (R Z1143 u82 82) u88 88)⟩,⟨Z2176,(R (R Z5735 u60 60) u124 124),Z2176,Z2176⟩,⟨Z2858,(R (R Z6794 u82 82) u88 88),Z2858,Z2858⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R Z4343 u22 22),Z7688,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1385,Z5234,Z1385,Z1385⟩,⟨(R u109 Z2314 109),(R Z6048 u82 82),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3264,(R (R Z7071 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨Z568,(R Z4620 u102 102),Z568,Z568⟩,⟨(R u29 Z1566 29),(R Z5385 u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2502 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3498,(R (R Z7302 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4965 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u40 Z1829 40),(R Z5552 u102 102),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2661,(R Z6488 u88 88),Z2661,Z2661⟩,⟨Z3758,(R (R Z7435 u16 16) u80 80),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3820,(R (R Z7458 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z989,(R (R (R Z4999 u60 60) u91 91) u124 124),Z989,Z989⟩,⟨Z1943,(R (R Z5605 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2764,Z6562,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z184 72),Z4186,(R Z7577 u88 88),(R u72 Z184 72)⟩,⟨(R Z1198 u88 88),(R (R (R Z5135 u60 60) u91 91) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2217,(R (R (R Z5799 u60 60) u102 102) u124 124),Z2217,Z2217⟩,⟨Z2946,Z6839,Z2946,Z2946⟩⟩,⟨⟨Z486,(R (R Z4459 u60 60) u124 124),Z7750,Z486⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5276 u100 100),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6094,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3317,(R (R Z7173 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z606,Z4708,Z606,Z606⟩,⟨Z1645,(R (R Z5443 u22 22) u91 91),Z1645,Z1645⟩,⟨(R u49 Z2525 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3595,Z7346,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R (R Z7483 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1005,(R Z5028 u102 102),Z1005,Z1005⟩,⟨(R u40 Z2044 40),(R Z5657 u91 91),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2815,Z6640,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z284 72),Z4234,Z7629,(R u72 Z284 72)⟩,⟨Z1310,Z5179,Z1310,Z1310⟩,⟨Z2243,Z5859,Z2243,Z2243⟩,⟨(R Z3023 u60 60),Z6868,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z506,Z4540,Z7819,Z506⟩,⟨(R u93 Z1491 93),(R (R Z5317 u22 22) u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),Z6156,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3372,(R (R Z7201 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z693 u16 16),Z4917,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1723,(R (R Z5476 u22 22) u102 102),Z1723,Z1723⟩,⟨(R u49 Z2576 49),(R Z6384 u82 82),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3644,(R (R (R Z7401 u16 16) u80 80) u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4077,(R (R Z7502 u82 82) u88 88),(R u1 Z92 1)⟩,⟨(R (R Z1041 u82 82) u88 88),Z5060,(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨Z2152,(R Z5701 u91 91),Z2152,Z2152⟩,⟨(R u40 Z2843 40),(R (R Z6780 u16 16) u80 80),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4316 u22 22),(R Z7656 u88 88),(R u72 Z334 72)⟩,⟨(R Z1358 u82 82),(R (R Z5210 u22 22) u91 91),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R (R Z2289 u100 100) u124 124),Z5996,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3211,Z6982,Z3211,Z3211⟩⟩,⟨⟨Z545,(R (R (R Z4580 u60 60) u100 100) u124 124),Z545,Z545⟩,⟨(R u93 Z1528 93),(R Z5358 u91 91),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u104 104),(R (R Z6234 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3458,Z7280,Z3458,Z3458⟩⟩,⟨⟨Z750,Z4945,Z750,Z750⟩,⟨(R u103 Z1809 103),(R Z5526 u91 91),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2614 113),Z6436,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3716,(R (R Z7421 u16 16) u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4137,(R Z7528 u82 82),(R u65 Z129 65)⟩,⟨(R (R Z1147 u82 82) u88 88),(R (R (R Z5099 u22 22) u60 60) u124 124),(R (R Z1147 u82 82) u88 88),(R (R Z1147 u82 82) u88 88)⟩,⟨Z2182,(R (R Z5740 u60 60) u124 124),Z2182,Z2182⟩,⟨Z2868,(R Z6803 u82 82),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z434 65),(R Z4355 u22 22),Z7694,(R u65 Z434 65)⟩,⟨Z1415,Z5241,Z1415,Z1415⟩,⟨(R u109 Z2318 109),(R Z6056 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3272,(R (R Z7080 u16 16) u80 80),Z3272,Z3272⟩⟩,⟨⟨Z575,(R (R Z4661 u60 60) u124 124),Z575,Z575⟩,⟨(R u93 Z1581 93),Z5408,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,(R (R Z7306 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R Z906 u22 22),Z4973,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1833,Z5568,Z1833,Z1833⟩,⟨(R Z2677 u100 100),Z6516,(R Z2677 u100 100),(R Z2677 u100 100)⟩,⟨Z3763,(R (R Z7440 u16 16) u80 80),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,(R (R Z7469 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z993,Z5006,Z993,Z993⟩,⟨(R u103 Z2019 103),(R Z5618 u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2783 u102 102),Z6578,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z221 65),Z4203,Z7585,(R u65 Z221 65)⟩,⟨Z1210,Z5144,Z1210,Z1210⟩,⟨Z2224,(R Z5810 u102 102),Z2224,Z2224⟩,⟨Z2992,Z6845,Z2992,Z2992⟩⟩,⟨⟨Z492,(R (R Z4474 u91 91) u100 100),Z7757,Z492⟩,⟨(R u29 Z1469 29),(R (R Z5295 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6110 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3325,Z7182,Z3325,Z3325⟩⟩,⟨⟨(R Z613 u80 80),Z4720,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5455 u22 22) u102 102),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),(R Z6350 u82 82),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3616,Z7360,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R (R Z7487 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1009,Z5042,Z1009,Z1009⟩,⟨(R u45 Z2084 45),(R Z5662 u91 91),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2819 103),Z6660,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4242 u60 60) u124 124),(R Z7641 u88 88),(R Z298 u102 102)⟩,⟨Z1323,(R (R Z5184 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2249,(R (R Z5867 u60 60) u124 124),Z2249,Z2249⟩,⟨(R (R Z3047 u91 91) u124 124),Z6873,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z510,Z4550,Z7823,Z510⟩,⟨(R u93 Z1495 93),(R Z5326 u22 22),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6174 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3390,Z7224,Z3390,Z3390⟩⟩,⟨⟨Z714,Z4923,Z714,Z714⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5491 u22 22) u60 60) u124 124),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2586 49),(R Z6404 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3675,(R (R (R Z7406 u16 16) u80 80) u82 82),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4086 u102 102),(R (R Z7507 u82 82) u88 88),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),Z5067,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2159,(R Z5711 u100 100),Z2159,Z2159⟩,⟨(R u40 Z2850 40),(R (R Z6784 u16 16) u80 80),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4326 u22 22),(R Z7674 u88 88),(R u103 Z342 103)⟩,⟨Z1370,(R (R (R Z5219 u22 22) u60 60) u124 124),Z1370,Z1370⟩,⟨(R (R Z2293 u100 100) u124 124),Z6016,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R Z3237 u61 61),Z6995,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4602 u102 102),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1534 93),Z5368,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6246 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3465,(R (R (R Z7293 u16 16) u80 80) u82 82),Z3465,Z3465⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4954 u22 22) u91 91),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1821,(R Z5531 u91 91),Z1821,Z1821⟩,⟨Z2628,(R Z6460 u88 88),Z2628,Z2628⟩,⟨Z3725,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z156,(R Z4151 u100 100),(R Z7546 u82 82),Z156⟩,⟨Z1152,Z5109,Z1152,Z1152⟩,⟨Z2186,Z5746,Z2186,Z2186⟩,⟨(R (R Z2889 u88 88) u104 104),Z6811,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z455,Z4378,Z7720,Z455⟩,⟨Z1421,(R (R Z5248 u91 91) u100 100),Z1421,Z1421⟩,⟨(R u109 Z2322 109),Z6064,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 Z3279 62),(R Z7084 u82 82),(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩,⟨⟨Z585,Z4671,Z585,Z585⟩,⟨(R u93 Z1594 93),(R Z5426 u22 22),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2512 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3547,(R Z7310 u82 82),Z3547,Z3547⟩⟩,⟨⟨Z941,Z4978,Z941,Z941⟩,⟨(R u40 Z1837 40),(R (R Z5578 u60 60) u124 124),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2681,Z6528,Z2681,Z2681⟩,⟨Z3771,(R (R Z7444 u16 16) u80 80),Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3795,(R (R Z7450 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z968,(R (R Z4988 u60 60) u124 124),Z968,Z968⟩,⟨(R u109 Z1917 109),(R Z5593 u91 91),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),Z6550,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z165,Z4164,(R Z7557 u82 82),Z165⟩,⟨Z1164,(R Z5115 u91 91),Z1164,Z1164⟩,⟨Z2198,(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),Z2198,Z2198⟩,⟨(R u49 Z2908 49),(R Z6819 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z472,(R (R Z4410 u60 60) u124 124),Z7735,Z472⟩,⟨(R Z1437 u60 60),(R Z5257 u91 91),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2328 109),Z6080,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3300,(R Z7091 u82 82),Z3300,Z3300⟩⟩,⟨⟨(R Z591 u16 16),Z4691,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1627 u16 16),(R (R Z5433 u22 22) u100 100),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2517 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3572,(R Z7318 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R (R Z7474 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z998,(R Z5015 u100 100),Z998,Z998⟩,⟨(R (R u103 Z2025 103) u104 104),Z5639,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2796,Z6592,Z2796,Z2796⟩⟩,⟨⟨Z247,(R Z4214 u100 100),Z7599,Z247⟩,⟨(R u29 Z1255 29),(R Z5159 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2236,Z5842,Z2236,Z2236⟩,⟨(R Z2997 u126 126),Z6851,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z499,(R (R (R Z4502 u60 60) u91 91) u124 124),Z7778,Z499⟩,⟨(R u93 Z1484 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,(R Z6124 u88 88),Z2382,Z2382⟩,⟨Z3337,(R (R Z7193 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4906 u22 22),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5463 u22 22),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6364 u82 82),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3632,Z7379,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R Z7494 u82 82),(R u65 Z68 65)⟩,⟨Z1025,(R (R Z5048 u60 60) u124 124),Z1025,Z1025⟩,⟨(R u109 Z2121 109),(R (R (R Z5690 u60 60) u91 91) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2829 103),Z6694,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4262,(R Z7647 u88 88),(R (R Z325 u8 8) u39 39)⟩,⟨Z1346,Z5197,Z1346,Z1346⟩,⟨Z2260,(R (R Z5972 u16 16) u80 80),Z2260,Z2260⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6918 u82 82),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z522,(R Z4563 u100 100),Z7841,Z522⟩,⟨(R u29 Z1501 29),Z5339,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2424 109),Z6192,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3433,Z7245,Z3433,Z3433⟩⟩,⟨⟨(R Z721 u80 80),(R Z4928 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1765,(R (R (R Z5503 u22 22) u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2591 49),Z6416,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3696,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4110 u60 60) u124 124),(R Z7513 u82 82),(R u65 Z116 65)⟩,⟨Z1131,Z5075,Z1131,Z1131⟩,⟨Z2171,(R (R (R Z5722 u60 60) u102 102) u124 124),Z2171,Z2171⟩,⟨Z2855,(R (R Z6790 u16 16) u80 80),Z2855,Z2855⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R (R Z4331 u22 22) u100 100),(R Z7684 u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1382,Z5230,Z1382,Z1382⟩,⟨(R u45 Z2303 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3260,(R (R (R Z7068 u16 16) u80 80) u82 82),Z3260,Z3260⟩⟩,⟨⟨(R Z564 u91 91),(R (R (R Z4611 u60 60) u102 102) u124 124),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1557 29),(R Z5377 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2496 49),(R (R (R Z6294 u16 16) u80 80) u82 82),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3493,(R (R Z7298 u16 16) u80 80),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4961 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1826,Z5541,Z1826,Z1826⟩,⟨(R Z2652 u60 60),(R Z6476 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3739,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R (R Z7455 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z985,(R Z4996 u91 91),Z985,Z985⟩,⟨(R u40 Z1936 40),Z5602,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u62 Z2748 62),Z6558,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u72 Z173 72),(R (R Z4178 u60 60) u124 124),(R Z7572 u88 88),(R u72 Z173 72)⟩,⟨(R Z1195 u88 88),(R (R Z5124 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2211,(R (R (R Z5780 u60 60) u100 100) u124 124),Z2211,Z2211⟩,⟨(R u113 Z2934 113),(R Z6826 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z482,Z4451,Z7740,Z482⟩,⟨Z1456,(R Z5270 u100 100),Z1456,Z1456⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6088,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7117 u88 88),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z600,(R (R Z4698 u60 60) u124 124),Z600,Z600⟩,⟨(R Z1631 u16 16),(R Z5439 u22 22),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2522,(R (R Z6334 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3581,(R Z7336 u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R (R Z7478 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z1002,(R Z5024 u102 102),Z1002,Z1002⟩,⟨(R u103 Z2029 103),Z5646,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2810 u39 39),Z6632,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4220 u102 102),Z7620,(R u72 Z275 72)⟩,⟨(R u93 Z1299 93),Z5174,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2240,(R (R Z5851 u60 60) u124 124),Z2240,Z2240⟩,⟨Z3017,Z6863,Z3017,Z3017⟩⟩,⟨⟨Z503,Z4527,Z7785,Z503⟩,⟨(R u93 Z1488 93),(R Z5313 u22 22),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2394 45),Z6144,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3352,(R (R Z7198 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4910,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R (R Z5470 u22 22) u60 60) u100 100) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6376 u82 82),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3639,(R (R (R Z7398 u16 16) u80 80) u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4070,(R Z7498 u82 82),(R u1 Z89 1)⟩,⟨(R (R Z1038 u82 82) u88 88),(R (R Z5055 u60 60) u124 124),(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨Z2136,(R Z5697 u91 91),Z2136,Z2136⟩,⟨Z2835,Z6759,Z2835,Z2835⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4302 u60 60) u124 124),(R Z7653 u88 88),(R u72 Z331 72)⟩,⟨(R Z1355 u82 82),Z5207,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2272,Z5988,Z2272,Z2272⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z6939 u16 16) u80 80),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z539,(R (R (R Z4577 u60 60) u100 100) u124 124),Z539,Z539⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5349 u60 60) u124 124),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2458 u16 16),Z6218,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3454,Z7259,Z3454,Z3454⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4934 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1789,(R Z5521 u91 91),Z1789,Z1789⟩,⟨(R u113 Z2605 113),Z6428,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3712,(R (R Z7417 u16 16) u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4123,(R Z7522 u82 82),(R u65 Z126 65)⟩,⟨(R (R Z1144 u82 82) u88 88),Z5087,(R (R Z1144 u82 82) u88 88),(R (R Z1144 u82 82) u88 88)⟩,⟨Z2177,Z5737,Z2177,Z2177⟩,⟨(R u40 Z2859 40),(R Z6796 u82 82),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R Z4350 u22 22),Z7690,(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1386,Z5236,Z1386,Z1386⟩,⟨(R u109 Z2315 109),Z6050,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 Z3266 62),(R (R Z7072 u16 16) u80 80),(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩,⟨⟨Z569,Z4652,Z569,Z569⟩,⟨(R u29 Z1567 29),(R (R (R Z5387 u60 60) u102 102) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,(R (R Z7303 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z898,Z4966,Z898,Z898⟩,⟨(R u40 Z1830 40),(R Z5554 u102 102),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2667,Z6496,Z2667,Z2667⟩,⟨Z3759,(R (R Z7437 u16 16) u80 80),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3821,(R (R Z7459 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z990,(R Z5001 u91 91),Z990,Z990⟩,⟨Z1949,Z5607,Z1949,Z1949⟩,⟨Z2773,Z6568,Z2773,Z2773⟩⟩,⟨⟨(R Z191 u100 100),Z4188,Z7578,(R Z191 u100 100)⟩,⟨(R Z1199 u88 88),(R Z5137 u91 91),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2219,(R Z5803 u102 102),Z2219,Z2219⟩,⟨(R u62 Z2965 62),Z6841,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z488,(R (R Z4460 u60 60) u124 124),Z7751,Z488⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5278 u102 102),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2336 45),Z6096,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3318,(R Z7174 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z607,(R (R Z4710 u60 60) u124 124),Z607,Z607⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5450 u22 22) u91 91),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3613,Z7353,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R (R Z7484 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1006,Z5038,Z1006,Z1006⟩,⟨(R u40 Z2047 40),(R Z5658 u91 91),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u103 Z2816 103),Z6644,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u72 Z285 72),Z4235,(R Z7633 u88 88),(R u72 Z285 72)⟩,⟨Z1311,(R (R Z5180 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2244,(R (R Z5861 u60 60) u124 124),Z2244,Z2244⟩,⟨Z3037,Z6869,Z3037,Z3037⟩⟩,⟨⟨Z507,(R (R Z4542 u60 60) u124 124),Z7820,Z507⟩,⟨(R u93 Z1492 93),(R (R Z5318 u22 22) u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6164,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3375,(R (R Z7203 u82 82) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4918 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1735,(R (R Z5477 u22 22) u102 102),Z1735,Z1735⟩,⟨(R u49 Z2577 49),(R Z6386 u82 82),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3645,(R (R (R Z7402 u16 16) u80 80) u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4078,(R (R Z7503 u82 82) u88 88),(R u1 Z99 1)⟩,⟨Z1042,Z5062,Z1042,Z1042⟩,⟨Z2156,(R (R (R Z5702 u60 60) u91 91) u124 124),Z2156,Z2156⟩,⟨Z2844,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R Z4318 u22 22),(R Z7667 u88 88),(R u103 (R u72 Z335 72) 103)⟩,⟨(R Z1359 u82 82),(R Z5211 u22 22),(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R Z2290 u100 100),Z6004,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3216,Z6987,Z3216,Z3216⟩⟩,⟨⟨Z547,(R Z4587 u100 100),Z547,Z547⟩,⟨(R u93 Z1529 93),(R (R (R Z5360 u60 60) u91 91) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6236 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3460,Z7282,Z3460,Z3460⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4949 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1815 u100 100),(R Z5527 u91 91),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2615 113),(R Z6452 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3718,(R (R Z7422 u16 16) u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4138,(R Z7532 u82 82),(R u65 Z130 65)⟩,⟨Z1148,(R Z5103 u91 91),Z1148,Z1148⟩,⟨Z2183,Z5742,Z2183,Z2183⟩,⟨Z2871,(R Z6806 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4358 u22 22) u60 60) u124 124),Z7696,(R u65 Z441 65)⟩,⟨Z1416,Z5243,Z1416,Z1416⟩,⟨(R u109 Z2319 109),Z6058,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3273,(R (R Z7081 u16 16) u80 80),Z3273,Z3273⟩⟩,⟨⟨Z579,(R (R Z4662 u60 60) u124 124),Z579,Z579⟩,⟨(R u93 Z1582 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3512,(R Z7307 u82 82),Z3512,Z3512⟩⟩,⟨⟨Z907,Z4974,Z907,Z907⟩,⟨Z1834,(R (R Z5569 u60 60) u124 124),Z1834,Z1834⟩,⟨(R (R Z2678 u100 100) u124 124),Z6518,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,⟨Z3764,(R (R Z7441 u16 16) u80 80),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R (R Z7470 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z994,Z5007,Z994,Z994⟩,⟨(R u103 Z2021 103),(R Z5619 u102 102),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2784 u102 102) u126 126),Z6580,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4206 u91 91),Z7586,(R u65 Z226 65)⟩,⟨Z1219,(R (R Z5145 u60 60) u124 124),Z1219,Z1219⟩,⟨Z2225,(R (R (R Z5811 u60 60) u102 102) u124 124),Z2225,Z2225⟩,⟨(R (R Z2993 u124 124) u126 126),Z6846,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z495,(R Z4487 u91 91),Z7758,Z495⟩,⟨(R u29 Z1471 29),Z5298,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2356 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3327,(R (R (R Z7188 u16 16) u80 80) u82 82),Z3327,Z3327⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4726 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5458 u22 22),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),(R (R Z6354 u82 82) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3617,Z7364,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R (R Z7489 u82 82) u88 88),(R u65 Z62 65)⟩,⟨Z1010,Z5043,Z1010,Z1010⟩,⟨(R u45 Z2095 45),(R (R Z5666 u91 91) u100 100),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2820,Z6662,Z2820,Z2820⟩⟩,⟨⟨Z300,(R (R Z4243 u60 60) u124 124),(R Z7642 u88 88),Z300⟩,⟨Z1327,(R (R Z5187 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2251,(R (R Z5870 u60 60) u124 124),Z2251,Z2251⟩,⟨(R (R Z3048 u91 91) u124 124),Z6874,(R (R Z3048 u91 91) u124 124),(R (R Z3048 u91 91) u124 124)⟩⟩,⟨⟨Z511,Z4551,Z7830,Z511⟩,⟨(R u93 Z1496 93),Z5329,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),(R Z6178 u82 82),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3412,(R Z7235 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z715,Z4924,Z715,Z715⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5495 u22 22),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2587 49),Z6408,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3689,(R (R (R Z7407 u16 16) u80 80) u82 82),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4087 u102 102),(R (R Z7508 u82 82) u88 88),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),Z5069,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2162,(R Z5712 u100 100),Z2162,Z2162⟩,⟨Z2851,(R (R Z6786 u16 16) u80 80),Z2851,Z2851⟩⟩,⟨⟨(R u103 Z344 103),(R Z4327 u22 22),(R Z7676 u88 88),(R u103 Z344 103)⟩,⟨Z1376,(R Z5221 u22 22),Z1376,Z1376⟩,⟨(R (R Z2294 u100 100) u124 124),Z6020,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3242,Z7003,Z3242,Z3242⟩⟩,⟨⟨Z560,(R Z4604 u102 102),Z560,Z560⟩,⟨Z1553,(R (R Z5370 u60 60) u124 124),Z1553,Z1553⟩,⟨(R (R Z2487 u80 80) u104 104),Z6252,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3467,(R (R Z7294 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z776,(R Z4955 u22 22),Z776,Z776⟩,⟨Z1822,(R Z5532 u100 100),Z1822,Z1822⟩,⟨Z2644,(R Z6466 u88 88),Z2644,Z2644⟩,⟨Z3729,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z161,(R Z4152 u100 100),(R Z7552 u82 82),Z161⟩,⟨Z1154,Z5110,Z1154,Z1154⟩,⟨Z2187,(R (R Z5747 u60 60) u124 124),Z2187,Z2187⟩,⟨(R (R Z2890 u88 88) u104 104),Z6812,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z459,(R Z4382 u100 100),Z7722,Z459⟩,⟨Z1424,(R (R Z5249 u91 91) u102 102),Z1424,Z1424⟩,⟨(R u109 Z2323 109),Z6066,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u62 Z3280 62),(R Z7085 u82 82),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R Z586 u16 16),Z4679,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1595 93),(R Z5427 u22 22),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2513 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3553,(R Z7311 u82 82),Z3553,Z3553⟩⟩,⟨⟨Z955,(R Z4979 u91 91),Z955,Z955⟩,⟨Z1838,(R (R Z5581 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u49 Z2682 49),Z6534,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3773,(R (R Z7446 u16 16) u80 80),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R (R Z7451 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z981,Z4990,Z981,Z981⟩,⟨Z1931,(R (R (R Z5595 u60 60) u91 91) u124 124),Z1931,Z1931⟩,⟨Z2731,Z6552,Z2731,Z2731⟩⟩,⟨⟨(R Z166 u8 8),Z4167,(R Z7567 u88 88),(R Z166 u8 8)⟩,⟨Z1167,(R Z5118 u102 102),Z1167,Z1167⟩,⟨Z2199,(R Z5768 u100 100),Z2199,Z2199⟩,⟨(R u113 Z2921 113),(R Z6822 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z475,(R Z4422 u91 91),Z7736,Z475⟩,⟨Z1450,Z5262,Z1450,Z1450⟩,⟨Z2329,Z6082,Z2329,Z2329⟩,⟨Z3310,(R Z7092 u82 82),Z3310,Z3310⟩⟩,⟨⟨Z593,Z4694,Z593,Z593⟩,⟨Z1628,(R (R Z5434 u22 22) u102 102),Z1628,Z1628⟩,⟨(R u113 Z2518 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3574,(R Z7320 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3857,(R (R Z7475 u16 16) u80 80),Z35⟩,⟨Z999,(R (R (R Z5018 u60 60) u100 100) u124 124),Z999,Z999⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5640 u60 60) u124 124),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2802,Z6596,Z2802,Z2802⟩⟩,⟨⟨Z256,(R Z4215 u100 100),Z7603,Z256⟩,⟨Z1278,(R Z5160 u102 102),Z1278,Z1278⟩,⟨Z2237,Z5843,Z2237,Z2237⟩,⟨(R (R Z2998 u124 124) u126 126),Z6853,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z500,(R (R (R Z4503 u60 60) u91 91) u124 124),Z7779,Z500⟩,⟨(R u93 Z1485 93),Z5306,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),Z6128,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,(R (R Z7195 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4907,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5464 u22 22) u100 100) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6366 u82 82),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3633,Z7383,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R Z7495 u82 82),(R u65 Z70 65)⟩,⟨Z1035,Z5050,Z1035,Z1035⟩,⟨(R u109 Z2122 109),(R Z5693 u91 91),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2830 103),Z6743,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u72 Z328 72),Z4270,(R Z7648 u88 88),(R u72 Z328 72)⟩,⟨Z1349,(R Z5198 u100 100),Z1349,Z1349⟩,⟨(R Z2263 u60 60),(R Z5976 u82 82),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z524,(R Z4564 u100 100),Z7842,Z524⟩,⟨(R u29 Z1503 29),Z5341,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,Z6194,Z2435,Z2435⟩,⟨Z3434,Z7248,Z3434,Z3434⟩⟩,⟨⟨Z722,Z4930,Z722,Z722⟩,⟨Z1785,(R (R (R Z5507 u22 22) u60 60) u124 124),Z1785,Z1785⟩,⟨(R u113 Z2602 113),Z6422,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3707,(R (R Z7412 u16 16) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4111 u60 60) u124 124),(R Z7515 u82 82),(R u65 Z117 65)⟩,⟨Z1141,Z5077,Z1141,Z1141⟩,⟨Z2174,Z5732,Z2174,Z2174⟩,⟨(R u40 Z2856 40),(R (R Z6791 u16 16) u80 80),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),(R (R Z4334 u22 22) u102 102),(R Z7686 u88 88),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1383,Z5231,Z1383,Z1383⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6044 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3261,(R (R Z7069 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z565,(R (R (R Z4612 u60 60) u102 102) u124 124),Z565,Z565⟩,⟨(R u29 Z1564 29),(R Z5378 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2497 49),(R (R (R Z6296 u16 16) u80 80) u82 82),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3495,(R (R Z7300 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4962 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1827,(R Z5547 u100 100),Z1827,Z1827⟩,⟨(R Z2653 u60 60),(R Z6480 u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3741,(R (R (R Z7433 u16 16) u80 80) u88 88),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R (R Z7456 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z986 u91 91),(R Z4997 u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u40 Z1937 40),Z5603,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u62 Z2751 62),Z6560,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u72 Z178 72),(R (R Z4179 u60 60) u124 124),(R Z7575 u88 88),(R u72 Z178 72)⟩,⟨(R Z1196 u88 88),Z5126,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2212,(R (R (R Z5783 u60 60) u100 100) u124 124),Z2212,Z2212⟩,⟨(R u113 Z2939 113),(R Z6828 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z483,(R (R Z4457 u60 60) u124 124),Z7748,Z483⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5271 u100 100),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u45 Z2333 45),Z6090,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3314 u126 126),Z7158,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z601,(R (R Z4699 u60 60) u124 124),Z601,Z601⟩,⟨(R Z1632 u16 16),(R (R (R Z5440 u22 22) u60 60) u124 124),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2523 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3589,(R Z7341 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R (R Z7481 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z1003,(R Z5025 u102 102),Z1003,Z1003⟩,⟨(R u40 Z2041 40),(R (R Z5647 u60 60) u124 124),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R Z2811 u39 39),Z6636,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u72 Z276 72),Z4227,Z7622,(R u72 Z276 72)⟩,⟨(R Z1304 u91 91),(R (R Z5175 u60 60) u124 124),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2241,(R (R Z5854 u60 60) u124 124),Z2241,Z2241⟩,⟨Z3018,Z6864,Z3018,Z3018⟩⟩,⟨⟨Z504,Z4534,Z7796,Z504⟩,⟨(R u93 Z1489 93),(R Z5314 u22 22),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),Z6148,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3357,(R (R Z7199 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4912 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5472 u22 22) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2574 u82 82),(R Z6378 u82 82),(R Z2574 u82 82),(R Z2574 u82 82)⟩,⟨Z3641,(R (R (R (R Z7399 u16 16) u80 80) u82 82) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4073 u91 91),(R Z7500 u82 82),(R u1 Z90 1)⟩,⟨(R Z1039 u82 82),Z5057,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z2150,(R Z5698 u91 91),Z2150,Z2150⟩,⟨Z2840,(R (R Z6764 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z332 72),Z4310,(R Z7654 u88 88),(R u72 Z332 72)⟩,⟨Z1356,(R Z5208 u22 22),Z1356,Z1356⟩,⟨Z2275,Z5990,Z2275,Z2275⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z6941 u16 16) u80 80),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z542,(R (R (R Z4578 u60 60) u100 100) u124 124),Z542,Z542⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5352 u91 91),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2467,Z6224,Z2467,Z2467⟩,⟨Z3455,Z7264,Z3455,Z3455⟩⟩,⟨⟨(R Z747 u16 16),Z4936,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1791 u39 39),(R (R Z5522 u91 91) u100 100),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2612 113),Z6432,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3713,(R (R Z7419 u16 16) u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4124,(R Z7524 u82 82),(R u65 Z127 65)⟩,⟨(R Z1145 u88 88),(R (R Z5090 u22 22) u91 91),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2178,Z5738,Z2178,Z2178⟩,⟨(R u40 Z2860 40),(R Z6799 u82 82),(R u40 Z2860 40),(R u40 Z2860 40)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R Z4351 u22 22),Z7692,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1413,(R Z5237 u100 100),Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z6052,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u62 Z3267 62),(R (R Z7075 u16 16) u80 80),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨Z573,Z4655,Z573,Z573⟩,⟨(R u29 Z1568 29),(R (R Z5400 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3501,(R (R Z7304 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R Z904 u22 22),(R Z4967 u91 91),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u40 Z1831 40),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2675 u100 100) u124 124),Z6508,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,⟨Z3760,(R (R Z7438 u16 16) u80 80),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R (R Z7460 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z991,(R Z5003 u102 102),Z991,Z991⟩,⟨(R u103 Z2015 103),(R Z5610 u100 100),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2781 u102 102) u126 126),Z6574,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z194,Z4190,Z7579,Z194⟩,⟨Z1206,Z5142,Z1206,Z1206⟩,⟨Z2220,(R (R (R Z5804 u60 60) u102 102) u124 124),Z2220,Z2220⟩,⟨(R Z2970 u60 60),Z6842,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z489,(R Z4470 u91 91),Z7753,Z489⟩,⟨(R Z1465 u124 124),(R Z5279 u102 102),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6106,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3321,Z7175,Z3321,Z3321⟩⟩,⟨⟨Z611,(R (R Z4711 u60 60) u124 124),Z611,Z611⟩,⟨(R Z1654 u88 88),(R (R (R (R Z5451 u22 22) u60 60) u91 91) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2527 49),(R (R Z6346 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3614,Z7356,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R (R Z7485 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1007,(R (R Z5039 u60 60) u124 124),Z1007,Z1007⟩,⟨(R u40 (R (R Z2053 u8 8) u39 39) 40),(R Z5659 u91 91),(R u40 (R (R Z2053 u8 8) u39 39) 40),(R u40 (R (R Z2053 u8 8) u39 39) 40)⟩,⟨Z2817,Z6656,Z2817,Z2817⟩⟩,⟨⟨(R u72 Z287 72),Z4238,(R Z7634 u88 88),(R u72 Z287 72)⟩,⟨Z1321,Z5182,Z1321,Z1321⟩,⟨Z2246,(R (R Z5863 u60 60) u124 124),Z2246,Z2246⟩,⟨Z3042,Z6871,Z3042,Z3042⟩⟩,⟨⟨Z508,(R (R Z4543 u60 60) u124 124),Z7821,Z508⟩,⟨(R u93 Z1493 93),(R Z5323 u22 22),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),Z6170,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3382,(R Z7210 u82 82),Z3382,Z3382⟩⟩,⟨⟨(R Z695 u16 16),Z4920,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1736,(R (R (R (R Z5478 u22 22) u60 60) u102 102) u124 124),Z1736,Z1736⟩,⟨(R u49 Z2578 49),(R Z6388 u82 82),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3649,(R (R (R Z7404 u16 16) u80 80) u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4082 u100 100),(R (R Z7505 u82 82) u88 88),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),(R Z5063 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2157,(R Z5704 u91 91),Z2157,Z2157⟩,⟨(R u40 Z2846 40),(R (R Z6782 u16 16) u80 80),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z4319 u22 22),(R Z7671 u88 88),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1368,(R (R Z5212 u22 22) u100 100),Z1368,Z1368⟩,⟨(R Z2291 u124 124),Z6008,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3234 u61 61),Z6992,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z551,(R Z4595 u102 102),Z551,Z551⟩,⟨(R u93 Z1531 93),Z5366,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2484 u80 80),(R Z6238 u82 82),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3462,Z7283,Z3462,Z3462⟩⟩,⟨⟨(R Z772 u80 80),(R Z4952 u22 22),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u40 Z1819 40),(R Z5528 u91 91),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2616 113),(R Z6456 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3719,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z139,(R Z4143 u91 91),(R Z7533 u82 82),Z139⟩,⟨Z1149,Z5104,Z1149,Z1149⟩,⟨Z2184,Z5743,Z2184,Z2184⟩,⟨Z2877,Z6807,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4359 u22 22) u60 60) u124 124),Z7702,(R u65 Z446 65)⟩,⟨Z1418,(R (R Z5244 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u109 Z2320 109),Z6060,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3274,(R Z7082 u82 82),Z3274,Z3274⟩⟩,⟨⟨Z580,(R (R Z4663 u60 60) u124 124),Z580,Z580⟩,⟨(R u93 Z1583 93),(R (R Z5412 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2510 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3545,(R (R Z7308 u82 82) u88 88),Z3545,Z3545⟩⟩,⟨⟨(R Z908 u22 22),Z4975,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u40 Z1835 40),(R (R Z5574 u60 60) u124 124),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R Z2679 u100 100) u124 124),Z6520,(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩,⟨Z3765,(R (R Z7442 u16 16) u80 80),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3842,(R (R Z7471 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z995,Z5008,Z995,Z995⟩,⟨(R u103 Z2022 103),(R Z5620 u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6584,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),Z4210,Z7590,(R u65 Z227 65)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5147,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2229,(R (R (R Z5815 u60 60) u102 102) u124 124),Z2229,Z2229⟩,⟨(R (R Z2994 u124 124) u126 126),Z6847,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z496,(R Z4494 u91 91),Z7764,Z496⟩,⟨(R u29 Z1473 29),Z5299,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),(R Z6114 u82 82),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3328,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z615,(R (R Z4727 u60 60) u124 124),Z615,Z615⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5459 u22 22),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),(R (R Z6356 u82 82) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3618,Z7365,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R Z7490 u82 82),(R u65 Z63 65)⟩,⟨Z1011,(R (R Z5044 u60 60) u124 124),Z1011,Z1011⟩,⟨(R u109 Z2110 109),(R (R (R (R Z5669 u60 60) u91 91) u100 100) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2821 103),Z6676,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z314,(R (R Z4244 u60 60) u124 124),(R Z7643 u88 88),Z314⟩,⟨Z1330,(R (R Z5191 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2253,Z5954,Z2253,Z2253⟩,⟨(R (R Z3049 u91 91) u124 124),Z6875,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z512,Z4552,Z7833,Z512⟩,⟨(R u93 Z1497 93),(R Z5330 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),(R Z6180 u82 82),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3413,(R Z7237 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R Z718 u80 80),(R Z4925 u91 91),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5496 u22 22) u60 60) u124 124),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2588 49),Z6410,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3690,(R (R (R Z7408 u16 16) u80 80) u82 82),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4094,(R (R Z7509 u82 82) u88 88),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2164,(R (R (R Z5714 u60 60) u100 100) u124 124),Z2164,Z2164⟩,⟨(R u40 Z2852 40),(R (R Z6787 u16 16) u80 80),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4328 u22 22),(R Z7677 u88 88),(R u103 Z345 103)⟩,⟨Z1378,(R Z5223 u91 91),Z1378,Z1378⟩,⟨(R u45 Z2297 45),Z6034,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3244,Z7017,Z3244,Z3244⟩⟩,⟨⟨(R Z561 u91 91),(R Z4608 u102 102),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1554 29),(R (R Z5373 u100 100) u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),Z6254,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3488,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4956 u22 22) u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u40 Z1823 40),Z5537,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2647,(R Z6468 u88 88),Z2647,Z2647⟩,⟨Z3733,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4156 u102 102),(R Z7553 u82 82),(R Z162 u8 8)⟩,⟨Z1155,Z5111,Z1155,Z1155⟩,⟨Z2188,Z5749,Z2188,Z2188⟩,⟨(R (R Z2891 u88 88) u104 104),Z6813,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z460,(R Z4386 u102 102),Z7723,Z460⟩,⟨Z1425,(R Z5253 u91 91),Z1425,Z1425⟩,⟨(R u109 Z2324 109),Z6068,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3284,(R Z7086 u82 82),Z3284,Z3284⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4682 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1604 u91 91),(R (R (R Z5428 u22 22) u60 60) u124 124),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u113 Z2514 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3559,(R Z7314 u82 82),Z3559,Z3559⟩⟩,⟨⟨Z959,Z4980,Z959,Z959⟩,⟨Z1871,(R (R Z5585 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z6542,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3774,(R (R Z7447 u16 16) u80 80),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3800,(R (R Z7452 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R Z983 u91 91),(R Z4991 u91 91),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1934,(R Z5597 u91 91),Z1934,Z1934⟩,⟨Z2734,Z6554,Z2734,Z2734⟩⟩,⟨⟨(R Z167 u8 8),Z4171,(R Z7568 u88 88),(R Z167 u8 8)⟩,⟨Z1190,Z5121,Z1190,Z1190⟩,⟨Z2209,(R (R (R Z5771 u60 60) u100 100) u124 124),Z2209,Z2209⟩,⟨(R u113 Z2927 113),(R Z6823 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z476,Z4426,Z7738,Z476⟩,⟨Z1451,Z5263,Z1451,Z1451⟩,⟨(R u45 Z2330 45),Z6084,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7093 u82 82),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z594,Z4696,Z594,Z594⟩,⟨(R Z1629 u16 16),(R Z5436 u22 22),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2519 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3575,(R Z7332 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R (R Z7476 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z1000,(R Z5022 u102 102),Z1000,Z1000⟩,⟨(R (R u103 Z2027 103) u104 104),Z5642,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2805,Z6600,Z2805,Z2805⟩⟩,⟨⟨Z265,(R Z4218 u102 102),Z7612,Z265⟩,⟨(R u93 Z1286 93),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2238,(R (R Z5844 u60 60) u124 124),Z2238,Z2238⟩,⟨Z2999,Z6854,Z2999,Z2999⟩⟩,⟨⟨Z501,(R (R (R Z4504 u60 60) u91 91) u124 124),Z7781,Z501⟩,⟨(R u93 Z1486 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2385 45),Z6130,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3340,(R (R Z7196 u16 16) u80 80),Z3340,Z3340⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4908,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5466 u22 22) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6368 u82 82),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3635,Z7386,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4050,(R Z7496 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1036 u82 82) u88 88),(R (R Z5051 u60 60) u124 124),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨(R u109 Z2128 109),(R Z5694 u91 91),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2832 103),(R (R Z6749 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4274 u100 100),(R Z7649 u88 88),(R u72 Z329 72)⟩,⟨Z1352,Z5203,Z1352,Z1352⟩,⟨(R Z2266 u60 60),Z5980,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u62 Z3169 62),(R (R Z6935 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z525,(R Z4568 u100 100),Z7843,Z525⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5342 u100 100),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u40 Z2440 40),Z6210,(R u40 Z2440 40),(R u40 Z2440 40)⟩,⟨Z3451,Z7251,Z3451,Z3451⟩⟩,⟨⟨Z724,Z4932,Z724,Z724⟩,⟨(R Z1786 u39 39),Z5517,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2603 113),Z6424,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3708,(R (R Z7413 u16 16) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4112 u60 60) u124 124),(R Z7516 u82 82),(R u65 Z118 65)⟩,⟨(R (R Z1142 u82 82) u88 88),Z5081,(R (R Z1142 u82 82) u88 88),(R (R Z1142 u82 82) u88 88)⟩,⟨Z2175,Z5734,Z2175,Z2175⟩,⟨(R u40 Z2857 40),(R (R Z6792 u16 16) u80 80),(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4336 u22 22) u102 102),(R Z7687 u88 88),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1384,(R (R Z5232 u60 60) u124 124),Z1384,Z1384⟩,⟨(R u109 Z2313 109),(R Z6046 u82 82),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3263,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3263,Z3263⟩⟩,⟨⟨Z567,(R Z4619 u102 102),Z567,Z567⟩,⟨(R u29 Z1565 29),(R (R (R Z5379 u60 60) u100 100) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2499 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3496,(R (R Z7301 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4963 u22 22) u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1828,(R (R (R Z5548 u60 60) u100 100) u124 124),Z1828,Z1828⟩,⟨(R Z2654 u60 60),(R Z6484 u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3756,(R (R Z7434 u16 16) u80 80),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R (R Z7457 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z988 u91 91),(R Z4998 u91 91),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u40 Z1940 40),Z5604,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z2757 u22 22),Z6561,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z4180 u60 60) u124 124),(R Z7576 u88 88),(R u72 Z179 72)⟩,⟨(R Z1197 u88 88),(R (R Z5129 u91 91) u102 102),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2215,(R (R (R Z5787 u60 60) u100 100) u124 124),Z2215,Z2215⟩,⟨Z2942,Z6829,Z2942,Z2942⟩⟩,⟨⟨Z485,(R (R Z4458 u60 60) u124 124),Z7749,Z485⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R (R Z5274 u60 60) u100 100) u124 124),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u45 Z2334 45),Z6092,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7169,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z605,(R (R Z4700 u60 60) u124 124),Z605,Z605⟩,⟨Z1639,(R Z5442 u22 22),Z1639,Z1639⟩,⟨(R u49 Z2524 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3591,Z7343,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R (R Z7482 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z1004,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1004,Z1004⟩,⟨(R u40 Z2042 40),(R (R Z5651 u60 60) u124 124),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z2812 u39 39),Z6638,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z281,Z4231,Z7623,Z281⟩,⟨Z1307,Z5177,Z1307,Z1307⟩,⟨Z2242,(R (R Z5857 u60 60) u124 124),Z2242,Z2242⟩,⟨(R Z3020 u60 60),Z6865,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z505,Z4535,Z7818,Z505⟩,⟨(R u93 Z1490 93),(R (R Z5315 u22 22) u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2398 45),Z6154,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3359,(R (R Z7200 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z671,Z4916,Z671,Z671⟩,⟨Z1712,(R (R Z5475 u22 22) u102 102),Z1712,Z1712⟩,⟨Z2575,(R Z6380 u82 82),Z2575,Z2575⟩,⟨Z3642,(R (R (R Z7400 u16 16) u80 80) u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4074 u91 91),(R (R Z7501 u82 82) u88 88),(R u1 Z91 1)⟩,⟨(R Z1040 u88 88),(R Z5058 u22 22),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2151,(R (R (R Z5699 u60 60) u91 91) u124 124),Z2151,Z2151⟩,⟨Z2841,(R (R (R Z6779 u16 16) u80 80) u82 82),Z2841,Z2841⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z4314 u22 22),(R Z7655 u88 88),(R u103 (R u72 Z333 72) 103)⟩,⟨(R Z1357 u82 82),(R Z5209 u22 22),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2281,Z5992,Z2281,Z2281⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z6944 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z543,(R (R (R Z4579 u60 60) u100 100) u124 124),Z543,Z543⟩,⟨(R u93 Z1527 93),(R (R Z5353 u91 91) u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2473,Z6228,Z2473,Z2473⟩,⟨Z3456,Z7278,Z3456,Z3456⟩⟩,⟨⟨(R Z748 u16 16),(R Z4942 u100 100),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z1808 103),(R (R Z5523 u91 91) u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2613 113),Z6434,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3715,(R (R Z7420 u16 16) u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4134,(R Z7525 u82 82),(R u65 Z128 65)⟩,⟨(R Z1146 u82 82),(R Z5096 u22 22),(R Z1146 u82 82),(R Z1146 u82 82)⟩,⟨Z2180,Z5739,Z2180,Z2180⟩,⟨Z2867,(R Z6801 u82 82),Z2867,Z2867⟩⟩,⟨⟨(R u1 Z408 1),(R Z4354 u22 22),Z7693,(R u1 Z408 1)⟩,⟨Z1414,(R Z5238 u102 102),Z1414,Z1414⟩,⟨(R u109 Z2317 109),(R Z6054 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u62 Z3268 62),(R (R Z7078 u16 16) u80 80),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨Z574,Z4659,Z574,Z574⟩,⟨(R u29 Z1569 29),(R (R Z5405 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2507 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3505,(R (R Z7305 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R Z905 u22 22),(R Z4970 u102 102),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1832,(R Z5558 u102 102),Z1832,Z1832⟩,⟨(R Z2676 u124 124),Z6512,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3762,(R (R Z7439 u16 16) u80 80),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3824,(R (R Z7468 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z992,Z5005,Z992,Z992⟩,⟨(R u103 Z2016 103),(R (R (R Z5614 u60 60) u100 100) u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2782 u126 126),Z6576,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4195 u22 22),Z7582,(R u1 Z195 1)⟩,⟨Z1208,Z5143,Z1208,Z1208⟩,⟨Z2223,(R (R (R Z5808 u60 60) u102 102) u124 124),Z2223,Z2223⟩,⟨Z2982,Z6843,Z2982,Z2982⟩⟩,⟨⟨Z491,(R Z4471 u91 91),Z7754,Z491⟩,⟨(R u29 Z1468 29),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2338 45),Z6108,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3323,(R Z7176 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4712 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z5453 u22 22) u91 91),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2528 49),(R (R Z6348 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3615,Z7357,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R (R Z7486 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1008,Z5041,Z1008,Z1008⟩,⟨(R u40 (R (R Z2055 u8 8) u39 39) 40),(R (R (R Z5660 u60 60) u91 91) u124 124),(R u40 (R (R Z2055 u8 8) u39 39) 40),(R u40 (R (R Z2055 u8 8) u39 39) 40)⟩,⟨Z2818,Z6658,Z2818,Z2818⟩⟩,⟨⟨Z290,Z4239,(R Z7637 u88 88),Z290⟩,⟨Z1322,Z5183,Z1322,Z1322⟩,⟨Z2247,Z5865,Z2247,Z2247⟩,⟨(R Z3046 u124 124),Z6872,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z509,(R (R Z4544 u60 60) u124 124),Z7822,Z509⟩,⟨(R u93 Z1494 93),(R (R (R Z5324 u22 22) u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),(R (R Z6173 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3385,Z7222,Z3385,Z3385⟩⟩,⟨⟨Z696,(R Z4922 u22 22),Z696,Z696⟩,⟨Z1737,(R (R Z5480 u22 22) u102 102),Z1737,Z1737⟩,⟨(R u49 Z2579 49),(R Z6392 u82 82),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3651,(R (R (R Z7405 u16 16) u80 80) u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4083 u100 100),(R (R Z7506 u82 82) u88 88),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),(R Z5064 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2158,(R (R (R Z5706 u60 60) u91 91) u124 124),Z2158,Z2158⟩,⟨Z2847,(R (R Z6783 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4323 u22 22) u91 91),(R Z7673 u88 88),(R u103 Z341 103)⟩,⟨Z1369,(R Z5218 u22 22),Z1369,Z1369⟩,⟨(R (R Z2292 u100 100) u124 124),Z6012,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R Z3235 u61 61),Z6994,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z556,(R Z4599 u102 102),Z556,Z556⟩,⟨(R u93 Z1532 93),Z5367,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6242,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3463,Z7284,Z3463,Z3463⟩⟩,⟨⟨(R Z773 u80 80),(R Z4953 u22 22),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1820,(R (R (R Z5529 u60 60) u91 91) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2617 113),(R Z6458 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3724,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z141,Z4147,(R Z7534 u82 82),Z141⟩,⟨Z1151,(R Z5106 u102 102),Z1151,Z1151⟩,⟨Z2185,(R (R Z5744 u60 60) u124 124),Z2185,Z2185⟩,⟨(R Z2888 u88 88),Z6808,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4374 u91 91),Z7703,(R u65 Z447 65)⟩,⟨Z1419,(R Z5247 u91 91),Z1419,Z1419⟩,⟨(R u109 Z2321 109),Z6062,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 Z3278 62),(R (R Z7083 u82 82) u88 88),(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩,⟨⟨Z581,(R (R Z4664 u60 60) u124 124),Z581,Z581⟩,⟨(R u93 Z1593 93),(R (R Z5416 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3546,(R Z7309 u82 82),Z3546,Z3546⟩⟩,⟨⟨Z936,(R (R Z4976 u60 60) u124 124),Z936,Z936⟩,⟨(R u40 Z1836 40),Z5577,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R Z2680 u100 100) u124 124),Z6524,(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩,⟨Z3767,(R (R Z7443 u16 16) u80 80),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3847,(R (R Z7472 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z996,(R (R Z5009 u60 60) u124 124),Z996,Z996⟩,⟨(R u103 Z2023 103),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R Z2786 u102 102) u126 126),Z6586,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z4211,Z7591,(R u65 Z232 65)⟩,⟨(R Z1226 u8 8),(R (R (R Z5154 u60 60) u100 100) u124 124),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2230,Z5839,Z2230,Z2230⟩,⟨(R (R Z2995 u124 124) u126 126),Z6849,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z497,(R Z4495 u91 91),Z7776,Z497⟩,⟨(R u29 Z1475 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2362 109),Z6118,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3331,(R (R Z7191 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4728 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5460 u22 22),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6360 u82 82),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3619,Z7377,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R Z7491 u82 82),(R u65 Z65 65)⟩,⟨Z1023,Z5046,Z1023,Z1023⟩,⟨(R u109 Z2115 109),(R (R Z5674 u91 91) u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2822,Z6680,Z2822,Z2822⟩⟩,⟨⟨Z317,Z4250,(R Z7645 u88 88),Z317⟩,⟨Z1336,(R Z5193 u22 22),Z1336,Z1336⟩,⟨Z2255,Z5956,Z2255,Z2255⟩,⟨(R (R Z3050 u91 91) u124 124),Z6877,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z518,(R (R Z4553 u100 100) u102 102),Z7834,Z518⟩,⟨(R u93 Z1499 93),Z5335,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6182,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3415,Z7239,Z3415,Z3415⟩⟩,⟨⟨(R Z719 u80 80),Z4926,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1762 u100 100),(R Z5499 u22 22),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2589 49),Z6412,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3691,(R (R (R Z7409 u16 16) u80 80) u82 82),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z113,Z4095,(R (R Z7511 u82 82) u88 88),Z113⟩,⟨(R u93 Z1088 93),Z5072,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2165,(R Z5718 u102 102),Z2165,Z2165⟩,⟨Z2853,(R (R Z6788 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4329 u22 22) u100 100),(R Z7679 u88 88),(R u103 Z346 103)⟩,⟨Z1380,(R Z5226 u102 102),Z1380,Z1380⟩,⟨(R u45 Z2301 45),Z6036,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3258,Z7037,Z3258,Z3258⟩⟩,⟨⟨(R Z562 u91 91),(R (R (R Z4609 u60 60) u102 102) u124 124),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1555 29),(R Z5375 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2493 49),Z6280,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3489,(R (R Z7296 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4957 u22 22) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u40 Z1824 40),Z5538,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2650 u60 60),(R Z6470 u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3735,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4162,(R Z7554 u82 82),(R Z163 u8 8)⟩,⟨Z1158,(R (R Z5112 u60 60) u124 124),Z1158,Z1158⟩,⟨Z2189,(R (R Z5751 u60 60) u124 124),Z2189,Z2189⟩,⟨(R (R Z2892 u88 88) u104 104),Z6815,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z465,Z4402,Z7731,Z465⟩,⟨Z1427,(R Z5254 u91 91),Z1427,Z1427⟩,⟨(R u109 Z2325 109),Z6076,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3298,(R Z7088 u82 82),Z3298,Z3298⟩⟩,⟨⟨Z589,(R (R Z4683 u60 60) u124 124),Z589,Z589⟩,⟨Z1606,(R (R Z5431 u22 22) u91 91),Z1606,Z1606⟩,⟨(R u113 Z2515 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3566,(R Z7316 u82 82),Z3566,Z3566⟩⟩,⟨⟨Z960,Z4986,Z960,Z960⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5589 u91 91) u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2713 113),Z6544,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3793,(R (R Z7448 u16 16) u80 80),Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31665 ok31665)
