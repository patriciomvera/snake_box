import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s39656 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457321) (lf 1062957271447273504) (lf 57349)) (node (lf 88255274378863047984037892) (lf 864790095440904244) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341879) (lf 8264961092519480180776) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600452128) (lf 891820483057057819) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 9740205152082650513412) (lf 3473751) (lf 8781478932684030279718) (lf 9740205152082650513412)) (node (lf 3154485291) (lf 1144024269602144328) (lf 3154485291) (lf 3154485291)) (node (lf 1035937878814244998) (lf 819754091852234798) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 1098953083653980168) (lf 6912794663) (lf 6912794663))) (node (node (lf 14027202697) (lf 774708756306296856) (lf 1153030368606601272) (lf 14027202697)) (node (lf 64324987412501) (lf 810731499300438040) (lf 64324987412501) (lf 64324987412501)) (node (lf 7449747527) (lf 9371810780636921724982) (lf 7449747527) (lf 7449747527)) (node (lf 7449976913) (lf 891809492638416908) (lf 7449976913) (lf 7449976913))) (node (node (lf 18143619768341) (lf 92369915854888) (lf 17181868148) (lf 18143619768341)) (node (lf 11511056563710483300376) (lf 918820090991198236) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 135804116164807) (lf 1130534357749841932) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089211) (lf 8781587009179482718228) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335443) (lf 3359031) (lf 1071986461069115424) (lf 1335443)) (node (lf 56628003282983) (lf 1144021519816441908) (lf 56628003282983) (lf 56628003282983)) (node (lf 141300197744825) (lf 9371864816135868874792) (lf 141300197744825) (lf 141300197744825)) (node (lf 876611) (lf 140754334302278) (lf 876611) (lf 876611))) (node (node (lf 7379454317793297612932) (lf 3162467) (lf 1153051258119880742) (lf 7379454317793297612932)) (node (lf 11068532865973856059404) (lf 963886874261880899) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595147973) (lf 918839882200645678) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257833) (lf 1153012773199069192) (lf 15638257833) (lf 15638257833))) (node (node (lf 1220629) (lf 918817891968114712) (lf 1153055657374416952) (lf 1220629)) (node (lf 134702591025317) (lf 7379517368183718068248) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223433) (lf 7822320312737077985344) (lf 6510223433) (lf 6510223433)) (node (lf 16577880243) (lf 828759097989333006) (lf 16577880243) (lf 16577880243))) (node (node (lf 828746454143238280) (lf 1008898686447255592) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288604825) (lf 7822239228152575868956) (lf 106115288604825) (lf 106115288604825)) (node (lf 680011) (lf 11811422235) (lf 680011) (lf 680011)) (node (lf 9445881521099734106334) (lf 1071939182068498454) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 1071953479344177188) (lf 11074084997)) (node (lf 22542605918217) (lf 1144014369366499382) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 7527082324569524437036) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1130533264412213352) (lf 1990851) (lf 1990851))) (node (node (lf 10537246859) (lf 3228021) (lf 1044943977013116998) (lf 10537246859)) (node (lf 8707655931444491223180) (lf 1144037459110920259) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 630859) (lf 1144030862041055278) (lf 630859) (lf 630859)) (node (lf 7315742765) (lf 7674728314962298044424) (lf 7315742765) (lf 7315742765))) (node (node (lf 99516339658901) (lf 89620667023388) (lf 114362497499206) (lf 99516339658901)) (node (lf 65424633159703) (lf 7896125281440327368728) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309199059) (lf 8265060189303468556360) (lf 16309199059) (lf 16309199059)) (node (lf 69826975031351) (lf 1044916484389994516) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 121506572181645) (lf 918828892922937388) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548459) (lf 8265060165114212745244) (lf 1548459) (lf 1548459)) (node (lf 794717) (lf 1130533259848810532) (lf 794717) (lf 794717)) (node (lf 3416479) (lf 828752495148040224) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 9003074047650059616292) (lf 4765048839)) (node (lf 101716705222821) (lf 1008911876090257472) (lf 101716705222821) (lf 101716705222821)) (node (lf 117111747289221) (lf 9371810775139363586092) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 7305577260705321746440) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980775231620) (lf 3359103) (lf 1071986465498316908) (lf 7527046286980775231620)) (node (lf 12953460905) (lf 7084306412609045069848) (lf 12953460905) (lf 12953460905)) (node (lf 100344827939109294114897932) (lf 7527172400960118521908) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 17180983304) (lf 1957999) (lf 1957999))) (node (node (lf 47832447000599) (lf 918820090991370268) (lf 134154378182736) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 8264898035527627112476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 1130480481410842632) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372058511608756486326) (lf 1062946279015677972) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1297071879269613592) (lf 100066497314862) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 499765) (lf 864783491727212584) (lf 499765) (lf 499765)) (node (lf 6510338135) (lf 138001998282822) (lf 6510338135) (lf 6510338135)) (node (lf 3391773) (lf 108863462883360) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 140750776483872) (lf 1106053)) (node (lf 95119098552453) (lf 918833290969448500) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114341567) (lf 7822284270745919422504) (lf 17114341567) (lf 17114341567)) (node (lf 141302345474257) (lf 16845930564) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10268778631) (lf 3440987) (lf 114360350015526) (lf 10268778631)) (node (lf 90068884478223274941366282) (lf 963882476215304227) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453701) (lf 954862082686615598) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 6789140484234552836104) (lf 15638257831) (lf 15638257831))) (node (node (lf 114361021612168) (lf 89620398587928) (lf 1153035866164822072) (lf 114361021612168)) (node (lf 64325524299813) (lf 954846689523777560) (lf 64325524299813) (lf 64325524299813)) (node (lf 5033746447) (lf 8265042165009354391606) (lf 5033746447) (lf 5033746447)) (node (lf 202317522370664) (lf 8781478918390379118604) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 31338296188951) (lf 878300894658461736) (lf 9003083094431732973676) (lf 31338296188951)) (node (lf 12416639157) (lf 1144000075715166236) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 16845488142) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 208914994790460) (lf 17181081620) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 872488965) (lf 3211577) (lf 140753863868448) (lf 872488965)) (node (lf 56628540203047) (lf 900827140072210486) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197728433) (lf 9371954888128416448552) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892581) (lf 1062963868517138459) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3178857) (lf 1062950678941237304) (lf 9597722763)) (node (lf 97318390292621) (lf 1008922877850550356) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147913) (lf 1144019866924613678) (lf 128106595147913) (lf 128106595147913)) (node (lf 1049465172316979368) (lf 11812274184) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 15944596496389) (lf 963859940656201752) (lf 1153030369411907652) (lf 15944596496389)) (node (lf 6936804533563976614036) (lf 8264961083723387158552) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223437) (lf 7822338327135587500096) (lf 6510223437) (lf 6510223437)) (node (lf 7852564533) (lf 107761669537806) (lf 7852564533) (lf 7852564533))) (node (node (lf 101165338640520) (lf 94568939110444) (lf 101165338640520) (lf 101165338640520)) (node (lf 7084382990303170461848) (lf 7379562406379015110684) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1810635) (lf 138001997414432) (lf 1810635) (lf 1810635)) (node (lf 17249067233) (lf 11812388886) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 101166076067876) (lf 13221601413)) (node (lf 57727112241161) (lf 900825483422752832) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 7084369473998944649260) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1130534364192292972) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479093899) (lf 3211639) (lf 1044949474571255888) (lf 112710479093899)) (node (lf 25841409253391) (lf 702645107840745496) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 7084369478396991160372) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 108860778528776) (lf 7315497005) (lf 7315497005))) (node (node (lf 117110136316053) (lf 810733699330375708) (lf 129755660517446) (lf 117110136316053)) (node (lf 93696104703966975552176150) (lf 8265096191712208519192) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1744981) (lf 8265105225299742343240) (lf 1744981) (lf 1744981)) (node (lf 17114783987) (lf 140747420729364) (lf 17114783987) (lf 17114783987))) (node (node (lf 120958896808084) (lf 954857684640227372) (lf 120958896808084) (lf 120958896808084)) (node (lf 2056383) (lf 8265105201110486532124) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 138000521805862) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 1062939679260966944) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3490127) (lf 882802295128490022) (lf 13355786375)) (node (lf 128105521160357) (lf 1144021520621748288) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412670170696942895236) (lf 8265042159511796252716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 8781316786604770230280) (lf 15906676901) (lf 15906676901))) (node (node (lf 1215997189164187654) (lf 3473791) (lf 140753461706862) (lf 1215997189164187654)) (node (lf 92487031301390908245950482) (lf 8264898033328603856920) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510062301381) (lf 7896125296833490157620) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 9003074032256896827400) (lf 8523735087) (lf 8523735087))) (node (node (lf 10268893319) (lf 954870333855924252) (lf 8781713142954398154832) (lf 10268893319)) (node (lf 1515577) (lf 6715389547731715719196) (lf 1515577) (lf 1515577)) (node (lf 1098999269653364884) (lf 1130517864806744072) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249001705) (lf 8781478922788425629716) (lf 17249001705) (lf 17249001705))) (node (node (lf 319523) (lf 109964249595950) (lf 319523) (lf 319523)) (node (lf 12953559221) (lf 1144006672784932904) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 138004548419692) (lf 8523604055) (lf 8523604055)) (node (lf 3522845) (lf 129754184122400) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 1071971067906097184) (lf 1597573)) (node (lf 125906229502117) (lf 963869287243235380) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 7527172394363048755240) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 1130537660042870852) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11342520453) (lf 3318163) (lf 127554489745446) (lf 11342520453)) (node (lf 1053936882281627786) (lf 1008918477656555596) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535120453641) (lf 864791188308672558) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 8781388844198808289288) (lf 16577781959) (lf 16577781959))) (node (node (lf 3422740499) (lf 819744752580083736) (lf 134152767569976) (lf 3422740499)) (node (lf 93091568025198314593337364) (lf 6715425574329711493144) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920481182422974478) (lf 8265060179407863906358) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 7986913395) (lf 129751768203276) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759285257) (lf 900827139132686376) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639145) (lf 7527082315773431414812) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568553853078) (lf 1130504671472320532) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2089087) (lf 8781713109969049321492) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3473723) (lf 8560036937906308562980) (lf 1409392645)) (node (lf 127005875314855) (lf 954863187500105782) (lf 127005875314855) (lf 127005875314855)) (node (lf 1153027620231151792) (lf 900814488306303020) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876131) (lf 16846225512) (lf 1876131) (lf 1876131))) (node (node (lf 909820592747806859) (lf 3375473) (lf 140749837828152) (lf 909820592747806859)) (node (lf 97318390243469) (lf 1008923975214694486) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035209) (lf 1008916274136809518) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 140749300629512) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801187861) (lf 1008913529116033048) (lf 127556503011396) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 7822284261949826400280) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206733) (lf 7896161332227578953792) (lf 15101206733) (lf 15101206733)) (node (lf 16443662517) (lf 1153052356020912142) (lf 16443662517) (lf 16443662517))) (node (node (lf 221195) (lf 878300894926897196) (lf 221195) (lf 221195)) (node (lf 516147) (lf 8265006121918684200988) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 138004547862560) (lf 2056415) (lf 2056415)) (node (lf 141304291655872) (lf 8781541974282720559126) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 1153022670682914852) (lf 7231862348606289805445)) (node (lf 57728185999369) (lf 918839882200670272) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681079912863791333380) (lf 7896026213243641315372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 140754334629998) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758472325) (lf 3219847) (lf 15839133804) (lf 13758472325)) (node (lf 11142328850567594852390) (lf 7379400274593406222360) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 8264961099116549947444) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 8707800026287440527368) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136283269) (lf 878301993364799516) (lf 17181491270) (lf 117110136283269)) (node (lf 101717107859607) (lf 9371954879332323426328) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 8265096220299510841420) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783959) (lf 9002749779680795328532) (lf 17114783959) (lf 17114783959))) (node (node (lf 14899396750) (lf 1008900885470511148) (lf 14899396750) (lf 14899396750)) (node (lf 1126004373065187498) (lf 7379472340983537303592) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15101305045) (lf 16845684774) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 828753594659684384) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3375445) (lf 1062946280223637542) (lf 11208417415)) (node (lf 128105521160329) (lf 963880277192015907) (lf 128105521160329) (lf 128105521160329)) (node (lf 6912811079) (lf 8265060173910305767468) (lf 6912811079) (lf 6912811079)) (node (lf 1892455) (lf 738665108095631368) (lf 1892455) (lf 1892455))) (node (node (lf 11879440525) (lf 116559171977283) (lf 107764488110136) (lf 11879440525)) (node (lf 12282388627) (lf 6715389545532692463640) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 8265105214304626065460) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735087) (lf 828739301008474124) (lf 8523735087) (lf 8523735087))) (node (node (lf 118209782161559) (lf 1008895937198424092) (lf 1153055658985029712) (lf 118209782161559)) (node (lf 35737953558569) (lf 7822194192156302082076) (lf 35737953558569) (lf 35737953558569)) (node (lf 1761367) (lf 1130533257969762312) (lf 1761367) (lf 1761367)) (node (lf 17248985273) (lf 107762072190996) (lf 17248985273) (lf 17248985273))) (node (node (lf 1368227) (lf 123156241842222) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 7527082322370501181480) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 135251742343195) (lf 1843423) (lf 1843423)) (node (lf 3195173) (lf 882806686598234144) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 15972810784) (lf 1597575)) (node (lf 8412526037914533249156) (lf 1008905279020490804) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806208975238779568160) (lf 9371846801737359360040) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 827459) (lf 1130533262130511942) (lf 827459) (lf 827459))) (node (node (lf 11342651529) (lf 3473761) (lf 8781695105466144456742) (lf 11342651529)) (node (lf 59926403964941) (lf 1144026466477916236) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259970569) (lf 963870381587218478) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274537) (lf 91268592222216) (lf 7047274537) (lf 7047274537))) (node (node (lf 14161191059) (lf 878307490654584856) (lf 8781713129760258621496) (lf 14161191059)) (node (lf 134702322573461) (lf 7896017195049270280216) (lf 134702322573461) (lf 134702322573461)) (node (lf 1712209) (lf 9371900852629469298742) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 1153051256375050252) (lf 16577896691) (lf 16577896691))) (node (node (lf 84122774184073) (lf 954855490918711336) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 9371756723147742019612) (lf 12953526453) (lf 12953526453)) (node (lf 761883) (lf 1130538756333289492) (lf 761883) (lf 761883)) (node (lf 1720444884026638398) (lf 1153052356423565332) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 828759099465728036) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 1008906383028650038) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565315) (lf 1008900880973807660) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 16846323828) (lf 1892515) (lf 1892515))) (node (node (lf 24740957888517) (lf 3506545) (lf 1071964475265761348) (lf 24740957888517)) (node (lf 130304812884133) (lf 1144031961552699459) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044945627757707400) (lf 1008918473160097838) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224444023324234301610) (lf 8560117987306438590472) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339626131) (lf 756694358065217564) (lf 135253084520516) (lf 99516339626131)) (node (lf 31339772698647) (lf 7896107267041817853976) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 9371909865326282195008) (lf 5839167571) (lf 5839167571)) (node (lf 1103514964915290292) (lf 96766955618324) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 85837127663781805736280084) (lf 864785690951942188) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 352283) (lf 8265042150715703230492) (lf 352283) (lf 352283)) (node (lf 1126021967398977738) (lf 96768029392923) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3219847) (lf 8781695096670051434518) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3440973) (lf 127554355527716) (lf 2617319431)) (node (lf 128104447402149) (lf 954870336271843392) (lf 128104447402149) (lf 128104447402149)) (node (lf 112713432342661) (lf 7527136367765052981292) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 78074452492296) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049477) (lf 3441021) (lf 2097328) (lf 95118293049477)) (node (lf 91277957943849737030778894) (lf 8264843990133075312664) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344237589254090412032012) (lf 7822284277342989189172) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 129751499767816) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7822230218758660702340) (lf 878307490923020316) (lf 1153052359779008582) (lf 7822230218758660702340)) (node (lf 105015642742935) (lf 7084306414808068325404) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726246480931749908) (lf 9371909876321398472788) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577650871) (lf 828759098391986196) (lf 16577650871) (lf 16577650871))) (node (node (lf 35736342732825) (lf 1144008871808360492) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362575901) (lf 8264916056523206393896) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 1130537658029604902) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 1071947978161569824) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133852209157) (lf 3539285) (lf 140749300875302) (lf 40133852209157)) (node (lf 8560118005452542083208) (lf 1008916278633300040) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 127008023060679) (lf 9371900847131911159852) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 9127067656) (lf 7047274535) (lf 7047274535))) (node (node (lf 14027202703) (lf 734172511369134104) (lf 108863999754296) (lf 14027202703)) (node (lf 31339638579237) (lf 7822194189957278826520) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132620) (lf 7527136373262611120182) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17047609578) (lf 1071933684510359564) (lf 17047609578) (lf 17047609578))) (node (node (lf 14429642887) (lf 1144000075715338268) (lf 134156257230956) (lf 14429642887)) (node (lf 35737953542169) (lf 810733698323693596) (lf 35737953542169) (lf 35737953542169)) (node (lf 12618104422856248672326) (lf 1130517865075179532) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140753999134904) (lf 8707754996888236507156) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 29140078370853) (lf 139646432993326) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592311) (lf 9371756729744811786280) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 16845832248) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 1071957873766367264) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 548869) (lf 3244331) (lf 140750642249760) (lf 548869)) (node (lf 88255274414891845003001860) (lf 864790088998453300) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 9371765736944066543656) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457250336) (lf 1130512371275055172) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 79791760605869319544422404) (lf 3490135) (lf 1153022670817132582) (lf 79791760605869319544422404)) (node (lf 7181017131) (lf 954875282128011340) (lf 7181017131) (lf 7181017131)) (node (lf 8486466154191170060422) (lf 864790088797028398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 140746615422984) (lf 16040927463) (lf 16040927463))) (node (node (lf 96766553849992) (lf 774702703288090648) (lf 114361557975096) (lf 96766553849992)) (node (lf 31339638464533) (lf 819738698689396760) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436399631) (lf 7527172402059630149686) (lf 5436399631) (lf 5436399631)) (node (lf 7449944145) (lf 11812306956) (lf 7449944145) (lf 7449944145))) (node (node (lf 13745439023113) (lf 107213658374184) (lf 8781713156148537688168) (lf 13745439023113)) (node (lf 106115288719541) (lf 954848888547033116) (lf 106115288719541) (lf 106115288719541)) (node (lf 118211661586583) (lf 1130537656284774412) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056435) (lf 127553281785876) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597587) (lf 3424567) (lf 1099008059235991584) (lf 1597587)) (node (lf 30239321546759) (lf 864791194952532022) (lf 30239321546759) (lf 30239321546759)) (node (lf 141300197744817) (lf 8265096200508301541416) (lf 141300197744817) (lf 141300197744817)) (node (lf 942147) (lf 13959299099) (lf 942147) (lf 942147))) (node (node (lf 1138699) (lf 3195235) (lf 1153052357631524902) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 963886881576763476) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 110514274869385) (lf 954868679756480558) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 828759097586679816) (lf 15638241481) (lf 15638241481))) (node (node (lf 15944596496403) (lf 918841536568459288) (lf 7674737355146901635140) (lf 15944596496403)) (node (lf 134702591025301) (lf 7527091320773662916632) (lf 134702591025301) (lf 134702591025301)) (node (lf 663625) (lf 7896107289032050409536) (lf 663625) (lf 663625)) (node (lf 2007157) (lf 11812323342) (lf 2007157) (lf 2007157))) (node (node (lf 84122707067016) (lf 1008913530189774888) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953526441) (lf 7896026204447548293148) (lf 12953526441) (lf 12953526441)) (node (lf 12765570287955020955674) (lf 16845766688) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9445881521099733975230) (lf 792723704437309462) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 1098975077108449316) (lf 13221568645)) (node (lf 57727112241189) (lf 1144021519950659638) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630403) (lf 7822230229749414133804) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 1130534363923857512) (lf 1990819) (lf 1990819))) (node (node (lf 11610988683) (lf 3277173) (lf 1071965574777389126) (lf 11610988683)) (node (lf 8707709976289488486540) (lf 1144037463741677664) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772262603) (lf 1008923970718318638) (lf 15772262603) (lf 15772262603)) (node (lf 893029) (lf 107761266884616) (lf 893029) (lf 893029))) (node (node (lf 117108525703317) (lf 85766403637276) (lf 8560226107782356140102) (lf 117108525703317)) (node (lf 93694038668630720082395158) (lf 8265060162915189489688) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14295916691) (lf 9371864833728054919240) (lf 14295916691) (lf 14295916691)) (node (lf 65427854778423) (lf 1062930883167911956) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 121508719730837) (lf 918828887084392492) (lf 121508719730837) (lf 121508719730837)) (node (lf 2056381) (lf 9371864809538799108124) (lf 2056381) (lf 2056381)) (node (lf 6510321693) (lf 1130534359360454692) (lf 6510321693) (lf 6510321693)) (node (lf 3449251) (lf 882795691481792544) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9597689991) (lf 3408207) (lf 1153051257985663012) (lf 9597689991)) (node (lf 97318121808009) (lf 1008913531800387648) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670172896167502018) (lf 7527172396562072010796) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 7674512142180183867400) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3383707) (lf 1099008063262589036) (lf 1171471)) (node (lf 105564995944616) (lf 7379454317788934766616) (lf 105564995944616) (lf 105564995944616)) (node (lf 114912724082885) (lf 7822320306140008218676) (lf 114912724082885) (lf 114912724082885)) (node (lf 909419) (lf 8707908112678497615880) (lf 909419) (lf 909419))) (node (node (lf 10268893331) (lf 918841536836894748) (lf 135253889826896) (lf 10268893331)) (node (lf 9076626847213796245654) (lf 9371702679952213475356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 138000521560072) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001717) (lf 140749300727828) (lf 17249001717) (lf 17249001717))) (node (node (lf 1297089471455658008) (lf 105564055535662) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 4094009373) (lf 918826688060964904) (lf 4094009373) (lf 4094009373)) (node (lf 794719) (lf 138002669371472) (lf 794719) (lf 794719)) (node (lf 3440925) (lf 114361021104160) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3506477) (lf 13959299104) (lf 1138821)) (node (lf 99517145063557) (lf 918833285130903604) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564855) (lf 7896071247040891846696) (lf 1564855) (lf 1564855)) (node (lf 1153045214564942032) (lf 1130531062973005892) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11342520455) (lf 3473755) (lf 8707800042780114944038) (lf 11342520455)) (node (lf 11611234443) (lf 963882481382768716) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 963869282075574318) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 90169080578056) (lf 16577847527) (lf 16577847527))) (node (node (lf 114361021595784) (lf 83567380381720) (lf 127555697705016) (lf 114361021595784)) (node (lf 64324987297813) (lf 963853888912736280) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449665551) (lf 9371846809433940754486) (lf 7449665551) (lf 7449665551)) (node (lf 202317522370640) (lf 107761535320076) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 31337759301641) (lf 819747502097350696) (lf 1153052362329145452) (lf 31337759301641)) (node (lf 106115288719513) (lf 6715425576528734748700) (lf 106115288719513) (lf 106115288719513)) (node (lf 999917328870719638) (lf 1130534357884059662) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 208914994659388) (lf 8707908119275567382548) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 1409359877) (lf 3277113) (lf 792724804888477732) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 918834390481076278) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197695665) (lf 810742494416715820) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925349) (lf 1071971067906097179) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3211625) (lf 1071957878195994680) (lf 13624254603)) (node (lf 130304007577771) (lf 1144030864524427348) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035269) (lf 918844280247222318) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 1044931879700856840) (lf 1925227) (lf 1925227))) (node (node (lf 29139004497941) (lf 963853888912908312) (lf 114362363281476) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 9371765728147973521432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223433) (lf 7896125303430559924288) (lf 6510223433) (lf 6510223433)) (node (lf 7852433461) (lf 1153049057485979662) (lf 7852433461) (lf 7852433461))) (node (node (lf 101165338624136) (lf 94562496659500) (lf 101165338624136) (lf 101165338624136)) (node (lf 516157) (lf 7527136358968959959068) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 262171) (lf 2056413) (lf 2056413)) (node (lf 17249067201) (lf 1107982275423682582) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 8560118002699601379364) (lf 11074183301)) (node (lf 31338833158153) (lf 900827140743299136) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412161093) (lf 7379517379178834346028) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 1130537662727225452) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835723) (lf 3252619) (lf 1062963873080770640) (lf 112711552835723)) (node (lf 61026049810447) (lf 6641530511643681980440) (lf 61026049810447) (lf 61026049810447)) (node (lf 42336231399437) (lf 7379517383576880857140) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 1153030365385375752) (lf 7315693645) (lf 7315693645))) (node (node (lf 99516339626117) (lf 878300893853155356) (lf 130855172161606) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 9371900836136794882072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135158341) (lf 9371909869724328706120) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880279) (lf 792723704303091732) (lf 16577880279) (lf 16577880279))) (node (node (lf 120958896808076) (lf 963864889196724268) (lf 120958896808076) (lf 120958896808076)) (node (lf 1466539) (lf 9371909845535072895004) (lf 1466539) (lf 1466539)) (node (lf 761933) (lf 1130504672680280102) (lf 761933) (lf 761933)) (node (lf 3383707) (lf 1098968476816801824) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134610055) (lf 3539279) (lf 936845490657034278) (lf 10134610055)) (node (lf 128104447385737) (lf 918844280247222339) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670172895966150788) (lf 9371846803936382615596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 9002677715489687502856) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171595) (lf 3506559) (lf 140753864360052) (lf 1171595)) (node (lf 12282405043) (lf 9371702677753190219800) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323589) (lf 8265060178308352278580) (lf 130306155323589) (lf 130306155323589)) (node (lf 909359) (lf 1153051256106614792) (lf 909359) (lf 909359))) (node (node (lf 12282175639) (lf 963859940924637212) (lf 9003074071839315427408) (lf 12282175639)) (node (lf 35737953558581) (lf 7084324429206577840156) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098995421161226388) (lf 9127026696) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249001657) (lf 9002839851673342902292) (lf 17249001657) (lf 17249001657))) (node (node (lf 352291) (lf 112155286855726) (lf 352291) (lf 352291)) (node (lf 12953559213) (lf 6715425583125804515368) (lf 12953559213) (lf 12953559213)) (node (lf 1040479) (lf 130853695766555) (lf 1040479) (lf 1040479)) (node (lf 3178785) (lf 130853695766560) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 140751447654432) (lf 1138823)) (node (lf 6641602578041397330052) (lf 963869282075697204) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356228129) (lf 7822320299542938452008) (lf 35738356228129) (lf 35738356228129)) (node (lf 140752589668560) (lf 13288128539) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 13490004101) (lf 3375457) (lf 134151559610406) (lf 13490004101)) (node (lf 1417261) (lf 1008918473160097859) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 900819985864507438) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 1153011673687425032) (lf 16577781927) (lf 16577781927))) (node (node (lf 5570453523) (lf 864774695634100248) (lf 17181376568) (lf 5570453523)) (node (lf 93091568025198314593222676) (lf 7084360455804573614104) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12322920488879407054862) (lf 9371864823832450269238) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7852679251) (lf 17181016076) (lf 7852679251) (lf 7852679251))) (node (node (lf 31338296188937) (lf 918826688060915747) (lf 31338296188937) (lf 31338296188937)) (node (lf 12416639129) (lf 7822230220953321111580) (lf 12416639129) (lf 12416639129)) (node (lf 778333) (lf 16845537300) (lf 778333) (lf 778333)) (node (lf 1720444884563640414) (lf 9003074038853966594068) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 8707610890496253411364) (lf 2483134469)) (node (lf 819747502366670982) (lf 954863182198366262) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1153027620231119024) (lf 918828887084220460) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925351) (lf 15838576667) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3408241) (lf 891820490170613828) (lf 1155085)) (node (lf 130304007577765) (lf 1008923970718318659) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044949476249747652) (lf 1144024264971190318) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726091) (lf 7231952413996934955016) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321931657363) (lf 1144003925751349272) (lf 129755526299716) (lf 86321931657363)) (node (lf 9002857885867424645268) (lf 7896071238244798824472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206729) (lf 8265096213702441074752) (lf 15101206729) (lf 15101206729)) (node (lf 16443547861) (lf 82473304375316) (lf 16443547861) (lf 16443547861))) (node (node (lf 1286173) (lf 819749701120606252) (lf 1286173) (lf 1286173)) (node (lf 516139) (lf 9371810766343270563868) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 130849265942555) (lf 1728715) (lf 1728715)) (node (lf 3162371) (lf 8781587010278994346006) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3457353) (lf 107763145932836) (lf 1105927)) (node (lf 10920724715757726105608) (lf 918841539252813888) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 97926681115941660810297348) (lf 8264961094718503436332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 140754334695542) (lf 7315693637) (lf 7315693637))) (node (node (lf 11611119757) (lf 3375485) (lf 15973351534) (lf 11611119757)) (node (lf 11142328842320922066958) (lf 7526974227183351070744) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162573) (lf 9371765743541136310324) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 8781587002582412951560) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 6641530511650192507012) (lf 864776894657355804) (lf 1153049061244076102) (lf 6641530511650192507012)) (node (lf 135802102669463) (lf 6346436651858344083484) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544308438262509879364) (lf 9371900864724097204300) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114783927) (lf 792724803814735892) (lf 17114783927) (lf 17114783927))) (node (node (lf 14899724438) (lf 1008900880973979692) (lf 14899724438) (lf 14899724438)) (node (lf 1548349) (lf 7527046293573482151976) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 1130531060959739942) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 936839987327189024) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3391829) (lf 1071953479478394918) (lf 13355901063)) (node (lf 6789194545579406164104) (lf 963880277192015939) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6912925767) (lf 9371864818334892130348) (lf 6912925767) (lf 6912925767)) (node (lf 7449944167) (lf 747672307484590088) (lf 7449944167) (lf 7449944167))) (node (node (lf 14026924173) (lf 117660831105059) (lf 8560172056890246201400) (lf 14026924173)) (node (lf 16308953267) (lf 7084324427007554584600) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132676) (lf 9371909858729212428340) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654017663206) (lf 882782497342226444) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 12282159251) (lf 1008892084880957468) (lf 130857453863016) (lf 12282159251)) (node (lf 35737953558553) (lf 7895981168451274506268) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426781003847) (lf 1130534357481406472) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443580601) (lf 8707745989688981749780) (lf 16443580601) (lf 16443580601))) (node (node (lf 1400995) (lf 123151745310766) (lf 1400995) (lf 1400995)) (node (lf 12684992669) (lf 7822230227550390878248) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 138005219508342) (lf 17114587351) (lf 17114587351)) (node (lf 3227941) (lf 12348489760) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 16375513120) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1008913530995081268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702560) (lf 7822338313941447966760) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 827427) (lf 1130534361642156102) (lf 827427) (lf 827427))) (node (node (lf 13490135177) (lf 3490145) (lf 1153049059096592422) (lf 13490135177)) (node (lf 59926403915789) (lf 1144026463994478659) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 1008906378532012078) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 8560036922513145774088) (lf 7047028777) (lf 7047028777))) (node (node (lf 12013723795) (lf 900809545872900120) (lf 9003074058645175894072) (lf 12013723795)) (node (lf 103916265447573) (lf 8264952076524132401176) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436448841) (lf 9371909859828724056118) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 1153052355886694412) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715094462613) (lf 954870334661230632) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973658265) (lf 7084369465202851627036) (lf 101716973658265) (lf 101716973658265)) (node (lf 778323) (lf 10066550806) (lf 778323) (lf 778323)) (node (lf 14093884494345342271550) (lf 9076897043945958047764) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 11812503588) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1008906378532118582) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 581699) (lf 1144008871808188460) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 16846340214) (lf 1990891) (lf 1990891))) (node (node (lf 42333143932933) (lf 3539313) (lf 140750643134532) (lf 42333143932933)) (node (lf 130303739076749) (lf 1144031966183538774) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747592) (lf 1144026463994478638) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1941613) (lf 8707691939896383438856) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670547) (lf 878294296783290396) (lf 17181474884) (lf 117108525670547)) (node (lf 65424767508519) (lf 8265042148516679974936) (lf 65424767508519) (lf 65424767508519)) (node (lf 7718232147) (lf 9371954901322555981888) (lf 7718232147) (lf 7718232147)) (node (lf 2023543) (lf 828743699054985236) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736280076) (lf 878307491996762156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11584834534455200006170) (lf 9371846795140289593372) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810525) (lf 138000521789476) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 1153051257046138902) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3457357) (lf 17181212708) (lf 4764803079)) (node (lf 97318121824393) (lf 963875879145463872) (lf 97318121824393) (lf 97318121824393)) (node (lf 117111478853765) (lf 7822284272944942678060) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 666607513789169672) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479093893) (lf 3473789) (lf 1062977067220303976) (lf 112710479093893)) (node (lf 106114751766697) (lf 9371648634557661675544) (lf 106114751766697) (lf 106114751766697)) (node (lf 100344827885064449117683724) (lf 7896071253637961613364) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307833036972) (lf 130851011411976) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 7822230220957683957892) (lf 900809546141335580) (lf 127557308317776) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 7379454319987958022172) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319301) (lf 9371954912317672259668) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310421687) (lf 891809493175287828) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 53328528777241) (lf 1144021519279570988) (lf 53328528777241) (lf 53328528777241)) (node (lf 532541) (lf 9371720700947792756776) (lf 532541) (lf 532541)) (node (lf 14832738461) (lf 1130538757541249062) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 1098969576328445984) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 101166210285606) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 1008916280780783688) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 118210990497927) (lf 8265105209906579554348) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 1044909887320227848) (lf 7449927719) (lf 7449927719))) (node (node (lf 11879424137) (lf 702645109250031640) (lf 8560181064089500958776) (lf 11879424137)) (node (lf 64325255864371) (lf 7895981166252251250712) (lf 64325255864371) (lf 64325255864371)) (node (lf 8707854107422429315212) (lf 7822284278442500816950) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17047609574) (lf 8707601870102859120652) (lf 17047609574) (lf 17047609574))) (node (node (lf 14429905047) (lf 1144021518205829148) (lf 135255768875116) (lf 14429905047)) (node (lf 31339638497305) (lf 819740897712652316) (lf 31339638497305) (lf 31339638497305)) (node (lf 12617996332616565440534) (lf 16845471756) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 135256306679992) (lf 8781541973183208931348) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 29139809902597) (lf 139651063988270) (lf 29139809902597) (lf 29139809902597)) (node (lf 4362592303) (lf 7084369471799921393704) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 1130533261190987832) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162407) (lf 1098979471933243424) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548875) (lf 3375405) (lf 936857579513495584) (lf 548875)) (node (lf 88255274414894044026257412) (lf 878307492533633076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 7379562412976084877352) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401323032608) (lf 1130517868833275972) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 9740205152083657170950) (lf 3359067) (lf 107763280150566) (lf 9740205152083657170950)) (node (lf 3154468875) (lf 954875276826345539) (lf 3154468875) (lf 3154468875)) (node (lf 1035945575395639430) (lf 900818886352863278) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 6125057697579801018376) (lf 16577798375) (lf 16577798375))) (node (node (lf 114358739894408) (lf 878296495538143256) (lf 8707800052675719594040) (lf 114358739894408)) (node (lf 64325255864357) (lf 864774695634190360) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449747471) (lf 7822320307239519846454) (lf 7449747471) (lf 7449747471)) (node (lf 7315726417) (lf 140749300662284) (lf 7315726417) (lf 7315726417))) (node (node (lf 31337759301653) (lf 810740302842593320) (lf 1153051262549065832) (lf 31337759301653)) (node (lf 101717107974313) (lf 963856087935991836) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804653068487) (lf 1130511268139532302) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 129752305074196) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 140753326932000) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 864791188510081078) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115557171377) (lf 8265105207707556298792) (lf 106115557171377) (lf 106115557171377)) (node (lf 548899) (lf 16846028880) (lf 548899) (lf 548899))) (node (node (lf 1006739467) (lf 3309923) (lf 12349472824) (lf 1006739467)) (node (lf 11068532865973856010252) (lf 1008922875703066708) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035271) (lf 963875879145439278) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241449) (lf 882802293115224072) (lf 15638241449) (lf 15638241449))) (node (node (lf 29138736029715) (lf 954852741401444376) (lf 108864805060676) (lf 29138736029715)) (node (lf 103915996881045) (lf 7822239225953552613400) (lf 103915996881045) (lf 103915996881045)) (node (lf 794705) (lf 8265042170506912530496) (lf 794705) (lf 794705)) (node (lf 7852679253) (lf 1107982274886811662) (lf 7852679253) (lf 7852679253))) (node (node (lf 101165338640532) (lf 1144006675268616232) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526425) (lf 8264961085922410414108) (lf 12953526425) (lf 12953526425)) (node (lf 1827037) (lf 138001863180320) (lf 1827037) (lf 1827037)) (node (lf 9445881521099197104318) (lf 792724803948953622) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 1107982276363206692) (lf 10000375941)) (node (lf 31338833174537) (lf 900825483422728227) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663171) (lf 8264952087519248678956) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1130537662458789992) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13758472331) (lf 3342709) (lf 140750777352262) (lf 13758472331)) (node (lf 8707709974640019669132) (lf 6198808653873847435288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 1144031961552699438) (lf 13758980235) (lf 13758980235)) (node (lf 893005) (lf 1153029265873731592) (lf 893005) (lf 893005))) (node (node (lf 99516071190661) (lf 107212853067804) (lf 1153035867104346182) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 9371864807339775852568) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134419) (lf 8265096218100487585864) (lf 14430134419) (lf 14430134419)) (node (lf 13798732086116386390102) (lf 1071938082556870676) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 103364630315148) (lf 918841537910636588) (lf 103364630315148) (lf 103364630315148)) (node (lf 1564851) (lf 8265096193911231774748) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 1130537657895387172) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 11006148640) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134560903) (lf 3440975) (lf 1153052357497307172) (lf 10134560903)) (node (lf 128104984289445) (lf 1144019869408149568) (lf 128104984289445) (lf 128104984289445)) (node (lf 7822338331541218279556) (lf 7822320301741961707564) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 81372987424776) (lf 16443613413) (lf 16443613413))) (node (node (lf 3154239499) (lf 3408255) (lf 140753327489132) (lf 3154239499)) (node (lf 1466419) (lf 7527028270378879615000) (lf 1466419) (lf 1466419)) (node (lf 114912724082829) (lf 8265042163909842763828) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 1153049057083326472) (lf 8523735143) (lf 8523735143))) (node (node (lf 100615582834835) (lf 954852741669879836) (lf 17181573200) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 774704900902060060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364932) (lf 1130511267736879112) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577896681) (lf 101165002326036) (lf 16577896681) (lf 16577896681))) (node (node (lf 1335331) (lf 105557613084718) (lf 1335331) (lf 1335331)) (node (lf 499757) (lf 963862685005758504) (lf 499757) (lf 499757)) (node (lf 8523620447) (lf 2056368) (lf 8523620447) (lf 8523620447)) (node (lf 3473693) (lf 1441824) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 1044949469739221024) (lf 1204357)) (node (lf 125906229469349) (lf 918841538447507508) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325175) (lf 8265006128515753967656) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095056) (lf 1130533261996294212) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13490004103) (lf 3490139) (lf 8781587019075087368230) (lf 13490004103)) (node (lf 15772000427) (lf 963882476215304259) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 1008905279020367918) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 8560027915313891016712) (lf 16040911047) (lf 16040911047))) (node (node (lf 1543675923) (lf 107212584632344) (lf 129754720993336) (lf 1543675923)) (node (lf 93089501971846011145191444) (lf 1008889885857529880) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920488879407054918) (lf 7822338321638029361206) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 202317522337872) (lf 8707754992490189996044) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 18143619751945) (lf 864783498371137576) (lf 1153055660998295662) (lf 18143619751945)) (node (lf 12953526455) (lf 7084360458003596869660) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951382) (lf 1130493676355878932) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 208914457788476) (lf 8781695095570539806740) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 6789149506826970382372) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 918834384642531382) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 869299194305118384) (lf 819749693805674540) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990885) (lf 1130537660848177232) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3309929) (lf 1098979475960266808) (lf 11476787339)) (node (lf 130303739125925) (lf 1144030862041055299) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 954873077803057198) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742795) (lf 1062946278210371592) (lf 7315742795) (lf 7315742795))) (node (node (lf 46731190542357) (lf 1008895936929988632) (lf 8560226106682844512324) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 7379562404179991855128) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556937) (lf 8265060184905422045248) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724904574675183108148) (lf 8781713106670514438158) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 237595) (lf 810742501865848876) (lf 237595) (lf 237595)) (node (lf 499755) (lf 7822284264148849655836) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 2056224) (lf 1827027) (lf 1827027)) (node (lf 141304358772929) (lf 101165136543766) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 8707691955289546227748) (lf 13221666949)) (node (lf 57728185999397) (lf 918839882200645667) (lf 57728185999397) (lf 57728185999397)) (node (lf 55531042086981) (lf 7527091331768779194412) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 140753326931995) (lf 7047258181) (lf 7047258181))) (node (node (lf 10537246853) (lf 3449251) (lf 1071971072335528016) (lf 10537246853)) (node (lf 61026049777679) (lf 6715317487938654404632) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710733) (lf 7527091336166825705524) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693613) (lf 114358336749576) (lf 7315693613) (lf 7315693613))) (node (node (lf 117108525670533) (lf 819744752848519196) (lf 134153707094086) (lf 117108525670533)) (node (lf 93696104730988573316399126) (lf 8265105198911463276568) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 46734814781461) (lf 9371954905720602493000) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880247) (lf 90169885884436) (lf 16577880247) (lf 16577880247))) (node (node (lf 990895282651824268) (lf 963864884029186092) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 2056371) (lf 9371954881531346681884) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 1130511269750145062) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 140748494503968) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3162451) (lf 11812519974) (lf 11208351879)) (node (lf 128105521225897) (lf 918844288233209928) (lf 128105521225897) (lf 128105521225897)) (node (lf 1630279) (lf 7822338316140471222316) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 82472499068936) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171591) (lf 3539327) (lf 140753998577782) (lf 1171591)) (node (lf 12148170899) (lf 774702701878804504) (lf 12148170899) (lf 12148170899)) (node (lf 114912724033677) (lf 9371864822732938641460) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735147) (lf 1153052355618258952) (lf 8523735147) (lf 8523735147))) (node (node (lf 14429659287) (lf 963856087936163868) (lf 1153051260938453072) (lf 14429659287)) (node (lf 31339772813353) (lf 7379472334386467536924) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002017000365523092) (lf 16845438984) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577798329) (lf 7305793440084505690132) (lf 16577798329) (lf 16577798329))) (node (node (lf 417827) (lf 116559171977262) (lf 417827) (lf 417827)) (node (lf 12953559197) (lf 7084360464600666636328) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 138004682637422) (lf 15101321431) (lf 15101321431)) (node (lf 3211553) (lf 134152230699040) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204359) (lf 3522863) (lf 15570108448) (lf 1204359)) (node (lf 8412526040113757855906) (lf 963877534721294388) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806208975238779568160) (lf 7896107275837910876200) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 140752589652176) (lf 16845946950) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 92919001325701) (lf 3408225) (lf 17181229094) (lf 92919001325701)) (node (lf 24741897609229) (lf 1008918479804039244) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874309) (lf 918834384642424878) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 792724803009429512) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 864780748853870616) (lf 8707908139066776682552) (lf 10134659219)) (node (lf 101716973740197) (lf 7379508360984463310872) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322920488879407022094) (lf 7896161326730020814902) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7852679219) (lf 8707908114877520871436) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330428900450345598996) (lf 918826693899681832) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106115288703145) (lf 7896017197248293535772) (lf 106115288703145) (lf 106115288703145)) (node (lf 761939) (lf 1130534358286712852) (lf 761939) (lf 761939)) (node (lf 1720444884563640382) (lf 1153051256911921172) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 8781397866791225835556) (lf 4630618117)) (node (lf 1035927981128999074) (lf 954870335600754742) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1153027620096901296) (lf 954857684640055340) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990887) (lf 16846258284) (lf 1990887) (lf 1990887))) (node (node (lf 24740957888523) (lf 3457393) (lf 13154779204) (lf 24740957888523)) (node (lf 103915728511117) (lf 1008923977362178134) (lf 103915728511117) (lf 103915728511117)) (node (lf 936859236700815496) (lf 954875276826345518) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943819) (lf 7305739390291907379208) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190675) (lf 1143997876692082712) (lf 130855037943876) (lf 99516071190675)) (node (lf 1499191) (lf 8265006119719660945432) (lf 1499191) (lf 1499191)) (node (lf 123159329734856) (lf 9371900858127027437632) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443547829) (lf 738671705165398036) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888187405) (lf 864785690750451747) (lf 18143888187405) (lf 18143888187405)) (node (lf 516123) (lf 7527172387765978988572) (lf 516123) (lf 516123)) (node (lf 2056403) (lf 138004682096672) (lf 2056403) (lf 2056403)) (node (lf 3187075) (lf 130851950936086) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3375437) (lf 108862657576996) (lf 1006706695)) (node (lf 10920940896786378440712) (lf 954868685058244672) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 97926681115943859833552900) (lf 9371765739143089799212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 8707493781512778776584) (lf 7315693605) (lf 7315693605))) (node (node (lf 13758603405) (lf 3391869) (lf 16376004724) (lf 13758603405)) (node (lf 11142328850567594852366) (lf 7822122132363240767512) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 7379562419573154644020) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233612) (lf 1153035862943596552) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7822122132367603810436) (lf 864780749122306076) (lf 8781713137456840015942) (lf 7822122132367603810436)) (node (lf 100617327796375) (lf 756690502392545308) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544200348022960848916) (lf 9371909871923351961676) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577781975) (lf 91269397528596) (lf 16577781975) (lf 16577781975))) (node (node (lf 14899724430) (lf 1008913530458210348) (lf 14899724430) (lf 14899724430)) (node (lf 4362575925) (lf 7822194198753371848744) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 1130533259983028262) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 11140382752) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3424597) (lf 1098975077242667046) (lf 13356032135)) (node (lf 8560118009301034123428) (lf 963880284506996808) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5839052807) (lf 7896161321232462676012) (lf 5839052807) (lf 5839052807)) (node (lf 7986815079) (lf 828737101985218568) (lf 7986815079) (lf 7986815079))) (node (node (lf 11879440521) (lf 123156241842243) (lf 8707746009480191049784) (lf 11879440521)) (node (lf 8929043885775664726162) (lf 7379472332187444281368) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117504253868195217548) (lf 9371954894725486215220) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017663206) (lf 936825693675978764) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14429642899) (lf 1008913529384468508) (lf 17181769832) (lf 14429642899)) (node (lf 31339772715033) (lf 8264916049926136627228) (lf 31339772715033) (lf 31339772715033)) (node (lf 47834326425623) (lf 138000521592844) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248886969) (lf 7674737328758622568468) (lf 17248886969) (lf 17248886969))) (node (node (lf 1466531) (lf 123158389325870) (lf 1466531) (lf 1466531)) (node (lf 864795044384964764) (lf 7896017203845363302440) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1827031) (lf 891813885987192859) (lf 1827031) (lf 1827031)) (node (lf 3260709) (lf 1044936275599491104) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335435) (lf 3424565) (lf 16509747232) (lf 1335435)) (node (lf 1368103) (lf 1144013272338382900) (lf 1368103) (lf 1368103)) (node (lf 1441187619047669792) (lf 7896125290236420390952) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 942183) (lf 1130538759688732742) (lf 942183) (lf 942183))) (node (node (lf 13490266249) (lf 3514795) (lf 8781713119864653971494) (lf 13490266249)) (node (lf 11068532865973856059428) (lf 1144026468625399884) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12101424440460528091144) (lf 1144014369366392878) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 13282128667113555558440) (lf 8707610875103090622472) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14161207443) (lf 900827138058944536) (lf 1153051259327840312) (lf 14161207443)) (node (lf 134702859493557) (lf 9371756720948718764056) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223437) (lf 9371954895824997842998) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 96766552965134) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094462601) (lf 963862690173468712) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416622761) (lf 7379517370382741323804) (lf 12416622761) (lf 12416622761)) (node (lf 778315) (lf 16845553686) (lf 778315) (lf 778315)) (node (lf 141304358887647) (lf 1153055654958497812) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 1044931881579905060) (lf 9463472261)) (node (lf 1384489) (lf 1008913531129298998) (lf 1384489) (lf 1384489)) (node (lf 614467) (lf 7084360466799689891884) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 2097179) (lf 1925315) (lf 1925315))) (node (node (lf 42334217805837) (lf 3178869) (lf 936857585956028486) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 1144037459110920227) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249731208) (lf 963886874261880878) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 893035) (lf 8781478916191355863048) (lf 893035) (lf 893035))) (node (node (lf 117110136283283) (lf 774708756574732316) (lf 8707908145663846449220) (lf 117110136283283)) (node (lf 65424767508503) (lf 9371846792941266337816) (lf 65424767508503) (lf 65424767508503)) (node (lf 102158438002440724053245970) (lf 7822338331533634011208) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69826975260727) (lf 936830091722489876) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 85837127663780156267462668) (lf 900814494413422636) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564861) (lf 7822338307344378200092) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1130504672546062372) (lf 6510321749) (lf 6510321749)) (node (lf 3293443) (lf 747687700647411744) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3490125) (lf 8707908128071660404772) (lf 2617368583)) (node (lf 128104984289447) (lf 963877535526600768) (lf 128104984289447) (lf 128104984289447)) (node (lf 125907571875973) (lf 7896071249239915102252) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906709733) (lf 792714907404632072) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835717) (lf 3506557) (lf 1099005864239333480) (lf 112711552835717)) (node (lf 11879686313) (lf 756688303369289752) (lf 11879686313) (lf 11879686313)) (node (lf 100344827939109294114947084) (lf 8265006135112823734324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1067481769849749676) (lf 134149546344456) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7822230220957885309060) (lf 900827138327379996) (lf 129756331606096) (lf 7822230220957885309060)) (node (lf 7010591510958326464662) (lf 7527028272577902870556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 117112149942421) (lf 9371954913417183887446) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310323383) (lf 11812372500) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 53330676293661) (lf 98966985670702) (lf 53330676293661) (lf 53330676293661)) (node (lf 4094074925) (lf 810740295393460264) (lf 4094074925) (lf 4094074925)) (node (lf 1008927826794610844) (lf 138001864065092) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3424537) (lf 140748628738080) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740061028098481635332) (lf 3408215) (lf 8560118003799113007142) (lf 9740061028098481635332)) (node (lf 8560118009301034107016) (lf 1144024267454660680) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1035945575462789314) (lf 9371909854331165917228) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 1062924286098145288) (lf 7986798663) (lf 7986798663))) (node (node (lf 14026907785) (lf 878287699444989976) (lf 8707755016679445807160) (lf 14026907785)) (node (lf 29140480991253) (lf 8264916047727113371672) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898083468) (lf 7896071254737473241142) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654017663206) (lf 792724803277864972) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7896026202252887867526) (lf 774711505823563816) (lf 17181802604) (lf 7896026202252887867526)) (node (lf 35737953443865) (lf 864776894657445916) (lf 35737953443865) (lf 35737953443865)) (node (lf 12618104422856248672278) (lf 1130531059214909452) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140753999036600) (lf 114359142055956) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 29140078338053) (lf 819754099167117364) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523358271) (lf 7379517376979811090472) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600452128) (lf 1130534360702631992) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211559) (lf 936856480001851424) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 13288128544) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 900827139937992756) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581247) (lf 7527136365566029725736) (lf 1581247) (lf 1581247)) (node (lf 141302345490641) (lf 13153894427) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9740205152083657170948) (lf 3391835) (lf 108862791794726) (lf 9740205152083657170948)) (node (lf 7181033515) (lf 954875284275494988) (lf 7181033515) (lf 7181033515)) (node (lf 1646665) (lf 918833285130780718) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 792723703497785352) (lf 15638257863) (lf 15638257863))) (node (node (lf 114361021612172) (lf 83565971005464) (lf 8781587028970692018232) (lf 114361021612172)) (node (lf 64325255864341) (lf 918817891967942680) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449698375) (lf 7896107283534492270646) (lf 7449698375) (lf 7449698375)) (node (lf 1657385143260479568) (lf 8707691942095406694412) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 18143619768329) (lf 810740296400142376) (lf 1153052362060709992) (lf 18143619768329)) (node (lf 101717107974297) (lf 1008892084880785436) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116066455) (lf 1130512367651176462) (lf 135804116066455) (lf 135804116066455)) (node (lf 208914994790492) (lf 130851816718356) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 1089541) (lf 3178809) (lf 140753461166112) (lf 1089541)) (node (lf 30239724199943) (lf 878307492667850806) (lf 30239724199943) (lf 30239724199943)) (node (lf 141300197728441) (lf 9371909852132142661672) (lf 141300197728441) (lf 141300197728441)) (node (lf 106994141370981130044981282) (lf 1130531063778312272) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2885787659) (lf 3342691) (lf 1044936280431722552) (lf 2885787659)) (node (lf 97318390292645) (lf 1008922871206674499) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614601) (lf 1008911876090232878) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638012073) (lf 891809492369981448) (lf 15638012073) (lf 15638012073))) (node (node (lf 29139004465171) (lf 954846689523949592) (lf 8707755023276515573828) (lf 29139004465171)) (node (lf 134702322458773) (lf 7896026202248525037592) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436448841) (lf 9371846814931498893376) (lf 5436448841) (lf 5436448841)) (node (lf 7852679221) (lf 140749300678670) (lf 7852679221) (lf 7852679221))) (node (node (lf 828746454143238280) (lf 1144021519011135528) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416524441) (lf 9371765730346996776988) (lf 12416524441) (lf 12416524441)) (node (lf 1810643) (lf 108856349032475) (lf 1810643) (lf 1810643)) (node (lf 9408965512754617893054) (lf 828759098526203926) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 140749300858916) (lf 11074117765)) (node (lf 57728185999399) (lf 900825489529700416) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728707) (lf 9371756731943835041836) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 1130538761970434152) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049483) (lf 3162487) (lf 13960085584) (lf 95118293049483)) (node (lf 8707709976289488437388) (lf 6346382606463792283672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1053954476615417994) (lf 1144037459110920238) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 892973) (lf 7674737322161552801800) (lf 892973) (lf 892973))) (node (node (lf 117108257235077) (lf 810737553593761820) (lf 127556637229126) (lf 117108257235077)) (node (lf 93696104730989123407855638) (lf 7896161310237346398232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929188018558074372242) (lf 9371900862525073948744) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798700558169410289718) (lf 1098959680723746836) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 120956816359564) (lf 954857689941966892) (lf 120956816359564) (lf 120956816359564)) (node (lf 1564843) (lf 9371900838335818137628) (lf 1564843) (lf 1564843)) (node (lf 761941) (lf 96768163627035) (lf 761941) (lf 761941)) (node (lf 3514795) (lf 1044925280483049504) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 828759099599945766) (lf 11208302727)) (node (lf 101716168319113) (lf 1144019866924638272) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412634141899923931268) (lf 7896107278036934131756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 8707529810309797806088) (lf 15906676933) (lf 15906676933))) (node (node (lf 3154239495) (lf 3441023) (lf 1108016362028974190) (lf 3154239495)) (node (lf 3691421747) (lf 7895963151853741735960) (lf 3691421747) (lf 3691421747)) (node (lf 130305886871693) (lf 9371846808334429126708) (lf 130305886871693) (lf 130305886871693)) (node (lf 1040495) (lf 8781713103371979554824) (lf 1040495) (lf 1040495))) (node (node (lf 118207768879251) (lf 954848888547205148) (lf 8781695128555888640080) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 6641602571436743295004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990909030104334484) (lf 1130512367248523272) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577896633) (lf 8707691946493453205524) (lf 16577896633) (lf 16577896633))) (node (node (lf 303139) (lf 107215269134382) (lf 303139) (lf 303139)) (node (lf 499741) (lf 1008898681950552104) (lf 499741) (lf 499741)) (node (lf 778327) (lf 138004279984232) (lf 778327) (lf 778327)) (node (lf 3490077) (lf 127555160834080) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 1062963868517138464) (lf 1335429)) (node (lf 99517413499013) (lf 954862087988478004) (lf 99517413499013) (lf 99517413499013)) (node (lf 2089151) (lf 9371810772940340330536) (lf 2089151) (lf 2089151)) (node (lf 140752589668572) (lf 1130534361507938372) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 10268778629) (lf 3539291) (lf 1153035864956862502) (lf 10268778629)) (node (lf 15771984011) (lf 963882483530252364) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874311) (lf 1144013269854748718) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 8707601867903835865096) (lf 16040911015) (lf 16040911015))) (node (node (lf 5570207763) (lf 810737553325326360) (lf 130854232637496) (lf 5570207763)) (node (lf 93091568025198314593337380) (lf 1143997876691910680) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322848423588385046542) (lf 7896125297933001785398) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 202317388120144) (lf 114358605185036) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 31338296188949) (lf 900812295390167080) (lf 31338296188949) (lf 31338296188949)) (node (lf 101717107875993) (lf 7379508363183486566428) (lf 101717107875993) (lf 101717107875993)) (node (lf 1108003719927611542) (lf 1130494775867523092) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1711431637323710524) (lf 9003056024455457079316) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 91270471270436) (lf 4630585349)) (node (lf 100616656707719) (lf 918841538581725238) (lf 100616656707719) (lf 100616656707719)) (node (lf 1153027620231151800) (lf 864785690750468140) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 15570108443) (lf 1876163) (lf 1876163))) (node (node (lf 13624270987) (lf 3285391) (lf 1107986675215024184) (lf 13624270987)) (node (lf 103915728511141) (lf 1144030866671910996) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595131529) (lf 963880277192015918) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 1098975075229401096) (lf 7315742763) (lf 7315742763))) (node (node (lf 46732801155093) (lf 1008889885857701912) (lf 1153035866970128452) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 7527136356769936703512) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027432137) (lf 9371864829330008408128) (lf 14027432137) (lf 14027432137)) (node (lf 16443662549) (lf 1153051256509267982) (lf 16443662549) (lf 16443662549))) (node (node (lf 221203) (lf 810742495423397932) (lf 221203) (lf 221203)) (node (lf 499739) (lf 7896071240443822080028) (lf 499739) (lf 499739)) (node (lf 1827019) (lf 138004279394336) (lf 1827019) (lf 1827019)) (node (lf 17248821441) (lf 8781478923887937257494) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 8781478931584518651940) (lf 13221798021)) (node (lf 57727112224777) (lf 918839888039215168) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734412128261) (lf 7822239236948668891180) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258149) (lf 140753461166107) (lf 7047258149) (lf 7047258149))) (node (node (lf 11610988677) (lf 3187075) (lf 15570698344) (lf 11610988677)) (node (lf 11142112669538808283150) (lf 7084252369413516525592) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162629) (lf 7896026217641687826484) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 8560226073697495678984) (lf 7315497005) (lf 7315497005))) (node (node (lf 117110136348821) (lf 819740898585133084) (lf 135253218738246) (lf 117110136348821)) (node (lf 101717107957911) (lf 9371909843336049639448) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135158293) (lf 7896161338824648720460) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114783975) (lf 8781388850795878055956) (lf 17114783975) (lf 17114783975))) (node (node (lf 12751913102) (lf 1008900880973791267) (lf 12751913102) (lf 12751913102)) (node (lf 2056363) (lf 6641602578033813061672) (lf 2056363) (lf 2056363)) (node (lf 761885) (lf 1130512369261789222) (lf 761885) (lf 761885)) (node (lf 3211529) (lf 96768163627040) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3293523) (lf 1044931881714122790) (lf 13355835527)) (node (lf 128104984289417) (lf 954873085252239432) (lf 128104984289417) (lf 128104984289417)) (node (lf 5839069255) (lf 7896125292435443646508) (lf 5839069255) (lf 5839069255)) (node (lf 15369543845) (lf 8781325793804024987656) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722761) (lf 89620398759960) (lf 7305793459875714990136) (lf 9597722761)) (node (lf 16308936883) (lf 6641602569237720039448) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629957) (lf 8265096207105371308084) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735143) (lf 96766418747404) (lf 8523735143) (lf 8523735143))) (node (node (lf 100615582834823) (lf 963877533110681628) (lf 1153052360450097232) (lf 100615582834823)) (node (lf 31339772813337) (lf 7527046286976412385308) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269653250196) (lf 1130531058946473992) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248985321) (lf 7674728321559367811092) (lf 17248985321) (lf 17248985321))) (node (node (lf 1351843) (lf 116553870237742) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 7379508369780556333096) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 134152230699035) (lf 17114603743) (lf 17114603743)) (node (lf 3178789) (lf 17181311008) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 15838576672) (lf 1335431)) (node (lf 8412490009117514285188) (lf 1008905283517022260) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 8265042157312772997160) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 1130531063107223622) (lf 843877) (lf 843877))) (node (node (lf 110511187370117) (lf 3440993) (lf 8707908129171172032550) (lf 110511187370117)) (node (lf 59926403964965) (lf 1144026463994478627) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120437257) (lf 954863182198259758) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 6789149491433807593480) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 864774695835664408) (lf 8781695115361749106744) (lf 12013707411)) (node (lf 99517816152213) (lf 7527082313574408159256) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920488879004368910) (lf 8265096208204882935862) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 7986896979) (lf 8781713105571002810380) (lf 7986896979) (lf 7986896979))) (node (node (lf 10330428900450345598984) (lf 918841537642201128) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106115288703129) (lf 8264952078723155656732) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 1130537656821645332) (lf 761931) (lf 761931)) (node (lf 1720444884563509310) (lf 9003083046053221351444) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 1153012775078117412) (lf 2483200005)) (node (lf 1035920284480454790) (lf 963877534855512118) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1597507) (lf 963864884029014060) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 16846274670) (lf 1892547) (lf 1892547))) (node (node (lf 42333143932939) (lf 3482023) (lf 1044942877501489220) (lf 42333143932939)) (node (lf 130304812916909) (lf 1144031964036055126) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560226109437932765320) (lf 963882476215304238) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 101164197019656) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108257235091) (lf 1144021517937393688) (lf 134153572876356) (lf 117108257235091)) (node (lf 31339772796967) (lf 9371810764144247308312) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728595) (lf 8265105220901695832128) (lf 1728595) (lf 1728595)) (node (lf 16443416757) (lf 747678904554356756) (lf 16443416757) (lf 16443416757))) (node (node (lf 85835946946058649289785356) (lf 864785697394393132) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 417835) (lf 7822320292945868685340) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 1130494776941264932) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 17181098006) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3391821) (lf 114360215797796) (lf 1543577607)) (node (lf 97318121824421) (lf 954868679756505152) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111747322053) (lf 7379562415175108132908) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 8781280757807751200776) (lf 7852564549) (lf 7852564549))) (node (node (lf 13758734477) (lf 3416479) (lf 16510222454) (lf 13758734477)) (node (lf 11142328850567594819598) (lf 7895909108658213191704) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939109294114947140) (lf 7527136372163099492404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307833233580) (lf 127552476479496) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7822230220957885309074) (lf 864776894858919964) (lf 1153051260267364422) (lf 7822230220957885309074)) (node (lf 135801968418967) (lf 6641584557038233780252) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544308438262509879316) (lf 9371954907919625748556) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781943) (lf 9002758786880050085908) (lf 16577781943) (lf 16577781943))) (node (node (lf 122058542596238) (lf 1144008874291871788) (lf 122058542596238) (lf 122058542596238)) (node (lf 4362575917) (lf 7895981175048344272936) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 1130534359494672422) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 1044926379994693664) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3473749) (lf 1107982276497424422) (lf 1122313)) (node (lf 8560081976655523119240) (lf 1008916274136809507) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 98531217821732469624815622) (lf 8265096202707324796972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 936823494652723208) (lf 7047274567) (lf 7047274567))) (node (node (lf 14026924169) (lf 139651063988259) (lf 1153029269094957112) (lf 14026924169)) (node (lf 1482805) (lf 7527046284777389129752) (lf 1482805) (lf 1482805)) (node (lf 8707800064226900869260) (lf 7379562420672666271798) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040935654) (lf 1062926485121400844) (lf 16040935654) (lf 16040935654))) (node (node (lf 12282159239) (lf 1144003926019784732) (lf 130857722298476) (lf 12282159239)) (node (lf 35737953542185) (lf 9371720694350722990108) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426780905495) (lf 1130512367516958732) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753999134952) (lf 108861583835156) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1351717) (lf 139648916504622) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 8264952085320225423400) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 1130512370469748792) (lf 2089183) (lf 2089183)) (node (lf 3309861) (lf 1062950674377408544) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597579) (lf 3522869) (lf 2097184) (lf 1597579)) (node (lf 30239724216359) (lf 1144013269854871604) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187618913452064) (lf 8265060171711282511912) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 843843) (lf 140750776483867) (lf 843843) (lf 843843))) (node (node (lf 110512261243017) (lf 3539297) (lf 9003074048749571244070) (lf 110512261243017)) (node (lf 11068532857727317475340) (lf 963886879429279828) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455614661) (lf 900825483422728238) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 8781397851398063046664) (lf 15638257865) (lf 15638257865))) (node (node (lf 945853788350218387) (lf 918823944382414872) (lf 1153052358839484472) (lf 945853788350218387)) (node (lf 101716973625493) (lf 7084369463003828371480) (lf 101716973625493) (lf 101716973625493)) (node (lf 663629) (lf 7527172407557188288576) (lf 663629) (lf 663629)) (node (lf 16577880275) (lf 936826793187606542) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094446217) (lf 963877533915988008) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 7527091322972686172188) (lf 12416622745) (lf 12416622745)) (node (lf 778267) (lf 137999849668640) (lf 778267) (lf 778267)) (node (lf 141304358887615) (lf 10066591766) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 1062946280089419812) (lf 10000343173)) (node (lf 31338833174565) (lf 1144014371850010678) (lf 31338833174565) (lf 31338833174565)) (node (lf 680003) (lf 7379508371979579588652) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 2097403) (lf 1925283) (lf 1925283))) (node (node (lf 9887797121270128132100) (lf 3195253) (lf 13288996934) (lf 9887797121270128132100)) (node (lf 8707709976289488486564) (lf 1144037461594194016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 1008922871206674478) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 1153022668803866632) (lf 7315742797) (lf 7315742797))) (node (node (lf 86321931657349) (lf 878296495806578716) (lf 1153049061109858372) (lf 86321931657349)) (node (lf 65424633258023) (lf 7822338305145354944536) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430150867) (lf 7896125307828606435400) (lf 14430150867) (lf 14430150867)) (node (lf 65428660084791) (lf 9932374036) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 103914386137229) (lf 900827139401121836) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548467) (lf 7896125283639350624284) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 16845668388) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 96768029392928) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3539277) (lf 1153049058962374692) (lf 2617434119)) (node (lf 128104447402121) (lf 1008911880586788928) (lf 128104447402121) (lf 128104447402121)) (node (lf 125908377247941) (lf 8265006130714777223212) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 7231790284410349322248) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552966797) (lf 3539325) (lf 140753059053672) (lf 112711552966797)) (node (lf 12953460909) (lf 6641584554839210524696) (lf 12953460909) (lf 12953460909)) (node (lf 100344827939107644646129676) (lf 9371810779537410097204) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307430383788) (lf 135249057988616) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1237015) (lf 918823944650850332) (lf 130855843250256) (lf 1237015)) (node (lf 9076653869361651925158) (lf 7822176177757792567324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206597) (lf 137999849668635) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310192311) (lf 1044931880506163220) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 53330676293657) (lf 98960543219758) (lf 53330676293657) (lf 53330676293657)) (node (lf 4094074909) (lf 819747494782418984) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 108863462883355) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 101166881374240) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205143286557491204) (lf 3424599) (lf 8707691956389057855526) (lf 9740205143286557491204)) (node (lf 1400875) (lf 1144024264971190339) (lf 1400875) (lf 1400875)) (node (lf 963880284776317062) (lf 9371954890327439704108) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 1071931485487104008) (lf 7986798631) (lf 7986798631))) (node (node (lf 14027202701) (lf 756694357796782104) (lf 8781541992974418231352) (lf 14027202701)) (node (lf 64324987412517) (lf 9371720692151699734552) (lf 64324987412517) (lf 64324987412517)) (node (lf 6376005703) (lf 8265006136212335362102) (lf 6376005703) (lf 6376005703)) (node (lf 7449976937) (lf 828759097855115276) (lf 7449976937) (lf 7449976937))) (node (node (lf 1253401) (lf 878296496611885096) (lf 17181818990) (lf 1253401)) (node (lf 11511025036863824265240) (lf 900805692213280796) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12618104422856248573974) (lf 1130533258238197772) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140753864818872) (lf 8707800032884510294036) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 88255274414894044227608610) (lf 878301994975412276) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228309039) (lf 7527091329569755938856) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348640) (lf 1130537659237564472) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3424553) (lf 13153894432) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p39656 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7a4340822ca60f103c15ac5f703a50aa615a82a907a14c162d784f2a54f192434e45918886128c953458f8b1e16b42c85303809a068291fc075247d4c0629f858ca39311048e452ffa5d2016c456808306cb22443e9436386c60f141b2529183ce4a4297ec1e9048a08ac957808288fb110c23e433380de12020a8c20b02a20cbe19983bf065d4bee2e892258bda1832468c075244923260b685f50b19228e0a185d90ad11d1631387451146234446452f987b60f9461e52f79fe64bd60c88f3e9feb4bd497b8fc704963fd297bc24f04a23f0297ace7b1cea09347385029a0523f341858f48a5e707bc0238212a5e304540a946df8ba21832064c01b0192475a36dc6df0c561b6a977c2a125db236c404c8b710114bae2d781d4a5d319dc34e52e78ec615a2972c28105a94b8e337821aa5c315742dc52df85aa235646a88d7101d4b761de92db8be2075211dc40b04754b662ea92baa5af1b1c8da52d390ae235c43151c1a3820b52403d2d3100d4b5608a8158a5470eec95188d2a5a7235c47251eba3d616e295ec13b25794b460f892cf8d2608ea966c7af0c254b2e375927ca58f110496352c9880e10b2963c5d10ba611aa30ac3a30865184e30a85a50c254b1647688358776211441a52c3868e4b064738823919a208a95fc4410cd611ac2ec856303914af62ec81c8a57717c430648bf91a222fa95cc1f30516009295bc33b04594ad600b864491871e7c37a4201805a0802457c8af11854ace0268154a56307c43478644a55f1bec3e6420183ce1244120805904024ab604087f18fe223443e74dff8df622a26cbcdff0606365a955c5532553236443ac8cd10e94a9e0218468a54b19143c1871f0b714a8e471882c840b079c90a8204a5430fec20b47c191aa1f0494fc8950bfd4a761ed8788a53717043c344518872114294cc8cf10a13f9e7df8fe704863f3a94bc33b17f94a560f38200a5270f843c4471b8f061c6c2dc52918606193c01b8202a51f0dfc3fd88cf104d4a3608a8154a51713042df84d8a51317dc20787a4a397102c8e55281a50217fa943c5d708ae13d23a4c4090f021d243d587a2a4bb0fec92e528587ca1b3c3c652838c024a0620d927b9136227442044e18bde49ea26dc4db0b2e138293fc5bd0bf549f62e586c5236949ee3c087ad24f310243d244358b4a07520aec5250dce45ba0abc157001a0572133c1ef008219b41908267043110ce21a83bd08651ee602684648f6f001c3dc87b6a4ef1ad4263448580e6121293ac60124e71e64938d1af11251f7646687dc890b110c2c38691090949be330846284b3198c12c86a8a4db193c100526b8816074a934c55b0abe16e2933c1f10d12097411b52658bae13e2931c7370ef54986175835ea4bf01340ac525d87b6106a92dd2491051496646788a8a4af04540be525587ae467a3d3c7810f4d20ae457882aa4a70acc36c52518a7e16e2927c4a1248d13be33384ef08d549366c585b8a49719bc0278466909b2244426524991a21fc2923c68724891fe608b83d08f7f1efc3fc447f888611fa922c443090148fe221923ea37f179437385150f32219e8df8866a487207c46952418f0208ec34786930f4d48fe34a8480a47b1a4c11c523b83e208ea91cc52d0c1948de2ea9196a46b0fcc20f486190c2238c4495233829a04ec0125231826e051c012441f8bb2107a917c5d70acd48b62218484a4574874300522983e21a5411d47d991961f62575c3a3074a2baa913c805103f238c43047c98f92207a424c8d11091489634a8238a447224c43dc8e310f548863f088948f8b1f14433521f91ae201a90ed1b11129220e43d88e311a521fe44e88828f871f0c43f521b9046233443252198bb6485e1f681caa42b213444887f6a333176c8cc52138d621b5a908c8e10e15483e40e88cd11b14836314862b0de5482e3e388dca4131b9c90092078e1a238647088e3116148168f086c711b61c2c45ac7c5116947861f191e0a40746bc46952018bd61b9c3c951ff872e468a8fec0db039547ee0f981f507a147e62f583fd0dce47d68fa8418a3ef038c0ea51f5a3361e628cfc6e7233d474e1fc91d2a3e7476c20c51f190761f8646b87e0a3df476c20b51ed840e0fbc15e51eb823a074a40dc8d7103547a622284470b71479e29c857ca36746cc38751e582421c8c2b451e38d8e0a828f0c5cf23bf1b1c3c651dd835a173c0dc51dba36220ea3e5c3e50d8e1c2c45888b30f961f0443088d50f1a164c8d351d987e205040e451d78396071c1f88158a3ab0b541db8346a3a70b9c1a351d1871e06a28e7c5cf0f1547360a481aaa39705ac0e951c98cd611a28e3c7ef0df7233c3fd46f98df218cc37d51c59072105a8e1c8ed1143105c421c7c9108520563e488148f6b1ed44508626a38346ec3cc51bf916e23a28dec2d5237723a4408c8b710212036471880ca373045401251b78a7e15a28dac70b0f1a46ce45991b191ae23528d7c8e311c146b605982c2a3570efc1af51a991c223a43e587c511a6219c3c691a78b2e144a8d2c39523470fa421651a187de0afa8cfc3fd0bd61e648cec41b233723844718838a333037c8cbc3f303951f1e3e387e6a32b14948c9c5e30c01107e0a181c8883b107c1d5841ca32306b42e183d903ba06e2302c6eb0e19180e30285930c05463e1b983f90839) (ReplayFast.packedGroup 6 0x112426b53f181a6072a9f7c2bd27db0a3436a53eb809a4bf29f4c63b0da9468e202838323454f9e0258212a7cb198c10a53e3842a084c3148009046d4f862ea81caa7bf01cc23f53dd880a0e2c21753db8cc6010410b48cd8952233292dd3a7060a496a8dcc06b23714de60369378a7b317d40e953d785024f563dd880f05a94f4e0379258a6af15449ab53d18f8a21b29e7c06d11c54f3633c869ca79720b440282a0a63f18d498f53c9905a234c3c453b18cde4ec2040c36501014ebe02593aea78f17d40ea471d8e3a0bd29e2c04b0cda0c9c10c53c390fa15e29e0c04908c94efe337804f08d54ef60559276a77720ec20c53b985220f429dbc6b70521020e01780828ce719cc34e53b58052015404053b384c20c8410c53b1809e11a2255c661095613b28e4c04d239113b602484eca75f09a433193ad863e0862927c075249d4e9e18293a6a75701cc92353a98cb61142252c687094908ae33d802904554e9e32c82028d73130c35c53a585d60d829d1c84f0faa02029d0c20324b7496c1bf52af8ee615aa115c2cd01024abc11544a5894a0cca9cfc6870d514e7634a8236a7370a9c1e847b38f661f5c05f405f80be0ce499a539990ea21ba9c8c03b09164e4410153978c5249129cac0d709ed059e0b3811ea727198c10b5391a49222ac974538f8e6e15aa9c6c66f04314e2e1f5842d27130f1c1615387a58a1e529c2c66f042d4e0e1588216a7030104109537fa492080a98dc06926354df620583d0a6f705041f884fd8bb6072227bc4f70b5213f29bcc68f24754dde2058360a6eb17fc40b8894a6e71a4c11b53718ac611aa9b7c6330da94db62038430a6d71cdc2b253698d064c329b3c40d07a14d961e081caa6c74b1c95d5361869e05f2428c05f10a14d7e346922ca6bb103c9adc5f703a94d6609e811ea6af195c229535580861984233535387da07229a8c2ed023d46fe8df9038a69f159c2d984f4a69b16bc306534b8be207428e4c56323914d26034847e919b01a446653478bee075a9a2c4c501614c8632e86a8a5ff1a3424147198efe1c643be52fd8cce119a97ac6830d521ea4906528f81820092945c52320ad49b620592daa48317541f881caa3fb1ea430951e38baa071a8e9c5ef0f52174c30851bfa07a091c81548e38d1e08da46bc76f0865233e34a8482919b1a1c24148cb8b8617fa45bc05925f9229e24992fe914b0164947489d8a4a46fa44dc1f1248122461f291e289db1104276488f80b24c8230bc05f0c2d22360f3926c9117064c97a48898a3a4a2a0dcc1ad0371221e2ed91fc83ff079c0ff420383ce080a0ddc1ad037506f60d681bc836f06b40db445588721152422c36b23a511de21d8476845707a411547e9908a1fa2417c89d105d21a644e889a90bb22744344837913a21723eac8370fa9200e44888028f7b22443de485b916e216a429c8b710a5200645b8800903b233440e47ff919a1ffa40bc8d7102d1eee46b87ba90af235c42b483191c620c2410c8e310410a2646582888a7b233c29e42e9919e0ba23d9c8cf0f65189e4538626910b229431345a3911e168a437c8890b4521b644585a2906322142d1482f911a168a40bc8870b4514f6436853c900721bc29e43bb90620eea3ddc82f07750ba640b82e88513200c14440078f76001a3d9c7b3000d1ef63de8006a6130184984433388860cca11dc1f104754b8e0f792e2a4ef111493b5291849a4a423dcc4410f7110d62038434a4f31e0493c44ef888213ba937c44124dd09663448258852307cc14847a18f021e823d1c7810f451e963c087a4846f07c411b423583e208d2263c445098d086e0f7821a843307bc10c421583de085210bc1ef042d08ce0f8823288cb1104232446b888211aa35cc7850d71120e221848285eb07d417a4547888e151a109c1ef0425473e1f391ce88cf110423344638882118a1adc07106b54cae348932aa68701b493352898f024a22914c0752451492e220924a89db13b4233534187960f1c1af533f804a18dc11b533d8a7e162299dc16300490b1e08a82c69bff17e43d842c781d60092116c67903d237fc11642c185820f0416353398946491293ac069245920ce2d183bb1066223292cc68d24891fee33b87fb24b24ba23f3c7e7077620ce44e8832918f1a3c3794851848e231a3fdc1e908761fec428822d08ee0cd42b8817ca47b179493a4dff9bfe1a721adc1f106b648f2064c5db019121ce46b8872a66f47c420a47d3915a22443e98084a5c304642dc45618ac24b82229c43908a54cd60f4822c918f07a433c88c6a59f01c40f8835b259d4cce05585b8a663155443988d7112a17ea997c6b30b714cb635886d48b0316142c0532b888601cc2c38482a653175c2b453278d0e1206221806909014c9634186a8a64709bc354532183220c1c947c24506764a3c04347db919e1f6a416c8e3105a0eea98fc63b0ded4c7620381cea637110c34384a9090123460f888d08adf0664050456b8ad6169c2b7531987d60af298bc7590b1d11a62208468a62b17640e353138c561bda988c5b30b5e162230dc3ed0389185e30d8617118f0ce4116408783d2021a2c0c5810b7108e60f882388e8f1d1c45e88cf118d4ade0f48059010f19fc95b4085810a0004043530f887200bc229530d8d621bda92bc19b24ad4c2e059810aa613)) (q (ReplayFast.packedGroup 6 0x10343d155b1829e56be39b8568a46f0fcc91b55ad81a653baad5c0d52a3d56a63a98360ab4f178446555a58a4a56826bdcd7b0b710cfe8d787990f2a167c19f882cab47103c0ea54878bee103c3d3839302d6521c9a355a183be180aacfc2df086156762ff92710f2d566e1fe9438ab3317dc20787a28b4713042e285a286bb05ac205835ca83b0fbca0e832aab2f0fbc1ce8207283a512aacac5cf037551ee026856128f5564e2ed81caa68f103c9a354eb8082098ca75434b82f64de21a4c34b07620d22ac8c695245a17d411dc23b03a5563e2f385392a5b54b42bd558d805a193c453471d822e1c729b8c04d26e1562e2579326ab1300ec32d8452ab0f019408a819902f9561634686f2ab070c2c101558188ae12f2abfc4eb0da955ee32d957aaafb035c36a557b807655ea94ac03b0cb64a5295ac019256955ee2289215252955e63268450aaef127cabb522ba4561e32abbc4eb249555d634686f68577011c15d5573809e53aa15dc6690576085a9cfc65d273d55c634586f6a9d70acca75556f8cc6099435447d18fb21f42ab6d1c725294ab69569294aad701c41a88232a7674ecc10c831f0ad155a62e783e70f194e7603a939caacf1a3498655558ea21622256c667008612b4aaa55658d124c82ab1c09b0d5154a60979528aac30e6c139555fa4f64652aaec6830de5556e3e7807caab3013497855578882110c25c555589d6119aaa9c6330db92fae19d8bea8fe31fc403e4205840a11429d1d3a308a15546344823686430c8410a554f817a06ea9fcc51d0b7e02f40dd93f92a71553633386650ac9552e2e091f30f1955262fa875902f61632aa3c3f90686551620c8823904620f2aa1c7850d6a16e2aa0c5d9015e02a42dc83c3039554fe2e19422aa7b05d40bc8024aa77110422284f2aa7316fca565537881617d40bd81d2aa6b17842f28d38aa6712f425a8687245954c6205816b039d54be2fa816d03a154b6287952b8f8a22028a1c5f502da074a896c4030de24702152c40b02ee073a14fc2a5075a0a7a767d12d1d9e12348a155298b8e1cac3c792a90aad549e35984c68aaf14e42ab552582820cbaa91c3d72981483e747905d049240ca189d20f062554863a885f30f45547e0a19314a9df0fc4a7752858b7e50d4942551d81660412a8dc539106151e6a3c878caa33050c2b355178cc6086aa8ac6c92a27147ca5455118baa4762a87c8e70f2d543637882d4aa17466c3cb550981aa071aa83c4090f5a540a11ac693046954162a2811ea9930e94a64550387d20e5c217550180da08caa7fc2810d9202f415054fd850253ee10f82d0a947528c46c54f98bde183aa7bc2f9105953d645a870ea9e70c0c83054f18dc249f28d4c6e7235153be0a081c4a9db1b14908c529242153ae3348216a9d3173c36394c70f19539e16a93fb0a25511e0909446a9cb0f8ca02872b0fd2237ca5e54e38b961e329e5c28127951c7e38f8546a9c302f4a5654dfa5821e6aa6ec82d100a0a72a6dc399085d53660388232a7ff0e8c9ff54d7a08e4394a6ac6690429534e0fc8281285d0bf617e81bc861f483c18754078ba2501aa68c3ed299f04840e254cd91a646bca65c40128ad53261f6842ea98f0a0446988db101a202445a82d1053a53161218708a987202c3e381bca433035490c54c185020a82a5fc2e703f20c3aa5ec6cf0b961e3aa5dc6c7295152e62f787a90c1d52de2e59284a96b2374a59c869296314942fd54af82421552a56c4c109b952ae28f870ea9530ff437394a78bd64842a52d49f11a5528e43a8556a943105c41c949fa35e515aa4ec7bd1109526e39191cea9330ff43cb549786ee4a82a2bc5eb28ad52564758869292714742fd549187c21cac3c5548f90fe15f2a46c46d0b11522e29885d30c19520e0679482a9130ddc20b5487a79e0d8aa42c2070651520e0618024a9030b741038272a8ff0bac196547d8b5e13e2a3dc66708d151e641788dc90f347bc3c547c986221f2443c547785ce5192a3ac41728e7476c3c654718dce4842a37c6c5098251b63c6946ba7ea135aa34c34725821e5aa33c4c109ad51963959420a46f175491b54638d8a135a91bd23703920114063813300495186173942187c250843c5545f8d1e08d2a2ac3f328a951762f7860ca8b7150c08f5459848241baa2bc6e70f3151562ea93f0a8a70e9421651b3a3661e1aa28c3e70b9e513e35d878ca89b0504196544b840e0caaa24c53f0b15511e391832ca88b087c1a2544381a60712a20c4c10a2550fe9a684f8a87b0484197543b82920cb2a1cc6e924214fa631693e8a86f0e9421951a9a3521e62412c811104950d646e943390d217ea908d2110f311016202838d085950c62f891caa85f1b1c8f0942da5da0a721ddc2e7043e0eec40882d0a8231d041739410a85710141c6842ea853219c28654278bd61304a0f54258de21e62a11c12b037150869078310a83f1e644338512a83b0f2c15f541b88121eb42185419829e0722a0bc83711d5505641788eaa82721d42a95411a58a1e6aa07c5eb08de1d0429c8578a81b1d043cb540b8f5e500aa04c2e71059501e2f6860ea80b0f742e280bd026206f2a01c5d10c1d50061d093ff85c210ca30ac2e10f5e18529fed20d26494fee40a886aa7f3216c3f2487f90fe23aa9fbc69109014fd641b88dca7e7) (q (ReplayFast.packedGroup 6 0x5a72548ca91152a0092b8dc5e90e82503429c8161291d053e39b85d9029d5c66194866d06595c5e205835eae2b01cc0be5713aa6e33fa9bec2eb26f95c4619583d103ee09fc14e414f829e46dab87d38509f55c3619586692c555c2e2d084d6ae1317a428c95c6ae0f00fc0aa56efadde1e3219fc403101a0cfab82c3fd08355c0e114822729395c063d595e0adff1a2491d56fd8bce207c43d85130b4215f2b7dc4090f56540ab7cd1db08355bde8ed91cead370bacb4d550d88065432b7ac6eb0f955bce20381d4ade3175c27956ef8b261e62b76c5f502f6075ab75c3ff08063472b74c33710591f963f2880911215b36126906e9d371fa4b664e9780da0d82742ce971d0a093474d56e582be0652a53c6e9294d5b862fb91e8ad1f1a0cb47566d8b925b92a2cd66d184540f6b70903d28b23aaab70d6e10492093c815541f8bd6507ab73c5c907b25b9609681b8adc73ac483c8241208d5b8674382431d295b7e0968556adbb18dc31e86f2adb7101c21756d9802608cab6bc3e723b90a26391832a800f0a2400356d5843e3f72b69d2892da31dacafe56cf8dce409a763c48b1d8d5a2e1f3968aad7b02ccb5e56cd91be1e3ab65c1d300d60752b64c3ef029603640e256c791a65b168d7940c9e3b3f3c78e82cd1fd55a3e34287a6a70f0cdc9c34ea1ad1e3a82036c69300da08dab61c5470b715b06b60824b048a3ef2b60ce73047e39c218bc31707a14e1e1ff833b05924e1ab5fd0831d42092c81b56bd8f8e5652b5dc18b1dc15ae617596b78ea60d7ab39c7b12ce55ad63538278ad671b1469656b18ede09e2b3fd67f2d5f01940be56ad84225072b55c06704715aa616d91a4ad4f101c8d256a5a1a65a8e86786ff21a15a86498837d13455a7e06c82bcad3b1d64b4dc17b06c15a660af81d2abf31764afc569788365a5641c91af28495a4e2e584d30f195a460048232ad1f3a4c1218ee4ad1b0f648cf568ba3ba473caf7c1212bdd5a26a9b8b4cad0f0b3c1db8342ad0b59fc0be5683ad060df41b98c00ad072ca41b88ae8913717dc207889aad0320ec92e567f85da045419451d58bee4a24acc81d303aa1b8439d815f01c64752b3ec0e305a959ee1ed878aacf31d7c3d3567787b20f5c5ba56758bd25712b39c6f9204d06960b681a4ace31cdc0a4832eacdf02cc162566d997e087c68b566b878e0b12b34c0e3059d599e370873b2bf950962f59424accb169c2d984faacc707d4b10566186e228e2b2fd20b2b2951f62d2947cacbb0f6c8cf56378f0a58da39ac3ef04221cd4195433f867e0b4299dc1692675596e36382810539073606f81ccabc7103caf1565982c6516ab2bc20704e959562e7878caca746c43c6564f8b9e0f9cb2781b8aca3087c8394f219e425404833564fa416473ab26c8090fc9592e42e8840ac9301c411b56478bee472ab22c5dd0b71590e421925cac8304e40a58024ac7f47c420d56098bae5822b1ed53d03a558ee0be81d2a6b74b3c0d4489b913601b49ad53938d4e4e4ab1cc629262558de14683d0ac6b087c1b89066ac670f2c1e0832aac6304d4012562f83a647ac0be562d8b8e1e32b15c32b065a012c10b562987f2106ab13c9d113aa1912b12c6c718e1588e2e585cf178158861768024ac3f28f41b889a2ac3b08fcabd55db8bae115caed8564839b176c0e655ef8e460cc23aec75d2bdd586e09c8024ac3349d40048043245a12ea806d00d20ae090c7e94047808e4e4ab09c3fb2c25585e8f8841cac2b09fc162561387f2326aae7d5cf06614e6e1e891fb051a191218ac3ef062a4e6ab08c01b02f9583e3629024a4eb12f493a84b29d5b3ab4838960d80ce08cab05c3b705a1582622b84f2ac0f5664b02d5712511580e10782c0ac0322f439655ff8dc257f62fb840f0f4d57ee3638fe8a3bf171c8ef55f9829e0732afbc31f058157d68d895f387b6538aaf8c315058957be3ad8644ab6f1764adb46b9851a1ae2af6c3f923e557ae4218418abd3473c09087230ad5579e8e39334abcb1bac38555e381c64d6aaf0c7532b31577e4049522abbb0da420e5383808e4e0aa0cc3f12831576e2d984f2a9c71b14a7155d9829215aaaebc4570ad55756353877eaba70df420e55d18d8e4092ae7c3cb05891d5e36390e48e9b1d343ab8644ab9b20dc405537785d64ddaae5c3f103915726103827cab8f100ca1c542f87ce50baaa5c3db2a954fe61f193f8a723196c9c8422b80ba08aa064c00b019157162019424ab631764ad8559f880e567aac8c5e123cd01d603a9590ab071964ac1552987c254a2a9cc51d2a7154fe0ed953ea89b0fc4a26542387be508aa25c3ef28954d8608d9360900710fc401453d887e14f2174c1ed05d10a260f58288aa9f0f8caa7540d88025032acac3e72b294ea601d93a8aacb0974ab243218cda0c82a48c5c729214d5e01c9356a97b0f94a5e53f187e64fc2a0cc5d92831570e20392daa52747bc949471d87da107a18cc3190e394dc63359370a70b013c9c253db84d64f6a9aac4af26a9233e03a88cea5c7013c97155c1880e450aadfc5bf2b7b14a4300554f8b9a553aaddc5f10c1d56e62e6841923e2553aa38c5e50a4a51c2adbc1c9039602a4919544787ce173c3f091b10372511c8e755b58b8e04b41f381b8a81b17a4a0641b789e613dc2d980b30ada04840db55b38bde) (ReplayFast.packedGroup 6 0x606c76b4ea59d563a942458ea6b06318a4241582f8b6616a42b457f3afe623aac16c3c5077a0caac15c141035560a693d841c9deb135477a42bf83de0afac13c3fd247957e61f895f8b04b135453653598a864d62c11c4992255608606e906f09ed607e1ec81bab0336064898848d228d0afe0f982beb03b6064761981b89163b22c0cc49309324492c0bc5bf0b7a34a2b82c3db2e09059e2a281668f73492c23187b90cd60cbac0ad80908c9604e105804d065d60461fe96f8b01f170c2df85bd177941be027906eb01b16fc2de8a86ab730f8cadc580bac660b12acec5e52b3960261f8814b00920712c03c39f035560161f89663065a0cac0f796408d2707bc0f8827884771a4c967823aa12307bc848580388ce003c32240d181a200929acc2ed26b16006318863f0db9059e1768166aaa718a4aa957ff827a0092bfed5fd081e4cac0e9539b87de4e6ab18c3bd0f4d4d9e0229630a12307c4139507da282456c2498ecca097199c23142f3881a1d6c179502d828a0142746c78105d64d9a744c5e10bfd3a16746902d1d12090c1278e84a05b3a3412882471d093a26744824920593a36746904b047e092c742504ba0fa090475c4e8da09640c41228e8ca0b341648488243049e3a62848ce8b049240ba82cd0591dae0904848506f87de012402695ce9d2b5ff4833906f04a23a52bfed7fd1d56091c75157fd8492091485357fb86d206a2bfcc16d0b155fde1f89621a3f658841e857f580d20422bf9c8690c015fc68ed841cafdf0b3486956f987b65be4b3d5561840e5582ac9c0d52b253c0e781829b20755fb683683391f5151161ff9444afd7169c08f57e98bc215e2b08c0132c215f9e2ec93f0afcb0054004815aae871cbcba157e3a982201cae257e18dd253f2a74c6e907c653a2befd38529aa5f7697984f6acab48c40d5429f8d9202f414f54df87ce1f848d895952caa02cca6f42a985524db2bedd5c52fb3480ca7157d785ce5eaabead2f327ce0712be9c5d903955f461ab83d0ae8b5d146008bf706d63032b4fc2092d3d5f3e2ec8566af9b0364be4c13f03895b6e20795e12a4205f21abc3572f9121161fc8844855356641f696db081e17dc0e983532d964d7494487812f920f4405682a9038a548492b4e6b8e5604c473557cb8436012c0d557c982361c8639082f4ae431bac87452c188021d04b9092c128895f1e1d381a8af8b0f5ca5057c381c654c2be0c3fd07b65282b4ad695082d036e2ed813f01b5535e0fc94d6af7f470ca0657bd87b60daca4897bba3b64a828ddd1bb05a55ee639b943aa8230a04a08563d8bea58f20e6c3f303995ede2009720a7930f7414a830505f24f2233dc6790cf61c22bdac04b0579036e06d81c6af6732341b58c9aaf6320e4bd7d1af2e7d5eb61ed878ca54b1a449524557825e155abd5c28107ba1eea9b6c3ed26d91e3e1f0878eaf53002c00d8158af4f46c4a7157a5a3625e8e3c497a1a43e1eec17f829caf3b1b1c1f291b12f3a5e7e2cc878caf3b0a041f2921f0f760be4b2d5625a41a4cb2b0bc6c52c49208e1bc961728450d1617383f92e5e208c1a2574f9f824776ba791dc908b0dac422579b8336074abccc6690da95e5e1c88fdeaf2b118402857938ea24c02bc8c26f03515e3e3a987a6af1b0dbc1a354df8d760b02a04c3ff28110bce179835ea3eb0ff48fa434d8802537c1a6554785ce551abc5c5670ad21ccc233554786d6551abc4c6390c7e1bcabc3c72b0b8e04bca10430d86de0c32ac0c6a72b015e161ec841aae4317a4b905783aa6e34da443d1dd239e0484443578187c2538abbfd74d24165242bbec5f526015dee39195d4aeeb0f9cbba577986f24cdca1157778412025413e577591ca23b4af5d5452bd55dce0f781f104e95dc6374976f8df243a2babc3e1233d5a06aa2968085cb0edc1729756a8a7101ca29576d8dce1bac663576b84120374160576982c24b0abb3c26f0ef55d961c8835eacf31034b3c57638d0e1912b76c40b2dd95d868cf8cc6acfb2044b3e575f881a1d4cbaec7ab0f45221e39191b68fc7221c3f1575b85020fec16787bb043a0b941ae554587ce55122a0c5430a820bd2bacc0ad07a150461ff86e90bd25042babc35f043a0b42961c4010e824b0ca0654878ea6521a74bd53102d63a5c1ae42d7857a19a416b57558cc6086216bc04104310b4e16b83b305a55d4e35d82c304fe1eeaba8c66305815ca6b9485b3250d55163f091b123ba0c1c8e74845aa8a2112ba7c30b239d5d361ef85c9026206e2a32c5cf02625192ba5c7e110765cbaba4c03f02a55d1e3428760a71b013c9c65745ae8a33441bb8cfeae8b0db41b88cdcae871ccc3224e9b8b9e0f9c74d9594ae83111c2208564ae7f0ff4a2b573d82ee4d1ab9dc3d705415ce60048154ae6f0cb4025832aae6b175c27d85b30ad95cce3738ac2ae335c640208328ad075a0c67f8b3506ea3032b98c6db20495cbe1fc8414a87b1c8ca1e572d8cc6197c197572b8a7e5ca622b922eae4f199436b5725a5da1e22b8cc3292e32085a151d2ed05455c8e33486d6ae431d043cd571f8a7e175c22b8564a76f18cc36b525182ee05cc0124e7b8bae46da739c5d724a139c673d8e73048639c2056c0ad276d5c7610f8f52ac370f5c20d48878fba0652064d41907e2176c9bd88870192586cae5569d8816)))) (q (q (ReplayFast.packedGroup 6 0xdfa02fc829104e22fc37d805e9833130c2b047f3804e013460c925a8f9f1da471f407d895639d43b4807d04de3c1403e8e7504d609bc3b487cf0066411a3e7c07d26aa13242568e7504de1da43b286e5047a1f3c87593a70fe61f64872829b01ee02fc0528f268f9f39d4135826f0ed2411a03ed0f70ed212ac7898e751d263f0484a87690eca460473a86e500b200a411e807d005208f43e79249274e416c13290d8a1ef1da47704fd1814a02fa749c7691d261b927e0c25d21b13a4e7708193203d39d624382030d0a1aa26a5cee122a212448b24c199dc206447c44c15ad7e091411f8e92980b0c0c1828f9c94e73b84246913a94e3035427b4a499342598452f4a45931626341b58984919b099402346a385624e1230ec02900fd011e1588046844b12c4991405f8e5a187402f420380ce0894101876922a1080e3b486610406019c89d848921b204048b240678cc21da489d87691dc21da43b686a30406444c03386a50cc61d94017848d20b648548c0925b066a5fca372c76d0ed2444a340c46f1d91182e7e08fd1048239d2112c6a3264d081620781d28407080c35286610cba198c35186470eda1d9434287690d2e182c5228a49044a2fbc10283711995089652487690d0a1d943b686a30cc6197433086a504061a5c3058a4507b6191c39d868106ee089487b9121223a41441fe84390e4e1b1435e81e729124ea441c8847235e1ed437287948d032ff41b590f7223a414436286c72af5089652487690d0a1d943b686a30cc6197433086a504061a5c3058a450c8e0ddc87b9121223a414421c87270d8a1af40f393a9108e1ed411a9083044a1a042b88d4a8d0309043408ebf119a4402524c7690d0a1d943b686a30cc6197433086a504061a5c3058a450c8e1cec3a98a4914e230641bb911294e31a5c39d87690eca1db432386a30cc6197433086a50d0a080c3058a450eb21d4c52483db07fa301460a8a7114e60ddca4490f72242447482888390e4e1b1435e91af27521e5442393058dca1ed2602c7690d0a1d943b686a30cc6197433086a504061a5c3058a4507fa1cec323875314920f6c2f4949911ca23ac47691b110d2210ca4894e32912304c6089109260a175cb788c170aca1464ad085ad23962b8a524cce717de08141be8b15286233942929208948b335460287530c56191c5228d27241a1b9c8328305231929166938a49148a43dc890911d20a21c9c36286bd2752211c3da86e50de6447a602cc0519aa33dc1b691128c17182cb19917d0d8a1b1c68f8c5716430fbc06b82c48c170bdc323873b0c160814b02984b06fa2c843ac875305d62ce459e873506560ff42f48af507e21e5c3638ad130a723948d89568b0971cec5718bfd0eb21d4c1758c1518320caca8583f103b22d6ab02c37106e62b8a102d0f7223a414436286c700760812305c32f024260b4315862d2a4a182c19a91432c0a1d82b1fd19103ba58fa305c60b309645f4363985316da2e741758734b0a717048c881dd30a31f84c27c8952329352ec2787590ea6352ac27cd070ea2342ac25cd0905d645f439a86c718d1182e39d984b0eb21d44685917d0d8a340c30585192411612e315984b0bde55c43d2584b8c5a612aa85c3fd0bd2542cb82584d8ba652e2bf9d151265623447db833921295f4e2eb84faae735fcca4c53738ba215928b8c3ed2fa544262d985a90ac940ce8198e8f1d7608fc74e5033a212092c1229032a2134134120907e97a7175c2b285b32de203fc27d484d8bae1592415d05722e20c1488447f7820210ca101c20300cf1da4331876d2226416c11f909500ce092c77040678d4a019c9b94455802a5ce2101c7690eca1db435186630cba19843528bd30c8e080a1c0c0d705be0b02101c4c92276460422a854922761cac2a8911320b61324208803b04061fd43fb882b109a4ea41c0817f1f124854770803f0142005490c8154a42b12340c5915126563eda22ad05b2302444c01d93a7242a11525e9d84922fa416c8c091130d8e0c145e98bf105be5072c25d4310ec16126362917cb08f1bac8bb53058ba2611a305c5d3260a182ac23c5650b5a183ab1ec4072c794a4e1ea86c7252561162e891b6ab9f0fbc10395ceabe30fbc1e595f0aa9b173c2fd921d239d002e0058009012e5952997d54d0daa1e14997576985ce5da2a1dc2eb070e50eac21c3db0d8e51ccb0d5841916a2262a50c3fd294160fe93d8602b07b0dac20b54a38d0e11f2962c281258a571285bd4910e56528a859d0b70932124c859583b90861072b5cc3892d7157561d395d4aa331764a8c558d849e5632b2cc1372cb1588e2e09622a84b100ca1255838ba256ea01bc0372b05567e1f5959eaa7f0f7ca9f47fb80c21fea1ddc3ff077551e61ed9478858f01ac163522b8b8248aac1cd06d0492433ab56c401192143ee1ec90fa8cbf197cb565837a3e24972939c5e524e617fabffc73708b65ffc2b457ef87fa0fec1fc8c9cace33b0c24a8ed69e473c8cbf7906ca62f0f8c0dd417182e24c5ab29c3db2ca54cfe1cf9670a35b07c499f50fba66e06ea0b3c13502cd430690594b69d6b511caca83cb23591a5634a864486b70d6c2c44eb39d66122c75a50b7a16e123486050f3a1e6123487d5835a0de1192c19c78d23620ff4c0dc83b082d3a9ec0c8ea69d570f649414ea79d86) (q (ReplayFast.packedGroup 6 0x36644538d7d1ac2016c73a80811159229e01582bb1bf639046b888a71b6136660158d8f8b620f2403e81d29b130d9423684b29ad300ac9e2836508da083445e831f0cd235a47254d8380560d942798997041a304423687850f0607bc25986630fa535a62598d6398261cac5f74d5f8a0e20c21b2c3650f021be471b48c786be091494b47fb8ff635c245ec04b275922de720924f1bcd229e128802f0326229a1b2c3651c621bfc71a924f1bc90d9633188b70a5e0d9434f87810f0a1bcc71b81ef0f06191437388bc9183091495b48bd8f022a743628e34916f00ac3319325212a03e46f6820d0f0222a637596608ff7493c6b1469da7b60f3c1e1869c8fa71a7c32243658f0a1b52106c7d3041a3edc342868900564e3417b848727620d943fd93af1c7635b4452cdad1bf237440c988a4841b0d941069180808f00ac2db85ab249e011c27d44f3805616dc2d584f5057613ca3fdc5ab0b6a56ba3e9c7d306ca083490a8e168fa708341b28d6d092638523e7c0f903a91a7607e810105851a562be924a8cef14046c5436586ca379223bce151c62123c7894365841a121c2db85ab29d6040407d84f92496382470a84891c49083624385b70b560d9410684770c9619dca75810101f613e492591648cef121c10684770056010403480a108860f3c2db81ef0cee03f407b80b1004a1a540b393488d2b00ac1e783c30426086433482c28cef0d946ee848706ca083423b864b1f6e1a347de464b8106382c9258de7020215f2324c0831bcd15f601585b70b5655cc35184f8841b083419344f18e5a001645e88c10f6a1f6400280be841b0d9424d84f11f6e1a3471b866f00561bfc10695731c6913c6ac58e0f0dfe38349278ddc88ef0d946b28fb70d1a35cc24380831ade1c0c6b48fb70d1a35cc01593850cde020c6b783cf078655dc276925b05850d96193849903de0d9424a84770f061e1422186450d1a35cc92d8d6288ef444c7124365864e1264243939700d235b2193ce31010707bc331808285631e143c184430d29098e69c86f11949095e3c28781118d08363c28de92afe378a042c7031bd900ae01582571bc900ae01582611bc900ae042802b1c61021635081ef0cc6020c13280850f0a1e0c7db86451bc216c41e48781079a16d4704848d0f9e0d7c6f986a7150228a43a0858914e9021601582631ade09946b140838f0a1e0c221976280575afc01582630d2e09ec6fc90eb02be08f4041843b0cee016c2498085005e193473a88a7115622a4456819310921bec94c930f08a211dc2e285390982179c106886f0f8615f495b8d9e841b06bc0d88d5f03d21ef2042c4930cee083424988ad06ca36940c98084810700ac0418e08841b4a9c9278e0c810737e4875823d0c9a12641938083109222ac34e93cd1f1212146ed4083847a1264326808306ca22b49e68dd0810708f46fc82b1093208340418dd926ae363a041c0592dba020a106c64d09324c3c2a4823d21d637e419381ef009604546e88059010605fc0c98159041a36a43c285b70b6216ac22192a51c750c9e24c864d0cea1a7445486fb256e3742158c4990c9a08f43c1866d056219d434e88ab115222b442486fb06ca4c3c95b85490e720c9c6c7819101090ac633684990c9a1e142db87830b6216ac0f78e150886191495286710d3a22ac456884906ca4c3c1588549064e1ce2158cddb1b3201640c88082805737e4131869704f65aecb5f84f121d600ac08a823d1ba20ac43e986490c96493c72547d38052124c9e688a7115a05fc1b287fb276a01ac6c444f18056158cbae42b19bf2098c34b827b2d7e0ac43e981931b590ac67db86490c96360c72582b109e2554a3e9c23d2d765afc6e884930fa64f32015cdd12dba124c7db8671047a1e0445b802b1b2522de45388b70c921bac37c924f1c915d76236866f009e1a5c131846b27625c8e29784baadbb06446c956bf84c635b2b5dc2630d2e09ec927932388924c8c37f8e34acc31b9c65956058f025b72ad0c4d508a1493e3c2924eab171e14993c7812b094c8e70a8e091c6e1a347db525b8f0a1bfc6b8924f85665c8a041c4990105485671884931ad946066b68e15091a38228b2ce09092a3892890c7550b11444e2d883c921ed440670a848b1c1143de07b81d4894f129c19950eb8b620f240e950958b620f240ea4fc18de237b2131c2631bc93ef66f687031bc53ede3c2878303de110433786449f1319dc33c8dce9e2738d42568e249d2714a4362922a9ceb193424592e89a9739c412782491f79306609687e32cd929ce1fd841b075a0b52465c6e9247922fe1f286c7245520a642088691195209e09681db2dae4884ad347f388125d7230bc5f1080e074a2b7c3ef2c6e1bda03ec065007e15ba02fc76900be39d403e825d21291616539915080fb1da486c405f8ed21d943728e7500be08f42438685227646041bf8a731dc24544017921526563edc19c90d924b655bc82d405f9cea1da403e805f212a097c9278d4a80bf1da403e805f1a9639d41bfc26f21b1017e3b487650f9e46043f9848726563edc73a823d0dca080c342958b1dc2416c0c581ef2762492c2a4805f060e3e2423e84410e96161460c864480bf0ce41bf882700be1bec30b47f38dca1da4243932b1f6e0ce473a823d04060c1432c958b0fe611a42a4805f2d76) (ReplayFast.packedGroup 6 0x237cab491e10d764e54b13469d8a3211042218695813612d2339c44d088219cc33bc4d3200119ce2208ef28cdb0f9c3f091b12d265652324c51d124512be3f091b12bd25b5a229c453095e29ba226c4d1099e113227fd20b2ad112be22184411ffe401c27f88950fc246c425795952ad2175cc1244ff8c9229ec2e7860309fe17fa229c64914f6173c0d984410a923ffc6d68653112a180c2ff85190bbe114c2ee91e88ca71f848d896d70aa2473a324c6490ba6192e536863d0c5e1b5436290168c9318f431b94b915021bcc3738db50afb17c48f4455f8882111c2e8855f0ace15b639181212c9d157e220844726e5156e3f485a289e71e042f791e8895f110422387e123625b5c8e781210e4615b2229c4510ba6178c53d4451888a1104a9d84f50d76113e059844dacbe55a21b2c44120050c9e2228441088e175c2b296f109ea1c8c35d80b31d350aee097812b16bd0ac65f98b57025a2b7a133c05b005a4ab2106cf8503224432042d0b31d4902061f286c70b821e3203fc3ed2b6d011e80a900b091e401a01cc4eb0cca118c2af855b265e181c29a40358076114a015c3651c4a01fc015803500723edc3458691008e0204ab980848103113c70c40398072020403f8697064e00d20a4c3e723e655a201cc081007200d4337802b0b5616d4133820c810718343d840818a3200d49df857d1bc901fe01c803500fe12bc01580471c8255cc6f3407f8072020428c803500564e3402793b10d2a020c6f082b102920284031807f08a10ac61e183cd0e6e0cb2041c0352762492c01c802b0cde16d413382ba810300d422484a30c9500e60408039010619246f04083810200e46f080351f6e1a3404240818072011c01a802b2ae6386404193231c8100e60238519006a3edc015846d00721a54ab9844f0d0612ea01cc0351f6e1e0401c8de70df2021201cc6830071011e040844d008e01fc0158035270a1aec1e783c305620b0c27980ef08a113ce0158035270a1aec1e783c305620b0c27986531c3513ce0158035270a128c279465385621aec0158035270a0f3c1e182c3006a194c251850501de361a329c02b006a4e14279c0d7249511360158035270a1aec1e783c305620b0c0408fb701061a0c22680d726a9114628186768563020428c80351f6e1a5415884af01061a0c226cd670a0235ca158c0350a3215f49df802b0d461a549c68441079e16dc2d585b503de0ac425d80f5011a02c4bff43278056498c9c642b1806a14642be93bf00564e3433784410f0a16dc2d885ab03de4a941584081806a3edc38280810e02379c3418dec810301dc28c80351f6e1a54380832709761a3404043278d0638da15dc8bd26510ac693180350cde013c01585ab0b6a4eca106c8bd0ad1020638287011c8500e62808dec806b00e410680831bc2083401c8083006a146427987850f021cf470c87010101083601a8039041a385c19387051c31083610682b105760c9c3c293271c910c9e01a851909e6113215dc70300690ac610680350a3213cc720873d1bcd083671887050069011e3828d6e806b00e471280350d760ac4023820d222635ba106c0830d3a359a023c2b11c4a00e415d8e17008e1dd471040478072083434f80391bee198c01a87850f0607bc32283271bc2198c01c8e030056011c9c1899709aa35da193c02b03de1e0c3c286630c8a0044011801f256a00e412291ad1b9d0836106802b064e55bc6f043279bee0f241e686850d1238744638dce85770c9c158c2b100723852158c2b12b1638da158ce250dfe00d601c80351c32493c6f04081aaba386a01ac083116e1e143c09585006a493c71a403583de00d404082b10cd237a2040c5b10792372412490f70ff500d66ee80350c9a08343398dec806b083401588ab109237a415d8d75006a55e4264844c8073020401c807f8f021be201cc50106ca114401c84f30cda390c6f68663089a39242678653041a00ac9c18d81006a229c425884f0fb21f543e98d7300b601fc2818d8b2686375c1228dfd275e36540c68db48fa700ac33193831b0216dc2d885ab0b6a4f6c14980f51fa24932336c50106ca13cc22687051c9111461b284f30f0a19b4705866308a219b470583651c0a1e143c087012aba383a39ec7850cd2494a336c3651c0a00e401585010a06383c6c293cf1b9a09246b280f51bb9114636a8e0c80730d9401c84f30f0a1144bcc8e0c88a30d9401c8e0508a21c1470544518cc60d9401c8e050f0a1e0c0f787011c1e1a0cb02864480730d94279820d00561e143c181ef1ad200e43318081099e1f4c608408186ca389201ccd69010204841b284f3005616ac2da80390cda15b422887051c5a154445644519c4e39142678551183500e66b48653010200e41b284f30876083401587850f061e040f78d611c4e133c4cb89931842114435e8645108e1c0433886fb1c861ed4958868b1ba6391c39e93089ac335a43828d690ca60d94106802b1ae24e0c6bc8d61114d35c61b28de29ad30d94279844d1c69358642488ab1ce9020601585ab0b6a364c9e2856506ca020471247d3932e1f4a456c6c51835229e01a95a0889b1e14bcc40819b260d942798d83099e13442268080889f1404724444d8056198c22682bb270637a2226c6630f0a1b546bf408189a2133c015820d1ad23624609844d089e))) (q (ReplayFast.packedGroup 6 0x14cc53648f38be218f402386370de6018422284470b7223cc47bc533150123ce3738e368a5b011c31e86370de6018422284470ba614b454086e70be238dc2dc4047a5b2011a3ead16922aa140c7964047a576011c22184410faa12d4309863d0c5e174c36a809b0f5e23dc4798a5303b2248a47bc96311e71b1428f915c8fab184c3d787d4918f0c9c4ae48c18a6612ca3eac06114960f6c4f487fd15021ba43ea92bb0ba629b445bc51f109f1b14a5447fd8c7a18dc3d487d98dee4a223eac5190a6249f453646818e721dfa21bc6c50d8e27121bfc407278d09ae13586a884e31754307406180c21f6421b837f0d01021e0a1873880c31f6421b868104e2097c135826f0ffa08f4220876f0ed242d4852903b20da435486b803b00c21f54043468188821ff43408436909716940e447fd8886110489287d9086e1ff48a08495228e09bc85f47fd888610dc08090be8fb310dc22184410fb21a0489290bf228e040424a91408d031a0408090cf091642d23ecc4870c6e18bc35446818d0244ac245915a8d03123c2449130886f121c31b862f0886110421b98190d021aa2371d0b5091a42fa33ec02300221104223867d02b11ab62468f768d031104221843730321ab434084370886110487c848d21e11ab611e8441088610dcc0c84870c6e1ab424686e322721f6412e956f210a414c460802d0ffa49249d38993226d1f6621b86ad091a110485a46e3886e1104221805f30311ab62208443086e606402f8441088610dcc0c86ad13264532356c443229e10dc2209125005e18dcc0c8487047a42fc12e956f210e41543ea88c08d031dd42c2467d8aca17640a944378886110421b981d13263b5a32bc6c5152910de2218681086d11c616e9596886f22dc3ec84431d923b7432b88c70cfa2ad4551854b0dc6178c23887910fb22ad42de88f3109614642208443303a3b5c6b584370b0a017c93f87ab1dbe224c44a8a5d0e221d1441891b107b61ab43c646e3957618f431b884e8cfb18dc2218edd1d9222dc31e8447132e3b7c2c485f30de63b6c388867d0cae10dc37388f70dc61d124cbc4410886607402f8ed6918f18bc2208443303a3b5c31e84470f3a15942d286d51db2231c02f858893271dbc2c248c78d8a2a3a329c5f30ca522de2208ec2915b11bc13147d98882110c8c0884b0fb21612453cfff200e123473c484f8de61b9c76d484b888611044258ec31d921224766484b888611044258491092e4492425c443088244ac2469140908f026c25c47fb8f56567a3e9c6c522f51cf639d88c88afb1d8c2c444f38d8a3fa2023c3270c7a18bc02384f30ba6175436a89630d8a147c80744f3a576011e2be8047064e25742ea84f3150218f431b873d0fb21bccb67473d8afa011c193895d0baa13cc540863d0c6e1f4a2bec3270c7a18dc296873d12c61754279857d153a1f4e37986e71b691cf6296863d0c5e1b5436290251b621f62023c73d008e110c6d4848b0fa636ba023d01f0fb2110c3e980468fb3111422386070c1216e2193c73d064e1f4c3ec848b20291f6622190068fa7110c80387d3203d1f568e393a68fa71cf424684870c6e18bc02f876f0eea39e480d901d1fe619f4354823d04d6097c7e28fd50076018419d95e7274d1cf62208ffe8e0b1264763455f8c7a18dc31786412c4e12bc50d44ff89fe5b5a2a6c2eb07de521229ed0c12a9d141e38984538a7a5802226d25d14d10d962e7946b2ad10c9e229844d0a0e0c9c2af8365155206cc22180230022110425a809b126205540968f7c86cb141c2af832715520d9422983e70b9e06cc0d6863d0c5e008c00c8011003e14bc54885dd0daa1304a7186c511a623746d887c723d25b5c2ef854d1061157e2af84530ce714cc95d455f889a402c304901e864f157c19344af85ba081c1604327888212bc4598507089a114c1f385cf00460064008801f064e14bc54894e30d8a23743e396d7024215ac39b8a1b284624c404d95570d2e1c3a193c5070a92113431e862f0ce60c9c36a86c522b9194e22184472aa9141e22685cf2326194c2838453088222543f091b12b2a55a405986bb0a5e13da329c3650ca622543f091b12b2a1354ab44653889a173c8c94507889a173c32986010bbe141a329c3650882225432984af150d141e22184470c0217842f28a8f2aaa2a721b2c705089a0d9422985cf0882141c257889523261cf2283c50708a614bc382479d8bae5d02351c44308821a9c04f84b88a0f141c2268365036611042ee8e0923d1141e22685cf035a177c3e98601112622543f091b12dae473c351854f106218f431b8443088244ec8928507226a1e7437946a3888a11042ef844d0b9e16943e98601112a46c4ab486bb0fc2565405984fb095e1a8c54347d38e0a11341b2873d08a51a8e1f385cf1d26538c362859d28d50d9635183650882181c3048da523d11cf61f385cf00460064008801f0a5e51bc5484705889a1a8e2208ffc889b1134229467395520c9c54a445187fa1062226c5250a321a7422686730ba61142339c63d0c5e1b540d980230022157c0aa83e70ce61fa446f94e3150e248c34fc12d1e7d19ceaca80b30d3e56d433989228d3f19cc543444d8a3218f4317802300320044220801f12621a7c36a8a91089a1b14899469f8c7a18dc317864108820c9c55495b50fd2) (q (ReplayFast.packedGroup 6 0x3d8481f815303f2268c03086a314f51f961f592c90c970b7c1ca863d0c6e18bc00c80110882275410d864b016602f454a82e1134608dc36b86c709ee0404819464b93ea0a042e7839514360f7c10687e503790e564fa864b13460b841ca81b30c6e00648d1923b064e296404c956104e627540fb8281285d192e20383e90732231c21687ab13ea0b7c561840329d22752106c20d0c9625d2106c20d14ea290c090899f12622aa40978a1b07e213f454a80770c7a18bc00881c5016603ec06989d5042e1b744a883e5150e1c8ca5e88db101253044fa4a8793460cbc1c48a3d13ea087c7564a75841a0274537c06114f529664ba893103b2298c17096a69487048451b420d933e24c409084430882018453d84b5097214bc3258975146e2aa40978a1b041a18f431786d50cae3b6251bc441088e5f3a106c64b12ea018453d852f088e56c4554820d0c7a18bc22086d50cae45e42a89132841b267c49881210c7a18bc3b986d50cae0832325c99f12620484220864b025615ac39b8a1a92df0fa44b74a35881e450a517c5db2a11136ea7186c511b6216c26d4a2985d61034ad44a219d66124c24c90ee942b52dc4ea4a05874a06aa4cfc121088228142b5806114f6110c220899f0ee6211a502ca05155128361fc887987b621e2502c121133e0da41cf8393074a286c51e8a6307f227fe1f091ef292127161f0948923b652424d8c5f52ff1267e0308a7b1327026c0d54989a3e206e24b7c2eb07060cb24b4c46f2011254636789d49297178c49dc51d2509228e49d959f11fa228c4ba493b927624c40ec959f14c524ee0ee81db2b3e2462463c40729b5228e0ef89588d3b4884301464b955204b449844f3923a257453d81db064d113674182411fb905c606f8047089a298c2e081710882111c19389592a322964a4888dd10d24654531444d82e20bdc02386370c5e006400886410882111c1d2844d0d46086427989a3064e25d4a8c8aa90e721cac7fd8fcb047e08dc7ed44f382e2113435183a509e610243d594c9085e0fac317801105ee08641938fcd127607e449f44f38b8211340b883e109e6182c2f283270d3a180444a91b129221e2c4b487230f3a538c4b1460b864e25ea279c62f002205c417b844d0d4608641d286410882111ca8c873920363fcc1828fc4889b05c417b80610c5e1904226871d14de1ce4395901a889b0184463417180c205c4463806102e2281c9bd80610c9505c606f832702e20c9c1d2844d008e286c4e28974889b178c292844308821a5419383a50d4618dc3178019002213cc04d982b046e1132279c63d0c5e22fc297893f0daa258c16f84f2889b08644c481cdad82182a0b8c4cb140a47644ac40df839a0f6c02384450882113450d85c1064e05c44a58a150bc217fc44a91b10f1a1aec74986c7141a26c42ed80df09f51136226896f089a1a8c1ed8327114624ec1bb972f083225441fe8992889b011c0308441088e29ec193817112ba54642e0844d14de266e44a91b1292125be1ed81cd114625bc2e081710882111c351951913fe267c4cd85e10f831f04a4849ff86ee10724b7c04700c229ec50d86a313460ddcb978419147a0ff4a438ac2914707340238441088e20ec8d8896f1146286ca8c94911551228e4b7884110d220ec8d881cd02e2111c2e0967b0e46228c2ff85e11546524450a496f908221a40b88327008e25d44b789978b823a220e6c171064e011c4ff897512de17042f0899713fe0c9c030895d0d4624ec1ed81cd06e25cba4ffc39f07e205044e289ff0e4651341e281c9035653bc2d280ef03a927160238061138a29ea4ffc17107b601842e0967b11ba237c4348843039a5cbc1b8844d0d463a244cf444d9d1229d20e6c39f039a5c14175832700c218f431b8019003e11344ae8a8107e2050439e8e8d065208dc1038290889b1a8c208844c9327521c4bd444d8c6e006411b873d089a27ea39ec40d2d7107360b883db064e011c030862f002228a451e8951146e1a8c2e081410bc217fc44a91b12cf61c8ca928217039a3a4c517417187b60c9c221865302e21cf452183fd0836110c0b8844708822544a8c8a351076264c8d8949113fd1cf622181710ca60f6c19380610882111c543873d150225ec3519519134e2abc1b8972f107646c4a488a21034b0e7c0d24a8787b60c9c02380610882111c53d89750d465464b0f8aa92e5e20ec8d8949114360e7c4e2c09b30551cf6030873d138a0dac1b88a070d4626224e2c5e50b820f6cb978997908221a447bc5250c011cf62f285c10ca60f6c2088327008e0e7c39e967b0e4623dcb978839235e526439d87b10ef123de193839f00c20dc447b86a3034a257247bc39f034a24ea39ec44302e2194c03088d311be210c47b899306e21cf454086a3134d1cf68d784470bca1cf4a4c4993888605c41cf8951034b05040d248f7ae5e10641fe8a4291e71794a4c47fda4e217ea265c7fd099522e63b495fc8ffb011c53180611496110c22085db12b20c9c0ed89190a5e1a52265c7fd008e298c2dd863d0c5e110452986d50d8a44cc719917d0f62194c52e85e10bf6224c44a91b1253655a44ac85d914b214e42a888311f0a132c0e08f108ffb011c2928a62808f1ff4023452d90ba22e2023c63d0c5e14b436a80470c6e1bcc03088f30c1223dc373918b0d8a) (ReplayFast.packedGroup 6 0x3ec25a4d95808e037c90c86f31b2a076c292897b0dce43326cac6f3126e1b9c29290cc921b24dca12890c9b17011c06f85250db22aa43798443200a40442858f1f01e23f8a6c4c061008e037c3798a1b15021b9c292915e9553110455484f69b070fb496446d98c7a18bc36c8d83086e45726c3c6c92b8d361676a8241211d360e023852501bd360629784369aff00ac6df4d7da40652da6bcc5c70a7204bc85b4d77a0ce090c8534d73808e037a6b8d12f228a123476a4d6f86fa60a26b4c401247935963f0931694c713442678ef6888b11142208a6295870da49d24aa98c7a18bc36b4aa3888a1104be94a9185be0faca0d4a7b9ffa3bd48074a6f8756538a536c6c927f11bce31e863714361bca531c5db154528f61f6842c9437011c32980de942b0f6ca7189228ca7194c20785f706a618f431b802300321bdcafe87532c75258eaf9896293ab0f6c940435382e201843c0863d0c6e17dc6b489d513d21bdc29286eb25121eac26581dd07b6257493e835314d927d6bd3883a93ab18f431b84430882026c25c86f7117322e494449a38bc23a4a4a2c3271289267e2498ec092eb13044184951912617ea102d6db040924c6237850c91fb21842fd4847a4f610623cec1df03ba23f232bc1db0cad1c7620795208cfb090482b46578bfa4884a9f43538bb647a210dc40d0bee074cacc83530865083628e8a5281bf037c531867d11a646bc10687ab158650944fa420d803218dc06f8a63043625d41f6820d27ba48ec51e8657286d19f60088023003e006406f8a63043625d41f695931522285406f8a63043625d4106871d155256b4a488a1a841b037c531821b12ea0fb431b8019108e0834a158a3d2476195e06f8a6313ea086c4ba83ed0c7a18dc31786f70dd6564c17086d50cae268c10f909c841b1e744988a1b01be298c10d897507da083431e862f088219f42b581c91552176c39586d50cae3e4a498c0df14c6211c3ce821b12ea0fb431786410ede1ce403085d914f6072c07d9556908f1e7450d893101be298c10d897507da11042238405147a0b9c1b788472f0e2aa42ec8564908f037c531821b12ea4db406f8a63043625d41f6877125911e7606f8a630f3a1eac561821b12ea0fb431e86370c5e564c36a865713ea1bd437491768f3b037c531821b12ea0fb4463464b8e76157e205816b2749070639b95d881bf110c220879d01be211c53740df8f3a254406f893103b225d43258a1b07e2564ca0c8aa90b8e0f6c0e086570f19070606f893103b225d43258a1b07e2564c6b281c107b618f431788df10861b54149864b0abe5a8495089f492a30044011801f0032037c49881d912ea192c50d83f12b262a44a0c8aa90b8e1e74106863d0c5e275436e8951296e236446d887510b635bc53d899f21a135be2218441089644f42aa9127091e5c2a4cfc8d3235e35bc07c935d133d35be2218441096507060088023003e0064548820d0c7a18bc22184410382034c36e89511f163de47b08f73091603ec07f84b714f535960088023003e006406f893103b225d43258a1b07e2564c54893f1039627544a880b3296e236c404952313e91e763258a1b01be008c008879d1aca24c40ec89752832176c06a91d69acb29bc04d852f1ac91e7632b80110046007c00c8a910d2e172c1ed878d11b622d4a55464b81be110c01180190022110400f83d50c9625d40ec89311ade1c8c3958aa900c21e7453d8a910cae026c25c94e31aca1a5c46d851929e935be06f864b12ea076449885cf088611040308a7b013612e46b286970a3246cc29786568c970bdc106863d0c5e008c00c80110c82007c3258aa90e721cac6b78159152a28bc36e8a9112a23e4a6b7c64b15521cac17b862f0c821ce431e84430882018453d8a870d46026c25c86d50cae268c8be83770eea446a325c64b146e24c2325c5d906f235a456183fd1ade177c32583d5238535be2ec8d69158618f431b91e907920f0c0ea81cb01e227d437e8fc09ad31e04b704a37828628da6b3c443088e26c26b2c4430882018425a8a7a944328848798eb89ac31cac7a34a95804600441f98a94956b0bd4bac4aa381aa13d254ac0d32fce05640e240df841a18f431b862f0c820c9c4ba80df07b60f841f28a631436589c90c80d305be1b5432b8f4314b357dc9c540df864e25d431e86370c5e037c90c86d50cae40943d58ac313ea1bd437490209047147ca5640df94c60c9c4ba863d0c5e11142208a591046176406f893106f2107441d91b129c62a5406a84fb2fce1b5a411c2f7064e25d431e862f0c822aa439c872b10462a1e31e862f088a11042ed80d509f64fc436b4a59864e25d4222844114362964a718a950bb6035427d95f90d7658b45544a599436237c4218a6314b224c48c78a3d11a646bc4cf863d0c6e1d4c53ac6f72bf92966193897507e2083431e862f028256b427e86d72c2e3d0a521c6bb09f5267eb9f8ac290471b5432b90228fcb5ebc3ef464bae661e621cac1d91045086e0d9820d0c6e008c00c8011072a27d410d864b074a0e8c1c68153134608dcb8e8a3c8c97086c215842513ea0e5450d83df036606b4106863d0c6e18bc01180110dee1bac17082df134608644ea81f905023d3c1dd815327ba28f210dc3950366192c3f2862f0022086c4ea8a1b041a18f401186d70d8e))))) (q (q (q (ReplayFast.packedGroup 6 0x20c3b78689079a00ac1e1832b1afe110e1e683c906be37e46e884431c751a2601583cd07860cac13783cf0b6e0f242d5868901f65aacab286a9058a0d84330807d09f6246471a87258d8e1b14620405b80b635b2221c23f17d5016e0158dbf1c62379471f80830e4a08f4221876f005a37e471c8e151b5a4e9c02d81930fe1110e7188de51c7e020c39286a50f061a1c3c28442888300ac1e683c3065637e471c824b08811c960158dbf0ede019c39286610d521a246fc8e391c760c14452472580560f341e1876f06561e142d585b50aca248c392865d273e1b5436b918109920a4c6b1957b1c21248e2d883c9049609046e5934303a91c962da876f0b56159401583cd07860cac6fc8e39005a079c3c083050cb24e9c6b18bf9130e2fcc3f791810e4a562c71a8e370d7a4c1248ec76f0655246601589191b7a37141838d8c9233365c182830b1b21243632e86d6920b00ac6dd8d75053637a246bc68904be5aaa451c5b10792223a3e7c4c106c9020e6f280830b620f243e7428385061b04bcf882c911f03d40ea4083810638fa329d7ab1075020e0418de489ab35b424d8e24810716c42d587810856020a269c6eb0dce3312221d2b5248911061828bee86a70f241e6873b06be4a5a15dc11923d60ef40e442b187960f0419440678d0a019c35440d18022031406841718022033494740df85760ac2030d10522d63b447bf888f2115011e02380611e1e133c785406189a613548954047a2ba3c44268913280330f54a444011802205c400c4011808e037c00c86531ace178c03088a3150e6034008835315762a3c28e85fb2f5e224a1a9c06111462a1cc0686530bc614942fd8899116a224c1a98aaf153a110454088d713f5110629c84430882112c2378e0112e9235e00c84430882026c25c86970c090d4e1a9806111462a1c47588690bc66034a584447a96623aa1a9d73f002101861a98011008e037c0ee806112b90d4e008804701be0774329801112f6006404d844308825cfc47291b1096a14bc4b140118032004402380df088e0d4c53444478032235c04d80110886110422389b114ba12d425c85190d2e48243a08a27072623de0b581a891af00440308a4a90b321d442c48cb933617ea451ca3700311e762f485390b7a17ec44991af10f61e5c3c98579076a357a3b9c8dd10d24652379c5c113a91b668d794248d2b0f642e192808c930f541bc84188033018400c46418bca18f629584cb8ffa571200cc0191ae508362f787a08033006426580110ca617e4379820d0f62409a31bc7b12d9d18be2e084f387fa1b9c93944cb8032194c2228893113e46bc421925d2e7e27ea222c5e30047170447b40198022011c06f8653003213cc22280230c5e23948d884cb03be2852317c011121a077c534942513cd008e00c93f10022006422280230bc618bc52992851375111629784448c5f077c4828653126e008ca5d44f38022292c0ef891c84730f64228420d80221b9c5344023802219240ef820c803300443ce895903b62462008c6370032018411c801105be0fac0238023080e10b44518443088213cc3ba84b301ee12e2011c01105be18f431780d324322a5430d86d5095e4e2c45e82c08033004416f83eb004600641bf931d080a05f231bc0110c170fac16f94528963038c78e4239808e037c29282390c16011c06f85e30b82180444991af284a251211cc40700220b7c1f5842d0c7a18bc90c82390961182e50d860a89631b54203801105be0fac216862f01a62a5430d82c1095e22f221bc5e52b890c9e20188ca8473101c06993f10c361694bcd421781a60af2008c0110d2a146402380df042e24fc2f1822b8b822aa210bc22b008e037c00882170d2a076c48280df03b6170c28c91e10d8e236c42d806109e614bca708922842f0c9c008804701be085c329897a842f011c06f8011127e1a5428c85e5117d007e1f1966c8023486421b8239008e037c329863d0c5e1b5c36c822b0d2a146401180190022007c08082e101fe085c32091ad0c3640cc1cc81588473011c34a853507da101421b804701be194c36c822b0d2a146431b862f0886008c00c8011088212c425c80fd013a186c10b823902b20e6438786408963194c31e862f0dae146431b801900221a9c258939304721904819877521c91b6634a85d9242e03f407f92190882111c36c85652aae1dcc46b49839d420904127909a889b11347e6497f8ede1592387d1bf1aee08fcb6646a388064b12115c22b0d2a146402380df0ca61a8c0308a81137e178c4f486c72b8d08ae387822b085600640118011003e46b434a81010c5e085c28c804701be18f431b86d71436190474290331b021aa2115c04701be194c115464192fe269c4c186c70bca571a115c70f0d2a03e4a9886950e1e040407f80190046004400f91ad118e0e9407c862f042e18dc320822b2b821d843bc422b8de618f431786410dae1ce45518061086e3cbc8c590a11e3240cc1158eea918f0fa4463470f8d2a2644297809b086e555c31e862f0dae1a5428c804701be1bcc34b86530e1e281c4ed470f8e1e22cc6c4d1b10101281e37390e0932318f431786d70022085c03089bf13221b1c81f81f9080e47fc5034aa9a86a020236cc695008e14d234ac4430882362434a804701be194c36c8d891b162aa46ca84430882) (q (ReplayFast.packedGroup 6 0x18c429884670c72005c92285190fee28ac42781ab13da52e44c78de105c2293c53289e30d8a17acae3498f931a263c3d785848fef28ac4278099131a1ebc1d287f7259928ae42786390c62003c00b8a2b074a28045458a470a66184c3ba84bb097a4b1c912922c948f213c51583a514022a2c11e86390c62003c00b86430d52291c34d8a830f5217bca5c82b928064b1c4f68955248a1ce452a98191cd52a2e11e863f0c7218c40f7809b0d52291c34d8a830f5217bc15c8613280605bc4aa810101fa295452786d529ca0b044db4a838c7e18c45328a830a625e2452786d50dce1b148c14a839506291a515c23d0c7218c40f881ef1456026c354870f0202184c96687a9148e1a6c541ca652f121b9c2919166945708f431c863103e207bc0d58e850d5214cc95d89ed801e00844f64a1b874e286a4f6c5d10baa056a4f0c6390c6207c40f7870f2072419c354824101363a8a4eeca812541213ea1889ed0f525fbc2f883db0c7e00744ee85d10dbe14642988533098e00d42dc853f109e278420b8839107646bc8d894e314562a64a068a8a909f28744278a0893c310441b58db7109e28aa4eec63f0c721bd4a1897ef07b6104431886430e722a0c20b836913ba52241b58db7148a27845188de10dd21cac16e86d713661b1c8c449dd86d250c40078021143a27f44ee8371130a02646f081a903560b740b6815b135a284496c86c72e112a0e41c883b235e46c454194911bb92a0e51894cb155527b6a1885f10c7e18e4318800f0042190c0f786131aea09c4ac185190dee1b5439c815b25125fbc4f6917d20b61b145048c0513fd27b65418aab13da17ac362959a9be70b9c1b594649bdb148ca5d4de9874e378604c90909bbb5cfc50e4ddb8ba252e26ecc3f907f627826e9c96514a62aaa6e8c7a90e39373e0f881f5081605ec3ac83669b9b52448ed86489b971cac7ce4dc5921e5dfc47c4dbf825a04bc4a34dbd9b7a36fc7ba84971ed936fe24684911edd36f67308e5f0912398a6dbca6506d628fa6dac36d06ee288a6d8c8eb28ad36be3dd93ba9b5b0f7c0ec97789b5316242c5873b02be51a26d2c1f103de3a1413c89389b3f20e49504d9d8be65e4a6cccd9906de0dac48a4d99921e0dcc50048ab880e0f42116c00f004207d40f7832b06521cdc0aa40018c9e4f3411688ab00024dfa6cbc9ad120204ac49e4d95813e5ad26c9cfe91b230a6c7df4d8f8c7e18c436b4d8d94121cac541467d8cfa3f4a6c5c2e72f19360628f9440812b025410482729aff09d4387897c8fc71f8cb6b4d5f8382492c99f4013802600246af4d7ba8161ce26bbc5c7102d35d62f8816e9ae711bc28a4d6d8d9e2a526b3c5550242572a6b1c7a90571357e2f8885101da07425fcc039296d2fce01c949095470fb42ea93e1154607225f5c1d52d961fc255dc5e1134d2abe2a281750b192a8e30b89e72b852a76bd0878e952b0f6ca39841a8f8317942de87c0951f11bc2bd47a38bde1eb420487a293130f644c48238950f1f848d888868ad304843f096d68acb15a4aac856495031b6441c4a698896135a52ec4a10ef5294e1fe8a4b83b20f542e79778946f16842bd4a278fc246c4b6b91e50f15286e04c81aa85731754a7c402d805a090402c956d26690ab615682b907a1285634286a90eda09ca503c5ef0df10ce619e833920ed27ee7d5833b1f4927a628f927c805f00bc24b80592745279e05480450021276e0ea89d5877a072a4dfc32f270a5cd24ddc7532b651c6e38d92690e7126c627b92e320ad269e2de85fe93371e0420791ea8d3f076c34f46118a7217842bd416f8ba614c4308416582ca05bc06849918d6602ac2634011802246e203fc01100fd261e008963c80170044005497b8022600a4bac0113009258e008939a92bb0044b314959802259524a2c0112c4124fe00897f6927700449b3493780225902452c0112e85228e008925090a3004499d40c9802203223aec0110eb91fc600895b68fdf004491b474d80221d323c1c0112a791a2600892308c8b004491945b58022520a163c011058d135600892b888ef0044322402580220092221d2450c66131a220c3fb102220fc20b43cd80d24ce21a9c38924c1096e29c82578b8e42da041c5e51275016e021846480731b644694035806a095c01c805b010600ac1e183cd1b7e37e4327824d06a6385497488ab24924a446c991c9065638e43f893a717de00b46b6825b1bc900d612b803900b6020c704923f005636fc6fc824d0c9e1e0c70a939125d20bdc3f888ab1092492401a93a9252a152439c86650d9238d21a9d23f0071095e01c805b06a6016c01c923f0d2e385490a84770dfe095c71b4353a47e440201cc05b0d2e020c71f802b0d12228c13c835309aa37446fc84411ada00ac1e785b7078616c42d583cd0b6a12646df8e391c1219ac8e4803909da0ca46c98e35058a35ec181829b179d1106015869704f235b401583cd07861c8c1958689092636fc70a802d0fe24e9c22187ef26561bec4288d9c86a7016c34b80830056228c13c86891c7e37e46b68dbf1ba211041a988a48d1300ac49b86891b7924de015824d048e36da491c36b2e5d228e4518de4914b1d8c71d4689849a090c6e5405b810638fc7188de500b609bc3b786891b1e24623f8cdf9060a38e2344ce311c7e379402d826f0ed2) (ReplayFast.packedGroup 6 0x29e26e2c76906bd29e653c863f0c621b5c8544a79886607c40f78a792ee61c3c558c9392ad2234c8d781590f5626844d285e52b8a260253cc4330c7e18e431886d70ede29e4541c0992ac529e6007802102a63e140f7818f121e0c0c1839060940b0914815498fa0723a8c1209066923318fc31886d71fd11a7e36389d08aa307cc0fa83eb07a10c260ac869f06121544356890f128e285c0ee8a0514011ab648c83690d5a24b447c81dd122a0e3448882e728c91ab6356898f074e24e40ee8a828d5b0e4c31c801714720b9c35681a302be05b45588dc5245a0e4c51c8631001e29e425d852f08d537161b487750eda56649618abe94f312d425c85190d2e1dd43b69599157e1d0490446ad8c7218c4007801708d229e40d1816d09063dc43568e64923324640d5892c923324640f78dc503ba06ac48a840723f60fac480872b1ea207e447f82e12121372e31c86310d5137160d588f88aa31a7c36e855103551fde1b582e72585154634f86dd061205641d383a51b8a15444a38a1703ba28022a8c1f103de154482c877520b515461858edd0482424a184c69f06121fdc2a883a70dbb1b7448745518d3e0c243fb863103e2003c0f782790d4e11a46e98dcb1ff615447f84dcb8606372a6e9cfcb0aa23f0a3fbcdc503de3f140f887f71fb609047404dc5930a04c449c47f783e20c2c4c28fd5048239e2184c1f103de3cd479b8f470fee371447f898512720c14184974d1e761f841c98a8310765cbc4c54dc583de3cd47a38dc506d20c146e5c1ab121d37167a381ef1e6a3cec1d383a30722243c47c891512220c24ba5974c8d3f37146df898f0d3e056444583a31b1b36340ef81db12a936364b881d914bd1a7e0ac89a10d3e24e24c7c1ef1b1a263c7324d8d83e23d524c7c2411e991fde79a82411cb51b7609888f882b31fdc13886310c86363439c898f001e00840ac87af0dba243c4928dcb27fe23fa6e5c72b03e207bc6e585d326a623e473581311ea209047ab4dcb8c7e18c40f881ef0daa247c362909f20c20904774498f801e005c30a88ab01411b763fb82710dba18c43218d8d0e72003c0108159115611a445587af082218e431881f1001e005c0f786131b960e8c35480a10eee36dc9959059131d372e31c863108661dfc112888b91163adc0c78e649117222c0c68f649b6f36dc0c3818d1e6536de73281811cd936361388d7b8be2502a6b0c193030e3eb252ac4670acd22ae29992cc8dbb00843fb800f04e222ac1f6815314aa1ebc31f86310c8617c46bd940b0c1e174c36e8d61121e23e449281311b1935866e28a0f12ca04ac6c648ab84e207cc0fa8d610b5622aa6b0c2710f5e56ea52ac27107d618fc31881f303de0b7c529c2bf2afa0af2138c7f7001e00841388db71402245452a85d129722994bc486e71ac251540a989550256294a6b0c63f0c6226dc36b86c72041295648a8a010c62003c01086430e7205646b08a549b1b3d0c7a3872b1b1a1b3c4e34db79b6e374c13887f70c7e18c4a2a86d71b9637dc4804dcb8baa52e41ed86c7204a372c81187890ee2237c7fb884306f25c144994dcb8d8e07bc7e483db060a372a6e9cdb70baa0f6c13894b91bb936de13887f70c62003c010864302a6382439c8db71ba6251c50796e70fc2081441d97051439374e6e9812f1c1704ac4b24dd39e8e1cac1028dd29c131744a5c80210fee003c0a983db04e2294c7048e0b11f225dc1bc91f89c1704ac49983fd2eea5cfa704c3db1bb9294e2e894b92f1209c47a48f451c12294c7a04e0984e207bc79a85d10fee07c43ba876f0ed23cec8db8f471b323814182836313f938160f88017004207d4b8b817c94a718fc31887030dfe3cf47a185310da9246e2e98531257509c6138891b1bee294a701c8db11be2024421973b0766105a6fbc5d52972380ca2a83db25b237dc4d64e038baa52e41bc83d51b9538068cd92a09b97515470089d72e7e23b46e589a89c034b646fbc5190a6252ec54c927d0dd627da529c91b0baa18fc3189455136e1b5c36394b914ca5e243739176923709c43fb800f0042054c6fb891b12aa0de410289411bf20fec4ff8dd30ba2294a48dc205123637e2102c7a90409246e0ec89e3025618fc31c86310f221ba452986f50ba6246a6fcca6503b225da6fbca0103b2251a529c3e114a625541bc83fd28ae23b44a08dcb90864a82529c63f0c62294c09592bb2f1214c4373891b8daa293c3628f9084e31fdc31f8639001e0084487891507aa09c43d489331236054c47c85f112121bd43748dcb0dbe1464298927d123d372e48786310c861ce449281310e563e5a48dc3fd0fee243c31f8631001e008432181ef0baa515448086d70d8e246c39c8159124a1cac4ff94f31f25246ea5d85190a46147c306891b123e16bcb0442718fee372ca2a890104e217bc49986130a3252ea6e5c7f7121e18c400780210c86054c47c85f128061ce449281311b9535860978d609bbb28048cf8a1c9b8b36fc79f4db78fee37144924d4b8c7e18e46a54205802e00842f882049a971bdc3d04c058c7e18c436b81ef128e213c49e81f920c52a2e2e9943e948f352c7388fd704823f1a515c7e123625514ba749ed8c7e18c48cc83f30daa0afa427c6c712791fde3fb884f14562a0c0d589ed148e4aea541c3a7074a2632523c00f0a66))) (q (ReplayFast.packedGroup 6 0x57c983409f852e25341fc83db082207bc04f933f04e2251c4b8836b03621c8c20b883f116a0a541d387790ef61a5c35387b112b614acaff870c852b0a5c4a6809f03de4cfc1ed83f9128e0dac20b8839104246bc49c82e7052a057c1a1821f12810a56bbe896b281a4c1c4bb41b1882209c44b885c1128e0dac506409f852e25341fc83db0c7218c432189650b8e0c444bb82950e461ce43c5839f11a646bca06896b03621dbc6d2887906e224e404f816d2a5e0ccc2c741b1862225dc14a86310c861ce41cf877d052e25341ed89650b8e1c8c3c588d3235e50344b586310c861ce41cf82f707f205fc007887906e224e4353846902da5e440d8429592ca0a5c4a682950fce251c1cf87788fcf0fe41b589fe852b259414b894d07f20a541b4839f13fe251a14ac31108220a543b2c2710f610a5614b81f503de0cacc1683ef0eca25c48a182948ecb0c442088dfe862318fc31c8a74852f07c40fa839306b90a564a683f912d625942e3893d07b607c400781ef003a0a5c20b831111a646bca0689770f5252e42e980e13002257c3678f192142418c72682952dd10c4642797ac852f20e441d91af23625034a5b8977309a257a141c90103b224f20ffc6c7136500de6f48036836307c40f7876f0eca41e482390b121da42ec19d865b00764e820d7c94703ba285a01bc1af084e06c413881fd1fde06c40a98427035e09c40fe80371fd9054e3b787712ee500de0d7842704e207f4010800f02a63ce436e85491b2e07bc7df8da11b46382c11e8659061600dc4a387f5115e1cb46c7871507ea3fa46c991fb052e56541fb87e683fb363447c81dd125906c60d7839d2ee618fc318822d0dae0ef417b823d03e2003c01081ef21b21dbc3b4832f24c205542a481b1215a42a481c90af0cb21c4439688c50f7e1b1c0ff41b18c7e18c436b842721a21b1c6dd41af801e005c00e81af073a5dcc4ba876f21b106be0d7842704e206c44968a1706f25e5c2138271142e24b41bc89d11c1628e417389f11bb25cbc6d08652836306bc70585c1036207f448082832f5a237c421961b07f62422141c1ef0d9e09dc06a891e84ef364477741fd86f218fc31881f103de1b5c0fe977304ee0e4404e95fb136626f4b97852b307d07f67ef87751fdd06c60d789ad1b1e57ea0d7c311084e09c470581af121e077c50b41af835e18fc31881ef0dae06c46cc8900836318fc31886d703be0de434f90a8835f07c40f281ef06d20e4447781df13a223d451c83f905ce27c420b8281107220ec41691b1035e06c46f78dc71b720a0c394872703f923be0f881e503de244448088ef125a0fe417385c112120a049508879107220ec3948727105a46c40d781b11b8e36e414181fd83fa5c0a4bdcdcd07625e1a40cc2e72f0d158e0f881f5081a5d92188c6310c861ce418897730ede1a9c2b188191fdd158e31f86390c62190c2b18a2f12f5206631f86310dae42442ec88192b26035453884fb077a03dc97548198c7e18c436b842704e2385c0ef88188623109c138836907221dc43b38e0b06220354c0088191c2e077c7f74e178eae240240cd8012c2e4392188c6310c861ce4391931502423fbc70b8a1714720b9c1889599103227c436c8abe9c2f077c48789110b82518270ac5c12cf53846b7b84189c1f0f6499b96e69c1b057c2bd4e0b87aa0f5c4d64e098bca1e626f3c2810dd20cfa6e9c5c12df136fe3c0840f23f51b766df86dd124936fe6df8e0b141d37261fd92809b331b1c871903f060a42a26bfcd991afd36ee4db890106e626ca6bfc9fd14460de448849fb87ca3a4a19ccd7f067227ec7d3433986820ce48334d7fa15e0ce47d54427880e109a541c08105024a8a482d4cd010110c64729424884f109c1e184311afe0e8c5418159084e1e0431f86310eea1b5c6028985134a25f44d083e1120a179436380b32fc626026bfc427078610b2602c1f103de379c6dd82431b912ac636386c513812a0e21383c314f30e6421649198a661b7a213c9190d8e07cc0fa842707d20f42213ca7903e607d41e8842707da003c01083a3286e05640a98d97180a3d2253cca79123210b41e983e907da2ac44d68d7f086624f431c863103e207d40f787af0f561da44e889d706be26cc2008e091506374a704c5e50b9e28ac47288950f321c043004d7f83e207bc6bf4ab18d8e246253cca79156238242194a05940a3a1a704c3ed07d20e8c706943703e207bc70496e311fd38360078021286e054c7b14e099fde06347584ab1886229e648c81f303ea0f4421383ed07d207c40fa81ef14f21c3c0e681590f561da41af8ab10352057c36389ad1366275c1b682e7258657044e54ab18d8e374a184c00f0042056c18481ab1116249253cc42721221b1c4be4919a3f60fa41f68a791232109c8488ab11bef18fc31881f103de1b5c8194919a86e24626eed04320ea0904757491987d2056448c843307460fa41f68c05980a37744a34c059ba60084007815303de383c70681db180a24e26e9ce11127929e68fd83e907da246453c84271ba637dc704893d02b250dc708c9d103b62402704c00f004207bc0ac943702a63824707c9a1125a25c40fc812b1e95382670681db1c1224e2706c8ff1c1307e40f790469bef109c1f683e9128e0564a1b8ddd942e076c4874dd3a3f60fa41f689190746) (q (ReplayFast.packedGroup 6 0x3f640ee8205157d0c46c29973e85331aec4d29471040a2682141c2050f6109c604f895484a718fc31891990da908e60f881ef0447291c3ba81cc83cb079416f898c83cb178434a41af82561f8a0d3c3e703ba0dc420c40a787b6027c0f78a2a800f001c102809f03e207d40d78a17014e069c449889f235e210c6e78a110bc2102c0f28a1d0ea657741af41e583e207d4a4c82390e760da41af41a7814e569c6e78a10814f170c1ec841113fa0fe40d383691afe5be420d963f0e4620ec42081210fc246c443480a703c9069e1ec972f1076210443481a71412175c54381e5ab4e28420d3c3d913ea5cba053c8870b4a18e40b681a70ad60f34a2440078c62190c39c809f04e20774010800f02b6001c50780a70dba243c8c888270fc2284441d918f1b9e27f2053c29713fa0fe40ee83d9014e10642f18828814f0a5c4fe83f903ba0f640f8836906e2261420d884110d2569c3178a11143a05b43a897ed2ece069a003c1dd0042003c0ad977f014e07740f780072051029e2e181dd0dba24948c88dad0fc20fe444a8a312b4e373c54f400783ba5dfc0f881f5000e029c1b581e4814f0774bbf83d903e207d4053972f03cb0d7451840a783ba0f640f78a2b1075001e0ee977f11e2170c1ec81ad03e207940f783690eea0e9c1c9899914620fe4b9782e70292384487d8839107620fc41686510e4e1f848d888010532029c357919123ba00c40938007068a551c129903100ae19d4a4e4007843e088c00342718c62190c39c8021001e056c102809f082207c40f78a17154a5dfc395813103fa36343568f511eae3e7404c89a106ee090c7b587751f1d081604f82050622129c2088271045a0ef41f7831b03b20c74208827103de1ea437e828307f2373c51f431d882209c42f681ef2a421bf40b7853c863710441388311094e08b41f782051202374448d89332a2a247a188c4a7040a104431f86390c6207c41388389073a0c4448888ff1ba2246c49989090dea1b5448f821f0dd21b1484e43118fa61cec2538205013e0764208827107120da4007802111ea055418d8723063a1dc4b27831111f21f9a3e9c4a7013e21e446281d90c7e18c448d86d50fa6247a462c879094e0814462809e91f317b46a548c5882209c41c4836907b2003c01088f502aa0c6c391831d0ee2384472983f723f50c6e208827103ea07bc19883bd118a10441388389063523d620882710b9e0f642e88737236e2a1c090883b13123744b978a3e90f3129c102809f082209c41c487510ed61d9c47a831a8a7b2a6429e89d68637173c1b481f303de21e418d8a3f11de0fe44eb8a9521f60fbc35d966e86370da41fe83110472383c1f7831b107661148d891e1138d21e62e7891112660fe418883ef10f123d6253809f0c7e18c40ec891b0daa612448f48efafe2478214ac5cf07b2106c14a96f8850707bc37e8282894f1044138839f040a17b431c81ef228605b4a97982d035223bc3b1858f0b1a169c25392ba91df03dc30948c58f525482457c2810dd64b7c8f04879b0862402102c2050efb18e43d492890c7e1bda2b4c6eb29cd081643c8204852b1c8c41d8569065d08162088271040a0da414a822d07de027c49989d703b21df4aca87e911be478214ac205013e21e414a42838b9e610c141429586d2104413883d903e207bc42788b3286228fc4fb8371134a37a404c86eb05ba09e44eb86970d8e1c22141c283052921e604f820506d2104413883d9109e2394b9f484f8b9e07d40f787e123621e2cab487230d760cbc195812107de06f4059884f0d8e538c4e0484f8a622a2a37ec6fd0e460cbc09096d70fc220ecb8246fd8b9e604214ac1f503de0cac2b68328840b0814a18809f082209c4102839f052a0ff437e85cf03ea07bc1f7832b0feb1c8c43c46fd87fa0f6420b8839107646bc8d8956903fe50348f089ca852b173c2088271073e0f640fa81ef28625fbc4fb92a110f220ec39191b106564784141c3ef13ad08162088271013e18e432182050ec20e2411683ef05060a544eb86fd0efb02f448d8a98852b1044138809f03de0a5237ec22d07de003c00e891b01c23bc214ac3fd07b2173c14a4283882209c411683ef0c7e18e4007801d03b20a0c499891b0dfa247c07089090de202f47844205882209c404f83d9040a1df40ec8933122224a4a068e0112111df62088271040a027c3be83ef082209c418889330fea2ada188c3fd06211fd651f81610fc61f9e0fa81ef024204b4198873715551df620882710042005c102817d0be21044138809f1236074cbf783bd0622275cadc8a9886230f640fa81ef0b9e3844af78988852b3844a1e8988840b07c41c48e0506c5027e04f88f907b610441888295040a25046fc86e9123627a44af4295813e1044188827107b60a5420e883b2362538c48d895e862325c42e08411013e07f447c8311128e0de4234d55f08390c464b885c10822027c0fe83db03e607bc14a841d107646c4a7197ad12be1aec590884e852b23e40f881f506d20df41b9822d127225341de97650e7a1cec3ac89772a1625aa04fc09f052e253414a86e500be0dc44ad86a712710a5614a8da5013602644ad89390d360dc48854295852a25941cf87e7128d0a5639d83f907b610440f7933f04e2251c4b8836b05ce105c41c91af104223cc1a389770363) (ReplayFast.packedGroup 6 0x297c0f2c6c70621029e3d49024813f088c2264007810e103c6df81e50f02029c04f86390c62190c0fa83f312c608141388007125a094e2e78394813f021c31f86390dee094c0538dbf03ca18c436b82e3050627c4b69869f07f61bac04f85631afe4462141c205052e4d72053c0871b7e0f4c12985c1014e0a0c1fd89a90ee60202141c5c104dd029e6df83d3081e1e0431f86390c62190c0fa83f312c61bdc00396d3182a376405341e584a6021c4998dbf26ba17dc51a8283239603d416e83f31bb208e413889a103ca2672137d55f0835094e137893304de021c31f863903e207bc129827126ba4c1c14181dd01ea05ac37b82dd13422924b6995fd0dca3a12129c26f010e094c14143118a4a17048da42838c7e18e41e686f705c657f43b4850284df021c31f86390c6209bc0ef828303fa094c6df83f10dee27c434f86d7142e5b4c375837922310a0e1418086852f03e496c426f810e09bc141c20502b20fc46df426f810e07f449682530a4a24049ae80e32dea2422043c26f010e0a5c1fe828304a612a448083110d26213e36394708623094c48081590d8e0fc4ac9831089530a5c137973f11da210cbc4808709521b9c141825307fa18fc318800f0042077c34981590baa1b5c1ed941907e2475c20b959301f6064c5588ee689530a5cb2e826e850709bc3738087052e08140fe9789204e0a0c14bc08704de245437385eb0952239447488eb236222d4434829714be1494385884f12aa36342e18600909f1aec50886c7136d0a5e0ac884f052e2552427c1f303de0f9cab491e129c61aec4db8b21149d0a5e12983f1136e564ca5b8a4e810f09bc04384a911ca213c14b8a5e909f05641cf951112aa0f9c42744a9a84a278a14bc08704de1b9cbc481f10bf2149414b89e31446509447488b50e1a1a5c281898d043e1ec48514087810e09bc13883d90952256e0ee919e8953021c13883d9126609bc1fe97892e7e1b9c47684a910860b7414b8a49082d1a4e129826f2f121b9c254c63f0c621b5c3d8869f2315021e129893305c602641d387b1010e0a5c31c864303521de40b68760810f18c432181ab3056021a137ca6504de12a428189a50d2624cc55f81dd12ee0b8c129c253142124ce0ac951104091a4e0f881ef148e040404d900d0a4629f2281c0990d2512a649984a92f1229944fb86eb1bf2077c55f815928aa0fc417193e101f6352a254d78913ee0a66375901884df27dc53297890c7218c4375826f05c62694354895b143a040407a84a9053245648b785031e610a6631886390d525e244d28a6505c6256c50e809b12661dd414c8dfd1ff2294c6fc4a1d83e207bc5458775209e3af4120908092b707c40f9836906e20ddc4ad8a3f143a275e1f7937c84df1bac34b978905ba09bc35389d714fa148c30288b32362352c0408abe9a9729941028d4b0c7e18c451489d69b230dc420b4a298dae28a26c7c2812a19298e5318ef2942307cc0f780d314211a4e1d386929a9707d40f7876507e20e7419581f103de1dc4b58467794f6298c33b4c1583e207d4b5b429988460a641714ab7982a420c82882411d7d2abe0f881ef2142418c1208eea955726dc4aa80bd149d2a964f189b7149e0a041f28a9f8d9e4bbca5b4a99a96e2652545c1f103de428c83282411dd92a1e1f294b70d9e50b24c1c9831d4240dc124905e814f106c053883a92230dc41be891094a70fcc8fd4a458b5647ea116c22d02b1232e2e088ca94731ebc463815894630ff454a4a2b9b7e1ec24afc95f1baa08fc6fd4a298d8e462a4adc95b1bfa08fc6eb423983e207bc11c844c94230fcc1624a0f8b822a524c7c1f103de263a506c18b1cf1234645287a18bb219148db435b91a20d6a11ad45f046a1e821acc20f12b90d561ac835507a1212e42581d28fa31f4405f4a098a724f424fec77900be1dfa4eac1d1039e16944ea49f5801a00240be49d18d0655ba4e5d53f244226ea4e3d38d09ed270604d81a8937b100ca7442ad80560ab24ddc1db2b4d266e2fb899a8e0b125438249ad86de5da22b1c7530ac526462fa8aae92e30764b73496b871228a24b2c7a91375139e27389908d731b4435c495f805637024adc02b1b8525361ff91d4928f0f74bd0494185364f22443c3e7110d24f61669386925307a4b814925ad9658ba0dbc5d7036d0b961d882e4923f17ac8d4490f87ba504247cc3df23b923d6825983491e30ffcbf0484587aa2112462c3d52a8d0c56015831491870f94b2d48798bee5ff2423d4193029197e32e865e90530e7cbdc480188121eaca9042b5856a0b1c9ae47e7908e17fa3ecc98d127207744d047d387d61aba37ed65310751b761b48de11489085e1f98216852b1bac813409f83de0fc414a809e8d5f18fc31881f303de294a356c39d02b119d66f481fc8cb7196c01745519fce07f60fe8d8d122914f62a88426894f087c85143cd8c7e18e43ec435d87b258fa1a2c7e1112a56fa18ecdb514020dc44fe43119266544c48f42998c7e18e44618423077a07cc0f782dd05320b1406980fb0622103c3d8431b8dd214a4c13431183e207bc205840f040a278c4c68a2314ca087c37490351d3e092c12790810eea426214cc2dd0c7e18e44618423081e1aec12982710532278c532985328490a66207840b0d760fdc0f88299062227dc51f86eb043e)))) (q (q (ReplayFast.packedGroup 6 0x16e2213c69d2b6910862108eb704824122210c23f048a3a2a1a0d02f049641ea19cc8b1116646bc8d896ee863b1b9c8c542258d0a080c11242618cde098445e42c78cca1acc00b4007800e234215fc0070f410ad600382b484ef001c4f34013800e004a0b2c00702c909c60038bea845b001c5514171800e05c2068c00701a10046003801080ff001c03f4217800e261a005c00700150816003895883ff001c49d41fd800e24da0fac007114907ce00388a283e3001c42840c9800e03220f7c0070eb9067e00387f08333001c3a64159800e1e0a0a9c0070d1100de0038644804b001c2da4021800e1fba00ec007058d005e0038476801f0094003c007006e1dd40cc4007800e067c0cc838902b1001e0038021180a066410b80370c7e18e40f881ef1fce003c3b286f72da1003e0cf8199042e054c00781f3002e00740fe840b127d067e0038021033208f40a982170752067c1f786ae833f07d4010819f03e2001c4d489b3043e1bac83941f5806e06640cf876b052657f400b8153004208f400781ef006e06643ba81f1000e40f405082170c7e18c436b87b103ea17c4299860d0ba62ac20fac021000e07c40f790db207e090c838419f802e054c010823d001e001c01b8199042e1dd460283a90c7e18e40f881f303de007437a87a90f3e24fc2a841998332054c00381f103ea07fc1af819f045a08120ffc153033e101c2058204833f001c8524199800e07c401081ef0e1e1da401b4153806e008400381f103ea07bc0cf870f04e20ef46e281ef033e008400381f10e1e18fc13882bf04ee0fbc4868153013640cc0cc837103fd054e0cf800703e200840f781530e1d0afe0038021033e08f44f0427784e20ef40cc8411000e07c401081ef033e1c3c01b81f504ed09c601b8199126610445154199800e18fc3188199063a109c138957d057d0c7618e800703e200840f7819f0e1e00dc11e86390c6228043b795630042001c0f881ef131e37741828a04863b066400381f1004207bc0cf870f006e07d448e4199877a001c1e1853d063a0fbc4db81f1004207bc0cf870f006e07d43b4876f06be0cbc51181990d8e37da0ccc00703e2067c0cc8338863b0ef400383c30a7a07c401081ef033e1c3c01b81f50ed20d7c18e8a2320ce087c4f142779b8a0c720cfc39f033e085e01b8021000e10843ba8c04833f00dc3ba8277140200dc3b8819f0042001c0f881ef207a085c0ce842906161dac1c9902b1f4641141a08a228853008400381f103de410c83a824321b9108601b8007084214f20cfc0370042001c0f881ef033e10a213bc0370042001c0f881ef04ee10a63ba903c84ef06740ac8276884707140e383bd079b16940e94277882200dc98387b0844706d477f42178042001c0f881ef1e963d4c1218f5e840b00844888a2306ea24520a9c23d1b9500de00390d88043001c0f9820503de085c0a9822304ee0084003863f0c6200dc4db86d70ead00862fc82770f62001c6f4863f0c72005c01093070ac605f437b83098ea257f214bc4032381054e11182050612175400381f503de056435683f10656054c14b92ba861309dc52f800713da00da14dc5d528b90a5e318863f000e27b436b853115624392141c52f021509de00389ed084d081610280071fc908160038205045b1f4c2134205800e08141118de903fa056448d86ad045a0fbc5558aa4840b088c0038411040a19d2111c309131a088c00381f303de0a5c4c083fb050624e410b897d0502586c6d0883b236252dc4ca959301aa0fc413b97a313090a0e184898d13020fec0d98309131a088c00381ef0b9e081414189a112fa586c7df8a0f10760a6c6b24309800e101c29e82231b450a5e00381f303de0f5c1ec897d042e24e2141c3db0446001c0f78a9508361aec41d82bf29be0fcc49c422385060a5c4c6897d07ae088c102815907e24f840599593130226541408a9e852f0a0c4c6822328aa0812141ca390447268400381f303de0a0c0718297131a1f640ef88ff042e0f6c4c0897d0502088c6df85f707e2472c4c286dd13165ef49508999107656ac8d88a9884470fec11189a4852f0a0c4d08007080e14f4138842701ae03cc4ca851d1bc50a0e0038283131a101c29e85b103a90a0e9ae89a51342001c31c81f10c86077c1fe88ff07b654c4a97898113161d844ce8741281a3c946f8907711da24f44504271800e07cc0f79319084d08e69078239212e09047714239849e090c74e4223a84a1bc48de408787e2564a003c63f0c7218c40f881ef000e0b8416f86f7010e088c11c898315161b5c3548aaf15621c042978d8520ad08e6043863f0c72001c37b82df05c218c44be89810dd628a2111c0870c7e18e400386f705be18c408080f50dae088c8b6918b0a0a3cba111c007080e0404111800705be2ac407d86310c7e1b5c27c85af111d088e00380f50869021e31f8639000e1bdc16f82e10c6210ac2148423148a1b5c11c8223020203ec8fd86310c7e1b5c0f885b7010e257a11cc97d13021b1c3758e4923f5088e318863f0dae18e40f881f503de08e4742903323f61aa43b78ab10b6e0cac90c852f2c120c22043c4f91561001e00380870c7e18e40f881ef1b7e4d741e683d301ea03e437b89e30dd609c452f852520ae3b4c8468241131a0b7411189b684e31df404342238f52) (q (ReplayFast.packedGroup 6 0x6c601c81b1158225cc9ae80e3260e01ac0af8039087610f4ac785c712122864064851f152506c60c28439087e10ec2f081df0b7a06c44bc8a6724322a6c28e85fb1126225443d88730af60d260c08554836316f40ef85e1087210fc21d930702be184443e87c310e6225c2aa85fb024206c43d5865e83631eac4ab4185807210fc21d818512e606c44bc4185830a00e456085e10b8e10fc21d890906922aec50f873b112621ec2bd815f02c229042058389274906160c2863e8cbf14745178a508c7f4a2437095990e7615e621f843b087a179c2bc88810b6f1f14af18516869310fc21d97e924462aea0c2c7ab0b8e242421c843f030a15544398895157600e41a48a18830b171c4848039087e10ec21e8185140628641ed85e1134e4dd4449889f076a21ec421892c830b0d242f08185134d0d261f88039087610f4983959326ba057c54980e30a3e563a0c2c43f087610f4449889f10f620c4421857b076a0ebc0af8161030a10644b58a24836317844d3889310f606c42bd42b9843e0d2201cc86f007216dc34f865f15720ae44b6403990de16dc32f8ab900721a142e48439087e1d9431f403980721a1432f812d026224aca838a128c7f21bc32f80390b6e2ae427086e10c7e218c21d843d0fb121be31f80390d0a10ec21e95c31142185a2dbc6850b6e24440d685c90072185c0af886e92231a7c6ba8039122208b44b04911922216dc2f4896310aa21ec01c843f0876245a4b1c63f087210f4a3149178af6057c30b49118b8e1a122dbc0390cbe258c31f8685087610f40d685c90bd616dc43189768d3f1ebc01c463f80721ebc31f40398cbe244421f843b14b61a7c48b803914ce17a4a188a2512cf10043a085790f86543a450c15f01c6563a01cc0390876228443c8e1291431a142e389110cbe296c983815f11411a7e488865f14b61a7c4ab81ad0d0a17240968439087e1554438843d0bce20c2480c43f087a17a4418469f8d0a10e421f869f120221f4439895f8b8e1552480c65f1222296c4808a670bd210fc21d857b02be05842f8895e92031a7c342865f1222296c21c843f08764c1c0af85c70aaa21c443d85e70af51a7e2ea86851222048409795cb14051a1634f89110d0a299c6ed8a568d3f35ec34f475d887e10ec480469f8d0a2ab43ae89670f5a17bc0d6865f15424b3428c860f0ba62a142f3869e9143179c3ab475d8d0a1ebc0d982b90eb91a16450891112fa295c4ab89112832280c2f892d90a32260448b841f2a3e1a141de92dd015229440e980db03e1260696c85190be2197c4888a5b0bd210fc21d843d135a289420581d325b6057c071952c92fb22843d785f1045a500c4b349778dce14324b1c22d12d9228645081ad0cbe35ec55085e90c2e057c2e7875692bf49ac51248a18cbe244452d85e9035a10fc21e85cf102e2394ae289e490df17a43ab46858d8a22843428957246a26e237ac4c3002d197e2f6865f0baa183c3d785ed0cbe1754306851912b22444528945513721b24342c439087a172ca3594b68cbf244432f86851ba2299a342c9590cbe200454d8979007221bc53f465f8bda2564342865f035a0ed437a89608cbf1b9c2f5843b087a16dc32f886307ee47dc28b49598bda522a3abc43f08761d5a43cd35d27a621e24aac53125f524ee0758037145d24e6b33850c9267054c00784610acd244601c89330bde1ea40b79403122124ce45180391266174c5358a9b0a461cc2499c933257524deac9890907e2284a499c8a30a3214c43988a9a925b15ec0c28418923b00d42dc47318bd610ec21e8730922b11f423f86290012119a3cfc43f087a1e7a488c439087644ec8a8846508c600249cb490d81ea06a2484c439087e524439592aa8b1723242c58755066524062db93c291ff4c1c492961124ed234640f88708b3710e421e859a8deb10ec21e851f0bd61bd4a2b48bd8dc222963d49288914710e421e86c50b960f6ca7188db10b6147c26b465f887e10f42f5865e914310e421e867490df1b1421c843d0a4e0d9201cc5f10d2614cc95d87830df214cc01c85bb0baa21bc4fc8a9b111f0f6c28f92ca90df10fc21e85eb0dce5cfc4728817035a38ac28f896090a3026c0b688c90ed606a23f8c3730fdf0764707459b87b6172c2cd47d9abc614423e9c2eb2d39166e362946c889f115c2cd87232bb6442435d844f250d00e645580388f43147ca0f479fa84a17aca0a47578b6e21f42bd46ada96e1b3c46d885b09bd00e62998757036617c44f2878314ce1a4c52880390d591e0e29991fc8efb1c8c3c686bb2bb51dce43e876590e615523aec22d12f11d5e96c89568e9b135c969850c8e635cfc37ac6e728511b7604e95808daf175430646af8d8a2a52356c67712ad1a7e21c843f087a172c418885528c51a7636294788d27174c91c46898136068a342c5cf0b96258233bc6c52ad119d636283648cbf20bc6d8464592f256ac54d4643a82621ba31fc5190c2518e62fa94488c630ff414083d71b5d16de21e843f102d16d61f3922a8b37175cb2791cf02422374b5e934e84af524412b88dd0b3621a44d3456387b657b4b3d455182e24d94058453d8cee298a281c13302e112a62f881f303a511de35082072342197ca0e828d0e62005a226c4eb209510d61eb8416885305aca9881a101d603b40a942bb8576) (ReplayFast.packedGroup 6 0x10e421f855310ea23641dcc039158202048cc89d880eb00e44b9807500c625b432f8957007225cc2f2843b087a17d420381d501c6250c378942510ce145a03ac97900ea00e4292897280eb018c4b6807512ae167c01c83b912e5167e01c897303be28d447d43b98c06224c40f935d01c60d8e21d843d0bc6143a03ac03912e601d42e085e3007225cc1a4c43f087a20c444994b080eb018c4b6837f01c64c1c01c89730876167c2cc80752bfa1b8416cc43b087a145c29288fc80eb161c709406388760d2416c895700c625e4983815f077217dc3f987ab090a387a031c34905b2255c031886f007225cc21d88590eba253c39d83a502d60d8c03a89431c261e7a1dcc34910de00e44b985e10ead0b664378039069225cc03183b912f20ff43ae88590e76253c0b5839306c6087416c8349077225e440888e9284a250a1dcc039069225cc2f0843f087610f4983935d02be038c2bd88810f8a149428742d9929e54c407189430de21e7c1dc82d890df0d2401c85c112e521662f4843f0876259a342c8cf154d0d2603183490947107ca8f83bf077a033406084a28aab00e42e085cb1525128eb2c864303e2073a1a4c063094615542dd85930b3217048ec83488aab2164099813f024210e421f88830aaa21c443b887b10b6228406980c1016600e432181f1263a21bc34284df152522860a080391142233e2a88a18914304cc09f843b0c22057c444c64313a9220e01c8aa70c861f649ae8a33155a1d043ae4859807210fc21d8859154e2a142f0886f038a108c1f9815f139215ec44194b690b300e44448a93113a033406084df10b2298244ec039087210fca7781c514320fcc39589d30aa64aa4a5e44df807210e421e80b301a6274c36789f309be5734a9148898bc210fc21d886f29de07141f9888910fa15ec0af8422911310e421f88732362154c3958a0b296e26ba437c5e10166033406080d303e24c1c4378a9b138627ac3ae82810de21d0414b97c3145921be21c86ad13562764444941728491ab621c843d0d5921660f883cc8d0b10e421e89b90d0a29421a4c039154e0d2450c44a380c6036e2ed80d5145e036c09981cb077a190c0e789db02d2128c0f8464381da190a3ecd5310302190e075800e8aa3171c4844349887210fc21e85c70e56190a035c1f1260d018e01c8063125e170401c892f087610fc035873b2fd21f0c44b85e10bf600e4292892e80d701ac49a930702be103c01c892f0bc210fc21d843d0af622043e285f72bfa075437080e30a2d0a960c0840b0bb2073c0ea81730b5e05c42a88590830303b4152406b807224bc2f08039125e10ec21e86e70a4a23f428640638ae201ac2f0834902be0584031894f081606044ab85c12e020e344bc875d0e764e943ec83e112911d762f0843f08765fa43ae87c3076a543a3ecc957071a17040af83632962170421f843b087a224c44a883123621e2c39187d9119e37d40c48da68fb310e421d8e1314ba381a0c0c34900c605844a7840b030201aa3b2c5c10e630f6c3b2465f8a4a1cc20c0c15f08764c1c0e7885912f1018e03585e1069206040b080630fb2197a42cc3fd01c622723ecc1df087e10f42e087d88cbf057c52b8a250816073cbf380ed01d6127c4dc803714a2197c9424847887e10f43eccdab26e91dce1ea83790ecb10fc21e87e7076a4dd23a6c3cb0161018e0af83ed02c2101c98e81d300c6169403f921714661a7e078840480c701bc031843b0d3e061c803469f88763b221a4c06b087610fc2f0857b0f86225c1a446858d9e137a1a4c5e10b8252c2138c49f26b901ae0c0803912e62a9c1a48ac1007210e421f843b087a4c1c9ae85f7081e057c035827107e6274c24f80eb152600dc2f385cb0d9e4c542bd80b310fa215c26f4591806e4c521a4c039283228642ec8349135a28ec2058a2f029a04ec24f81cf03aa0a940f984a38b5e154224fc0ed12750d2601c8a930b9600e4a0c8a1907c217a4bf389d30d9e0d2453083fd06f247bca5b43498bb210e421f843b087a485c9a984070166030426f803710aa03b443d8e0d039d06161f6840704e1060601c8185069225cc0c08039093e2a4c2e385910b4a16ac25189091431128e2a493bf087210fc1f89809108e4afc25188710aaa048419881c5078a0f2c06096cb127d128e2f4843f087621ec480857b1b56061c25145918b8e00e421c843f087a4fc44e986cf2a5228641f895cb03960484059855510b2137a24fc0392b260fc46bc8a188303061424f85c70bd210e421f89010eae21c42aa81811ffd127e21c8e068693061421c85911c0e06142c885490ae210ec1a48e13093e35ac3a68daa869306142c883b5069217a421d84a30d0a128434f8e2e8e9b16f421c843f0876061c0c687730c211a7e2de8439087e1c0c9398799031a1d9447246858876384a251ce13094635aa2c8c5bd0bd210e421f843d12021d5c438855503024dd224fc069306216421a4c5bd030a17a421c843f0d0a127c480875710e20d2224fc4391c0e388c21d869f093e384a34fc685030a16f42f48571087210fc21d8e13266206049ef8d9a8d0b06142de85e90bfa224c6d58900879b101c1e69352836321cca574185830a00e421c843b087a06c431f8979158217840ef85bd14ce4864acf8a9b13b214744fc86c90dd61d32154c8c70551))) (q (ReplayFast.packedGroup 6 0xc31347b580061ed23dec0030f791ede00187b68e8b000c3a24847851607ca419cc37284a31f229ec53d14f51ece1f291de8f3f29bca2b404587e201123bec5cf284516668d897ad0b324a723b9c3db07f6105441d98430d8e0a0494985998b32251a3b2c3f91931018e1ed80628ebb0fec662475b87fe362a3abc895113e5514c1d474b8bc615523a3c2e7288907961f281e48e631eac463471b87c23a4a37ec77d0f151ab617594468d231794a76468585d63a5a119d501046601c498e465f8de201d2322d1e123b610d2054d4a523c101162ea93e10392011420584a901524b6a31fc7ab286d18e636794b70c4b4fd4a9c46238d8e1b9c29291b48c431bc428e94268c3f11242b5461987fa4674ae245b78f523fba2cdc6e10a321f2a2bcc3fd07ae5a5a2aac3fb2505154e3789826821b1f848d8810c8aa31704c2145178d8e0f94292922a821b000c1f385cf2dae06eca71810d00621eca26fc3db24f91366410880d07f2087cb43447b82e25f2221fc4592a6510f62eb80d108c24d3a16cc69105b10d26071952e80c7178c749400380c6000c2e181ad0bc60d2221dc7372e3d0b66916848500de4d1a01cc7550e96005a001c03900062b042f58063035a10fc21e85cf105e23acae289f284ef10343ad87a6800700e423d86e1081e0b6453080630876179c5599143125e07640018a3b02f625ac6ce8a192efe2a9a001c03905b22984031840f08f61b8421d85e71566450c49781d90b9e189431180030c3e186431083f906e609dc6d698431c1e158c27890fa8877018c2e781ad087e10ec21e85b710d911ee01c95fd0e761d4455985790dd627ca16cc03910022acc3d5863e84ef00e44518a60837f101c2fa82d906fd05360df814d010609dc0cf806f0c7110e62979286884707cc0e7441f8bea05640eb43c98dfa19221e1c4570a5e442427a436390f216220d8c40f0569069620f83bd2285050e1b58562828313641b140c98bea506429f85d9019246dc0e48567038e1ccc1de83c308b61c6c0e980ab02b103262fa853f02760534041954102b2003c23d8638810717d429f85d903a207544ed815907924cca03ac281052d018e0318075019205040a181b1034a0d8c041890307730fcca214083834a28bc1b1808312410d8e0b691432a5e108c1e283bd01da0724bf58170834b17940908439009a069426f83b90aa621c41da91af0f320d8c378890a834b176409d81a48873048421c84df0bb204ec0a681a58bea190c0e881a513b510e621c8e070aa5137e49384d9827e0d8e09986432a5d06c60a181b106c6186c06684d886c70d8c02284d98182085a1b1c1212432485c2d285d909b22a14203837f06c65b2c07581fc89b3485c2ec85a5024210f4a9b840706fe5b2c07180eb03fa0d8c51989ef08021bc428e941e86c715441dc89df0db221c20d8c143036215441b181df140617d41f8859f2b26294426c81cb038a16a40a5865e89b3170405980d30d5a26e21b1c5c10bca211a0d8c36314ae077c0d843638b82050c2f28791007210fc21e836303be506450195372fce0f8451289e513721004173828110661ec471e43638bb217040a185e5087e10f49ba83af036217d47498a5101aa127c4ed41b18b8210fc21e85e526ea0ebc2ff889523621e2c44f8843076a5674311861f0c321dcc8c787470e59050e2f28143151a06c450985511542176428e93f1250a27320d8c5e502862a340d894191542170421c843d09be14742fd889510ae21cc26c83630771137e2e08a5b03be24aca7795ad01661ab44e641b18bca050c54685c1087e10f49ba83af1d25050e2e0814312564864ac98a5b07e2077c3b98a1282874dec50985512b562a820a0c0c900ea018c01c8ab30a2e24bc2cd8a61007206c454985550282137c44e951f154d050601c814102861a122cdc03900ea03240318ab30a2e570449745178072166c53085f506fe101c07181d302ea00e40c28aa7080e5b2c21d843d02e227cc30d85eb0de2048428b88d10771166e01c859b0c8a27ca32fc643111207540ac83c7016119161ed89dc8b3700e41b995371475154e21f843d0b8e4e641dcc439087e257a1b1c0b329a10b6613b81d2834b03040ac414f881e1d7cb4d40c980ea018c01c814f01920694559880114c106960d28a5b05531eac15441a58ea21704afe935d0dc2038c2f182d8819300e406481a5156506c601c95ab26f61a120d2c75107b600e420793072bfa450c0bd935d0dc224bc51d961313e6038c1b992a1107220ec40691b105aa538c1408a932332274a064c0c90a52166a064c5c1034a170420780c9260e450c0bd8921145a178c0ef83730e6103263a895fd0dc2176c1ed930704e24fc40bc80c9036215440f289c883630f6c0f289ae834b2a3413889371541053e031807515720ee454d8039158217040a78a6700722b0421c843f0bea101c1bf818503a65b2c0718aad02ea05c428e83630c3606c4431414f80722b042e095371482053c5568909143e069449a81df06e600e42a98ac0829f54dc52089f907b6053cbf38a1f13b20dac301d7bb296d0ee60318ab900722b0403a84c90772053c50f8645243224d453381df06f2154e2f187648773176c01c8ac10b8210e421f8aad0aa61cac50f83b911b221d46b3459f8a8a05d409c93508aa72ab401c8ac10b82) (q (ReplayFast.packedGroup 6 0x1704260871c8f37100c378879b0a1a1ceca46471d8bc6195c0d685fd112a46c43f096d72a9a55a49ba81230e261944229454b819217041d784d78bc617f444a87e1064e27221d7c5e30bfa224c40f84c10bea1d4418486e10a1a11b499e85fd112a46c442b871d175a538c36283af2536135c2a58d768e3b17f42c3c895236219da26fc3e72a9e59b462d41f58bea59e4b7686e1144505360648b2f029a178c38d859f1625053656785e3165e2844064ca3f029a077c2fa953709be5fbc2c38b0f1606178c2cf8b0106d60b9c4ff8b090a7e176404180c91b5203b4075803503e9161e26f814d03be28fca9b8587168a2c8c2cf9425162e2394476836b2362210ca488a2b167e5f9c57b4587829a54dc26f97ef03be28fc2e085f50b0e020c07680eb033e16441de80cd0c4305640e945878b3e54dc2fa862101c607540e883bd078e05d40bc81710b0e07140ac804b0e3a257ca1288e5236252dcbd686bb058a2bc41b58aee8e3b0f6c30192a115021c72310ca010c42257a500c6030c421c765958b1d16962bfc39582e707e6034ca67942089bf05340ef8a3f2a6e1c74184935d057e1b84071859f09be2c245838a011601137e26f8b23167e2906bde8b16940328049219490947f05340ef81dd15a62b242f183db145a5f6c56d4a2d86121b8426f4a2b87ae4a8250fc5f50a7e020caa080ed01e61642301c3db0c0515f61f2927c8887287c680414d945617e4516859f029a28ec3d842bf8bea14fc2ec80c9006a16e404180eb01da110c2be82be810717642fa8083019a276a51dc59f2a6e17d42e08309081e4d7498386e12d96038c075817502e2164451c8cf919ae20646944a398bc628ce47e8a00829b2cbc0a68b130bc60c249ae83e10dc2038ca7192431b0128b62e0871d146632845168d2e946728ac38e814d0b821c7451985e514725f9c5169285185d28e62cf85e5145a328c4658c82946754dc68085e30b3e337c40c8d352fce1e3e9428c608b3f17d42cf878f019a0304321815903a11e3e2fa859f029622240ac86430b0d0536a9b85f5165e2c1458f8b3707fe178c37887990c42239407191b103aa0744a5b83bd02ea05e45798171029a1e3c0e28b3103fa52445894a2b94560c249ae86e101c628cc0ed8bab0bc63604362881f11621c2a519cb2f159e28041f397a710c528ae2e08a2b03b62ecc5be8a2d8bc6132a515cb2f160a2cdc5678a29a84a28961f397d89447038c5004a1f9a6a206466f414b87e2052c0e24a1d8b8218024a4c5e31105161e0ea83c71292276a2c1c5f508f2160c2c385b92bfa1ad437b4a1987ce06ea50bc3db0fcd284e0bd875f2ef921de8d8887693db54044f64a1187ce3a4a4fcc9f920ad283e021846a90ef514443b49edadda5b644f64219a41a0862505c5c1140b14941934a0388b212da33ec67d1ced28062f194408ccb199419849f9a0d6090c86449f7874209ea4f9c65d2ea12676986899c93e317ccb3c49efa88e2d8a4f6d6ed2d22107a4f5c28b0161159e021803f0acd26764ce86f693bf41e486f8243208d10862d385a522410d064ef84210681279e9d585888f0f473c3c386c51785279697b8e7893c718a49b749e1a7de0b02399c2072c6647b238cc73314a91a0638c868093bf108474c49dd858619a415e49218e362d12484c00f121202c23c7c28b12410c3e187878e93b3592c28949d38fba5b924e6c53f26d5272669a8bb32b6a2cda4e1c3e724f926e64d392212b6923d6231866b11e926de29f858900e64c024d9c5e30982147428749afae3e15b4b9549ab8b8616f45d64755aefa00e63aa803881bb118406e84f693531794b9c498d8ebe26324d2d3b10581162e0b685f50b15268622d84b8933f339c5dd81311a8d267614682c293331b14bd649958bc636024c7c2c30582012c26a498d931a163a4a7d31f129e1bda4c6d5fd27a64d1a4c5c6b5130f02bc2634985a79e0d9a4c0d633057925f642088692b7d1f4e1c487d28da71464300436785d60d9a368c6d30da2005a4bcc3fd0c9125de27a947b09f125ce1d78d7692db083c198432d8ec61dac1964967ac6e1b5218bc02b062d1c167678705133e448a4b1c3fd12c3100cb5640d982f2056426a80b0818f031c06c495f92ae2cac1b58b1c92af0dcc1bc8cd284af04bc12b4261858a0984161494f85ea58da0fac4430b7100e629f81f50072117c42640d981b205624a4c5a90161251e1f9969e92470f544914909818e24224a1cd292922335a49dc3c72d9613522b1c36b0e56158a49bc2e7126b087c1a1492f897e02cc058492d8a4a232a494c5e3125124ae15e82c10cba4fb2494c5291195249e201862083931b84184414d87e617648cb814d0391248606380b10b52465a40cc36f1031245ea4a84368f7f0dac70046278f7e189a488c6f12376509208bc01b022e4ee2485c6e7283d242606c800e92071bac97249018dd63602425c1630266212a47dc6c90e1508963bc877f044a019a468c6e905020cfc46948cf8dce07923aec3fd0eb9228e22c84f68ecb0fec3b248a187e65f32448d2ed112118d631a82f4913b480ca48471f8e3e16e2442c7bd10b1220e2e08601243a52da43bc7e11d6918ee15382af07a118d631a863b14e921ce36286c718dd21c6c17892490df50945e5486dabe215ba001c0031251216600188848c4f) (ReplayFast.packedGroup 6 0x114c3758db316ee0b7c26085290b7e17842ff8893103e1bac6c0850d26ea038c2588573263a4b3c80e4a9f8b7e17842c385fe95332a643cf4a9ba92a503254cc5e10b7e2a4e2948a8d8bf6224c44a91af103e2a2e26086e72402515c2868573076a205a3cfc5bf01921e7c69c8bcb080e076c2f195bf14da225463e87e107d60b7ca11842d073233ca3cfc79f0192076c2f28a7f170929bea658a6e8f3f1794adf8893112a46bc8d8879e950b0744ac38102838f102c0ea81cf0b4a071a53fc5bf122d29f628e87410f3929eea06942516f529d64a58b72838f0604152817302e2475c081803f038d29bea128c9894d7077c9404a6186f22982533d8512a7d29962e184f294c7508c66b4a6186e6333252fc3d707b22dba52ec51718b1296e90e808094af3334a9f8b9e94ab07e414e4a538cee2e32528c5bf03be13ca527c12108924e3a524c09d0215291e22591329107220c38d8c3c948b112ca334a3fa96e2da223cc3ed22e24af40b840c98192200423c4a3b8dd60792519c3ff115d28b629485e3098215a2511d8410bf528161ff94fc88f311e40648a051446287458381db1702167c2fa9537190e061464a88191969288e502847901922d140ed8bc30b3e17d4a9b8ced030a344c40c8d52943b1794508c5c1141b111ca124a0588f203245028a0d161e076c5c4859f0bea54dc6478185193a20646604a0d81920dfc07185290bca16fc3738a329393272457f4a0581920dfc07185bf0bc6280628e89e58dd628ca4e4c6eb0af926e6071892693530ffc37486908c4b52dc36780bd0c4926364a58b768f2717943fe8792926f2e6449b8b6285730dd415c497b88065f5a4a6c3eb0b2f0b7c202447988f203242cb894d0192200437c85250dd60dfc80880f91fd5165e23c85970b8214943738d6912f5165e2f280c908061bc43cc88e90f8a28142cb837f01c61494289497baa6e32524bccc8728462e024a6c801197511e628e894c884311e42104961a5aa07124a6c0c906fe3f9407c900a868b178c1a24949a96e30ea484d2590b11241e3479648910b0b848d248779b021b9c3758b0e90db076c4dc44538a3e114a42bc4d5121113661b884d8884f076c21343c38bae0f0a23dc00d08f511de1ce84768cb7090432d483186f225ea3cdc88b13c90c960bd898c862f0c9418b45178bc6145a254c40b09511d2e0c48a0c8e2f077c4bc46ef87ae5d6a376c40f12991b2e1eb8e0284870f6470841a787f2069a000c2430001037e0bf80de8d7f038c14b456387f60fe464a45538b82285a2a7c3fb07fa32ea29ec5c307b21f9a15fc373057d141628e85211a3d0b3e1688505059d141e59681db1751032629280c889431474597431b912646bc22140bb8b8616fc5c040b7ab2a55a405d80b70d7e1b2c442428996c62ddc5d38b992cf6081c1ce82eb07de0a2215ac28b051a131a0fad4b7189105361b98602821f16fc2de8b3e81930534064810f03ea0ad465d85c1160e0ff42f28601113e210c324918f190e1f4c64a42b5856a178c18d8a1d1126227c8d78843284a195c639431b8bc60fec2e086011126225444f91af10865094ae98649184233b416e859f040e537c5e142b5968a17042a941f5821e053406481f50b822c1c2f18601113e210c8c78c95142632d412b87d3190d07d60a680c90bc617041ed8554821f0534064810f056a07d418d85070b7e178cade889f10860f6c441918f187630b41fe89a90c921064205817b0e762b0c615431b87f60c6a0fac2b50192053425085070b7e178cade8893113e207c42181f511061e6a283c94915d91286064814d0b7e178cade9643113d0ad6064814d021e16fcbf3859f2a6e0ad4bf7831b094260fc324918f190112865848b010ac62c0a18dd5370b3e16fc2f1831b2b7a257c44f884307b6106215ac3f301a60714a9b859f081e4c1c9ae82b5061205d4025804d2c72253c4f0863301f21b5429e410f945a15c43a5810f0b7e178cade889f108612845c4871307b60ff44d486490832102c0bd873b15862de2250c5bf0bc656f444a91b10fc2224c2608571035a46444b894230a0d043e2df8ac9120e2c3c0d685e30982609c4d495bd0dda1bbc449889510621f848d8871723225eb4b3d810f0d96153c250450782465eb4b3d88310d96141a401c3ef10ed1e6e8c78c2c8e970f6c2df874a8e3b19dc5644713a31e2dea32bc3fb2c3517f64b894231911152eb9f8cc089bf463c5d344d7ae7e2e22221d73f161d0ebe4b88c96857f0f64b97414d8b82032426f814d09ae32820a6c3af09be17040a680c908860afc50f901289bf0ebc51d814c888754dc2cf85e32b7a110c4498961293d114e37588fa875f17040a680c90bc6152c1d78453117e316226bc3271a5d114e2b884df09ae152422944df8982178c2fa875106121b84ade8893112a207c3f0850d08da4cf42f184df0a2e2daa2a5c5e3194228445be44a1900621621d7c14d01920ebc5d585e30b8217f432b8893112a335c8d787e12b2a5b5cada80b3024234a439b856b0942509469744a18e6e14fc2fa840f0ea20c244db85890b6a496434684a10d7621b43bd44538982178cade8893112a46bc3f091b1284a2ecc0d69569239e5b5ca1188310d961c4c0918452875f13042f185c10bea03242b885fd112646bc40f83af0a9614fc3cd8bb30a92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c2ab8e89112646bc2ba859d886e18bc65045758192018c2ab8e89112646bca068575086e32522bac0630192155c0318e89112a224c8d784370aea0fa42138b808aeb018c3f089788aaf14941938cb68a771ba4a6344df87de109a266d40d02c21e3a23ad425194111ce5318baa884f0e24356441587ae0fec20a4345adfa224a194c2e706290a960b0874123cd067e0c082a501d6067c2c88037077e03340b881f328b50c5e39585568513190c54241f587de102c1c482eb28fe5cdc19596370e6a0c5c0cc8846835f00344a7412386de06ba045c3f30689018e04581df00c502de0b0875a811703240458289016e048c19484270bc24d7407185f7081e5b2c98385bf01d614942fd8893112a207c8d889950dc257f494496d30ec61d4c4fa81f5036225d4445893501ee0dbc881442792963172194c1db12962daa091c12301161784983815f26ba038c2fb85bf0a3a17ec44987ab0fe64a2439d86e12df9048e04580c903b60aa453a40b78512022c064842709be0ca405b83f10b7e0ca42f085ff1126207c2fb840f26ba5b2c260851d01c603ac28981fd0dc20714afe9289019a257419640b78b7e17842ff8895236252dc2df85e10bfe22548d887e1112621ec40f89b516d606b4ab496d72b2a19b4266812326ea14ec2ba80b7127215fa05bc47508e602da2bac15f0aea4d1c07189b289bf1674213c2890192109c19485e10a3a220a194c32918b9109e04586db0f56583a153c7ab203d0a26144842709be032404582a72d920fbc06981b10389137e144842701160324153808b0b7e0324258935d01c614943a995fd0dc228e2153c1db0b7e2ebc9ae85e116fa038c500428989be0a2415383ef011603241a2c0d3260e4d744fa801d03890c561ff88fa854f137c144859d07de022c2df80c9068a17842ff8895112e46c43ee895702c24c1cb0889f5107a0b7444d897306ea065c0ca807702420c5437282a705611b962fb840f0f025b2c4a24315881e0c544a495990dca260a4a4c77520b120f61f7889b1292081c1ce883c9293226c2df83450bc217fc4498895112e207c8d887dd1292255c4b98375032e258485249738cee2d624b0d0d90eea60e24abc677173525260af8161268e32440718900907b59fc139459d8e62022a144c4df0116032421382890963034c1f993072fce27d44b042898b7e0a242f085ff112a46c425844278ff6022a108d1b10fc25a2a0f7c2070f020fbc9be828b081a0bacb1b8211041e07bc0f995fd130a4d1a1a2cbaf0a5219dc1f384270d8a23747498d310f8e1674b6b8a4f06c90a262df83450511137e04587532bfa1b8404585bf0a4a4d740718a3889ab0b7c51e44b1af02294a144cbaf2846336a045c289144612c42df80c90116137c26a85e103be17fc44f88432fde24dc1b9883c926f315432b8c9c907b17840ef8a1689bf16fc26f83f303be034c41e85e10bfe225c44f87dd10865b249f881c50b4a048409c864311122a140af82dd032a463c1be8c02907b034c1f981df1a360dccb6481c5231e048409c883d13a6222226fd7ef12ae077c2df84df0bc2285a26fc1df19e65f9c4188d5881170a2451184b10192022c0ef85bf09aa17842ff8895113e46c442181df24ba252226ac1df18fa0ca62f189fa845f034c1f996c9232e07140c085ab027213549be408b89be077c06985e30eba0ca467995f91ab2269c44f884314de034c16e8385040e47b4158828b03fa022c11794808653077c4be86488513288c25880c905120ca425884df83be16fc2f089730bfd0ca60ef8bcb14da31f2144c5bf05120ca42f084df17120f64bf78a6a89bf17840ef85ff113e210c49b83d909bd24de0ef8dc8865316fc0ef8bcb1a360f641b9972f126e20ea144ca51151a16fc2f08289171216fc2f081df0bfe0a2444a83ef06520bac54c8be88653077c2df85e11ade17fa144c2eb066a077c2ff889f1086574c1fd889523620bdc14982890bfe22543f083ef07b246443f3812106d20ca410389ee95330e14a234a8d9796147417583ef03be109c6ac83890e6e511ca25883b14df574c6134a5194de29442df85e103be17fc44a87e1191e54fc5c44a6f83be16fc6798bcb068a508a528c1df0b7e0fec52885e10bfe227c42186492f0a2e62528ccf31b5a2f2a423c84726ed288e52884b092e7225449bd1b1133124d69428c3c85b7101c16d8a2291f70dd449a48338bc21c6a3c7c741291d161e16182c107960a2c10481f306c112c606484b10b0e20cca9a8d390b7e14a42fd889509821e3c8d897e71a6a538c29c89729067032449b859711f620ca511c3a3147920ce2cb8832926f15cc41988fb8bc216fc29485fb113222d444a91b112921b14af248338b7e134c63e85290bc6288c47d47fd8a5217942df84ca8f3f5b1444945878b0e17942df80c90a4a2a342f28a7f1949161e2f285bf0a522a3406485870a5217942df87fd14dd165e20380d327e20b7c30d85a5147a5b2c92b81d28b0f17942df8529151a032425885730a5217942df85fb112622548d791b1296e20ca2b9c3ed0b2d12c63cf8a9909622ecc2c389ba896317842df84070962076c29485fb1126226441088b50ae62e9c0b08ba71712114c1ff8b7707d60b7c216836907320e8c49b45739712114c4a68b7689632a7c2df85e10bfe226445a8b890df2) (ReplayFast.packedGroup 6 0x2d0c58686eb0a3e101c36282df24fa1c2c1d683ab07c222c458d880d23465aa43c7480b9046216c46d95688f0f2bf45868b430d921e1c56c85cd07c602f4a60880b106e208a3c7cae929f62ca23c3cafd161a1d6c1548b5117f22d0a3b1c51f2b8d1d6e59a8b0d111e2d0a3a2cb030e822c2a39fcaff163a2b6ca728b4a8e672b341b88ac48adb0f9c51342b1840e47b4399856d05611b361f895cb02721b060b881ca8ca754dc581459d8b96167220ac3fb06d60b9c32984148c630dac17386308d5f4efc16246ada48a0cccbfa4687959e2cc40988b128ccb2c14a898b0e8ca312f434384b484331be4b9040a7814e19445a186c50cca086436d8afd07ca52dc3d58b511fd20b845868ae90a77100c29d42198d5e029c1f5865116861b1416f80d3038a2c343568b510dd20864b128fea84330b049c58a592042012c1d182188d5f029c1f5865116862b6433b88d305be46bc3568b51080a532c59446ad814e1eac332c65116861b14b98959f014d1946053862f0db619443d795d115ed1946053862f0db61ebcb07462f8f5e567a2dbc4c10f411656ae180e30bd621da2a9ca09120111ce4f083cb0cc9029e0538553168611cc46f884324ba2c322a9c0a70aa616544b285ef16460fe42078b0725b6074c92e80e302be20e426c86eb101a2b949728af705ba16da2cac55312ca16522cec3fb1ad9165605383db29c6237c421925d0aeb58a458145118f524a246e885d5065d029e2a98b35165e172c36280a7159e19dc46988db103e216c45a840f25b62c1407186eb0982147ca3387070a22112434b846d0916230459640a7965e1b14a2a86db014d154e2a98b37168a0f6c2ba94e28aa7154c2ca8b35165e515457994b711b622d4a2a8af308a62c122cac553116e2d0ca2a925515ed154e2a98b37168a2b6c33b857591be210c92e8b0e8aa7154c2ba8b2f159e19dc46991af2a6e2c14b3a8b328aeb0f6c45b9537160e2d042f486188aa7154c597965d1689154e2a98b3715b62cac1fc85cd0d5d154e2e586c50aa628c456745538cee237c42184b1163e497458144b1a99a19da239d5f316690cbe2fb840f0f0223fa196c82514090ae63638b6e845717dc20793072d965a12094c1430456048c064812904530fc43c0840f0bee022c98396cb26ba58444fa895d127e07f40569289065a57f2094c2a700c608a423985c1054e0cbc0b08e89113e210c44a91b10fc2224c410814305ee018c8c78bab149a209caca96d72ad2473c05981290d76194431786c70d7a12bc65082b9180d0cbe031822b054e11cc2e08e89113e210c44a91b10fc2050c67c8b9f1c2a46443918121083a0da41be832f17fe081c8f08c4c88e71704153822b00c603246878bbf1a560f6c0ed83732abe5cba153c1430e62048a114c1df03b62eaa0a1c22b02461e0403180c9081e17dc15384b1260e4d74b65815f13ea05f40d8811d0286077c15485950bb224944c5928925ce57f20a1c22b02461e4403180c90552050c2f08a5d14c2158c2a941439512343c6748d2b18de32dc2e0836f07fe552c0a188c50d9a1b0439382290e8a2112153c12300c60a9c0ef81db17561eac944959f0dc207945b742a78b82048c11580630aea3a2444a889f0fc2210c1538473231e295a2bac0c900c608ac0918d0f177e33a4a9f812b0fc220ec8c78d2b0f564d749838f4913ea0072115c1230aea052c09185750456077c03180c9033e5c042cacd2b19ae35e4694422b824615d4115814ba60e06049ae817302e2052c321422b845615d4091806301921d4cafe86e10b2a067c2e08e891126225444f880d2362210c4a1935d01c629cc2ce466d8b825eb22cacce9033e095c6a742e58e760b922bac12300c615d40ef81db2e022eaa2bac12300c603242e0822b0aea3a2444f88430b2a2eac92e8b808b2b17040648063024608ac2ba8e890b2a22548d882110c5e22548d8889f1086478492e8c328c5f020462c421185d607bc1f782108b2b17040648063024608ac2ba8e89112a1f84a11889f1086335c92e89788aeb17045df8a6719d215cc28b8c6e8ae71d4cafe873d0d1e0bac206856e84575c04091c0630192155c6aa81231a5e077c2f08023113e210c92e8cba8247018c2ab80c91aaa1784091852503b62f0c2b98597045631ca2b9c57309e331cc51d8cba8247032403185571aaa15d468985c11d1222548d8808118e6165c2e08e89112a46c40408c730fc2224c41081610bc22a5c5e1878710da5b5caca956902461c8c090812901661aec36186bd19da573c6108cbb05730ae439f874309e115d606480630aae35542e08e89112a1f848d8808118e615cc5e187872dae508c391812112de33b2266c5e508021d0426685952b39155e031855703be15d42e085e50a4a17ec44991af086e32822bac55700c603242ba862f0d5a17042f285970cda503462686e58a4a2aa2356cd0f0b2e10044278c6e8c5f076c2f285c1177e2e7c311c447281915d603185570aea17042f2866d086e18bc1f286228cdb1704223459d996a35e4643457583b617942e085250bf622548d88081129a2dba2abc5c100c603242ab857500c63a2444991af0b3915d62ba80c900c6155c7448893235e503444a91b10cda02042cb8c4c8cdb15d403180c90aae3a2444a91b1112646bc21b80810c5f15cc61945758192)) (q (ReplayFast.packedGroup 6 0x26d61f194fe930b0f8c36480bd1202489ca604983998e347410f8c2892fb14fc2b249799bce33fa211c40b08451e5629795da85cb46bc406882d05ca1e524bac4571a4925ce1b78cfe92df1a843bd496198fe0dacbd880b4929f02cc1e14935a5c6535427d4111890a1dea05cd53101c602e441c80b5082654c407180b910720e4c0b58935191a00640888be6927f148c6b94935a396177ca9880e3050244b41c9816b19ea00646148111813206a205cd1af101a23fc1fd8902816b105c95083fd198d015eb3b8411129e472c0b595310bbe24d437c80e3127e0fec1408619035a2af43758feb1f424f5417180f101ea044411e8ef91cfe02d405c805703d9253e5a8894f0bd25a2213bd31f04ed255e27b84f908c21314007494f961a18645a8493f979a18645c34939826e054c0689344926b0f5cbb049318a4e29a2483c5cd1b5923feb9f8cc690cf5edc43388248b17162ca9748fb8982114a47bc0eb0132228609a81a0871f02641c784288ad300cc2b48d2d07b6228465c88f71aae1ec437488fb1a221be4b9f90e911da0b744218c1f06e24a8247dccb91aae1ba41ed91cb2a62177c07186f92b8a244487488ed05ba03d44218c1f1dda091495048f79a5a228465c83db26ba4c1cb23859501c6057c6888789183d22866968c712c2e1b6c65c88a11aae1ec437488c18df2462a450c28107f64d74983964701c603b40b18d11115e220c5e08ceb02e253ba441c3db06d61664c0d46bfa39654c42ef86be8ad300cc2b48883114217acbed8ca691430f841f383e519ba2ec4ad68c5e90af4fc41f988a101a616a40e2813301a6190c444816910ad220e45b856890ef0f6cbed484f8d363492422c1f9208120f629c94152f6d20de1fe97be900b0dc4a5047b7874e026447b47a181c619923adc16d035116de37490e88ad300cc2db8d3b0ad2303465386eb2bc628d4b238d3719fe179c10f875a8ad316dc01985690b2a34ea3c8c90124865e0239fd21b068d15a669d8c5f194e0a04b238cff07fe28d49ae85691a6d16de01985b70d8a1cfa3c4c4d906e2367a38ec39f05ba026438e475b85a64fec480473f8e7e223c663473f8b2a0f6c2e594e311b6216cb23961328ea5d149ae930701da03ac0b181f1004a023c107902d0982147c9f947298b9651d22cac3a70b291036206978e8b2b0b749ae93072c8e226c07680eb02c6165238ec4772b9116de01986db2c2e16dc3d88c7f1c9a331c1ed94e311b6202446983fb0502180ca6088c3105a02cc05e82f9179a53bc67a40898112003a2dbc5b72c2600ccb0b888f1872326c1eb85cb2f5a237c421841706d25ecc1b88be701324d7407680eb026a06aa2dbd6470065165604a800e8adf357c1d5c39f01364732183c40d24c24e9448387a6850f0e7c4c941ed8f6e556a09ac135028a003a0f5c3e705ce049c39383070e521eec1a182870005029e0f581ed105900ce05380330eb608b4ae180e307562b4c5838403115e18bc57b43abab86038c1d540a7814e00cc3ad856f0c5e570c36d86c510022c3c37c851f0dd645a407c90e08adf20045a240a780661d6c31780a687571b9c2b783ab0b6d15be3c894e311a6207c2ca43bb87c20f9c56540a7814e00cc3ad87af27fe08b436d856f077515fe23791568adf1b1418ec7910df20c721ddcaf715a62c1c4de8ae4814f00cc3ad862f00661d6c053822d080e17c4ae186172d9603ac3d788ab27fe231c2b78b4515ee2b4c5838ae5162e5d7c0d683e70dd60a041dd456fa816055c9ef86db0e7e13843d1975f0d1655c44fa862b01c2119405082130d5215fc362871d017a15bc57a471d9e1a3c5472a958d1df515fe5638ad5158a1b24568844b0d3644f22b7c0bd036a2bec2378f7887770eec59145538f8615fa197c6cf065e52da238d6c7296d0cbeaef88da841353dc46940338eb600cc1978b2f28aa2c1c56983fb07b21bac2a98b450df25cfc47288ed2362210c20b9569239e1aec391820916460dc41b58ae508e22c5a104c723160e0feca2a8ad307b2105c2f8840b03ea4b6c0e98b1701d60c1400c81f315ca082416e90408aa72c1c2f8935d260e103c3d4896501da4a24acc94032db62c8c3a78b3f023615bc520432f865e1d6c0199455160a2b3c2a98a29166d154ea2a8acf0b9a06b458285f126ba1ea46e880e328062ccc59885e70982154a197c0330eb65154197888f161e5cfc47291b10e390cbe3ad94550be21ea44b28dd12512500c19785bb111e2b245858b090982179c0d686c510791bb69508839101a2084376466589821b9c3d044538bce546a14dd73f15b500ce0198b2f15e62c141f2829b166e0cfe2f597da85372c149ae80e30a3e5bd2019c75b014e0f6c2298af7160e1b1c1fd828105362d14374884f06722c8c384833f100a20e44699523118628ac8f08789006609340f193a724921fb214dcb0707f64d7407186eb115e1f2c56985190535114e3628845106e0f6ca7188db116a1b142298664908b21144478aec908b1d6c28883db29c6236c42d86c50b96223c4228ac88a232594288484f960e54dc2058b4125b617a435f456981c6179c260851f0ad1211e406935d01c64b9241bc83715fd211605e8822907b14e4a3c4837aa262bca412c5e70982146c49846218bea18823c7c1ad280a14e42ad47878802247a3adc75b0f0e) (q (ReplayFast.packedGroup 6 0x2bf46299647071e472cbb68c7f18ee177c44e87988173104c1bc836b07aa070c02381ad174a02e456c41c3af662c3405cd6470171020e1ea824903860fec95089ff107220ec8d780830411070e06d8b0d03860ec4b099787033e32fa0e1c3d513fe105c8cd81c284930f541248c3916ea0fec0ec89ff15fa31dc04c83a7071e314c0d58961028e06c2124c3d504920fec9508083107509265c3864503b20ff405ad613161a591c6634057816a0de400b805701b62c341248afc80af015c61c968116e9015e1bc805704930fec92e979d1075015ebd98b0d2c8e015a05ac017083a20ec8d89491107246bc17180b503861dcc104cc7704e25cfc63f41c3997e09c447f40b5883a20ec3f080b516ea173cb6b83950242286c57e40b58ee623bc5c3404785021b1c02340838d8e0a042cc4047808e0be44a093ca80c3127c0414047a9ba0becb92829c805f13dc932845f0de9005e00b8047005e0b7c1708bd917ee307c5f38c2907ba0cfa017c017005e33ac66e88b719e900be00b87b10ad2011c53182dd14da585c726806106f2317c6968ca71a7600bc1ee94b70502100c1044061ac2e01846388d2d07b632e42a780b5050206be2cc883a80c3585c1f085cb035e1e3446988df108602d462f8ca712f234ea023c017008e018416f8c4518e230e463f83e1067d018611e80170ad225cc0308ceb19ba33d41ed85cb0d8a60ca030c23d05c6005c030823d0ad225cc3d881c3223a070c11e856912e61ec4b12976d223d070e11e856912e605fc1d483e1035e34b4a508d56835f0f842e5878d11a6237c8d78843016a329c69d96752f05018611e856912e65acc1ea80b5107646c4a4886c51aae3544bf38906808f005c14986db2c2e018402381af19d6323467a83e50a7652da0d7c2932c2e1b6c0fc9063035e10ac1bd836d0066070c118d53102d624320e1cc9b14ea3442023c23d042a4834bb68046835f418c215904c80c30a4cb0b86db047a15a43d8817f12e644741d4806120c607e46758cdd19ea4be42e5983280c308f49f393e527023e548c28eeb030609247dd83512141011e11e93e527024f8c8c18ee704924272017cc5f151234b200bd30714a2093c24281c3035e0b8416e8a6d0ad2585c017825d046205ec0bb85692c2e08c417988b90bee103cb4787812bc21d4c35286a70ede45ec00b92ff14ce1ad45518061008e067c93788a70497064c76c404782fe055c2b0824b008e34b2125ca170b390186b0b80611116167453742318d5e4432017c24f035e0b8416e8a6d038612145289307005e226c11892cf2bfa226c3c086f70d6e0d541fa819f0e721dea123cebb1fee06347b3402f8ad2585c11e85f704f24b8c01786af02f605dc206935f096e299c382851b14d60de4675402f9d764454783910520fe43d432684d1005d06be0e1824f260e06bc16f86db2c2e4d74125824727ca4d0c819424b97b2307c5f386eb0a3e15f2123c247049659243148214835f070c242824f14a24c1c2fb840f05c60944b47964904da22e40d7817b02ee0abc9c6953313a10abe20795e10ed24d041af83bf058906be127825111724c1c17185f7081e5a3cb24856914c6070c1a082af035e5d52136c40f0f020adc155865d07a21b541ab86b12bf909462b482e314c6070c983825102ee09b496788e32bf909b6983824f038615a41718a6304a205dc0bd8973090a103c3c08e85271a18ec1ab95fd26be288425b8a6684a3093c983840f0f02226c742863b02360d5c31a41c3849e4c1c207878103860b7c16e856902fe298c1d495e106a20d3c3ba863b20b1070e1288485049e29449838aa105c609b40e1448581f24d720e1d6d30ad20da424283912c2e103c3c0931f144612ec34680730dee48b435b8583132216ec17a83d107a60fd40e19315152e584ca3a4485ac2e12145344aa1a60e103c3c0842b084a4d74acc9289153302b4be84251a60e103c3c08a6d0db60adc15582df07a215a41a7817f0751093e07a935c848f2a84127824704a23a72127d097048a3b8a125ca99049e092c1268ee2849f3aec12791149533413482e82511d1d298e54c8a6295473aec882849121f92a8688a8ebb049241fa54fd6711d992a663628c1e951b01342334a698976288e5468a6692e729a45118c0c8d5f1abc4b98cdc8b3b0de46228ceb0b3a323254bccdd19fe20646994739a63e58e439c4a8d8a464572544cca714eb0a045434a6f9a5a149c692408d812602340074a6d85ba1b6a535c51f1a5929a61bd837d19b9299e6588d41111e3492531cc0d17ee307c5f383fb07b60de4394406d820a01b47424a61822a4aca52ed5012c1a0412152c2a510fe5eda52ccfd51d3206347aa4a57819e580a528c0f126b9293e176864326b929364fa92f08d5f0dcc1bc8cd08b73412c35742b5856a16e2483c3fd120e29340ec8a17172e0f54b4a4a4daeae5a345cb490799722e1c4838c8c9483023c0d541ff89b247120b3d52f02ce190a08fc1f10b4e16940e981d1078a03b432181ff023d0a962f482a494730264b8c4a3187263a5a514d2e32fb9289e178813728b5288e1bc8bf6942f0de40ec8b96941303444ab4a05a5e64e040814a019402064c0c48e6e94033af40c38fae93df0a0414b80e32b8e27bcbf1407780ee146408249fb813247424f7c5192a39274e4bd88e52995) (ReplayFast.packedGroup 6 0xba2189d7db15a50c161ed83fb2332035c21b88e511da46c4421866d1c2a105c35d8723095e07d439942ff94f621ba17ec4110bf21ec437c829485630b7415842fb8bc621b2145c28b268900e62fa87370eaa14fc21d803913ce1dda09ec7370a8604f499442ef8a8a190a162c24303ba0b1408f82ef05f328ec5bb42ef858a0774159811f02ce2dcc1cf85c10bca111c17742f390de35f45df42ef91e6192c53d42c583ba077c1628aff15b6021c4a58b44858b07740ef85e50b820acc5638087122e2bda159c6f103c907061cf81c1267e473404c9384823f4764a7780cd0182047a0b3c167028a059c0b6808f03450abe2e182ae842346c470a87230cda1aec3f085c104224644c0f8bdf024202ccae742af8bc63722155c741281a21fcac842a386e220da14ecb77281a2da2136c517185509764208869088906661f7839f08160bac2af87352c6e066212ac39f0e6e20a4a1d877f0ef20bbcba342518a5250d44cc4249a33e2c3a121c5c10463557c92e422b840e08aa111c7371cf508862f083f907b617041b987e6841302640d0923b01da05a498e41ff8526535a0fdc781081e4a24acc935d15324c1a0d0c3a113ee09cc35297ca826f173c1ee80bd026e52dc46988dd105a1f1c17e4133813205ac0d08133027e1f620f1c5d7126505960b28a2701a104de36780bd054652da03bc3ed2fa9015e7ef82231eb1005e00b805705be4864170813700ee31145cb8c8d17ee26f467a4077826e015c170801724320b7c264976d03c6273c61c8bd916ea173c63f83e1035a100ca1288e511ce23a43f091b10ffe22d4ab491cf0d7a1b0c39381ff03f60c1417f830b0f7606f414280b3017e1f5c3da82210d32244412a870d01c601da0ffc01700ae4864170813703c60b7c5ba8c3918fe509447291b12ad21aeca488c7703fe03e407889b100ba148c63441ff802e015c90c82e1026e5db40f182df187231fca1288e52362524463b85d717b21be420381d50b5e07e4832842b209e0dec1b68afd2a62314a0fcd2f31269078e0f181f923c2066c46986d9185107e65b08bcd03f2509440388c283c72f9c6638b8703f250bc8f083b32949070ea48872b02620c4a09bc05705c2005c90c82df049e1214550935d01c604dc5ec8b6117ce22bc1ff97011801066e1ef94d2826f1eac94493cf01ba28a455b40dda61a18a49094057802e015c66e83e103360b7406b9199194e30345d885cf03c6038c07580ed01f203d40e186eb081e4c1c0ff86bb272a112406e8d3329221cac09888d311b2203443a82d30ab2087c29b853919fe552469b40dd826e03742f386211a6d07fe2fb86eb0f1a46d446988db0a46203445a8d2505a61c2410f869719fe54dc0f9840d08b24d7c25b41e380ae005c0cd919917620b746068cdd26ba070e69d87b1194e1bac37c942511ca23a48d888b5292255a469986bb03861464297884f0e19070e8b793950a4625d20cdc05719ba005c62f819b01c603ac07c80f501e20b8c65382810dd6070c69d85eb052d070e98381c31762036c1388b351a6635e440c97131a6d070e65386eb0f96148c69286c723c222bc46988db07fe203440488b519fe0b4c461870903e608740fb869708b209e427b84b72ace5b4a0cdc05719ba317c9ae8d3b0f621b1c37385eb194e1be414084032b8a393c05c88e4826f499422b84bf1a4a1a6c29185130a5a1c3205cc3e12f4902d61f091b11539017622b805d250d015e02b8017016a46645cb80b9026e076458d8cf5191a0fec16e80d707b65284a2b974511ca54c48e591b101f255a435d947c826f597467a40b980ae02d464683fb002e46645cb82dd17ee0f6c983815f26ba038c05c81d91636591cba281ff19a102e602b80b5191a1214375935d01c6093c00b9199172e173c1fd82dd17ee497454a88390d7620349ca82d3271a087404f40b580ae311436383db05c632341fd80b50dd602e467a85eb297627bc291809d19c902e600b86c704e24d7467780e30b8e240c46a878c816b32341fd8b9723c2234c04197af19e9020e9ae80e3115d017626184f72e4e0f0a02bc01700ae0b748cc805d06d20ddc1bc974504622ba202ec057002e020c02e83fd07f6584c5c38cc72c8e0764586405d87aa27fc20b8839104201740ec81c280bb105c41d91b1107202d43d8805d239e55a439186bb017252845a840b9817252846ad40b981ae1be4bb6911f1e3606d47cc81370336051c3218bd3039e0ef41e38260816b0b74983848526ba057c07180eb016a55a435d939501722c345748b4909b203740f98b288173057cb2381f108c206da05acad92c8e02e2041c01700ae107441c883b10421f848d8949103c6020c1fe83fb0169078e1ea877d03870174983815f090a093c2fb840f0f020b745c38b61178a175c1948ba502ee05cc13b8a090da20adc15582b32d1e0f441aa834f1d09020e02b80830f621be4bb690268107107441d91b129221f8441c801705ba4c1c242815f0106591c0b1935d0c86038c05c81490d7603740dbcc23197e136468b40b9970e2d8426c8ba4810752441ea8ad91692052412196d711f21aec3918121036e575c9c6928b16750176a508bcc80af015c00b82e3047a020c1b583790826070c36380b90366036c0f18b0d0fd65e7414086eb0df6203c45982d105aa017433d93348387)))) (q (q (ReplayFast.packedGroup 6 0x322c64085e103762de406d8857190e252c61541bb8a4a0fe42e182ae8287008c05d8b0103be050c0dd8b79233209b20ddc0bb00462c040ef85c3232a22543f085fd03ae227c42182bf1902284c64595d317ba464409083d9037602cc449881f0a4a178c0a185f7081e1d4c20683910dc2145caa685b518561c8c35d82dd2bae161cbb58c85077e24fc1b080e3051607ca0ebc0230176323c1fe81d7052a2de406d8857190e30ac189c6c928e10a5605d8023044a323a0ebc0bb0046323c1fe8b0103be155c0eb8b792332154461541d783be299205dc0230176075c0cc829526ba038c4478b9110ae1bac29287cb18810a5605d81d70046066406d85e32c8e14943758b8b260e057c9ae80e30b821f2c5b3859507622d5a0ebc0bb00460a540cc83130332075c1fd8b9110ae0c6e39294708627178c5cc8ced10ae14749428c46852b02ec06d8023082217e43d88295143a2e6214ac6f903ba0a52121c0ed01d659640a9843d0c8502ee01180bb0286223c58b40bb833202ec2fb802304862b2c8cc80d50bb6276c57780e30dd614943e5424383be090a188c5f70f02097629f8e7309861d4418486f70d1a162205dc0230176048c58e81d7162d08862f286e90d9248420ebc5e510ed02ee0cc80230176077c565919902ef28ec57740bb87f602ec5058cf30bc21bca05dc3fb0bea02ec0ef8b1d1596466406a85db284a1bc457789db11d20a04b3e40bb87f602ec2e083db0bc654dc4af87e68177179405d8579284a23ac43489a71726466462140bb8a7e01841ed86f12a9247d45c583731595014e076973c8047014c01181d704ba047c05d826f045605dc5c28b8116f62e242f08a9a82ef09bcbf78177044109760eb825d062208a40948ac88623048c5838b0b0b7e1784294831b0bf509760eb81dd07b204a458389a316150956a068b0283af059c064402380a6008c0b381d7073e095420785f726ba4c1cb6580eb03e204d45204255810e2e141378b7b082217e45c487410a4a1e745c187b102a1075e0eb822b881e17dc18841d782ce09bcbf781d6844307742e184f31989075e37c81dd082217e43d8902709a605de2f0837a82a307041f782548047021c02981511592077c0bb8b850bc2075c110802316f622542b991b101022d920ebc08709ae49c4ad2417783be021c3e9825d0e25054602983af03ae05440ee8413112a227c3f08843232205dc2b981a7025a084628b8aec834f145c61a417783ba069c0ee81771376225444f87e1108611048c8417799321d943f88cbc82a317dc39b821112d61cf43a98389081a0ba40bb868f060e034437b81510d6e0c4c0f9421183ba10ec209889f108608440d3cb03034e145c56e822b15d908462f181dd057e149445f95d3042230b20ebc1d70842224c44a91af0fc2110c4b8854a83af1cdc2088445071207742e185f90f62075c4fe85190a5e22a4c138cb2888b07742e191952fde0f640ee85c31126227c8d788430832110c1b984f31939075e1ec81dd0b86108444a87e1236206ec05982e9088a0ba42eb840b0cda1aeca3e8a0902ee075a222c5c303ba0f6421088950fc206ec05991b10bae03b44ab86bb0cd90ebe02983af029e1e042fa83d903ba170c3a8830905fa10ec3f091910bc617fc44f88430aea110609682bf192d10ee0ee85c3309d0ebea9b81dd0876464409084211126227c8d788430886088c15f83ae88770774215c5c330a110860ee84138b8646521d8c4d912a10e86048810a84df102c1759531070e05ac74b818111ed014e137805286f7077434a426f8bee103c1378311a6ba4c1cb6580eb026a07c4047980684df09bc06485c1045204a41bd888f15a508ae1f7839d045509be13780d723320fbc2fb840f0f020fec2b983db03320e8412181df26ba4c1cb6580e301d627d43758311128a1aec13f84af05aa1ccc22043a183320f6c2e0857301ae46641fd83090dc2090c0ef935d260e03ac18881590d76295c25784850e661fd4c10437b83ba08c21b3d60b06290ac61ce82b086af14bcb94426f84de0324114812906ae0d7a114c14b04510d5e2e083fb03ba0f6420d883b23622664c218af684df021c0cc826f06ae077c1afca3b158d0d5e1fd85c10de61784c218b7284df06641fd859f06120f6c37085c104de077c0f28ac6868314bc22743138c864d12147c3090ea214bc4c88305268e05e406884f708b205642629345051e13e421086f6860b14bc076864301a2228a17ece73087626dc92c931085d305cc9ac414f881e5bb44f8814f0ebe05ec1b38385279d0b161fd812901922d145a78adb0b7e14a42f082af83ba3aaa112c3d912b506661ec81dd055d014e16284110bf20bf40ee8053023e08941cf8199174e1ec437c86eb21d2447c16e837116c5089620885f90f620f6c2f2811f07de059c0cc82550df20894bed8bbf173e044c5de4225873e16dc16e942511ca46c470a872302ba14bc11241138e8214943ce405385fa07740ef805315b617041ed859f010e2d3c5a285290bc250d4a71405385fa07740ef82c5082217e42f283db0f620c140648313045e0ee406996c902722224321971502fa5abc0298071020a0f6c2e085e503be0fec2fc86f90a6a121ca1286f111ca23b48ac8eed21463c6c7988e4f2362210c284861d05921eec40b8e15082e24f43e681130e2a) (q (ReplayFast.packedGroup 6 0x32a4031c5e10c4500e614a88dc803f01b4011801f1602018c011806d003e320c580921916f2170c0ed8517232a30ac449959f129a46bc3d58c812996323a00fc01f0226101c1f483990e6210b409182df02ed007e01c840707d20e64398842d05be05dc0438731080e0fa41cc842d05be0a3c2e181db003e30ec3738525232a35a444a84271859007e0438731080e0fa41cc842d05be0a3c0ed85c3110a614400f81a70e6e104c0eb8894851f2e244678b6482ef2c3c37381e515d9050e2f194b48073021c2fc8b0516fa076c0bb8ca90f6217944368ca30e6e050c61781f5192200e42668ca482ef2c140438b7d03b6050c61780d70ae60ac46488be106ea05dc651873705fa32942098161112e1f8c3ee8121032e575c03d8c9e82ef0bec5824143960a076c28b406380c6321a089cb0500c63282036c0230bf2044c0a18177146a4d7498380eb03e2023c036828f06374c1c0b185f7081e5b2c9ae878105521eac3a483a524f208144c585dd2d850a3e9ae80e32c8e28d466d8cc919ae17841ff86eb1b02218c43591b1102a240c61e885714a506e624282e12fbd01b60a185f7081e05dcb65930702c603449ae80eb03e2023c08981b90f560e943f993ff24f2567ca1b80dd090a0c14514806700da28ec5e741b982ee036c0898023171a170c0a185250dd628d466d85e12c8e3324983816326ba038c51d83e7187a16545f6821f236a0b4c35d8813060a217449f8cd482ef050c08981b9051e1eacacf812902ed0c1e25f8a42851f050c0dc85f724324c1c0af935d01c6044c3d5975f0fe620049ff92792b3e226c39d86e10696117c292817703b60d144cb41b98226008c589828f060e46645c681db0b86035c1f385e30a4a1bac8ca886d2456224c44a889919b21aec40f887b0fc246c442985d703721e2c44381210e46336caeb973519aa1124237849d0a1a060c51b428f9626018c66b41438226050c147831b1476182c623431b82860a3c08983af0c16100c18d43af82860a3c3058113028648642f2851b06950c9e29786fc851f050c37c8113064e0b7c1d78b1d051e2e640ed86eb1fd50ebe08985e5075e048c53f8b16875f050c90c94250de223ac434814302261be419383eb080e0b7c216894d074608cc1d785c3232a076c588965115bd0ebe5ab965117150c9e193921902462c5c29285e3163a361c5774327864e28ec6234327875e038c1bf942511d621a41938a3b15de26ec5b3432796320c9c5ca43afa84a23a44088d8f15de2d9c193c5250b86076c19341438226008c0a18cdf08da30f442b83af171911b62f2846d171a146e2e18a0c8287044c0118cdf086e23ac43488e523622c4c09185c1010230f48cc8143171913564dc952e88db036c5fc8cd688bf2c645ca8bf5199e076cb6a413b833e127c09d81cf2d5e04121a5ca3b16cd0c1e51d8c3c85b312fc739428f963a4664091413d8e1e4e0474a4113822608ac09e422985b24d7cafe4207826a601a09ec11300464d740718731060e04f42f18573040e1bac2928b1f15c2087c169814f852a204a09ec3070e624c1c9ae80eb081e17dcb65814f045204a42b98207113627d40be895d027a117c0ed8731081e1e0429685251fca093c242863b0cf9053e1838731260e4d742cf80c9029e0c2417e834b040e26ac22f81db0bc646542928899116a076c18486e110da16d428d86bb051d117e5cd8b590a4a14a424280ba860f1cc4183873108da08a4094845f0882135439b83e703b6170c2f0935d01c626ec4498895103e1f848d881b90242575c0408c570dd624fa26ac44103b61352236c7310b3e032417e84411356076cc2791b10bc611b2296cb591812209c60542fd8bee1e04184875105f9081e2b9889b05ba081a294c21f2111146e6048d210a131a6c38644f9946e143226ac5e113563a2444a91b108db1104436808118b5117e51d8c5c888328ec5b54207840e0e7413a88b926d211da183ca3b15e509b61c48753060d044e011826d0226287419e815f080e47fc16f95c103821704220839688b328ec62a44418882113e51d8c788883149437585e10bf6224c44c887b116a1844385870d08da11bc34b8a3b0d8a31ac639809b2e450e5e51d8c7c867b101c8ff8397263a03ac07680f51141054651d8b688227047c0898bb30b8606b40b38d3904de3404a9a86f90a4a05442b78d2f1a6a23ec4a841518a4a1bac2fc87b11a7254d41cf815122de447c69a852f0a72349c2fd846f112621ec308833d2fd1044e2fc87b104de14940b38151023e044c2e195350995044e5cd8baf02262eb221ec5210bf50a56434885d234e17ea136c02304da0a5421e8a1d07d2101c1cc842d05be0be214ac43d0882486409184070732135414a4441a432048c2019219080e0e6426a86f103ca1a4457b443d887a2b3c0438b2f166e1104222caf30887100c1104441a832021cc0b8b2f0b3e2ccc1178b1f0dd214a43a08792887b17040918087176610ee2f28a0c884317842fd43b1819206fe2ed9353037e072a01cc5f500721e142618e7284db008c13683b1075e2cda1d8c40707d20e6421682df052a0ebea1288eb10d2178c2e194b0852b28ec57f426d8df2076c14c41d7a3621f841f395952dae1e3405981210d7626fa0ddc5c30287076c8ca40bb843e41b2011c0230176075c0a18a352c8e) (ReplayFast.packedGroup 6 0x6e42d1414380460d1c01c8a35028632f40cc8d3082870d1c01c802302860abc28b8c5a855f178400f83df0b86591c0cc82af192d0d1e01c8b7114762e0a01cc1430072007cba687e1112a16f48ca403980464d74071801f00721662157c3f92501008e1a3802307160886205844e80470d1c29b822102860abc0118ca318b60a0437886be8047007c1ef81ad004654c407191cb0bbe05ac20a86f123ea0ddc4fd8bd4882b195c41c883b101a0e4c377435da39616bc2d2816b03021f64068808f260613d2157c3472396177c29b85c30442146c6608d3507f60abc1ae85210242267c1c98992868f050c1108537068e14dc2e1843a868f06b400f8347082a34d42188ca2882b007c20a858706d615e22c3d143078a05b4a9785c313120484a828443034510560d68cc118f2105468c4347803e06b42c38d3519460d1c62d4587835a161c6ac8d1518ea18c465e45878b0e17f42bccc4f0af2325a2fed40d2336248a2c3c199198114de11085fd170508860a1801f2efe0882221c08f0c85088600f81430bfa1f045c44143828608849ae93072c8e28d400f80eb03e2023c2218537035a07742c385a31a2a31d409b8cbc8b47161c2fc85e10636168a09bc28107fe04da2d1d35d01c6316c4c28ca28b0f17e418d8d288a6f110c110964702862ef45b88b830b0e2e82221c221260e4d7407581f1011e038c51a81430bf2110c0ee85370b460c6c62e8ca50bc626122d1c31b1a55110e110930726ba03ac0f8808f146a591c0a1980f08862e145d18bbf16e6161e1ff828126ba038c51644438bc64c1c0af935d01c6591c22184470bf20c6c5d54443a60e057c9ae80e30886111e28e84c10bf6224c40f887b0a26599cac84443803e10445b7862d29662102110c143088e08840ee85870b4618d4ae08d4f18ea110c65e46359a5234c4a9780e3124e328a2d1cd352b8235622c3c4470286603c2be85870bc22a4a2c3c5e1141a32d22becd53129631e22a5c36b106d111e0a1980f0442077422385e30a6e007c2a595c10afa14742fd88950fc250142658c368afb283465b454bab8231f4a728d548a6f007c26ac13104b5111e223854b09aa54c4a9b80e31a56249c65244d5803e06b42be853718ba1354617453792c617940d694050fbe1fa48d787971c121cec2f282630b4614dc464457d99f231644e98ca08a97111c0d6851b1a72318466f95372a5e450c1f180e307ee161c6544447888e007c2f08a0d19421e3c61744478bc2146c6978c6119be50143f08895292508860a1980f0a965704110953101c6149431a85e30afa17ec4498895235e207ca128a8b170108860a1980f0a9657042238ba317962efc5b98b8508020882223c5e30afa111c53d457d931a2f0a2a5c143003e603c2be854a8c6b2f2c5df89271709152e0a1980f0a9518b61ee8b8117562e7c1b592a0828717040a146238a4a1b9c3c9414f8dce15ba0a1c143029e06e628d801f074a1eac2199289090a06e439c85251055053e0a1814f087718b4311843a889f05ac4fd81a91d2e023c17887d8887710ec227462d803e57043168c35197a1784292943523c118b639585e30a4a5532311c583003d1846496801e83cb331429281e4829f007c0a785fd26ba038c01c8a3b16e100e62f194910dd6149401c45fd85f2509447291b10bfa17fe0408b708bfb0be4a1288e52362524400f414f8b32007a0a1c01f029e07740a185830b6b28ec62d45838bc624b2218c58308610d1e698890f19f5054651d8c608287007c65181432921053e0a7844116f9053e00f81512a62591c0a741518a360fd400f83e10a961e049ae9307081e057c0b1859907f60544173836b082e20e441083470e7657f42ced31f156916662f1892d1705165604c97c68b0f340463082e70dd64f5a2c1cc5b12f633ea2bed531029f05ac07185e30afa053c26b88e911da204442189fb07fa0f5420b837716aa363c5a9414f8bc62ddc5c482810a4a0fec375814f05a9152e00f854b16e22eb45e38ba1170650941eb97ef06d6470a2a5c5e30a9615f62928bb309962df22a5c5e30a96135c47588690a4a49fa2a5c01f07aa5fbc2f18ba70a4a0dac20b94331081135ea1284d68537077414d44b5819204a444a91b1096a152a2bbcb6d03ba315a04bc145012e06aa2bac4c72c8912d64498895235e46c404084b488432bfc52d84208a87150cb88456f87ca4b5a2b4c1ad0d45158620086648abf1b1463945598ada22522abcd2f281a33e22a8ca3f173d152e5a094b715f5150e015832a8a77170c2df8ad28967115c29784b28a5b12448a3452ba40623ca294cedf1cda15dc764451b85ee007a266c5210e0912d6578940d15fd11b604684b488bf01cc114444583fa0712213c62d0c521d82209c09d0d4e09f21d7c55115f10dd65978445166d0d2e51d8b72868b14ac5dd4089811e022217ec2811122020217dc12916810ac606b82c0851f04a4599428381360a0a12ac5c10a5605dc2fd879f185908ae04c948082ef1704040852b286901b68d782548047495461a401f804601b400f8177190608ac040860b185508ae2e0814282ef047c137816702ee101cb7d91ff05be0a3c2e081d70a4a17840f285fb112622548d791b1281a478461641e58bc22aa461d41d7986e134c0f2417782ce09bc08f8b7d192232942e1822b0227))) (q (ReplayFast.packedGroup 6 0x1184031805103f206e415642ff872e225444f91b110860e2c17f453b8bc60c4a128c5cb04a104f611e813c851f032414745378bae255a27ac5d7141113c62e2893088f736dc79f41c387be070a22cd3c10b7111461fd82d0889f179c49f439b8b8e51da045c85701150e1e205838685f7032417d422b873608aa21ec5c92dbd0ec61f683b0887700ac31d42bf83b20afa18bc5c7062d10c62928032821f043c0194415825214ea0dfc3ed037d0a9e0bf82a687bb1704019428b803e3232065c0cb0515048e0bf8122825305fc09440d982ea03621c3c3870d090e3e2f1801f0b821494062838f0bf50e5e2e0825486330f544768843063203145cf438f913e210c44991af06f6135cae28b7c86f70dec5d9438b87aa0c621bdc3d506322e9a1bbc7ab22d90d1e08489390a690d162f0817686833c0c8684321a7ce4e040d5431b8dd227ba18cc3f930790c4e29088ca8617218412a42ffa9222e8217ed1950a7e1562179c8eb10d20952159d4052c9a26d212ac5e32961090ea2b8b9884434b840ad42099efa0c2c8b041f9acca48ba0f1d54508a1075e3628c588373150418c922e80c7051c230856a80474c1c9ae80eb03e2023c20785f72d96054c0b18165094608140dc81e3074e175c06884610b6607e4028400b80164c1c9ae80eb03e2023c01181650946146c2fc806303734c1c0b1840f0bee5b2cb23935d0f020c6c10283f50b3a5b4a031c00b260e4d7407581f1011e103c2fb96cb0046054c0b180d108c2018c028413791fa24fa031c153040a15ac1d38320801704dc031800b0046059425180c51a1e31443128ba2826f04dc00f83e10bc2018c00580c50372075c31297db1859075e64a8a3b189906e662a8d13193a02f417e413780c6002c01184a3018a2e9c2a888d3235e29ea031c02302ca002c031801f094606e409b85e507c2075c63797db186d075e20085e5035a007c1f082e703ae52dc46991af09a61e620ebc6a3196d04de0d68c7d1aaa04dc66241b996e60bcc5c2406380c6002c01184a303721be436d84f10c4a30ec2af984683730be45c441a186d651d20b2d52f01da03ac0a9816d0d120aca062c3930441002e28d802302ca06e406281d7001628ec628400b83ae036c28d8023003e05940dc80c5072e100c1f085c109a6382417f88e511d20e948d888b500161e2c3918d8918ce14942848bd705c206844b7820883af008c06281b90a3605940eb824319310316159852f0189090e4828c3683af036c662824317120acc0ee8340837306e40eb85e11421018e2e0806283cb0db496041a1874a0264170935b034106e601180db0a36059400f83e103ae06e42f086f903ca503412a8c930a4a1b9c04d84570a5e12f4005877522dd07962f085c111ca46c48e7878d0e461aec3ca86c704aa30c20dcc5e10ae217040dc88e511d646c4434878d0f161aec3918795087a2dfa0ebc3130a36008c0b284590046146c0b2831301b6007c2f0834503ae054437c81e50dd614941d280230a36007c0b283e10b8217ec887889506da46c45ed878d05c2082435d86a12d4907961ff82e7035a0f8454141d78b8210440ee81e50682075a1a2c0db05f10c4e61d85e10b821b920b2c5d7239654c40c0816b071e16bc0758165144e07e40078153011e5e52121cca92b823312062d1432a5e0f14121400b813614bc02e800b035203140f842ff8bc60b9c17f8d3918ba2ebc1ee856885ff0ffc1ea836b05fe380470442ff83322f2a159c53f0b150aae0f2864103322e720f2c199174d075e1ff85e107aa0dac0eb87e703ba15dc31e8b7683af0dac1ea83ff0bc228ac2a5884110d20dec1a285fa82670f542a54023804604cc20785f72d964c1c0b1935d0c8604fc0b8861b03ae0794155888f0b690aae01180db03ae079451d8c6c83cb008c099840f0bee5b2c983816326ba190c23d83d3027e05c430d801f01b617040eb9647186a32d464b8ca30d9e0dac1fc947483af008c0998a352c8e036c00f82a903ae079420785f72d964c1c0b1935d0c8611ec1e9813f011e524439588d911be207442181ab06d20e9c9508c5d19fa52fc60541e5925232da0ebc5e10c2104ce01181d703ca04cc06d8c790ffa31b20f2c02303ae04cc06d82b30af904ce09980db198230d465a8c9708020c4a0ebc0230266050406d81d703ca31f461b8c6f135231420f2c347003d075e011801f028207940eb8bf3072d075e0a081d683cb28ec0118133003e036c0f28929192907962de82ff0046036c0a0837707da101c42581e50556057c1e6931d027e190a1bbcca914fa328217fc0230266007c0a083d505fe0ddc63c8c750a96313a1bbc133003e036c0a083771a2a32f46a7836b0c050dde099801f01b60ddc1c58d1917f234321c5c3d506d6152c3018d5286ef0f54660854b192d0bfe011801f07aa04cc0a082ff06ee31f461b8c510f7e50921bbc133003e036c1a3c34717e624a46394347987630cc53e8c2c85ff008c099801f01b60bfcbde894b17e6344a17fc133003e178c17f4133a396060420583930b4a04cc74b83bf05e21b0217fc5bd2fde0f5429285fb1126227c8d788432e7e105c1b58c9c855f1f8494f41b985fe29ec5c2414387f60ff45c44039976650345cd4023804628d401c8347028606e463a8a3b197906e6208935d01d64c1c0f8808f146a) (q (ReplayFast.packedGroup 6 0x32409497010f561fcc44d89f52b3e10cc94493ff0e761db4070821306d21b844ef826115c90d9617885f7260e050c06481290862146c5838ac909821b14b8087ab0fe60d9452684330ece187a178c14300da0bc40948431168a2b6c1bac6eb13850bc60a18225825210542f18431099501b60a180c902522c1c5858b0f044a5e044a6806d11a504c60a180c905e21e049ae93070bee103c07580ed08be0d742ec819f0b2200dc4fa892501e603bc9de88b9097604c21aed35d01c604a42f182510f220b12178c14305e25f9c0cf83138bf21ec409484310df20c4c5a289c9161d0c4e2db82198252086458342ff82520dd458242fbaa2a2bb2178c1430252094417882aa85eb2bcc0ee8ac685e317e43d8977104a10b1e59981dd15ad0b1656981dd165d0aae09482c5166d098e57f8afb15e61fdc578426184c2098c05e8f0484c72bc44ca82e707fe1cfa130cac7132a490ca5b425195920774582410981da4c740328108844b2b243128aec843303240948b0515da1d1429594b6841303240948b0b16662bec17d875d164e0a04367888282a7054c0ee84a082a7147456941438016182c0894137803e5dfc66041318b6616a438c982e8227002c0a980d704320b7400f82f704120894089935d260e28d42078485049e038c07580ed03e2018c21f85e30286170c12881310a4a04da128c4470a42327a089c5f90df21ec4089852f04a2088637c815d1951044e00580d7006a044ca9785f50b1603e407a85a70b6625dc1bd41138442002c2fc87b105ba089400f811302621bac6988c091a6a06e467d42258726102ca988a3101f20bc41ae42218016035c110809b0a5e115c1e1843909ee194439782c68443059400581430b8617e43d886f9003e0f7c08985250dd645bc08085d701ae3c6c8b79027236a06d407c86bb1f32032c0a381f1039e07440d483bd078e16bc13084fa841308640a9800b003e0bdc06b822126ba4c1c2079647049e03ac0f88063028607742e1822507f60822112c2ab028508860a181dd003e170c06297ef04130e5c8ca4153843208840a185c3003e054c04d820926ba4c1c51a80e301d603b40af845f03e2178c20c42098442178c0a1801f0a4a170c22185fa82a7007c29281430b8617e429a815304124d749838a3501c6057c2f1838e841317e437c85e30f62089422341538bf2002c29a8035003e0bdc292814302ca0314131935d260e17dc2078a51049e03ac076816303e2054c10296d3263e262c17a843b20ae0144934820884c717e429a85250df2098c3d882258dd645ba110c225018a088400f42258bf214d429282fe843308640a185c30016007c9ae9307146a103cb2382f701c603ac076816303e20094047810b0a3208942f1842900c60a0c2238131026f1bac09b41318bc6050c098831304b6348a09bcd21026e34c2223c8cb194510a62f1930703e2117c0af935d01c6170c2fc853508330b2c1c7c38f085204c412d84191a5510a669484198cee490c480438f994a328465185e1088d0b2e0a9820508b64abc4d04225811e042c28c800b003e0bdc0a185c303ba089403182ab07f60e5c8c942ab83ba170c8ca81dd112a0e5c3f083f92e9a325a112c01f0bf214d4110c14303ba170c8ca814307be22541c791b12f02158a10cc00b0432035c37c8143036617e400f82f7050600d411087b1044a044c128c6eb22fd044e00f86f90286170c6548c9f194a044c237853b0dce32448ac8ca307264d2421442258bc6007c0a185c30366077406297ef044a0aac1b5853c844b5fbc0a181dd0bc60f7c2e18225193a0dac3f34225844a050a10cc51b003e0b2c04d80c50832150410c952f02ca0dec3ad80e302420da4128839b1a02199467c4219883203140a182630bf21ec410c4443912622548d791b12f020c62131c5411952328451282628833031404d8143003e0f7cbf78475071f050c0ee8895113e1f844219191083204841b48992859717e429a852505fe031416542ff85fe050a110c58b2a5e08842a2844285ff077480542ef87f60e3a165c01f02860bfc04782ef0a0a0f7c2a082ca85ff00d4005801f0a82050c0d9822105fd15064b18ca907fe340217fc50507be0b2e2f185c3035a17ec449889f235e207c16583188443162c8a1952f0bea05941bd85a70b6615141de83c701da088401297b48597098c6548d011a4e34e417382ff104a0b2c41a42638bc638243cb8263284a1d0464842ef8b160bbca9744758bc6050c0ee85c30016180428c8109021603ac05980cf03e25fec87d439783ba0e3e1ef88952bd6227a1bdc16d034506769ae930710f203b4075816303e206740128ea7009e0b020f6c0e501ce07b218cc4751a5d0bfe4d988ad1329094669a8ca3124e34a20fcc3d5292d050e005860b0285079636281a083730b9c0f241438016007c42b81b902862eac5be85e303f24d74071879083f3002c42b8b7d0bc616fc48b8bb28287050c2f1825126ba03ac98381f1011e057c07680e32c8e002c42b801f03722e045cf838b2f7a20e45de820509b20e9c5ae41438016215c0a1801f037207e4af988d311be46bc42184d700320dec3db8b6283f3002c42b801f0632135c5e141b98016466406b801f071e0bdc9ae9307081e591c07581f10bc6023c03181b9125a2eb20dcc00b23320bfc00f4063828e) (ReplayFast.packedGroup 6 0x82603685db01aa050c17b800b0bee103c138930726ba5b2c8cc8a2f08be045496a817d24be00fc025821304ee03742a3830514e2550c24286f706825a3c7538c56837714bc02e400b803e002c1539219041206ec3d58801170a567c1a541bb801654fc3f088950375082600582a7243205fc20487810ae2272c6bc85f70f5657843f992892b3e4ffcb03873b0dc21ad449285d70b322d7c5d0820916e1002e3fd800b04b601dc4008b0a84b7002c03b8a3b10022bea108c00b0421089690c806c843b08746ca421985ce2c92104c32d06da1d1a0fcc40727b107b629c84c1035a4f446c041e38d0e078c0ed8b8c80df11fc9ef806f039d078e095812f175907862a98864838f4d2423f815d80de040a0a9d52b0a290386260845310aa2912064cb89135a2dea03bc01f00da050c03b80c9233209c4517812104b60d92064c0c901c2054c26a807702862cc45848a3b0ff62be20a9c0e10192054c03b83e10b8217842b8806d028614948ca922b112a226435d87e12362214c45a95952dae1e2c05980310242049c39197350892115c0ae85d7081e17dc3c0887082bb149403b85f70b82050cb80840d12262c1459686e108de142409d81ed0939054e03b935d01c64c1c03685d70192103c2fb87810b820bdc2b8814302a6249452684c32c0e1eac58286eb147604ec579850701ae0d5a0a9c0770ae24c1c22f935d01d6038c06485f70b8201b40a1817303e61184b80840d0dc204ec283852f08d904ee185844e81c3032403b8143159e2b243fd835e8193178449680e10191043e0cc8b0881c307740f040c980ee103c2fb878107c217042f0857100da050c5648ad50a4a1bac2eb91b50d764d7498396cb01c6117c0648acd124a0e2c25f89d8819305cc18284f515a2121423790be80ef03240368a2f0242096cac983bd233248642f085710286038403b85190a5e073c0af810f15f2067c131410f8b820d14454856e819304ec2e0814301921be40a18517021e2c3c57f86eb05be3faa064c0c9232904ee09d86f90286054c203810f161e1bac51d8aff07d60b7c4a6842d16560e8c57582332ca1043e29285c10bc2132c29285c10286043c2b88143129a1d143114153828617e459b87b102a6057209dc5c1028604ec0e381e18b821d5c8ca41c789e62b6a09dc1430275054e0a18acf0b8601b42978b2d0c8209420a7c52f0db904ee179829a8263564c1de8a2f01aa04ea084ca8103f10386036959307820ef45178121233203542f085710286096c03b9345039e0414ac3803f03e501de071849f15f22c2432f8b4a80db042403682a9028604a4218801f0bc601dc1ee80e10c02224c8d79425124101b600f810900ee01b417887ab1fdd042603b81290286007c08481430252007c03b83d507ba178c218855501c104265978833051d038638d8b068193224c8d780c9284a2cdc1778ada8193227c421889507c22c1456481e3161d01de09480e10192104400f8109036607843f688490552050c09482df07ba10c40878077168a1bc42b78af680ef050c16f807702a5043e576814f161d01de0a1812905be146c21882e100ee15242ec917108f2061405980ff01e203ec2d6826120ae4c74224958900e613344bf8d7082130384064801f00db0b7c0a1812900da12140848b0714762bda084c6db025210c4362837680db0b7c0a1812900da2c1c1128b4480db050c094843100da0dd41af40c98212007c0878131028604a42f184310626050c094843106f60f840a180c9011653c41094131821e0424070935d14a203ac0768590821f007c08480e1021e050c06481290262071c5a08b3f0bc210c446541c78286054e09485e30862054a098c1430a36032409483b901a64fc416e812105560b142d2813101c627540ea92d5081627d2087c01f021203840a197e705fe0b8c09485f9033e082408781c704325fbc3d88a6d05021b3c301832f1c9a250454342c596662d1c3ae89c515cd0aae59f8b2f0a9e2714572421995fe2bcc0998af0838f2d1459781331645043e0948219161d042600f810902860d72084c1430252094416287fd055503860708109038e0aa40a18129086203242f183ed021e10142cb82fa838f042407081c7003d0bee25a85fa838f050c06484070bf20bc49ae930701d603b40e3837b080e0facb1b93610859071e2ee85f70f02131c2ba8925133609dc2a3410981c2050c064801f0212071c9ae930701da0bec1bd438f95f628ec585437b825210c42f1815306250d965848a3b15f10bee1dc808b022a0bec10943138252232c59f42fb82e20ee41f9899d13c6263a109c5f70819071e00f85f90f62050c06481290df2071c58585b7169d071e0a181290bf21ec437c82130862043c1b2831308420bfc0e389b905f50d960a180c902520ee406993f10242169409880e3038e2a12109cb070b6e2d120a9c8cb250a2be2098c25b1696249c5844109828604a408780c904a20b1416385e102124d740a980e313c904260a1812904a2043c09480c9058e17841628917055503860a18129003e146c2fc8131080e10c407097e722e211e49b68a3d030a02cc08480ed0bee14d407e931d0df201cc1d1877500ee12e4224821304c22d143788af7108a2b92130c3e109b5084e583863915d9038609882f106ca4c1c0af935d01d6038c2fb81430a36))))) (q (q (q (ReplayFast.packedGroup 6 0x439c0b1823b012a056a0bbd4a50ced03860d685cd01c1051e2f88013018a286c16e8595022a051c012828882a3246c0a88b85111e2efa0a8c91b018a04ec0a1cbc3111e2e2209dc5e9026e0f5409d95f32fb6234cb628b7a827704cc5cf4137972221dc5bc413191ba1f1c46d880907ae02f414f81bd06061b2a092c0470c89048e36280e0821f001c622949118ed03260038c4513fe31da040ca9f0102456c24b91308103126cc114079800e337467f83e105ce0c3a03bc46f22a101b60038c01185211c460f40378dc25b4a00fd6c70f15002e36381d6800f002c01b81dd03be050c003801f143a2b2200fc01f001601b48cc8077028600dc0ef858300f201841c7407980da176c005919901aa001c2f28077028600dc0ef8b09168e2be42fa807913b5001e03b806d0286002c01b81df03ba001c56d8b4f010e28bc0309537163a04845a58b2b12be0e6a03bc00b006e077c03b4037806e002c04081db00ee03240a183e7021e0e3ca9b837f01c604945768b030a4a048a092c143006e002c04081db00ee043c1c781f902ea01b41bf80c9284a23948d895690d760c1401a801f2922100c07185f514762be429282d91215043e01b800b0102076c03b80c90286007c03683e7035a035c1f582df129a043c5858b0329960dfc292840105ce23940719753123d043e01b959f00160b7c20383eb085a0e8c3b8894d00da035c06481430102076c00f851b07ce06b4201942511ca46c4ab494910d760e04161938d04fe59943dd884d043100de0a1800b0102076c0d9801f00ee0b1ca9b8b1f05ce2c1406485e50a3601b41f381ad000e10dc35188e505ea46c48e794910e462cc437c853f0bae1ae401b40c9800e050c005808103b601dc5a7953716562cdc2038b0f0df228ec3758aff07d60b7c21683a315d627b4b2840818286043c064808082471b1c3c340c9803e04c409b80c9000e178c20383e1024604945c285252a6e17d41bf81f911962decb6580e301d605d40ac8b830802247c48580d10bae11841834125826204dc06483e1000e048c28d85c1284a23948d894910f161e3439186bb02760d2c0fc81250bfd04eea1288e9116a035c16f838127160e8c9c69665272a213428c852f16be2edc3748508819317040038a1d0192253412a8a5b16c904de1f080071712101c2e086f905f2095416f83eb2b3e225421687752362513cb5241318a3617040038ac907762b6c00f806d00ee2b5ca1281f911ca46c4a48878b15aa1c8c092c5d712f902060878b7d021e050c005851b171a0f840038bb30bca01b42e095c511ca46c404094910f162dac5d6872301ae0f0c31e8506821f0894087800700da178c8cc85f90f6204941108c2f0a5e05dc64f4125800e1be42fc87b10de245fa087c06d2332001c0a88ca8816b1b1c14080b511c901e6071865e806f15943aa400b80161794092801f006e170c157953e806f002c098810f00f2149437385170b8235a45b2894d16f5002e098810f000e0494091817f00f2007c17b8037198a2e2400581f90256175c29f964f0e461592098c225021f049400f8137021e1c5c41d87e12a7e04c40038839235e135a087c131024a01e400f810f16f904de098812502fe01e400f8007006e32a46628b890b8654fc6d685e30fc25fbc44a817b134e1d64bbe8cc08263001c37c85f90c6e0494003812300f2007c65495a5113e210c8cc8923126e067c098412580f201dc0a18b0b026e049456485c3000e2c3c37385251ad2194a09bc01f00f2050c58283d5000e0922098c079003e001c12b8cc0825301840984125ab820ec203cc0070df20a6201bc01f000e2e244e58b0e8017001c09b8b88800f007c01b812902fe001c005807903be076c9ae852501c62df42f186eb07c217044658bad06222ebc09d82950a0e23741934079806e01e4087c42b2a7d01e601b810f0016001c2fb803702521e045be83e10b82095c5d685250882178c8ca922b112a1aec36186bd23621e2c391872700f209745d74079800e002c01b8129232a224c40f80d70dd6178c03c80e30a2604ec25f8439175101e601b8571000e002c0949195112e1f7444988210dd6254c0bf82f7268e057c0bc8a4d1736575c173836f016e0ffc3a183431752065c0ca8859044e04ec03c812501ca1ef20bcc0cb268e035c029817303e613d423084852e6a012c160410f86f217042344037800e002c3c085f7021e4d7401b806d00ee09441638751061254dc9bc819902f2077456697bd15a905e60bc8b1e833339cc2619575262105e61738acf05ee078c59881570e721caca328f9b06763d5a089c6c50f9d043e089803700da01dc0bc977f021e175c2e0819905fa2c2a0bcc5c1022600dc00382311591044e003803700162b3c2fb806d00ee2ccc3a883092efe2cc46ce89af0a7e05e448440378016044a003c007028601b406a803703be28bc8cc85f7260e01dc9ae81b1022a01341c7875106120374182966506c500de03680d50286001c17b85c1006e095c13893072332069c51792d507f6013432483c910821aec2f188690da613da01bc06d0286001c138919904220fec1d7872b1ba5001e17b814300da03542ed82090ea2001c983935d06124664517817501ba497c18284fb10f24c42003c7510be61e0429f8e730b12130c26289b7000e00dc346963109f9) (q (ReplayFast.packedGroup 6 0xf4321407f8b4e4db46c180112b8206fc01984070bea074c0c29537045a0fb41d786db07460e643ba97d506b608e413082571032084201ec03f007a186a036c24700da39f40c78e6680db06440c98f4280230fb4008842103fa072c2d296f301f21012008c01100da4c741e680ed0a0601fa036c011018203342cb9219045a07c403f96f326ba16949a981152b0e5c540be807101de03fc6c1936d07461dd41cc8a05075e1b6c11c826300da096a077c6f9000e0ebc36d87d480ff48640198011018203342cb822d01da03c4079807f01de190c6c1936d08320a44315846b05521dd4a998081000e0c2c0e1835d054a0d12008c40707da07140e585a52de6074c0758011027e27d20fec407045a0fb40c08421038a072c2d296f303a603ac00e81fd007e005c085442187da0334060869f0845106620383ed08325bcc0e9811b00220f442d593528833101c1f685a50b621fe49a9430d85ce04ac18644158a3e0bea1b3c3af0db6432a197c393083a20e44068821065e1fbc1b281e506ce0822197c32f04220c9c1b3c21f06cd10364f193208813087c1ab43f58d8a07b21eec0d707ba13da1efc3db28e90f769d882b0879314c427a4007800e5db21ddc0071305005e00380168067001c01943b1800e5d121d7c0072c2d0e860039682872f001cb754393800e584a1c7c00715f90dee0038c3886ef001c5864375800e326a1b2c00717490d8e0038cd086bf001c688435d800e34221abc00719fd0d2e0038d1c868b001c6a2433f800e354219dc00716910cbe0038d16865b001c6994327800e32fa189c0071ab50c3e0038c7a8617001c6a44307800e2f22181c0071a6d0bfe0038d5c85fb001c59a42fb800e34b217cc0071a490bd60038c4485e7001c67542f1800e2c6a177c00719dd0b660038cf0858f001c66e42c5800e33d2157c00716990aae0038b28854f001c5a8429f800e2b6214dc00716750a660038c52852b001c638428f800e317a144c00718ed09ae0038ae884c7001c6124261800e2fda12ec00717cd096e0038bd884af001c6004255800e3032128c00716e909260038bb08477001c5e64231800e2ee2113c007178108960038b968443001c5e24219800e30a2108c007184508260038b60840b001c60f41f9800e305a0f6c007197107960038b8683c7001c66141df800e329a0eec0071a75076e0038cc683af001c63f41c3800e35320dcc00714ed06de0038d40834f001c67241a1800e32c20cec00718d10666003819917362e942f6940a8333001c5d2891b16f6223c5cf419785ba0e820a8c6eb0bce17240f641438cba4cb209ec21f20e104ee1de93888153179c29c8a8e80c7198c1354023800e02546538d37018a33fc5d885cf19ba0f7c0d680170152103c983935d0bee5b2c0b180e30c86008c0128007011e179c66e87911a5a018c26a8d328153001c6538d371a761ec42f486e9121e007cbed81b918be1c8c6968c0d01ae575437c8d25038e068204ac00701524c1c9ae80eb03e2023c071845f02c6057c2fb840f2d960064b239613002e02545cb8cf105161bac2f3888f115e33ac62280d100c60a0c6778ce50a7211bc227952b0af5025600383db260e4d7407581f1011e038c0b1815f0bee103cb6596471136584c00b8023004a042c28c809506d20e9cb6986e1082e27fc41c883f116a1c3434b813b1342018c29a413b800e06da04ac0072c26081404a974513fe51647904023800e4c1c9ae80eb03e2023c0b196471136103c3c0801700460fd42ce88b92da606ac13d813d02425d14600839b184504ce0038c530e8231ea098c00718f630e4b3a8c7e8153006403bc7b1000e005c033c0072eda5dba00cc0190f0252e44b287a90ba61744309853300ee02a4207930726ba566494484852c0e058c07980f70e9e1c84986862b0d6e0f441fa81970582019c0fb8681033a0da467081c31a7902a600c87a92b324a243a7930d309101de00c87a9297217443098533032a174c0548077177d02a600c94b90ba21ea4309853312ca1e04207930726ba566494484852c0e058c07b874f0e424c3431586b707a20fd40cb80670d0206744478b7e80ef01dc5da4019803204cc054891b23c2237c42188db10121b1c2e7813b02620e2c0628d12827733b44da8c8e8153006409983fd015104ce09d83fd02662e5436380c517462e1414088828277246c0a141339236031409d401982a204cc00c8cf3033231f200cc0192e7e173c47291b11332246c637401987b2246c26981a70bd6065c00c41a799160cfc674401987fa1e64476884300322f94bed8c1c834311bc8ac4195a7be11fc9a497e5034503866448c8501c2321a099c15107b204cc0ca81a70b9e031448d97ef18aa157c0d041a782a204cc0ca8199832e0314bf7891b07b2173c0cc8cbb03ca32720ccc0c5123617c44478d1318421bacbde838b1aa620fc2e886df116a19cc28c85091a85065e00980c514360b742ca83a7028e058c0ad80952dfe5dda0cac91b191e223c676413382a2065448d80c507fa515c47291b1032e19dc0998c4c832f0ff4a2b83fd11ca23b48d888432be6524400c813312360314686814717fd065648d85e907b2065c37c8194832f3104bed8c2a832b0f6448d85f100260314b9f86e711ca46c4af98ccd0e820a8c41b8bf106d2286c16e8595028e) (ReplayFast.packedGroup 6 0xde464c8045191505060108b0b0fca25c2097c12302260084983815f1ba22c2c4b2821119322e141b983d903b23062091c5390226179c0978123028214cc26085c52be61b1434e88d311b60ed48d7885b28ae13c46594141804204bc09184c90066130428f85c50df2179c29c81130282054c5c494550d8a1a7436d8e2882a71b9cb9f8e2b282905060d6855b12e104be45e8113025e4c1c0af935d01c6179c054878326ba038c8e98140815302a4a95844e82830504655412fa6ba038c2f3812f114a1b840a0c1c51b0104be0108531006614cc28c930702be4d7407187810ae215242f88cab052202a4ac7887d110212fc3f087c512e2113c5c086e10baa0aec38f95fc8247179c29c8571022600842f881230a6614c40198cbb19561b9cb9f8291054a239c64a87c308165a642bd4123804208b4091891b1975048e089973f11ca1f844b8891b25b22e02089c5f10226102ca9b81d325b632940af80e312ca32a437c86e70246246c65041238a72179c2e2851f09823604ac7886308de0b6c40b4113992200845828113024604bc6ba8ca10d8a152494496070c561ac43098533193e118c523412f8f52044c6488021160a048e654854102465c6c652412392363284654859f02ee2df2089c021160a320c0978c9106de0e6a010c26302a60084091814112362e2465d8191022632ca0c8c5330ce6184c2d388508247054c01082630026246c65d851f0982048c6598533013654cc96c84490cea2e22091ccbb0a3e1714662848708de11fc70981228043246c0108191196e5704a978141194206945c041918dce50c464a82632f6e239447391b10f86503c655853325b2184c5c0956907ce524435d80c1190e1c743d78be3100a3282010c263002650c42e282e70a3e1b9c2f584c1062e326429c819112c63244a2b951511ca30b440b8021035a2dea0c8d431007a2dec1f38190862f5704a97896301c6242a173c1530df2100445b82e70f42570a173c6e70a3e100413182e7194a1e84a9742e7898217ac2e28867107a0b6e64f85331c55098e0a994311236098c2e88165094635ec3398d5f003232446508ca90dce327c4338ca484c7246c0a994311982325c65a84010b961b14a65866511ca038c8d895c32f5a328a0a9c15304c60aa62f887a90f06500c656426384c6054c29c87a92972358c3c1891b0c2616ec5bf8cab090a179c0d686c5098250dca3c8c9e84c7054c51a8783195d054e51a826302a66134148c46f196d054e131930702be4d740718a350be21ea46ba9403251232dc65a86e10a46179c0a980a884c7098c3628290853b11bc65e4291946a4c1c22f85f10f52500c9449607197a1ac42bf42638992121c2a4844b0d8a1ea494496070c561ac423191328227149c225811284a325c43f787df06e646bcb9f8c9c834b5cfc476884311d21f1447291b10fc21b9c07580ed01c617c40d28cb7089e32ac29986df196a25c4a488033190e026c1034137ae7e239447691b1108604dc126d73f11ca46c4af988ed10860f6c0d28619254207641b480332a5e05b407589c10352162c2a28088834b54dc64a82bf006605940b38cb51be6321a09bd5f307fa04dc5c094550b3e05046198c87049a00ca09bd5f32a6e0f6c95081a5026e167c5cf837302ce00ca0d2c3db254257cc1bc836b292200cc5cf81a51a1904dea9b8137199a05041b98032849b0de421a416f8d8e05bc1378247871e08e60ec965c82df50c40b781d9045b246c019416f8d8e54dc1c4816f2cba10442f880450816075405681d30b9e05cc3218c3b0df20fec375888f152a5be47f58c730d761c8c07c82e301e2604c27b416f8f5208b43d485ef02de1b6c81286c50f0621e44b48c62845b4a246ba80dd10e64092108d84d0a2102b612885f1046e2dac0568ac703fa502c3d78b710c1e35e440c85a716e655245b440ad845a57045b5825128622da40fe836b07aa02b45bb8401082e466c108422d96e60944a1881fd015a0a7447291b129222dc46bd822d16d507f60fe8b6b046f084447291b1045b57cc5b7891b04a10846056973f16ed07f65b3825103971ebc46340ad84a202b43d6840f03960da421783e916ce25945b4836f06da2b1ca008b528397094405687ad03962b1ca83958316ce2dc439587ad2b06541c27083a50e7244420e5c251015a37443988d7b12ca2dcc5b38b7116d20f8439582e7062e04bc3e440ad96d6072c563840f0f0209442f881d503a65b2c5b287a912ca5b6c9448b69023602b41b981cd8dda0f4c1e841cb84a217c420781d501c6450c5b987a929724a2430985d30dc214645b784c10bce144c0e2d5f510c506fe9d5858483234b3428c927c830b0f943c691e10b8e08820bec7b305dd05d601e820882e30f8ca6182a0818f0b8412e82df002e0dec363803d03ca05c420391e111a6236c8d788b502ea05f40ed80072996515c900870906ea0ecc39d8181285e0d4c11b824d018e44620bec731002d05d639886f882e30e6400b40cd839a55447fa40c78c524eda060c6c70d8a30ca03fc6c70abd00f60608011080e17d40e981752d960dfc11683ed0b3e190c0b88017007a01fc0e540c185b603041f68407002217d40e980c7038a05d41bf80e3037e54dc116864305be08cc025892b055240f410c82050ac2095a060c407002217d40e9817506fe))) (q (ReplayFast.packedGroup 6 0x3ac09b410d8026358c9ae801901d603dc1034109802203041fd86130f52048c008405980b200a43e8861c81cf179c6c040e5802206042f8840b03a605cc01292db01d607cc07195372862030401a80e500662ce437585310bce065c571810d04fe275c58a810901cd043614b80e792ca2cf2072c5cf07b20fec0ec8a4b24ba2a54b7c883b0d761b1439187e12cda5b5c09080e505d60fbc4b640e599c20f2467140118022068205ac6c707ca0fe4072401180220d741ff80b5046200f417c80e7033a0a043638883034e047c043829b029a06da073c0b5046200f417c83db00220d741ff93f12332215c2dd81b705361b14072c37328e902d6008835d07ce03940d281c30bd65094bed88e5036e206c8d891e12ad2067435d83eb05be0e04a2981f7016a0a6c18681a681cb0f9c0d6801106ba0ffc17c80e5033a0a0432291e111a620346f3882d03860cdc2fb96692b45039617c801106ba072c44d80e506e60dc41b5829b03f208ac0d340e585f200441ae81cb1136103c2fb83e703660ffc20b883901ca0a6c51a80950456074c0ea81f902be038c26c40e587ce0ffc20b8839104220342e794750d7620ec44781b701ae1bac14981b91b5a07640d384af03f2087c169845101ca039c1db810d0629072e17c83e70f62070c37481c307fe1be4a1290e911da0b744218d9103f102d6203888507d21cc41cc81f9085a070c4de82df0339004620580b504de1f4c14d80110462072c17c88852e0225340fc81c3137a06720e5c5cf07f6076492e98431076137c0ce4011845e0044043814b033a0be40db9515038502d60d380b5046254dc0cf801106160d1417c8d79111e0a6c06d81b6816b069c20581b3016a0be41fd8a4b0536450c04a40b58b9e06b4b80894d0386067420180b5284906969ae80e3007a08c41ae83ff115e1fec0ce4137a5b64d741fb840b1236048e0608051039617ac0918d1f0d8a1d8a091c0c100a2072c2f5942511da210c0fd8d0302460f6c09b838b1822105c69f8ce106e600cc6af9511143634f429c81a483f7223c06041e19a3e19dc5d441cb9a4e223c6a141c5802617c42ea8503027e190c4ed41a58242004c02880c1012a0f6c09a80eb25b60f1c0d2888f1769069647287e111d606b42e4882f125e06f20ccc1990d2e02640099431074e286c3ad891b08fe3a9c925827926e24b443bd419982261a6c0bb8191923603040c8888f1841064648d80c1286217acb9f88e711da1f0c421888f17fe0e2c09b8bf1183a357ca078c1a82ef50c402880c10dd615046078bfb1236301c43386650692302a089d43100a20304089812f8a82349c2f5891b1a3e147c362943882270304089891b2862223c091cd431a060dc4be041138182246c4478c1080db148c9024051915601b44ac862f00a1038682589a480a3072c0368d7b2b8200ccae180eb042e00f40ab80e124de4b3407980f700a24f94134879a81c301b46e886db0df2570c96680f92d4901b6ae180ed0c2e03042f880e10f5a13843d18a912c0e35d406e868b259e18ac3c188c727fe050439c82150d52118c03683a50efd01b646381fb2e024ffc22f803d0066055c4fa80a100da3a9c81e8c1317a22d6c60882b317dd01b601e8485084a3a1403680df0e4a36f46098bd116b6539460840e191561be4ae180e30c2e057c01e8407018201bc3d78d7b1aea567c07081130dd2048c0978c63015231b2097c6e90bd201d2091c6e90db61b148c541138db601fc37591550246438407a80f9025e3b9c8b481130922350a097c46f1775048e2378c6a822702f487080f11e2d038636d86f909a621cc8c540c1822635ec089803d0042048c6ba959f006603040708b83196a30d42e783e70a3e130405e84dd10be1fa40de812b118e3222070c113024635d4acf86db01820c7408981232b3e35d401e80e1118e04bc0bb8dd1170a30dca728c8a82ef2e2461d94e5191d04be65d8dd1196d03860918d750226567c0608021006654a401e88ab118e2de4643851f01c1048e3d78113825e044c0918cc119465cfc47291b1123657cc65a41238be2048c29886de82470084019817702a6174409781230be206446628cb31976179c291846f098257cc2e586c511a6236c40f885b0a1e208c07180b32696276c9ef8b8903b2401a0c8c1532e7e23a43e288e70f8623948d885eb0dce06640c895f319550666af98cb68323148c237844f0a1a038c2d08e0d269505de0a9812f024617c46548ca5193e1b7c2988ca10df21b9c362886722ee11bc64889e322960604241412f9bb604ba0a9c5f1123105063d49402825f4c1c0af935d01c6048c0898cbd0bce613465a851f09820aa43d4829d2b32143c39d81e08247374408995370246328c6488ca925f6287c2988b7d09623282091c0210226048c01989551611048ea9b891b0246325c64e92fb143e17ac12681988247246c1b981230322330465d85d10a7e287c5c481d9057e17342b6883a82474bec96c8cc117061b9c2f583d903b247d2089c0210226048c097814102a62564019415382a6044c0978123028254dcbf7817706e61fbc5c481918bd6256409b4177afde09445bd41538226048c09781412a6e51542cf815306e60de46404153afde054c64e97c51859054e40c8c8f2f8a30aa0a0c021198a2c2c3ae8141170a515461b97c506e6) (q (ReplayFast.packedGroup 6 0x4a84bce817c81df103c2fb968f2626084a074c0290022148c029821324b20394127848520f9039607090c7019703dc9ae40c5809606c205fc523011211bc2e7920506060abc1ca830f03ea0b62058d141090a42fa052c46f0bce13e2014c02900ef005c089406d805201da033c7b100cd00e6199924508fa032c004841e8053001c0088029080e00f44428055018e00e429186c70ade48142c995c7047501561f48a788073148c06382df04b6075c28488e1284900a600c80110f621be40588087005200e40eb828f048e02b201cc03900da092201cc06d1bda08ea014c08709921be43d880d71e3601143d8852322de0a4c16e80f90202409c7988eed014a015401480bf0fae1f6c074803905fa01ec12a40398072076403d820880730a9c135869b007102c629a852322dd023e373823a811311bc18340458f6243a200cc0190022011443c80470f5601be2079503002e18fa023d30702c64d74075808900d606ac023839f2b32005c3b680e080d74d74075806b146a051409f8022808f06ac3ba839f002e0382022c019008a5704047404580220064072840700de04241d28047110a0fa48ff833d05be058c05880fb01ea01f404481d5008a16bc3a640b1867a058c0b4840723fe0b7c44283e9074a06ac0a281350c8607542d285af018a04140588535079603bc195970d2e1d03be3b791c91d4d031616f80d101fe03ba023c01901ca101c06283a5002201bc01e801728a60f4c1e083eb008e026450d8595022a05a408d815b0c860d1a08dc04d00963a9c13986a12475044e00386f921a5011e00b8321000e1be41198113072e42ac8208deb20e608fc130804704b5044e1bd825d108a0a2a084d503002e50da072c019011f1ec400386f922fd011651c81aa8073148cb9f88e10c09006600880510072030402286f91236004c084808f01ca11fc08992db25ba0f1c08d80ff02024f8400c839f0f7206ac753813524ce02c42d495bb0ede60b413281910246421489a82cd1e51048e091848d1db63a641668e5882473b2487c8245210d046e072811325b60f1c9a581631236042430992d9257600642d4839f0f72046c07d80b10111046e0828081119a1dbcc164113802603ac07c80f525b2081c00c40e5aa5e162c07c85a72575023e028803912360424072808f08ca50c404c960d0022030402286f90226046c9a493f72a5e2644321411ba17e3c8c24480f7218d044e37590b881cb014401c891b0212004c00880e5248e49bc086c6e31d51042625181651abe0062072c011008a06648674045b09a0112070cea9217e124c86740398072613401c8011008b4d74075930702c602240f89431113621e420785f102821ea43d295992c0e184c315848508c63a9c9928a150096286a01cc91b0072014406086eb0df21b6c00591768073246c0098011008a00e49ae930710f203ac0b18089004a1ea4309848501c2161201cc0110332014406086eb28aa50c407288b1116646bc8d8831900725e0433b816717190396008819901821bac29187070d8a00440cc80510a46011418c88e52362014406086eb0e0e142435d86c502ee1c744a140398632149c3628707116646c433b8039175d0116a2a943100a203042f880110dbe059428c8ddb0a821bac6af814702ee142445888b3235e46c418c97810cee090a008c01101820144022935d01c603940848a351a46179c0869455309a347c480886323620782086c011008a01440728109146a348c2f380c1286233dc1ff86eb26ba038c62b92e5101e204c8d8885d1b02347c06d91e11751042600881090ba60114298945c8213004402880e51a3e004402880e5008a4d7407180c10be208440a08dd1175234840a88d2281cb039402280110212613401940e5802201144b280e5002201140bf935d01c603042f8821102821ea46e88b9d1a0a35d468381511a0503960bf80110182011498385f1081e5b2c3c083730f521e94b0396db0d6e046c0e64045821a0044084822d021a039400880c107f60f6cb4a8123021a0f6c072801101821ba402283fb0be20dcc1bc8ccb18961b1c19c870b0a321b7c68285c730861e3408988d30b3e46bcb3a8d0682470434022801101820feca2a812306d2044c1b9837d06f22e746658bfd07b20b7420d88031075048e0089455021a03041fd812307b6105c41d91b12be6246c5da4123821a076408683d9233e03960228011018204341fd85f11a160394a2a8bbb02122cf41b981d90fde05246a386c50dbe14c46a140e582462eec63580451a16043408485cf01c9048e0918011018231ac14080451a1604341fd808719ce1b1c441412398d60114685810d1a8604242e580e5816a2cf2022c011018204341fd840b25b622a4071812301ca31ac9728811107e0f5ca188b3d07f6106c51581d906f22eec0228ce681cb043400888a9024651540728bba824700d4008840b25b6038ca1880c12e7e17ac47488ed0cbe44b4408884304fe0eb453992a1025e048c07281d915e904bea9b943128aa067c0228c6518ce2bd46bc8c3e824708dc56889d706f22e3a086c01100a2030469384030246102c96d80e3021a246c008412380220304028812e82270dcc0ec8b9c821b199468f41098022042451a816d0b2a044a084c0111236004ca188051021204340898a1b0b2a04540e28019026a) (ReplayFast.packedGroup 6 0x101c36383e723c2234c46c91af10ea01c413783e90706468c1758543018e1c8c39b942506260bfc21e82a680e3005c8f088dd0f8e236c40488d3235e00a436384070b9e0f9c1c6840500fa0efca2b942524020ecc39d836102d60a2c52a825d013a0ddc038812b037901f600b838d00520b140ed91e111b62024461819b03ee104c10c4071816602f4085852f03d901b62478ed680b3126c296404f8e7a1ec2013c3a1083a0e4c41c880d1042009c1bb826b0556087c1a183b7059d009e197873707860076291801080270b7c0138013003a001cb39401d809e004c013801707de0b74528935d081e038c07580ed012e111400e825d041249741fd86eb0b9e20e454a880d0d76585416a401da6ba03b4983824f0039013e0098027002e0b7416f81df04aa1bacb39935d081e093c98380eb01da025c00ec0cd2ad6027a009c027002e004c16e82df003a4d7498385f701c6057c02782fd06ee09ac1ed878904da0aaa027c01d26ba009c00b83ef01da103c9838013009e581cb6d82ed2c6d013e00e8027002e0b742fb82df26ba03b420780eb012e0fbc528844500b209b444d824f009e22e49b487750ede602a027c9491d09007601382df0026007400b82dd009e0bf41bb829f054e0f6ca1294a111ca0e848d8949b03e9007601382df000e1be43d88e51002e0fbc00982dd0526021cb6493f101a60ee409c859f045e22242d2801d12760e8407496af2e2a447c85181051dda4564191831f0a6a463483284870cb20904133404f85be0b7401380590f621be4003801700da01340ef824903ba17aca1283e72fb6239417d91b101ae14bc8e7872303ea29742538356809b0df40ec83db294208ea013c0270dd60302013c0270f52121430940278be2013437c80272269013602786f90282515400982dd00e2040404680d9009a004424a848900fa445c98d90fe80fb063c0c480df00fa3e3498d8f7a81bf3ee498d8fb0809b004ca2a81410df2013c038808d1232024c06f8f87251a013206fc18f221d0366883818f03123e047d98115007e01f448c8154811b01c408086f922be01c437c808d00221254244914b263645ca046c07101ea03ec080804f0df2009c0a0945505be2464049861301de522c3ba89eb011a4d2c0b980d924ea278c06f813703b204d206fc4cf09a23c5a038c04f0df2009c09f851900e2051406f407180e2051624b8eda80e305045008519004e515400982dd002224640a2939d00e2499c25b4145940205140c681931ed2420408a815502ae033c1078f09209e134432d414594020a4c74f8ebd031e39a408a815502ae033c1078e571d221344b0e413f809e1be40a08147027e05142998010828b2804243814527563b6c0c9848d21fd051e37c915f0df2009c07c853303a200440a28775037d051676d849922e504fe7698193220d037e3098775018712f4008404f8df24062026d10f03123ed2013c0130be2009c07f80f90a6214cc96d81d125ba492c1e3813f0816116497e85d113ea00b629f932e804f17c4a2a8013009e1b7c3068027009a2984277934b028a074a013c0c30c261dc43b5877523fa1be42f886df1236013c0a082dd052600b41f781f511ea0cc41e282ed03a64b6c32194d901ea009c837845d0daa1aac82c80df202a402c381901881bf037c0c68ed714b23a2c76e8edf0c9e22340f4867902131c4431340df9efa3e0c3818f86805b17c406186130eea47f437c86df1236013c0a0945500260b7416f829307520cd4205953703a64b6c1a8834f02e603d4321814708c60424b0c867120b2037c0168e671cc61c04734402d9e9a29647c286550059051e323862908ba0ccc82c80df1cca3d3452c8f7704023df2061c91b009e17c40a086df0292199c0a380c301d604fc96d4149941e11ac026879a828f05040a381490951051e0a0814702930134021879a828f19ac3308667009e47f43bd842702b218849a5814581e204fa027c66f009e4d8a0a0c013045904fe1de966a826f34a467c8d2f054a34aa09acbc3177e2ef41528b9e82371e9c3b587a4804b36dc012409786b210ea02cc25503b20822012c47b1cf2060c7cf40218d8a202a009c059003214cc30980ef28aa046c05f82df2862004c48d86730042169c3c1802510a202542a086eb012e34ac69c86c50a3e529a04bc0971286480c2ab40978a821b1404b8bb30a3e179ca1c409787ce27a2012c39f1326025c0d48115026a190c01289ea814758e49964059802e006424380bf02fe0b7416f829304de0e7c4c98097035201ac0f894d90f62001c37c80a30186428c776911f1e36091402c8255111e0972097d2472756005400481a903460e7c0ad41238dce1bac654411b8032054c00c83ab002d042615b896681df16a49a640e986aa536205fc09b0031017e0438032808f02fc20785f72d1e1e0408686610d52017cafe935d01d614d4074804701625dac27484e30c422492074c4eb028502fe2529347265601cc92c95fc816300a43a98053081e03a4058801724ce0d4a058c0292bc203a43b78775081e17dcb4783250022148c029821324b21b843a9801901de4c9437b86b701624da408480bf217a14d406b82b1133a09648d54109928e06c41dc40b18a46084c37086970e1a22ec42188b3236257843b780b108de02fc18181e3061e052c0cf83db07f6)))) (q (q (ReplayFast.packedGroup 6 0x4f2002c52f1491000e000800303be004c37580450026035c01380eb01c6000c000919904920f9c2e7807105fa103c98380310d760ac401780050c425dac52b804b07620ea402b40318002077c375878d236a234c28c8523101a042c17c82d3013a024c12a81f30811001698380ed233209240ef82fd01ae004c0178357113627d40028fcf0362087c79c8255025612bc163402f80260ac40759199049207bc0f98173058e5dac020804b060a04ac12a82f900f63972002c01301ae08a41819307233209240ef8357113627d40d8800508de0be4297810b013a02ec12a40059e0206d47ad40038026035c03883db0006009c07180eb0062173c0ec83770dd600e428c80f70a5e46d401a8011005221e435d840f0bee4c1c0af8047055e02a4237833b2186175c0178005124a1a0c2718084808f057c0bd862105565dac3c4826a8073004c06b8071000600c40ec83770dd6173c01380eb01c60f6c000810b0072004401488790a4642f48da846f0d760abc18883dc80730ddc049809d04d600e498380458df2011201cc15f03e61e2415540318026035c01380eb01c6466403883db03ca00c40858039012602740268209260e057c0f9878906c900e601891990026035c0f2802701d6038c1ed8011005221e4291840f260e42f40af808902f618841b281970f120822018d19903ca004c06b86eb00e20a7c28c852f002200a443c803100720884017868301c900e600980d70a5e00a4983815f081e004428c919903ca1bac01380eb01c60f6c2e380a9236a0c1c35d809f0c420d9452b97bd0449009e083935d0a5e00a2001c0032332009c11283ef03ca004c06b8071053e0f6c000919f0dd608ec018899d0c661a3c3419607009e0d9401c839d0176082201cd6352cae0822018c5f7081e046c10990ab06e60d92013d1990006079400980d700e20a7c1ed8379233e1bac11d85f7081e009c08d90aa804f000c8cc801301ae01c414f8831044207941ed919f0476009c1b286eb24ba20e4410881f005e1a34188830702c223141948209029e0044044844f1bbe0b24a04402fa63e103c06b801300024c34037802f002200e428c80cb008e0392013c5f70002084c13b8005261a01bc05840059426014c114800104261a0c25980b08007004c06b80710006009c00880050062027e00080b08063173c1ed83931b5a106cb7c828b06c620e441d872306e6207c43d87e10fde5b5c17781210bae148c37591b705b2058405240058026035c0388003012e1aec15886c30d7a009c2e781ad07b61324149800105ee0fbc25782c304fe0a3404f83930742106cb7c87ef21f620e441d882d014e1f8440187152dae00c43968005005219c437b96d2813f07bc01440978b9e0f6c3c684ff011e237c090884324ba0afcae9837504ba0e142a640278026035c03891990002009a047c5cf07b61e3427f88df0256210c92e828a804f14bc083810b01d602740498fe31fde1ec42079307036218840af81f308be0e847f080570a02009c1d4407185060062001c5cf035a0f6c06b801300020ddc1fd925d2df21bac8cf8a95107220ec39182a70d761af4361880d0fc2537caca96d70062023c178977f0e4e0c040938071067620b407183c3050a0b4c05880030555023e1bb801303de0fbc25782ab058609ac13f821f08a101c69a3815f0fc25654b6b803110421c8c0d6977f06020cec4168179050a07ac155404d87b608ec14f8209009a467a037c0d70a5e00ba02ac7090e161a5c29180112e3e117c259403d837602c2015c39505e50006037802b00aa00048f088db101201c2000c06f00aa0cd40158029007a08ec04781e50bd61b1c1f284870502100ca12831b06722394474809d0e12487c408817511860b4452a800080ab01bc02a402b80de00a401e840700aa54dc4a68131015a173c03e88e507ce0ebc8d8852f0f161c8c1c686fd021e0fa444282eb28fe0e1cb9b832b2c560554015862b022d01f60989853015901be05c806f0bee1eacbaf959f00fa096a037c7ab0e62005c04b823d080e17dcb659307007a567c10d806f2b3210cc11a807d071e1d4417a8299015a04ac92b971c812f17dcbaf807d0ff60dea03ec03d012e079403e8731013e02e63d593fe813f1b1c063825d0f5607fa04bd35d01c61cc437580170d8e0f9401e87cb0a32148c008809707fe0d941b191e10336236c12b8809013a4c2ca6040978d8e0f9414088af1206089440791b12f3e02e202ac407000e027c0d683e700aa1b1c8f088d3235e025ca12839705020d2ca639409043222141624055813e0f9c20380cd018e0dec1ba809700aa0fac472828b28a6206c8d88377061a19dcab481f703da1aec1c040cd8df2001c20380cd03ae004c1f5842d074608cc1dd9072819b027c1f38029080e17aca1297db11ca23a48d888112ad21aec066888505c20e8c353809d085a09f413d83eb25c648a414a852f096d03361cb86f9000e00a4203823301be033414c80d906bd037e12d820501b3004c06b82b10a5e01544e340cd880e087c83982d105a6004c1db80e306fe073c099815f0699027e37c8007005200f411d81e506ca17aca1288e91022027c056801321a5027e1f286c711e20c6c04e8174812f0dd4a6581da80fb1cc403e408d8d8e1bac16994c5118501f69ae80e306c628cc1454071aa6e) (q (ReplayFast.packedGroup 6 0x1bac001828f01c6001418180170bce01d40ee40058002001c0ef8003051e00142cf9537049228cc1ab4017a60e03b407580070002001400180170492021c1f882fb088a147c07880f306cd005e00380010606179c076822901c6077c001828f130a0bec07580e30002001c0ef86eb00060a3c36387cb23c222bc28c852311a6236c1ff82f9101a202445a8357011a1c240f982550d2e02445014007802e008c1fd802b003e478401388d3235e001c157967501060a9a003c001000a006401b8023003e00ac8f088db1012230c0fb88d3101a0fec32283690502000c033800705c60874228401f8056173c0d9801707b600140008003061e00bc3d881d700fa05bc11c8299071e0a8c41b801f0032096c1b4977a805f005c001830f0056008c002800126ba4c1c071815f0dd600bc14480a9033a00dc1c781d9306e25c201bc06b050d00be00b930708be4d7407580e3000617dc20796cb0056008c017801901360b2c0f8402f911e0a54375830f0b9e0fec1c781d924ba5be441c883b0e46207c3f0844f1432253c0ce402b8006001401183fb005600bc363801707b600dc1838365007208ec41b8de706e6234c14f81c1030900e601b8039044e000c002802307f600ac01786c707b64d7407186eb12061f2c40785190a46487c8d8801129820614059805c8073223c0114037800a021ca0c80370b8e172c19f4037800a047c01c800300460fec015802f016a223c1af402f87b60bdc0fe8299023e021c01c83af052a0dcc394402b800a0bdc0018001005e07f4043814b075e1b6c015402f800a09bc01c8037005d00e602f829e806f1b1c01183fb07b6084c37080370f1a211c46940378002084c02980050296000c2e3962304420ba406880dd0a6e14bc058402f805e16ec2c986c700460f6c00280030002060403380290d9a0b8c11d8031813a0c6a017c0010f621b1c01183fb07b6000cc219475032602c403380070df20b8c04e8eec80470014001800106f61b1c01181e5023e021c1bb86db03da172c05a8375029600ae3d880071181008e00b81e300060dec002800123c2234c8d78023004e19141bb8369003209bc1ba940d03b601ac4c9402380060dec8f088dd0f8e236c40486c707b6001400083b307260a8413780b3017a0ddc0f68971007a0c9a00bc0050b3e005c011802b03ca009c3e983928057008c00b86c7000a167c1ed83fb004e54dc1b280b506e6171cb118a2b044220e441d883f1bce46c445a823b253a1bac983872300a9009e2e781d93085008e00b86c7000a059c2cf83db053e0ddc0d685cf23c20fec140947511a620b440695370556379c19b82a70392114200bc00502ce000c1c7800505ee000c2cf81fd0b9e0dec1fd81d924ba2a5441d83af0fc25b5cada812104460a22002c001000600140118017071e0dec14782f507f60de452580c9015a01840134017800200141f286c7005e077c1638281002e09240d6956911a65024a9b8356802f000401782c70056001400b80032a6e0d5c40c832d143e018420a8366805f00ac3638023000a0104a9b803106c602d42e385cb05de00bc1794031aa6e0e4c1f28379007251d44ff85cb064e07b4017ca1f025100ae36380230002001417e837705e254dc1fd828111060aaa011c005002e000451a8066800b00bc36383e50056005c0008031004600dc02081df058e092414081ad0b9e55a4095819b11a605c412a940901660014058835680831b1c02081e5044a0de401c404183b2023a01cc3fb050206bc515403787ca0ddc14f82f105fa0fec0d68124806300bc0158077002e036c51780d5260e4d740d880e3007e27d4085859b042500be01580770002000c1bd828f05ea0fec01780db04e20e3c1bc80c8805f0bd41478095015a094c1c7402b8006009e1d786db002e4342010c3ef0026295c10784730579000e00180130225000e0018013004e008404583f301a600c44f09639061100860018001004200cc00c8a3500d60a1c01140218006588c010802707260f6c01586bb2f5a237c4218417152a0dcc0ec83648057000c010802b02fe588c013889b0726004c000802f016600dc1b483a108ee595a01bd62307b6105ca3a883b0d8a1f8411381d9303d00be1f78027113600841c983db0006004c00084af05860e8413f9475082e0fd4362883906be08144069635043e00dc16840278042000cb238033004e00bc2b9802a805f014c009930707720fcc0698173131d00aeb11802f03b2025c362802a806303141dc402f87b6588c0f28227044a0fec362837928e9009e00180a304250086001800105f61b1401389e3004200bc9868212805f103c1ab802f055a19a499695fd0e761d44181808b049255a446988210062083c527403183be0b1c01880b705f900be44d85f7081e004c01780a3023622e413a402f91360d5c17d81df04aa087c77e802f265a050c333903d20d2032c26889f8805f17dc207811b11721c3a010c0010041009e00080270043034c12480b300060bec2e58020804f000400182fb0d8a077c00982c1004e00040ef803105fa1bac017403190ae28d4011402f80020b1c1f08013058207dc00182fb0b961b14017835706de01e4395832d2fce0924186881d11b219da017c00100060becbc088d3103e00049ae953701c6039c1814027895e07bc12a83571136) (ReplayFast.packedGroup 6 0x2340028007002200b404086970cc627cc3528775000200c400980bf001a00ac02683412e0e02b4b9680271f0900c604785190016024c03f402fac72031a016c05b008d008e064920c8043032c37c401d801202340504011801202340344009811a03f400e8011016a029c00494a3001d004601080a90166029400e80fd011e0234008800f248e4eac0978022802302a400e80fd011a3b848ba80112275006e00d915322520044765402181fa023400480ab0eea00849d581a9012e00aa010c0fd003a02340104009803a03f404680050011006e00d805f00da3b12014c04501550076255808d011e4f0400284ed0c5601ec31480fd0039009605a80bd0a7e011200ed0cf08923aa4059806d1bca025485f80b50b0201e200cc08d0031006e7728061227d003e89d80851dc1002605190ce800f02bc01a801d01525894004800f000e1dd400c802500664fac02986eb002b40640188f86800f4fa400e8005014e003c0178045002a006c0038547006a02a4004803d0aba0086002804e800f00740078015003600d405480090db600b482580250eea1dbc206875b007a02ec0028155000e033c1058058801f001400e80150036029c36d80bb01fa02fc07b8065008200b4b838037001e0244010802903a900de00e80f7000a03f405480a70db6011402b86b30daa02dc4ee401b814e006c08e95270089005600e80a7002a03dc0e84015806a00740548009015e5894053800527d200bc02280390076151c01b80150aba19740124015806e2a340128769015e00943ba81a90066005404e852909a500ee01a801d01520024016858f20961da40124009800a1b6c05d89e3090211f4922802f005a00240398581004606a40d1839f00dd007600289e30d5a0072014c3bd00ed007601d801d005100ee02492fc803b278c36d865d0ed21dd43b7840d0daa08f402a86ab08ce0174033806304be007482b912b0076458c8b090890cfe027a02ec08300d63b0c02e8ec880d7020c0358071224900b605a80b3005901be0ca815b016a00e42c64067a1f2440c02e90f0805300a4895912500ce44c2014c0292282017c8ad402980ba01bc8a340038052000a022c0450005007e00f800281a34904001407580ea000a026c04d000501060208002819b185400140c99bb6000a063c8a5000503164b280028187281c00140c1a5b6000a05ed407000502eea2a80028173478c00140b7a5ba000a05ac5ed000502ce2e88002816317c400140af8f52000a055c60f000502a63048002814f181c00140a58baa000a051d0b500223aa2017c6b3005d009625c8024812f027404b40a18d1a01a6922800500d2057204fc1e70cb204249d34049800a010c0244097812e39b2025c27304f6012ca8b409d9ac23fcc0c58f9e80930124085409ba18a017c85d40978e963ada04ad0b5122a42fa049d73f0dce481a014c6830d524ff497a82030051023e2988002811b14cc00140899cf23ffc0309006810b01848a84083a2563b340309140809f020c85f40458c122472014d6390419007e2ea86cc80273b64899806122910016001804f23fa007c00185f10052013c0018089000a023c37c891b25b20f6c8cf8013011900ae11680028053522c0194005811e1be40278003000a00742f8801329161b6c03f9168800b007c042808f0df2013c028804500a6000c0098153013a1a9c015891b25b20054530807f000a147c014401f803e0062047c6eb00a5007e0288045000617c4349801e809f014c37580030a6214cc00c8033090a1be4027808900264064046c1d90db6005c8bb408980060234298848500a2048c37c80130111007e353801e811b022c02881230df2000c009891b01131b6c0449176811747f40014017802e02b2044c0510026002a043d0bb218a01847584085845a0a9a041cea900c242d2040d0cf00fb42d402f90be80f702ac27284c6800b01440098045000a31cc69783fb00fa2f0c00180810c8a00cc1b4807b00310016002807d800617c436b804f800617542f880ff01f2276a002c051008a004c03e8c5917560f8c0d682810dd2173c8f0800511a633e41c8840b009d01f63748403000617c402880450026297c19c87090e161a5c00f803300fa0072040c5cf03b22a5203ec6e90026297c20183390e16146436d8051008a000c04e860d0b762a5412583de803f000c00c83a7003d01ee353801e80f326dc9224077878e0b5c09d40758ba25e2a008c499002101c624b801080df1254008406d89260042035c4910021019e247801080c31234008405f8916004202ec489002101661f7898080af0f3c15a4015802a406202ac0cf032d0146028800280a70304001404f88060b92026c5d523c600fc8eb40478022043493780e0808b004c171401f8a66026c0d48993003e12f49b88110808349b4b57403d83561e6c01940398232047401b402388aa008a01bc1a3004500c60c68eda805f139c26380af020500567da81871db500360068015014100ae04080c280533b4c808818d1f01003e2d9854513d6003a013c12b025a310a00fc4bb003e0042012cea70021008e0128032800f001c019401fa0fa01640368ec8802f1b2415c400782ae1e6a000c7af0001001636388d10f19000e003800100060a3c36383e503be00149ae81dd00ce00a42f5803105c50016000800703be))) (q (ReplayFast.packedGroup 4 0xf400380b301621dd40554007811e000c00080b3011a001400c802b016202ac00396a30029000e00080c90df10006047808d0002118c006801f0006002c04c801d001e02bc37c400b811a007c004808f0016029405c80d12f5249dc009804d0232030c0144013803e007400480d1017202ec046800d000600040478463000a040c009802d0095004e9bc80c50df1002e015808d001a007c001800100360024013815708aa12bc92c801f0042023400f80010036023c2318013011a003400f8003019a023c00084630016005c0ec8088804f007c00e808d001a00040478463004e00f4016c775001d009e010801f801a009c016800d011a023c0008463000a013c3ba80bf214a00ac05f80051fca06240c78fa91eba019401f92d5003e4a32016c02d000a0234047800108c6021c87490c501ee142c793402d801a009e004800526361294081400d801a0014867400d811a023c0008463000a003400389e30059006e047932c801b00340468005003a01f2006c0052d490006002802f241a000400680270c5202340189187230a1134008801b22a603dc2858f2a80630014017920d000200340138629011a4394226802d8022026a013d0df0dfe43a2006c02f0012001434b89f3001a0144018400d8cba000400290e4800300bc3148009011e) (q (ReplayFast.packedGroup 2 0x1d42338115139a276cba440078006023c0039355000a12b4b528007011a023c001804308ce008c0004007811a0014040800301ee001406080210816014c46b8f228007002404680050206000c02780010012023c04680050022071c31989870049000e0018005000e198433396a4800f023c0468a8d0002) (ReplayFast.packedGroup 1 0x402980050dd6434a000c00101161be2000c00101660024047808d000a000c07b80070022071c9fb80bf0c5202d429f93010ace)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39656 : (runProg 6 (evenMask 217) (s39656,get4 s39656 0) p39656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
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
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h24 h39 h44 h56 h62 h64 h72 h79 h80 h87 h103 h108 h120 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s39656 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3512,(R Z7448 u80 80),(R u1 Z3 1)⟩,⟨Z906,Z4426,Z906,Z906⟩,⟨(R u29 Z1566 29),Z5358,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2459 u64 64),Z6533,(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨(R Z164 u8 8),Z3721,Z7584,(R Z164 u8 8)⟩,⟨(R u29 Z1044 29),Z4588,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1814 u103 103),(R Z5509 u87 87),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),(R Z6790 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z398 72),Z4062,(R Z7704 u64 64),(R u72 Z398 72)⟩,⟨Z1317,(R Z4966 u87 87),Z1317,Z1317⟩,⟨(R u39 Z1983 39),Z5662,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2843 56),(R Z6973 u24 24),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z566,(R Z4258 u87 87),(R (R (R Z7831 u44 44) u64 64) u108 108),Z566⟩,⟨(R Z1439 u60 60),(R Z5106 u87 87),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2229,Z6088,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7268,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R Z7479 u80 80),(R u65 Z31 65)⟩,⟨Z943,Z4468,Z943,Z943⟩,⟨Z1639,Z5389,Z1639,Z1639⟩,⟨(R u49 Z2500 49),(R Z6600 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z191,Z3765,(R Z7626 u64 64),Z191⟩,⟨(R Z1119 u24 24),Z4651,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1847,(R Z5533 u87 87),Z1847,Z1847⟩,⟨(R u124 Z2663 124),(R Z6817 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z459,Z4087,(R Z7731 u64 64),Z459⟩,⟨Z1348,Z4992,Z1348,Z1348⟩,⟨(R u39 Z2035 39),Z5710,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2934 113),(R Z7107 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4294,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1456,Z5131,Z1456,Z1456⟩,⟨(R u45 Z2306 45),(R (R Z6301 u24 24) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3258,(R Z7303 u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R Z7508 u24 24),(R u65 Z64 65)⟩,⟨Z992,Z4511,Z992,Z992⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5434,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),Z6656,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3845,(R Z7654 u24 24),(R u72 Z275 72)⟩,⟨Z1144,Z4707,Z1144,Z1144⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5571 u87 87),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u62 Z2743 62),Z6840,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z497,(R Z4134 u87 87),(R (R Z7769 u44 44) u108 108),Z497⟩,⟨Z1380,Z5023,Z1380,Z1380⟩,⟨(R u109 Z2115 109),Z5756,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3018,(R Z7196 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z715,Z4334,Z715,Z715⟩,⟨(R u93 Z1486 93),Z5160,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6384,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3331,(R Z7400 u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,Z7558,(R u1 Z104 1)⟩,⟨Z1026,Z4535,Z1026,Z1026⟩,⟨Z1756,Z5463,Z1756,Z1756⟩,⟨(R u113 Z2551 113),Z6755,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z298,Z3880,(R Z7678 u24 24),Z298⟩,⟨(R u72 Z1244 72),Z4941,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z1950,Z5608,Z1950,Z1950⟩,⟨Z2787,(R (R (R Z6868 u44 44) u64 64) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z522,Z4155,(R (R Z7800 u44 44) u108 108),Z522⟩,⟨Z1409,Z5083,Z1409,Z1409⟩,⟨Z2180,Z5956,Z2180,Z2180⟩,⟨Z3051,(R Z7233 u24 24),Z3051,Z3051⟩⟩,⟨⟨(R (R Z798 u8 8) u15 15),(R Z4374 u87 87),(R (R Z798 u8 8) u15 15),(R (R Z798 u8 8) u15 15)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5329 u87 87),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2383 45),(R Z6460 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3452,(R (R Z7425 u24 24) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,(R (R Z7460 u64 64) u80 80),(R u65 Z19 65)⟩,⟨Z921,Z4434,Z921,Z921⟩,⟨(R u93 Z1583 93),Z5366,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2475,(R (R Z6544 u44 44) u108 108),Z2475,Z2475⟩⟩,⟨⟨(R u72 Z172 72),Z3737,(R (R Z7605 u44 44) u108 108),(R u72 Z172 72)⟩,⟨Z1065,Z4597,Z1065,Z1065⟩,⟨Z1819,(R Z5514 u87 87),Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z6795,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R Z4066 u87 87),(R Z7711 u64 64),(R (R u72 Z404 72) u80 80)⟩,⟨Z1325,(R Z4972 u87 87),Z1325,Z1325⟩,⟨(R u39 Z1990 39),Z5667,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6988,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z571,Z4264,Z7843,Z571⟩,⟨(R u124 Z1443 124),(R Z5114 u87 87),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2236 u108 108),(R (R Z6144 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R (R Z7277 u44 44) u64 64) u108 108),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3582,(R (R Z7487 u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z954,Z4476,Z954,Z954⟩,⟨Z1647,Z5411,Z1647,Z1647⟩,⟨(R u113 Z2506 113),Z6609,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R Z7638 u24 24),(R u65 Z221 65)⟩,⟨Z1124,Z4656,Z1124,Z1124⟩,⟨Z1854,(R Z5541 u87 87),Z1854,Z1854⟩,⟨(R Z2677 u120 120),(R (R (R Z6822 u24 24) u44 44) u108 108),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z470,Z4098,(R Z7740 u64 64),Z470⟩,⟨Z1354,Z4997,Z1354,Z1354⟩,⟨(R u56 Z2044 56),Z5718,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 Z2964 62),(R (R Z7130 u44 44) u108 108),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4314 u87 87),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1460,Z5138,Z1460,Z1460⟩,⟨(R u109 Z2315 109),(R Z6316 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3296 124),(R (R (R Z7336 u24 24) u44 44) u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R (R Z7515 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z999,Z4515,Z999,Z999⟩,⟨Z1712,Z5443,Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z6676,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z282,Z3852,(R Z7661 u24 24),Z282⟩,⟨Z1160,(R Z4907 u87 87),Z1160,Z1160⟩,⟨Z1924,Z5587,Z1924,Z1924⟩,⟨(R u56 Z2750 56),(R (R Z6849 u44 44) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z501,Z4139,(R (R Z7777 u44 44) u108 108),Z501⟩,⟨Z1384,Z5037,Z1384,Z1384⟩,⟨Z2136,Z5774,Z2136,Z2136⟩,⟨(R u124 Z3026 124),(R (R Z7201 u64 64) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4343,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1492 93),Z5178,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),(R Z6404 u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3339,(R Z7406 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3686,(R Z7568 u24 24),(R u65 Z118 65)⟩,⟨Z1030,Z4552,Z1030,Z1030⟩,⟨Z1762,Z5468,Z1762,Z1762⟩,⟨(R u113 Z2555 113),Z6760,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3884,(R (R Z7684 u24 24) u64 64),(R (R Z321 u8 8) u15 15)⟩,⟨Z1278,Z4947,Z1278,Z1278⟩,⟨Z1961,Z5619,Z1961,Z1961⟩,⟨(R u56 Z2796 56),Z6875,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u79 Z543 79),Z4164,Z7808,(R u79 Z543 79)⟩,⟨Z1413,Z5090,Z1413,Z1413⟩,⟨(R Z2185 u108 108),Z6000,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3083 124),Z7244,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4384 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),(R Z5339 u87 87),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2394 45),(R Z6476 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3458,(R (R Z7429 u24 24) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R Z7464 u80 80),(R u65 Z23 65)⟩,⟨Z927,Z4446,Z927,Z927⟩,⟨Z1606,Z5373,Z1606,Z1606⟩,⟨(R Z2485 u80 80),Z6560,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u72 Z179 72),Z3756,(R (R Z7612 u44 44) u108 108),(R u72 Z179 72)⟩,⟨(R Z1091 u87 87),Z4602,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1825,(R Z5521 u87 87),Z1825,Z1825⟩,⟨(R u113 Z2615 113),Z6802,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4074,(R (R Z7715 u44 44) u108 108),(R u1 Z420 1)⟩,⟨Z1330,Z4979,Z1330,Z1330⟩,⟨(R u39 Z2000 39),Z5675,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u49 Z2895 49),(R (R Z7017 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z579,Z4276,Z579,Z579⟩,⟨(R u124 Z1448 124),Z5118,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R Z2240 u108 108),Z6192,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3211,Z7283,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,Z7495,(R u1 Z40 1)⟩,⟨Z971,Z4486,Z971,Z971⟩,⟨(R Z1656 u80 80),(R Z5421 u87 87),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2510 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3826,(R (R Z7642 u24 24) u64 64),(R Z244 u77 77)⟩,⟨Z1133,Z4674,Z1133,Z1133⟩,⟨Z1863,(R Z5546 u87 87),Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z478,Z4104,(R (R Z7748 u44 44) u108 108),Z478⟩,⟨Z1358,Z5005,Z1358,Z1358⟩,⟨(R u72 Z2071 72),Z5732,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z2976 124),(R Z7169 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4320,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1473 29),Z5143,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),(R Z6332 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7366,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z87,Z3642,(R Z7521 u64 64),Z87⟩,⟨Z1009,Z4519,Z1009,Z1009⟩,⟨Z1735,Z5448,Z1735,Z1735⟩,⟨(R u49 Z2527 49),(R Z6700 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3868,(R (R (R Z7668 u24 24) u44 44) u108 108),(R u72 Z286 72)⟩,⟨(R Z1170 u24 24),Z4911,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1937,Z5593,Z1937,Z1937⟩,⟨Z2770,Z6858,Z2770,Z2770⟩⟩,⟨⟨Z505,Z4144,(R (R (R Z7781 u44 44) u64 64) u108 108),Z505⟩,⟨Z1394,Z5050,Z1394,Z1394⟩,⟨Z2156,Z5797,Z2156,Z2156⟩,⟨(R u124 Z3031 124),Z7212,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4350,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5317,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2356 109),(R (R Z6424 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3353,(R Z7412 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3707,(R Z7573 u24 24),(R u65 Z128 65)⟩,⟨Z1035,Z4565,Z1035,Z1035⟩,⟨(R u39 Z1771 39),Z5476,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨Z2575,(R Z6779 u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z382 72),Z3947,(R (R Z7690 u44 44) u108 108),(R u72 Z382 72)⟩,⟨(R u93 Z1292 93),Z4954,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,Z5638,Z1969,Z1969⟩,⟨(R u39 Z2807 39),(R Z6935 u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z548,Z4170,(R Z7816 u64 64),Z548⟩,⟨Z1418,Z5095,Z1418,Z1418⟩,⟨Z2189,Z6012,Z2189,Z2189⟩,⟨(R u124 Z3091 124),(R (R Z7250 u44 44) u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4402 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),Z5343,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6485 u24 24),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3489,(R Z7434 u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R (R (R Z7470 u44 44) u80 80) u108 108),(R u65 Z27 65)⟩,⟨Z933,Z4451,Z933,Z933⟩,⟨(R Z1629 u64 64),Z5381,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2493 49),Z6584,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u72 Z184 72),Z3761,Z7619,(R u72 Z184 72)⟩,⟨Z1105,Z4618,Z1105,Z1105⟩,⟨Z1834,(R Z5526 u87 87),Z1834,Z1834⟩,⟨(R u56 Z2635 56),(R (R Z6811 u44 44) u108 108),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4080,Z7723,(R u65 Z441 65)⟩,⟨Z1343,Z4985,Z1343,Z1343⟩,⟨Z2030,Z5692,Z2030,Z2030⟩,⟨(R u113 Z2921 113),(R Z7030 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z593,Z4286,Z593,Z593⟩,⟨(R u124 Z1452 124),Z5126,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2301 45),Z6228,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7289 u64 64),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R Z7501 u24 24),(R u1 Z44 1)⟩,⟨Z986,Z4494,Z986,Z986⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5426 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z264,Z3831,(R Z7648 u24 24),Z264⟩,⟨Z1139,Z4691,Z1139,Z1139⟩,⟨(R Z1868 u108 108),(R Z5554 u87 87),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2731,Z6833,Z2731,Z2731⟩⟩,⟨⟨Z491,Z4126,(R (R Z7752 u44 44) u108 108),Z491⟩,⟨Z1368,Z5015,Z1368,Z1368⟩,⟨(R u45 Z2084 45),Z5742,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2997 u126 126),(R (R Z7190 u24 24) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z694,Z4327,Z694,Z694⟩,⟨(R u29 Z1480 29),Z5152,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6353 u24 24),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3320,Z7384,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3674,(R (R Z7546 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z1019,Z4528,Z1019,Z1019⟩,⟨Z1751,Z5455,Z1751,Z1751⟩,⟨(R u49 Z2531 49),(R (R Z6741 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z290,Z3876,(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),Z290⟩,⟨Z1174,Z4916,Z1174,Z1174⟩,⟨Z1946,Z5601,Z1946,Z1946⟩,⟨(R Z2783 u120 120),(R (R Z6864 u44 44) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z509,Z4148,(R Z7793 u64 64),Z509⟩,⟨Z1403,Z5077,Z1403,Z1403⟩,⟨Z2161,Z5842,Z2161,Z2161⟩,⟨(R u124 Z3035 124),(R Z7227 u24 24),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z789,Z4367,Z789,Z789⟩,⟨(R u29 Z1503 29),Z5322,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z6440,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3375,(R Z7419 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z156,Z3715,(R (R Z7577 u24 24) u64 64),Z156⟩,⟨Z1039,Z4570,Z1039,Z1039⟩,⟨Z1799,Z5493,Z1799,Z1799⟩,⟨(R u49 Z2579 49),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z389 72),Z4050,(R (R Z7698 u44 44) u108 108),(R u72 Z389 72)⟩,⟨Z1309,Z4959,Z1309,Z1309⟩,⟨Z1974,Z5654,Z1974,Z1974⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),(R Z6942 u80 80),(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u79 Z556 79),Z4187,(R (R Z7824 u44 44) u108 108),(R u79 Z556 79)⟩,⟨Z1425,(R Z5102 u87 87),Z1425,Z1425⟩,⟨(R Z2210 u44 44),Z6072,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7260,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z894,(R Z4419 u87 87),Z894,Z894⟩,⟨(R u29 Z1554 29),Z5351,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,(R (R Z6508 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3496,(R Z7440 u80 80),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3521,(R (R Z7452 u64 64) u80 80),(R u1 Z7 1)⟩,⟨Z907,Z4427,Z907,Z907⟩,⟨(R u29 Z1568 29),Z5362,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2460 u44 44) u64 64),Z6536,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨Z165,Z3722,(R Z7587 u64 64),Z165⟩,⟨(R u29 Z1051 29),Z4594,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1815,(R Z5510 u87 87),Z1815,Z1815⟩,⟨(R u113 Z2602 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4063,(R (R Z7705 u44 44) u108 108),(R (R u72 Z400 72) u80 80)⟩,⟨Z1321,(R Z4967 u87 87),Z1321,Z1321⟩,⟨(R u39 Z1984 39),Z5663,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2846 56),(R (R (R Z6975 u24 24) u44 44) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z567,(R Z4260 u87 87),Z7833,Z567⟩,⟨Z1440,(R Z5108 u87 87),Z1440,Z1440⟩,⟨Z2230,Z6092,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7272 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R Z7480 u80 80),(R u65 Z32 65)⟩,⟨Z944,Z4470,Z944,Z944⟩,⟨Z1641,Z5398,Z1641,Z1641⟩,⟨(R u49 Z2502 49),(R (R Z6601 u44 44) u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z194,Z3767,(R Z7629 u64 64),Z194⟩,⟨Z1120,Z4652,Z1120,Z1120⟩,⟨Z1848,(R Z5535 u87 87),Z1848,Z1848⟩,⟨(R u124 Z2668 124),(R Z6818 u24 24),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z460,Z4088,Z7733,Z460⟩,⟨Z1349,Z4993,Z1349,Z1349⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5711,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2946,(R (R (R Z7111 u24 24) u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4296,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u124 Z1457 124),Z5132,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6304 u24 24) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3260,(R Z7308 u24 24),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R Z7509 u24 24),(R u65 Z65 65)⟩,⟨Z993,Z4512,Z993,Z993⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5436,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),Z6660,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3847,(R Z7656 u24 24),(R u72 Z276 72)⟩,⟨Z1145,Z4708,Z1145,Z1145⟩,⟨(R u109 Z1905 109),(R Z5572 u87 87),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z6841 u44 44) u108 108),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z498,(R Z4135 u87 87),Z7770,Z498⟩,⟨Z1381,Z5024,Z1381,Z1381⟩,⟨(R u109 Z2116 109),Z5760,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3019,(R Z7197 u80 80),Z3019,Z3019⟩⟩,⟨⟨Z716,Z4335,Z716,Z716⟩,⟨(R u93 Z1488 93),Z5164,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2333 45),Z6388,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3333,(R Z7401 u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3682,(R Z7560 u64 64),(R u65 Z115 65)⟩,⟨Z1027,Z4536,Z1027,Z1027⟩,⟨Z1759,Z5464,Z1759,Z1759⟩,⟨(R u113 Z2552 113),Z6756,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3881,(R Z7679 u24 24),Z300⟩,⟨(R (R Z1249 u87 87) u120 120),Z4942,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z1951,Z5610,Z1951,Z1951⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6869,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u79 Z539 79),Z4156,(R (R Z7801 u44 44) u108 108),(R u79 Z539 79)⟩,⟨Z1410,Z5087,Z1410,Z1410⟩,⟨Z2182,(R Z5984 u24 24),Z2182,Z2182⟩,⟨(R u124 Z3079 124),(R (R Z7237 u24 24) u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R Z799 u8 8) u15 15),(R Z4378 u87 87),(R (R Z799 u8 8) u15 15),(R (R Z799 u8 8) u15 15)⟩,⟨(R u29 Z1508 29),(R Z5331 u87 87),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6464 u24 24),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3454,(R (R Z7426 u24 24) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3533,(R (R (R Z7461 u44 44) u80 80) u108 108),(R u65 Z20 65)⟩,⟨Z923,Z4435,Z923,Z923⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5367,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R Z2482 u108 108),Z6548,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u72 Z173 72),Z3738,Z7607,(R u72 Z173 72)⟩,⟨(R u93 Z1076 93),Z4598,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,(R Z5515 u87 87),Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R (R Z6799 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R Z4067 u87 87),(R (R Z7712 u44 44) u108 108),(R (R u72 Z405 72) u80 80)⟩,⟨Z1327,(R Z4973 u87 87),Z1327,Z1327⟩,⟨(R u39 Z1996 39),Z5671,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z6994 u44 44) u108 108),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z573,Z4266,(R Z7845 u64 64),Z573⟩,⟨Z1445,Z5115,Z1445,Z1445⟩,⟨(R Z2237 u108 108),Z6156,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7278,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3585,(R Z7489 u24 24),(R u1 Z37 1)⟩,⟨Z959,Z4478,Z959,Z959⟩,⟨Z1650,(R Z5418 u87 87),Z1650,Z1650⟩,⟨(R u113 Z2507 113),Z6613,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3794,(R Z7639 u24 24),(R u65 Z227 65)⟩,⟨Z1125,Z4670,Z1125,Z1125⟩,⟨Z1856,(R Z5542 u87 87),Z1856,Z1856⟩,⟨Z2681,(R Z6823 u24 24),Z2681,Z2681⟩⟩,⟨⟨Z471,Z4099,(R (R Z7741 u44 44) u108 108),Z471⟩,⟨Z1355,Z5001,Z1355,Z1355⟩,⟨(R u56 Z2047 56),Z5719,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 Z2965 62),(R Z7162 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4315 u87 87),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1468 29),Z5139,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),(R (R (R Z6321 u44 44) u80 80) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3297 124),(R Z7341 u24 24),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,Z7516,(R u65 Z69 65)⟩,⟨Z1003,Z4516,Z1003,Z1003⟩,⟨Z1723,Z5444,Z1723,Z1723⟩,⟨(R u49 Z2524 49),Z6680,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z283,Z3854,(R Z7662 u24 24),Z283⟩,⟨Z1164,Z4908,Z1164,Z1164⟩,⟨Z1931,Z5588,Z1931,Z1931⟩,⟨(R u62 Z2751 62),(R Z6855 u64 64),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z502,Z4140,(R (R Z7778 u44 44) u108 108),Z502⟩,⟨Z1385,Z5041,Z1385,Z1385⟩,⟨Z2144,Z5778,Z2144,Z2144⟩,⟨(R u124 Z3028 124),(R Z7203 u24 24),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4346,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1493 93),Z5182,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6408,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3341,(R Z7408 u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3688,(R Z7570 u24 24),(R u65 Z125 65)⟩,⟨Z1031,Z4555,Z1031,Z1031⟩,⟨Z1763,Z5472,Z1763,Z1763⟩,⟨(R u113 Z2556 113),Z6761,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3885,(R (R Z7686 u24 24) u64 64),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u93 Z1281 93),Z4951,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1962,Z5620,Z1962,Z1962⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6877 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u79 Z544 79),Z4166,Z7809,(R u79 Z544 79)⟩,⟨Z1414,Z5091,Z1414,Z1414⟩,⟨(R Z2186 u108 108),(R (R Z6001 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3085 124),Z7245,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4387 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1528 93),Z5340,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6477 u24 24),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3469,(R (R Z7430 u24 24) u80 80),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,(R (R Z7467 u64 64) u80 80),(R u65 Z24 65)⟩,⟨Z930,Z4447,Z930,Z930⟩,⟨Z1612,Z5375,Z1612,Z1612⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6573 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u72 Z180 72),Z3758,(R (R Z7615 u44 44) u108 108),(R u72 Z180 72)⟩,⟨Z1095,Z4603,Z1095,Z1095⟩,⟨Z1828,(R Z5522 u87 87),Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R Z6805 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4077,(R (R (R Z7717 u44 44) u64 64) u108 108),(R u1 Z426 1)⟩,⟨Z1333,Z4980,Z1333,Z1333⟩,⟨(R u39 Z2001 39),Z5679,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u49 Z2901 49),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z582,Z4277,Z582,Z582⟩,⟨(R u124 Z1449 124),Z5120,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2297 45),(R (R Z6208 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7284,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,Z7496,(R u1 Z41 1)⟩,⟨(R Z983 u87 87),Z4487,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1657 u80 80),(R Z5422 u87 87),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2511 113),(R (R Z6633 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z3827,(R Z7643 u24 24),Z247⟩,⟨Z1134,Z4675,Z1134,Z1134⟩,⟨(R Z1865 u108 108),(R Z5550 u87 87),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2713 113),Z6829,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z486,Z4118,(R (R Z7749 u44 44) u108 108),Z486⟩,⟨Z1359,Z5006,Z1359,Z1359⟩,⟨(R u72 Z2074 72),Z5733,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 Z2986 124),(R (R Z7181 u44 44) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z671,Z4322,Z671,Z671⟩,⟨(R u29 Z1474 29),Z5147,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),(R Z6333 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3317,Z7373,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3656,(R (R Z7524 u44 44) u108 108),Z88⟩,⟨(R Z1010 u24 24),Z4520,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1736,Z5449,Z1736,Z1736⟩,⟨(R u49 Z2528 49),(R Z6712 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3873,(R (R (R Z7669 u24 24) u44 44) u108 108),(R u72 Z287 72)⟩,⟨(R Z1171 u24 24),Z4912,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1940,Z5597,Z1940,Z1940⟩,⟨Z2779,Z6859,Z2779,Z2779⟩⟩,⟨⟨Z506,Z4145,(R Z7786 u64 64),Z506⟩,⟨Z1396,Z5073,Z1396,Z1396⟩,⟨(R Z2157 u44 44),Z5801,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3032 124),(R Z7215 u24 24),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4351,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨Z1500,Z5318,Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z6428,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3357,(R Z7415 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3708,(R Z7574 u24 24),(R u65 Z129 65)⟩,⟨Z1036,Z4567,Z1036,Z1036⟩,⟨(R u39 Z1782 39),Z5480,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2576 49),(R Z6780 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3950,Z7691,(R u72 Z383 72)⟩,⟨(R u93 Z1293 93),Z4955,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1971,Z5642,Z1971,Z1971⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6936 u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u79 Z550 79),Z4171,(R (R Z7819 u44 44) u108 108),(R u79 Z550 79)⟩,⟨Z1419,Z5096,Z1419,Z1419⟩,⟨Z2203,Z6016,Z2203,Z2203⟩,⟨(R u124 Z3093 124),Z7252,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4403 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),Z5345,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2420 109),(R Z6488 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3491,(R (R (R Z7437 u44 44) u80 80) u108 108),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,(R (R (R Z7471 u44 44) u80 80) u108 108),(R u65 Z28 65)⟩,⟨Z934,Z4452,Z934,Z934⟩,⟨(R (R Z1630 u24 24) u64 64),Z5383,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u49 Z2494 49),Z6588,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u72 Z185 72),Z3762,(R Z7622 u64 64),(R u72 Z185 72)⟩,⟨Z1114,Z4619,Z1114,Z1114⟩,⟨Z1837,(R Z5527 u87 87),Z1837,Z1837⟩,⟨(R u56 Z2647 56),Z6812,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4082,Z7724,(R u65 Z446 65)⟩,⟨Z1345,Z4986,Z1345,Z1345⟩,⟨(R u39 Z2031 39),Z5697,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2927 113),(R Z7033 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z594,Z4288,Z594,Z594⟩,⟨Z1453,Z5127,Z1453,Z1453⟩,⟨(R u45 Z2302 45),(R (R Z6265 u44 44) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3237 u61 61),Z7290,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R (R (R Z7505 u24 24) u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R Z988 u87 87),Z4495,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5430 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z265,Z3832,(R (R Z7651 u24 24) u64 64),Z265⟩,⟨Z1140,Z4692,Z1140,Z1140⟩,⟨(R Z1869 u108 108),(R Z5558 u87 87),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2734,Z6834,Z2734,Z2734⟩⟩,⟨⟨Z492,Z4128,(R (R (R Z7753 u44 44) u64 64) u108 108),Z492⟩,⟨Z1369,Z5016,Z1369,Z1369⟩,⟨(R u45 Z2095 45),Z5746,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2999,(R Z7191 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z695,Z4328,Z695,Z695⟩,⟨(R (R u29 Z1483 29) u61 61),Z5156,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2329,(R Z6356 u24 24),Z2329,Z2329⟩,⟨Z3321,(R Z7391 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3675,(R (R (R Z7551 u44 44) u64 64) u108 108),(R u1 Z92 1)⟩,⟨Z1021,Z4531,Z1021,Z1021⟩,⟨Z1753,Z5457,Z1753,Z1753⟩,⟨(R u49 Z2532 49),(R Z6749 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z291,Z3877,(R Z7673 u24 24),Z291⟩,⟨Z1238,Z4920,Z1238,Z1238⟩,⟨Z1947,Z5602,Z1947,Z1947⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z6865 u44 44) u108 108),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z510,Z4150,(R (R Z7797 u44 44) u108 108),Z510⟩,⟨Z1406,Z5078,Z1406,Z1406⟩,⟨Z2170,Z5846,Z2170,Z2170⟩,⟨Z3038,(R Z7229 u24 24),Z3038,Z3038⟩⟩,⟨⟨Z790,Z4368,Z790,Z790⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5326,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2364 109),Z6444,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3382,(R Z7420 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z161,Z3716,(R (R Z7581 u44 44) u108 108),Z161⟩,⟨Z1040,Z4572,Z1040,Z1040⟩,⟨Z1800,Z5494,Z1800,Z1800⟩,⟨(R u49 Z2588 49),(R Z6787 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z391 72),Z4051,Z7699,(R u72 Z391 72)⟩,⟨Z1311,Z4960,Z1311,Z1311⟩,⟨Z1975,Z5656,Z1975,Z1975⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),Z6954,(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u79 Z557 79),Z4188,(R (R Z7825 u44 44) u108 108),(R u79 Z557 79)⟩,⟨Z1427,(R Z5103 u87 87),Z1427,Z1427⟩,⟨(R Z2211 u44 44),(R (R Z6076 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7261,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z897,(R Z4420 u87 87),Z897,Z897⟩,⟨(R u29 Z1555 29),Z5352,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6516,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3498,(R Z7441 u80 80),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3527,(R Z7453 u80 80),(R u1 Z14 1)⟩,⟨Z908,Z4428,Z908,Z908⟩,⟨(R u93 Z1580 93),Z5363,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2461 u44 44) u64 64),Z6540,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨(R Z166 u8 8),Z3733,(R (R Z7590 u44 44) u108 108),(R Z166 u8 8)⟩,⟨(R u29 Z1056 29),Z4595,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1817 u103 103),(R Z5511 u87 87),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),Z6793,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4064,Z7707,(R (R u72 Z401 72) u80 80)⟩,⟨Z1322,(R Z4968 u87 87),Z1322,Z1322⟩,⟨(R u39 Z1987 39),Z5665,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2852 56),(R (R Z6981 u24 24) u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z568,Z4262,(R Z7836 u64 64),Z568⟩,⟨Z1441,(R Z5109 u87 87),Z1441,Z1441⟩,⟨Z2232,Z6132,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7273 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,(R (R Z7482 u64 64) u80 80),(R u65 Z34 65)⟩,⟨Z945,Z4471,Z945,Z945⟩,⟨Z1643,Z5403,Z1643,Z1643⟩,⟨(R u49 Z2504 49),(R (R Z6604 u44 44) u108 108),(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3773,(R (R (R Z7636 u24 24) u44 44) u108 108),(R u1 Z195 1)⟩,⟨(R Z1121 u24 24),Z4654,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1850,(R Z5536 u87 87),Z1850,Z1850⟩,⟨(R u124 Z2669 124),(R Z6819 u24 24),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z462,Z4094,(R (R Z7734 u44 44) u108 108),Z462⟩,⟨Z1350,Z4995,Z1350,Z1350⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5712,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u62 Z2952 62),(R Z7116 u24 24),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4310,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1458 124),Z5133,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2313 109),(R Z6312 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3261,(R Z7320 u24 24),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R Z7510 u24 24),(R u65 Z66 65)⟩,⟨Z997,Z4513,Z997,Z997⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5438,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),Z6664,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3849,(R (R Z7659 u24 24) u64 64),(R u72 Z277 72)⟩,⟨Z1146,Z4905,Z1146,Z1146⟩,⟨(R u109 Z1906 109),(R Z5576 u87 87),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z6847 u64 64),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z499,(R Z4136 u87 87),(R Z7775 u64 64),Z499⟩,⟨Z1382,Z5028,Z1382,Z1382⟩,⟨(R u109 Z2122 109),Z5769,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3020 u60 60),(R Z7198 u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4336,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1489 93),Z5173,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z6392,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3335,(R (R (R Z7404 u44 44) u80 80) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3683,(R Z7563 u64 64),(R u65 Z116 65)⟩,⟨Z1028,Z4550,Z1028,Z1028⟩,⟨Z1760,Z5466,Z1760,Z1760⟩,⟨(R u113 Z2553 113),(R (R Z6757 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3882,(R (R Z7681 u24 24) u64 64),(R u39 Z316 39)⟩,⟨Z1254,Z4943,Z1254,Z1254⟩,⟨Z1954,Z5612,Z1954,Z1954⟩,⟨(R u56 Z2792 56),(R Z6873 u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z541,Z4162,(R (R (R Z7802 u44 44) u64 64) u108 108),Z541⟩,⟨Z1411,(R Z5088 u87 87),Z1411,Z1411⟩,⟨(R Z2183 u108 108),Z5992,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3080 124),(R (R Z7241 u44 44) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z830,(R Z4379 u87 87),Z830,Z830⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5334 u87 87),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2385 45),(R (R (R Z6468 u24 24) u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3455,(R (R (R (R Z7427 u24 24) u44 44) u80 80) u108 108),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R Z7462 u80 80),(R u65 Z21 65)⟩,⟨Z924,Z4436,Z924,Z924⟩,⟨(R u93 Z1592 93),Z5368,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6552,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u72 Z174 72),Z3739,Z7608,(R u72 Z174 72)⟩,⟨(R u93 Z1077 93),Z4599,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,(R Z5516 u87 87),Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z6800,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4068 u87 87),(R (R Z7713 u44 44) u108 108),(R u1 Z408 1)⟩,⟨Z1328,(R Z4974 u87 87),Z1328,Z1328⟩,⟨(R u39 Z1998 39),Z5673,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7004,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z576,Z4270,(R Z7850 u64 64),Z576⟩,⟨(R u124 Z1446 124),Z5116,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2238 u108 108),Z6180,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7279,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,Z7490,(R u1 Z38 1)⟩,⟨Z960,Z4479,Z960,Z960⟩,⟨(R Z1653 u80 80),(R Z5419 u87 87),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2508 113),Z6620,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R Z7640 u24 24),(R u65 Z232 65)⟩,⟨Z1128,Z4671,Z1128,Z1128⟩,⟨Z1857,(R Z5544 u87 87),Z1857,Z1857⟩,⟨(R u49 Z2687 49),(R Z6824 u24 24),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z472,Z4102,Z7742,Z472⟩,⟨Z1356,Z5002,Z1356,Z1356⟩,⟨Z2067,Z5720,Z2067,Z2067⟩,⟨(R Z2970 u60 60),Z7163,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4318,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1470 29),Z5141,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3300,(R (R Z7346 u44 44) u108 108),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,Z7517,(R u65 Z70 65)⟩,⟨Z1004,Z4517,Z1004,Z1004⟩,⟨Z1729,Z5445,Z1729,Z1729⟩,⟨(R u49 Z2525 49),(R Z6685 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3861,(R Z7663 u24 24),(R u72 Z284 72)⟩,⟨Z1167,Z4909,Z1167,Z1167⟩,⟨Z1934,Z5589,Z1934,Z1934⟩,⟨(R u62 Z2752 62),(R (R Z6856 u44 44) u108 108),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z503,Z4142,(R (R Z7779 u44 44) u108 108),Z503⟩,⟨Z1386,Z5042,Z1386,Z1386⟩,⟨Z2145,Z5782,Z2145,Z2145⟩,⟨(R u124 Z3029 124),(R (R Z7208 u44 44) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z722 u77 77),Z4347,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1495 93),Z5186,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),Z6412,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3351,(R (R Z7410 u64 64) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3697,(R (R (R Z7571 u24 24) u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z1033,Z4556,Z1033,Z1033⟩,⟨Z1765,Z5474,Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R (R Z6772 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3886,(R (R Z7687 u24 24) u64 64),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u93 Z1286 93),(R Z4952 u87 87),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1963,Z5624,Z1963,Z1963⟩,⟨(R u39 Z2801 39),(R Z6880 u64 64),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u79 Z545 79),Z4167,(R Z7811 u64 64),(R u79 Z545 79)⟩,⟨Z1415,Z5092,Z1415,Z1415⟩,⟨Z2187,(R (R Z6004 u44 44) u108 108),Z2187,Z2187⟩,⟨(R u124 Z3087 124),Z7248,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4394 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1529 93),Z5341,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),(R Z6480 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3470,(R (R Z7431 u24 24) u80 80),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3543,(R (R (R Z7468 u44 44) u80 80) u108 108),(R u65 Z25 65)⟩,⟨Z931,Z4448,Z931,Z931⟩,⟨(R Z1627 u24 24),Z5376,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6576 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z181,Z3759,(R (R (R Z7617 u44 44) u64 64) u108 108),Z181⟩,⟨Z1101,Z4604,Z1101,Z1101⟩,⟨Z1830,(R Z5523 u87 87),Z1830,Z1830⟩,⟨(R u113 Z2617 113),(R Z6806 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4078,Z7718,(R u65 Z434 65)⟩,⟨Z1335,Z4981,Z1335,Z1335⟩,⟨(R u39 Z2002 39),Z5687,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u49 Z2902 49),Z7022,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z588 u44 44),Z4278,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1450,Z5121,Z1450,Z1450⟩,⟨(R u45 Z2298 45),Z6220,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7286 u64 64),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,Z7497,(R u1 Z42 1)⟩,⟨(R Z984 u87 87),Z4488,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1658 u80 80),(R Z5424 u87 87),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2512 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z255,Z3829,(R (R (R Z7645 u24 24) u44 44) u108 108),Z255⟩,⟨Z1135,Z4676,Z1135,Z1135⟩,⟨(R Z1866 u108 108),(R Z5552 u87 87),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2719 113),Z6830,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z488,Z4119,(R (R Z7750 u44 44) u108 108),Z488⟩,⟨Z1360,Z5007,Z1360,Z1360⟩,⟨(R (R Z2077 u103 103) u120 120),Z5737,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z2987 124),(R Z7188 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z682,Z4325,Z682,Z682⟩,⟨(R u29 Z1475 29),Z5148,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2323 109),(R Z6336 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3318,(R (R Z7379 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3671,(R (R Z7532 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R Z1014 u24 24),Z4526,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1737,Z5453,Z1737,Z1737⟩,⟨(R u49 Z2529 49),Z6726,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3874,(R (R (R Z7670 u24 24) u44 44) u108 108),(R u72 Z288 72)⟩,⟨(R Z1172 u24 24),Z4914,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,Z5598,Z1943,Z1943⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6862 u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z507,Z4146,Z7787,Z507⟩,⟨Z1400,(R Z5074 u87 87),Z1400,Z1400⟩,⟨(R Z2158 u44 44),Z5806,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3033 124),(R (R Z7220 u44 44) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4352,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1501 29),Z5320,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z6432,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3359,(R (R (R Z7416 u44 44) u80 80) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,(R Z7575 u24 24),(R u65 Z130 65)⟩,⟨Z1037,Z4568,Z1037,Z1037⟩,⟨(R u39 Z1783 39),Z5488,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2577 49),(R Z6782 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z385 72),Z3955,Z7692,(R u72 Z385 72)⟩,⟨Z1304,Z4956,Z1304,Z1304⟩,⟨Z1972,Z5646,Z1972,Z1972⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z6938 u80 80),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u79 Z551 79),Z4172,(R (R (R Z7822 u44 44) u64 64) u108 108),(R u79 Z551 79)⟩,⟨Z1421,Z5097,Z1421,Z1421⟩,⟨Z2204,(R Z6056 u24 24),Z2204,Z2204⟩,⟨(R u124 Z3096 124),Z7257,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4404 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1552 u126 126),Z5346,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6497,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3493,(R Z7438 u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3566,(R (R (R Z7472 u44 44) u80 80) u108 108),(R u65 Z29 65)⟩,⟨Z936,Z4466,Z936,Z936⟩,⟨(R (R Z1631 u24 24) u64 64),Z5384,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u49 Z2496 49),Z6596,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u72 Z186 72),Z3763,Z7623,(R u72 Z186 72)⟩,⟨(R Z1117 u24 24),Z4620,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1840 u44 44),(R Z5531 u87 87),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2652 u60 60),Z6813,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4084,(R Z7726 u64 64),(R u65 Z447 65)⟩,⟨Z1346,Z4990,Z1346,Z1346⟩,⟨(R u39 Z2032 39),Z5701,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2928 113),(R (R Z7070 u24 24) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z599,Z4290,Z599,Z599⟩,⟨(R u124 Z1454 124),Z5128,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2303 45),(R (R Z6268 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3245,(R Z7291 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R Z7506 u24 24),(R u65 Z62 65)⟩,⟨Z989,Z4496,Z989,Z989⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5432,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),(R (R (R Z6649 u44 44) u64 64) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z267,Z3842,(R Z7652 u24 24),Z267⟩,⟨Z1142,Z4705,Z1142,Z1142⟩,⟨(R Z1870 u108 108),(R Z5566 u87 87),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6835,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z495,Z4130,Z7754,Z495⟩,⟨Z1370,Z5020,Z1370,Z1370⟩,⟨Z2107,Z5754,Z2107,Z2107⟩,⟨Z3012,(R Z7194 u80 80),Z3012,Z3012⟩⟩,⟨⟨Z696,Z4330,Z696,Z696⟩,⟨(R u93 Z1484 93),Z5158,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z6360,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3325,(R Z7398 u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3677,Z7552,(R u1 Z100 1)⟩,⟨Z1022,Z4532,Z1022,Z1022⟩,⟨Z1754,Z5458,Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R Z6752 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z292,Z3878,(R Z7675 u24 24),Z292⟩,⟨(R u72 Z1239 72),(R Z4938 u87 87),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z1948,Z5603,Z1948,Z1948⟩,⟨(R Z2785 u126 126),(R (R Z6866 u44 44) u108 108),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z511,Z4152,(R (R Z7798 u44 44) u108 108),Z511⟩,⟨Z1407,Z5079,Z1407,Z1407⟩,⟨Z2171,Z5856,Z2171,Z2171⟩,⟨Z3043,(R (R (R Z7231 u24 24) u44 44) u108 108),Z3043,Z3043⟩⟩,⟨⟨Z793,(R Z4370 u87 87),Z793,Z793⟩,⟨(R u29 Z1505 29),(R Z5327 u87 87),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2381 u126 126),(R Z6456 u24 24),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3434,(R (R Z7422 u64 64) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3718,Z7582,(R Z162 u8 8)⟩,⟨Z1041,Z4586,Z1041,Z1041⟩,⟨(R Z1812 u103 103),Z5498,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),(R Z6788 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z392 72),Z4052,Z7700,(R u72 Z392 72)⟩,⟨Z1315,Z4961,Z1315,Z1315⟩,⟨Z1976,Z5657,Z1976,Z1976⟩,⟨(R (R Z2839 u87 87) u103 103),(R Z6959 u24 24),(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨Z562,Z4254,(R (R (R Z7826 u44 44) u64 64) u108 108),Z562⟩,⟨Z1430,(R Z5104 u87 87),Z1430,Z1430⟩,⟨(R Z2212 u44 44),Z6080,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7265 u44 44) u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z900,Z4422,Z900,Z900⟩,⟨(R u29 Z1557 29),Z5353,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2457 u44 44),Z6520,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3500,(R Z7445 u80 80),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R (R (R Z7454 u44 44) u80 80) u108 108),(R u1 Z18 1)⟩,⟨Z920,Z4432,Z920,Z920⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5364,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨Z2469,(R (R Z6541 u44 44) u108 108),Z2469,Z2469⟩⟩,⟨⟨(R Z167 u8 8),Z3735,(R (R Z7598 u44 44) u108 108),(R Z167 u8 8)⟩,⟨(R u29 Z1057 29),Z4596,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1818,(R Z5512 u87 87),Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R Z6794 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R Z4065 u87 87),Z7708,(R (R u72 Z403 72) u80 80)⟩,⟨Z1323,(R Z4970 u87 87),Z1323,Z1323⟩,⟨(R u39 Z1989 39),Z5666,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6987,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z570,Z4263,(R Z7839 u64 64),Z570⟩,⟨Z1442,(R Z5110 u87 87),Z1442,Z1442⟩,⟨Z2235,Z6136,Z2235,Z2235⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7274 u44 44) u108 108),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3581,(R (R Z7485 u64 64) u80 80),Z35⟩,⟨Z953,Z4472,Z953,Z953⟩,⟨Z1645,Z5407,Z1645,Z1645⟩,⟨(R u49 Z2505 49),Z6608,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3774,(R Z7637 u24 24),(R u1 Z200 1)⟩,⟨Z1122,Z4655,Z1122,Z1122⟩,⟨Z1851,(R Z5537 u87 87),Z1851,Z1851⟩,⟨(R u124 Z2674 124),(R Z6820 u24 24),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z465,Z4095,Z7736,Z465⟩,⟨Z1353,Z4996,Z1353,Z1353⟩,⟨(R u56 Z2042 56),Z5716,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 Z2953 62),(R (R Z7117 u24 24) u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z615 u108 108),Z4312,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u124 Z1459 124),Z5137,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2314 109),(R Z6313 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3263,(R Z7332 u24 24),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R (R Z7511 u24 24) u64 64),(R u65 Z67 65)⟩,⟨Z998,Z4514,Z998,Z998⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5442,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,Z6668,Z2522,Z2522⟩⟩,⟨⟨Z281,Z3850,(R (R (R Z7660 u24 24) u44 44) u108 108),Z281⟩,⟨Z1147,Z4906,Z1147,Z1147⟩,⟨(R Z1920 u103 103),(R Z5580 u87 87),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6848,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z500,Z4138,(R (R Z7776 u44 44) u108 108),Z500⟩,⟨Z1383,Z5036,Z1383,Z1383⟩,⟨Z2133,Z5773,Z2133,Z2133⟩,⟨(R Z3023 u60 60),(R Z7199 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4342,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1490 93),Z5177,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6401 u24 24),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3337,(R Z7405 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,(R Z7567 u24 24),(R u65 Z117 65)⟩,⟨Z1029,Z4551,Z1029,Z1029⟩,⟨Z1761,Z5467,Z1761,Z1761⟩,⟨(R u113 Z2554 113),Z6759,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u39 Z319 39),Z3883,(R Z7683 u24 24),(R u39 Z319 39)⟩,⟨(R u29 Z1255 29),Z4946,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1960,Z5616,Z1960,Z1960⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6874,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z542,Z4163,Z7804,Z542⟩,⟨Z1412,Z5089,Z1412,Z1412⟩,⟨(R Z2184 u108 108),Z5996,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3082 124),Z7243,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4380 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5335 u87 87),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6472 u24 24),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3456,(R (R Z7428 u24 24) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,(R Z7463 u80 80),(R u65 Z22 65)⟩,⟨Z926,Z4442,Z926,Z926⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5372,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6556,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u72 Z178 72),Z3741,(R Z7611 u64 64),(R u72 Z178 72)⟩,⟨(R u93 Z1088 93),Z4600,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1824,(R Z5520 u87 87),Z1824,Z1824⟩,⟨(R u113 Z2614 113),Z6801,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4070,(R (R Z7714 u44 44) u108 108),(R u1 Z415 1)⟩,⟨Z1329,(R Z4978 u87 87),Z1329,Z1329⟩,⟨(R u39 Z1999 39),Z5674,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7009 u44 44) u108 108),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z577,Z4274,Z577,Z577⟩,⟨Z1447,Z5117,Z1447,Z1447⟩,⟨(R Z2239 u108 108),Z6184,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7280,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R (R Z7494 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z970,Z4480,Z970,Z970⟩,⟨(R Z1655 u80 80),(R Z5420 u87 87),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2509 113),(R (R Z6629 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R Z7641 u24 24),(R u65 Z233 65)⟩,⟨Z1132,Z4672,Z1132,Z1132⟩,⟨Z1860,(R Z5545 u87 87),Z1860,Z1860⟩,⟨(R u49 Z2688 49),(R Z6826 u24 24),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z475,Z4103,(R Z7747 u64 64),Z475⟩,⟨Z1357,Z5003,Z1357,Z1357⟩,⟨(R u72 Z2069 72),Z5724,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 Z2975 124),(R Z7166 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4319,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1471 29),Z5142,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2319 109),(R Z6328 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3309 124),Z7349,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,Z7518,(R u65 Z71 65)⟩,⟨Z1005,Z4518,Z1005,Z1005⟩,⟨Z1730,Z5447,Z1730,Z1730⟩,⟨(R u49 Z2526 49),(R Z6697 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3866,(R (R (R Z7667 u24 24) u44 44) u108 108),(R u72 Z285 72)⟩,⟨(R Z1169 u24 24),Z4910,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1936,Z5592,Z1936,Z1936⟩,⟨(R u62 Z2754 62),Z6857,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z504,Z4143,(R (R Z7780 u44 44) u108 108),Z504⟩,⟨Z1389,Z5046,Z1389,Z1389⟩,⟨Z2146,Z5796,Z2146,Z2146⟩,⟨(R u124 Z3030 124),Z7211,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4349,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1497 93),Z5314,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6416,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3352,(R (R Z7411 u24 24) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3704,(R Z7572 u24 24),(R u65 Z127 65)⟩,⟨Z1034,Z4564,Z1034,Z1034⟩,⟨(R u39 Z1770 39),Z5475,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2558 113),Z6775,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3899,Z7688,(R u72 Z380 72)⟩,⟨(R u93 Z1287 93),Z4953,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1967,Z5633,Z1967,Z1967⟩,⟨(R u39 Z2804 39),(R (R Z6934 u24 24) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z546,Z4168,(R Z7814 u64 64),Z546⟩,⟨Z1416,Z5093,Z1416,Z1416⟩,⟨(R Z2188 u108 108),Z6008,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3089 124),Z7249,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4395 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z5342,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),(R Z6481 u24 24),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3488,(R (R (R Z7433 u24 24) u64 64) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,(R (R (R Z7469 u44 44) u80 80) u108 108),(R u65 Z26 65)⟩,⟨Z932,Z4450,Z932,Z932⟩,⟨(R (R Z1628 u24 24) u64 64),Z5377,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2490 49),Z6580,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z182,Z3760,Z7618,Z182⟩,⟨Z1102,Z4617,Z1102,Z1102⟩,⟨Z1831,(R Z5525 u87 87),Z1831,Z1831⟩,⟨Z2628,Z6807,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),Z4079,Z7719,(R u65 Z440 65)⟩,⟨Z1341,Z4982,Z1341,Z1341⟩,⟨(R u39 Z2003 39),Z5688,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u49 Z2907 49),Z7027,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z590 u44 44),Z4280,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1451,Z5122,Z1451,Z1451⟩,⟨(R u45 Z2299 45),Z6224,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7287,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R Z7500 u64 64),(R u1 Z43 1)⟩,⟨(R Z985 u87 87),Z4492,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1659,(R Z5425 u87 87),Z1659,Z1659⟩,⟨(R u113 Z2513 113),(R (R Z6640 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z256,Z3830,(R Z7646 u24 24),Z256⟩,⟨Z1136,Z4690,Z1136,Z1136⟩,⟨Z1867,(R Z5553 u87 87),Z1867,Z1867⟩,⟨(R u113 Z2720 113),(R (R Z6832 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z489,Z4120,(R (R Z7751 u44 44) u108 108),Z489⟩,⟨Z1362,Z5011,Z1362,Z1362⟩,⟨Z2083,Z5738,Z2083,Z2083⟩,⟨(R u124 Z2988 124),(R Z7189 u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z692,Z4326,Z692,Z692⟩,⟨(R u29 Z1477 29),Z5150,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),Z6352,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,(R (R (R Z7382 u44 44) u64 64) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3672,(R (R Z7539 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z1016,Z4527,Z1016,Z1016⟩,⟨Z1749,Z5454,Z1749,Z1749⟩,⟨(R u49 Z2530 49),Z6727,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3875,(R (R (R Z7671 u24 24) u44 44) u108 108),(R u72 Z289 72)⟩,⟨(R Z1173 u24 24),Z4915,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1945,Z5599,Z1945,Z1945⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z6863 u44 44) u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z508,Z4147,(R Z7790 u64 64),Z508⟩,⟨Z1402,Z5075,Z1402,Z1402⟩,⟨(R Z2159 u44 44),Z5810,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3034 124),Z7224,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4366,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1502 29),Z5321,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),Z6436,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3372,(R Z7417 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3712,(R Z7576 u24 24),Z141⟩,⟨Z1038,Z4569,Z1038,Z1038⟩,⟨Z1789,Z5489,Z1789,Z1789⟩,⟨(R u49 Z2578 49),(R Z6785 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z386 72),Z3970,(R Z7696 u64 64),(R u72 Z386 72)⟩,⟨Z1307,Z4957,Z1307,Z1307⟩,⟨Z1973,Z5653,Z1973,Z1973⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),(R Z6941 u80 80),(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u79 Z555 79),Z4186,(R (R Z7823 u44 44) u108 108),(R u79 Z555 79)⟩,⟨Z1424,Z5101,Z1424,Z1424⟩,⟨Z2209,Z6068,Z2209,Z2209⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7258 u44 44) u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z883,(R Z4418 u87 87),Z883,Z883⟩,⟨Z1553,Z5347,Z1553,Z1553⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6500,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3495,(R Z7439 u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3570,(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R u65 Z30 65)⟩,⟨Z941,Z4467,Z941,Z941⟩,⟨(R (R Z1632 u24 24) u64 64),Z5385,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u49 Z2497 49),(R Z6597 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z187,Z3764,Z7624,Z187⟩,⟨(R Z1118 u24 24),Z4650,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1845,(R Z5532 u87 87),Z1845,Z1845⟩,⟨(R u124 Z2662 124),Z6814,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z455 u77 77),Z4086,(R Z7729 u64 64),(R Z455 u77 77)⟩,⟨Z1347,Z4991,Z1347,Z1347⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5708,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2933 113),(R Z7074 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z605,Z4292,Z605,Z605⟩,⟨(R u124 Z1455 124),Z5129,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2305 45),(R Z6300 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3246,(R (R (R Z7300 u44 44) u80 80) u108 108),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,(R Z7507 u24 24),(R u65 Z63 65)⟩,⟨Z991,Z4510,Z991,Z991⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5433,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3843,(R (R (R Z7653 u24 24) u44 44) u108 108),(R Z270 u8 8)⟩,⟨Z1143,Z4706,Z1143,Z1143⟩,⟨Z1871,(R Z5567 u87 87),Z1871,Z1871⟩,⟨(R u62 Z2742 62),(R Z6838 u64 64),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z496,Z4132,(R Z7758 u64 64),Z496⟩,⟨Z1375,Z5022,Z1375,Z1375⟩,⟨(R u109 Z2110 109),Z5755,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3015,(R (R (R Z7195 u44 44) u80 80) u108 108),Z3015,Z3015⟩⟩,⟨⟨Z714,Z4332,Z714,Z714⟩,⟨(R u93 Z1485 93),Z5159,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),(R (R Z6376 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3328,(R (R Z7399 u24 24) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3679,(R Z7556 u64 64),(R u1 Z102 1)⟩,⟨Z1025,Z4534,Z1025,Z1025⟩,⟨Z1755,Z5459,Z1755,Z1755⟩,⟨(R u113 Z2550 113),Z6754,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z293,Z3879,(R (R Z7677 u24 24) u64 64),Z293⟩,⟨(R u72 Z1241 72),Z4939,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1949,Z5607,Z1949,Z1949⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z6867 u44 44) u108 108),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z512,Z4154,(R (R Z7799 u44 44) u108 108),Z512⟩,⟨Z1408,Z5081,Z1408,Z1408⟩,⟨Z2179,Z5902,Z2179,Z2179⟩,⟨Z3044,(R Z7232 u24 24),Z3044,Z3044⟩⟩,⟨⟨Z796,(R Z4371 u87 87),Z796,Z796⟩,⟨(R u29 Z1506 29),(R Z5328 u87 87),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,(R Z6457 u24 24),Z2382,Z2382⟩,⟨Z3451,(R (R Z7423 u24 24) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3719,Z7583,(R Z163 u8 8)⟩,⟨Z1042,Z4587,Z1042,Z1042⟩,⟨(R Z1813 u103 103),Z5502,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),(R Z6789 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z395 72),Z4058,Z7701,(R u72 Z395 72)⟩,⟨Z1316,Z4965,Z1316,Z1316⟩,⟨(R u39 Z1982 39),Z5658,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u56 Z2841 56),(R Z6971 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z565,Z4256,(R (R (R Z7829 u44 44) u64 64) u108 108),Z565⟩,⟨(R Z1437 u60 60),(R Z5105 u87 87),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2214 u44 44),Z6084,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7267,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z905,Z4424,Z905,Z905⟩,⟨(R u29 Z1564 29),Z5354,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6524,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3510,(R (R (R Z7446 u44 44) u80 80) u108 108),Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39656 ok39656)
